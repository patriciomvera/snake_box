import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275624488) (lf 57349) (lf 57349)) (lf 15906218125) (lf 6107619411) (lf 16040714415)) (node (node (lf 112710479093893) (lf 16643981379) (lf 112710479093893) (lf 112710479093893)) (lf 2023591) (lf 6376087635) (lf 2089207)) (node (lf 1543675913) (lf 1597507) (lf 105785658228184424664186958) (lf 17249067261)) (node (lf 8412526037914533249156) (lf 1695949) (lf 128108608413863) (lf 3244363))) (node (node (node (lf 1409359877) (lf 15436374118) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 50583239688212) (lf 17248886993)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325083) (lf 68725718605909) (lf 8389615675)) (node (lf 103914654638229) (lf 55531042021381) (lf 123710025212121) (lf 3293443)) (node (lf 1384489) (lf 7315628109) (lf 8121032805) (lf 3309923))) (node (node (node (lf 1543577607) (lf 125355600674856) (lf 1543577607) (lf 1543577607)) (lf 11879653521) (lf 52232641470487) (lf 2056437)) (node (node (lf 1946329107) (lf 15772450916) (lf 1946329107) (lf 1946329107)) (lf 68723570810925) (lf 121510733455517) (lf 68727664771132)) (node (lf 15033704592) (lf 56630687948871) (lf 6913040483) (lf 3162407)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 876643) (lf 9663963152))) (node (node (node (lf 1140924423) (lf 136351522422836) (lf 1140924423) (lf 1140924423)) (lf 32988906012708) (lf 9076798002144061571222) (lf 16712114405)) (node (node (lf 99516339626117) (lf 139654620758136) (lf 99516339626117) (lf 99516339626117)) (lf 8523341883) (lf 53332690034775) (lf 69827176415294)) (node (lf 55528894275589) (lf 7046995977) (lf 130307497435301) (lf 3277107)) (node (lf 1053944579064430754) (lf 6510223437) (lf 15906480301) (lf 10940022812)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 14295916691) (lf 140203773255855)) (node (node (lf 96216999387271) (lf 17046683715) (lf 96216999387271) (lf 96216999387271)) (lf 2039989) (lf 16846135515) (lf 2039929)) (node (lf 163848) (lf 811075) (lf 140202833862871) (lf 17249067233)) (node (lf 56627600613383) (lf 1695939) (lf 9076870068535266394278) (lf 3178833))) (node (node (node (lf 4630683653) (lf 16643981347) (lf 4630683653) (lf 4630683653)) (lf 3288719401) (lf 134705007239381) (lf 1071986469257216176)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 9224227824150620029082) (lf 68725987057741) (lf 16980599003)) (node (lf 8117288054694580748428) (lf 125907840311429) (lf 123709890961617) (lf 3326223)) (node (lf 468400752277372964) (lf 14832738501) (lf 15638257893) (lf 3244397))) (node (node (node (lf 4764917767) (lf 136350717116456) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 47834259308566) (lf 2056439)) (node (node (lf 1946329093) (lf 15435915366) (lf 1946329093) (lf 1946329093)) (lf 139100906021045) (lf 123709890928797) (lf 139105067180221)) (node (lf 417827) (lf 118211393151111) (lf 1876069) (lf 3326247)) (node (lf 876591) (lf 14966989007) (lf 1925347) (lf 9664225296))) (node (node (node (lf 2751537157) (lf 14228676692) (lf 2751537157) (lf 2751537157)) (lf 103915996995749) (lf 123709622509781) (lf 16980549845)) (node (lf 810733704834072708) (lf 8523341883) (lf 69825498701911) (lf 141304358953199)) (node (lf 99517413531813) (lf 57179302821896) (lf 9003056068993060733092) (lf 3277117)) (node (lf 7315267629) (lf 15101206735) (lf 9298226494919463764140) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 8043744303020015894674) (lf 16040960209)) (node (node (lf 113261375774854) (lf 125358553464916) (lf 113261375774854) (lf 113261375774854)) (lf 4228358203) (lf 14967070875) (lf 16712114409)) (node (lf 120409073885339) (lf 1859779) (lf 1008928926708973774) (lf 17249018081)) (node (lf 127005338443943) (lf 1925339) (lf 9076870067985174806694) (lf 3178845))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 3288670225) (lf 134704738771093) (lf 1007715)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 8389107771) (lf 68725718556701) (lf 16846119099)) (node (lf 34086605471758) (lf 1026937276495052932) (lf 123709622460577) (lf 3293461)) (node (lf 97318121824421) (lf 14832738445) (lf 15638257833) (lf 3244399))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 135804653084887) (lf 2056419)) (node (node (lf 5704425477) (lf 139653412798566) (lf 5704425477) (lf 5704425477)) (lf 139100905971869) (lf 139103053717709) (lf 9445872513900345131196)) (node (lf 1466531) (lf 1035945575395639430) (lf 486445941139456068) (lf 3260715)) (node (lf 1417379) (lf 13893165199) (lf 68726792429613) (lf 123154966773776))) (node (node (node (lf 2751602697) (lf 15033983072) (lf 2751602697) (lf 2751602697)) (lf 103915996881045) (lf 123159866687700) (lf 16443416757)) (node (lf 5838659603) (lf 139650796044462) (lf 8523620447) (lf 140203773386943)) (node (lf 125905424130181) (lf 630851) (lf 61029808136231) (lf 3293509)) (node (lf 11879686309) (lf 123709085556881) (lf 69826438094895) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 51132995510293) (lf 17248919785)) (node (node (lf 6493974569610265067656) (lf 136353669906516) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819341499) (lf 1810525) (lf 9445854497302812360920)) (node (lf 88521223397525) (lf 6778691653) (lf 53332622934096) (lf 3195139)) (node (lf 11745419399) (lf 6241787981) (lf 57731273498665) (lf 3293533))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 11879702673) (lf 9002984002601856041108) (lf 811059)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 8389107765) (lf 123709890978005) (lf 68727731888189)) (node (lf 51681207435278) (lf 5302181895) (lf 9445746397716005126304) (lf 3195173)) (node (lf 15637749927) (lf 5436465223) (lf 1117020816129425576) (lf 3252619))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 122609976631447) (lf 1859763)) (node (node (lf 83418980840616371454885892) (lf 16913358972) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1135011022429847708) (lf 9298167940976811344076) (lf 9445872510601273245884)) (node (lf 55528357437477) (lf 7047094343) (lf 486445941139210276) (lf 3211569)) (node (lf 1532079) (lf 8781650092566125265038) (lf 15906676941) (lf 136349106503696))) (node (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 1466519) (lf 1794139) (lf 16712130775)) (node (lf 5838659591) (lf 507964) (lf 69825364418639) (lf 9445881521099197104318)) (node (lf 125906229436549) (lf 745551) (lf 468430992672604198) (lf 3293511)) (node (lf 11611185293) (lf 1728595) (lf 16040911055) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 12080021539) (lf 155655) (lf 155655)) (lf 8707709976289488437388) (lf 5839151123) (lf 140203773452495)) (node (node (lf 112711552966797) (lf 16644595832) (lf 112711552966797) (lf 112711552966797)) (lf 12819161239) (lf 8255168603) (lf 16577781975)) (node (lf 180244) (lf 565315) (lf 123710025195735) (lf 141304359002337)) (node (lf 8412526040113556504708) (lf 1679555) (lf 127008828350631) (lf 3260747))) (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 121510599237843) (lf 17248886961)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845889723) (lf 53332555767885) (lf 8523833435)) (node (lf 103914654638221) (lf 97926681115943859833552900) (lf 123710025212065) (lf 3326211)) (node (lf 26940786663461) (lf 14027432133) (lf 66527500738601) (lf 3342691))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 797232803100295312) (lf 52232641372183) (lf 2007267)) (node (node (lf 3556941843) (lf 136354743648356) (lf 3556941843) (lf 3556941843)) (lf 68723570810909) (lf 139103053766813) (lf 563017030879117372)) (node (lf 1335331) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3211559)) (node (lf 385069) (lf 7449731143) (lf 1007723) (lf 10939924496))) (node (node (node (lf 2751537159) (lf 138550545711156) (lf 2751537159) (lf 2751537159)) (lf 32988906012692) (lf 9076770979996205891734) (lf 16712114389)) (node (node (lf 117108525670533) (lf 139654889193596) (lf 117108525670533) (lf 117108525670533)) (lf 516143) (lf 69825498701915) (lf 69826371108926)) (node (lf 88253503491431971867082756) (lf 7047094281) (lf 9003074085041039229124) (lf 3309875)) (node (lf 1417261) (lf 53331750395921) (lf 139104127590605) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 3288719375) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 113809185431687) (lf 17047249022) (lf 113809185431687) (lf 113809185431687)) (lf 2039977) (lf 14832853147) (lf 16712130793)) (node (lf 10404369013426366930962) (lf 1614019) (lf 140202833862863) (lf 17249050873)) (node (lf 10846892702916925472774) (lf 1794255) (lf 8781695141208057757862) (lf 3211601))) (node (node (node (lf 4630814725) (lf 16644333688) (lf 4630814725) (lf 4630814725)) (lf 3288719377) (lf 121510599237781) (lf 1153052362329948336)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 53332555702301) (lf 16980598971)) (node (lf 8117414155484147122316) (lf 125908377182341) (lf 141302345474265) (lf 3178773)) (node (lf 468396903785332744) (lf 15906480325) (lf 136904835916005) (lf 3309933))) (node (node (node (lf 4765048839) (lf 138549740404776) (lf 4765048839) (lf 4765048839)) (lf 11289668610479358230546) (lf 51682885550102) (lf 2023651)) (node (node (lf 3557007381) (lf 15772467302) (lf 3557007381) (lf 3557007381)) (lf 139100906021021) (lf 139103322218701) (lf 139105067049149)) (node (lf 811043) (lf 127008023044231) (lf 59930162520101) (lf 3162411)) (node (lf 876603) (lf 16040730831) (lf 2056427) (lf 13087408144))) (node (node (node (lf 73733) (lf 14362001475) (lf 73733) (lf 73733)) (lf 12685058213) (lf 136903762043093) (lf 16980549813)) (node (lf 954862087049461892) (lf 8523341871) (lf 6510338135) (lf 141304358887615)) (node (lf 95119098552453) (lf 57179973926920) (lf 9003074083391570215076) (lf 3350935)) (node (lf 4094009381) (lf 123709085573265) (lf 1957999) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 1744981) (lf 17248936169)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 4094124083) (lf 14698569883) (lf 16712114393)) (node (lf 119859250946194) (lf 1613893) (lf 1144037465621479630) (lf 1157564759124410592)) (node (lf 11342766215) (lf 1053962173398220994) (lf 1908841) (lf 3195229))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (lf 11215841098488869093392) (lf 9003002018649834406084) (lf 1007699)) (node (node (lf 10403094675) (lf 15033262176) (lf 10403094675) (lf 10403094675)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 9372081034554964132026)) (node (lf 51678791516174) (lf 1630279) (lf 9445746397716005191888) (lf 3326229)) (node (lf 11342766245) (lf 15906480269) (lf 16712016101) (lf 3285391))) (node (node (node (lf 10134610055) (lf 116560312827956) (lf 10134610055) (lf 10134610055)) (lf 1532083) (lf 122610110881943) (lf 2056403)) (node (node (lf 5704687637) (lf 16643981419) (lf 5704687637) (lf 5704687637)) (lf 139100905906333) (lf 121510330736797) (lf 9445872513900345000124)) (node (lf 1859747) (lf 5436399685) (lf 486445941139456036) (lf 3309867)) (node (lf 1532077) (lf 16040845519) (lf 13429720636300764741676) (lf 125353990062096))) (node (node (node (lf 335881) (lf 15301640259) (lf 335881) (lf 335881)) (lf 9002857884217955877012) (lf 136354006221012) (lf 9298276040562678857908)) (node (lf 188423) (lf 4228358193) (lf 69825364451415) (lf 9445881521099734106334)) (node (lf 99517413499013) (lf 745549) (lf 495453140528414790) (lf 3342661)) (node (lf 12685025453) (lf 14027432081) (lf 13503516619794991923246) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 50583239802948) (lf 15906709713)) (node (node (lf 7674566190327676371080) (lf 138552693194836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685107379) (lf 53332555817045) (lf 2056315)) (node (lf 103914654638235) (lf 5704818693) (lf 6510329948) (lf 3227907)) (node (lf 15503581351) (lf 7315529805) (lf 8121032807) (lf 3342685))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 9003002017000365523092) (lf 679987)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 4094009373) (lf 139103322218715) (lf 68726792364093)) (node (lf 123705863938193) (lf 6912925767) (lf 9445746397715736690848) (lf 3227941)) (node (lf 11879653541) (lf 6376005711) (lf 1925227) (lf 3187075))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 33538661834773) (lf 122609976533143) (lf 1728691)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 1135011022027194524) (lf 8265136760400524181660) (lf 2089087)) (node (lf 55528894308389) (lf 5436399625) (lf 125909316706469) (lf 3244337)) (node (lf 1925295) (lf 1712209) (lf 15906676909) (lf 138548129792016))) (node (node (node (lf 95117487743109) (lf 876611) (lf 95117487743109) (lf 95117487743109)) (lf 1564839) (lf 6376104027) (lf 2040055)) (node (lf 14429642899) (lf 4161241136) (lf 6376054863) (lf 9445881518900173848766)) (node (lf 6641602578041397330052) (lf 876623) (lf 495453140528185382) (lf 3342663)) (node (lf 15906218149) (lf 5839167571) (lf 16040911023) (lf 138548935098396))))) (node (node (node (node (node (lf 548871) (lf 12080930868) (lf 548871) (lf 548871)) (lf 1433647) (lf 14430150867) (lf 140203773452463)) (node (node (lf 918828892453707908) (lf 16912449603) (lf 918828892453707908) (lf 918828892453707908)) (lf 1107989973884518550) (lf 14967087323) (lf 2023655)) (node (lf 1476558856) (lf 581699) (lf 140202833862875) (lf 17249067257)) (node (lf 1368103) (lf 1794253) (lf 131407143297191) (lf 3293515))) (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 117112149942421) (lf 1153052362330144976)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 68725987057749) (lf 8523833403)) (node (lf 121508719763613) (lf 125908377247941) (lf 123710025179345) (lf 3350935)) (node (lf 22542605918217) (lf 14832771277) (lf 7047258153) (lf 3178861))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 51682885648454) (lf 2007251)) (node (node (lf 5704425491) (lf 138553766936676) (lf 5704425491) (lf 5704425491)) (lf 95509714816837451367415836) (lf 123709890928845) (lf 68726725247036)) (node (lf 303139) (lf 98531217821735768159698950) (lf 15504023779) (lf 3227943)) (node (lf 876589) (lf 7449862223) (lf 1941739) (lf 92368640737296))) (node (node (node (lf 73735) (lf 139650057355316) (lf 73735) (lf 73735)) (lf 29140413874196) (lf 9076798002144061472918) (lf 16712114357)) (node (lf 117110136348821) (lf 8523341871) (lf 6510338139) (lf 141304358985967)) (node (lf 88255274378863047984037892) (lf 57179973926980) (lf 9003074085041039229092) (lf 3178813)) (node (lf 3288703013) (lf 6510223377) (lf 139104127590573) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 14430134419) (lf 16040960233)) (node (node (lf 113811198713999) (lf 117661971955796) (lf 113811198713999) (lf 113811198713999)) (lf 16644473000) (lf 14967070931) (lf 16712130777)) (node (lf 102814874558611) (lf 1630403) (lf 140202699612375) (lf 141304224751841)) (node (lf 10847144907794593103878) (lf 1925327) (lf 9076843046387410583718) (lf 3244369))) (node (node (node (lf 9463472261) (lf 16912449571) (lf 9463472261) (lf 9463472261)) (lf 3288703017) (lf 134704738771141) (lf 1153052362061512880)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (lf 4094124085) (lf 68725987057693) (lf 17114816731)) (node (lf 8117414157133615890572) (lf 954875284410613892) (lf 123709890961569) (lf 3227925)) (node (lf 468400752277372936) (lf 13758931085) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 9597689991) (lf 139649252048936) (lf 9597689991) (lf 9597689991)) (lf 1482931) (lf 119311441748167) (lf 2023635)) (node (node (lf 5704491029) (lf 136354877866086) (lf 5704491029) (lf 5704491029)) (lf 103915996946589) (lf 123709890863261) (lf 139104127525053)) (node (lf 1351843) (lf 963883583311200390) (lf 55531981545509) (lf 3195179)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 1941613) (lf 116557896908816))) (node (node (node (lf 2751602697) (lf 14362894422) (lf 2751602697) (lf 2751602697)) (lf 12685058197) (lf 136904298930391) (lf 16443547861)) (node (lf 1237015) (lf 17114325179) (lf 69825498701903) (lf 141304358756543)) (node (lf 125905692598437) (lf 57179973910536) (lf 9003074085041038983332) (lf 3178821)) (node (lf 7315234853) (lf 14027448465) (lf 69826438291535) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 51132995625029) (lf 16040927409)) (node (node (lf 44533509398537) (lf 14227955796) (lf 44533509398537) (lf 44533509398537)) (lf 4094124059) (lf 16846119067) (lf 17249018089)) (node (lf 1286173) (lf 5704884293) (lf 1843297) (lf 3162371)) (node (lf 15503532199) (lf 1679437) (lf 66527500755045) (lf 3244381))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 97318524493969) (lf 8117540287063797563540) (lf 1007667)) (node (node (lf 12013707411) (lf 15772418144) (lf 12013707411) (lf 12013707411)) (lf 4094074925) (lf 105181121531399715726917660) (lf 2072701)) (node (lf 51681207468054) (lf 5839118407) (lf 8302034753247350751392) (lf 3293467)) (node (lf 11879653543) (lf 8707854109071898083468) (lf 15638241449) (lf 3309935))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 1466515) (lf 135804250415303) (lf 2056371)) (node (node (lf 46732801187861) (lf 16644923512) (lf 46732801187861) (lf 46732801187861)) (lf 851282596235411612) (lf 139103053717661) (lf 9445872513899808129212)) (node (lf 1351717) (lf 7047012421) (lf 468429893160960036) (lf 3326251)) (node (lf 1925293) (lf 14966972559) (lf 13429788191944845393964) (lf 126453501706256))) (node (node (node (lf 92918464454789) (lf 15302418532) (lf 92918464454789) (lf 92918464454789)) (lf 1564851) (lf 136354476007638) (lf 17114800375)) (node (lf 712727) (lf 4161241136) (lf 6376087639) (lf 9445881521099734106302)) (node (lf 125906229502117) (lf 876621) (lf 495453140528414758) (lf 3211591)) (node (lf 15906250925) (lf 15101206673) (lf 13503584176538449985582) (lf 10469859356)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 50583239802900) (lf 15906709681)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107355) (lf 68725987057755) (lf 8523849851)) (node (lf 103914386186381) (lf 6778560517) (lf 6510329936) (lf 3252619)) (node (lf 15503515783) (lf 6241755205) (lf 66527500754985) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686313) (lf 9003002018649834291348) (lf 67076786634802)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107757) (lf 123709890977949) (lf 68727664902236)) (node (lf 10805805200) (lf 5839052807) (lf 9445746396616225063072) (lf 3309861)) (node (lf 15637749925) (lf 7449747535) (lf 893035) (lf 3219847))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 9076798002144061571270) (lf 9224480056518695862450)) (node (node (lf 117108525670547) (lf 17047576702) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 9298167940976811278492) (lf 69827176546398)) (node (lf 55528088969221) (lf 7047012361) (lf 130307766132933) (lf 3326257)) (node (lf 1532067) (lf 6510223439) (lf 16980484301) (lf 139647641436176))) (node (node (node (lf 95118293082253) (lf 1925187) (lf 95118293082253) (lf 95118293082253)) (lf 1564823) (lf 6241869907) (lf 17114783975)) (node (lf 14429642887) (lf 507952) (lf 8523604055) (lf 9408965512754617893054)) (node (lf 8412526040113757855906) (lf 876635) (lf 128108608643271) (lf 3162443)) (node (lf 12684992653) (lf 6107603027) (lf 17114718415) (lf 139648446742556))))) (node (node (node (node (node (lf 548883) (lf 548899) (lf 548883) (lf 548883)) (lf 3288719399) (lf 14698586323) (lf 131407143362735)) (node (node (lf 9961593105863934074886) (lf 16913031292) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1482921) (lf 14832853203) (lf 2023639)) (node (lf 180232) (lf 680003) (lf 123710025162959) (lf 141304358969569)) (node (lf 56628003282983) (lf 1925325) (lf 9076870068535266394310) (lf 3342667))) (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 121510599237829) (lf 1153052362330144944)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 16845856923) (lf 53332555767837) (lf 17114833147)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 123710025113761) (lf 3293455)) (node (lf 26940786647049) (lf 15906513101) (lf 8121032745) (lf 3195245))) (node (node (node (lf 2617434119) (lf 15771959336) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 51682885648406) (lf 2007219)) (node (node (lf 46732801122323) (lf 139653278580836) (lf 46732801122323) (lf 46732801122323)) (lf 103916399665309) (lf 139103322218709) (lf 141304224768189)) (node (lf 319523) (lf 127008023109831) (lf 8634112179769926238370) (lf 3309863)) (node (lf 483375) (lf 14027448519) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 2751537159) (lf 14227767363) (lf 2751537159) (lf 2751537159)) (lf 32988905898004) (lf 9076798001593970114710) (lf 16980549861)) (node (lf 117110136283269) (lf 1040447) (lf 53332690001999) (lf 141304358985951)) (node (lf 88255274414894044026257412) (lf 43985163288584) (lf 8707908163813707907236) (lf 3244349)) (node (lf 4094042157) (lf 12396644407632502292496) (lf 139104127393965) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 14227767331) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 14698569875) (lf 17248936173)) (node (node (lf 95667176464518) (lf 123159530176596) (lf 95667176464518) (lf 95667176464518)) (lf 1531963) (lf 16846151899) (lf 17249018101)) (node (lf 120407060603027) (lf 1728707) (lf 140202699579599) (lf 17249050849)) (node (lf 11745435815) (lf 1794243) (lf 9076870068535266164902) (lf 3342673))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 119311307415701) (lf 1153051262549885104)) (node (node (lf 5570224147) (lf 125359358771296) (lf 5570224147) (lf 5570224147)) (lf 4094124061) (lf 68725718556749) (lf 17114816699)) (node (lf 6375858199) (lf 1026932878448541828) (lf 141302345441489) (lf 3277077)) (node (lf 468400752277356552) (lf 15906611405) (lf 16712016103) (lf 3211631))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 122610110881991) (lf 2023603)) (node (node (lf 3556941829) (lf 138553901154406) (lf 3556941829) (lf 3556941829)) (lf 139100905971885) (lf 139103322218653) (lf 9445872513900345131228)) (node (lf 1368227) (lf 1035941177349128326) (lf 59930162274341) (lf 3244331)) (node (lf 1433773) (lf 16040714439) (lf 68726792429645) (lf 117657408552976))) (node (node (node (lf 139273) (lf 15033172035) (lf 139273) (lf 139273)) (lf 12148056213) (lf 136904298930389) (lf 16443547829)) (node (lf 188435) (lf 17114325167) (lf 6510338127) (lf 140204578824415)) (node (lf 125906229469349) (lf 647245) (lf 1892455) (lf 3227973)) (node (lf 7315365933) (lf 15101206733) (lf 69826438291503) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 51132995624981) (lf 17248936145)) (node (node (lf 360314359609655304) (lf 15772319828) (lf 360314359609655304) (lf 360314359609655304)) (lf 4228341811) (lf 9224371956933029675162) (lf 17249018073)) (node (lf 33537050976269) (lf 6778626117) (lf 53332690051153) (lf 3187075)) (node (lf 127004935774343) (lf 5436448837) (lf 7047274597) (lf 3277149))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 11879702697) (lf 9003002018649834406036) (lf 811091)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 4094074909) (lf 105181121517887267174711324) (lf 68727732019293)) (node (lf 51681207468046) (lf 6912860231) (lf 9445746397716005191840) (lf 3178789)) (node (lf 11342766217) (lf 1695823) (lf 16712016041) (lf 3342703))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 12550824083) (lf 119311441649815) (lf 1859795)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 1135011022429913244) (lf 139103053652125) (lf 9335178535360133824700)) (node (lf 29140078370853) (lf 4765294601) (lf 486444291670442020) (lf 3178801)) (node (lf 1433763) (lf 16040714383) (lf 16980484325) (lf 15771762704))) (node (node (node (lf 92368171745412) (lf 15435874371) (lf 92368171745412) (lf 92368171745412)) (lf 1466535) (lf 136354476007636) (lf 16712130791)) (node (lf 5838659591) (lf 4161241136) (lf 8523604059) (lf 9445881521099733975230)) (node (lf 125905692565637) (lf 647235) (lf 4058752127208773959718) (lf 3227975)) (node (lf 12684992677) (lf 1008921229322190992) (lf 17114718439) (lf 15771861020)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 46734747664404) (lf 17248919729)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845873339) (lf 53332555816989) (lf 8389615707)) (node (lf 121506572230797) (lf 55531042086981) (lf 6510313552) (lf 3260675)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 7047274537) (lf 3342687))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 11879686289) (lf 1761367) (lf 2023669)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 8389107741) (lf 139103053766869) (lf 68727664902204)) (node (lf 15033704604) (lf 6912794631) (lf 1859683) (lf 3326245)) (node (lf 15637749897) (lf 5436465167) (lf 909419) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 8191327264458147414166) (lf 16980582645)) (node (node (lf 117110136283283) (lf 138555109113976) (lf 117110136283283) (lf 117110136283283)) (lf 516155) (lf 1826911) (lf 69827176546366)) (node (lf 55528894341157) (lf 5436383241) (lf 128108474179749) (lf 3227955)) (node (lf 1925307) (lf 5436465169) (lf 16980484269) (lf 10469269532))) (node (node (node (lf 112710479126669) (lf 1597547) (lf 112710479126669) (lf 112710479126669)) (lf 1368215) (lf 8255152219) (lf 17114783959)) (node (lf 117657878806662) (lf 491568) (lf 8523604047) (lf 141304359002361)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 131407277777095) (lf 3195211)) (node (lf 15906349229) (lf 5704933395) (lf 17114718383) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1112472c33b0889 0x1fe2473c34109ce 0x116428848e989aa 0x116632d848d050a) (w 0x1b82475c0d30205 0xfec22348ed8d3a 0x1af4319841a91df 0x23ce31986e091e3)) (q (w 0x1b5636c86410da9 0x98a36cc4eb0895 0x143c22e48f581a6 0x12a428d48f78cfe) (w 0x159c321856c91f3 0x193c32c85888acf 0x214045809c8adb 0x1a04379464f8726))) (q (q (w 0x193432986f291f7 0x175c01c832e91fb 0x1aa43678433086e 0x44a47fc4070cd2) (w 0x4a6094812d053a 0x72480c63b088d 0x10cc21b803901ba 0x10f432284349207)) (q (w 0x10f63298436886b 0x1b3a482c6690d9e 0x242633489078d4e 0x1182485c3fb0839) (w 0x1a0c1a7490d8cfe 0x1b02487c45f08c2 0x193423249118d3a 0x3d436c445f88be)))) (q (q (q (w 0x197c37f890688cb 0x218443188650db3 0x218c2eb8858920f 0x199433588de9227) (w 0x245e32486ce922b 0x242248cc5410ae5 0x213442588410bae 0x1ef43bf491b9076)) (q (w 0x247e35386d2923b 0x1a62490c6630d31 0x18dc2aa49238dfe 0x249e2eb8562924b) (w 0x1b42494c6330db9 0x23040f0492b8d4e 0x5a60a6816902de 0x218a496c703123d))) (q (q (w 0x1b52332c6650cbe 0x19a444c492f8bae 0x19a442949318cbe 0x1e743c249338cd6) (w 0x24d60e6837f0ea6 0x24de2e385ff03c1 0x1d560e687250ea9 0x155249cc405086d)) (q (w 0x19ac369493b8c72 0x177c0f0493d85a2 0xbf249fc2ed05de 0x19a421b494185ba) (w 0x134c1c9494389aa 0x220c00e49458982 0x177436a48839056 0x14724a4c4d7128f))))) (q (q (q (q (w 0x1a142c7494b89d2 0x7824a7c195129b 0x173436a495185da 0x25561fd841e92a7) (w 0x125a4abc6a30dc1 0x132c29949598d52 0x257631d841e92b7 0x24b23a9c7530399)) (q (w 0x24f24afc669098e 0xf3c3054961899e 0x25961d5862492c7 0x259e24283a90725) (w 0x25a629d853d079a 0x125a4b5c6470d9d 0x111a087c40f021e 0x2514481496d91e6))) (q (q (w 0x25160ad82669207 0x10da4b7c5cd0c51 0x19724b3c43912ce 0x18d436049718d62) (w 0x25d631d826292e7 0x1a624bbc4e90889 0xae436049798e16 0xdfc48e87ae92f7)) (q (w 0x6a24bec5f3123b 0x1014481497f82aa 0x1740a7830d069a 0x260638286989207) (w 0x89c4c1c2e705f9 0x261e13d86fa930b 0x1c6a4c4c6a70de5 0x243a7898b8f72)))) (q (q (q (w 0x263e16781e0931b 0x263a4c8c4990875 0xb9c47642c98592 0x244c58780931f) (w 0x173435f498b86fe 0x265631885529327 0x25da4cbc3190835 0xaac17d499987f6)) (q (w 0xb2c16981e085f7 0x266e0ad85548597 0x1c8a4cec4f10a39 0x94405e47238e4a) (w 0x267e31b85508e4b 0x94c32e49a18836 0x102c4d2c6b11347 0x26a60ad81a8934f))) (q (q (w 0x19724d5c4df131d 0x35420e49ad8d52 0x9924d8c4a7135f 0x89c17f49b382aa) (w 0x26de34e897a936b 0x26e60ad85a50aa9 0x26ee320827b0de9 0x26ec34c844f130d)) (q (w 0x26f62ec85629377 0x189c1e385e10725 0x18924dfc30d0c5a 0x7d431249c18bc2) (w 0xf344c341f58c5a 0x26ec02e830d069a 0x198c2358698930f 0x18940fa85e89377)))))) (q (q (q (q (q (w 0x271635781e09387 0x16142c08677130d 0x271e15c82fe930f 0x18b4113828910aa) (w 0x174186834d078e 0x18b24e4c5810b0a 0xc341a689cb878e 0x273e07a8106939b)) (q (w 0x274e41a89d180e6 0x27564e382270c59 0xa241a683c713a6 0x16144e4805d061a) (w 0x6d44e649c98b02 0x16042c2805d1392 0x89c4c986269393 0xa2442982b9138e))) (q (q (w 0x227434e85850b02 0x160433b89c91376 0x65441d49c9930e 0x2766076810693af) (w 0x1f924edc5a50355 0xf6c28f49dd819a 0x27862e686bc93bf 0x1c6c00449e38aca)) (q (w 0x19844f1471b8e3a 0x18d40aa815b118e 0x129415c826304ce 0x278e33085628e3b) (w 0x160c2c0871d1099 0x27240698987032a 0x1c7425289b68e3b 0x18ec20e471d9392)))) (q (q (q (w 0x1cc08449e584ca 0x27a6144883493cf 0x21624f5c5a506d1 0x1cc4f549ed8512) (w 0x27b418c89e913d7 0xe140e986b293d3 0xcb432e885f02f6 0x158c01d82770512)) (q (w 0x1a7435e85cd0aca 0x21924f6c6b5029e 0x104c4f689ef8512 0x13c428d49ed894a) (w 0x11c422689ec93e3 0x27a428a84130d32 0x27240ca871d0666 0x19dc2c08583130e))) (q (q (w 0xccc4f48661061a 0x1c7638e89c9032a 0x18a401d83a30659 0x102c4b849c98aca) (w 0x17640f0839313d3 0x158a4f6c5c50bb6 0x66c13b89ed1392 0x5ea4f6c413029e)) (q (w 0x158c14481f10076 0x19dc4f6861f0aca 0x216230fc68f029e 0x21644f5868f8632) (w 0x12944bd8333106a 0x27ce3aa87b693db 0x40a4fac3db12dd 0xa244f649f781da))))) (q (q (q (q (w 0x16142c0830d0c3e 0x1c741a3869d0b06 0xe7c35e461f832a 0x27e61ed862893db) (w 0x272633089c913c5 0x7324fdc19103c1 0x18d4131498d931a 0x25ee4bd82b901a6)) (q (w 0x95c32e49fd906a 0x12944bd49ff8d5e 0x280438288649403 0x187e38e861f0512) (w 0x1af23a7c74f0399 0x1542501c41d0c66 0x1cc1b44a058c62 0x1e063c0837e940f))) (q (q (w 0x282616682c703c1 0x106c505c6330d81 0x1c1438588e2941b 0x78435589a2941f) (w 0x53c31681f5042a 0x284e02f81089423 0x99250ac5d70ac9 0xbc03b4a1792ba)) (q (w 0x286e06982649433 0x277250ec70b0c59 0x1f410149dd81a6 0x1cc03787c4943f) (w 0x288e2f285649443 0x1b52512c313083d 0x28441d289bf03e6 0x1aac1c981e10bce)))) (q (q (q (w 0x19742e585e78d52 0x53c186869704ee 0x19dc186890f0cbe 0x160c2c2858100ba) (w 0x25e24dfc19b068e 0x25e2513c65f089a 0x115c4df4a298cbe 0x19dc5138a29089e)) (q (w 0x18d437049bf8b02 0x1c5c38a8008944f 0x1c5e06981088e2b 0x212c039828910c6) (w 0x187e30f89bf032a 0x137c4718a0f0df5 0x19dc199844512ee 0x3d408149bf8b0a))) (q (q (w 0xfec13d89be9453 0x11924dfc61f1156 0x129c28d4a2b8666 0x28be076844a945b) (w 0x286a4e2c5cb1389 0x146a518c1450292 0xa2442a4a3389be 0x187c4df8a2b1402)) (q (w 0x28d6189841a937f 0x1bd251bc70b137d 0x11944564a398d4e 0x28f615582fe9477) (w 0x28dc51fc4710d31 0x160433b89bf0cbe 0x187e28a84130c3e 0xb524dfc30d0699))))))) (q (q (q (q (q (q (w 0xb844f94a3783fe 0x1b7437082130be6 0x273621f89cc93e7 0xbd2520c06b0211) (w 0xfe44bb4a4385ce 0xf1c4e8884d1422 0xccc186834d071a 0x17413d8a39087e)) (q (w 0x161432f85810b06 0x6d44e64a458cee 0x16042c2805d148a 0x11342f3865c939b) (w 0xc3444b8471068e 0x160c2c285810a2a 0x290a2f3c14f04ee 0x194c21186d30556))) (q (q (w 0xf1c4e582271422 0x11ac4df88a7115a 0x273413d8a390bce 0x160c2c2805d0336) (w 0x160433b86990c3e 0x56c4ed44238cbe 0x108e38584228bcf 0x41a4e5c32b0ad1)) (q (w 0x33c08449cd80e6 0x27242f3889093b7 0xae44c949c9861a 0x1c1444e869d1327) (w 0x28444da89c89423 0x16040c280730572 0xa2442985830b0a 0x187c211889b0e3a)))) (q (q (q (w 0x26fa30fc61f13ae 0x25cc13149c980ba 0x2846122826293af 0x198c4e4846b1205) (w 0x290e06181029207 0x212a522c0cb0211 0x22ac0ca8a4793a2 0x29143fd4a498846)) (q (w 0x29241a3890300e6 0x187c21188d91096 0x279c3f14a49832a 0x259c05f851b095a) (w 0x197426f85cb1206 0x101413f827708c2 0x19dc186834708d6 0x65430f86630b06))) (q (q (w 0x25143f842779492 0x292e27888ec92cf 0x28ee1998a3b05ce 0x293613180bf0875) (w 0x28ee52483471475 0x28ea524c0730bcd 0x13a44264a3b8e0a 0x95432e4a4f907a)) (q (w 0x274c42a4a518812 0xd1c1448a3b14a7 0xa2c5234a3b832a 0xd1c51d871d1156) (w 0x28cc487471d8846 0xd34235840504fe 0x1f94256805d061a 0x9dc431885f1206))))) (q (q (q (q (w 0xa24211830d069a 0x9de02e861f0e3a 0x98a211c4d5086d 0x1014230461f81aa) (w 0xa9c152865c8e3b 0xa9e275851a854b 0xb6a481c23105fd 0x27aa16bc2d703a6)) (q (w 0x34c13342db8632 0x227415c890f82b6 0x198433188e3118e 0x5541334a3b8cbe) (w 0xae45128569148f 0x34c31285d711c6 0xf1c16d88c7113a 0x22b41a6889d07f6))) (q (q (w 0x28ec34c846d08de 0x654426828910ca 0xccc33b89871176 0x160c2c0805d061a) (w 0x15921a6c2770b0a 0x10d22c0c5690756 0x1c4445d45838626 0x10e24c3c34d04ee)) (q (w 0xafc17f4a25880a 0xd3438289869477 0x261e17386e0869b 0x18e42a94a5589fa) (w 0xe9c3134a5784ca 0x86c0484a598c5a 0x297603981ac94b7 0x297e00c801501fd)))) (q (q (q (w 0x298619d84fd0895 0x298e22486370ae5 0x73c532c1d305e1 0x16ac2a2858c94cf) (w 0x2c07f4a698cee 0x141c22e40ff801a 0x102c281845c94d7 0x3ec206846294db)) (q (w 0x3ec4414a6f8d0e 0x17b42f7893494e3 0x29d631b857894e7 0x14ea53bc5450b11) (w 0x141c29d4a7987d2 0x12f429b4a7b87d2 0xcec2254a7d8a06 0x1c76234871c94ff))) (q (q (w 0x1b42540c5eb0b0d 0x1b4446c4a838bae 0x2a1e27e88ee950b 0x1bca544c6510de9) (w 0x1a0c2c84a8b8bee 0x1c8e3918008951b 0x117a547c67d0b11 0x1a0c2c64a918a12)) (q (w 0x2542549c5450b52 0x76416c495185de 0x2a5e2a08574952b 0x15aa486c5091219) (w 0xa7c32e4a998bae 0xafc25889109537 0x2a7e2a08578953b 0x1a7452a4aa18676)))))) (q (q (q (q (q (w 0x2a9626384369547 0x161a540c3331501 0x1a7436f4aa78a8a 0x1bdc2ff89c49553) (w 0x19442b54aab8df6 0x1bea557c6cf155b 0x23b237cc6f90c92 0x7e40bf46fb89fa)) (q (w 0x15452d4ab18066 0x296e0a68ab080ab 0x182a359c5cb0d65 0xc341a7460b8b8e) (w 0x151e1888546869f 0xcb2208c30f0821 0xc2c197432d8616 0xcc61858330865f))) (q (q (w 0xd420cfc14f033d 0x17142f44351861a 0x5fe0a6817e8bd3 0x6020bdc14d02f5) (w 0x5340c14181829a 0x5f60a6817c8307 0x26ea4b1c5c712c5 0x16f42ea49bb8cf2)) (q (w 0x174e2de85d28bab 0x6320c5c1470315 0x524125418d828e 0xc8e18183228497) (w 0x58a1a2c3050689 0x16fc2fa4163828a 0x17ce2df85f28beb 0x5922a1c5c10a85)))) (q (q (q (w 0x5140b34165828a 0x288e3338a2282cf 0x2a824e5c66d1395 0x3d45304aa18b2e) (w 0x2abe3338aae94c3 0x25a222cc64d08b1 0xe3c47f49698616 0x2ac6256851a91ff)) (q (w 0x193a539c5bf14e5 0x1c84004464f802e 0x1c6638c80088e43 0x732004c71f0011) (w 0x1d340e6471f8e96 0x7363a881cc8e97 0x92a3a6c75f0495 0x1d8c12547518ec2))) (q (q (w 0x1d7e3be837e8497 0xdfa3b0c77f06fd 0x1e141bf47638f06 0xdfe3c3837e8efb) (w 0x150a3bfc7a30a85 0x1eec3a045438f42 0x1c7e3dd871e8e83 0x1ce23afc7bb0ebd)) (q (w 0x1ef43c947398f7a 0x1e163de87a68f07 0x1d2a38cc7bd0e31 0x1ef43b0474b8f7a) (w 0x1cb63dc872c8ec3 0x1d1239dc7b90e75 0x1ee43b747458f72 0x1dde3dc87768edf))))) (q (q (q (q (w 0x223a6c7b90e99 0x1ecc0e640098f66 0x1d8e3d98762839b 0x1cc2393c79d0e4d) (w 0x1e7439a47318f3a 0x1dc63ce87708e6b 0x1e623bcc79d0ef1 0x1e7439047878f3a)) (q (w 0x1df63ce877c8e43 0x1cfa394c76b0e51 0x1dac3a4473f8ed6 0x1cce3b587328e93) (w 0x723aec76b0eb9 0xc3c00e43898712 0xc2e185801c861f 0x723b5c8090039))) (q (q (w 0xc0400e479390fe 0xc36186801c8603 0x72188c3110039 0xe3c00e43838706) (w 0x1e6641c801c871f 0x723cec8750039 0x221c00e47a190d2 0x1e9e445801c8f47)) (q (w 0x723d9c86d0039 0x21c400e47b990f2 0x1ef6428801c8f77 0x723e5c7cb0039) (w 0x6c1c9401d8fd2 0x1fa640683928037 0xe4a008c0110725 0x209c3f44017802e)))) (q (q (q (w 0x151e0a985468727 0x1e4a3b5c1430ed5 0x202c1804793904a 0xc460a983108603) (w 0x150a3bfc14b0efd 0x20043cc45438296 0x1e7640e879c8f33 0x1e8a3d0c8110f41)) (q (w 0x20cc3d347a3905e 0x1ece40a87b28f4f 0x1eea3dcc8210f71 0x20143de47bb9032) (w 0x1f0e3e187ca8f7b 0x23fa00ec7e10039 0x2c32747cb870a 0x1fa631c82648c9f))) (q (q (w 0x15aa404c15b14ad 0x1562406c6c50b9a 0x24ec130482782b6 0x1fea428c15b1073) (w 0x2632434c2b70572 0x220a436c249048e 0x235400880170036 0x21d6342858c90e3)) (q (w 0x8f416a4879832a 0x1b54367862f0d56 0x21fe2da86670bae 0xbe2443c1ff0da5) (w 0xadc17f488b85ce 0x24ee15b888a91ff 0x189a52bc33b10b5 0x1c6a559c5b10bee)))))))) (q (q (q (q (q (q (q (w 0x111c2258403067a 0x13ec27a877c956b 0x2ae62d088c6956f 0x1f9255dc5a11121) (w 0x14ca55ec2b9057e 0x2b062858abf87d2 0x2312561c5a110b1 0x6542c44ac58b42)) (q (w 0x1514564c5f7158f 0x1b52565c6810b6a 0xc4c21d4acd89aa 0x154c31886bc959f) (w 0xffc1fe898a95a3 0x2b56066842095a7 0x98a56bc0cd0211 0x6244c64ad992ba))) (q (q (w 0x1a9c37b498d830e 0x255e271895695b7 0x42256ec65308c5 0x139428d4adf8192) (w 0x51c0a281a895c3 0x22e045801695c7 0x146a572c49b0835 0x2ba624d8ae789c6)) (q (w 0x254a575c67f15b5 0x126c5704aed8932 0x2bc6077810295df 0x14344384af3818a) (w 0x28e457583d315eb 0x5541394af78cfe 0x93457dc0bf15f3 0x21cc20f855515fb)))) (q (q (q (w 0x2bfe18383030612 0x1da2580c6ab0da5 0x1cba3b4c2c5039a 0x127c5734b038012) (w 0x2c161d6808495cf 0x9cc583c03b065d 0x1b5421d86550756 0x19ac26a80e50da6)) (q (w 0x39421b4b09880a 0x2c3633584d51617 0x2bdc587c3af0da5 0x1c8257bc6a71256) (w 0xc641b64b118182 0x5c3d34b1380e6 0x107258ac8dd0022 0x3cc0834b178932))) (q (q (w 0x206a58dc0631633 0x2c760a2814b0aa6 0x1e9a4c8c0bf1321 0x1afc46b4b1f81fa) (w 0x10da590c5bd0b86 0xd41974b23817e 0x4b421d8b25875a 0x1af2593c67101ca)) (q (w 0x1a843604b298b86 0x2cb633f86fc9657 0x1b7a538c0fd14e1 0x106a597c209041a) (w 0x1b8a598c3070606 0x262a599c209041a 0x2fc0844b3581e6 0x2be61268af8966f))))) (q (q (q (q (w 0x6aa59cc24d04e5 0x2cee0318107008e 0x2cf63af87a50ba9 0x2cfe2de81e90736) (w 0x2cc459f83fd132d 0x2cfe28f851b0776 0x2cfc5a0c3191341 0x2d0e03481aa967f)) (q (w 0x7a459ec5bd1679 0x2d1e38f8756968b 0x1e225a4c0290ab1 0x7a42ea47898ebe) (w 0x2d3638089889697 0x27aa5a7c0290211 0xb225a8c3050606 0x17042a94b538336))) (q (q (w 0x7a42728b3c96ab 0x1c045754b5796a2 0x170418e898a96b3 0x2ce40aa85530ab2) (w 0x4bc07982f90556 0x2d4c4684b5b8cd6 0xb225a9c14f11ba 0x8760a785c7043a)) (q (w 0x2d5c58e84e516b5 0x42408380bf014e 0xeec03983e116a2 0x1b7a5abc51f0a36) (w 0x3ec3d14b5d8be6 0x139459a4b5f81fa 0x119c19989eb063a 0x42408380a701da)))) (q (q (q (w 0x235c1dd807307c2 0x19fc2028885105a 0x226c27884df11c6 0x2cfc28f851b16ae) (w 0x2d5e3ae837e967f 0x2ca25b0c15d0355 0x5140d54b298b7a 0x79c3624b63828e)) (q (w 0x26825b3c5d116cb 0x2d8a5b4c5cf063e 0xac45954b6380e6 0x2ca457789349657) (w 0x2cac598851f0776 0x2da45b3822916c6 0xe5c50286bc96d7 0x139449a4b6d8b9e))) (q (q (w 0x2db41dd8b2916a2 0x2d8c5b6cb2b0a3e 0x3625b3cb670452 0x2d9c59f4b039606) (w 0x1242bc4b3f8a36 0x8341038a9696cf 0x1a4068810896df 0x2dce2a0855296e3)) (q (w 0x2dd61e083c50ae5 0x1c8a5a7c069169d 0x5740848107014e 0x11c5b34b77834e) (w 0x1d6e38d875a96cf 0x18b25bcc39b1695 0x15042a84b7b8bee 0x2dfe03981aa96fb)))))) (q (q (q (q (q (w 0x2d0a5a4c15d1691 0x1e943d6871516ee 0x2e061ee87809687 0x2dda5c1c0ef0e31) (w 0xe842ac4b779636 0x30425b4b85873a 0x1d8c38d8797018a 0x19543694b878f02)) (q (w 0xe845a24b8984e6 0xb843d78b5c9717 0x18c42e089350ec2 0x2d765c2855316e6) (w 0x16f45a587550f59 0x170c2df86dc971b 0x126c24f80d8971f 0x2e4e31886dc9723))) (q (q (w 0x1cbc5c883dd1269 0xaac17c82e1039a 0x42405f80a71672 0x5140d3815d020e) (w 0x8b4114825902aa 0x7365c7851d0732 0x2e345c582e112ad 0x2dcc31889f2972b)) (q (w 0x2e565c78b950aa6 0xb843188b8d0aa5 0x2e541de86e30dba 0x7345b18b958732) (w 0x2cfc33584f10a3a 0xdaa5cbc22d0452 0xdb25cccb870092 0x41c0848b99073a)))) (q (q (q (w 0x2e2c5ae81a702ba 0x8a428b847b09da 0x2d7641688d7045a 0x2e6617086a50dc1) (w 0x24d42a883bd1725 0x2ba420c8b99171a 0x73408486711136 0x14741cc8b95034e)) (q (w 0x2e5c46b882d16ba 0x7361168229167e 0x2e345aec4f11731 0xc0c18483710aa2) (w 0x8a411681cd100e 0x2e4e0798b02839b 0x2e5605384a30956 0x11ec5c58b491669))) (q (q (w 0x82c09c4b97814e 0xe842a841398412 0x2e263358b888417 0x235a3cac795096d) (w 0x2fc5cb8b8b16b6 0x11ec0838109014e 0x2e2e2a08b6696b7 0x69c59f84ef16b5)) (q (w 0x2e5e202843a96b7 0xdfc46b870111b5 0x2ddc004872f1722 0x29c0ae82591636) (w 0x2e6e0d381070212 0xa145a9821d1471 0x2e2415582f905ba 0x19fc1a98577049a))))) (q (q (q (q (w 0x170446b88db0aa2 0x2d2c2fa8b9106fe 0x245a187b70e5e 0x9645cd8b1b16ee) (w 0x68c0aa82290932 0x29c05f80ed02ba 0x15de0d381070212 0xb7c17c8295026d)) (q (w 0xa5658d871b0e9e 0x14742bb837b077e 0x8a40e68b3f16b6 0x424053815d045a) (w 0x4245ca81a7020e 0x9640d3815d020e 0x2dcc0c6437b967e 0x1c643d687431696))) (q (q (w 0x6ac08480a70e46 0x27345c28b3b00e6 0x1d040c645778452 0x15545a585410f4a) (w 0x1a45a781ab0ab2 0xdec59d8b850aee 0x1b3a1bdc229167e 0x19ac38086a70b9a)) (q (w 0x20b44188b1d0aef 0x22242bb85508e5f 0xdec1818309110a 0x2cfc24c81cd0e5e) (w 0xdee039836a839b 0x13b428e83bd0db9 0x1cbe2de8b548aef 0x1d062e881e70d7d)))) (q (q (q (w 0x2b3a5a1c2e105f1 0x2d4e338840501ca 0x52c40787df0aaa 0x153c1b64b55828a) (w 0x2dde50286be96b7 0x41c08480a71725 0x2d5412c81a702ba 0x126425284ad16a2)) (q (w 0x2e4e0538b029723 0xa545cac3bf0a39 0xa56391837f09de 0x15625cdc03b0615) (w 0x10145854b9d8d76 0x2e860778294973f 0x2d545a8849d0952 0x1cbc24c84a5095a))) (q (q (w 0xb7c3a54ba39676 0x1aec0c682f90e86 0x6ac2aa85590a82 0x2e8c3978069169e) (w 0x126425284ad16aa 0xb7c17c4ba39676 0xefc0994ba58562 0x2e9449a84ef0a3a)) (q (w 0x1a458180a9077f 0x9645d181070206 0x2d545a8849d0952 0x1cbc24c84a5095a) (w 0x2e44114822d1676 0xdb20e6cb3f039a 0x26543a04b3f87ca 0x1bac28947418ba2))))))) (q (q (q (q (q (q (w 0x1a1c126828508ce 0x6142dc862f0c52 0x15bc1c083850756 0x9c1a2832f0356) (w 0x1245c98777003e 0x41c084878101da 0xda41ed83dd0666 0x2e5c189807306da)) (q (w 0x1fc4338840501ca 0x12a424e84ad1122 0x68412c8515094a 0x21cc40d88bf044e) (w 0x24d200fc499039a 0xb9c1ca83dd12ae 0x1cc1b684f11732 0xec18988c7065e))) (q (q (w 0x2c241398b970e02 0x206c45f82d101ca 0xa52375c66b10e6 0x1cc08480a70192) (w 0xa56439881b117e 0xdac39b83dd0ebd 0x18c0248b3b02ce 0x12ac4e682950002)) (q (w 0x8b437587f1093e 0x21cc45f82590452 0x42214ac24d0932 0x1bae0318b3b15f6) (w 0x21cc40d88bf1741 0x8b437589cd16e2 0x126c251866b0452 0x231425387f105a2)))) (q (q (q (w 0x105c31e4995849a 0xa544ca889095f7 0x7e0e6801f118a 0xf841b48b4f0645) (w 0x1014233833300e6 0x3b44e642959122 0x59c59d8722932b 0x41c0848b4f014e)) (q (w 0x1dcc03983690e7e 0x265423382950666 0x21cc40d82590d0e 0x6aa14ac891080a) (w 0x8b414a4b09804e 0x314057841c852b 0x1cec0b38b3a969f 0x2d563a9874f0e42))) (q (q (w 0xaac575893f0da1 0x231c17c86a70e02 0x230440e84f1025e 0x2cac462866b09be) (w 0x22fc12c8b4f16aa 0x27345b888731036 0x137c14a822d0452 0x1e7214ac51b0a3e)) (q (w 0x24fe008801b002e 0x2d925a7c5d30d79 0x7c14a4b5583d2 0xf7428e401f839a) (w 0x2b8c49a812f039b 0xa5617f82fd0522 0xa525b2c5f70df9 0xefa14ac2fd05c6))))) (q (q (q (q (w 0x18c58180a905c6 0xa54083810300d2 0xaf417e8ae304b2 0xc4c5cb429585fe) (w 0x1fd45a98550877f 0x1aec14a85c1112a 0x1264254849d095a 0x1a40d7429585fe)) (q (w 0x2d4414a4b5382ba 0xb140608af0852b 0x1c7c3a987650e42 0x2e4603981ae95e3) (w 0x2b8c58d8af102b2 0x2d4c17f82fd0522 0x2e8605f89e695e3 0x1cbc33581551672))) (q (q (w 0xb8c17e4ba391ae 0x2e9c5a88af0974f 0xaac12c82951746 0x2e0c3a1429585fe) (w 0x10640818b3b031a 0x7bc0d4855916e6 0xa44571876902b2 0x2bc625384a516a6)) (q (w 0x1c5408180ad0c79 0x1d9420c84150dd6 0xb142a8866b049a 0x170c0e285c111ae) (w 0x2b8c12c8af10b7a 0x12945a982910556 0x19ac57f41c5894e 0x1c043694415910a)))) (q (q (q (w 0x19ac571c6a70ecb 0x105417181c495e3 0x129417f82fd0556 0x6ba0e2c01f052a) (w 0x44a14ac10915fa 0x296c0bf812b001a 0x1014072843a882b 0x2bfe0a68b9a95fb)) (q (w 0x117a59dc12f0205 0x4bc28d4b5189be 0x2e0e03982fd020e 0x2e6e1cb839b1341) (w 0x2b4a5a8c33316a1 0x2cc420d85bd008e 0xf744d08107035a 0x424068836d1736))) (q (q (w 0x1cc18c81af028a 0x2ea634d86fc9747 0x7160e2801f1705 0x15425c1c7450319) (w 0x1b7a5d5c5bd0b82 0x13941bf4bad8d4a 0x2ec62fe8988975f 0xb3c5d9c5df1255)) (q (w 0x6141424bb58cd6 0x41c0d6864701da 0x19fc03982dd052a 0x7c17e82ff0556) (w 0x2edc17388c6976f 0x7e0e2801f05fa 0x7161cb839b11e1 0x2bbc58d8af31315)))))) (q (q (q (q (q (w 0x1eac2e94bb796e2 0x1edc2f94bb98efa 0x1f42ef82029777 0x2efe24c89f0977b) (w 0x2f0637e828308cd 0x146a5e1c5cd0c5d 0x169c00f4bc5894a 0x6145b08718803f)) (q (w 0x17dc1a285910eea 0x1b025b0c3330ade 0xbfc5a5849f0d3e 0x1c8c15587ad06fe) (w 0x5540ae8b391726 0x228c2a085510aaa 0x1241dc83e116c2 0x193432b836906da))) (q (q (w 0x19c421a84370626 0x21ac40982590826 0x29c05f85a3114a 0xf741f08bb696c3) (w 0xdfa5dbc5a31626 0x29c5c9872315ce 0x150427889f2978f 0x2d4c2aa822d0c62)) (q (w 0xee41f08bc702ba 0x22b41b4836d0092 0x223421a8b610626 0x41c08480bf176e) (w 0x96428a847500e6 0x168c452886b1026 0xb225b0c01f1142 0x8b45b64bb78bfe)))) (q (q (q (w 0x2f1e2d1851b0452 0x394107897f1671 0xaac15e87ed16da 0x2f1c17f82fd1476) (w 0x2d0e1588b4292ff 0x2db6114822d0ea5 0x2f1e07282d11671 0x16225e4c2e505f9)) (q (w 0x25fa5e5c5fb0336 0x19c42d1851b1026 0x229c4a88ada92ff 0x2ed43408701102a) (w 0x25fc5e6c8ab0e02 0x2d8424c851b09be 0x2ed24bfc01f1142 0x2dac5e64bcf8e02))) (q (q (w 0x137c4bf888d1746 0x168c5b084990a36 0x22b24bfc01f1142 0x7c5b0897f177e) (w 0x4400b87b2803f 0x1bd24bfc8a70036 0x145c1b64b618d02 0x24404e4b6b80e6)) (q (w 0x2e8e089801300ee 0x7c41c083850fb2 0xf6c1f281cf03a6 0xdb4095817f065e) (w 0x68459c8a5b0076 0x19c40398afd0626 0x126425687f901ca 0x7c25288991152))))) (q (q (q (q (w 0x8b45d28934979b 0x220446982051052 0x12742548b6b039a 0x1fe43388afd0626) (w 0x22644548499095a 0xaac50482ff094a 0x20ac25687f9179a 0x3625b5c01f11aa)) (q (w 0x2cac49a4bcd814e 0x234c41483e109ca 0x7c11682291102 0x24d25e8c51f0776) (w 0xbfc15882bd174e 0x139444088d31052 0x147c1f0851f0776 0x2dac28d801f17a2))) (q (q (w 0x2f4632886fc96d7 0x230a5e9c4f111c1 0x2dae00f8b6b0b4a 0x2f563438a7108c1) (w 0x1c045da89510ded 0x28f414a4bd78d4e 0x28f62028466852b 0x20ac26f8bd717a5)) (q (w 0x1a1c5b588df11aa 0x2bda5e9c01f1152 0x2ed44a88a39176e 0x237c46a882b0e02) (w 0xbe257bc687122a 0xb8425b8bb5855e 0x2ede3af89350f22 0xda25ecc1850355)))) (q (q (q (w 0x1fe457e8bdb8626 0xe641ee8bb7093e 0x20a423383330a3a 0x169448a888111a6) (w 0x2bdc47086871186 0x104c11682290932 0xe045834bdd880a 0x39457e851304e6)) (q (w 0x11e424f87f905a2 0x14741cc83dd176e 0x20a428a841317ba 0x245446f888111a6) (w 0x8b44ec8499049a 0x1cc57b88e10452 0x4245b88b8695ef 0x147416883dd0dd6))) (q (q (w 0x128c253849b0ff2 0x234c4148af71132 0x169448a88df1102 0xa5412680731186) (w 0x1cc46185a5122a 0x1bae5cc8934852b 0x146a48ac3fd0835 0x2dac4548bd3052a)) (q (w 0xb9c371401f803e 0x2bde35586d6852b 0x79c2a986310d85 0xda2361c1e903ca) (w 0x5545ec4b07863a 0x2ede199845e96d7 0x10dc21c83a9065d 0x2f7600680df17a7))))))))) (q (q (q (q (q (q (q (q (w 0x163a00fc289003d 0x2dc438d4bdf8bf6 0x146a58dcb1b15e6 0x5c57f4be18932) (w 0x2f96008832e97c7 0x2f9e21b84390752 0x2fa627684e30ef9 0x2fae27684e30f01)) (q (w 0x2e22572c3fd15c9 0x6c58a4bed85a2 0x68c2aa4b1591ba 0x1014235843697df) (w 0x2fce38289ba97e3 0x147a5fac6ff1255 0x1bcc46e43e387c6 0x119a5fbc5c70b96))) (q (q (w 0x2fee0768bf98666 0x2ff623386570b19 0x2ffe07280e70039 0x2ffa600c0df0619) (w 0x17242a34bff81be 0x2c3e5878bf48a8f 0xc3a601c0fd08bd 0x1a7436e4c05881a)) (q (w 0x30262fe89c2980f 0x302e2ee84d11211 0x303652d865b04e5 0x18a24c0c6751301) (w 0x7c41d1865d0dca 0x5fc197853f0b9a 0x55401d85550ab2 0x2d5c1194c0f8626)))) (q (q (q (w 0xd9428e806f0782 0x174431483db06da 0x8142ff82270b9a 0xaac50482ff16ee) (w 0x3941898c0f1672 0x21243f185a115fa 0x20044228847106e 0x126433f824d050e)) (q (w 0x101424e84a9095a 0x2cfa5abc51508ee 0xf0428e4b3f80de 0xa1c4204c0f86ca) (w 0x20ec5cf87e29823 0x12942568b57050e 0x2ea25abcc110932 0x282436089510bfe))) (q (q (w 0x210a5cfc2ab059a 0x8343148a970bee 0xb8c17e8227040e 0x1ffc42284e5126a) (w 0x17342e88c13906e 0x2e7c59c815515a2 0x211c400867f01ca 0x137c59588490b42)) (q (w 0x304e2e68c12982b 0x28ec15f86c30d8a 0x147c1ed851b1656 0x268415e8c128d87) (w 0x305441d8319141a 0xf741f086c30fc6 0x2cac28f851b07b6 0x7c14388490b42))))) (q (q (q (q (w 0x304e39f81628d87 0x7ac2a8837f063a 0x2b4436286310d3e 0x2d5c3614ad18d7a) (w 0x7c60885150e26 0x2d5e1ee8c0e8d87 0xbfc17c82090465 0x2ce2607c5d10d76)) (q (w 0x15645bb81550556 0x2d5c1bf875d181e 0x39457e8313167e 0x12a424e883b0fc6) (w 0x211424c84a5095a 0xe145d1475d906e 0xcbc0e781d30702 0x2bf4095803b02fe))) (q (q (w 0x41a5d1ca5b01ca 0xc741af8109179a 0x2940458798979b 0x1ac032809d0e46) (w 0x20dc3ff884700be 0xda407983448117 0x27140b9808b020e 0x2f342aa853f0cba)) (q (w 0x24d43998775040a 0x1304272837f0ec2 0x55452d8ba309a6 0x104c20280e51672) (w 0x2114400867f04b2 0xf841ee88370ffe 0x45400f83e50f8a 0x1cce03281068117)))) (q (q (q (w 0x3441fe8ad3166a 0xc64210841b018a 0x19fc5cf808a966b 0x2cac4238801049a) (w 0x96456885d109be 0xf741f08b351076 0x20dc3ae851b0a3e 0x22e00f88450ffe)) (q (w 0xbe427282091269 0x22c3f18a3b057e 0xf741f08ad10ba2 0x1d74595851f0a36) (w 0x1ffc41b85b90ade 0x7c12c8287108a 0x1b0c31086230b26 0x7c60885150e26))) (q (q (w 0x8ae1158ba68117 0xbf2310c2bd05fd 0x173c2a846c396de 0x2cc4433475d862e) (w 0x2cd61d5832e95a3 0x14725cfc1550381 0x42a5d1c3dd09de 0x2dd428e410b8152)) (q (w 0x2f363b887aa974f 0x23c62e7831f11e1 0x15ca5a3cb470465 0x2e9c607c3bd0772) (w 0x30563d785f4974f 0x305e182830306c9 0x3066050802d013d 0x306e2d885f70c51)))))) (q (q (q (q (q (w 0x1172117c22f05fd 0x7b40b14c1d8a1a 0x2b262d88ac8983f 0x308619080d10841) (w 0x1b6c2c3834d0b11 0xae435f434d8cea 0x30961e7834e9847 0x116c4df457f8afe)) (q (w 0x1472613c05b079a 0xb40424c2987ca 0x10e2016c09f0142 0x1a0451c40a18cc6) (w 0x30b626f86e09857 0x1972617c70f0d9d 0x131c21a4c318822 0x199c2eb86ce9867))) (q (q (w 0x1bca61bc6a9186b 0xc641b44c398afe 0x30f62e685509877 0xd3a61fc5df0da9) (w 0x118c620c461079a 0x210a621c679081a 0xf440484c458b36 0x31262f286d6988f)) (q (w 0x159253aca7511c9 0x1622625c5db02ea 0x1472626c58704ee 0x15142b24c4f89d6) (w 0x16ac2a289e298a3 0x3156202846298a7 0x1e6206dc0db0f31 0x29a262bc0e701be)))) (q (q (q (w 0xf6c3154c59833a 0x2b5618c8ad498b7 0x19dc2d585451899 0x317e0f68b3c98bb) (w 0x2ad407880f70e45 0x1e02630c78106fe 0x2b6a631c1630e76 0x11a449c4c658cea)) (q (w 0x319e26386d49273 0x36a634c0fd18a9 0x138428d40db81c2 0xbfa636c49d18d7) (w 0x1f225aac2bd16aa 0xf6c1fa836700de 0x11221b3c303060a 0xc1c18289550202))) (q (q (w 0x34c20f4c6f8606 0x1972638c303060e 0x31d63308c738a8a 0x31de2198039086d) (w 0x12945984c798cc6 0x31f6065810298f7 0x28b263fc7110a65 0x16842a84c8189d2)) (q (w 0xc0c2e685d710e6 0xfd429c4c838612 0x2d92643c70f190b 0xfcc1da4b658cfa) (w 0x322e2d185549913 0x1122545c67d1515 0x1be2646c307060a 0xc02647c5fd0a16))))) (q (q (q (q (w 0x2a0a648c01b0022 0x169c1b44a838cce 0x325618183051927 0xc24181815b1915) (w 0x325e34e863c9917 0x325264cc1fb02f5 0x158421d4c9580e6 0x19a426a86d69937)) (q (w 0x327e3348aa4993b 0x328624c85dd0d9d 0x118a651c3eb0a75 0x1182652c461079a) (w 0x144a653c67908d6 0x3192654c463079a 0x19dc34c4c658dfe 0x197c2378aa49957))) (q (q (w 0x10dc1d48438995b 0x32c62878ca6995f 0x2962659c5fd0df1 0x8c417e4cb5847a) (w 0x19dc2d78698996f 0x32ae2d58caa9973 0x118265dc5b30d31 0x117a65ec45d00b6)) (q (w 0x11ac65e4cbf8692 0x702660c679080a 0x25e2661c05f0482 0xcb24bcc65f0cf2) (w 0x1c4434c4cc59292 0x15a2663c67908da 0x1642314cc9865a 0x33361f7853c9997)))) (q (q (q (w 0x15921a6c5f70699 0x157434c4ccf84d6 0x15764828c330c9a 0x33462eb85dd065d) (w 0x18b2669c06f020d 0xf942f587c90482 0xc141b2857307b6 0x9ca66ac3090606)) (q (w 0x194c65e41bd837a 0x65c5494cd78c92 0x14242994cd98696 0x3376204843699b7) (w 0x324643e80171921 0x256266fc2170c55 0xc141b449598a06 0x1ab424b4ce18606))) (q (q (w 0xc1c64b4ce38a0a 0x194c3674c978612 0x19a41d183a70866 0x33962058cbc874f) (w 0x28a673c2b904c1 0x24ba674c3f300fe 0x325441b4ceb85a2 0x2d1a677c5b519db)) (q (w 0x1472403c87b100e 0x5542b34b4789be 0x33ce300862699e3 0x18b267ac1a10b71) (w 0xd3c22e4cf78bfa 0xc0c2ca855099f3 0xb741424cfb8612 0x33fe205846099fb))))))) (q (q (q (q (q (q (w 0x195c2b48c990ac5 0x176c2b34d018c8a 0x249e33389269a07 0x24ba682c4fd0889) (w 0x1a1c1424d078e1e 0x175c38086ce9a13 0x17d2685c6670d4e 0x19a42194d0d8422)) (q (w 0x1c0c4844d0f898e 0xe142894d11898e 0x345624c86d69a27 0x1bca68bc23105e9) (w 0x142c5d84d198a12 0x346e2cd85729763 0x112268ec5db0ac9 0xc1c182886b01ea))) (q (q (w 0x32443588a509a3f 0x5b41928aff03c2 0x21f440585650ac6 0x26946484d218cda) (w 0x34842ed85d903c2 0x16241a3834b0bf6 0x202c2a2866d1526 0x16c4202868710fa)) (q (w 0x9045cf49a5832a 0x17c03787c90aaa 0x269443985a119c2 0xc2418185b1032a) (w 0x1c4a4d2cc95106e 0x7b431585d50d6a 0xc0c67d85550b9a 0xdc634483710612)))) (q (q (q (w 0x33543148c830e25 0x1b6c1b8887319de 0x1d243c287b70bea 0x8441ed818b0e86) (w 0x15e460b82410bd6 0x338403787c90ae6 0x20dc4d288770b36 0xc14234886f192a)) (q (w 0x1a24184800506ee 0xa1c67643719a3e 0xdc44338c71109e 0x1e16168827286e3) (w 0x30224d2c2b905f1 0x2e7e384838107d2 0x5c008801b0f41 0xd2c6024c09912e))) (q (q (w 0x3016341845f08c2 0xb2c2fd82370c4d 0xfec2244c178daa 0x324633e85869907) (w 0x16242c58683137d 0xe8423d837e99ab 0x33be34289a299db 0x163e2fb867d0b1d)) (q (w 0x5ea490c46f1241 0x278c0fb8d1f8076 0x24bc36786510aca 0x62a690c70b0bae) (w 0x348e2b985790422 0x2bda692c54510f1 0x1c8a57bc1e10596 0x2832693c0c701ae))))) (q (q (q (q (w 0x102c4ac4d29894a 0x254461549598976 0x7fc14c81e09857 0x98a695c6d30d9e) (w 0x102c60e486d90da 0x3d42234c1d8cfe 0x3492697c3fb1a5b 0x5246734d258b5a)) (q (w 0x34ce4018d31828a 0x25b627e82e712d9 0x34d65b182870ffd 0x155269bc2bf05f1) (w 0xaac4454d398632 0x2c762e68b1c9a77 0x29da4b6c0f512d9 0x17342a94a778336))) (q (q (w 0x345668a841a9a7b 0x20a414385a70ffd 0x24a42234d3f8512 0x34d669f8d349253) (w 0x1daa69fc5dd1255 0x1dae00880170036 0x28e26a0c1751445 0xd926a1c5f70cfa)) (q (w 0x2c1974d45873e 0x35261d5832c9a8f 0x352e34e84e90db9 0x2f7a6a6c4a51215) (w 0xf1c66a4bdf8322 0xf3c4df458b8b16 0x34ca6a8c5891a9f 0x354443c4d339a6a)))) (q (q (q (w 0x2d8e2d38b629aa7 0x200a6aac0bf04c9 0x28d26abcd351462 0xaac4a94a358932) (w 0x5140a482649ab3 0x1b4a6adcd351006 0x194c21d4d5d899e 0x160e05f85829abf)) (q (w 0x12da6b0c3c90a79 0x18cc4bb4d638732 0x29da6b2c5770772 0xf6c28e4a778d0a) (w 0x1f7c26a87649acf 0x99413080cb0556 0x5244b688310d4e 0x355c4078669028a))) (q (q (w 0x34d44018d33105a 0xd362d7834c8ecb 0x20c632f8d331059 0x1f7a6b4c27d0ded) (w 0x20b415b80bf0846 0x524698826104ca 0x20c469a8803028a 0x355c407846b080a)) (q (w 0x1daa211c7651026 0xaac576476b9046 0x18bc1e5860a9063 0xaac1304aed8c4e) (w 0x35ae01d832c9a63 0x200c26a8a31101d 0xe8c3b54d6d9a6a 0x8dc313862f0c02)))))) (q (q (q (q (q (w 0x15942b1803b02f6 0x194435482d30596 0x50c2eb8c35125e 0x35b43338d351046) (w 0x5140a48d308287 0x155a411cd351006 0x1014334843b0626 0x356c05f80d3101e)) (q (w 0x1d94409814b028a 0x1b542e68d351006 0x35b40a1881b1046 0x17741f7862e8287) (w 0x1f7c0658d5a8aaf 0x50e69a88030286 0x101433484691549 0x1b544978b1c9047))) (q (q (w 0xaac40787df09aa 0x9941308a310196 0x50c2c981450292 0x28e20a1cd351006) (w 0x50c4164aa58bfe 0x19b459241439a66 0x2c7621b812d086a 0x2c9669987011059)) (q (w 0xd1c6924d318286 0x2e5c35483250ed6 0x204c6b685d70dae 0x1c4c6b7c66d0eca) (w 0x168440f881b1a62 0x2fc13082ab0b36 0x204c518880f08d2 0x99406587df0eca)))) (q (q (q (w 0x20a40a18b630ffe 0x200c0a281490846 0x108c3894d319a6a 0x1d9440984690286) (w 0x35ce2f589f89ae3 0x200c5188d71101d 0xfb43144d719a6a 0x15d435485eb0ed6)) (q (w 0xc94120881f193a 0x1f042da8d6f0bae 0xc4c2aa8b3f1036 0x35c46b68669172e) (w 0x984155814b028e 0x99406587df017e 0x11a440b81450292 0x2d8c3ff8a31101e))) (q (q (w 0x34d440184231052 0x2c9469887651026 0x250c41641438286 0x203c3ef84051a66) (w 0x204c05f8d570196 0x34d440181430eca 0xc242a141439ab6 0x51e184877e828b)) (q (w 0x2fc20a4c65f17e9 0x1014653414b8cc6 0x150e3808d428847 0x2bf23b2c7091581) (w 0x165454f476b8ce2 0x1f062ca8a968eff 0x31323efc5951715 0x19f456447ff8cee))))) (q (q (q (q (w 0x203e2028cb09007 0x31d21d3c3a5074d 0x1a1c63448138cee 0x206e2de8cec902f) (w 0x1f2a40fc5b117bd 0x16545b947cb897e 0x20b63388bdc9053 0x310a478c4af11e1)) (q (w 0x1a9c5874a318026 0x2b061c68b9e953f 0x2f5a564c5a51625 0x19846904afd8d02) (w 0x1d060f28740961f 0x305a589c6871781 0x10244164b258b62 0x2a7e37f8a9e905b))) (q (q (w 0x2e6a5b1c4af16d1 0x16cc5874b698732 0x71625781c4961f 0x2e2e2ce85a31179) (w 0x2e6e24d84a306fd 0x2c424cdc5411335 0x33aa588c1430192 0x194c64d4b9f899e)) (q (w 0x135436986d51712 0x2f8a5e0c0e505a2 0xec59a4bd78036 0x2e2436a86530876) (w 0x135407282d1127a 0x169c6224bdd8cd2 0x2f8e2ca899a97bf 0x21444cb8831104d)))) (q (q (q (w 0x1ec42fa48318b42 0x2fd60b0826497e3 0x305e0c480630355 0x3212621c7031311) (w 0x8fc3174c458e12 0x2c5c3674c4d8bbe 0x1aa4261893c962f 0x2a0c328856498d3)) (q (w 0x32161fd899698eb 0x35aa64dc3ab0da9 0x349c5cd4ca78752 0x32c60a18997083e) (w 0x33ae20180f10891 0x11cc29b4ced8676 0x8cc403875a9a43 0x157c197475b8286))) (q (q (w 0x15ca698ccaf0076 0x34d62a08d338676 0x197249fc8c1127d 0x355e3538d438d02) (w 0x356e2ef82cf0da9 0x35b625d84cb127d 0x17fc0ff8d2b1555 0x177449f85051312)) (q (w 0x2ec46b6892d0d9e 0x35b6353881d1182 0x111a6b7c0430315 0x168c4264d7181e2) (w 0x3c41a0898a9aeb 0x262e0a188ef088a 0x30026bbc33b0891 0x27b420d4c0181ce)))))))) (q (q (q (q (q (q (q (w 0x7940b349ed895e 0x13c427588ac9af3 0x1ba4372865c9af7 0x15440f685d48dcb) (w 0x14da374c6370aaa 0x1bfc4c44d619ac2 0x35fe26786d69afb 0x360633f850908cd)) (q (w 0x360e1f784cd0a71 0x1b026c2c4691a1d 0x14422f4d87857a 0x13cc36e4d89809e) (w 0x13f44944d8b8d46 0x13d4223492981ea 0x13e449a4d8d81ea 0xd926c7c14309e6))) (q (q (w 0x91c47a4d918b42 0xfc41f5801091eb 0x190c32b843a9b27 0x14741cc851a9b2b) (w 0x27ce0a189f29b2f 0x2632539c14314e5 0x50c38a498d8286 0x260a180088e2b)) (q (w 0x2b4a38cc1430e31 0x50c3914ad38286 0x1c6e0a1871a8e47 0x1d4a390c1430e41) (w 0x50c3aa47538286 0x1d3e0a1874e8eab 0x1d2a38fc1430e3d 0x50c55a474b8286)))) (q (q (q (w 0x1bae0a186ea956b 0x2db249ac1431269 0x50c3b44b6d8286 0x2c6e0a18b1a8ed3) (w 0x2c0a5c3c143170d 0x50c5c94b038286 0x2e360a18b8c9727 0x21b2630c14318c1)) (q (w 0x50c693486d8286 0x349e1ee89348287 0x1e5a6ccc0dd0f31 0x358e6b18d9b8ec6) (w 0x62a6cec7210ea5 0x29c5b387210e8e 0x29c05481349b3f 0x17cc38d87b0826b))) (q (q (w 0x23944bb83c3067a 0x3e607c84469b43 0x15140ca85ad0b11 0x27e611389f89b47) (w 0x3696450815b1079 0xcc6d3c1130255 0x18a2019c00d006e 0x62a6d4c1fb03e2)) (q (w 0x35f26d5c74f0e8a 0x5c3dd4dad8cea 0x36be45a801b0022 0xd926d8c72306fd) (w 0x11826d9c3dd066a 0x36d6206868701f6 0x136a64dc3a91935 0x136e36886d50d52))))) (q (q (q (q (w 0x1a8434f85cf1269 0x25aa6dbc6c10d8a 0x18fc367496b8caa 0x34c06587ea9b73) (w 0x27ee0a789fa9b77 0x1e463af87910965 0x36f6602834f08bd 0xb520bbc1770acd)) (q (w 0x21b26dfc1cf03b2 0x99c07b802303ca 0x1c6a6e0c1030212 0x37163a78dc381e6) (w 0x1a0c0cb834b0b19 0x139c27087809b8f 0x372e10685f29b93 0x187a6e6c9510df9))) (q (q (w 0xc546d8461f856e 0x374631c89b89b9f 0x56c4f24dd384ca 0x172c33386d09bab) (w 0x35ac2b24dd78b8a 0x17242e283870ac6 0x368e3428da29bb3 0x2b1a6edc5671181)) (q (w 0x16a42c44ac78d0a 0x377e0ad81ae9bbb 0x17142e5866b0da1 0x12646ea893e9bc3) (w 0xe341c386d51bae 0x29ca1c8c5c50722 0x375636f88ed09ee 0x14626ebc0d30209)))) (q (q (q (w 0x101467c4de389e2 0x2d826f2c6791982 0xe426f3c5c70b96 0x378444b885f01a6) (w 0x19721c8c5c518ce 0x17242e584050d0e 0x37a6338824d1bc3 0x161a6f5c67d0de9)) (q (w 0x29744234ded8d0a 0x16240c281951bdf 0x37c62e485c70d0a 0x2eea6f9c69d0d79) (w 0xccc5174bbb8eaa 0x32743fb4a2f850a 0x197c3674df591b2 0x158a6fbc5c50b96))) (q (q (w 0x7546fcc5651a3e 0x147a6fdc5c90b8a 0xfd43124dfd8932 0x171c3ff88b50e22) (w 0x225a6ffc5c90b8a 0xfe41fd865d0ce2 0x37c2700c5c90b96 0x235442382270b4e)) (q (w 0x76c0ea82431bfe 0xc4c18c8dda9be3 0x2cc1864ddb8b8a 0x377c42f40b38072) (w 0x37fe4608227003e 0x89c284898311b9 0x380c4c18bf69c07 0x89c0398dff116a)))))) (q (q (q (q (q (w 0x16a43118593108e 0x37c621f86851be2 0xb6e23482db112d 0x37c445389d1108d) (w 0x37fe26485389be3 0x17142e586690d9d 0x23040b485649c07 0x17242e281df03b6)) (q (w 0x17242e38ac682d3 0x2b1e23689be83bf 0x31da6c2c4051b09 0x38162638669080a) (w 0x37c40efc5b103bd 0xadc15c8df49be3 0x37d62e285cb0556 0x381e4c2868111b9))) (q (q (w 0x159251aca350dad 0xae446c86670376 0x6ee2e485c5136a 0x38266fa80d3112d) (w 0x40c5d387df15a5 0xc8418f8e09083a 0x15042ca887d0b76 0x37d444b8df11196)) (q (w 0x35fc45a86d70932 0xaac2e282b911b2 0x382615b87f70b96 0x1554705c25f0841) (w 0x172c36b84991c12 0x23042a085950b8a 0x23641558df11196 0x38266fa88970572)))) (q (q (q (w 0xbf4706c0ed19f9 0x382432380d30206 0x381c1138df5112e 0x6ee11382ff0376) (w 0x6ec703c28710bd 0x230433781688377 0x3826013816282d3 0x171c2e5867f1a31)) (q (w 0x6ec14588d49a33 0xab415a87548377 0x37de6fb88d89c1f 0x384612382491319) (w 0x89c38589c711b1 0x1c6c5f54e1390be 0x1cc6ef88c09c2b 0x89c144885f1bf6))) (q (q (w 0x211c6f888cb0b3e 0xb9c55446938d26 0x386615c82669c2f 0x261a70dc66d0ac9) (w 0xbc4142498789be 0x387e15e89349c3b 0x225c710c3191335 0x217c6fd8df51182)) (q (w 0x37c44658647049a 0xbf40838e0d108e 0x1a04113807305fe 0x211c2ce898511ba) (w 0x37ee0dd8df11196 0x18924a0c2271281 0x17142e383f50e12 0x29d619d8a749c47))))) (q (q (q (q (w 0x37de24c84a51bed 0x1bcc31284df1acd 0x37ec46a86750e0a 0x261446e8e23116a) (w 0x172c0ea81bb0486 0x6ee2e281db0b8e 0x379a6fdc28910bd 0x6ee0dd86231282)) (q (w 0x188e34f84a10d79 0x171c2e582dd16c1 0xaac15c8a8496c3 0x2372542c5c50b96) (w 0x205a0ddc1bb130a 0x332a6f3c19f00ba 0x1aec3b44ccb80ba 0x389602e834e9c47))) (q (q (w 0x232a0dac1b50375 0x37ba713cdf10b36 0x6d47138227030a 0x97c17f4def8376) (w 0x38a650088d89c4f 0x164c2d98e211181 0x37bc46a8df11196 0x1082715c1b5108e)) (q (w 0xfd445a8df71bb6 0x23542e285c70c4a 0x9640bd82431bde 0x6ec0ed819f0016) (w 0x38ac0ea81b51be2 0x38a445a41d581a6 0x23540ea87110e16 0x37bc46a8dfb1bde)))) (q (q (q (w 0x23541448e1283ab 0x1a4c34c4ddb9bde 0x225c33181b50cf6 0x376c6f788d503aa) (w 0x376e2358de68d27 0x23046ed8aa1114d 0x75444b86930b66 0x76c0da81851196)) (q (w 0x37bc46a8df10376 0x6ee34e86be836b 0x6d42e285c70c4d 0x7520edc70b03ab) (w 0xae444541d58e0a 0x348c39087468d27 0xa24349885e9bb7 0x7540ed88dd11b2))) (q (q (w 0x239431b8d3283ab 0x379e0698ad883b7 0x2fda6f7c63b11c9 0x171431583db168e) (w 0x171c34a868b036a 0x273c4534bf783aa 0x1cc5fb88b51a32 0x1a5446e85b7108e)) (q (w 0x56c1304bf783aa 0x217c542888a9be3 0xf6c348894b003e 0x171434a85c70c56) (w 0x16dc42385b3036a 0xbfa4a5cbf703aa 0x8c4144885f150a 0x252c45a83f50fae))))))) (q (q (q (q (q (q (w 0x171c2db862b108e 0x1a4434a81b50b8a 0x15c1a741d583aa 0x2a1618c841e9297) (w 0x34641b5833b114d 0xe1c3eb83f700de 0xdaa1c3c3db071a 0x18f21c6c0730666)) (q (w 0x30c1248105015e 0x2be1b6831d0e36 0x15421fbcde9114d 0x37825fbc555183e) (w 0x91c1304c1f8cda 0x13b42f686dc9a33 0x11d45918dc09bef 0x18fc326867f114e))) (q (q (w 0xbe416e82090dfa 0x171c2e582b905fe 0x2c8e0ea887d0b76 0x1ad40ea808b114d) (w 0x12645918e068117 0x1ad4389851d09be 0x147c25288970a2a 0xa45c94dc183aa)) (q (w 0xdb4709c33f1bf7 0x1cc1bd81070212 0x225c5918dc1108e 0x137c24c84a5095a) (w 0x18a41ed851d0a3e 0x6d443e85c50b8e 0x166c35a85150e26 0x8ca6e0c1d511aa)))) (q (q (q (w 0x1d8426f87591852 0x36dc24c849d1646 0x15043a0875d174e 0x16ec0d085b51182) (w 0x225c2cd851510fa 0xbfc17c82091402 0x36de0ea88d50572 0x147c26f84991645)) (q (w 0x280444b85150a3a 0x16ec16f8dc49647 0x1dcc1914e2990fa 0x29c7144e2b8e46) (w 0x8b44ed81070212 0x8246db884700e6 0x36de15c82ff05f2 0x30845aa8c630aa9))) (q (q (w 0x16ec252831915ca 0x1d82631c75d10fa 0x8442fa87af18da 0x19c40458aa11a6a) (w 0x1d745d38c63112e 0x6842da88c10a82 0x1c4c36d887d0b76 0x23542cd86b50a2a)) (q (w 0x384a045c85f03aa 0xdec1b684a5095a 0x23542cd887d0a3e 0x225a631c07303aa) (w 0x37a642f84a51bd2 0x1d5434f87ad169d 0xb7417e8229126a 0x2d5459584df0dfa))))) (q (q (q (q (w 0x172c33f8de90a36 0x2d3e43e85bb0b8e 0x9342758e0111c9 0xf745a788a70d02) (w 0x41c0848c6307c2 0x211c2dc80730a92 0x37046db885f0116 0x1ad428a87130ade)) (q (w 0xf6c1c6408b83aa 0x171c3148c91071b 0x169c0da85c90b8a 0x37125a7c1d511aa) (w 0x81c130822d048e 0x276c2f3815b05fe 0x29c43e85bb0572 0x318e0398109020e))) (q (q (w 0x318c42f89cf003d 0x1cc5a785a91182 0x22c46581df108e 0x75435a85150e26) (w 0x41c3ef80ae8117 0x1d2c3ac823300de 0x2d0c17f8b2f0e9e 0x17442a0887d0b76)) (q (w 0x75446a82b90d7e 0xc6456c40af8d3a 0x1d046ce4b4f81a6 0x36de39e816298c7) (w 0xc646e0c4a11229 0x100427984449b8b 0x1a4c7034de98676 0x380645a870911ba)))) (q (q (q (w 0xb9401380a71b39 0x41c08482bd0096 0x297417e81af1686 0xdec3eb823105fe) (w 0x21f42dd83db07ea 0x1cc0ea88d50b4e 0x38a638f87a49c27 0xe840f485d3165e)) (q (w 0x16ec48886bf05fe 0xda2716cb430d3a 0xbcc0148aa90ae2 0x5540d581af131a) (w 0xaf442f866f1672 0x2fc71682ab0572 0x2d0c0838109014e 0x23542d3887d0b76))) (q (q (w 0x1524423807303aa 0x18a40ea856f0b72 0x22d446e88471c26 0x38b62e285c7036a) (w 0x11c717c72116d9 0xae42f389db05fe 0x41c053887d0b76 0xbfa718c0730212)) (q (w 0x2c0c39082bf16da 0x2b24024831d1c67 0x21f42dd837b06da 0x1cc0ea88d50b4e) (w 0x2db452e4e35814e 0xd142c88779030a 0x16ec2e3843f0d06 0x75446a85a70b92)))))) (q (q (q (q (q (w 0x6ba3bcc3331196 0x229a0acc159045a 0xee43bc89f30886 0x28923bcc5bb0092) (w 0x3dc71942db85b6 0x225c33882db114e 0x27ac1898319063a 0x38c442f8e350ef2)) (q (w 0x41c08480a7017e 0x1a7443e85bb1686 0x232c2d488c102b2 0x171c0da8e130c52) (w 0x23542d380730b8a 0x1e241f342db83aa 0x211c71682da8ef3 0x22d438488dd1c02))) (q (q (w 0xd0c3bf408b8116 0x2d8417e42db8312 0x384c3eb88dd0462 0x17142e3862b07ea) (w 0xf043c04789836a 0x147c28e849d0952 0xa438d8789116a 0x41c0848049014e)) (q (w 0x16ec1bd807306da 0xf6c313859310fa 0x6d42e285c70c56 0x23740578e068f13) (w 0x164c1ed83f5070e 0x16d446085b11196 0x189c3158789108e 0xe1e2e285c7036a)))) (q (q (q (w 0x2bc27483f710bd 0x147c25288970a3a 0x23745918e06815f 0x23041c388b5015e) (w 0x211c2d885b51196 0x18ac2c983db0f12 0x17142e3808b0c4e 0xe7428f408b836a)) (q (w 0x1b5a057c3e106da 0x13c428d84991a76 0x172c2b785b90cce 0x75438088dd0b8a) (w 0x22c46c870f116a 0x1c6c02385e6870f 0x2cf400f8b4910be 0x138c27684e917d6))) (q (q (w 0x169c039887d0b76 0x75446a88c1014e 0x1bac5b68bc887ef 0xf744f986a30efa) (w 0x5641fb8b990a3a 0xe1c46585a91182 0x1c0446e887d0b76 0x169c0578109020e)) (q (w 0x75446a884700e6 0x22c46c870f116a 0x1240148e14870f 0xf6c1bd836d0a3a) (w 0x29c05783870c52 0x1cc2d381070212 0x1c0438788dd116a 0x21f42e285bb0b8e))))) (q (q (q (q (w 0x23640ea88d5036a 0x1da21c3c8470116 0x7ac172825f022e 0x4240d780970522) (w 0x8c42dd82ff05fa 0x2d8417d8390812f 0x1cc118809711ba 0x22c46c83f50fae)) (q (w 0xf6c3138593108e 0x17142e383870c56 0x2b2444b4097836a 0x126461a8e031182) (w 0xf6c04b88b50a3e 0x172c42383870c56 0x23640da85c50b8e 0x9c2aa40978116))) (q (q (w 0x1f7c053871b063a 0x235443e81070212 0x107a08bc54103aa 0x16ec5698319018a) (w 0x1a1c5fc42fb90fa 0x1d140768d23070f 0x1fdc1688c9c8723 0x40c06180c110be)) (q (w 0xbec44b84050722 0x45c03580650e36 0x17142dd85cb17d6 0x229c26f854110fa) (w 0x82c28f42fb89d2 0x229a1c8c3e1062e 0x239412286691bc2 0x2ba423e863d112e)))) (q (q (w 0x348a1fbc51b08fe 0x1d1c08b806506b6 0x14741fb877d0f02 0x15045d3839105f6) (w 0x45e46c887d0b76 0x9844538245183d 0x55428e8df509d2 0x37642b283db10be)) (q (w 0x16d4333862902d2 0x17242e285c71182 0x1c643ac4169836a 0xbee119806b00ca) (w 0x5a408b81df1195 0x22d438088dd0342 0xefc8d90e1e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(15,1026920227353051177),(22,515044718053547161499015979150),(25,66498963705999737574629509),(42,13825794191),(69,1925245),(75,1925288),(80,9187451443338951557268),(87,57181114834952),(89,7342691439533838475398),(109,6678478045741919027240),(124,51682885648391),(127,14362534021),(133,10404369013426366930965),(135,9224371956933029240979),(139,581870206434162454951728259112),(148,66498963579883003948712076),(154,51681207427091),(156,51680335224854),(161,15089819494550180372486),(162,222108194734179),(163,224307217989731),(164,1148557009912430780),(165,1121517267924459668),(172,468429889603969032),(177,10773132750418941878276),(178,10773348923201055662084),(179,10773348927599370608644),(180,9335110940126721376353),(187,8707908163811694452869),(189,810742502202318980),(190,1026919682631073957),(191,1026915284316102788),(192,1026919682362613892),(193,1026919682631049348),(197,1324083581899038726),(198,1324114368627269638),(207,1035923583082487942),(218,1925297),(221,69827377856572),(222,73753072026006976002859156),(226,68725181653069),(230,6510329935),(234,2040043),(237,495453140528382039),(239,1157554308192895080),(250,1153052362061512877),(261,3837377684776262672452),(270,1139542110049312935),(277,385041),(279,4026900497),(293,1819486138784964626),(315,1121523314164293729),(330,8523726942),(338,9076897086833086128283),(339,6510313559),(356,9335106447525834768546),(357,9335106447525364908189),(363,138551150149788),(365,4464575992130506661895),(381,163422896224259110650398244873),(384,80273342496835),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(401,11953940565911115702276),(406,116561924366468),(407,125358017388676),(408,125358554259588),(418,12027736550504854511622),(422,140204444541154),(423,126457663250566),(424,126458200121478),(435,15101206595),(440,14563614787),(445,57179973926953),(447,15053020595190753755202),(449,923326993851793540),(451,999917328870326343),(452,932334193106534532),(454,114912320618537),(455,986377388634980484),(456,468429893161197645),(457,119860593524899),(467,9445872495206566863053),(479,9003002018100078084165),(497,53332488593425),(520,981902380739747986),(522,37887460549781589250162963966414004372),(529,1121518367436087446),(538,990910679573102740),(542,9261364524272049627284),(556,8265145763751085457574),(559,999917878962077846),(562,6510272582),(621,5192923329947888899567644306800796),(673,140204712976574),(675,15436906723),(683,9445872504003465158832),(686,348491185613331859818718580726797480648852),(691,1062977070777794724),(694,1071984270166614182),(699,69827176439887),(703,131407277514886),(704,9003056068993060806820),(705,990910679572062229),(709,71939646596776409890603142),(711,1148545463832068262),(745,1639370194458083372),(746,1639378441399271468),(755,454892702174330888),(756,1135037413527748780),(761,1648378493358686254),(762,1648386740299874350),(773,1144045712428351662),(783,46732801359901),(784,8389001261),(785,68726725238869),(807,38884340957047103400135936313234882695),(818,136905640345652),(839,1026919676791791668),(841,8523849781),(857,1144052860663316666),(865,468430992873865263),(874,1153060608667254972),(876,1148557009912430812),(882,77682892848727232232439986),(884,110016824845891427021455428),(885,2576128491365168170659189658861612),(892,1153061708313116862),(893,69827377684542),(906,1751936540138848260),(907,5704687624),(908,1769950938648330244),(909,1787965337157812228),(910,9076811516241478590614),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(914,7748447747163028619411),(915,3318031),(916,3350799),(918,3252501),(919,58830852235300),(920,3318037),(921,180231),(922,3318043),(924,3219749),(925,3252517),(927,3350821),(928,563007134804353069),(930,3252519),(932,3350823),(933,1769972931565568044),(934,1787960941393371154),(935,1783483730447679532),(936,1801471740275482642),(937,1819512527466643500),(938,1842030525603495980),(941,1176501089039917271056484411686916),(942,563007134804754509),(943,14352044320389790793794),(944,14499618272979467206722),(945,14794766178158820032578),(946,1148541614803321039),(948,307041168527758110209454997532),(949,8117535783463230546077),(951,3252549),(952,3318085),(955,3252551),(956,262472305868950137102397882384),(958,14942340130748496445506),(959,544992186539229222),(960,14610298737421724516418),(961,3219805),(962,76473560916982665657426068),(963,3318109),(968,2150173130585465956269840052797468),(969,80273342496875),(970,119688231353262817271185436),(972,756685010740740136),(974,1026900988382969956),(976,954843394345042004),(977,1134987379439861884),(979,1143994578694602878),(985,963850593599782998),(988,1035908187637710950),(989,1008886589873487968),(990,810728206269186100),(992,544996034964398118),(993,657604719426961424),(997,1153060607526371541),(1007,544992186538844167),(1012,54429382639636),(1023,9187550532977523703905),(1025,140203236540585),(1027,20251647521559262446026768),(1028,3984965149811403989012),(1030,604183958513249628683049336892),(1031,9408960992110882447510),(1033,9224493560170953719986),(1035,972895731307823239),(1037,15053034108739421585474),(1039,1108012515215138985),(1041,1139534415213011092),(1043,3984965149812410720297),(1044,544994935452770340),(1046,1026939476591943827),(1048,5192923292768438699446070017433641),(1052,3837377668281373466660),(1064,3837377668281373466665),(1076,138548934582325),(1078,2150098844208105591415719610859524),(1080,1117012568181407864),(1082,1044962122311188646),(1084,1044962122311188649),(1087,633901773121805018081938186396),(1089,1116972980930379896),(1091,77380587633871627382128813),(1093,1040444),(1138,56631157776466),(1139,463924093772251215),(1140,9335169515514951041052),(1141,5704687638),(1142,69827377741886),(1143,51682885672982),(1144,68726255427661),(1145,69825297276990),(1146,46733271195701),(1147,9408812373322977894598),(1148,68725987065933),(1149,1153061709118554334),(1150,1153061708313116883),(1151,3557163037),(1152,51682885394454),(1153,4026867729),(1154,77380587570808037050065044),(1155,71334740735372763992096820),(1156,9445881522748330311893),(1157,50583374045204),(1158,9408852906269715611798),(1159,454910295635566633),(1160,69827377725500),(1161,1067452076055625780),(1162,50583642480708),(1163,9445872512251077689564),(1164,495453140528439366),(1165,633891797232867035848850964520),(1166,13540387581146570522690),(1167,9445881522748867182780),(1168,9445854497302006997205),(1169,77078356174465470442569944),(1170,468429892154327076),(1171,1139538264443338948),(1172,8523726935),(1173,9445881522748867313852),(1174,9408979022453115945148),(1175,1153060608197492924),(1176,139104663568468),(1177,139104663273524),(1178,262470492037476332793191841836),(1179,1148549309102653602),(1180,9003024538847128756372),(1181,8523259933),(1182,9445872513898734067869),(1183,1026940575633997924),(1184,1564849),(1185,9335025395928627650708),(1186,454896551270359060),(1187,1153060607593390268),(1188,1153060606586618013),(1189,126457663250575),(1190,1071984270166769830),(1191,1071984270166769833),(1192,1148546560659128482),(1193,1153060607593250925),(1194,47834460618772),(1195,69825498669118),(1196,1139534415481462938),(1197,77380587521269540660576461),(1198,46733808001044),(1199,1148557008301629628),(1200,9445872513899069612189),(1201,1144045712428294318),(1202,9445804950007913750725),(1203,68914527372429977790414868),(1204,633896030576569881606447734944),(1205,1153060608667254963),(1206,1040471),(1207,1071984268623085677),(1208,74357940935341590908985522),(1209,68725651243059),(1210,45633759518740),(1211,572010484829143110),(1212,1139547610493419735),(1213,68725651447861),(1214,274854729019115366590001463342),(1215,981902380337037398),(1216,1148554810553598168),(1217,1040432),(1218,1450111),(1219,14966317178),(1220,9445881522749001547998),(1221,144296839291692997547935750815164783443972),(1222,2150190453584585897409895756611588),(1223,8523849822),(1224,9002970490152766119957),(1225,130300517498933),(1226,1237033),(1227,55531511914578),(1228,572010484829167686),(1229,3837386693623106936873),(1230,8523620432),(1231,486445941139333188),(1232,3984965149814021595204),(1233,9224480056518695862459),(1234,8389115957),(1235,9076897086833690337467),(1236,3837377660034230853670),(1237,14966317181),(1238,76473634987712128990462130),(1239,414377900465627165),(1240,436895898602479645),(1241,90713266470932),(1242,1450044),(1243,69827377725493),(1244,454917442998018089),(1245,1153058409375523029),(1246,9003056068993060806852),(1247,117661570228358),(1248,9445804950007913750701),(1249,633901471222454571343560704204),(1250,1148555905367113890),(1251,8389042224),(1252,117661570228391),(1253,8560320698775009263749),(1254,335894),(1255,712712),(1256,712745),(1257,98967321501748),(1258,9445804950007913095221),(1259,563000534983155732),(1260,1237000),(1261,3556835333),(1262,98966516178965),(1263,14026547292),(1264,130300517498972),(1265,9187541525778134745284),(1266,414377898519330836),(1267,335892),(1268,74357940935341591244529842),(1269,55530035380265),(1270,563017029335531597),(1271,139654687866932),(1272,8523620444),(1273,38387896255756103330676780),(1274,1071984266475053137),(1275,1237012),(1276,1071986469256175665),(1277,8634116660276118233255),(1278,6641584539998488272936),(1279,77078097897519442973646995),(1280,68725986992181),(1281,563009333223923732),(1282,554002134774620228),(1283,57179302821929),(1284,8633927506343123763357),(1285,68725651431484),(1286,563000536661000252),(1287,141303955308668),(1288,98410317651988),(1289,1122324),(1290,9335151507164830122148),(1291,382843355278901268),(1292,92370050818182),(1293,46732801359908),(1294,9335174028461703037104),(1295,71333560125763489279221905),(1296,11275468809),(1297,9335097462319832473764),(1298,9002984003701568995476),(1299,69825297104947),(1300,712724),(1301,13355458647),(1302,53332622876701),(1303,74356280566222827522080855),(1304,9187514495383337353363),(1305,14966071388),(1306,626473226745202399219209117778),(1307,1067457028019355804),(1308,9445881522749001547966),(1309,8389001245),(1310,9076798001594171441302),(1311,633900564823282801547037819092),(1312,163845),(1313,3556950035),(1314,3557007368),(1315,90713736257556),(1316,55528894308390),(1317,69827377766462),(1318,604181237950603217833564741682),(1319,9371909852130196578344),(1320,9224480056518695886995),(1321,117659825143860),(1322,8523825239),(1323,1035926876180766772),(1324,1153052362061488304),(1325,125355601207437),(1326,57177826205734),(1327,14362632343),(1328,8523669591),(1329,4058752127208035762198),(1330,139650795946157),(1331,17047216301),(1332,1121523316177813670),(1333,74357239914028594649227462),(1334,9076811514592278274246),(1335,118761685827731),(1336,1117010915222388856),(1337,314470321470415540720478142508),(1338,468430992404308006),(1339,1071984270167023791),(1340,9445746397715736682656),(1341,9445746394417134690464),(1342,77379554476576516559077533),(1343,56631157776406),(1344,9076843046387409870919),(1345,1153060609606852796),(1346,55531042127892),(1347,69824827531286),(1348,9445881518900173889726),(1349,1153061709118496990),(1350,8781690634858913120422),(1351,9408911461862038323366),(1352,9408852906269715513494),(1353,1040457422433992870),(1354,1135011021691650204),(1355,495453140528439334),(1356,9335151505515361108132),(1357,74357940935336641697374386),(1358,69827377668125),(1359,9408979025203169960124),(1360,56631627538470),(1361,8523849815),(1362,9445881522749001154735),(1363,9076870068535266418886),(1364,69827377872958),(1365,77380661402821425928437922),(1366,9261364533069014925476),(1367,77380587570812985120686244),(1368,68725987065885),(1369,9445881513402145570985),(1370,14647138180723541983236),(1371,14942340133497879494722),(1372,1144039658134380649),(1373,1026937271394050132),(1374,98966516506685),(1375,9445746397716005191887),(1376,9408974512256620175567),(1377,1026919679208005684),(1378,1135032458745421929),(1379,9187491977934352736390),(1380,55531042111529),(1381,140203236565161),(1382,9445872506201682968733),(1383,9003002017000365129797),(1384,14227832899),(1385,262468981064678267941168398340),(1386,55531511914525),(1387,5704491016),(1388,382843355748802580),(1389,9445881522749001416894),(1390,9261373529272213880982),(1391,1946222597),(1392,6510313563),(1393,1148557009576755388),(1394,53332421550148),(1395,69825498669085),(1396,69825498669141),(1397,9445881522747390746814),(1398,77380624464302782478155950),(1399,6510305365),(1400,1148557007965880501),(1401,696339),(1402,77078171589914098054824056),(1403,5132053815798301307210009802981533),(1404,1098981675319328805),(1405,4501446957881608257557),(1406,9408979016955356160162),(1407,108312969494662),(1408,9445872510600199241915),(1409,207993875794555023565875363844),(1410,887303695062114436),(1411,468429891281420293),(1412,3837107435808439205893),(1413,73752592536779443454517405),(1414,9335025395928627847325),(1415,9335174023513095176360),(1416,1823994134915096582),(1417,631424986680919950936589779111),(1418,1144034165945630846),(1419,633901773896676370955582980116),(1420,65543),(1421,218258762907689),(1422,544758907139085345617897300116),(1423,9371914346387263750270),(1424,16912310332),(1426,5192923327529963504891684208263325),(1427,564567156693471044646867304605),(1428,8389484636),(1429,8389361723),(1430,9408965508355497582782),(1431,69827176046639),(1432,6174711875),(1433,69825296998447),(1434,130307430326404),(1435,1220616),(1436,1098981675319459988),(1437,6375858196),(1438,37480722203628425615786028),(1439,57181114761233),(1440,486445941139406933),(1441,8523849787),(1442,37480722203628425615786033),(1443,14966071376),(1444,3984965149810598518789),(1445,1639378441399271473),(1446,1148557009711120606),(1447,55531041947701),(1448,972895727079120967),(1449,468429889805295621),(1450,8389361709),(1451,57181114851396),(1452,1148557008100319422),(1453,4021858637960634998792),(1454,8523620411),(1455,1135025313731870844),(1457,563007134804648013),(1458,1148555359436914878),(1459,468430992672219143),(1460,468429892288651341),(1461,752191854459822088),(1462,1819512527466668073),(1463,468430992873758767),(1464,5704589317),(1465,486445941273698340),(1466,468430992672809039),(1467,4612172464368527114300),(1468,1639378441399312433),(1469,9445881511203122577584),(1470,486445941273698372),(1471,57177356419108),(1472,119687567288490562035482690),(1473,1787985130246430726),(1474,468429892825489444),(1475,20605184100368234123130393486312914948),(1476,77380587498732848476881044),(1477,1035953266741813289),(1478,37480722140567033904218156),(1479,8523702366),(1480,57177826205732),(1481,207993875794555024665588318212),(1482,53332622827535),(1483,9003002018100078477460),(1484,8523595835),(1485,123314344747336099095494722),(1486,37782769240639187515318308),(1487,9445872502354197520541),(1488,1220649),(1489,794703),(1490,1024059),(1491,468430992672825423),(1492,9408947493956987895931),(1493,58830852235332),(1494,69826370846779),(1495,123314344747337198137344066),(1496,9445881522749001441487),(1497,9445881522748866920621),(1498,4161232925),(1499,999917878961684551),(1500,269902968788186869195566759980),(1501,33551602663459632861003820),(1502,76471494859125663271723153),(1503,14832099425),(1504,77380587606841781669765277),(1505,1153049061915754605),(1506,68725987065941),(1507,9335151496716247924893),(1508,8523218991),(1509,1108013067185963183),(1510,2990405),(1511,140204712566957),(1512,9408947493957323702462),(1513,73752887684684622807072900),(1514,74961592143371466978656376),(1515,8634058124478226407589),(1516,752158315127275528),(1517,108308875231240),(1518,9445872501803636400285),(1519,126455112474729),(1520,14831853662),(1521,4464575992129231691817),(1522,8634103167071704154309),(1523,4949487368146208612756414021615764),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,77380587498728999045275796),(1527,31435797993673398038110247),(1528,1783494729120989230),(1529,1148554809748152533),(1530,454892702778163205),(1531,722988418740655753939327975428),(1532,9076798001593969721415),(1533,9076798001593969074199),(1534,609136625549340423124380074134),(1535,959366236432547868),(1536,7859209291242790887558),(1537,999917878962077831),(1538,69823657410009289765077124),(1539,69827377872990),(1540,981901280825409620),(1541,1153061709319676109),(1542,604183655728356383366185123981),(1543,468430992672694351),(1544,125356473090088),(1545,15089670863666976956420),(1546,1765480330611507246),(1547,468430988847120391),(1548,7674638256168252850309),(1549,9408902454111483855017),(1550,1148538315999994054),(1552,55531511914501),(1553,68727664902197),(1554,131407076188294),(1555,14966907031),(1556,6510329873),(1557,77380661434355422365843618),(1558,122604070322238),(1559,9335178535360133865692),(1560,5071211541165059919798140304507026),(1561,9335065929974743072916),(1562,1153060609606852828),(1563,1153060608197492955),(1564,633902378359595183829352505478),(1565,468429892288561160),(1566,1067410293070250052),(1567,1153060607593250989),(1568,609136020532996765652402487430),(1569,9408979023553500029150),(1570,9408852909568585629841),(1571,109413085077638),(1572,76473782561666368001245357),(1573,9003056068993060610221),(1574,9445872504002324045969),(1575,6510272592),(1576,9003074085041173471396),(1577,1121526065091354820),(1578,9076770979996407218326),(1579,7859128219301800099880),(1580,1121523316177813639),(1581,1153052362329686097),(1582,1121527164602982497),(1583,37480722203628425615786021),(1584,262471701406067351385574752260),(1585,170158797841034064484128716721079984373764),(1586,1148557009912316094),(1587,9445872506202488479932),(1588,1153060607526084765),(1589,53332488708183),(1590,68725987041367),(1591,47834460610569),(1592,5704802357),(1593,75566940623003906559590578),(1594,633901773675279411084690686116),(1595,9003002018649834406021),(1596,9187469459386929922181),(1597,68725986992195),(1598,3557007382),(1599,9187491980684071469264),(1600,572010484829167645),(1601,47834460635158),(1602,55531511930965),(1603,9335065933273747423377),(1604,8707854107422026244236),(1605,544991084745760809),(1606,5839020054),(1607,1153061707440578750),(1608,9408911461862038323398),(1609,544974042382540808),(1610,8120721449),(1611,69827377520690),(1612,1067452079008948356),(1613,1153060606586691772),(1614,9335178530960543547549),(1615,9335065929974743187604),(1616,9445872513900344877149),(1617,77379554490087314904318097),(1618,9076770979996205965462),(1619,121510263562405),(1620,5152341173534926822957440892027030),(1621,9445854496202428293336),(1622,9335174021313602404500),(1623,9002984002601856114836),(1624,17614319707706164455336192668613386246),(1625,1153061707239252158),(1626,9445804950007712161961),(1627,4161085457),(1628,1153058410180960472),(1629,9445854497302812336344),(1630,9076798002144061571207),(1631,8191327264457945694343),(1632,1121518367436087431),(1633,8560050449808729710601),(1634,77380587462708999729946756),(1635,1121530463204942039),(1636,604184865318429938479590047876),(1637,9076770979996205637767),(1638,9445746396616225038496),(1639,73753182904656193364926645),(1640,139104127328388),(1641,180241),(1642,71939646596776409689276550),(1643,1130525566757953671),(1644,1040457422433755271),(1645,77380661308244735987212496),(1646,9003002018649833898131),(1647,9445804952206936891567),(1648,6979870728),(1649,9408852908469007302810),(1650,9076798003793396162695),(1651,68723033915428),(1652,7563957791726800871560),(1653,5839044627),(1654,6912925715),(1655,9224471042172615540923),(1656,1062977070777794597),(1657,9445795942808591663279),(1658,1117020816129425449),(1659,9445881511201579065520),(1660,609136020754362200886062203014),(1661,544994935452770371),(1662,1107983376009314367),(1663,9076798003793396162710),(1664,70126147096801536703266948),(1665,1044961020786090148),(1666,69824827506758),(1667,1139536614907412668),(1668,968378385436033174),(1669,140204712960220),(1670,1648386740299874343),(1671,9335065929974743187652),(1672,1148557009039925461),(1673,1144037465621381325),(1674,626473226745202394264494555204),(1675,34088887328785),(1676,32989308690468),(1677,544996034964373574),(1678,9003056068993060544676),(1679,887308094182588581),(1680,633900261816965561004399952032),(1681,88859885128367218314510342),(1682,127008962560169),(1683,2150175605558518084890695901233196),(1684,563003285440069692),(1685,5192923331761572821935160869372066),(1686,6308946002),(1687,6308946005),(1688,604185167070210948325298184340),(1689,495453140528414807),(1690,495453140528439383),(1691,8389115933),(1692,468429893161099300),(1693,1548415),(1694,1067410293070250020),(1695,9445881522748867059900),(1696,9335097462319832539309),(1697,9408965511654300860594),(1698,490949539357368390),(1699,125358017388679),(1700,130306356584580),(1701,572025879535558743),(1702,563003285574426644),(1703,131406002446470),(1704,609136625549358436973200851078),(1705,609136625549358436971187585158),(1706,81917173448740),(1707,9408979022453182972082),(1708,1153060607592603709),(1709,1153060607593193645),(1710,77380587633871626576560285),(1711,9261364524271848161428),(1712,9445746396616225054880),(1713,20605184100368234344513846969725632540),(1714,572010484829134927),(1715,14026547294),(1716,9445881521099733975191),(1717,116561924366501),(1718,633902378470275654319326634084),(1719,1324083581899038729),(1720,51682885648403),(1721,1062977067220328529),(1722,9371702663459204046949),(1723,56630687973398),(1724,10773348927599706152964),(1725,139652338819167),(1726,9408979025203304448222),(1727,76473782561670216627486877),(1728,9408852905719624155286),(1729,9445746397714998100125),(1730,1139534415213011140),(1731,68727664771117),(1732,999917878961578119),(1733,69826371084375),(1734,6107619410),(1735,2576128491667288936085707345477676),(1736,544991085618315332),(1737,8634089656273022886021),(1738,1022438075987951764),(1739,6510329933),(1740,64381498707634834069553192),(1741,12876304794493026664514),(1742,262463237744553761983627837444),(1743,17282053276049279143041953820531924996),(1744,21103746020740325405992512624756146180),(1745,130857387729065),(1746,8412679160296561352741),(1747,544759510679549845812714553484),(1748,1071984268623061157),(1749,32038674249289998237229062),(1750,1148557009912447198),(1751,1008926177124515936),(1752,262470492037476332790507159556),(1753,468427693399597124),(1754,122060287959187),(1755,14905203422929881440260),(1756,9445872513900546457820),(1757,116558701961237),(1758,549710667369995814319500083332),(1759,103915929854108),(1760,68725584339012),(1761,1787965337493454852),(1762,68726255476821),(1763,8560329705974398263431),(1764,119687567288493311217205314),(1765,1648378493358686257),(1766,631424986976139924156146090146),(1767,2150158272886700103058918511525892),(1768,454900949316952105),(1769,3726548576803800514580),(1770,2576175541549621358745259415650348),(1771,46732801130504),(1773,2109625644049131934415444317880324),(1774,9076870067985376362662),(1775,3837377660034230853640),(1777,69825498677328),(1778,75264118773202451481403598),(1779,46733808074805),(1780,69825901322327),(1781,9445881521099197178046),(1782,1071984270166999238),(1783,56631157776435),(1784,454896551270432809),(1785,69827377856604),(1787,572024229798355023),(1788,604186074354943536044875022504),(1789,207994783005536658841307095046),(1790,14831853648),(1791,77379554490085665703985309),(1794,9335065929974877429893),(1796,10773132750418941878293),(1797,3394583752918373408805),(1798,1107983376008601623),(1799,1842030525804879918),(1800,2150190453584401461496005454520324),(1803,8523849838),(1804,68723033800724),(1805,8707908163813708046500),(1806,76775866181380616597323926),(1807,2535563670948496279326199804018734),(1808,3837386693624247787561),(1809,2211045118196136646883018658906140),(1810,126457663250599),(1811,29140279664661),(1812,1643872141999194156),(1813,247613398103503846055725809668),(1815,262463237744567271133242507268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d40ef85a102d1 0x2354380870f11ba 0x229a0b4c8d903aa 0xc6419d88971b0a) (w 0x1bc1b6836b0626 0x7561ed83f50fae 0x126426f8db91311 0x45c28f851d11ba)) (q (w 0x232c46081d5116a 0x164c2d885b507b6 0x6840b486270c56 0x172c04588d9012e) (w 0x22e0da85c50b8e 0x1c8204bc2e11759 0xdb208bc10900d2 0x11ec35e416980e6))) (q (q (w 0x3dc39141b58d3e 0xacc35f41d581e2 0x8438d41df8d42 0x16ee337856a87ef) (w 0x1d4a2e2c4a30a3d 0x27b22e3c2e505c2 0x365c69345c987f6 0x313c4ab822d0452)) (q (w 0x15d22e5c2e71306 0x12a41f147898c62 0x83c109857487c7 0x56c18c8dd28faf) (w 0x211e18c89248fef 0x217e30f863b1361 0x6b243ec0d70e35 0x2b6a44bc0450096)))) (q (q (q (w 0x7ac3a948a78e06 0x6bc390820f0522 0x3dc17e82ff035a 0xd0c22448b58202) (w 0x320a460c1d50e46 0x6241a181ad0082 0xa5c14982f69197 0x206c2a842938496)) (q (w 0x120c3c0831f0836 0x22d447784490782 0x170c06280d107f6 0x1c8438d82930c7a) (w 0x31406883fb1182 0x388a149c5411196 0x61c17e82ff0522 0x31bc67d877f02b2))) (q (q (w 0xa4c182887b1662 0x82c20d4293819a 0x1d4431e420b863e 0x17d2241c5c30396) (w 0x68c54b877f0786 0x1eb43db8b4b1052 0xb4436a475196de 0x1f9c44284990b9a)) (q (w 0x2e6245acb3119f6 0x1d4c465c37f09e6 0x68c54b85bf0bda 0x1eb43a88b4b1052) (w 0x8a411688c10e42 0x1c3c45a475185b6 0x3343a8886f110a 0x150410580c501a2))))) (q (q (q (q (w 0xf1454b475187f6 0x15543c0898b0346 0x1d4c59584190942 0x1504114822d07f6) (w 0x314068871b0e42 0x3441fd80090906 0x1dfa45ac541018a 0x22d4182830317de)) (q (w 0x150416d820b0ea2 0x2fb23a8c25907f6 0x301a45ac70f099e 0x13e422288d58786) (w 0x1d8c3cb84b491b3 0x9641498a28896b 0x1122149ca290ea2 0x1d460ea8723112e))) (q (q (w 0x71c10782c505e9 0x4040ac81ad031a 0xb161b88534838f 0x23ba17ac0f51919) (w 0x1d0c250847b038e 0x1c6c38c837f0ece 0x2eac4f5833d066a 0x2b2418c899716d2)) (q (w 0x9641fd82f50ea2 0x71e06280d1019a 0xf9a17ac5c10905 0xcf419a87230f1e) (w 0x2b2418c8b6913d6 0x71c11880c501a2 0x4ec26f82c48907 0x1f24222849906ce)))) (q (q (q (w 0xc14598886f0fce 0xfec0e382310906 0xb4457c41c7819a 0xa4c0e342c58cd6) (w 0x126c3c041c79452 0x11146cb851b0772 0x147a149c3fb0a3a 0x139c6e48b9b16d2)) (q (w 0x1c6c00482f50526 0x261fd80f703aa 0xb144424293939a 0xc2463d87e70aaa) (w 0x9640e382930606 0x31406880cd017e 0x37141bf41c79452 0xb164b6884c8527))) (q (q (w 0xb4426782f5925a 0x1c8c14943678cd6 0x120e2e886be8527 0xa4c3a8c045139d) (w 0xf041b3884b16c6 0x20fc07a88ef0892 0x20dc06280d107f6 0x28a406687e3108a)) (q (w 0xc7c20d4293838e 0x13843918b9b06fe 0x23bc224804509ce 0x21141498009020e) (w 0x34406281c7106e 0x2612c83fb1452 0x6ac0d782070319 0x112402581aa831b)))))) (q (q (q (q (q (w 0x20fa025c0f700c6 0x1a6c36e41c789d6 0x1c3c5cf42938dae 0x1d8e35086be86cf) (w 0x147a3b3c6490b19 0x1e3e5cd841b072e 0x1e5e0d58d790359 0x107c22483570209)) (q (w 0x237607a889787f6 0x3d42248357139d 0x1d44391492587f6 0x211441b875186fe) (w 0x262e23d84490782 0x12bc42582d105e9 0x249420d84991316 0x24420866f107e))) (q (q (w 0x3343f180c501a2 0xfec07a88ef11ba 0x1e3c1bf400993a2 0x41c02287230f1f) (w 0x211441b800909c2 0xf0446e80c501a2 0x3d447783fb0892 0x1aec133400993a2)) (q (w 0x16f42e18c22924b 0x27b615b82669317 0x1c841254af982b6 0x2c8e6c385d28497) (w 0x2d8615a815f04cd 0x20d45cfc0d31509 0x34c46e4bad87f6 0x244e8883511bb)))) (q (q (q (w 0x120e15e84828013 0x30d25f6c7091a41 0xac43b14bef8d4e 0x2e0e5c1874e983f) (w 0x2c22637c19d0b19 0x9c0d74b098042 0x170431e4cfb8042 0x1d0c0c64d218b86)) (q (w 0x20c618c88309b73 0xa4635282910dc1 0x16a42fb85451921 0x2a663338a989b93) (w 0xa120a2c77d0289 0x12843c04dd38d02 0x133c3f84dd9895e 0xacc68c4de1915e))) (q (q (w 0xb7c171874e9a33 0x8b415d82fe9beb 0x199c366856a9c03 0x381e31a86bc9c07) (w 0x2aba709cd0b10c5 0x1c3c70ac2ab148e 0x24ba711c5d71a0e 0x1fd270ac5d71c2a)) (q (w 0x37aa716c8b3099e 0xe7c2e94deb8bee 0x15142fb8ddc9c63 0x19c1b44ddd8cfa) (w 0x1c3c45d4e33867a 0x1c3c42b4e358e02 0x38e632885629c6f 0x232445f8ddd11b5))))) (q (q (q (q (w 0x38f62d485629c77 0x38fe4328ddd10b5 0x3772720c5e502f5 0x151471e4e43830a) (w 0x216c48986671c7b 0x22c0f04e4590b2 0x193e045864e83c3 0xb2a4b4c08b12d1)) (q (w 0x22c50442cb8116 0x270e04589c29413 0xb224a8c08b12a1 0x22c00842c98116) (w 0x5e04580168023 0x2bf200dc08b0035 0x22c5f34afd8116 0x2f960458be497cf))) (q (q (w 0x30aa695c08b1a55 0x22c5924c2b8116 0x2bde0458af6964b 0x2f5a6c9c08b1b25) (w 0x22c6e64bd78116 0x22e04589fa9b9b 0x20824fdcb2911ad 0x53c40e88331bba)) (q (w 0x392600887bc9c8f 0x2db2725c2090ea5 0x6c3d14e4d85be 0x6c00b87b89c9f) (w 0x17ac3164e518022 0x39562d8858e9ca7 0xd92004c2870011 0x392272bc3c10776)))) (q (q (q (w 0x3472724c01b002e 0x396e2da8e5982da 0x39762da816d1a05 0x1e62406c2ab1019) (w 0x348a72fc0110036 0xae43624e6196ce 0x1c8c02284489cc7 0x399e31a82609ccb)) (q (w 0x273a734c39706fd 0xfec06280f51cca 0x4400b8e4e9ccb 0xab415a87529c9f) (w 0x3996732837e9cd7 0x215a736c2bf0fc5 0x4041b54e6f81a6 0x39941e083bb0892))) (q (q (w 0xfec20d80291662 0xfec20d83151216 0x399c36044f589ea 0xb22738c54f1ccb) (w 0x34343bf4e738bfe 0x175c2b34d0d9232 0x39de2a085549ceb 0x1b5273cc0d310b1)) (q (w 0x40c4ee84cf0596 0x20144a880f50bbe 0x39ee177870110ae 0x252436a84c31b5d) (w 0x25442fe82cb0bbe 0xbbc38088190fde 0x39fe10f86fc9cfb 0x28a2740c2b105f1))))))) (q (q (q (q (q (q (w 0x1840834e83817e 0x344062872300c3 0x13ec07a8a2906fe 0x2fb4427813b0f8e) (w 0x137c344843f0826 0x13ac42b847b0932 0x13d425887e5095e 0x39ec37b44f58012)) (q (w 0x1a0442b87030d4e 0x2427584f510c6 0xb7c49a44f589be 0x8dc11e81e097db) (w 0x3a1607a8c7c9cf7 0x13d2743c2e31269 0x237443244f591ba 0x1bca27ac4f50012))) (q (q (w 0xf4c2884e89879e 0x72288cadb1472 0x3a2e008801b002e 0x34ba746c1f70da9) (w 0x376420d44f589ea 0x17dc11e86269d1f 0x5c72f4e918b62 0x21e62d888789cbf)) (q (w 0xdfa27ac4fd09e9 0x2ba46cb81d50772 0xc1427480d10a3a 0x13d627a8d2e9d27) (w 0x1c8a697c31b1b9d 0x17ca6e7c0c501a2 0x15041054e958426 0x1b7c6e582f68417)))) (q (q (q (w 0x3a661f485389d2f 0x2cbc17b4e9b8e1e 0x175c3338e389d3b 0x1b8a71ccc350b6a) (w 0x1a8c52a4e9f94e6 0x3a8e3a287809d43 0x1b72752c39906c9 0x2442e4ea789fa)) (q (w 0x1632004c8dd09ea 0x3343fc44f59aa2 0x3aa61778d2a9aa3 0x1ff2755c7090ded) (w 0x3a4c2224ead819a 0x12d2749c3fb11de 0x1bfc48f44b5873a 0x35763868d5c923f))) (q (q (w 0x288a757c1e31269 0x17ec2c44eb182da 0x3ad625e88709d67 0x3ade38783f50a79) (w 0x1b3411b86010c55 0x1c3c61a46cd8592 0x175c2da85649d73 0xea61d4832c9d77)) (q (w 0x162275ec4df11c9 0x352275fc6df0bd6 0x3b062b485650072 0x6a761cd7710b5) (w 0x321a762c4bd099a 0x1c1c34c4c878276 0x133475a4ec78cea 0x141428588709d6b))))) (q (q (q (q (w 0x3b2e03787c69d93 0x3922766c5450699 0x3a72767c4bb0996 0xccc2224e9d85ca) (w 0x3b4e2f5894c9da3 0x15a276ac02b15b1 0x239276bc63f0c96 0x128449a4ed987f6)) (q (w 0x153420f4edb895e 0x38a671485d28a9b 0x37d276ec3ef0659 0x3d46bb4edf8e36) (w 0xd0c1a08db09dc3 0x3b96321834c9dc7 0x592769c3331da5 0x3b9e1318265056a))) (q (q (w 0x8d611d823503c1 0x8ee20f84b50839 0x3aea25ac5df03c1 0x3ba63338eb90ca2) (w 0x782775c9510a21 0xfbc5eb4eed9d66 0x21fc71c86a907d2 0x99a43fceb91dd2)) (q (w 0xf941b54ee98046 0x3bc67548ada9ddf 0x3aea779c2cb0da5 0x17344134ef5829a) (w 0xf1c29c4ef78daa 0x16cc45e4ef9879a 0x5446184efb8b5e 0xf4c56d4c318032)))) (q (q (q (w 0x215a56dc6a70dea 0x3bf619d83fb12ee 0x244a77fcc8510b1 0x3d454349138a92) (w 0x34be1818d2e950f 0x20261338d591011 0x25426acc6a90da5 0x3c0e2a18f018bbe)) (q (w 0x21c2782c1f702f5 0x39042b44f07890a 0x22ba720c6670ac6 0x2852784c83f0b46) (w 0x168c40e8a158cce 0x164c0a681531002 0x35d66ba88c69e17 0x26c2786c6050b11))) (q (q (w 0xe9431749b187f6 0x199c2eb892f09b6 0x3c3e24c8e1489b7 0x3c32748c5df1d21) (w 0x22e33e81e10116 0x242a786c5dd0c5d 0x1684004490b8932 0x24ac2ef8c2a9e23)) (q (w 0x177c0f986269e27 0x39e673c8a289e2b 0x295278bcb6d1305 0x44424b4f198d36) (w 0x30aa78dc6450c82 0x2dca78ec5df0c1a 0x34f436a4b738b32 0x3c862ff8c2a9e3f)))))) (q (q (q (q (q (w 0x1bda791c2cb05a6 0x30ac4a885fd1e0e 0x24ac36985df0bba 0x1a0438086a71056) (w 0x3c9646e88609e0f 0x18ba793c24904c9 0x7dc2b24f2983e2 0x19243258a831bf2)) (q (w 0x16cc38585d70cce 0x37e479485649e57 0x37e40f885649e53 0x1aa426186d69e5b) (w 0x3cc633d86989e5f 0x2c5a51fc67b147d 0x207446386a71e3a 0x1c2c32f83fb150a))) (q (q (w 0x231c71088d09e67 0x208426f8ed89e6b 0x5243068f1d1afa 0x145451f85af0cf6) (w 0x104c21f865f0e16 0x197424684109db3 0x3c746be801902a2 0x19ec385865f0c1a)) (q (w 0x32143f84d7d8d4e 0x3c8c2618c30990b 0x35f43678499190a 0x35479a86a71db2) (w 0x151c2c9867b1e66 0x1c2c28a8a3f0b5e 0x30c6209843f0cbe 0xfec54288e51df5)))) (q (q (q (w 0x28fc61880d309d2 0x10fc32f870b0a2a 0x35f44834c318826 0x3bf477f88650932) (w 0x16bc2a38c3110b6 0x1ad421f8413147e 0x241e28a870b0cbe 0x85c618cc3d0c4d)) (q (w 0x14fc78a829903c2 0x16bc1a685f70a86 0xfec5cf4c858e16 0x35f65e581e0973f) (w 0x39e276cc6510d56 0xaac4874b9f973e 0x3b0c642892c921f 0x21945d880f51d9e))) (q (q (w 0x215c402870b0cbe 0x1a3c1fd867b150e 0x241c5cf88590b4a 0x159464d8d6a920f) (w 0x197c541865113c6 0x2a1e2d985d70e16 0x2c5a5cfc4eb11c9 0x10fc51f84cf13ba)) (q (w 0x197c2d985d707f6 0x104c54386cb0e16 0x241e48386cb961e 0x241c5d686cb1081) (w 0x36cc7198cb08d97 0x234c18c85a507f6 0x243c77b49079102 0x133c38783190b4a))))) (q (q (q (q (w 0x3543fc8907116e 0x136a483c3fb150a 0x3cb40fb803b198a 0x15146fc85630aca) (w 0x136e2eb86670b52 0x233445b83fb173d 0x104c48388c309b6 0x136e36588611092)) (q (w 0x135c31485eb0525 0xb4c01d832d0746 0x37e42b185651e5a 0x199c20985a90a8a) (w 0x2332149c4e90bae 0x32043fc829311ca 0x218442489071186 0x136c38088e109d2))) (q (q (w 0xa4e1fd86cb116e 0x126426789af0ff1 0x241c46183fb125e 0xc4c71144db8e1e) (w 0x233419d8d04921f 0x23843288df90b52 0x133c1698bef186a 0x230c2eb866707f6)) (q (w 0xa4c26d870f120e 0x26be36588611092 0x2b6251fc5a918a1 0xb540fb8aaf0626) (w 0x175c4858c350d56 0xaac38789071186 0x21843fc80d509b6 0x1b2c4248293135e)))) (q (q (q (w 0x30ac30282ca8527 0x1b2e13d894c89b7 0x136a302c6051855 0x1b408444db85a6) (w 0x178c26b86ce920f 0x242e03181068bc7 0x288a4d7c29905a9 0x1042511c5e51d1a)) (q (w 0xaa405dc0bb0926 0x6b2249c25319de 0xd4582406780ce 0x2a7e32f8a9e960b) (w 0x32aa58bc4691c09 0x1c0c5d84b9f8cc2 0x266e2cc899a975b 0x155a5d8c66f1781))) (q (q (w 0x197c6ae45578e1e 0x2fbe3338eba9783 0x2f2a628c1531de9 0x199c2f14bcb8d0a) (w 0x2b4e1838ad28bc7 0x36325c6c1e91719 0x1a046e64c818802 0x326e2358de4990b)) (q (w 0x2ff2655c5a51c41 0x1ad47224bfd8d06 0x33163808f229963 0x3b8a682c7011ad9) (w 0x2e3c4f94d5d860a 0x2ec65d88bdc93e7 0x34d25eec66718a1 0xa241494c518b2e)))))))) (q (q (q (q (q (q (q (w 0x12d26b6c28b1a6b 0xb2c36986d50d56 0x3636300862c896b 0x4226d9c16f17dd) (w 0x19541424dcd80de 0x39cc6154de58c92 0x19ac4158f071c0b 0x1b8a710cbcf0e02)) (q (w 0x3a4c5144e239502 0x22dc47084e911a6 0x3343f04e339a6a 0x38cc71082929c8b) (w 0x7ec20a4e219a6a 0x31a436a8b890d56 0x38ce06687e2882b 0x39ce69582170c59))) (q (q (w 0x16bc65c85210a4a 0x1c3454585430bee 0x24f2292c6a70cbe 0x1c3c16884cf082a) (w 0x388451480bf082b 0x34d45148d510526 0x34c1b388608527 0x34d47108a291aa2)) (q (w 0x1c2c65c42938526 0x197c33a89229a6b 0x35b66b68f249247 0xa4e6b682870525) (w 0x2e2c42085951085 0x20fc2ce88b09717 0x13a45c78e929adb 0x9ac76c8a349c43)))) (q (q (q (w 0x151451f8d410ac6 0x21042eb866b0d0a 0x16842d38bdf1002 0xa34004859307f6) (w 0x150a51ac2930d12 0x210273ccbcf12a2 0x1b42746c5a70b42 0x177c78a85890c86)) (q (w 0x150c2fb895104f6 0x3a4e34286a70e02 0x34562eb86671a29 0x324275dc3a30659) (w 0x1f4a761c4df1da2 0x7dc6fc4c4d989a 0x1112768c545147e 0x388e17384fd1c46))) (q (q (w 0x2542771cab90011 0x3a4638085431d22 0x1c042fb8ec31515 0x164c1fd8ee30d4e) (w 0x106a761c2930012 0x207c695849906aa 0x2a2c26f84450666 0x54c77187010a86)) (q (w 0x3b0c32586510c86 0xa4c51a800907f6 0x3a440a98802903f 0x231c2ca88d09d23) (w 0x21642ca885a9d87 0x3bd678882929dc7 0x3bd477bc59b1179 0x207e40f82930012))))) (q (q (q (q (w 0x17ac14282dd0dc5 0x3b42c6894d0cb2 0x1a144bb84470666 0x25b440f4ef589d2) (w 0x26c416587fc903f 0x2f2c76c88bb1a2a 0x2f741fd86851596 0x158c1898a351d62)) (q (w 0x164c33385d70a8a 0x2aca4d8c2930012 0x28fc3808ddd0362 0x21920d8c5d70cce) (w 0x28d440f81b11362 0xfec3428e228363 0x15140d880090b26 0x2c920d8c293103e))) (q (q (w 0x1c3c5ee85d7099e 0x21fc265832c9363 0x5c40d8870f1362 0x104c2a28a3f0ac6) (w 0x28d414980090b26 0x6c640f85d70cce 0x18ba40fc499054d 0x21fe17f822713be)) (q (w 0x23744d8c59b10b5 0x6c614980090362 0x6c60d882871469 0x19ac1648b0103c1) (w 0x20742ca882091bb 0x2c062d08ef69567 0x54c41985f7151d 0x441884a8f829e)))) (q (q (q (w 0x1b4a592c0170036 0x216268ac6510c86 0x1472711c8350b4a 0x1cc41a4ef786b6) (w 0x3bfe38789209dfb 0x40a404c15b1011 0x58443640f181e2 0x341a788cb6104ce)) (q (w 0x3c762d485d71da2 0x3c8e25f84d11cbd 0x3c9606e84091285 0x10d2796c5fb0c59) (w 0x221c4844f33806e 0x25da443c6690d4e 0xd6c6308f358802 0x1e8279bc06b07ba))) (q (q (w 0x3c00a87e109aa 0xab45b647e18032 0x137c5f088869e73 0x1a9c2a18a8b12a2) (w 0x12ec2658c089e77 0x12fc26888709e7b 0x85e10b81e09e7f 0x354e0ca86851aa5)) (q (w 0x3d0625f84d11d15 0x383417c4f4389aa 0x3d1613182450206 0x3d127a3cb8d0aa5) (w 0x5c44e54f45856e 0x15b45174f498a8a 0x1b7416e85eb129a 0x13a477a863311e6)))))) (q (q (q (q (q (w 0x54c69548f38d0a 0xfd47964a2f8ca2 0x3bd638784b50482 0x1d4a08ec11d0131) (w 0xcba796c2af0576 0x942aa4f4b8746 0x3d3e12382629e9b 0xbfa7a8c0dd0f79)) (q (w 0x3d4e15a826703ca 0x3bce33484d51de5 0x1924328869b1d7d 0x3d5611881ae9d7f) (w 0xe4c00b801b0615 0x10ea7abc32b064a 0x445f2801b061e 0x23ca5f2c393002e))) (q (q (w 0xc5c3a848f3832a 0x32323a8c36d06d6 0xc1c2224f598202 0xb946d04f5b860a) (w 0x31842008d8b12ae 0x36e26c5c4e907ba 0xe5c1b44da18e32 0x242e07b890a9b73)) (q (w 0x6ba399c0f70e65 0xc4c61e4e279c4e 0x2bc6c5851c9ebb 0x33c06184e9171e) (w 0xc1418389769b17 0x3d864e8883a9ebf 0x3d8e32f846f1a69 0xbfc17c82e116d9)))) (q (q (q (w 0x221c3028ef29ecb 0x6a302c6a709aa 0x1414745410f821e 0x34445458bad0bba) (w 0x1ff43f786a70cfa 0x16c477a4f679c6a 0x1cc037884d0fba 0x13544e78ef59066)) (q (w 0x28a40658f670cd2 0x14145f24f6992da 0x2a2c5d68d0b0bba 0x1a9c33e8d111ed7) (w 0x19a471a80bf1ed2 0x28a40658f6709aa 0x181445d4f6992da 0x32c7b38f691032))) (q (q (w 0x3d9e4b68e351452 0x30247b4ccc51291 0x19f45458bad0a0a 0x22743f5888f0d4e) (w 0x6c471a8f671022 0x3d9e51480cb12da 0x365c02283b9170d 0x320415381070a3a)) (q (w 0x22246bd80f508ca 0xa327b6c43f11b6 0x25b435a8f6d1d22 0x3d9e7b38a29019e) (w 0x3db621f8d7b0a39 0x12d411c85fb1439 0xf9450787dd0b5e 0x197c35a8f6d07b6))))) (q (q (q (q (w 0x20cc7b38f631176 0x32c4b687fd09aa 0x2a3c7494a1d9452 0x3d9c4b68a1d0b5e) (w 0x2044292888e943b 0x130c78085108a4b 0x145426d81490da6 0x19dc32f843f0a4a)) (q (w 0x1fac37f86a71022 0x25b444e8a290196 0x136e50e81b11ece 0x3daa292c4d11c91) (w 0x2fc68884c70e06 0x6c449988531452 0x25b4432867d0d4e 0x221c6154a1d89b6))) (q (q (w 0x1c040d8880510a6 0x25b426d88650bee 0x136c50e8857103e 0x149625f852489b7) (w 0x2e0250ec401088d 0x2e066cb851d15ce 0x28da688c63b04c1 0xa1436986cf04a6)) (q (w 0x2fc5674a379bca 0x2b3e334880910a2 0x99a780c15b0aa5 0x160e0ad88510b06) (w 0x28fa7b1c32f1a1d 0x23a43694f678cce 0x23a633482ab056e 0x3dae6858df11185)))) (q (q (q (w 0x19a425f84070865 0x26241e4862a9edb 0x177c0f98f3f0bfa 0x20ac35389511a56) (w 0x3dbe3348f070d02 0x16447b8c3cd137d 0x3dce00a814f02a6 0x3b462eb85a91da1)) (q (w 0x18aa7bac6370889 0x2dca7bbc7dd07da 0xa6c6ab4f7982b6 0x342c443854705aa) (w 0x30aa14dc4bf080e 0x37bc7b54f7b8bfa 0x36fc7b78511097e 0x10fc4248681198a))) (q (q (w 0x23a441582590a2a 0x23a646684eb0d4e 0x193a6f7c06f0fb1 0x101c32e464f80a2) (w 0x3dae0a881530726 0x19a42a1829b0a21 0x34ac7428f408537 0x10fc6628dbf0536)) (q (w 0x19d46058f6b0a2a 0x3baa7a0c6690d4e 0x52436985df097e 0x19a421f8f6b1e82) (w 0x302c33a86a70a2a 0x177c0f9862a8293 0x20747bc87b89dd7 0x3c00a88011ee6))))))) (q (q (q (q (q (q (w 0x17341458cc50032 0xb5426a8d0b1212 0x2b6c21f82991dd6 0x17f46d683c90cea) (w 0x3bcc14d4f418292 0x28e425f85ff0da6 0xa6e35386690a22 0x36b2288c3c91dd5)) (q (w 0x2cd42194ef38bfa 0x3dbe33486cf18f2 0x278a795cf2b0d31 0x1a347b74f79884e) (w 0x3d5a346c6490c9a 0x38e661a8e390d52 0x17e42138c371ead 0x34d42eb8c5d18a6))) (q (q (w 0xd344104c378cd2 0xc4c4134f7d82a6 0x209e32985cd0876 0x194c31c8d3d185d) (w 0x131c3348acf1be2 0x209c3694acf82b6 0x2fc56782ab18ce 0x209e26386691012)) (q (w 0x209c40e4acf8b46 0x2fc70a4f0b9e16 0xa6a7bfc6690876 0x3e0640c868112a2) (w 0x26227c1c43f110e 0x17f43408c2b0a22 0xa7466282d48a23 0x131c4268ce399c6)))) (q (q (q (w 0x1a046824f85880e 0x19a47c28827118e 0x3e162828a8a9a0b 0x1b246828d751716) (w 0x2b3c72f4b8b8bbe 0x16e47394acf927e 0x142c2fe867d0df2 0xfa42638669175a)) (q (w 0x35d4413884c9a0b 0x2b3c6828e73918e 0x1b2636485dd1716 0x2b3e26389091ce5) (w 0x2b3c3648f0b1001 0x3dfc1898a068d93 0x219442688d10676 0x19a478e8bdf1a16))) (q (q (w 0x2b3e2638c350ca6 0x2e2e5e788191c09 0x2bc425f8f7b1b5d 0x20646058bcf1716) (w 0x3dac79088dc9717 0x356c3348681175a 0x341660586a7098e 0x3414702c9d11099)) (q (w 0x57418e85549ce7 0xcec1b4415d8b4a 0x180431285a911a2 0x10ec1898f5707d2) (w 0x169c0398b370ca6 0x1ad448d883311ba 0x15246ad86690362 0x30d435485d71a16))))) (q (q (q (q (w 0x14445d94f0b898e 0x3c7640c86691f02 0x3c8625f84d11b5d 0x3ac473d8cf303c1) (w 0x16d42eb86510d56 0x302c3408f6a9d63 0x17745f24f7b8d4e 0x3e063e58669120a)) (q (w 0x273a7c3c3ef0a65 0x101c6714f8980de 0x131c4438669125a 0x6c66280e899c7) (w 0x338c334801117ca 0x131c3348c0b125a 0x3bd419d88d097cb 0x3d44e787fd0896))) (q (q (w 0x1f72671c4df1d0a 0xa7416a8c871f12 0x1b4c2ef8ce3092e 0x19a43548407185e) (w 0x234214ec865098e 0x18ac2d885eb18a2 0x30bc3558e7b0aae 0xa7458a85dd07de)) (q (w 0x131c3348be5118e 0xd446a3843a853b 0x87c4d783d90242 0x19f437c8e9b1a56) (w 0x17f4443850b0c9a 0x19a4353892d175a 0x2f961f48381098e 0x1ff40378c870fb9)))) (q (q (q (w 0x21946718e85139e 0x131c334843f17ca 0x17f428588fa97cb 0x2f9447dc8330d4e) (w 0xf64327835097cb 0x3a6c09e821f0c9f 0xe2c1c0850b0df2 0x356c46e860107d2)) (q (w 0x23042408ab499c7 0x1edc3d8876103aa 0xc7418b85f50f5e 0xcec2a88ced1232) (w 0x236c44488d10a82 0x164c2d88ce3118e 0x1804315862d0b9a 0x10fc46e8205046e))) (q (q (w 0x23ec6ad83e9076e 0x12062638be51762 0x131c3348c771ec5 0xe04046864e91f7) (w 0x3ac471c464f8716 0x2f9605880e8956b 0x333a671c2891f05 0x30d44978b0f0ca2)) (q (w 0x23ea667c5b30bae 0x319c36985dd0ca6 0x2cd43298d0e9a8f 0x9b40738c670da6) (w 0x24147ae8c329a1f 0x11bc2a08e83098e 0x38e441388429c73 0x38e6334846f1a6a)))))) (q (q (q (q (q (w 0xfe41f48ebd0a65 0x11bc2638cad1f02 0xc41ea809c9cf7 0x2cd45828533027a) (w 0x30cc1f48d610c3a 0x24162638f81120a 0x2c1626386691a1d 0x39ea482cd5b1209)) (q (w 0x1a6477d8073166e 0x11bc33484c70d1a 0x192477f4c339082 0x343e26385b3186a) (w 0x131c334855d1959 0xe4c187455d88de 0x39ee6ad88dc995b 0x23941088b7517e1))) (q (q (w 0xa438d8c511542 0x37c4133863b0156 0x2e2c42b4bf18556 0xf6c0fa8c2a9d63) (w 0x20fc6288c4f0bd6 0x17345f8892a9d7b 0xb6c5f18c8b1052 0x2fc62a086db02b6)) (q (w 0x2f7c5f888011d79 0xf6c6264bf18ade 0x13ac6278c2912a2 0x2074457843f0536) (w 0x15bc2dc8bf10d02 0x2fc612c86890cd2 0xadc36984d50fe5 0x19a44218df10556)))) (q (q (q (w 0x3944288892a989b 0x355c2a984070b9a 0x31340ad82450c72 0x151c5ef88431042) (w 0x313660586a70cd2 0x19f47b98f3b107d 0x10fc3538a8b0bee 0x19a41558f129917)) (q (w 0x2db402587209deb 0x18ec12382490052 0x1cbc6f8885104ce 0xbdc64585a302b6) (w 0x137c16e8f5b1dea 0x2a2c2a185f71ee6 0x1a9c21f8c4d0cfa 0x3cec45e4c4d97e2))) (q (q (w 0x2fc462688af103a 0x89c7298a9697e3 0xaac5b982ff0346 0x126448486d30b9a) (w 0x13ac627851b07b6 0x68e2ca86a70cd2 0x68c40049099d7a 0x3ac42b785b91212)) (q (w 0x23720d1cbf10d12 0x208442d862d0bfe 0xb7411385430b72 0x1b4c15582f905fe) (w 0x146c1ed8499110e 0x1a2433484eb189e 0x2fc475881a30d4e 0x1f2c56d893e8347))))) (q (q (q (q (w 0x1a045e7847512a2 0x2fc40d1881d10b2 0x68e344843f1816 0x27442dcca611099) (w 0x274426d88429213 0x24260d1890904b2 0x2e642748b8f0b95 0x12ac28f45cb89d2)) (q (w 0x8a417e4bf187c2 0x213c2e58864989b 0x18dc4bb4c8b906a 0x7942ac855306a6) (w 0x24d479682ff171a 0x1df46ad88dd040a 0x147428d83dd0932 0x1f8c5cc8ae717e2))) (q (q (w 0x2004422884d149e 0x168421f86b5106e 0xbe472682fe92ef 0x356c46e82051e5a) (w 0xf7424c849f0efa 0x236c64a851d0a36 0x1ff46bd8bf11066 0x172c5d88977087e)) (q (w 0x322c5d88977192a 0x3d522e5c1a31212 0xb845da407180e2 0x25de4b688ba85c3) (w 0xbfa2e5c1a30b96 0x2db41028bb59e5a 0xf7424c877d1cf6 0x365c28e851b15ce)))) (q (q (q (w 0x2ec427487f11732 0x21cc4208859118e 0x172c45788bf103a 0x2e9a0d1c1a31212) (w 0x3a846b145cb8a82 0x3e0c78e8f209213 0x45a5c5c43f1716 0x2ed208bcb1101e2)) (q (w 0x242c08b4bb596da 0x313208bcb99176a 0x7f40164bb585ca 0x6146f2402d813e) (w 0x29fc53a82dd01da 0x246c52788430dc2 0x31365ef869b087e 0x29d447281a51a21))) (q (q (w 0x234419d83691af6 0x89c31541a5887e 0x313444581a494eb 0x3b447bf831317be) (w 0x19a40d886b504b2 0x30d43298d0b0a92 0x10ea0d2c92f0556 0x9c63348aaf04e2)) (q (w 0xbfc11382311eed 0x39ec1388f570c02 0x1ad448d88651066 0x194c68585d70a92) (w 0x24bc1558c350d52 0x246c78c8c349237 0x68c40f81b1034a 0x24ac2888f20834b))))))))) (q (q (q (q (q (q (q (q (w 0x68c2eb86691a16 0x78240fc1a51032 0x34ec45d491b8472 0x2a0a557c1a5103e) (w 0x207c45d8aaf1e32 0x380a0d1c1a3034a 0x447ab801b0622 0x69626884bf002e)) (q (w 0x359479b8adf18c1 0x293c5738d970a3a 0x20dc21f8701109a 0x14540d1881f908a) (w 0x14746b28908955f 0x6c435a8d970a36 0x293c4268845106e 0x10fc28a81a30e02))) (q (q (w 0x30340964909955e 0x366c25b4aaf964e 0x752606cb85164f 0x18c5c34c4d80d2) (w 0x322e0ea8103020e 0x276a56fc06915bd 0x359428e4d1180d2 0x1ad459382a69acb)) (q (w 0x2e3c46d4d9b8362 0xf74645837e9c07 0x1474701849f15be 0x322e7ad8d970a36) (w 0x39361bf81d51399 0x1ad43808d7b1915 0x242428a81a3087e 0x380c7ad8d9b1917)))) (q (q (q (w 0x320428a81a30e02 0x14741dc84649af7 0x2d226bdcd971af6 0x1a45a98109168a) (w 0x21925a2c5a31c9a 0x19a40aa815b178e 0xe6c1cb855896a7 0x2d145a98c0d0a3e)) (q (w 0x138444488db0ffa 0x1c046bd84e909ce 0x14540d181b10d6a 0x2d1664589090b46) (w 0x231a5a9c4e91ac9 0x14540d1870112da 0x34042194b45968a 0x303674a86dc978f))) (q (q (w 0x782680c7150ed9 0x372c3714d6583fa 0x18dc730844a9b37 0x146a6e5c8e50676) (w 0x194c64e4e4d893e 0x10d2586c2d1161a 0x41c05f844317b6 0x10fc23a807313ce)) (q (w 0x1ff426a85150d12 0x35ec48484e90e02 0x242628a81a31916 0x12ae24f84ab170d) (w 0x14540d1881f0fc5 0x136a40fc9090b4e 0x10fc5ef8475161a 0x14542eb881f0d12))))) (q (q (q (q (w 0x1b8a40fc909168a 0x37dc3c0490985d6 0x372c31984010e8a 0x2322586cb8f11ca) (w 0x23225a2c8db0a86 0x30525edc5bf18a2 0x314455087610422 0x941914c1597b6)) (q (w 0x342a628c36b06ca 0x30c3914c8b89aa 0xa1c40f4d7b819e 0x11941a08d629b97) (w 0x146c6cb8e851902 0x6c47ad8e030a3a 0x3dac14d43418d6a 0xaac17c82dd15b6))) (q (q (w 0x10fc3808c0b15c6 0x1a0435385150cd2 0x3d3214dc51b0932 0x21920b0c9db02c2) (w 0xa6c1a08e5392da 0x3cdc6c581088683 0x23446cb851d1eb6 0xd04464885b0536)) (q (w 0xa6e6e584eb09b6 0x2a0c24c82ab10fd 0xd0635385d71a16 0xf244c4487f8e02) (w 0x69432586cd0bfa 0x36cc5ee8d0b1506 0x69638086a702de 0xa6a366c0cb1e89)))) (q (q (q (w 0x166c4684d8b9602 0xd6479a8d629b67 0x2d4c28d851d1b2e 0x13a45c78f5f09d2) (w 0x26c443f8db31276 0xa6c2c981b10d6a 0x32c4f6429b9b16 0xa1c14d435990ca)) (q (w 0x207c14384db103e 0x1c5443d871e8537 0x92407b81650e6e 0x3d4c1338209048e) (w 0xbfc17c82630206 0x42240fc2b70196 0x32c40f887f9dd2 0xcec503481f856e))) (q (q (w 0x68c4b68e34940f 0x222c36441a38536 0x20d438786890556 0x68c263866905ea) (w 0x3c6456742f593a2 0x1c3c26382f51d72 0x16e442142f58346 0x68c17a870f1a0a)) (q (w 0x263439188ca8b73 0x2f6c0ac831d181e 0xe5c2a082db1542 0xc8c07b8d0085b7) (w 0xb6c3f88adf020e 0x33b4503837b072e 0x6c464a833b00e6 0x1d4473489ea85b7)))))) (q (q (q (q (q (w 0x13e4279844303aa 0x279c08b8107014e 0x39ec0398adf040a 0x232441088bd0fe6) (w 0x16e473982db10ee 0xbd43878bb1098e 0x3c2a08bcbdf0346 0xbd408b8eb91e32)) (q (w 0x45e0d1870f098e 0x3cb20d1c1d50ee5 0xadc17c42db9622 0x110e7bd883285eb) (w 0xa6c71a8b8b1175 0x297c6e944f992da 0x110e33484428b73 0x120422182870539))) (q (q (w 0xa7608b84f90e1e 0xda2221c06b160d 0x25b414e44818052 0x100e2018d70853b) (w 0x1b2619d8ced1bb5 0xd0e07b834314c5 0x2f742638ab51d71 0x17f478a89ae8ea3)) (q (w 0x1d4638787509197 0x152440f8c8b0fdd 0xa6c4bb829b0342 0x207c0d28856903f) (w 0x1d4414d89770536 0x1b2208bc117053a 0x19403583070c6e 0x69607a89cf1aee)))) (q (q (q (w 0x1d1c38c8b111481 0x27242c4429b8e86 0x136c08b429d8b0e 0x13e43878e72822f) (w 0x13e61138224860f 0xc1e08b896d060d 0x1b265888a410e41 0x1d1e0ee81d91cf5)) (q (w 0x45e08b8287060d 0x15aa183c5a11039 0x3c1a3a8c1790656 0x207e08b866911d2) (w 0x2624474c4991465 0x5247a085fd15c6 0x526334881f0cea 0x29143f784d519c5))) (q (q (w 0x52441f88b700e6 0x1c7c3ab4149822e 0xf8458647578466 0x293c42685970a3a) (w 0x10fc4218841106e 0x274441f481f93a2 0xa320a4c149103e 0xdfa0a4c1490e16)) (q (w 0x207e06481d51c9a 0x230a0a4c14913a5 0x165c71c4977904e 0x1c3c08b88491082) (w 0x1c3c08b89769393 0x209c61949778b3e 0x27244bb859f0e1e 0x169471c48278292))))) (q (q (q (q (w 0x233445e88430e1a 0x274c0a48117104e 0x41c40f81088293 0x13ac28e83dd07c2) (w 0x234c42487f900e6 0x2ec408b88b71102 0x207e0a482890292 0x1c2c413c9d11091)) (q (w 0x209a40fc117103e 0x241477f4827822e 0x209c2378b050d1a 0x207c26381491762) (w 0x136a0a4c81f0e1e 0xa2426d481f84b2 0x6aa0a4c149104e 0x554039801f1c86))) (q (q (w 0x19c407288451672 0x21743fa8895050e 0x308c15582bf094a 0x2d1446b8b2113f6) (w 0x232446d85c30b7a 0x22f613d8ddc904f 0x241656585a71089 0xc4c18c876b1129)) (q (w 0x9ec71d49779756 0x217424c87f512ee 0x2c846118b29057e 0x1c2462186f911ae) (w 0x1a1c2e185bd0bee 0x25de46d85091192 0x7a4e4c13b0a71 0x25dc4598827117a)))) (q (q (q (w 0x236c4648287108a 0x3c0445f4a33914a 0x25dc4598827117a 0x236c46485c10b7a) (w 0x56c3974827914a 0x3a4446b472f917e 0x1a1c2848d68917b 0x2906144885c92ef)) (q (w 0x293e77285af1301 0x297e0ad85a51a71 0x225452f8ecd117d 0xa2c4228a4f08d6) (w 0x3b1a527c8db0b82 0x293c5204a5f88da 0x24145194a41914a 0x293e46d88c9117e))) (q (q (w 0x217441388031089 0x22fc2a28905149e 0x236c4648a4111a6 0x211461188bc920b) (w 0x236c2e185bd104e 0x168446948279192 0x22f648288c91482 0x22f44138a3310b9)) (q (w 0x22f606989e6904f 0x26ec2c985b30e5d 0x217438288bd112a 0x24161458289108a) (w 0x1dac519cc2310b9 0x16f42ca8bab0626 0x262c46b4a418b86 0x41c0768d08949f))))))) (q (q (q (q (q (q (w 0x21140ba807312a2 0x93414380e504e6 0x15d40c28a4f10ba 0x290445f866d0b36) (w 0x12b415588950fea 0x27ec35f8499094a 0x170c41285bd11ae 0x241446985c10b7e)) (q (w 0x1fd641388a511b6 0xd5c38c83ff083d 0x12dc069810900d6 0x6840c587430f06) (w 0x2bc442e828d056e 0xdf41ba81c90932 0x72615586b510f6 0x1c045be8a83117d))) (q (q (w 0x16f40e4851f06a6 0x15cc19f85750d4e 0x234c2e085bf0b36 0x236c48287f50556) (w 0x22fa0e4c827114a 0x12641a98c3516fa 0x2d6426f851b0a3a 0x72417c82dd0e02)) (q (w 0x16fc2de859b0ae6 0x234c3fa86a70b82 0x209c45288db120a 0x5c00887928393) (w 0x33fc3228d2b0996 0x1a1c4128db5121a 0xdd62848aeb0d4e 0x92c1438b711089)))) (q (q (q (w 0x72e43d81cb10ba 0x235c71687031a55 0x2bcc0e58c230d9a 0xfe46e9863d05de) (w 0x360432986450cb6 0x15d4199833f030a 0x11b4469859b0ae6 0x16fc2e188250b7a)) (q (w 0x1a1c38e88950b82 0xdd20e5c8b30a12 0x1c0c57583cf05de 0x2a4428486871886) (w 0x21142ce85728497 0x16fc144828711a6 0x235c1baca330b82 0x72c54883330496))) (q (q (w 0x72e45985c30b7a 0x170c2de833306e9 0x1014234845c8497 0xa1c039884486eb) (w 0x40c069885d020e 0x1a1c1258375112a 0x2baa125c0ed0a12 0x9f412588d70e06)) (q (w 0x72445985090396 0x72641388db114a 0x16fc2e182e70dbd 0x17e455341c98392) (w 0x92e322845c8397 0x346a1bec0d31675 0x10722e0c5c10b7e 0x1e0e15585c392ea))))) (q (q (q (q (w 0x1c2c61b47f58932 0x21ee2ed817a904f 0x3dd2482c7111171 0x2df24bacc0f0776) (w 0x11824fdc3190b2e 0x32f41a74a338c7e 0x35415b8ad89483 0x2a9e44588ac9543)) (q (w 0x215455ac06f0e2d 0x53c0f04acf8f9e 0x32f41a7858b1796 0x177c30d861108ba) (w 0x345436986d50c7e 0x102c4ac81110236 0x1aa429985370716 0x6c4567458b8976))) (q (q (w 0x14dc09e893d0b16 0x12ec29983f50d52 0x24f61fa813c8c37 0x162c25d85330a6e) (w 0x1f347c4888c8b17 0x12ec29983f50f96 0xdaa2c5c58b0c36 0x1c8a30dc10717f6)) (q (w 0x2b3e1bf80ef01e6 0x2bc60a881530cb9 0x2152582c05d0509 0x24c2583c8530362) (w 0x1e82149c8a90526 0x2054586c1170362 0x2cee00c800f002a 0x11a458b80e9193d)))) (q (q (q (w 0x81c0d74b45880a 0x2d4e0ad80730bce 0x2df22bec57d0a8d 0x1e2436f4b8b8632) (w 0x107c2e6899e971f 0x267e6f382ab0daa 0x41a5d5ca210211 0x6c4604406d80da)) (q (w 0x19fc6214bb192fe 0x2f761f78e4897b7 0x6c1c9830b1b09 0xfc46c98c09002e) (w 0x30de2838ca29867 0x162a48bc63f122d 0x18fc1254c438a06 0x2b763248adc8497))) (q (q (w 0x322e37e86170ded 0x32421a8c45706a1 0xc2a22bc603068e 0x1be2648c0fd01f6) (w 0x328e3848dc91ee2 0x338e6038ed30889 0x8608380210205 0x363a680c22d0c41)) (q (w 0x1d3a68dc2bd0562 0x229a6b4cb551656 0x161a453c67f0a12 0x35c633b85450b56) (w 0x362e6e4805d1bb9 0x3d5c6c7c4c50865 0x1a6c61684609b27 0x32ba616c6490ca6)))))) (q (q (q (q (q (w 0xdfa6e5c6470cb6 0x945694ddb893a 0x424210841d0082 0x1142bc40258206) (w 0x38b63ef81070086 0x38d65068b2b1c3d 0x24e633880e51271 0x103412a80fb0179)) (q (w 0xc34187845c9c73 0x1a642bf845c9c77 0x1dac00e469988da 0x126425284ad0f42) (w 0x3936389862e9c87 0x15a260dc5b11836 0x1a4c44e4e698b56 0x3a561458f609ce7))) (q (q (w 0x55431a89930acd 0x3a8615c826704c6 0x3ac60d88117111d 0x1a3c41a8e2302d1) (w 0x54c2c64ebd90a6 0x14347244ecd829e 0x45c5834ed38a1e 0x1c4465c4ee590aa)) (q (w 0x15a464c89e29dd3 0x2a3264cc5b30cc2 0x3d9a546c153029e 0x19a45784ef58bae) (w 0x5427a4efb880a 0x111227ac153029e 0x3a92780c40108f6 0xe843c8439d873a)))) (q (q (q (w 0x3c1e3538efa9d4b 0x3daa5edc50917b5 0x53470d4f0b8d5a 0xcdc1b24e1b82a6) (w 0xa47084c0f981e 0x3c1e33f8f069c23 0x3c4e35387011505 0x2a660a9814d1531)) (q (w 0xdd2063c0c710f9 0xd3c233487d869e 0x3c661e3834e9e2b 0x1462505ca0b0839) (w 0x5342c04f1d89de 0x2ffc139458182a6 0xe147854bff900a 0x34c3fb4f0b8716))) (q (q (w 0x39143c288049e6b 0x5340a880bf01a6 0x1e1433588048f0b 0x1ae4131478581a6) (w 0x142438e46b98c6a 0xae415f8bfe9c8b 0x53400a81510556 0x140c25c853697ff)) (q (w 0xe2c281887c9e6f 0x24e6264893890fb 0x1e6450386851041 0x3cee00a8019001e) (w 0x3e27a0c2dd05f1 0x12cc390840109e6 0x33c06980cb0186 0x3be44df40f98f0e))))) (q (q (q (q (w 0x19e4236845c8803 0x9343358d568967 0x31406887209aaf 0x3d1633684389df3) (w 0x11ac0504f4d88d2 0x3d6e33884329eab 0x10ca259c5090965 0x9346a14f5d8992)) (q (w 0x1106220851c9a87 0x11227afc5031979 0x37ec0844f618c66 0x1c0c2c54dfb820e) (w 0x151476b858c9ec7 0x30c38c4f678b52 0x15043eb86c29ed7 0x1f5e4b98df08d87))) (q (q (w 0x25ce2a08599174d 0x24d2423c8470835 0xa2c4704f718d86 0xf84254851e9ee7) (w 0x3dde1a381ca9eeb 0x73c0f881fb15d9 0x27be4f788e095db 0x2482698cd310871)) (q (w 0x3dee388867b0b66 0x1ff406582b7148d 0x3dfe15c8e64948f 0x291c7c0c4d511c6) (w 0x1ff2523c49902aa 0x3e0624c8a451f02 0x1ff2799c03b1e65 0x101c2128a451b4e)))) (q (q (q (w 0x2cdc21b44258812 0x16cc5e384251b4f 0x74c0fb81f900e6 0x291c799818102f6) (w 0x238442682590cc6 0x10964e888ac83f3 0x23840fc884d08d6 0x291e273844a83f3)) (q (w 0x7e25e3c4051ea9 0x7e644e89ef1ee6 0x169c2a28dc71099 0x2c524f7c5931b66) (w 0x141c2818f571b1e 0x1e9a6c7c66d080a 0x169c4f7884d02e2 0x7841518d0893df))) (q (q (w 0x2f2c12a8a51032a 0x21327aac68301f6 0x3dce05f816f13ce 0x3a453783cd1b69) (w 0x134425f84d5162a 0xd2440b4f838856 0x134c26087a7162a 0x238c16187fd01ba)) (q (w 0x10ae432842b1f06 0x2bda7c1c2b910c9 0x1c6c3a782050bae 0x424426806b02da) (w 0x3a401f8f5313ce 0x222446d88330f4e 0x238c12382490cda 0x99401b842b1f06)))))))) (q (q (q (q (q (q (q (w 0x55405f886504ce 0x37415b87fc8857 0x3dcc43282670856 0x10ae05f8155113a) (w 0x118c24283cd1ead 0x3dce3418405180a 0x19742448f771ead 0x27bc3418f730172)) (q (w 0x19b420288331b66 0x324205cc55b0076 0x10e401d84899066 0x2274336842b080a) (w 0x1cc120884c9f07 0xccc1e783690c52 0x146c1ed84df08be 0x126425f8f570a3e))) (q (q (w 0x3e2e1898b3f0fba 0x117a389c7130c49 0x14627c6c3cf07a6 0x2725a8c36516a2) (w 0x88c6de80851b12 0x130424281cf0472 0x1c4c7c68bd70c16 0x1f747c58b5107b6)) (q (w 0x32bc3448515167e 0x2e424c85610626 0x3e0c7b981f91a62 0x101421c84370076) (w 0x20cc44e866d0856 0x2e6343871c810b 0x3e0c04288bb1b1e 0x1a1c2334085913a)))) (q (q (q (w 0x11e40528db096a3 0x19403583dd07c2 0xda41b28bd70f4e 0x119c19983470696) (w 0xc4c44488db0d06 0xe1c1b44d318076 0xe1e44e84050626 0x8140c584791d45)) (q (w 0xf3c4b1857b17ae 0xf8412086290bd6 0xccc1b283db07ba 0x222446d868708ce) (w 0x19442688d10626 0x1f742b0838700e6 0xc946988313167e 0x101404284691176))) (q (q (w 0x9844324387913a 0x1b1c32e824504d2 0x147411383db0c5e 0x1b1e0aa82ab05fe) (w 0xf243148da91235 0x1aac3548f5707a6 0x101441986c70dae 0x156c23488bb0cda)) (q (w 0x137c44e84270ac2 0x2132228c08508a2 0x1b1e11382411722 0x1b1c28e83db1c99) (w 0x137c3ee88bb02aa 0xc4c59f85610d12 0x1f741c384511176 0x11a445d81f9167e))))) (q (q (q (q (w 0xe1e042889d0626 0x169c426816d1ea9 0x156c1c38db313de 0x22740fc866d1066) (w 0x21340fd8f54870f 0x27bc2d385451c7a 0x114633688331b66 0x81c0f380af1269)) (q (w 0x2be03981ab1722 0x156e38d80651631 0x236c28f83e10f02 0x30c06783b71112) (w 0x21340b7886504ca 0x130458a83b7015e 0x1a7c35082bf0ffa 0x238c35e8e070d8a))) (q (q (w 0x222446d85cd0bae 0x2e5c228849902aa 0x22ec1c3842b0cda 0x22740fc808508d2) (w 0x1940238106815f 0x1edc3a48d230ac3 0x15e42b982110bea 0x137c5ba84670666)) (q (w 0x126420281a10a36 0x18a411089628d43 0x147c26f83db08ce 0x6141138d090a36) (w 0x10140aa81ab1722 0x213403986590932 0x14fc71e88d10d42 0x114405785630c96)))) (q (q (q (w 0x22ec3368387172e 0x7e4215808508d2 0x2fe42b940af913a 0x1c4c28d85eb09be) (w 0x38f4325853f11a2 0x13441d783a50ac6 0x12642028689015e 0x10ac3368b9708a2)) (q (w 0x21423488bb070e 0x38aa057c89d03f2 0xda40838029014e 0xccc03989e7182e) (w 0x137c2da8467109a 0x222428f851b07c2 0x22ec2a4840502aa 0x12642c9808508d2))) (q (q (w 0x19b4057855f172e 0x216343842b113a 0x23421c3c0730c35 0x21605785a9010a) (w 0x3ec58f40af932a 0x2bc42681710857 0x13040084085810a 0x273442640af89a6)) (q (w 0x29aa350c0ed08a3 0x42389c683068e 0x258e79984c50972 0x6024f7c43f003d) (w 0x39dc4684a6b803e 0x213421f8a6a9633 0xb0c7324a6b810a 0xf3458a84d30ffa)))))) (q (q (q (q (q (w 0x118c23088e3090a 0x10e424c863f0cd2 0xec20281551e66 0x322458a4b1f806e) (w 0x4ac55887fc97af 0x272248c4df0922 0x12445eb83d50792 0xf5626f8c290fba)) (q (w 0xf943ee8c470139 0x119c199837b07b6 0x10a433488e307aa 0x3e021eac4050c7e) (w 0x2c7c1ea8b9700e6 0x73c0f881fb03ee 0xdc4f7886502fa 0x29ac005802f0076))) (q (q (w 0x35d452d884d02aa 0x22740fc80850d42 0x10e42838a3282fb 0x11a4202803712c6) (w 0x1e9c2838cbe83e3 0x131425c80df162a 0x6043388f5b0872 0x7c6234840503e2)) (q (w 0x19c45e98ba11099 0x11a40f8803b0302 0x1014350817d1176 0x34220bec085113a) (w 0xd3c0f8c2f1032a 0xf541a58b1887ab 0xf340e781d31572 0x19c423184610306)))) (q (q (q (w 0x231c0aa863f0c8e 0x2f4c202803b0626 0x39da1eac03b080a 0x1182214c8d11d86) (w 0x12461c083850a26 0xec4198c9107a9 0x9541788d0887ab 0x73c0e9834b0f4e)) (q (w 0xa1c289818308ce 0x12243438b19032a 0x2ae41978381070a 0x10140aa83d508d2) (w 0xf5601d8313118e 0x60c0e781d303e1 0xd2c3d38c01016a 0x1014419868308c6))) (q (q (w 0x10a41ea842f0076 0x5f418988c702aa 0x2d644e81f9010a 0x2d20f8c429118d) (w 0x2d6419803b1922 0x21921eac0bf1c31 0xf560aa83d504de 0x12643388f7f10c9)) (q (w 0x5541ea84350872 0xf5644e80b5080a 0x32fa214c4c51999 0x40c26f87a701da) (w 0x27b4432851b105a 0x135426887fd162a 0x22ec05f80370932 0x36147b684390866))))) (q (q (q (q (w 0x5541ea88e30cd2 0x227404280b5080a 0xf56334843a806f 0xae43fe88e309aa) (w 0x99413086cd017e 0x348c3a4881a885f 0xd7c1ab851f0a3a 0x139428e4439974e)) (q (w 0x1c6c2bc878106a6 0x42408380a71b3e 0x38b418b831d0872 0x15043618829174e) (w 0x222446d88d103e2 0x2d1c30d41f1918e 0x306a1a9c35706a6 0x21943638f8107aa))) (q (q (w 0xf6c1f282870fba 0x1a24084836b017e 0x1c6c3ca43d59176 0x10bc13382490572) (w 0x404143886506b2 0x65434384051112 0xc5c0aa81a103e2 0x147c23d8065063a)) (q (w 0x2ae4463835f0a3a 0x7e4042817d016a 0x227401b84691176 0x91c72582fe862f) (w 0xae44d285d10e42 0x219447180c3085e 0x2fc21d86710cd2 0x147c24c83170206)))) (q (q (q (w 0x17341ea806506be 0x7c40ca888911b6 0xd4c18e81550342 0x11a445d88c70d0e) (w 0x5f405a8ab9006e 0x227420281f9010a 0x10bc31c85530aaa 0x7c40ca828710ca)) (q (w 0x68420281550d0e 0x231c01b84691176 0x2140be80b51572 0xbfa01bc89d03f2) (w 0x2132042c1ef03d2 0x151443a40b59aa6 0x2c405b812682fb 0x32c1618266816f))) (q (q (w 0x4b4245811283e3 0x399440d86be8227 0x33c22488c10782 0x18d431d82491202) (w 0x2192096c26104ce 0x18411942c3850e 0x1d2c390875901ee 0xbfc17c82090ea6)) (q (w 0x91c13380cf00c3 0x213416182b90492 0x238c0aa888911b6 0x1092161c8ad022e) (w 0x238c2e882c3006e 0xdc456889d022e 0x2ac51442c383f2 0x83c3a987210157))))))) (q (q (q (q (w 0x6a403482fd052e 0x222446d804b035e 0xbe2025c63b02aa 0x1e9438f82b1052e) (w 0x45c47188db0ba6 0x7e401b88ad113a 0xe6c0b442978586 0x12c1148297073e)) (q (w 0x7e42d38037115a 0xc5e1168b90852f 0x7e40aa85a7052e 0x3dc55b8900852f) (w 0xbe410487530e42 0x33c1d0808505fe 0x92412382671cca 0x21340b788650572))) (q (q (w 0x236c16188c7052e 0x45c47181551112 0x7e401b88ad113a 0x1d3c055874c852f) (w 0x169c02540ab8452 0x2194143884d0156 0x1afc61182bd0562 0x238c46d8635052e)) (q (w 0xdc456889d022e 0x169c426404b83f2 0xa5e2d38b908157 0xa1c01b8e051159) (w 0x5540258ce710ca 0x22b444e811711c6 0x2db201bc1f9006e 0xe5c191404b9622)))) (q (q (q (w 0xa140db807683f3 0x299c0098091013a 0x2d146df813d03e6 0x25a4355812105aa) (w 0x19a436786d512d6 0x2c5c59a8c9f098e 0x23ec1d683a30702 0x101434384631b0a)) (q (w 0xaac4878de6836f 0xc4c78742c39a0e 0x33fa1a9c41f083a 0xfa463f43598a06) (w 0x19842a28e6887ab 0x16cc3858f2a885f 0x12263848b7a8873 0x1be2245c27d0df1))) (w 0x335c486827d0d32 0x11b4383867b0ca6 0x348c6910a12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1026920227353051177),(16,180229),(18,3911124121526622322708),(22,515044718533180521813973803150),(25,66498963705999737574629509),(27,139649050722388),(37,262463237744567271133980827654),(42,13825794191),(48,2150150839503402615269437940580356),(51,468400752277372935),(54,2751643665),(56,57177356402705),(66,892973),(69,631419546256495266526410383522),(75,8523726907),(80,9187451443338951557268),(85,1144006672785547369),(87,995412629462950021),(89,7342691439533838475398),(90,628943666177924521367224434728),(91,6936696433976968110220),(92,1013431976379195542),(93,117661972979867),(99,14647097636781151133702),(109,6678478045741919027240),(120,5838635027),(124,8214690355266556165292224770646037),(127,14362534021),(133,10404369013426366930965),(135,75566055071188231870718099),(137,465521675725580317569332691084),(139,139102516093015),(142,467994533489602041545992814728),(148,66498963579883003948712076),(150,309516142871230884815804071958),(154,51681207427091),(156,51680335224854),(161,15089819494550180372486),(162,262474119626695511910847709250),(163,224307217989731),(164,1139536064345866327),(165,1121517267924459668),(172,468429889603969032),(174,55531914207237),(176,468429893160837125),(177,10773132750418941878276),(178,10773348923201055662084),(179,10773348927599370608644),(180,57179973910569),(187,8707908163811694452869),(189,810742502202318980),(190,1044962122512515238),(191,1026915284316102788),(192,1026919682362613892),(193,1026919682631049348),(197,1324083581899038726),(198,88859885123832280323784710),(207,1035923583082487942),(209,1463717712080592900),(210,57181517570088),(216,16979255381),(218,68726725271643),(219,42540448223623212409337690393318686870),(221,69827377856572),(222,73753072026006976002859156),(226,68725181653069),(227,1008898681883779112),(228,876630),(229,9076843046387611984070),(230,6510329935),(234,1842020080779714564),(237,495453140528382039),(239,68726724976693),(240,102266259734690),(248,68723033800733),(250,1153052362061512877),(252,11953940565911451246596),(261,3837386693624248025165),(267,860289795288826018),(270,1139542110049312935),(277,385041),(279,4026900497),(282,837766848812695697),(285,20605184107795874617124120365495451668),(293,1103503968993730758),(312,42540427899123949468938286470893379765),(315,1121523314164293729),(328,69825297096763),(329,1139547061610004600),(330,8523726942),(331,66523675041828),(333,1328598175904317446),(334,74357719601440902302318798),(338,9076897086833086128283),(339,6510313559),(353,76473007712841922416910356),(354,139649251729448),(356,1139514621721690274),(357,1139514621251829917),(363,138551150149788),(365,32038969464750270773895174),(368,8523309085),(378,4161183773),(381,163422896224259110650398244873),(384,80273342496835),(387,125355265302633),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(395,57177624879140),(401,11953940565911115702276),(406,116561924366468),(407,125358017388676),(408,125358554259588),(416,9445881522748061950049),(417,495453140528324615),(418,12027736550504854511622),(422,140204444541154),(423,126457663250566),(424,1035947224662728838),(425,77380587539208613629698068),(428,9076811514592278274198),(435,1139536614907093149),(440,14563614787),(442,9076811516241478590662),(445,57179973926953),(446,52232507088949),(447,15053020595190753755202),(449,923326993851793540),(451,74357129229057796870897705),(452,932334193106534532),(454,114912320618537),(455,986377388634980484),(456,468429893161197645),(457,119860593524899),(462,57180846399558),(467,9445872495206566863053),(468,121510263562372),(479,9003002018100078084165),(490,9187491980684071469263),(497,68725986926609),(507,14647012043646870560774),(512,77379554481079015601078406),(513,6308945939),(520,981902380739747986),(522,76472970819332340091953300),(529,1121518367436087446),(530,139652339056681),(532,9445746394417000456352),(533,1144032512986611838),(535,1121523316177797284),(538,990910679573102740),(540,76473745668178220313641128),(542,9261364524272049627284),(544,436896998181437463),(545,57181383213061),(552,139649252048918),(555,9408884439714182652111),(556,8265145763751085457574),(559,999917878962077846),(562,6510272582),(576,468412845562855429),(577,68727664844845),(580,9408884439714115485872),(581,1153061708313116823),(584,628947897159993720095985213590),(585,5071206585475893846513996392792251),(597,20605184110272661131733090320148119556),(601,9408960997608574828742),(602,77380587606836831250038941),(621,139103724535895),(634,1108013067185864867),(636,8781505959233355628593),(648,9445881522746383900834),(658,9335047913926496256052),(673,140204712976574),(675,15436906723),(678,3726688205987186515988),(683,1139538264174731440),(685,218257487446020),(686,77380587629359780612186260),(688,319495),(691,1062977070777794724),(694,1071984270166614182),(699,69827176439887),(702,128108407316679),(703,131407277514886),(704,1099005867796832419),(705,544758907138607916221928480809),(709,9445872500154973249752),(711,1148545463832068262),(732,9408803352377679986851),(733,8707894651363544965284),(736,66527634972742),(737,414377898989232148),(738,53332018856013),(739,1819524075560099884),(740,563017029469773901),(741,468430992874152015),(745,1639370194458083372),(746,1639378441399271468),(753,9445872513899338244253),(755,454892702174330888),(756,1135037413527748780),(761,1648378493358686254),(762,1648386740299874350),(770,77380661434351572665778333),(773,1144045712428351662),(781,74357129229057796870897672),(783,46732801359901),(784,8389001261),(785,68726725238869),(807,323987033116837066767743952338959075606673),(818,136905640345652),(838,77380587629369676418220245),(839,1026919676791791668),(840,9408970018003177185495),(841,8523849781),(857,1144052860663316666),(860,563017579627978772),(865,57181517684783),(868,1823994134915072006),(869,1071984270166769855),(870,135251070722077),(874,1153060608667254972),(876,1148557009912430812),(882,77682892848727232232439986),(884,110016824845891427021455428),(885,2576128491365168170659189658861612),(892,1153061708313116862),(893,69827377684542),(905,8523409190731657134287),(906,1751936540138848260),(907,5704687624),(908,1769950938648330244),(909,1787965337157812228),(910,9076811516241478590614),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(914,7748447747163028619411),(915,3318031),(916,3350799),(918,3252501),(919,1026879545892315177),(920,3318037),(921,712711),(922,3318043),(924,3219749),(925,3252517),(927,3350821),(928,563007134804353069),(930,3252519),(931,1153060607593242805),(932,3350823),(933,1769972931565568044),(934,1787960941393371154),(935,1783483730447679532),(936,73753182891143744342892677),(937,1819512527466643500),(938,1842030525603495980),(939,32038674262801896899411984),(941,1176501089039917271056484411686916),(942,563007134804754509),(943,14352044320389790793794),(944,14499618272979467206722),(945,68726724984891),(946,1148541614803321039),(947,9261310487124506099878),(948,307041168527758110209454997532),(949,8117535783463230546077),(951,3252549),(952,3318085),(955,3252551),(956,262472305868950137102397882384),(958,14942340130748496445506),(959,544992186539229222),(960,14610298737421724516418),(961,851230912812589076),(962,139099160354837),(963,3318109),(964,554003234286264358),(967,1010191112170163812991679184962),(968,2150173130585465956269840052797468),(969,80273342496875),(971,722988418703555085364703068164),(972,756685010740740136),(974,1026900988382969956),(976,954843394345042004),(977,1134987379439861884),(979,1143994578694602878),(985,963850593599782998),(988,1035908187637710950),(989,1008886589873487968),(990,810728206269186100),(992,544996034964398118),(993,657604719426961424),(997,1153060607526371541),(1003,4612140932571314167849),(1007,544992186538844167),(1008,1139532212699037724),(1012,54429382639636),(1018,995399427202392084),(1019,454910295165706260),(1023,9187550532977523703905),(1025,140203236540585),(1027,20251647521559262446026768),(1028,633901772789241148365995319316),(1030,604183958513249642429562200156),(1031,9408960992110882447510),(1033,9224493560170953719986),(1035,972895731307823239),(1037,15053034108739421585474),(1039,139103723774005),(1041,1139534415213011092),(1043,9335174024613211054177),(1044,544994935452770340),(1048,633901769136772302178475221033),(1052,3837377668281373466660),(1059,3837377681477190844452),(1064,3837377668281373466665),(1071,53332018634781),(1076,138548934582325),(1078,2150098844208105591415719610859524),(1080,1117012568181407864),(1082,1044962122311188646),(1084,127008761233577),(1085,8744788114220317450372),(1086,74357424422003927749927046),(1087,32988905766917),(1089,1116972980930379896),(1091,9445881522747256512685),(1093,1040444),(1099,47834460241940),(1107,1148557008301646014),(1114,9335065910730000933012),(1118,5704687657),(1125,5192928284427981484696330325885084),(1130,572025878461669447),(1132,572025877991931983),(1134,77380587498728999716487330),(1138,56631157776466),(1139,463924093772251215),(1140,14967087201),(1141,5704687638),(1142,69827377741886),(1143,51682885672982),(1144,68726255427661),(1145,8560329674632410701911),(1146,46733271195701),(1147,9408812373322977894598),(1148,68725987065933),(1149,76472970819351584565772492),(1150,1153061708313116883),(1151,3557163037),(1153,4026867729),(1154,1157563659410440288),(1155,2751627281),(1156,69826371108911),(1157,5838807047),(1158,9408852906269715611798),(1160,69827377725500),(1161,1067479017848799284),(1162,50583642480708),(1163,1153060609405583580),(1164,495453140528439366),(1165,837766849014022289),(1166,13540387581146570522690),(1167,9408979025203170083004),(1168,9445854497302006997205),(1169,1148557009912398040),(1170,4612176961917619044372),(1171,1139538264443338948),(1172,8523726935),(1173,9445881522748867313852),(1174,9408979022453115945148),(1175,1153060608197492924),(1176,139104663568468),(1177,139104663273524),(1178,262470492037476332793191841836),(1179,1148549309102653602),(1180,1013428127954018461),(1181,8523259933),(1182,123709085196444),(1183,1026940575633997924),(1184,1564849),(1185,9335025395928627650708),(1186,454896551270359060),(1187,1153060607593390268),(1188,1153060606586618013),(1189,126457663250575),(1190,1071984270166769830),(1191,1071984270166769833),(1192,140200551743650),(1193,1153060607593250925),(1194,47834460618772),(1195,69825498669118),(1196,1139534415481462938),(1197,77380587521269540660576461),(1198,46733808001044),(1199,1148557008301629628),(1200,9445872513899069612189),(1202,9445804950007913750725),(1203,68914527372429977790414868),(1206,1040471),(1207,1071984268623085677),(1208,74357940935341590908985522),(1209,463926293466570793),(1210,3837386685927398170694),(1211,9445881521098324631703),(1212,1139547610493419735),(1213,68725651447861),(1214,274854729019115366590001463342),(1215,981902380337037398),(1216,1148554810553598168),(1217,1040432),(1218,1450111),(1219,14966317178),(1220,9445881522749001547998),(1221,8389484597),(1222,2150190453584585897409895756611588),(1223,8523849822),(1224,9002970490152766119957),(1225,130300517498933),(1226,1237033),(1227,55531511914578),(1228,572010484829167686),(1229,463926291520200745),(1230,8523620432),(1231,5192923322689463487431827654090772),(1232,3984965149814021595204),(1233,9224480056518695862459),(1234,8389115957),(1235,9076897086833690337467),(1236,3837377660034230853670),(1237,14966317181),(1238,76473634987712128990462130),(1239,860291444757594268),(1240,1035926878462746676),(1241,90713266470932),(1242,1450044),(1243,69827377725493),(1244,454917442998018089),(1245,1153058409375523029),(1246,9003056068993060806852),(1247,117661570228358),(1248,9445804950007913750701),(1249,77380550686333686760734924),(1250,1148555905367113890),(1251,8389042224),(1252,77379554490089513994657937),(1253,8560320698775009263749),(1254,335894),(1255,712712),(1256,712745),(1257,98967321501748),(1258,9445804950007913095221),(1259,563000534983155732),(1260,1237000),(1261,3556835333),(1262,98966516178965),(1263,14026547292),(1264,130300517498972),(1265,9187541525778134745284),(1266,414377898519330836),(1267,335892),(1268,74357940935341591244529842),(1269,55530035380265),(1270,29139474292756),(1272,8523620444),(1273,4686022489958167199788),(1274,1071984266475053137),(1275,1237012),(1276,1071986469256175665),(1277,59380540940373),(1278,6641584539998488272936),(1279,77078097897519442973646995),(1280,68725986992181),(1281,563009333223923732),(1282,554002134774620228),(1283,468430991934390313),(1284,851279847053607069),(1285,563000536660934676),(1286,563000536661000252),(1287,141303955308668),(1288,98410317651988),(1289,1122324),(1290,1139538264443338916),(1291,382843355278901268),(1292,92370050818182),(1293,46732801359908),(1294,51683154124822),(1295,71333560125763489279221905),(1296,11275468809),(1297,77380587552798587014054061),(1298,9002984003701568995476),(1299,69825297104947),(1300,712724),(1301,13355458647),(1302,53332622876701),(1303,77380587606840682627981486),(1304,9187514495383337353363),(1306,139099495915605),(1307,42540427923887283726365847542163538070),(1308,9445881522749001547966),(1309,8389001245),(1310,9076798001594171441302),(1311,1099008066954502308),(1312,609136020754362200886062203079),(1313,3556950035),(1314,3557007368),(1315,436896997912920086),(1316,55528894308390),(1317,69827377766462),(1318,604181237950603217833564741682),(1319,16912310325),(1320,9224480056518695886995),(1321,117659825143860),(1322,8523825239),(1323,1035926876180766772),(1324,1153052362061488304),(1325,125355601207437),(1326,57177826205734),(1327,9408961008055076266199),(1328,8523669591),(1329,4058752127208035762198),(1330,139650795946157),(1331,17047216301),(1332,1121523316177813670),(1334,9076811514592278274246),(1335,118761685827731),(1336,1117010915222388856),(1337,314470321470415540720478142508),(1338,1153052362329948209),(1339,1071984270167023791),(1340,9445746397715736682656),(1341,9445746394417134690464),(1342,77379554476576516559077533),(1343,56631157776406),(1344,9076843046387409870919),(1345,1153060609606852796),(1346,55531042127892),(1347,1139547610292060348),(1348,9445881518900173889726),(1349,1153061709118496990),(1350,1071983719337214115),(1351,127558852305022),(1352,9408852906269715513494),(1353,1040457422433992870),(1354,1135011021691650204),(1355,495453140528439334),(1356,139103590449315),(1357,74357940935336641697374386),(1358,69827377668125),(1359,1148557009912176828),(1360,46733808017437),(1361,8523849815),(1362,9445881522749001154735),(1363,139652338729020),(1364,69827377872958),(1365,77380661402821425928437922),(1366,9261364533069014925476),(1367,40546078805587566226675590888072388756),(1368,68725987065885),(1369,1035953269560516713),(1370,5704687633),(1372,1144039658134380649),(1373,1026937271394050132),(1374,98966516506685),(1375,9445746397716005191887),(1376,9408974512256620175567),(1377,1026919679208005684),(1378,1135032458745421929),(1379,9187491977934352736390),(1380,55531042111529),(1381,140203236565161),(1382,9445872506201682968733),(1383,32039854985043497655132164),(1384,14227832899),(1385,32039670540121858879045636),(1386,55531511914525),(1387,5704491016),(1388,382843355748802580),(1389,9445881522749001294014),(1390,1130522268155822230),(1391,2751700997),(1392,6510313563),(1393,1148557009576755388),(1394,53332421550148),(1395,69825498669085),(1396,69825498669141),(1397,9445881522747390746814),(1398,9445877007603427811493),(1399,6510305365),(1400,1126035163149123747),(1401,696339),(1402,77078171589914098054824056),(1403,626471413061253001856599474333),(1404,454892702174257172),(1405,4501446957881608257557),(1406,1148557008100040866),(1407,108312969494662),(1408,126459139006569),(1409,207993875794555023565875363844),(1410,9076694405056497369223),(1411,1139528367697461300),(1412,468396903785209861),(1413,73752592536779443454517405),(1414,9334710100518767632471),(1415,9335174023513095176360),(1417,631424986680919950936589779111),(1418,1144034165945630846),(1419,1139534415213011077),(1421,218258762907689),(1422,544758907139085345617897300116),(1424,16912310332),(1425,110016861820448766920720460),(1426,124809201172684),(1427,2515281262251981731506388558430236),(1428,8389484636),(1429,8389361723),(1430,9408965508355497582782),(1431,69827176046639),(1432,6174711875),(1433,69825296998447),(1434,130307430326404),(1435,1220616),(1436,1098981675319459988),(1437,139102583545977),(1438,37480722203628425615786028),(1439,57181114761233),(1440,486445941139406933),(1441,8523849787),(1442,76472860093849494552281234),(1444,3984965149810598518789),(1445,1639378441399271473),(1446,1148557009711120606),(1447,55531041947701),(1448,999917328870719638),(1449,468429890140889129),(1450,8389361709),(1451,57181114851396),(1452,1148557008100319422),(1453,4021858637960634998792),(1454,8523620411),(1455,1135025313731870844),(1456,55528894341140),(1457,563007134804648013),(1458,1148555359436914878),(1459,468430992672219143),(1460,468429892288651341),(1461,752191854459822088),(1462,1819512527466668073),(1463,468430992873758767),(1464,5704589317),(1465,486445391383175204),(1466,468430992672809039),(1467,4612172464368527114300),(1468,1639378441399312433),(1470,486445941273698372),(1471,57177356419108),(1472,119688342092277903646015517),(1473,32040297616812779986280454),(1474,468429892825489444),(1475,20605184100368234123130393486312914948),(1476,77380587498732848476881044),(1477,486445941273698389),(1478,4575283464424686755886),(1479,4685968447862754230310),(1481,207993875794555024665588318212),(1482,53332622827535),(1483,9003002018100078477460),(1484,8523595835),(1485,123314344747336099095494722),(1486,37782769240639187515318308),(1487,1153058409308528856),(1488,1220649),(1489,794703),(1490,1024059),(1491,468430992672825423),(1492,9408947493956987895931),(1493,11275468820),(1494,1148557009711014095),(1495,123314344747337198137344066),(1496,9335034403677772824780),(1497,9445881522748866920621),(1498,8523210793),(1499,999917878961684551),(1500,269902968788186869195566759980),(1501,33551602663459632861003820),(1502,76471494859125663271723153),(1503,14832099425),(1504,9335178538108174434461),(1505,1153049061915754605),(1506,68725987065941),(1507,1121514519011033236),(1508,8523218991),(1509,127558852821167),(1510,2990405),(1511,140204712566957),(1512,9408947493957323702462),(1513,73752887684684622807072900),(1514,74961592143371466978656376),(1516,752158315127275528),(1517,1148557009174143191),(1518,8302016732800855998516),(1519,126455112474729),(1520,14831853662),(1521,4464575992129231691817),(1522,810733704968315012),(1523,604183655986736918782690312340),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,262470492037476332793527386156),(1527,1139536614974103716),(1528,6510190621),(1529,1148554809748152533),(1530,454892702778163205),(1531,722988418740655753939327975428),(1533,9076798001593969074199),(1534,70126220933327874010955926),(1535,1098995418006528061),(1536,7859209291242790887558),(1537,999917878962077831),(1538,69823657410009289765077124),(1539,69827377872990),(1540,981901280825409620),(1541,1153061709319676109),(1542,110621398517228527652814911),(1543,468430992672677956),(1544,125356473090088),(1545,15089670863666976956420),(1546,4665266200863350616088533407465538),(1547,468430988847120391),(1548,7674638256168252850309),(1549,623996741908551423022083735721),(1550,1148538315999994054),(1551,8389492795),(1552,55531511914501),(1553,68727664902197),(1554,131407076188294),(1555,14966907031),(1556,6510329873),(1557,9445881522748464136354),(1558,9261238420729274294334),(1559,9335178535360133865692),(1560,633897239760463712101279219780),(1561,626465669999504546960073957460),(1562,1153060609606852828),(1563,77379554463065167384281233),(1564,633902378359595183829352505478),(1565,468429892288561160),(1566,1067410293070250052),(1567,1153060607593250989),(1568,609136020532996765652402487430),(1569,9445872500154771898583),(1570,9408852909568585629841),(1572,76473782561666368001245357),(1573,9003056068993060610221),(1574,15089828501748629823497),(1575,6510272592),(1576,97926828761958442332684358),(1577,1121526065091354820),(1578,9076770979996407218326),(1579,7859128219301800099880),(1580,1121523316177813639),(1581,1153052362329686097),(1582,1121527164602982497),(1583,37480722203628425615786021),(1584,262471701406067351385574752260),(1585,170158797841034064484128716721079984373764),(1586,1148557009912316094),(1587,9445872506202488479932),(1588,1153060607526084765),(1589,53332488708183),(1590,68725987041367),(1591,9076843046387410583687),(1592,5704802357),(1593,75566940623003906559590578),(1594,633901773675279411084690686116),(1595,9003002018649834406021),(1596,9187469459386929922181),(1597,68725986992195),(1598,3557007382),(1600,745559),(1601,47834460635158),(1602,9408965508355497230498),(1603,9335065933273747398801),(1605,9408965512753544044734),(1606,5839020054),(1607,1153061707440578750),(1608,968382232652865668),(1609,544974042382540808),(1610,8120721449),(1611,69827377520690),(1612,75264081897717705106325636),(1613,9187514498681872752846),(1614,9335178530960543547549),(1615,9335065929974743187604),(1616,9445872513900344877149),(1617,631421359645238220712350040198),(1618,9076770979996205965462),(1619,121510263562405),(1620,5152341173534926822957440892027030),(1621,463926292661051433),(1622,65894242622850078675615876),(1623,9002984002601856114836),(1624,9334935305786890158132),(1625,1153061707239252158),(1626,9445804950007712161961),(1627,4161085457),(1628,1153058410180960472),(1629,9445854497302812336344),(1630,9076798002144061571207),(1632,1121518367436087431),(1633,8560050449808729710601),(1634,1148557005885292701),(1635,1121530463204942039),(1636,604184865318429938479590047876),(1637,9076770979996205637767),(1638,9445746396616225038496),(1639,77380587629368027217887400),(1640,139104127328388),(1641,180241),(1642,71939646596776409689276550),(1643,1130525566757953671),(1644,1040457422433755271),(1645,77380661308244735987212496),(1646,9003002018649833898131),(1647,9445804952206936891567),(1648,6979870728),(1649,574473999819390250738065793106),(1650,9076798003793396162695),(1651,68723033915428),(1652,7563957791726800871560),(1653,5839044627),(1654,6912925715),(1655,9224471042172615540923),(1656,1062977070777794597),(1657,9445795942808591663279),(1658,1117020816129425449),(1659,9445881511201579065520),(1660,609136020754362200886062203014),(1661,468400752277233669),(1662,1107983376009314367),(1663,9076798003793396162710),(1664,8388976681),(1665,1044961020786090148),(1666,9445881522747592057013),(1667,1139536614907412668),(1668,968378385436033174),(1669,140204712960220),(1670,906210194384796718875747663942),(1671,9445872513349582594261),(1672,3557105669),(1673,1144037465621381325),(1674,1153060608063275196),(1675,34088887328785),(1676,68723436593188),(1677,2576175536713622981926657091674158),(1678,9003056068993060544676),(1679,887308094182588581),(1680,7181320242),(1681,88859885128367218314510342),(1682,127008962560169),(1683,2150175605558518084890695901233196),(1684,563003285440069692),(1685,633901773896676362166604251298),(1686,6308946002),(1687,32039855016569794759639046),(1689,495453140528414807),(1690,1139547611298848984),(1691,8389115933),(1692,468429893161099300),(1693,1548415),(1694,1067410293070250020),(1695,9445881522748867059900),(1696,9335097462319832539309),(1697,9408965511654300860597),(1698,490949539357368390),(1699,5192923329947593756170463433367740),(1700,130306356584580),(1701,572025879535558743),(1702,563003285574426644),(1703,131406002446470),(1704,1116978477548609557),(1705,8560329705974331154566),(1706,81917173448740),(1707,1148557008368713909),(1708,9445872510600199495868),(1709,1153060607593193645),(1710,262474421489161483201370275844),(1711,9261364524271848161428),(1712,9445746396616225054880),(1713,20605184100368234344513846969725632540),(1714,851282595832676493),(1715,14026547294),(1716,1783494179029745710),(1717,116561924366501),(1718,8486511172590022500448),(1719,1324083581899038729),(1720,1121527164602982598),(1721,1062977067220328529),(1723,56630687973398),(1724,10773348927599706152964),(1725,1842008535035191302),(1726,74357498236005666696560802),(1727,76473782561670216627486877),(1728,9408852905719624155286),(1729,9445746397714998100125),(1730,1139534415213011140),(1731,68727664771117),(1733,140203236565127),(1734,9445777915215942647983),(1736,544991085618315332),(1737,4949474987839121394242693149343949),(1738,1022438075987951764),(1739,6510329933),(1740,64381498707634834069553192),(1741,110621398427152135985020977),(1742,262463237744553761983627837444),(1744,2109623158496576760461501847879684),(1745,130857387729065),(1746,8412679160296561352741),(1747,9003002018649834405896),(1748,1071984268623061157),(1749,32038674249289998237229062),(1750,1148557009912447198),(1751,1008926177124515936),(1752,262470492037476332790507159556),(1753,1144040757646008425),(1754,122060287959187),(1755,14905203422929881440260),(1756,468418896635412488),(1757,116558701961237),(1758,549710667369995814319500083332),(1759,103915929854108),(1760,68725584339012),(1761,1787965337493454852),(1762,68726255476821),(1763,8560329705974398263431),(1764,140203236565190),(1765,972894631259168916),(1766,163857),(1767,1842018981268070406),(1768,454900949316952105),(1769,1148522370530853014),(1770,2576175541549621358745259415650348),(1771,46732801130504),(1772,119688268305299409180672066),(1773,1010196854899879905402200621122),(1774,140203236565158),(1775,3837377660034230853640),(1776,9335079443514820132892),(1777,69825498677328),(1778,138001461330070),(1779,46733808074805),(1780,69825901322327),(1781,1153061709118496958),(1782,1071984270166999238),(1783,136349106503689),(1784,454896551270432809),(1785,69827377856604),(1786,217710416355372),(1787,572024229798355023),(1788,604186074354943536044875022504),(1789,25389988159855549174841350),(1790,14831853648),(1791,77379554490085665703985309),(1792,3020234781),(1793,17046528094),(1796,10773132750418941878293),(1797,3394583752918373408805),(1798,1107983376008601623),(1799,1842030525804879918),(1800,17614360203194986091019809019274780693),(1801,9408870922864898834484),(1802,77380587539282838314983444),(1803,8523849838),(1804,68723033800724),(1805,1062977070777933987),(1806,76775866181380616597323926),(1807,2535563670948496279326199804018734),(1808,572010484829167637),(1809,1026919682362122292),(1810,126457663250599),(1811,3837161484502868074504),(1812,32947139744644019507281964),(1814,4464580496830585651207),(1815,262463237744567271133242507268),(1816,1639370194458026028),(1817,756690505009790997),(1818,20771337597365468786936038550950920238),(1819,1157564204535513140),(1820,118207835963539),(1821,609133602681357510002217107588),(1822,1099008066954502340),(1823,8449419524959822987316),(1824,626467786025566774630070681732),(1825,4361203391989789400602839052197981),(1826,9408947486809692741782),(1827,89618654216292),(1828,981897982156111924),(1831,1135026966690889852),(1832,1035947774888738918),(1833,139650057035828),(1834,1148544911861424294),(1835,57180980633668),(1836,9003056068993060544681),(1837,1099004218327802025),(1838,125907236135081),(1839,981897982156013608),(1840,88859885128367218314510359),(1841,68726725247029),(1842,563000534983155748),(1843,67623992074276),(1845,1819512527668027438),(1846,756690507694317608),(1847,1008905279020638229),(1848,37782953708079374922121269),(1849,1144030861973946421),(1850,1139538264443093156),(1851,468430992873914404),(1852,1148557008704020642),(1853,9445872497403442348194),(1854,77078356129417375983075356),(1855,77078245480485829779775631),(1856,8389115963),(1857,1220695),(1858,5838905373),(1859,262470492037476332793527484460),(1860,77380661420849020725223623),(1861,981897982155915292),(1862,125355600846953),(1863,980486293956976729561779175490),(1864,140204712976553),(1865,1148557008771539106),(1866,136903425450068),(1867,110621398517228526578942012),(1868,9445746397716005118112),(1869,9335065933273747808416),(1870,69827176136751),(1871,2576121063724932449364843182899244),(1872,8560320682276428357652),(1874,2211045119104011747347490360803356),(1875,69827176546391),(1876,633902378470293668717298966690),(1877,9408965512753745477822),(1878,1144000075715485717),(1879,428359293447726618612752400430),(1880,1139533859148005463),(1881,9076843046387410395302),(1882,9150598491985956544632),(1883,9335065932173967360145),(1884,1139548160047980764),(1885,116562259910788),(1886,8412670159699879526452),(1887,9261310487120478986302),(1888,73753035317191154599231637),(1890,1013431426018943123),(1891,9408961008055076266200),(1892,9408956494009484279928),(1893,98965710602249),(1894,1108013067185733795),(1895,9335065932723052249140),(1896,76473561142190686250369192),(1897,9408843898519966613556),(1898,3136216737647807332357),(1899,1112516666678870180),(1900,76473819464163364680597666),(1901,2535563671855448907461402672087084),(1902,1013426478418272388),(1903,32038969473756369778688004),(1904,6912925778),(1905,8486529193585601749044),(1906,1139528365549494324),(1907,88255274419400942389723140),(1908,1121530463137833176),(1909,9445872507300859060397),(1910,609136625549358421578226122914),(1911,468427692258238472),(1912,5192928284428645743152508610248866),(1913,1148557009912316111),(1914,139103724937380),(1915,53332622761993),(1916,1824004582758588422),(1917,9335178536458236108963),(1918,98967321214985),(1919,9335174032859749687509),(1920,51133398310982),(1921,1148557009107083426),(1922,851279296895164548),(1923,1148557007630540963),(1924,8412724196295184293984),(1925,9408947497255321641123),(1926,9445872504002324308144),(1928,262473816140686350512724017158),(1929,140204712960188),(1930,609136020754357694537386868870),(1931,1819524075560058921),(1932,126457864577158),(1933,9039904516195933970589),(1934,53332488618063),(1935,633901772789619452387183575076),(1936,9335061429123894853728),(1937,9335047913926496157736),(1938,1139529467276009619),(1939,29139474219027),(1940,5192901044609182572066543083356328),(1942,1819512527667970077),(1943,9335151509363181977757),(1944,1153058410180968664),(1945,990910679572848773),(1946,55531041890345),(1947,77379554476576516559511712),(1948,14905446626656480796713),(1949,9113448266767094440004),(1950,9335065932723455115348),(1951,9335169515514951745656),(1952,1564732),(1953,1139532216055480348),(1954,8449581680390569492628),(1955,2515276312909971341079932716826660),(1956,8560329707623531487365),(1957,125358352932996),(1958,69219305176161721517637780),(1959,32989308690452),(1960,64381941429492603098791988),(1961,3557138452),(1962,40546159962464591702817697637694980243),(1963,1031444175731146949),(1964,47833252274185),(1966,73752777004220180550156445),(1967,74357239927539943622721671),(1968,67625804152854),(1969,9408979012007554146520),(1970,1819524075560075305),(1971,8523427195233286537380),(1972,9445881522746249461917),(1973,14499438108649581494276),(1975,5192923331761757262354301878706386),(1976,17614380569795091880198395903254937644),(1978,8389402701),(1979,9076843046387612049615),(1980,616565474747797338796618096853),(1981,136904567431381),(1982,140204443983974),(1986,9445881521098727366875),(1987,9445746397716005191885),(1988,712721),(1990,1076479072627450006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc34cc9dd0211 0xfbc4298533099a 0x3e3421183591c92 0x1a4437b86f304fa) (w 0x142423687070cf6 0x2432348c28b106a 0x297c320864512ee 0x1c1c23686910d43)) (q (w 0x1b1e4e688348d23 0x371434f8b230d79 0x12941f083dd0f02 0x37d417e47958f52) (w 0x12943ca851e905b 0x71428f47959636 0x16d431748c1894a 0xe2c26e49018bb2))) (q (q (w 0xfac724490f8702 0x88c048496387e2 0x1bfc2d989ba8447 0x15f4231496990c6) (w 0x199413a827d0cba 0x1bfc4dd86a70cea 0x25a4202846b10c6 0x39242688f6e84eb)) (q (w 0x9d46328adb0a1a 0x19d4235840512d2 0x9d643186ff0d4e 0x215c26d8a5708c9) (w 0x218c13a885508de 0x248c2db81488afb 0x9d442a88630afa 0x2a0a2bece1304eb)))) (q (q (q (w 0x149456d85b31196 0x1a9c33a857d09aa 0x9d613a88630dfe 0x7822bec07315ad) (w 0x3bcc72448cb8442 0x248e26b84c31da6 0x34ac491857d0fc9 0x1bfc3538665100a)) (q (w 0x218c13a8b0710a6 0xbbe177828b106a 0x20d2491c4c31c91 0x42403989698516) (w 0x214c4bbc9dd12d7 0x31947698a9f0596 0x9d458382ef100a 0xbbc51c85ff10c6))) (q (q (w 0x9d643186750dfe 0x19943858be1199d 0x52413a886509d2 0xa2c431843f160e) (w 0x27be2db897885df 0x3c32519cdcf1b99 0x2c0744a5f87e6 0x28c41a78be714d7)) (q (w 0x11ac33c8463194a 0x2f945e94a9f880a 0x1f2c4ca8a9e956f 0x11ac3858d350872) (w 0x1994431897710a6 0xa2c41a82ef10aa 0x173429f855092ef 0x2a7e2d786250ffe))))) (q (q (q (q (w 0x17ec25a84d71245 0xdb2491c8050bf2 0x1a3c3858a9f07b6 0x11ac42988591c46) (w 0x34d4145883500e6 0x25dc332870b1246 0x317443182ef10aa 0x25dc332870b1246)) (q (w 0x33cc724492390c6 0x135c3e384c30472 0x16cc15582cb1206 0x20142358a87161e) (w 0x21544bb828b106a 0x10e4489886305de 0x1c2c431828b0cca 0x373c084443990c6))) (q (q (w 0xf8419f8ae906fe 0x1a3c75e89eb07ba 0x216442e884f0826 0x52a489c83500e6) (w 0x244c42984d5166e 0x20d413a886500e6 0x248c42d89770516 0x218c17788550872)) (q (w 0x3b3c6668e4885df 0x2f7221ccc4314f6 0x133c34c491387d2 0xb543058eea8d33) (w 0x345c3e342d59b7e 0x1aac15582d50276 0x39242ee8c2f0daa 0xb9c34c85330a0e)))) (q (q (q (w 0x11b462184391226 0x21943328413160e 0x15bc431870d04ea 0xb56177885700e6) (w 0x2c5c07e80fb0f79 0x5242378855036e 0x9d40d082d510a6 0x218c17788570e1a)) (q (w 0x11b44f741b78a92 0x20d4177885710c6 0x16dc77f4275836e 0x9d458384c70d1a) (w 0x1c342a481b7106a 0x6de177885710c6 0x218c3868d0f160d 0x6dc42c82ef10ae))) (q (q (w 0x11b43328cba84eb 0x6dc42c82750cf2 0x218c17788570e1a 0x21542368d34836f) (w 0x215c0db885b09b6 0x6de431866505de 0x14dc29e850312c5 0x30dc2668e4884eb)) (q (w 0x9d609d8275097a 0x1f1c4c1823112d1 0x9d6348886504ea 0x3ba40748be51461) (w 0x198c202814b18ee 0x6dc24c84b110a6 0x9d455e89110fca 0x9d60db869110ca)))))) (q (q (q (q (q (w 0x194c66b857f0965 0x18b40ff88ca85ab 0xda2177c2990c5e 0x17345c54439867e) (w 0x19961a588168967 0x1a3633a8a890ffd 0x100205dc0bb0549 0x15146b8858900ba)) (q (w 0x1aca348c6770b56 0x1256152865d092a 0x13f46038a810889 0x2aa40978c068d33) (w 0x2f612b80bc902f 0x95e3368d931c91 0x38f2465c6831eed 0xa12491cf570bb2))) (q (q (w 0x2f2c12a8f5514ca 0x1b6c3418805032a 0x19b46e38f490f7a 0x3d243de80fb0a8a) (w 0x169c41a85931b8e 0x25a656189b10a8a 0x2192045c9ff0115 0x1ef472c808b12d2)) (q (w 0x19b441a8dc71e92 0x2b0c2d386830a8a 0x164c20288051362 0x25a659989348117) (w 0x25de60e8ce5069d 0x1c6a111c3d70445 0x26fa1ebc06b00ca 0x10824f7cdc91b16)))) (q (q (q (w 0x23f447b49ff862a 0xf2e1e583c71463 0x19e4235840508b9 0xe2c1e384d914cb) (w 0x277401243c7874a 0x3b4c54544d990ba 0x1b5c30786d29503 0xa5627882949513)) (q (w 0x18dc22e83330ae5 0xe046894a9f87f2 0x2ba604083b495af 0x107a583c67f1699) (w 0x2da46f146e98dd2 0x281650286e09623 0x2c662fe850f160d 0x34e45c5820b18bd))) (q (q (w 0x232e2d488ca8417 0xd9258fcc0d0dc1 0x13b41ee86dd0786 0x244e48985328787) (w 0xd12591c049020d 0x2cde1b2836d008a 0x1ebc2f986dd0a2e 0xf0c3c087610eee)) (q (w 0x14661ee85188dbb 0x2b4c20d4b4789da 0x37ec59f4b4d81a2 0x2dee037803f109e) (w 0x14e02b805308cd 0x79c5cc895712d1 0x13c417382fd05f2 0x213c42e896987ba))))) (q (q (q (q (w 0x2e464ce84f11b2e 0xda25ebc4a5054d 0x18fc18984630666 0x2f762028437086a) (w 0x30ba5fcc4e51269 0x16dc3634c0d966a 0x1b1e4dd842301da 0x329421b848517cd)) (q (w 0x273408480ed017e 0x16dc2d9883500e6 0x26ec33c8663080a 0x2b5c19746c78d8e) (w 0x30de0718f50983b 0x215a623c9ab036d 0x1264363871113e2 0x31762028663086e))) (q (q (w 0x2f9463b890f1935 0x33042118c5d186e 0x1ad43318405188e 0x311e3638711036e) (w 0xc3262ec2010bd1 0x299466084230162 0x332c5348c1c98cb 0x10cc63c86790696)) (q (w 0x1f9263fc663080a 0x1b6c63f8c371562 0x1b1c3888857036e 0x137c5f084df188e) (w 0x2f86363871110ae 0x2fc5f089f70845 0x2f845df843697c3 0x198c363871110ae)))) (q (q (q (w 0x131472446c7880a 0x121447488570a0e 0x38940ca8efc91d3 0x32442318d0917ba) (w 0x392419388ed05ba 0x22c40285030a0e 0x191c31f843509be 0x23a421b866910c6)) (q (w 0x2f763638861080a 0x15625f0c2411069 0x174435f8c4783d6 0x23e42bb849d126a) (w 0x301c10982e90a36 0x1a745ee885711da 0x19b4189886310b2 0x23a421b84350cd2))) (q (q (w 0x101442e884f09be 0x23a636388610116 0x24d42e88b7d0db9 0xba42bb851b093a) (w 0x1a7447688f905d6 0x19b4189886310b2 0x213c21b84350cd2 0x22c202843f10ba)) (q (w 0xba627886c710c2 0xba436ecbbf10ad 0x2af448842e990ae 0x13242028c9f10c6) (w 0x222a47cc2e90932 0x1f1c29a813b157a 0xda41b2806f07b6 0x10d412583130666))))))) (q (q (q (q (q (q (w 0x327c43188f9086e 0x2184045840505d2 0x1b72174c8e90d8e 0x1a1c24846dd898a) (w 0x2812248c6db080a 0x260c17388ed1696 0x1ac39087ab10b2 0x36f426f810900ca)) (q (w 0xe40748013014a 0x2fc402884f0626 0xe608a83950702 0x218c31f89ab08c1) (w 0x22c01c8d850866 0x1b7417486c710c2 0x10141c0849104ae 0x30b46bf4039870a))) (q (q (w 0xeac173888b0556 0x1f9424886691b0a 0x26ac29a42578072 0x37343e389630276) (w 0x95c43186dd017e 0xe43f283850922 0x2fc081403985d2 0xafc445425781da)) (q (w 0xba412b80388923 0x95e0098a6a8073 0x2ce21980b3092d 0x1b1e28185071c91) (w 0x2fc08180ed0171 0x2e4442b86c705d2 0x6540e040398072 0x267442b42e98b62)))) (q (q (q (w 0x25a236ec03908d2 0x217442786dd07c2 0xe601c846910ae 0x13c44ce8d9712d1) (w 0x23a60f382fc8dbb 0x23e6336832b172d 0x12640a580bf12d5 0x1b0c042893492c7)) (q (w 0x306c41a496996fa 0x25ae42e822716da 0xbf417f82e31c3d 0x113c2194a05974a) (w 0x16c41d586430b1e 0x1ad44b581951006 0x28145b6883507b6 0x137c28e83dd0efa))) (q (q (w 0x217424e884f072a 0x101424c8ed3174a 0xe4432850910ae 0x1d047b8496b92c6) (w 0x3d5c2ec83b494d7 0x25ac42d8a6b10b2 0xf743e3807f140a 0x2e9428e8c2907b6)) (q (w 0x1f944b188610116 0x217442784ad093a 0xe54286850f09be 0x2194769850910ae) (w 0x302a4b1c4990072 0x2d2e431896b8e02 0xe44328ed312c6 0x2e463538ef092c7))))) (q (q (q (q (w 0x2d2e01c8b4b10c9 0x11ac63c8c650295 0x1c244894bdd880a 0x126401c886508d2) (w 0x15c04e491392c6 0x90423383f300fe 0x20d4076805f0f8e 0x279c08181091b9a)) (q (w 0x219433f80bf186e 0x215c25687e50072 0x2d2c20283851226 0x2f8404e4c0b92c6) (w 0xccc028805713d6 0x30b607e846697c3 0x219433f840517c2 0x22c59f87c70072))) (q (q (w 0x12644b18bdd10c2 0x2fec1b44be1900a 0x2945fdc3d7020e 0x21643c08be10f7a) (w 0xc9c1d683a316ae 0x302c5cb8313064a 0x213c4898857093a 0x219433f840510ba)) (q (w 0xe141ca808b0072 0x12644b18bdd10c2 0x3352605cb4b100a 0x186415081e10432) (w 0xe041da812b0bc2 0x306c65b88348257 0x4ac03f83b30f8e 0xbe417e82ab044e)))) (q (q (q (w 0x17dc5458b6505ba 0x1184233842d069e 0xe4432867f080a 0x190c32086b50702) (w 0x2f745a58c371816 0x244c402849912c6 0x73c642412b870a 0x90404e80910446)) (q (w 0x1f1c41a805f00fe 0x3b466989cd020e 0xe0401c88650256 0x20144b18c0b0c82) (w 0xfcc765861a8257 0x19fc202812b07b6 0x2184045803910ca 0x201424c896317ba))) (q (q (w 0x86609d85348257 0x1f94256891310ad 0x27229acb4b070a 0x1cc41a824100a6) (w 0xfcc5f08dfb00be 0x215c5bd87c700fe 0x4ac01f8cbd08d2 0x19b442c8535022a)) (q (w 0x1014209884f1816 0x22c01c88650cfe 0x12644b18bdd10c2 0x29ac5024053900a) (w 0x216c2a08ba7174a 0x22c42e884f0696 0x12644b18bdd10c2 0x30b424e84a9100a)))))) (q (q (q (q (q (w 0xe4432867f080a 0x322c04e407f92c6 0x5ac64289510446 0x2943de8079007a) (w 0x17c03282411606 0x8408387c7106a 0x3b40818cd3139a 0x4ae08a8805109e)) (q (w 0x5ac4a881b31a11 0x2943de8079007a 0x20d402f80651606 0x334c4e681070f8e) (w 0x2194209884f0206 0xf640281150072 0x5ae38d8ba30f01 0x213c01e80ef01e6))) (q (q (w 0x119c199844310ba 0x191c218842d0256 0x219433f84050826 0x2f74430808b0072) (w 0x12a4402849912c6 0xf642b807f093a 0xf4404882231cfd 0x20d41ed8241013a)) (q (w 0x4ae19989eb06ca 0x2e94174896910b5 0x20d4120885d109e 0x119c0d9c0ed139a) (w 0x2d5c01887c70256 0xcbc01d8035167e 0x101401e8b970626 0x14c01c88650cfe)))) (q (q (q (w 0x258c5ee88610116 0x12a42a488050932 0x215c03f8c37093a 0x1f1c1db81b2807b) (w 0x8d441a41b3967e 0xccc1e889eb013a 0x1f1c1f681b308ce 0xec01a8b3f0062)) (q (w 0x2e5c7248313065e 0xf432086ad0d5e 0xe4432867f080a 0x2f74430808b00a6) (w 0x1524402849912c6 0x1fc61b849d0952 0x4ac3e3403d90ae 0xd43208b3f0062))) (q (q (w 0x117421b8313065e 0x1fc61b803d086a 0xe4432867f080a 0x2184045885700a6) (w 0x201424c896317ba 0x1c045c8403d8a92 0x2fec3c0407f8cd2 0x1ef418980a516ae)) (q (w 0x213c61b88f9172e 0x219433f840510ba 0x2f74430808b0072 0x19b4402849912c6) (w 0x4641df83648257 0x26604e809907b6 0x26208cc9371909 0x44408c807d047e))))) (q (q (q (q (w 0x15c72486ad092e 0x119c199834900a2 0x4ac5bd87c701fa 0x127401e88590cda) (w 0x101420988570952 0x218408a80530116 0x258c03f886317ba 0xe4432867f0932)) (q (w 0x2a0443e403d900a 0x244c3848cbd0d5a 0x19fc202803d08d2 0x258c029803910ca) (w 0x12b403f8862807b 0xe4432867f10ae 0x1f94402849912c6 0xb747554053807a))) (q (q (w 0x1ab47b188631a6e 0x14c234803d0fca 0xe4432867f12c6 0x122a01ec0531226) (w 0x2192029c57f0d2a 0x11ac33180391302 0x2994660842300a6 0x14e01c886510c2)) (q (w 0x15045b78e2d1b39 0xd41d6832c80af 0x4460678f6a8133 0x85a095c3b912e9) (w 0xa120d9c29903e6 0x6542b6894d184e 0x1fb20f9c6850b62 0x2f340fc42178196)))) (q (q (q (w 0xac0f6854f1c62 0x88e2b78c148057 0x8d607780f31dbd 0xbe417f8107045a) (w 0xba60778dc28533 0xefe17182df0e3d 0x122e442811710cd 0x1c92207c40f12e1)) (q (w 0x884142449784fe 0x886342819b14ee 0x4c2a28d4f10e9 0x35242b24535881a) (w 0x1514249826b0ad2 0x1024329800d0cde 0x14d42c4426b881a 0x1514342826b04f6))) (q (q (w 0xf3c07d89be84d7 0x4c43a8589050a 0x934135865d0546 0x124e33786850a8a) (w 0x125c06f826f1d81 0x1a1413582a50926 0x1faa135c66f0a8a 0x312c0f042a5857e)) (q (w 0x6433785450336 0x9bc68e449384d6 0x934058822103c2 0x151413580190cde) (w 0x15940ff827284df 0x3bb40ffc66f02ea 0x64135849304de 0x9ae12685450d0a)))))))) (q (q (q (q (q (q (q (w 0x1ecc3d389990f75 0x15f43f6426f8f42 0xfe4224883d111a 0x78450486b10cba) (w 0xca42ed82730022 0x5e42b485651d82 0x16340e5819d04de 0x9ac337824d0d0a)) (q (w 0x72e14385451796 0x9cc0f084111535 0x26fc76085db0716 0x19bc00581790aca) (w 0x226c64188aa8927 0x112455488ac892f 0xbc4151865d07f2 0x16c0ce828505ba))) (q (q (w 0x1a140e5849304de 0x2f2c135866f049a 0x9ba0e5c4970a8a 0x9ac0e5800f002a) (w 0x2a241d485628397 0x88416485d71db2 0x67443a858900b6 0x3504337824d0d0a)) (q (w 0x28d43d9426f8a8a 0xa1c135826f0f42 0x884164827284df 0x9bc0bc80ff1d82) (w 0x3fe337824d0a8a 0x3fc137c14d1de9 0x21ac3ca889e81ff 0x20f4452888d1156)))) (q (q (q (w 0x2132178c28701ea 0x242d387e3153a 0x3fc17881ca8753 0x22ac70b88ac8397) (w 0x1e8c70b87a685e3 0x22741d488e08893 0x25b447143a99546 0x9cc1788a090752)) (q (w 0x67422481791d82 0x16346928ecd0336 0x151434281cb0666 0x3fc135866f049a) (w 0x9be137882e8397 0x53c0ce84930619 0x1a142c4858714ee 0xbc6135824d0a8a))) (q (q (w 0x3b040ff43a98bee 0x19bc126854502ea 0x183c308853283ff 0x121c1c2832d0ac6) (w 0xa8c32e8411091a 0xa2414284730396 0x1a140ce887500b6 0x9ac337824d0a8a)) (q (w 0x3a9a224c2f10bd6 0x1ecc3d387a30d3a 0xbc42f5826b0892 0x7fc1d481e101fe) (w 0x1234243853281ff 0x183c308865d0022 0x72c239829f0bf2 0x3b04144832904e6))))) (q (q (q (q (w 0x3fc0bc85690aca 0x151434281e10752 0xbc42f5866f049a 0x16c4df40ff83fe) (w 0x66c303822110ea 0xbc4126854501fe 0x2aa47068c8281ff 0x2044766826f0666)) (q (w 0x3fc0a78e47102a 0x15bc2a482f10bd6 0x312a07fc24d0d0a 0x26f400b41cb8cde) (w 0xa8c32e84071eae 0x16144df805b050a 0x72c0f0866f049a 0x3fc27a85451796))) (q (q (w 0x2dfa110c5f90d0a 0x9be3cc88830b4e 0x6740c2815502f2 0x15a44e5830a85e3) (w 0x349414482f08753 0x8842c6819d0752 0x13d42a2866f04d6 0xea2110c68501fe)) (q (w 0x161c0ce830d02f2 0x9ac33785450b12 0x88434280ff09ea 0x220c2d381aa81ff) (w 0x2a4c0c280730512 0x5bc0bc8799061a 0x3fc13583a902aa 0x324a110c66f0a8a)))) (q (q (q (w 0xa1c3cc42f180e6 0xc4c144882b05e2 0x53476685690666 0x15141358221001e) (w 0x31ba110c66f0d0a 0x421d4c6850696 0x112618583290bf2 0x5540bc828904dd)) (q (w 0x7844f484490ad2 0x3b340c2819b03fe 0x1a142c68d250b0e 0x884135866f049a) (w 0x9be2a280ff0752 0xca400889e91af9 0x7fc18681790ad2 0x9ac337824d0d0a))) (q (q (w 0xd1c2a283a90442 0x33220ffc0ff04de 0x7fc007814d0b02 0x151407f83a90442) (w 0x102c4d640ff8cde 0x3fe2d480fe83ff 0x19bc0ba82cf04e5 0x9ae15f8a0a8443)) (q (w 0x6c441e426f8962 0x3d5c2b144499076 0x6c445444878cda 0x134c12b448d9132) (w 0x124e32d8dcb0866 0x8341e2847b12f9 0x2c8417b86e10dbe 0x1a7461183a10d6a)))))) (q (q (q (q (q (w 0x397a24bc2b91222 0x24d229ac4b9098a 0xbe436282090736 0x15fe5aa8b2b05fe) (w 0x181e56f890b0e35 0x175c71e8ca71de9 0x3a5c1d0891c8c33 0x11ec34e89110d7e)) (q (w 0x23b41e2869d0d82 0x27ac400465b9552 0x391c2d883330632 0x1f1e54785f7151a) (w 0x2ffc3f2c6711009 0x1f9243ac2f9134a 0x10723f2cbff0572 0x7fc1fc83931942))) (q (q (w 0x1ecc0a9815115e2 0x6400780150362 0x108424c899e9227 0x201440e83070632) (w 0x1e14489866b0cce 0x19fc7838b191022 0x1a9c58687010f66 0x244e00a800f0032)) (q (w 0x168448ec59b1c8d 0x1b6c3e38820926f 0xf5c1f3836c8f8f 0x2a1421083ff094a) (w 0x343419f8dcf1b9a 0xdfc3b0878b0f5e 0x37142a08c0f0f02 0x27224b1c31916c6)))) (q (q (q (w 0x7424c896987ea 0x373413784210f86 0x108425288190a12 0x25c600a800f0032) (w 0x9cc4bac2ab05f1 0x2fc06988050cde 0x20740a6815112e2 0x209449b87c712c6)) (q (w 0x9ca4b8c6db1016 0x1064402866f101a 0x5340a880bf01a6 0x16ea406c31302a6) (w 0x25ec50188050b9a 0x31120a9c153029a 0x266628485bb8276 0x54c24c84a51032))) (q (q (w 0x373413787c3003a 0x3c00c8313101a 0x1f1c4b1881d002a 0x1b6c4058825126e) (w 0x38d41068a9e82a7 0x2d5c57288c10836 0x206423b82fd094a 0x54c4b887090dda)) (q (w 0xb7434484130f8e 0x1b6c49b88251016 0x54e33f8913105e 0xb740a988751021) (w 0x3d020a9c913105e 0x205400488110fca 0x244c417893702a6 0x19b463941538db6))))) (q (q (q (q (w 0x1f1e33f8e4484df 0x146c28e849d1a4d 0xffc542480b9b2e 0x1cdc39e87151df2) (w 0x2e4240ec06500d6 0x133c33388258e06 0x25c65a6842092c7 0x1afa0c5c18b0af5)) (q (w 0xbde15e82f703d2 0xe746f9839b1a89 0x12e42628870935b 0xa4e32f8292937b) (w 0x3cf24e4c65f1a69 0x131c7904a35898e 0xd4602d835094cb 0x30da535c5051ec5))) (q (q (w 0x190c5174a8181ca 0x2a362678c86945f 0x1d422aec70d0ab9 0x1c045d947518cde) (w 0x102e2058f5e9537 0xf2a54ec4051e99 0x1c0468243cb8a1e 0x2d2e3338ed0953f)) (q (w 0x333a288c7010a21 0x168461d4b4d8cc2 0x2dee1f58c3296af 0xbba503c59f140d) (w 0x143c51842ef8366 0xf1e1e483c69463 0x3b625bfc5bf1775 0xcd45234bb38c92)))) (q (q (q (w 0x211e18c8846948f 0x1b525ddc0c31e4d 0xe646b1427184e2 0x2f866c58ca2979b) (w 0x193a557c0e5155d 0x2ca46b4464f839e 0xa66039829897f7 0x267a5ffc5951c59)) (q (w 0x2ca42bf499f81a6 0x15e2ca80568aff 0x218a594c59b119d 0x17346784c0b81a6) (w 0xc4c20c8e631cca 0x3d464144198572 0x38f260acd250666 0x21ee31f8ed710f6))) (q (q (w 0x5c008830d1b91 0x3e1258acb150036 0x233a60dc7090d5a 0x17340dd4c2d8b3a) (w 0x30de4a88aaa9867 0x30da117c2bd045d 0x54c4a84c378d02 0x25964b289c29877)) (q (w 0x19444e282150b11 0x168449f42158cfa 0x7d41f483ef162a 0x1b6c2c985f71836) (w 0x1bda0e8c1d10e12 0x14140e0827b0502 0xcb400880310d5a 0x5b431783e907de))))))) (q (q (q (q (q (q (w 0x2c0411e85db1cba 0x1c242c981d117be 0xae414389b083a3 0xfbc480822705fe) (w 0x2f7c58088cf1ca2 0x7cc5f08e8c8503 0x166c14049018bee 0x30ec28585051202)) (q (w 0x24dc0d8843f186e 0x240e887090db6 0xfa41ec41d18826 0x24062cd87f28503) (w 0x51669081450c79 0x212a4e1c4fd19c5 0x3fc41a4b158b4e 0x21ec34c4be18b4e))) (q (q (w 0x2c2c989550626 0xfec0d88b150a8a 0x1a660048be104b2 0x13cc12d8b2106fd) (w 0x1edc0a38b1f0c7a 0x2f8434c8c710286 0xfec34e85c911b2 0x2c542a4803f0ade)) (q (w 0x2ac00481b1182a 0x2ae0e88009182a 0x2b1455c81971385 0xfec0d880ab1d1a) (w 0x2ae0e880090b26 0x320c0a280ad1a5d 0x255420e83550942 0x242d085c907f6)))) (q (q (q (w 0xdfc2798b1e815b 0x373c05641458f6e 0x168445f8873028a 0x1a742e483fb11b2) (w 0x2455c81b1158a 0x320a0a2c1d10ade 0x5140a3c33d01ee 0x65e6a98844828b)) (q (w 0x1a744aa83030159 0x2f82056c3fb11b2 0x65c05680d31aa6 0x15142b78593087e) (w 0x51405580090b4e 0x10fc2d380b5028e 0x2ac0e880090b26 0x2c5205ac1450a8a))) (q (q (w 0x5142a2843f1aa6 0x2d405580090b26 0x3dc05640ab8362 0xa1c4d880d3112e) (w 0x2ca45ef859b1192 0x240558db30362 0x73c54a40ab83a2 0x22bc4cd88b0815b)) (q (w 0x1a7c23d86c0816b 0xfbc1f4893e81ef 0x51e0d88890828b 0xf842e241979142) (w 0x20c2f083b483a3 0x4c07d8f148107 0x142465e433d8d0e 0x1c3c63343558cfe))))) (q (q (q (q (w 0x171606e8cdc89e7 0x224a2e4c5b3198d 0x2dea34cc1b1022e 0x4ec267853d14fa) (w 0x133c09d8eb690f7 0xaac44588d0912f 0x26c64a4850911b3 0x6c4451870f151a)) (q (w 0x29f61eb874e9387 0x270c72885071519 0x2a324e1c1b11146 0x6c445189c30a06) (w 0x224c23488969387 0x11bc75b48979386 0x225c4518117119a 0x133c09d89c31126))) (q (q (w 0x29ac46c86d2912f 0x133c6b08e510d52 0x2334386846f0526 0x228c0d888930d32) (w 0x162c1f48e5091b3 0x1c341d388d90a4e 0x224c34c88cd08de 0x23421d3c8a30362)) (q (w 0x2f04496869b14aa 0xe9c29e82930242 0x233423784cf0e1a 0x228c0d888930d32) (w 0x5242db8920874f 0xe9c21b855d0c9a 0x2334149870d08de 0x228c0d886991126)))) (q (q (q (w 0x141c1ea4293899e 0x234469d8948874f 0x3e1c4d882928a4f 0x141c55f455d899e) (w 0x310c2ae8e510c9b 0x15763878293099e 0x133c1f78e9b1ca1 0x31a455a885a91b3)) (q (w 0x224c387853911b2 0x1f542ae829308d2 0xb0a46cc4cf112e 0x133c1b3885b01a6) (w 0xa4c2ae84691126 0x8dc0de8d8c8587 0x1954019817f1ca2 0x1d1c6ad8b891292))) (q (q (w 0x19ac168896118d2 0x2fc069885b1cf6 0x14c426782c31b9a 0x1f5423488930e1e) (w 0x2084149855d112e 0x14242938e50837b 0x6f446c85070a06 0x23520dec2930e1e)) (q (w 0xeec60342938782 0x3f468442c3877a 0x212c08b883a877b 0x83c109857a8a4f) (w 0xdac0fc8368841f 0x1c1c23686a083f3 0x2b4c1eb84388427 0xff41ff8c0f0f02)))))) (q (q (q (q (q (w 0x1576520824a8873 0x377a350c28b1095 0xa240db47d58b4a 0x3d41fd8d769043) (w 0x23564f386a0912f 0x11bc44d882101a6 0x1a8479a882091b3 0xc4c4dc49b1918a)) (q (w 0x32c3fd84c9086a 0xa2446788630a82 0x231446c86a11dd2 0x2fc4d8889b0cc6) (w 0x241465d48d591aa 0x145446c88d50cc2 0x2ac46f48d58cf6 0xd8408448d991aa))) (q (q (w 0xd8646f800912aa 0x1241dc849b170d 0x365c28e88ef0a36 0xfec44288d7088a) (w 0x111606888d91172 0x754083835d1905 0x139c270878f0012 0x235c1b080d1088a)) (q (w 0x236445c83fb110a 0x28a21aec82111be 0xd761ae82591816 0x34ba1b0c4ef0ef9) (w 0x108420e83fd07fe 0x10762d488c487f7 0x2df2222c4d50ed5 0xe84569478f8b2a)))) (q (q (q (w 0x208618c8421150a 0x1de246ccb3d0aa1 0x373a250c4a1095e 0x1de448381070092) (w 0x371456483b906fe 0xc642d282f116c6 0x21ac14488a900e6 0x3cd442a801f114a)) (q (w 0x10543f648ef8a92 0x22ac4f380bf019a 0x7c44f81a111de 0x23be2a48f3510aa) (w 0x25560818c4d0211 0x80610083b30bd1 0xdaa1d9c33b08c9 0x1ec43b083d71b72))) (q (q (w 0x18aa2f4c5f50f5e 0xd3c53647b1936a 0x2c6c41649b19c92 0x26d658d8df4905b) (w 0x26e6252803d10a5 0x9d642a846d04e9 0x10d24e1c0f50895 0x8fc48d4a41864e)) (q (w 0x274e14589d29237 0x15722e4c6610b91 0x274c13a455d8c8a 0x1a5461c42758e22) (w 0x215c4dc81b68d2b 0x31945e949b984ea 0x2c6c3a749d3880a 0x215a535cbb514ab))))) (q (q (q (q (w 0x26e426f82750a36 0x14c3ca88529373 0x1a240db884f10ba 0x215c4dc828b106a) (w 0x1304724405384ea 0x14c1458a52836f 0x9d62d9898080a7 0xf6c0fa49818cc2)) (q (w 0x294e4e286fc9373 0x1eb41bf85d30c45 0x1df43da8b1e8c47 0x28fe3368a3e952b) (w 0xbe255fc5a706f5 0x25bc2a84abd957a 0x260c6c8822707b6 0x14fc1998ac30d1e))) (q (q (w 0x214c3428589129e 0x65402988610072 0x254a4b7c5490b62 0x38dc31885511d9e) (w 0x2b0c34782ab10ae 0x218c44582950dbe 0x21842a482e71552 0x25bc2f585f900a6)) (q (w 0x218a4a9c03910a6 0xa8c554865d0cce 0x3ec12a828505ba 0x5b43de81e1081a) (w 0x218a151c80502e2 0xa8c77a87bd9c2e 0x368c66c8eb30bd6 0x16c44a988590a8a)))) (q (q (q (w 0x394c42a8685032a 0x205c08342a390ca 0xda41898cb110c6 0x5f45f0833300e6) (w 0x14c41a88610ade 0x29ba4a9c8590b52 0x186457f8d0708ee 0x199c6588ef51696)) (q (w 0x16a41d4856f00a6 0x16143de88590a8a 0x21542f5803912a6 0x161615188651ca6) (w 0x218c39f82c30c45 0xc5418d8ef502ce 0x2afc1b4815503ca 0x61419981ab035a))) (q (q (w 0x1cc2d485890b0e 0x21642a2858517c2 0x214c342884f10ba 0x219472988550072) (w 0x14c151883510c2 0x1ddc59183448637 0x27ac1dc85858f02 0xc640398ac91b8a)) (q (w 0x15bc427885d11e2 0x1ef642a803910a6 0x2da41dc8ae50b09 0x1a8c23d89f28b0b) (w 0x1de42e38cb692a7 0x2cf24a9c9530efa 0x5644a98b41122a 0x27ac1dc8b690b0a))))))))) (q (q (q (q (q (q (q (q (w 0x1ef43478ebd00e6 0x20d418d85490b46 0x215401c88530546 0x15bc427885d1ca6) (w 0xa8e029886110ca 0x312218dc2c30ef1 0x18dc5fb45858cce 0x424542806b103a)) (q (w 0x15444fa83648f7b 0x365426981b6922b 0xc4c34788531502 0x30ec55e823d122a) (w 0x218429f885905ba 0x7cc37e41b780a6 0xd1c43181b7122b 0x3a4432883330696))) (q (q (w 0x200c2fb8e550b62 0x38fc0ca82a30d0a 0x15bc0ca82a30db6 0x21846ee8ac2836f) (w 0x2b2c151495380a6 0x28a40328b0292df 0x213c16e8d37139e 0x245402988610012)) (q (w 0x19441998ceb0886 0x216440185f71caa 0x2154772886312de 0x21840ca8953036e) (w 0x6de151868500a6 0x6de0db80530519 0x3b3c16e89750da9 0x218c58c88a70bbe)))) (q (q (q (w 0x2ffc6d542a38e12 0x3b8c48ac541152e 0x19043288e5b10b2 0x1be437b88350bd6) (w 0x217416e89b505c6 0x201461b81e3109e 0x14c43081b710b6 0xc8435d878e92a7)) (q (w 0x80a4b7c0571842 0x176c72e816d0132 0x25d6114874e8133 0x26441a89eb9636) (w 0x89c155896f10b2 0x2bcc4a982fd05f2 0x216c427885d174a 0x14c4308413036e))) (q (q (w 0x20143848c3703c6 0x20143848c370546 0x27fc26c40998d0e 0x3b3c26783b713ba) (w 0x1a3c3c742a38932 0x341c36a88590b9a 0x218428a8e370546 0xfc4d842a380a6)) (q (w 0x18a477c83e90a5e 0x38c42da84210c4e 0x37cc1ca88350b9a 0x216453987ad1636) (w 0x1d543a9874f1db6 0x17ac2f6896f09ee 0x2aa45d288ed165e 0x79c15188630d3a))))) (q (q (q (q (w 0x89c4458af30556 0x26443282e71306 0x6dc42d884f10ba 0x266343805310c2) (w 0x1b8c0f386a314e5 0x260c44586e11732 0x21941ca82e7109e 0x26426f85090d8e)) (q (w 0x373a04cc1b710b6 0xf5c084810701e6 0xa8e579837f0f02 0x744577884f10ba) (w 0x26604c88571746 0x81c10687890d79 0xb8c36182fd0ba6 0x1eac5d28b55126a))) (q (q (w 0x2f5c42b44d98efa 0x215477280ab06ba 0x26602988610132 0x2bbc0e88ba30545) (w 0x218c55188548547 0x218442980391dca 0x147a01cc09900a6 0x12b415f852f8afe)) (q (w 0xf41d988548d1f 0x2c6429246bd8a36 0x139426c886300fe 0xf428f83e107ba) (w 0x213c42e880510aa 0x166c01c88650d02 0x14c43086bd09be 0x216c04c885310ae)))) (q (q (q (w 0x216c42b83b3036e 0x181c0d24525836e 0x33b423d87910f02 0x1454427885d09f6) (w 0x215419d839d0a4a 0x166c04c8853007a 0x6dc42d805310c2 0x24cc2638824834b)) (q (w 0x295c1ba88548d7b 0x8342bd46c78666 0x2dd46864791840e 0x13623d5c59b0a82) (w 0x174c62881b50776 0x1d543db87ab0f5a 0x2fec3b78b2b16aa 0x3d453141b58b36))) (q (q (w 0xdbc1b985f50a02 0x1d543cf87b7036a 0x2cac28a884f10ba 0x14c430859b16aa) (w 0x83c3c882fc836b 0x21842cd81b5041f 0x201435e886300a6 0x137c36381a510b6)) (q (w 0xe443286810a4a 0x6960db809910a6 0x4ce04380a90265 0x334c03283d7076e) (w 0x2fec3a98727069e 0x41c5d2820f16aa 0x1af419988630206 0x14241aa845d01da)))))) (q (q (q (q (q (w 0x22c01e87c708d2 0x216c427885d100a 0x1a0404c8853036e 0x694292803910ca) (w 0x29fa01cc05310c2 0x6dc42d803d81ea 0xe601c8855034a 0x112c029c0211ab9)) (q (w 0x21541fc8ee08117 0xe420281b710b6 0x14a01cc09910a6 0x13ac23280f50806) (w 0x266107871e80a7 0x107a0d2c4c90431 0xf444a541b595a6 0x8662858a78836f))) (q (q (w 0xfa437c81b30c55 0x132c4bf850b0bfa 0x3ae42eb8a830976 0x3a621b9c6a7102a) (w 0x132c4bf45018a16 0x142c4bf45258976 0x23bc44646bd8a0a 0x1e7e5848b028d8f)) (q (w 0x1eae2a285a90395 0x256a402c4691e6d 0x45c0a348258e1e 0x20d61b88880828f) (w 0x2bd203cc0790139 0x1314520484f8a1e 0x22ac1ae889a90a7 0x215e144803890ab)))) (q (q (q (w 0x33fa42cc3131335 0x9242dc67f0a1a 0x12945e288c109de 0x142461b402581a6) (w 0x218606989e490bb 0x218e4bf80ab1811 0x2e5a089c113024d 0x22411241278cda)) (q (w 0x7b413341998332 0x219616081bb044b 0x1faa477ce211a99 0x2c9a499c4a5095a) (w 0x1a64451494b9b2e 0x254e758889e8d33 0x2d324adc1471141 0xec76e496f8c32))) (q (q (w 0x209c330896e9363 0x23d615688f4904f 0x25be5da8e6b1ec9 0x33c06189e58e42) (w 0x11ac455873313ce 0x235c44288bd1136 0xa2c5cf884b13e7 0xd3447180ff0072)) (q (w 0x2e8421b49f58a8a 0x226c24384070982 0x27cc52288bd0ff6 0xd3447185f900e6) (w 0x1ffc4fa860f0cc2 0x3fc01c85ab0a8a 0xda4f9c28b1096 0xd344fac5650d26))))) (q (q (q (q (w 0x16ac2a280ff0072 0x103c00d49ff8cc2 0x444f48470881f 0x784207830b0656) (w 0x19dc4ff85db0bb2 0x17e45e585150cc2 0x28042d585450ffe 0xa12207c0ff0072)) (q (w 0x67462c805b1e82 0xe415c8677081e 0x1a74611440f81fe 0x314c21785cd006e) (w 0x28042a2834d081e 0x27d2207c0ff0072 0x103c12981e10bb6 0x16ac2a28bcb069a))) (q (q (w 0x3fc01c8a010cc2 0x204423584f4881f 0x16ac33b8a01081e 0x103e4f980ff0072) (w 0x29143f684c11b4d 0x20f4243840700e6 0x123c35949f5911a 0x10344098461091f)) (q (w 0xea46488aff04aa 0x280401b8d4b13ea 0x37e40a6803b03a6 0x2e7c30789e30aca) (w 0x17e44f9840f0516 0xe43308677069a 0x15143ff85eb01fe 0xa2c413440f8b56)))) (q (q (q (w 0x2a1a207c40f0e16 0x1ace07f828b1696 0x2bfc12a840d1025 0xea62d585450752) (w 0x310a3ffc27f08c5 0x117a413c70d08da 0xca400849f384fe 0x27d631a8c228653)) (q (w 0x1aca4ffc8d51171 0x175c4e48b4d1ef2 0x1ace2d585450e16 0x227c4e4caa31175) (w 0x15141a6846f08d6 0x98252bc6b313fe 0xe4537c2b913ea 0x29fe0398a4494f3))) (q (q (w 0x10bc2e6815514f1 0x1acc4ff80ff18a6 0x15944d88f28885f 0x14c430886909363) (w 0x14c6388846d0a52 0x379c4468aa31139 0x2752308c0390556 0x16ac35883290bf2)) (q (w 0x29a2194c0ff0072 0x104413d838b158e 0x184419488130552 0x341298313069a) (w 0x14c42ec832d0016 0x26c42ed81e10176 0x13d45e580ff0e22 0x19842a2846d0b56))))))) (q (q (q (q (q (q (w 0x39bc56c40bb8cee 0xc4c05d888f0572 0x3fc01c8a57085e 0x301205dc6b313fe) (w 0xec1d48c91091e 0x74c2ed89e30aca 0x15141a685ab0cc2 0x94c4f48dae8553)) (q (w 0xaa46fc81e10bb2 0x2f2c07f86771196 0x206435985450b56 0xaa633080bb1dd2) (w 0x22ec1548aa3113d 0x1acc4ff80bb1dd2 0x103c2a28661069a 0x2a8c46340bb8516))) (q (q (w 0xd1c51842a99142 0xfc429e43298c06 0x103e26786d48753 0x98a208c2bd0ea9) (w 0x3cd4446442f93ea 0x1f5a247c4491142 0x14c62d285830932 0x1e022d5c6cb0d19)) (q (w 0x30c08083d7148e 0x1a3626a814a8c23 0x14c2348c01f0071 0x26ec48286b18572) (w 0x3cd4447846b12f2 0x1ace2d780bb115e 0x2fc6ca834d1391 0x214413384990626)))) (q (q (q (w 0xae42d2815b1cca 0x3cd4447814913fe 0x2ec359889f115e 0xa2c41f46b38342) (w 0x2232359c8570d66 0x3cd445046cb9d2a 0x133425e80108faf 0xa2c475883a9027)) (q (w 0xe407686771242 0x26542d787110512 0x26c679a88c6920b 0x136c24749c9909a) (w 0x241435949d58072 0xae45a78840920b 0x5144e0895093d3 0x3cd432886f5127e))) (q (q (w 0xd342fb8c1b1582 0xe405d86771392 0x5162d787110512 0x27a40a286db0551) (w 0x275446a86cb0072 0x1c4449082890516 0x1acc05d86770b5e 0x275446a89e91e6a)) (q (w 0x19dc49080bb0d96 0x1acc38882890072 0x27220a2c28b0b5e 0x2272154c2b91116) (w 0x235415c82a91116 0x514236821312f2 0xe433b89210176 0x16bc35987110512))))) (q (q (q (q (w 0x3df470e41458516 0x5440a781d703ba 0x241433b856f028a 0xbe41728f10828b) (w 0x171c4d241d78572 0x75c06780c30e42 0x1ffa0ebc4830e66 0x7760a2867704ee)) (q (w 0x39cc25289f11391 0xa2c14480390176 0x514321834d0cc6 0x212c79a889a84ef) (w 0x197c13b82a9918a 0xa2401c80bb0cc6 0x126425a42778516 0x13c449d851b0fc6))) (q (q (w 0x34521a6cf351002 0x222c28d82ab0932 0x27241a68bcb09e2 0xd3679a88011d26) (w 0x5141a688bd1081 0xa2401c82770516 0x30221a6c0bb0b5e 0x345226bc4c309ae)) (q (w 0x1ace25a8bcb1a76 0x6142f346cb9022 0x135c2fc8347129a 0x227452287eb0d96) (w 0x224441d8e9300e6 0x11ac154834d1022 0xe413b828b1972 0xaa605d85af0512)))) (q (q (q (w 0x29143f684d50d65 0x3a4c41e88ad00e6 0x16bc144803909b6 0x22aa1a6c2770516) (w 0x13d41a6884b13a2 0x145433b82a908e2 0x32e414585af028a 0x15846d042a984ee)) (q (w 0x1cc2d285e7069b 0x1cc08480c3019e 0x22844358da508e3 0xa2c05d856f107a) (w 0x11c226bc2890072 0x2244433883b02b6 0x15bc26b846b1402 0x32e414581450176))) (q (q (w 0xa2401c82a904ee 0x20dc0eb884084ef 0x1a7414580bb108a 0xa2401c82a904ee) (w 0x16ac199844a83af 0x3d427585af0bee 0xa2c228814504ee 0x75a154c27701ea)) (q (w 0x75e13b82a913a2 0x253213bc0af18ed 0x1a42154c5f9068e 0x1a4c01c44519402) (w 0x3743d144718512 0x1994154827717a6 0x198c235840503ba 0x291479a87fb1136)))))) (q (q (q (q (q (w 0x16bc00f80730072 0x1c2c45580bb118a 0x11c4350814503ae 0x368200fc1d70e16) (w 0x56c5dd89e7019e 0x169439982890072 0x2214145884b00e6 0x1c2c05d856f118a)) (q (w 0x215c349801f03ae 0xa243588038803f 0x231c507828b109a 0x75c382801f0176) (w 0xe40a28a01113a 0x1c1400f8a0f0512 0x37446f8401f83ae 0x1a5c00f40bb8572))) (q (q (w 0x138450e401f83ae 0x10142358432828b 0x9dc5e941d78cc6 0x440578a4083bb) (w 0x9bc13486d6815f 0x9a635484bf080e 0x2c9a137c3191075 0x2e4213bc51d08f6)) (q (w 0x13543f644718dfe 0x136e0088cac89af 0x2282270ce6d1095 0x4ec1d444f58d8e) (w 0x136e00b84da8753 0x1b8a2b0c06b13b5 0xf5c08345ab8be2 0x1bdc16a86f88b5f)))) (q (q (q (w 0x142423687070cea 0x92c744855c85ab 0x179e284824b8c82 0x21322f8c3131d41) (w 0x29b233bc83f1d8e 0x225c42146978cf2 0x298442146a1803e 0x13341d446b1803e)) (q (w 0x19a405984368d67 0x3062059c6a9097e 0x288477746c79236 0x288408346cb8f8a) (w 0x225e2868e5e8fff 0x173435d86d51095 0x10845c582ab0932 0x23560698597169e))) (q (q (w 0x241642288370545 0x14d44e0cf570865 0x18ac34d89e09393 0xba452149d58de6) (w 0x13bc1bf87810e46 0x1ac067810493c3 0x14f4285853493d3 0x19046af49f58a76)) (q (w 0x28c626f89c2943b 0x14d472f85050a6d 0x14de21489f507d2 0x18e431b854d1435) (w 0x232c746454d81a6 0x1e4479649f597be 0x20f23c8c2f905fa 0x2a5250dc83b0012))))) (q (q (q (q (w 0x4ca520c3dd0a2e 0xf5c17481030272 0x212a099c06b00ca 0x11e424e8e5f12d6) (w 0x1dac4f080388273 0xdac221831300ca 0x126428b8c5106ca 0xba24f0c413073a)) (q (w 0xda408481070052 0x1ca43b689e10266 0xdfc3af8781140a 0x454209839d164e) (w 0x1b7442681390267 0x24c42288371746 0x397a09cc3330d96 0xd1c09c472999d2))) (q (q (w 0xb8c16f87548273 0x278617a80cb1ea6 0x14fc189844317ed 0x3fc6a18b971082) (w 0x1a9c4f0803918ae 0x1b741bf884d0e7e 0x12b442586691746 0x101409c87e3093e)) (q (w 0xe7424c8845106e 0x20ea09cc34b0666 0x211441b81390546 0x4e4232883c8273) (w 0x38c6cc41398666 0x286452d809c873b 0x2443388b3901fe 0xae410280391502)))) (q (q (q (w 0x24d411382ab09c2 0x2cac5aa8a050afe 0xd2c2fb8b071096 0x20f4426883b068e) (w 0xa9c4f882a309ca 0xf6c1ee83e109be 0x1b2c09c851f0a36 0x4e61998845106e)) (q (w 0x4cc28f83e109b1 0x4e4421868f0fc6 0x20f45d186cb0126 0xa8c41d833308ca) (w 0x1fa2bfc837108a 0xa8c41d880109aa 0x211436e884d0cfe 0xccc232883d106e))) (q (q (w 0x1e4416e8b588d97 0x1b2c3f18bf10efa 0x137c272857f1096 0x20f45d181391086) (w 0x1b74426833308ca 0x225a09cc837108a 0x200458c807f12d6 0x12742bf46cb8cfe)) (q (w 0x146c24c86cb1096 0x20ec1998465107a 0x211436e884d0546 0x3b7a09cc139106e) (w 0x98406180cf03ca 0xef401c824504c6 0xb7401f828900ba 0x16cc62e405d85e6)))))))) (q (q (q (q (q (q (w 0x246c316862b013a 0x210c00f88488aff 0x225e49c80388f23 0xae4072c0e50071) (w 0x397a49cc6b509c2 0x20f242dc85b194a 0x132c66649e19452 0x2092521ca7b1cbe)) (q (w 0x3d5c71e482587de 0x1bd252bc66d0bae 0x20ea534c5ff19be 0xbfa53cc8571402) (w 0x31543cc89a500ba 0x75c3f18c910b8a 0x146c24c84ad18ee 0x137c49c82890072))) (q (q (w 0x11ac2028c9b195e 0x211441b8a790cc6 0x19e41c0801f1002 0x100c045405d9096) (w 0xdac2cb88408117 0xf5c21d8517064a 0x3d843c083f90d82 0x20dc5238d770896)) (q (w 0x33b419d8395108a 0x7541eb89da8513 0x211441b837f0f02 0xf7422041d5872a) (w 0x198c14481d511ce 0x210c67684d30572 0x139c0e641d5803e 0x75663681d48513)))) (q (q (q (w 0x110625680cb13ad 0x11043f18e8303a9 0x212c42b883d0572 0x2f5c42541d580ba) (w 0x17441e81d51076 0x75615c89d680bb 0x1106425841314f1 0x326a273c9391115)) (q (w 0x31e426e890f0a1a 0x2c407e879901c6 0x21342028515003e 0x110441d805d09ce) (w 0x139c426885b1096 0x19e4220883b080a 0x2782220c05d1096 0x11ac53c44e7817e))) (q (q (w 0x110642584e70882 0x25da273ca791095 0x274a42dc38b0a1a 0x11ac331880104ea) (w 0x15fc35786f284eb 0xf1c40087ff0e0a 0xf441e780ed0a2a 0x101447b82750062)) (q (w 0x216c72f880f0a1e 0x139c2358bc70296 0x7c02e84410cf2 0x139c5df814a80bb) (w 0x17602e884d0882 0x41a128c2510071 0x146a13ac1030c22 0x12a413a43c7893a))))) (q (q (q (q (w 0xa9c1e38845106e 0x20f442b84eb01ea 0x3aa220c84b00ba 0x3ae26488131d8a) (w 0x248a273c6411559 0x14244f0457f8cda 0x14da308c7090a66 0x21343848611127a)) (q (w 0x1f8c06585351276 0x235c08b88948a6f 0x1ffe0658f528c23 0xbfc61181e51ccd) (w 0x393a409c2b5010a 0xe2473ce8b057e 0x5cc01c42cd859a 0x9ce139803882e7))) (q (q (w 0xe2074c25901d1 0x37c01c40e181c2 0x9b6136803881bf 0xe2073c0e70071) (w 0x964339466b8cd6 0x19c633880388ce7 0xe2337c66f0071 0x93401c4287850e)) (q (w 0x93e1278038849b 0xe2163c2c70071 0x5d401c416f82de 0x5e60bc803882eb) (w 0x5ea146c2590519 0x9640c0417b84b2 0x60e12c81828303 0xe216bc25905ad)))) (q (q (q (w 0xb3c01c42d185a2 0x23de12c89fc859f 0xe2487ca090071 0x2bf401c42c98592) (w 0x24f65e780389247 0xe23b5c76b0071 0x87401c49779672 0x274e62b8038843b)) (q (w 0xe24b0c9610071 0x36c01c49db9822 0x278612c8b0e81b7 0xe2392c7250071) (w 0xd9c01c49fd9ab6 0x2826634803886cf 0xe2523c2591a3d 0x9646df4a799802))) (q (q (w 0x22d645a80389503 0x277254ac2591cdd 0x105401c49dd84b2 0x2a5e12c8df8882b) (w 0xe2556c2591c81 0x39e401c4a9f953e 0x2b0e12c8b4a957b 0xe251bc259146d)) (q (w 0x9644d748dd91ba 0x9c61388038935f 0xe2557caaf0071 0x1d1c01c47518ea2) (w 0x2b1e73d80388e8f 0x3262565ce430071 0x9645f24ad384b2 0x2bd612c8b4495e7)))))) (q (q (q (q (q (w 0x3c1257ecd430071 0x96455b4b0784b2 0x2c3e6ab8038956f 0x302a07fc0ff0071) (w 0x9642494b1584b2 0x72e0e580388927 0x95a110c2210071 0x111401c425784b2)) (q (w 0x1eae3d58038888b 0xe2134c2690071 0x96407540399616 0xc844ae8bf481d7) (w 0x226400f889284b3 0x35c76a82668643 0x282e2588a0a92bb 0x278a585c57103f1))) (q (q (w 0x16cc54185d70ca2 0x2c8626a888c963f 0x176431783a30acd 0x195c589894c9647) (w 0x143c22b86030ca2 0x6c44514603868e 0xb1c1394b138642 0x19b44e0424f849e)) (q (w 0x28f2163c469080a 0xac420849c18cfe 0x141425e85ba8823 0x3c606080f0947b) (w 0x3c607888810c0d 0x3752303c88b11c1 0x3dc7524b398d3a 0x1bca5a2c9110376)))) (q (q (q (w 0x2d2e33f86ad0a1a 0x13cc58b8cd11b09 0xd760d8835c96c7 0x6925bac0ff0d21) (w 0x2e744234b7b87ea 0x197c48f4b878632 0xadc26b88aa923f 0x305c39044d78572)) (q (w 0x33c061896f0b3e 0x174a4b7c0730212 0xae43608c230742 0x2d0c3aa87ad1713) (w 0x1a744b78157176a 0x2e762bb893492df 0x22aa0d7c063035d 0xadc15c87ed081e))) (q (q (w 0x6cc313440f8556 0x34ec5434b9f9472 0xae420c8d28977f 0x121a20cc4a503aa) (w 0x137626e8b250bae 0x1bd25e0c4c712a5 0x12fc26e4bcf92a2 0x101c26d44dd89aa)) (q (w 0x16c58244078812 0x10263258bd080b7 0x35ea217c2b9085d 0x14a26dc9551216) (w 0x1bb475440539902 0xa6c0c5464b8d4e 0xd74293418b8686 0x1afc3198d2c8537))))) (q (q (q (w 0x2e943a9434383d2 0x1ccc10486c90686 0x211451d82bf05f2 0x1f8c14d8403106e) (w 0x27d42bf8e5e8687 0x38ea293cbdf1d1a 0x140c63b84370162 0x19b429a83590816)) (q (w 0x3a344fa85270d06 0x11a4202880117be 0xd94037831a8163 0x2fc21a831306d2) (w 0xccc42589ad0206 0x140c536884d0166 0x211423c8c1b0816 0x2c428a88371002))) (w 0x11a438985350d06 0xb3880a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,2040039),(16,180229),(18,563008234047840309),(21,490938544308133925),(22,515044718533180521813973803150),(25,66498963705999737574629509),(27,139649050722388),(28,73752592536779443454320692),(30,6912983127),(37,262463237744567271133980827654),(41,477438191860375628),(42,13825794191),(43,20106723626711015559700079660293570564),(45,1107994922492248199),(46,9298280527665604337704),(48,2150150839503402615269437940580356),(51,468400752277372935),(54,2751643665),(56,57177356402705),(60,62870636581019528467644549),(63,77078356160941475810156706),(65,8117504253867792375965),(66,892973),(69,32040334672454706132516886),(75,8523726907),(76,117571947135697304458575916),(80,9187451443338951557268),(85,123703179010133),(86,138551150108828),(87,65894427121817113412665477),(88,68010010412633673912098856),(89,4685793757657835972267249802477590),(90,69521647351997886754103337),(91,6936696433976968110220),(92,1013431976379195542),(93,563005483322351657),(94,7748474768760792842387),(99,14647097636781151133702),(109,6198813155830515793960),(111,117107988783156),(112,86321663090740),(114,117108525670452),(115,117107988668468),(116,702643465285042229),(117,8302030241947182080053),(120,14647831753209508339741),(123,68725852823612),(124,8214690355266556165292224770646037),(127,15504023604),(133,10404369013426366930965),(135,75566055071188231870718099),(136,1769950940997263366),(137,56826376431345253139759244),(139,139102516093015),(140,9408965499556988289186),(142,467994533489602041545992814728),(147,8449599695888791928980),(148,66498963579883003948712076),(149,468430991934496847),(150,309516142871230884815804071958),(153,2397620055506908237503769646261899193643188240),(154,51681207427091),(156,896308691803578408),(161,15089819494550180372486),(162,53332421566486),(163,1139536058171293783),(164,1139536064345866327),(165,1121517267924459668),(169,140200551669881),(172,468429889603969032),(174,55531914207237),(176,468429893160837125),(177,10773132750418941878276),(178,10773348923201055662084),(179,10773348927599370608644),(180,57179973910569),(181,262472608100382516160592134148),(183,125905424130100),(185,95118829854772),(186,125905692565556),(187,8707908163811694452869),(188,125905155432500),(189,774711505958502453),(190,1044962122512515238),(191,1026915284316102788),(192,1026913085091250229),(193,1026915284114505781),(197,18278994567683317838357825592953643026),(198,88859885123832280323784710),(203,1139536064413335652),(204,8781505959783715446919),(207,1035923583082487942),(209,1463717712080592900),(210,68010268680586249578455185),(215,468400752277356551),(216,16979255381),(217,105016045478050),(218,262468980880201815603684622340),(219,15436669071),(221,69827377856572),(222,1139537164662710374),(226,68725181653069),(227,1008898681883779112),(228,876630),(229,1044961022799355956),(230,6510329935),(232,6510256205),(234,68725651185684),(235,1121517267924459716),(237,495453140528382039),(238,604183655912936430039433715860),(239,68726724976693),(240,102266259734690),(248,68723033800733),(249,1071983719874019497),(250,1153052362061512877),(252,97926828761958441661038596),(255,76473634987712128990503090),(256,138554371768461),(261,20605143560311152889433915112643215426),(263,57181517430831),(265,1148554809748234455),(266,631425288912419899384035377314),(267,963856087936049173),(268,9445881507353825239200),(270,1139542110049198132),(272,9335083923479846879284),(273,311992023466418580665611681858),(274,490925348289355796),(277,385041),(279,8388976657),(282,3911007015839400648708),(285,20605184107795874617124120365495451668),(293,633902378212016725990781419735),(294,1466420),(295,9002853371271070253108),(296,12013690932),(299,85771907293237),(300,454910295165534213),(308,42041825443646537109557233356562014260),(309,563000536660680724),(310,12684795956),(311,954855486757838888),(312,5192923327529778987907505672716340),(313,9002857882567748780084),(314,262472608100432061257272958998),(315,20605184110272661353157096541172285468),(320,8781663611061588770958),(323,1384500),(324,6510272591),(326,16644374581),(328,69825297096763),(329,69827377619015),(330,8523726945),(331,66523675041828),(332,477417848411856900),(333,756672915240050728),(334,74357719601440902302318798),(337,58280626528322),(338,954848891298807869),(339,6510313559),(340,1044962121573064870),(353,69827377635407),(354,139649251729448),(355,69219305198682468769243342),(356,1139514621251829812),(357,1139514621251829917),(358,103915459944500),(359,139100905906228),(360,139100905775156),(362,9408961002007292469438),(363,138551149953077),(365,32038969464750270773895174),(368,8523309085),(372,218257487486980),(375,9445777915214869012642),(376,66525151658025),(378,4161183773),(379,68727664525357),(381,163422896224259110650398244873),(384,80273342496835),(387,125355265302633),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(395,57177624879140),(400,116556286443604),(401,11953940565911115702276),(404,9445881510652360188111),(406,116561924366468),(407,125358017388676),(408,125358554259588),(414,8486502191235264528531),(416,9445881522748061950049),(417,6198808636835041566760),(418,12027736550504854511622),(422,2109623158496576773982197005746180),(423,126457663250566),(424,126458401448087),(425,77380587539208613629698068),(426,9408852906269715611783),(428,9076811514592278274198),(430,8322211925),(432,122407650382626227061620802),(435,1139536614906896436),(440,14563614787),(441,77380661434350473959882838),(442,9076811516241478590662),(445,57179973926953),(446,52232507088949),(447,15053020595190753755202),(449,923326993851793540),(451,74357129229057796870897705),(452,932334193106534532),(454,114912320618537),(455,986377388634980484),(456,468429893161197645),(457,119860593524899),(462,7859069666459330330664),(467,9187491979584291397839),(468,77379554481080115515334801),(473,6913007703),(478,968378385436033159),(479,213862125658156),(481,4686022491057880162372),(483,68725987065947),(485,9445881502405955821775),(490,9187491980684071469263),(491,218257487446025),(497,68725986926609),(507,14647012043646870560774),(509,3911124121526621863942),(512,77379554481079015601078406),(513,6308945939),(515,117112150016204),(516,1148548762098712766),(517,9076811514592278274183),(519,77379960331966627763953717),(520,1842040974185308206),(522,76472970819325192528101428),(524,8560320643241886785589),(526,1135035214705164388),(529,1121518367436087446),(530,139652339056681),(532,9445746394417000456352),(533,1144032512986611838),(535,68726724927508),(538,990910679573102740),(540,17614380569794185001388762192549527556),(542,9261364524272049627284),(544,1135044006570106920),(545,57181383213061),(546,9335020892328060756020),(548,1139528367697362984),(552,8412278300897062854697),(555,9408884439714182652111),(556,8265145763751085457574),(559,999917878962077846),(562,6510272582),(568,631425893781221133864861925538),(576,468412845562855429),(577,68727664844845),(579,71335183677961896652873934),(580,9408884439714115485872),(581,558512880086581315),(582,1139547059529613432),(583,76472970769809786620526645),(584,8523849757),(585,604180029024761085214239809589),(586,628949711360505988119847649435),(587,4686036000755170132021),(592,2535563672762438451610998977085456),(597,20605184110272661131733090320148119556),(601,1067410293204492373),(602,77380587606836831250038941),(619,8154424768003639320629),(620,2535563675180659057251876711530562),(621,1842020080779960361),(622,626467786025557781176926191820),(624,1134999475543580712),(627,1130533264211607716),(633,1139540463198052540),(634,1026938377012428841),(636,8781505959233355628593),(640,9445881507354093674656),(648,1148557007093473442),(652,53332622934095),(658,9335065932723589333078),(659,65894390228308072856363048),(663,37782510945688110338949180),(664,65289853135170858488602665),(666,8302030245798761267240),(667,557138307531921122972993495080),(673,140204712976574),(675,15436906723),(678,55531981676597),(683,1139538264174731440),(685,218257487446020),(686,74357977846845786507894990),(688,434181),(691,1062977070777794724),(694,1071984270166614182),(699,69827176439887),(702,5704589341),(704,1099005867796832419),(705,544758907138607916221928480809),(706,9335178527112722612397),(709,9445872500154973249752),(711,1148545463832068262),(725,572008835024666671),(727,218257487478802),(732,9408803352377679986851),(733,9408852909568585605265),(736,66527634972742),(737,414377898989232148),(738,9003002018649833971859),(739,1819524075560099884),(740,136904567431383),(741,468430992874152015),(745,1639370194458083372),(746,1639378441399271468),(753,9445872513899338244253),(755,633902378212016725990982746327),(756,20937592543553154054227870507455594514),(760,8560320643240007475220),(761,1648378493358686254),(762,1648386740299874350),(769,1148545463832207567),(770,77380661434351572665778333),(771,139654620708924),(773,1144045712428351662),(776,558512881428783188),(780,9335151506615074267348),(781,74357129229057796870897672),(783,46732801359901),(784,8389001261),(785,8275532635339926829490472726577196),(805,77078356151934826311049378),(806,9445746396616225120463),(807,39549198378520149751921869182001709201),(813,38388006936220543708807228),(818,1040450275608535175),(821,16980549684),(823,16443547700),(824,16443416628),(825,9298276040562678857781),(827,616567892599377989367598153768),(838,9335174015816043831444),(839,4612122917074501124125),(840,1026874047126208553),(841,8523849781),(842,631424987086856416845666771078),(843,9187491979034535583942),(844,1139537163924217958),(848,1121488672031154216),(856,1121488674715525160),(857,9445746394416463192209),(860,563017579627978772),(862,9408852910117939150934),(865,57181517684783),(867,62871005538427247334113413),(869,77078356043844036737695784),(870,135251070722077),(874,1153060608667254972),(876,1148557009912430812),(878,69826102698050),(882,77682892848727232232439986),(884,901257829137542571259274493972),(885,2576128491365168170659189658861612),(892,1153061708313116862),(893,69827377684542),(905,8523409190731657134287),(906,1751936540138848260),(907,5704687624),(908,1769950938648330244),(909,1787965337157812228),(910,9076811516241478590614),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(914,7748326147773932134452),(915,3318031),(916,4422075378091184618808471089905704),(918,3252501),(919,1026879545892315177),(920,3318037),(922,3318043),(924,3219749),(925,3252517),(927,3350821),(928,563007134804353069),(930,3252519),(931,1153060607593242676),(932,3350823),(933,1769972931565568044),(934,1787960941393371154),(935,1783483730447679532),(936,8707894651364685422644),(937,1819512527466643500),(938,1842030525603495980),(939,32038674262801896899411984),(941,1176501089039917271056484411686916),(942,563007134804754509),(943,14352044320389790793794),(944,14499618272979467206722),(945,68726724984891),(946,1148541614803321039),(947,9261310487124506099878),(948,307041168527758110209454997532),(949,8117535783463230349364),(951,3252549),(952,3318085),(955,3252551),(956,262472305868950137102397882384),(958,14942340130748496445506),(959,544992186539229222),(960,14610298737421724516418),(961,851230912812589076),(962,139099160354837),(963,3318109),(964,554003234286264358),(967,544994935452770372),(968,92367030632488),(969,80273342496875),(970,4612163453319907917865),(971,722988418703555085364703068164),(972,756685010740740136),(974,1026900988382969956),(975,17281667831034415822194456043303616518),(976,954843394345042004),(977,1134987379439861884),(979,1143994578694602878),(981,127008962355252),(984,1153052362329948220),(985,963850593599782998),(988,1035908187637710950),(989,1008886589873487968),(990,257522056684557140158337843220),(992,544996034964398118),(993,657604719426961424),(995,1148541614467752086),(997,1153060607526371541),(1002,454892702644117512),(1003,8412679115216517505065),(1007,544992186538844167),(1008,1139532212699037724),(1010,117108928127037),(1012,54429382639636),(1018,995399427202392084),(1019,454910295165706260),(1023,3557138461),(1025,140203236540585),(1026,9445746396066402181280),(1027,20251647521559262446026768),(1028,633901772789241148365995319316),(1029,309517049934656581350313017388),(1030,8449342941223417585685),(1031,9408960992110882447510),(1033,8389042221),(1035,69827377872919),(1037,15053034108739421585474),(1038,1319610221861552137),(1039,139103723774005),(1040,269902968825057839341090422788),(1041,1139534415213011092),(1042,1139534415682797773),(1043,1139547610023682263),(1044,544994935452770340),(1046,3911092585881856737321),(1048,633901769136772302178475221033),(1050,16644776003),(1052,3837377668281373466660),(1059,468429892758446116),(1063,9408956492909435781240),(1064,3837377668281373466665),(1065,8302007727800557142149),(1066,138552828133500),(1067,2039860),(1068,887265758219247657),(1069,9408947489558740271319),(1070,9445881507353757843618),(1071,53332018634781),(1072,50583239565348),(1073,68010121097625910757654649),(1074,572025875709927444),(1076,138548934582325),(1078,2150098844208105591415719610859524),(1080,1117012568181407864),(1082,117108928127038),(1084,127008761233577),(1085,633901772974213054940499288148),(1086,74357424422003927749927046),(1087,32988905766917),(1089,1116972980930379896),(1091,9445881522747256512685),(1093,1040444),(1099,1013428127953821748),(1107,1148557008301646014),(1114,9335065901383682261044),(1118,5704687657),(1120,68725986992205),(1125,127008962699471),(1130,633876078799022704654029332520),(1132,20605143555358485742725729717542469676),(1134,77380587498725151291490356),(1138,56631157776466),(1139,9298140911131769929789),(1140,4161249325),(1141,5704687638),(1142,69827377741886),(1143,572025878663061589),(1144,68726255427661),(1145,8560329674632410701911),(1146,5704736821),(1147,6198669009303070220328),(1148,8449599695888791535749),(1149,76472970819351584565772492),(1150,1153061708313116883),(1151,3557163037),(1152,1035913684323213340),(1153,4026867729),(1154,92365486989352),(1155,2751627281),(1156,69826371108911),(1157,5838807047),(1158,9408852906269715611798),(1159,851275997957562420),(1160,69827377725500),(1161,140204712419449),(1162,20106804763777978461711489256994996264),(1163,1153060609405583580),(1164,495453140528439366),(1165,102266460979345),(1166,734156016614973540),(1167,1148557009912299708),(1168,9445854497302006997205),(1169,1148557008099885108),(1170,4612176961917619044372),(1171,1139538264443338948),(1172,8523726935),(1173,9445881522748867313852),(1174,9408979022453115945148),(1175,1153060608197492924),(1176,139104663568468),(1177,954848891298914397),(1178,262470492037476332793191841836),(1179,89618654371945),(1180,7859069662059672608808),(1181,8523259933),(1182,140204712501300),(1183,1026940575633997924),(1184,1564849),(1185,9335025395928627650708),(1186,454896551270359060),(1187,1153060607593390268),(1188,1153060606586618013),(1189,20605184110272963916698432820180697116),(1190,1071984270166769830),(1191,1071984270166769833),(1192,140200551743650),(1193,1139533865389334624),(1195,69825498669118),(1196,1139534415481462938),(1197,1139536064412590180),(1198,46733271146501),(1199,1148557008301629628),(1200,9445872513899069415476),(1201,631425893670464097783578378397),(1202,77380550686333686760734917),(1203,68914527372429977790414868),(1204,9445746397716004708497),(1205,140204712829133),(1206,1040471),(1207,314474552821523216354142232617),(1208,32039928803546090068017158),(1209,463926293466570793),(1210,14610298719827592052777),(1211,1098981674178478132),(1212,1139547610493419735),(1213,68725651447861),(1214,274854729019115366590001463342),(1215,981902380337037398),(1216,140204444524760),(1217,1040432),(1218,1450111),(1219,14966317178),(1220,9445881522749001547998),(1221,8389484597),(1222,2150190453584585897409895756611588),(1223,8523849822),(1224,9002970490152766119957),(1225,130300517498933),(1226,1237033),(1227,55531511914578),(1228,9408852908468738433169),(1229,463926291520200745),(1230,8523620432),(1231,633901772789241148368143024181),(1232,3984965149814021595204),(1233,9224480056518695862459),(1234,8389115957),(1235,9076897086833690337467),(1236,3837377660034230853670),(1237,14966317181),(1238,572025879132741702),(1239,860291444220592181),(1240,9371972879434429931561),(1241,90713266470932),(1242,3911092585882863370281),(1243,69827377725493),(1244,1153052362061226065),(1245,1153058409375523029),(1246,9150598491986426708088),(1247,117661570228358),(1248,9408839394920943370390),(1249,6308945990),(1250,1148555905367113890),(1251,8389042224),(1252,40546099100378082461636142279425327144),(1253,8560320698775009263749),(1254,335894),(1255,712712),(1256,712745),(1257,7859069662060276514856),(1258,5192928282312582728862953171296348),(1259,563000534983155732),(1260,1237000),(1261,125351036878888),(1262,85767611654165),(1263,14026547292),(1264,9335174023513095077941),(1265,9187541525778134745284),(1266,314468808947915308548615094276),(1267,335892),(1268,3556950021),(1269,32039670463549668285841449),(1270,29139474292756),(1271,1148544913942167758),(1272,8523620444),(1273,999917878962077863),(1275,1237012),(1276,1071986469256175665),(1277,59380540940373),(1278,1153060607593127988),(1279,138555176222816),(1280,68725986992181),(1281,563009333223923732),(1282,37782842978067640652152880),(1283,56630687858729),(1284,1153060607525888052),(1285,562996686692261908),(1286,563000536661000252),(1287,141303955308668),(1288,98410317651988),(1289,1122324),(1290,1139538264443338916),(1291,382843355278901268),(1292,92370050818182),(1293,7896161319035788394536),(1294,1130524467044843668),(1295,71333560125763489279221905),(1296,11275468809),(1297,77380587552798587014054061),(1298,9002984003701568995476),(1299,69825297104947),(1300,712724),(1301,13355458647),(1302,53332622876701),(1303,9445872501254350430382),(1304,14965989446),(1305,1842018981268037638),(1306,1139534415615606868),(1307,42540427923887283726365839844911005749),(1308,9445881522749001547966),(1309,8389001245),(1310,1148541614735728785),(1311,1062976521022120100),(1312,21103969149531304502127684517634867266),(1313,5192923324204827137584352015417384),(1314,3557007368),(1315,887303695867617333),(1316,55528894308390),(1317,69827377766462),(1318,604181237950603217833564741682),(1319,16912310325),(1320,9224480056518695886995),(1321,631423777755100322561103593634),(1322,32039670463549668084514857),(1323,9335092958719668560078),(1324,1153052362061488304),(1325,125355601207437),(1326,57177826205734),(1327,9445872504002122743953),(1328,8523669591),(1329,4058752127208035762198),(1330,1139532216055480416),(1331,17047216301),(1332,77380661420849021664755887),(1333,38387305865350358824747049),(1334,9076811514592278274246),(1335,68726724927524),(1336,1117010915222388856),(1337,314470321470415540720478142508),(1338,1153052362329948209),(1339,1071984270167023791),(1340,7859209280796557885492),(1341,9445746394417134690464),(1342,32038969451239472898392073),(1343,3557105693),(1344,103915594154037),(1345,1153060609606852796),(1346,55531042127892),(1347,1139547610292060348),(1348,9335178535360335151292),(1349,1153061709118496990),(1350,1139534415682314385),(1351,127558852305022),(1352,9408852906269715513494),(1353,1040457422433992870),(1354,1008859098793811989),(1355,604186074354943536044338118709),(1356,139103590449315),(1357,1148557009576493229),(1358,8449622213886928781460),(1359,1148557008301629492),(1360,46733808017437),(1361,8523849815),(1362,9445881522749001154735),(1363,139652338729020),(1364,69827377872958),(1365,77380661402821425928437922),(1366,626467786025566774629265080373),(1367,4949472510447700955397587853353012),(1368,68725987065885),(1369,1035953269560516713),(1370,5704687633),(1371,4949472509238775234855552806846517),(1372,1144039658134380649),(1373,1026937271394050132),(1374,1148557008703864884),(1375,66525822763049),(1376,9408974512256620175567),(1377,9335092958717722034229),(1378,1135032458745421929),(1379,9445872497402972487732),(1380,55531042111529),(1381,4361203381411245748106015319760948),(1382,9445872506201682968733),(1383,32039854985043497655132164),(1384,14227832899),(1385,75264081897717704300724277),(1386,55531511914525),(1387,139653010940109),(1388,382843355748802580),(1389,9445881522749001294014),(1390,1130522268155822230),(1391,2751700997),(1392,6510313563),(1393,1148557009576755388),(1394,53332421550148),(1395,69825498669085),(1396,71334740861516989099909253),(1397,9445881522747390746814),(1398,9445877007603427811493),(1399,6510305365),(1400,1126035163149123747),(1401,702644564997996597),(1402,76472860093849492941586485),(1403,626471413061253001856599474333),(1404,454892702174257172),(1405,4501446957881608257557),(1406,9408965511654300860468),(1407,108312969494662),(1408,126459139006569),(1409,207993875794555023565875363844),(1411,851272699623800885),(1412,468396903785209861),(1413,6571775565707734361445624574967812),(1414,9334710100518767632471),(1415,1148557008368713780),(1416,38387232150448702736736333),(1417,9335088446873300566118),(1418,1134975281522974741),(1419,1139534415213011077),(1420,140204712845519),(1421,218258762907689),(1422,544758907139085345617897300116),(1423,9445872513349582356668),(1424,9335047914472962965588),(1425,9445777926760680521892),(1426,124809201172684),(1427,2515281262251981731506388558430236),(1428,1135033558257049705),(1429,8389361723),(1430,9408965508355497582782),(1431,69827176046639),(1432,6174711875),(1433,69825296998447),(1434,130307430326404),(1435,98531291680774055686422596),(1436,314474552710721136029979852844),(1437,139102583545977),(1438,37480722203628425615786028),(1439,57181114761233),(1440,486445941139406933),(1441,8523849787),(1442,21104029996758301994582019126065594396),(1443,69825498677327),(1444,3984965149810598518789),(1445,1153061708313092311),(1446,9445872513349582553256),(1447,55531041947701),(1448,999917328870719638),(1449,468429890140889129),(1450,8389361709),(1451,544991085953859592),(1452,1148557008100319422),(1453,4021858637960634998792),(1454,8523620411),(1455,1135025313731870844),(1456,55528894341140),(1457,1139534415213011132),(1458,1148555359436914878),(1459,468430992672219143),(1460,468429892288651341),(1461,752191854459822088),(1462,1819512527466668073),(1463,468430992873758767),(1464,5704589317),(1465,486445391383175204),(1466,1040384846008320041),(1467,4612172464368527114300),(1468,1639378441399312433),(1469,8302034751048125751441),(1470,486445941273698372),(1471,4095636594410358423596),(1472,119688342092277903646015517),(1473,32040297616812779986280454),(1474,468429892825489444),(1475,4612154448319676391460),(1476,13429792702690895503404),(1477,486445941273698389),(1478,4575283464424686755886),(1479,4685968447862754230310),(1480,633902378470275654318923940002),(1481,207993875794555024665588318212),(1482,53332622827535),(1483,9003002018100078477460),(1484,8523595835),(1485,123314344747336099095494722),(1486,21103969149529793086522174809884180524),(1487,5192928284428498133166724539195554),(1488,1220649),(1489,794703),(1490,1024059),(1491,468430992672825423),(1492,9408947493956987895931),(1493,11275468820),(1494,1148557009711014095),(1495,123314344747337198137344066),(1496,9335034403677772824780),(1497,9335183032362355490978),(1498,8523210793),(1499,999917878961684551),(1500,269902968788186869195566759980),(1501,3557064723),(1502,76471494859125663271723153),(1503,1139547610292060287),(1504,9335047914476721348704),(1505,1153049061915754605),(1506,68725987065941),(1507,1121514519011033236),(1508,8523218991),(1509,127558852821167),(1510,2515281262251981731508037960089628),(1511,77380661420849021798678690),(1513,73752887684684622807072900),(1514,74961592143371466978656376),(1516,752158315127275528),(1517,1148557009174143191),(1518,9187478468785342161058),(1519,126455112474729),(1521,4464575992129231691817),(1523,604183655986736918782690312340),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,262470492037476332793527386156),(1527,1139536614974103716),(1528,6510190621),(1529,1148554809748152533),(1531,722988418740655753939327975428),(1532,2150175607069564678944540112306220),(1534,70126220933327874010955926),(1535,544992186539458567),(1537,999917878962077831),(1540,981901280825409620),(1542,626473226745166385817501343876),(1543,468430992672677956),(1545,15089670863666976956420),(1547,468430988847120391),(1549,140203236532443),(1550,9371972933319761895556),(1551,8389492795),(1553,68727664902197),(1554,131407076188294),(1555,14966907031),(1556,6510329873),(1557,9445881522748464136354),(1558,9298194909241751183401),(1559,9335178535360133865692),(1560,633897239760463712101279219780),(1561,130300651741244),(1562,1153060609606852828),(1563,1153061707238965410),(1565,140200551743609),(1566,1067410293070250052),(1567,1153060607593250989),(1568,609136020532996765652402487430),(1569,9445872500154771898583),(1570,9408852909568585629841),(1571,3984965149812410785837),(1575,6510272592),(1576,97926828761958442332684358),(1578,9076770979996407218326),(1581,1153052362329686097),(1583,37480722203628425615786021),(1584,262471701406067351385574752260),(1585,170158797841034064484128716721079984373764),(1589,53332488708183),(1590,68725987041367),(1592,5704802357),(1594,633901773675279411084690686116),(1595,9003002018649834406021),(1596,9187469459386929922181),(1597,68725986992195),(1598,3557007382),(1600,745559),(1602,9408965508355497230498),(1606,5839020054),(1607,1153061707440578750),(1608,968382232652865668),(1610,8120721449),(1611,69827377520690),(1613,9187514498681872752846),(1614,9335178530960543547549),(1615,9335065929974743187604),(1618,9076770979996205965462),(1620,5152341173534926822957440892027030),(1621,463926292661051433),(1625,1153061707239252158),(1626,9445804950007712161961),(1627,4161085457),(1630,9076798002144061571207),(1632,1121518367436087431),(1633,8560050449808729710601),(1634,1148557005885292701),(1635,1121530463204942039),(1641,180241),(1643,1130525566757953671),(1645,77380661308244735987212496),(1648,6979870728),(1651,68723033915428),(1652,7563957791726800871560),(1654,6912925715),(1655,9224471042172615540923),(1658,1117020816129425449),(1659,9445881511201579065520),(1660,609136020754362200886062203014),(1661,468400752277233669),(1662,1107983376009314367),(1664,8388976681),(1665,1044961020786090148),(1667,1139536614907412668),(1668,968378385436033174),(1669,140204712960220),(1670,906210194384796718875747663942),(1672,3557105669),(1674,1153060608063275196),(1676,68723436593188),(1677,2576175536713622981926657091674158),(1681,88859885128367218314510342),(1684,563003285440069692),(1687,32039855016569794759639046),(1689,495453140528414807),(1691,8389115933),(1692,468429893161099300),(1693,1548415),(1694,1067410293070250020),(1695,9445881522748867059900),(1699,5192923329947593756170463433367740),(1704,1116978477548609557),(1706,81917173448740),(1708,9445872510600199495868),(1714,851282595832676493),(1715,14026547294),(1717,116561924366501),(1718,8486511172590022500448),(1719,1324083581899038729),(1721,1062977067220328529),(1724,10773348927599706152964),(1728,9408852905719624155286),(1729,9445746397714998100125),(1730,1139534415213011140),(1731,68727664771117),(1736,544991085618315332),(1738,1022438075987951764),(1739,6510329933),(1741,110621398427152135985020977),(1744,2109623158496576760461501847879684),(1746,8412679160296561352741),(1748,1071984268623061157),(1749,32038674249289998237229062),(1750,1148557009912447198),(1751,1008926177124515936),(1752,262470492037476332790507159556),(1754,122060287959187),(1755,14905203422929881440260),(1757,116558701961237),(1760,68725584339012),(1764,140203236565190),(1766,163857),(1769,1148522370530853014),(1771,46732801130504),(1772,119688268305299409180672066),(1773,1010196854899879905402200621122),(1774,140203236565158),(1776,9335079443514820132892),(1778,138001461330070),(1779,46733808074805),(1780,69825901322327),(1781,1153061709118496958),(1782,1071984270166999238),(1783,136349106503689),(1784,454896551270432809),(1785,69827377856604),(1786,217710416355372),(1787,572024229798355023),(1790,14831853648),(1791,77379554490085665703985309),(1792,3020234781),(1793,17046528094),(1796,10773132750418941878293),(1797,3394583752918373408805),(1799,1842030525804879918),(1800,17614360203194986091019809019274780693),(1802,77380587539282838314983444),(1804,68723033800724),(1805,1062977070777933987),(1810,126457663250599),(1811,3837161484502868074504),(1812,32947139744644019507281964),(1815,262463237744567271133242507268),(1816,1639370194458026028),(1817,756690505009790997),(1820,118207835963539),(1822,1099008066954502340),(1827,89618654216292),(1832,1035947774888738918),(1835,57180980633668),(1839,981897982156013608),(1840,88859885128367218314510359),(1841,68726725247029),(1842,563000534983155748),(1845,1819512527668027438),(1848,37782953708079374922121269),(1850,1139538264443093156),(1851,468430992873914404),(1854,77078356129417375983075356),(1856,8389115963),(1857,1220695),(1858,5838905373),(1859,262470492037476332793527484460),(1862,125355600846953),(1863,980486293956976729561779175490),(1864,140204712976553),(1870,69827176136751),(1871,2576121063724932449364843182899244),(1872,8560320682276428357652),(1878,1144000075715485717),(1879,428359293447726618612752400430),(1880,1139533859148005463),(1881,9076843046387410395302),(1882,9150598491985956544632),(1884,1139548160047980764),(1885,116562259910788),(1887,9261310487120478986302),(1892,9408956494009484279928),(1901,2535563671855448907461402672087084),(1907,88255274419400942389723140),(1909,9445872507300859060397),(1911,468427692258238472),(1914,139103724937380),(1915,53332622761993),(1916,1824004582758588422),(1917,9335178536458236108963),(1919,9335174032859749687509),(1920,51133398310982),(1921,1148557009107083426),(1923,1148557007630540963),(1924,8412724196295184293984),(1925,9408947497255321641123),(1928,262473816140686350512724017158),(1929,140204712960188),(1931,1819524075560058921),(1932,126457864577158),(1933,9039904516195933970589),(1934,53332488618063),(1935,633901772789619452387183575076),(1937,9335047913926496157736),(1938,1139529467276009619),(1942,1819512527667970077),(1943,9335151509363181977757),(1944,1153058410180968664),(1945,990910679572848773),(1946,55531041890345),(1948,14905446626656480796713),(1949,9113448266767094440004),(1951,9335169515514951745656),(1952,1564732),(1953,1139532216055480348),(1954,8449581680390569492628),(1955,2515276312909971341079932716826660),(1957,125358352932996),(1959,32989308690452),(1961,3557138452),(1963,1031444175731146949),(1964,47833252274185),(1966,73752777004220180550156445),(1971,8523427195233286537380),(1972,9445881522746249461917),(1978,8389402701),(1981,136904567431381),(1982,140204443983974),(1988,712721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc21a88531921 0x3b423488010206 0x40c05f88528637 0x397c33280fb0f32) (w 0x11a420287130166 0x38c29b40b381da 0x3ec3cc885301ce 0x11a42838e5f01fa)) (q (w 0x41c1048a7c8aff 0x2cac69b8a3b16aa 0x32c33884370932 0x212c41b88450182) (w 0x11a420280bf193e 0x69466987c48d93 0x40c1f486c90fc6 0x397a0d2c46901da))) (q (q (w 0x15fc0d285350636 0x10dc31f855c834b 0x12e42818103017e 0x3b405981a50716) (w 0x2e4059c469080a 0x6964c7884a8173 0x21342348405193e 0x2e426f80b30f8e)) (q (w 0x37402d87988637 0x23b429b82dd01c6 0x19c43348c551096 0x2134234863f0c8e) (w 0x141c26f80b30f8e 0x1d6a29bc31b0172 0x40c59981e701de 0x1bc03289831116)))) (q (q (q (w 0x15765cc844306d2 0x1574199868708c5 0x272421988410626 0x14d418d80bf0a6e) (w 0x2e426f85070a06 0x101405987c7109a 0x323a058c0b108d2 0x33b40c540b38e12)) (q (w 0x17dc4218bdf0676 0x213438486f90bd6 0x8241a184df12da 0x138451d82f905ba) (w 0xa6c08b88370fc6 0x1ca205cc0b1107a 0x17c5108a3d0276 0x89c16280b3139e))) (q (q (w 0xb7405c80b1107a 0x273a0c5c2f905fe 0x30da18dc13b1442 0x27bc421833b1462) (w 0x5d440087090a02 0x2e4264831b155e 0x19c449c82ab12ee 0x20f414d818b0572)) (q (w 0x2c441e82c50162 0x270c19a897c8163 0x298449484fd05d6 0x20fa05cc6fb1902) (w 0x1c8a0c5c0b10512 0x112c0108107008a 0x365c24e837f01ea 0x20dc42284030a36))))) (q (q (q (q (w 0x62c058883f0536 0xb340b982728317 0xb160ba82728537 0x2c441f84eb0315) (w 0x1b045d1881a8317 0x1d5440582b91846 0x15c0b2431b8412 0x2d9406780c31086)) (q (w 0x18d434d8ce704c6 0x1d3c26f873b0636 0x213441b88451016 0xae417f820905ba) (w 0x2e9441f8813134a 0x2d0c5ce40578162 0xbfc254849d03d2 0xae44888c231d3a))) (q (q (w 0xbac525431b8d3a 0x12a41a1c37f0eaa 0x127441b869d0aee 0x30c2ad444b908a) (w 0x1e042258865019e 0x20dc36084a9093a 0x20fc34e8577108a 0xd0a225c0570162)) (q (w 0x1a742bb8837108a 0xd0e16080b1107e 0xd0a280c4e3078d 0x15c22585011eea) (w 0x15a1a1c0b1107e 0xd0c058883f16ba 0xc4c2938b3e80af 0x20f4058883f0ed6)))) (q (q (q (w 0x2f7c09c43438316 0x3f4197846701fe 0x2d92225c6870016 0x25dc2a382cd12a2) (w 0x112c1c78aff11f2 0x1ab4286810f15fa 0x20fc400838b070a 0x39433884050162)) (q (w 0x43e0c5883d0ed6 0x234304827f09f1 0x243c23382ff12a2 0x25dc09c82ab059a) (w 0xc9c01d8e8d1cbe 0x19c4202880111f2 0x1a1c07280b1107e 0xe160c5883d0ed6))) (q (q (w 0x112e0c585271079 0x20041c28c9108cd 0x20f43b58687080a 0x20fc22581390316) (w 0x1f041a243858162 0x41c103820d01e6 0xd6c3a087770eaa 0x28143c0837f1082)) (q (w 0x14747ab849d0266 0x137c287851b1b2e 0x112c5d28ba3070a 0x62c41e876b021e) (w 0x20fc36e884d00ae 0x24c42288370162 0x9f40b98a528267 0x2343cc890f12ee)))))) (q (q (q (q (q (w 0x119c1ec80fb01fa 0x143c1f685fd0272 0x134c2608e5f0896 0x19c420288010266) (w 0x62c41e868701ca 0x20fc36e884d00ae 0x4ce42288370162 0x4e60588dfd107d)) (q (w 0xf9409c810f0685 0x213402b81330f8a 0x20dc058883f0dba 0xeec5584057908a) (w 0x1b0434f851f0d1e 0x15c3f184e1095a 0x1ad4058883f106e 0x20dc42286dc80af))) (q (q (w 0x1b2c58c8f22821f 0x20f209cc84d0267 0x15c425818b0266 0x15c36e884c80af) (w 0x2c441f8837108a 0x2c649d885680af 0x15c424868d0fc6 0x274c49d87e28267)) (q (w 0x4ce09c8133073a 0x145428980fd1949 0x101433c8133197a 0x11ac38587cb0db6) (w 0x2bd20b9c0571092 0x290c0c5c26d0242 0x2f4c0b9883f16c6 0x1c2c4bc85b30f96)))) (q (q (q (w 0x212423584050cc6 0x4cc005801300ae 0x9f416a40138272 0x198c42686770f8e) (w 0x4c02e883f08d6 0x212a099c0571092 0x138424c81331222 0x20fc4008bdd0992)) (q (w 0x4c02b884900ba 0x4cc009884b1356 0xdac2c986768027 0xfd419d8a210d62) (w 0x198c388853307b6 0x4c41e801f1086 0x15c424846f0a2a 0x3d463e88568267))) (q (q (w 0x212409984c90fc6 0x4ce009883d00ae 0x36b45c885fd1e45 0x198c40086750dfe) (w 0x2124099883f0882 0x2c4424413980ae 0x2c609c884d00ae 0x52209cc67508e1)) (q (w 0x1354009883d169a 0x20fc22080b10fc6 0x1c2c02b88490266 0x2124099883f0882) (w 0xf4c31240b180ae 0x175c5a68f230792 0x212438580b10b66 0x4c41e814900ae))))) (q (q (q (q (w 0x1f8c1d48a208267 0x11bc42b8e85020e 0x142c2828e5f0a6a 0x4cc220883f01ea) (w 0x20f405880571092 0x2a8c42640b18026 0x212c009883d0162 0x110441f87110266)) (q (w 0x4e02b88490266 0x2d3202bc2ad1e9d 0x17441f40b18e16 0x34ec683405d8b92) (w 0x694087c10f107e 0x342c5e2884a8267 0x4c41d8133109a 0x19fc2848b9082e7))) (q (q (w 0x200422486670e06 0xba43a741a58026 0x8bc1158cd301a2 0x16ec3e28bab174a) (w 0x4c41d8837108a 0x13847198a0a8457 0x4c41d822b0fc6 0x69628481a51096)) (q (w 0x2132115c35b041d 0x5cc41f8133034a 0x34c2f88de68267 0x1a84424426d8572) (w 0x4cc41e82d58156 0x4c41d8173107e 0x5ce20c80fe8267 0x20ea1a1c5f71099)))) (q (q (q (w 0x5ce425801302e6 0x21321c2c4f10265 0x5ce0b983851a16 0x151453b89a703c1) (w 0x176c2ec8e5f0d06 0x15142c383471002 0x36a454b439d8d06 0x159401d8ebb01fe)) (q (w 0x1514009839d0ac6 0x34c4928860873b 0x199c136884a8753 0x4c41d839d0cde) (w 0x2aa21a1c343073b 0x20ec099834306fa 0xd0e1ce85eb0026 0x285a1becac31a0d))) (q (q (w 0x158c2b2831302aa 0xdf4425439d81a6 0x5ce0b9883f0686 0x3fa1a1c69b1d71) (w 0x1dd459b417382e6 0x5ce2d4817286fb 0x11b434b840b069d 0xd0c42543c98cf2)) (q (w 0x17bc1758aa90dbe 0x20fa1a1c1731086 0x1721a1c343070a 0xf841b2405d8162) (w 0x23a417c4385862a 0x102e06a85c287a7 0x35430f863b06a5 0xdb419f83f686a7))))))) (q (q (q (q (q (q (w 0x106c0e289ad07fe 0x37cc71885d30842 0x35bc1b541c58b36 0x29cc1e083bb0af6) (w 0x714257847b1db6 0x1d2c3a787ad0e86 0x166c15882bd0822 0x38a41e28096838b)) (q (w 0xb9c17b43f79772 0x3dc48884af07ee 0x212c34e81c50376 0x1744248343021e) (w 0x4c41d8837108a 0x5cc42181330a92 0x2cbc103878880bb 0x211427284d8821f))) (q (q (w 0x20ec42584a5106e 0x21242cd88c10026 0x210c099884b0882 0x342c009883b02e6) (w 0x4cc277805d109a 0x5cc0d2883e82e7 0x71a02ec05d109a 0x17441e81330156)) (q (w 0x20f2099c0131076 0x4cc424883b0d42 0xf2202ec01300ba 0x170a099c01f0716) (w 0x9ac3f14173856e 0x17424c80131076 0x696009883b1c66 0x212405588cb1079)))) (q (q (q (w 0x42402083fa838b 0x20ec4228e330206 0x12ec72f83b70026 0x12640d2884b0996) (w 0x5e413941a580ba 0x4c0e2883a838f 0x17426684bd1cbe 0x1a6c30486f2838b)) (q (w 0x243c48886c1109a 0x2172135c8010556 0xfc1fd434382ea 0x20ec42280bf01b6) (w 0x17bc55440db8026 0x119a1c5c5c70ea6 0xf26343840d01f6 0x1e6401f8ef907f5))) (q (q (w 0x1a746c3838b0792 0x25dc0bc8343109a 0x2004422868704d6 0x20f4283866f106e) (w 0x210c06d8b2b0156 0xedc47b8849038a 0x212c26684bd1cbe 0x1264009883b099e)) (q (w 0x334a1c5c05d0a56 0x1f143a1853f1cc2 0xd0c04d874b092a 0x1c9408f8b55041e) (w 0x5e450c879904a2 0xd241e8826b12ee 0xccc22a8351089a 0x14b429585290716))))) (q (q (q (q (w 0x141c3378801108a 0x2cac5ef80ab107a 0x21240e2884301b6 0x12f472f83b711ee) (w 0x20ec267884b099a 0x17424c81a50026 0x1a6c3048c848137 0xb3448886c1109a)) (q (w 0x5e44bb82ab121e 0x19bc4008db50f32 0x20ec02e849911ee 0xd24601411f8026) (w 0x141c06d809b023e 0xedc42480ab107a 0x23dc26684bd1cbe 0x12640d284cf1096))) (q (q (w 0x176009883b00ba 0x20f400986a11075 0x17602e85c900ba 0x26e27284ef09b1) (w 0x20ec02e8905107d 0x39c4694405d8026 0x47e25282b91cc6 0x3c420d2c0bf04e5)) (q (w 0x71617c82ff0412 0x20ec05f80d30829 0xdf2128c05d0026 0x35c12c426b8ec2) (w 0x25242618e5e81af 0x2c6432f8cc515c6 0x96640087050882 0x30ea1a1c8011989)))) (q (q (q (w 0x143436a8aeb0bbe 0xd0c4a48e5f0986 0x96442487011632 0x1d7c72b85188687) (w 0xaf401381630e6e 0x34a44788421108e 0xd0c42584a5023e 0x9644248e8d15ca)) (q (w 0x21041378837108a 0x47e009883b00ba 0xdfc013825f1825 0x17444238ae50842) (w 0x24445a38e8d0b9e 0x110425288491be6 0x9bc41b88451096 0x4c41d805d1082))) (q (q (w 0xdb4022871484b3 0x58c5b483850e6e 0xd0e01383ff167a 0x2d1c423899703de) (w 0x15621a4cae51342 0x2e6c59e873f1c12 0x30f436b43518946 0x311a1bec69b0c62)) (q (w 0x1e9437441ef83de 0xdf41e1875f06a2 0x2b9435a84990946 0xd4633581ef0556) (w 0x1ad41a883490841 0xd4670588468693 0x155459e86310785 0xf0c46c43858ab2)))))) (q (q (q (q (q (w 0x97c20f86330c6e 0xd241a884a3070a 0x7be57286b503de 0x1dd43188a41166d) (w 0x2cf43b08b8b0aa2 0x31c3d443498946 0xd942a883390baa 0xd241e183dd0c62)) (q (w 0x2c4459e40c78946 0x57c06389a1168e 0x20dc4228ad91072 0x1744208ae5087e) (w 0x265a063c0131076 0x26845a384210686 0xdf41e1433995ca 0x1ad419c84990692))) (q (q (w 0x9aa19cc66b15ca 0x128c135c3c31482 0x2e2c2a88b410c62 0x7b419c434395ca) (w 0x2e14318826a8673 0xce42aa8e77108e 0x7bc06382d10686 0x20dc4228e8d15ca)) (q (w 0x174420826f087e 0x96435a80131076 0x2122063c11f109a 0x9ae06381ef90ae) (w 0x4c19cc8d51075 0x210c385805d1082 0x4c137826b003e 0x212402e884104b2)))) (q (q (q (w 0x31e08f884d018e 0x20ec1d083511bcd 0x174420801304de 0x1dec0a18a84823f) (w 0x15440228b370c6e 0x2da41b2836d1716 0x10fc41d8837023e 0x174420801304de)) (q (w 0x9fc233411f86de 0x17ec28381438b22 0x282456386531cbe 0x258416883331a2a) (w 0x212c6c8870f099e 0x1a0c42488f116d2 0x9bc41d8801003e 0x20fc02e88410026))) (q (q (w 0x22d212cc395018e 0x212c06d884702aa 0x20ec3c785cf0742 0x174420801304de) (w 0x7bc1b780c7107e 0x36e08f82591086 0x210474685970f21 0x36e06d811f80ba)) (q (w 0x2104009826f0671 0x20fc388885700ba 0x3be46db41ef818e 0x39dc3ef87bd01a2) (w 0x414011843884b3 0x1cec747426b883e 0x9440b184391096 0x211412c826b01a2))))) (q (q (q (q (w 0x36c063883f106e 0x39dc0f68541181e 0x9bc3c7883b023e 0x21040f788490026) (w 0x10e420f40d180ba 0x211406880d301ae 0x4c137883b106e 0x174420854101b6)) (q (w 0xd145ab40d1823e 0x1dd45fb80010046 0xff41bf87610e7e 0x2d5a0f7c6371a72) (w 0x58a128c36d0772 0x9440118259903a 0x34e42a881ed03de 0x20ec41b88450c6e))) (q (q (w 0x2104009826f087e 0x7c42480db00ba 0x8e08f80d11086 0x9bc41b881d17ed) (w 0x1744208a85004e 0x7be009883b023e 0x7bc318848304b1 0x22d44258027106e)) (q (w 0x2fc063883f02aa 0x1744208023150a 0x120a0f7c0131076 0x1cfc5fb81630c62) (w 0x37040f7825106fe 0x55401388b51096 0x20fc1378837108a 0x2a1405f80db018e)))) (q (q (q (w 0x212402e88410046 0x47c0688843003e 0x334a0b1c0131076 0x12843bb83450092) (w 0xb4436a41ef9bb2 0x25417f42598e1e 0x2540f78b56812b 0x1ddc3c58b3707ce)) (q (w 0x2566e08dd90ec2 0x1be42c882831b01 0x142438485f711fa 0x1a0c1998293109a) (w 0x1f144cc884c83df 0x7bc6c883df0586 0x9644258b87012a 0x15542ac853f0b9a))) (q (q (w 0x8c20d849902c6 0x10fc41d8837108a 0x174420801304de 0x212406d80c7107e) (w 0x47c0688843003e 0x1adc12e8afa8047 0x20e456c8a0d0a96 0x9bc41d82b916ee)) (q (w 0x47c02e88410026 0x133c4cf40958046 0x8c04a884b0e1e 0x2104009826f1076) (w 0x47c063883f00ba 0x25635d84208047 0x20f400982d51075 0x3a3450d40c78046)))))))) (q (q (q (q (q (q (q (w 0x31c41f84411092 0x4c02e80230892 0x2a8406687bc8047 0x210441b826f023e) (w 0x1f8c009883b00ba 0x169c03340138046 0x17626589468047 0x19e438801f1ca1)) (q (w 0x351a063c50310e1 0x2792068c669098e 0xa1c00940db9a22 0x58e24c89d4823f) (w 0x7be4058ba317f1 0x1294501426b8952 0x22740d888ac84df 0x16cc3858c748363))) (q (q (w 0x1fd4058427f8bae 0x2234069848f150e 0xa2c33d88571dfe 0x34415585828507) (w 0x13d423784c710ae 0xa0c2c985b31142 0xa0e385828b0026 0x1fb440a8cc5154d)) (q (w 0x16cc3488073148a 0x2a9a149c283113e 0x1fb426a8293123e 0x684039848f148a) (w 0x16cc141889f0d22 0xa4c1558f1e8527 0x1cc52287ed09aa 0x1a442a0848f1b4a)))) (q (q (q (w 0x228c2c985b31142 0xa0c44f870b003e 0x34f456642838342 0x15042a4870b09ea) (w 0x56c00f88a30b32 0xa4e15582b70fda 0x9fc58f8aed148d 0x1c2c32f801f1e26)) (q (w 0x9fc14988a084ff 0xa4e0d082830556 0x9fc6d282c384ce 0x85a16ac1a10506) (w 0x3c7c16a80d31642 0x22846d285410b32 0xa0c00f88a304fe 0x36a13fc70b0342))) (q (q (w 0x331445680db982e 0x13542cf89e11b4a 0x34c0618217111a 0x228c40a886b114a) (w 0x85e13f81a1003e 0x170c446427f8586 0x2c42b38499084e 0x9fc0aa8da50bae)) (q (w 0x197c7988293042e 0x215c14181a10e16 0x85e14580128163 0x15bc32740b18162) (w 0xedc30084df0be6 0x1edc4bf86e10dbe 0x1d542ee869b0d52 0x8a456384f30da6))))) (q (q (q (q (w 0xaac15782bb044e 0x222c17389831276 0x131c40a88a5115a 0x1fb41fa870f0cd2) (w 0x1c3c1b98aa684ff 0x17ac36f42838556 0xb9c4c282938c56 0x2a0c292869b07d2)) (q (w 0x175c45682831a0e 0x1a62141c70f06e6 0x164c2ca862d0bf2 0x16c427a80128577) (w 0x261420985f90c5a 0xb0e141870f07d2 0xfa44c282bb0965 0x22a416186990e1e))) (q (q (w 0xb5614188a10162 0x1a8c2a0886b0415 0x1ad416a82930c66 0x261415d82e7076e) (w 0xb0c34c870f07d2 0xa0c45080b11152 0x5be0b780128417 0x1e743d085a30011)) (q (w 0xb0e275888e8577 0x18aa16ac5b70025 0x32d461d43398bb6 0x14340f98daf0dda) (w 0x180c2fb801f116e 0xae414341f38b62 0xd0e20482dd05f2 0x22e440185f703e6)))) (q (q (q (w 0x17dc1a141f39d22 0x28c44018e911172 0x253c19981f3113e 0x30ea0f9c5f70b62) (w 0xa141bd86ed1372 0x19f44e1889f08b6 0x151478486590026 0x137c0f9801f116e)) (q (w 0xd0e2fb894d0666 0xd2637a894114b1 0xaac13980e5111d 0x1fbc0aa81eb136a) (w 0x6a417e82ff1352 0xdb643788b31476 0x36540ad80e5027d 0xeac1d78553013e))) (q (q (w 0x18a444785cd0402 0x1f443a783f31636 0x89c1188229045a 0x1c0445c8ba506da) (w 0x143402a8daf0692 0x17dc43788b30c06 0x196432880130cfa 0x22bc0f98f090a7e)) (q (w 0x61400f88b70a8a 0x2e9471740558686 0x3d41b680211216 0x227c4a988b90806) (w 0x137c1a1818500aa 0x1964009886f1166 0x151445781f31e12 0x36a202ac01f116e)))))) (q (q (q (q (q (w 0x9ec139894d071a 0x1d3c58d888f01ca 0xac43f782fd0452 0x22e415582b9057e) (w 0x78c16e870105f2 0x15464284091516 0x194432c85451e12 0x17dc43788191166)) (q (w 0x7c45b81f30026 0x105c1a8885080ab 0x7ce41883190fee 0x2dfa100c5dd1b5d) (w 0xa0c450427b878a 0x82443643438b42 0xbfc02082f90ffe 0x32c15b81090206))) (q (q (w 0x12141d7897e86a3 0x1f405b811286db 0x2d1203ec1d3059a 0x23b42f785ed1a36) (w 0x96205bc69d0dbe 0x6c2089c4cf0bbe 0x2ec20e9c96d022e 0x24ac56d84850bba)) (q (w 0x30ec57187011246 0x45c0e98681127a 0xdb212ccb3b0cd6 0x1c04491892b15b6) (w 0x19ac3408c3b15c6 0x82c44643739676 0x254c4568bc10a4a 0x2a3413f888c86f7)))) (q (q (q (w 0x1b844bf84df0416 0xdec369869b0d52 0x254c4c182310f9e 0x19ac2ee85d70d22) (w 0x82e45682e70026 0x1b5424c89f106f5 0x254a105c8ad0416 0x22b4105870f0dba)) (q (w 0x24f41b9420b90d6 0x9640e4820b04ff 0x30ec3808aa48417 0x74c55342598d02) (w 0xaac16782c904b2 0xa620e9cb3b0416 0x724105c9e70192 0x1ff444482ab087e))) (q (q (w 0x74c009888b05a2 0x2bc21b9c2ab050e 0x229c10e82c908b2 0x1c045ac8a3904b2) (w 0xdcc58c86a71876 0x74c343866b059e 0x1a44100421d850e 0x3c4c49588a70a1a)) (q (w 0x2c6461d870116b2 0x80621f866b127a 0xa8c05f803712ed 0x2dac684425993ce) (w 0x41c05f80ed12ee 0x934167c07313ce 0x1a4478483738026 0x4c0e9843f0cd6))))) (q (q (q (q (w 0x3b40c28d0886f7 0x9346b682ce86fb 0x962167c0ff0026 0xb3c0098c950dba) (w 0x10fc0e4866b06f6 0x87400981d30402 0x12ec68a4259850e 0x265423341ff83fe)) (q (w 0x195c5928507068e 0x14b405142cf8026 0x18740cd88dd011e 0x17e46f682810b22) (w 0x2c00883e90a0e 0x53452d817f005e 0x177c07f870f0d0e 0x27cc2c8402f8bba))) (q (q (w 0xd1c28385f9005e 0x7fc4bb817f0022 0x93433586870e1e 0x2e842ee85df01fe) (w 0x7fc00985dd059e 0x74c343821d0e1e 0xbe126866b050e 0x141c2fc83470285)) (q (w 0x211c49f408f8d0e 0x25dc0aa808f1812 0x194c2d389e7017e 0x1b4424c84cb0ca2) (w 0x4c07f802f0daa 0x87438781ff16c6 0x19ac14381d30d0e 0x2f7c1b9402f849a)))) (q (q (q (w 0x74c10e802f0cd6 0x1c3c02e402f850e 0x50e07081c680bb 0xe4a0cdc5b5124d) (w 0x6ea0e3c5030a0e 0x386c2e681d38fca 0x19ba0ffc30b065a 0xc942c087a104da)) (q (w 0x7fe18587a703fe 0x119c10ec0d313ed 0xd3c3d086450cde 0xc2c1c083250b02) (w 0x2ca140c5090cfe 0x19b47858f5702a6 0xc2c33f8281065a 0x1e8a140c5c91106))) (q (q (w 0x2bfc1888a1503fe 0x53c6ee828083ff 0x9b43d042818616 0x7fe14081fe850f) (w 0xbc4199868706e9 0x4c1898325038e 0x220c18581ff0b6a 0x28cc1bf41c78b92)) (q (w 0xa064b88dc10942 0x373420f83fd0ef1 0xcfc140882f0f0a 0xe540b483690772) (w 0x1cc0e387a1065a 0x16d42d480130f72 0xc043c981ff0b26 0x71e28a830b0626))))))) (q (q (q (q (q (q (w 0x222a0ffc70919b5 0x7fc3d3830b0fca 0xcc4234832f098a 0x10a2140c1c71e96) (w 0x1c3c06888230316 0xcbc2348281105e 0x34618581c70662 0x5240c5c28b1055)) (q (w 0x281c00941c7822e 0xc043c980b88503 0xc940e387a3072a 0x2e618580d10f66) (w 0x71e14582811ef9 0x71c44181530b71 0x20cc0a781510626 0x3443d9830b0172))) (q (q (w 0x1ee419d82f08173 0x16d42d488830026 0xcba0e3c3130b66 0xb3e7bd82818172) (w 0x1f940e38c331c35 0x71e1858b0d0f46 0x1ecc0e382cf1055 0x71e140830b01a2)) (q (w 0x1c242d986751241 0xe4c3408f0a859f 0xb3c44181530166 0xa0433681c71066) (w 0xcb205cc30b0172 0x20ac2d986610b02 0x1ecc05c87a10156 0x2e4198830b01a2)))) (q (q (q (w 0x34650088568173 0x1c7a0a9c99b0d21 0x2cf43d284e31732 0xe8428f41c78baa) (w 0x1b0c5d381c70736 0x7b42a083010f26 0xc4c3dc878f1cee 0xcc478387a70f3a)) (q (w 0x20bc05c87bb0f66 0x2cbc4be42818616 0xb9c17e86df12ae 0xcbc34d83c3072a) (w 0xa042b786831df6 0x1e9c18983010f26 0x1eec3d983311e0e 0xc1c185882f0172))) (q (q (w 0x330c1b442818616 0xccc3e182f10026 0xc4c188858d167e 0x1eec185814f15fe) (w 0x2ec34842cf8172 0x1a0c16785b10026 0xa043ce87b30626 0xc2c18380b90f76)) (q (w 0xcb607b83c68177 0xbfc11987590ec2 0xc043c986c30fca 0x39dc0f683310616) (w 0x15046078b7d0b9e 0x1e743dc8313167e 0x1ee40a980b90f76 0xc4c14083070176))))) (q (q (q (q (w 0x1e7405c87bb0616 0xa2c0a980128177 0x1e7405c87bb0626 0x2ec415801f0f72) (w 0x166410b40bb8616 0x15dc28086ea82a7 0xa12140c69d09d2 0x273416e80ed1e76)) (q (w 0x6840a7815110ea 0xc4c0d081490f46 0xdce05d83310616 0x13ac640802118c1) (w 0x3b46e9437b81ea 0x88a1c2c14f02a2 0x16c43dc8541181e 0x514083805f0382))) (q (q (w 0x173c1408833070a 0xb7411381e90412 0x1f9443a82ff16ee 0xc043c981170f46) (w 0xc2c0a78aff0626 0x2e43dd83310f3a 0x5161b980130176 0x5144158373042d)) (q (w 0x165c3dc41458616 0xa062c9879d151e 0x1e7400f81530f71 0x23cc0094153828a) (w 0x54c4418ab30b46 0x2ec0a285930502 0x2e43dd830b0f3a 0x28540e987a28177)))) (q (q (q (w 0x386c2e6831115fe 0x5162c980bb0616 0x19ba0a9c59f042d 0x15940e9c42101a6) (w 0x1e842528df30b9a 0x2e43dd8313028a 0x2ec2c98a150f46 0x24720a2c31115fe)) (q (w 0xc2c0a280bb0a92 0x34606887a08503 0x391c14081531055 0x2ec2a4830b028a) (w 0x26ec50387b2828b 0x1e4c4b788330e0a 0x1ee42a483130602 0x16cc50a87a3003e))) (q (q (w 0x2ec1858aff0622 0x34442b828b0026 0xc442d98a150f46 0x2ec05c87bb15fe) (w 0x54e15581a481a3 0x6962528d290842 0x12940d280d30841 0x1e144f341a582a2)) (q (w 0x20bc5f780130503 0xc2c05d8aff0622 0x74c0d243738f42 0xc4c3d08373094a) (w 0x2ec05c87bb15fe 0x1a1416741d38616 0x220c05d81450b52 0x1f9418542cf81a2)))))) (q (q (q (q (q (w 0x2d9c083437383a6 0xdfc3c0872307ae 0x1b1460784a9093a 0x33c1b986bf0c62) (w 0xb3c3dc85cd0186 0xc4c05c87bb028a 0x47a1b9c7930602 0x303c3be82ff16da)) (q (w 0x1afc254849d0c62 0x9cc15586c50ec6 0x19b40a885cd06e6 0x74c16787b9017e) (w 0x2e43dd80bb028a 0xc041898aff0616 0x1a1c67e43738f26 0x27340768875070b))) (q (q (w 0xc2c0e9814f02a2 0x4c50387b30026 0x1ee41b98e1b0b6a 0x2ec0e98313059e) (w 0x284c0e041518616 0x279c00985b50482 0x2cfc3e1814f15fe 0xc4c0a280bb0616)) (q (w 0x2ee0a880b90f76 0x2cec78386dd0f4d 0xc043c980bb105e 0x2e43dd830b03a6) (w 0x2e5a05cc0d11106 0x1cc52287e11742 0x1eec34886690826 0x2e454c843f1b0a)))) (q (q (q (w 0x5243d940bb8026 0x2ee05d80b91532 0x4c05d82810f41 0x173414940bb8f46) (w 0x1f0c2a883f50482 0x2a146e686330c6e 0xb9c3d087850632 0x1e9c1838d850e1e)) (q (w 0x2e454c879d1226 0x51641089fa81a3 0x1eea0a8c085038d 0x1e9c3c980d10dba) (w 0x1e8c18080bb1226 0x62a068c0bb0316 0x1e8c05d80d11676 0x34634880128177))) (q (q (w 0x1e8c08b885710e1 0x2ec1c4838f0706 0x52656981488317 0x28421984d501d1) (w 0xa2c0a440a18cd2 0xc4408b88710316 0xe0c1c783890172 0x3420a4c7a30176)) (q (w 0x11ac2d985b70142 0x2d42050c70b1376 0x47a068c30f061a 0x248c3d3418b93ce) (w 0x3b408383d717d6 0xf8428d84df01a2 0x1eec18087930a3e 0x111400e80c11b0a))))) (q (q (q (q (w 0x10ec24c81490f66 0x1e8c334818b017e 0x34605c80bb061e 0x3c4c06180db0f4d) (w 0x2c1c2c989e70f72 0x2ab40098e3d02aa 0x1e4c0cd85d70ad6 0x36e05c83010622)) (q (w 0x2fc0658f430875 0xd7c28e418b8cd2 0x544735878f17d2 0x15043618ba70722) (w 0x21e472841518b42 0x3d0c57187a702a2 0x1040e282ab056e 0x279c08481030026))) (q (q (w 0xc443c980db0f3a 0xe0c1c7830d0602 0x1eec05088830cd2 0x62c0a487b31b0a) (w 0x2ec187838901a2 0xa8a050c0b90f46 0x2843d087930602 0x4c0cd879c81a3)) (q (w 0x2e418885a70b42 0xc3410e8d8081b7 0xe0c1c78bb1061e 0x2843d080bb0712) (w 0x5263d180d10f76 0x1e740a8c319133d 0x24ec00e84cf1c2a 0x1e9c38780b901a6)))) (q (q (q (w 0x1e8406887bb0292 0x3463d180db0142 0x3444388f35042d 0x2ec1c48383071e) (w 0x2b4a06dc0a10f42 0x36c3ce41498336 0xc4406888710292 0xe0c3d1838f0172)) (q (w 0x215c068c0bb0712 0x34413e802e81b7 0xd74245402f8f46 0x66e1ae86108293) (w 0x1af205dc0190175 0x1a6458941c58a12 0x74e00f8c9a838f 0xe2057c0e3015d))) (q (q (w 0x19fc42d40398ce2 0x4e632f8138843b 0x1862140c5a516a5 0x103419e428b8cce) (w 0xb4e1698bbc859f 0x1b1a183c70910b9 0x1a045e7430b801e 0xdce2de8e28867b)) (q (w 0x124a1c5c0b91595 0x18fc125438d8c8e 0xe4e33f85e68497 0x43a1d7c4c709b9) (w 0x1654686410f841a 0xf1634586948787 0x2e7a134c66b04d1 0x168412843c98e02))))))))) (q (q (q (q (q (q (q (q (w 0xf46477835c84a3 0x4a1efc54117fd 0x16d4009423d847a 0xfee2d6801287ef) (w 0x4a1fec5b10025 0x8dc00942418482 0x1d603a8012846f 0x4a0dfc1bf0025)) (q (w 0x63c00941b98372 0x6460c88012831f 0x4a0cac1950025 0x5c4009416d82da) (w 0x64e0c9801282e3 0x67a009c1c10025 0x6840bf419f8342 0x5ee0d0817a82ff))) (q (q (w 0x90a0c0c1a10301 0x68403b41c18342 0x6860d0828c80ef 0x1eea121c5bf0bd1) (w 0x1e4c23386dd005e 0x2ec4343830d0602 0xe0c0508389071e 0xc3c1888b0f0f4e)) (q (w 0x36c44187a30176 0x197434d898701a2 0xe241c78bb10d0e 0x19ac12683830142) (w 0xc3c1888b0f0f4e 0xbe3d180d10176 0x3604050c98f0f4d 0xc340178bc50f76)))) (q (q (q (w 0x265423384df061e 0xfdc3d0830f061a 0x146c6d740d18d0e 0x2e5c54e84df0932) (w 0x279c07680bf08ce 0xc3c18680b9020e 0x19b41c4838f0706 0x3441fb80730d0e)) (q (w 0x36e688829881a3 0x11a407480eb0865 0x2b82075c66d153a 0x5bc2b4428d893a) (w 0x26c28d43ff8cde 0x37243dc851f07c2 0xc043c989f10f4e 0x1036017838b061a))) (q (q (w 0x12bc59c80ff0f71 0xac415e88970f42 0xb9c6f981bb11ce 0x10343dd83070f4e) (w 0xe0c01786b50602 0x17340e58389071e 0xc4405c866f0ac6 0x7ec0bd41cb81a2)) (q (w 0x19844f1856903f7 0x15a40fd8562881b 0x1e84136802e83f7 0x3440e581fb0cda) (w 0x16320e5c3110172 0x1ee420ac683032a 0x1a1c1ba8286882f 0x2e406883ff061a))))) (q (q (q (q (w 0x1eec26f802f0622 0xbc1738a4b11da 0x3bc1eb42878396 0x10ec05f81090206) (w 0x365c24c849d0f02 0x11dc3368ba30a36 0x1e8220dc5150d12 0x220c23584219402)) (q (w 0x2e418087930836 0x3d143d0441b805e 0x3b408188eb017e 0x19fc187841b08c6) (w 0x2e406883ff061a 0x2ea4611441b8622 0x176c61d8c370c1e 0x1e8426f84870b9a))) (q (q (w 0x1e9c012867f0836 0xe3c0178793050e 0x2e406883ff0712 0x23ac3d040258622) (w 0xc3423381d301da 0x74e33c8389061e 0x74c26f841b0a25 0xe241c780251106)) (q (w 0x2e406883ff0a2a 0x105a012c1cb0622 0xc4401285a70b36 0x105220bc0d1061a) (w 0x5b468144158622 0x166c14387a7060e 0xc3405c84150f72 0x169c0e5428781a2)))) (q (q (q (w 0x72e20b87bb050e 0x74c2898bf30841 0xbc012859f07fe 0xe3c2e48daf00ce) (w 0x220c18883830712 0x960e580b901a2 0x19e1fb866d0ad1 0x8247328d1904d5)) (q (w 0x60c0f182f905fe 0xbc15c87930602 0x126473240d182aa 0x9433684750866) (w 0xc3c0aa80b901a2 0x53401782b90f76 0x39944c8826681a3 0x126431a8a4c8307))) (q (q (w 0x15ac2e686c50d7e 0x60e336818302aa 0x1e9a0e5c3f707fd 0x38620e9cdc91be6) (w 0x9ae069802f02b6 0x1e740d085b30819 0x9ae18880b904d6 0xfdc05c80d31d41)) (q (w 0x1e72143c02f04d6 0xc342c343838b42 0x1e9c18885f7151e 0x27ec04a8b4e8713) (w 0x379a1c7c0d30632 0x34c1d4854f012a 0x25418c8550812b 0x1e7401783830a9a)))))) (q (q (q (q (q (w 0x9ac10b4095850e 0x85a04ac0951106 0x2e45e380bf13ce 0x318a135c0950f42) (w 0xa043ea8d19008e 0xa06039815b1492 0x16a40d5898d0f71 0x7ec16082b304be)) (q (w 0xa043ce866d0306 0x1cc4f389cd0186 0xc4405c87930602 0x1e842d38d11080a) (w 0x9ac441802f012a 0xb061fe8388850f 0x14bc06184a91b61 0xf7c5d381611e22))) (q (q (w 0xcb416087b90a82 0xe0c17f82f90412 0x19fc06880670f3a 0xae4143831b0f4e) (w 0x2e43c983010a2a 0x2543d0802f0622 0x2ada033c26b1106 0x1c2448683931eba)) (q (w 0x1e9a068c469080a 0x2e40c180d11116 0x19c3dd84050622 0xbc15c80950f42) (w 0x14c444582c081a3 0x1a0c38980eb0f3a 0x2e401782b901a2 0x19c3dd8469080a)))) (q (q (q (w 0x752033c0950f42 0x7421a80cb0932 0x34605c802f01d2 0x3442648e830869) (w 0x34603387b30172 0x3a60338a290f65 0x18dc19a875d18c1 0x25a426f84471386)) (q (w 0x3d46408cd30f86 0x1ecc01787930602 0x3ae3ce85a100ce 0x5340a78f670f71) (w 0x60c1fc830f11ca 0xbc15c83110172 0x137c07580670f66 0x7406784010a72))) (q (q (w 0x11bc44180e90196 0x1f0a075c0d100ce 0x34620b0c13b1f12 0x1842d081df16b6) (w 0x1bc11789030f3a 0xfd420387c30306 0xc041ed83e907de 0x33c18880b90f26)) (q (w 0xbc15c80e90186 0x19c3d9846f1106 0x2dc24b406181a2 0x24440dd83a10b8e) (w 0xfdc2b140b78572 0x7a43ce82970cda 0x3e405b848303da 0x24440dd85cd0742))))) (q (q (q (q (w 0x3ac38487a70d3a 0x7415c816100c2 0x1e4c18080e90196 0x104c01783110172) (w 0x34423788830a2a 0x72030c0670f66 0x1ecc03084c91d0a 0xa9c3d9401d80ce)) (q (w 0x18600e87bb00ce 0x12a405bcba306f5 0xbc3c9830100c2 0x743dd80670f66) (w 0x18633e82c0803b 0x7600e80950f41 0x19e00e88571105 0xbc26f85090141))) (q (q (w 0x279c0a982f8812b 0x53c684811f05ba 0x119c322830f029a 0x741268687012a) (w 0x47c40682f08143 0xc343d08b570f3a 0x254050871d0666 0x1a1c084810701da)) (q (w 0x256033801d005e 0x47a050cb2f0ead 0x25403980d1803a 0xeec07b852e812b) (w 0x1a4408f40e98a3e 0x1e8421f87e5004a 0x7401780950f76 0x1e9c57e869b0d82)))) (q (q (q (w 0xbc1c5831113e2 0x1e84202801d0ce2 0x9ba075c0950f76 0x6942b585cd101a) (w 0x1a443378025029a 0x7418880b9023e 0x2543dd802f087e 0xc340e9402581d6)) (q (w 0x16740a685cd0f72 0x19bc0e585690ac6 0x164c00e83110172 0x2ac3dd84a50012) (w 0xbc01287b300ce 0x18603087a6805f 0xaec2ca87b907a2 0x2ac3dd802f0f3a))) (q (q (w 0x1ecc03384130012 0x273c3d9402f804a 0x2e60688073004a 0x3460ca83fd0025) (w 0x5f459440eb8482 0x67461640f7958a 0x5b400940f98326 0x25b4455414d847a)) (q (w 0x3dc6ee834b11c6 0x3e607c8ac51652 0x9431a8d551c71 0x4c0aa81710dbe) (w 0xb7415082fd044e 0x377447180ff050a 0x78412985890bd6 0x1a142a28eb3029a))))))) (q (q (q (q (q (q (w 0x26140094025905e 0x238c0128b5f02e2 0x17c4ec40139bba 0x1b8c26f871c804b) (w 0x42445c8b151136 0xb9c46b88850dba 0x26fc009805f004a 0x238c2c485eb079e)) (q (w 0x1a1407f8ddd0a8a 0x2b1459480f70b4e 0x1f7c0218dd68027 0x36ac1568f10804b) (w 0x1dfc48c8211004a 0x26439b402596c2 0x1fa41318ee703d6 0x92477340438c72))) (q (q (w 0x348a04cc7390e32 0x9404c87430086 0x424035806511ea 0x9658a88d7110a) (w 0x9ca021c4ff0475 0x21fc1a840998ce2 0x4a07bc0cb056e 0x3e60ca801381f2)) (q (w 0x53644288d701ed 0x195432080e10535 0x8f411b81e081c3 0xf601e88a8829f) (w 0x3da2063c507018d 0x38c21d41538e02 0xe9a0b0c405064e 0x13404f417d88da)))) (q (q (q (w 0x45c0e3404d8146 0x59204fc43f103e 0x91c68c8263004e 0x28e39c874b0566) (w 0x11602280490209 0x22ba05ec10d0179 0x25ac6d7410d9302 0x6766208c548307)) (q (w 0x28920b8c1711395 0x32a466041a58656 0x1f2c202867901fa 0x38c03341c78e16) (w 0x6720e9c68d1e4a 0x14462a419d880a 0xacc7a7404f809e 0x77e0ca858880a3))) (q (q (w 0x167445780ff1161 0xe841b941e98b46 0x8be31886be83db 0xe00180c310d9) (w 0x57e2e8815f0aa5 0x60a11dc59b1161 0x60e5328b910a1a 0x22e449e8c3b04b1)) (q (w 0xb241d28a6884b3 0x1a9c2ee8d3f0d9e 0x384457c426b8cd6 0x22bc05a8df10f82) (w 0xadc45888b310de 0xd4c25f888e816b 0x39f40f180b51a16 0x2bac54585eb186e))))) (q (q (q (q (w 0x254c40c850d1696 0xd4c45740b58d4e 0x223c06a89ed02b6 0x2c6405a8daf12d6) (w 0x54c3f740d592a6 0x96405a8daf01aa 0x22e44a98b191032 0x2d2c73e8aea816b)) (q (w 0x20640a98daf0a1a 0x22e44a987ef1632 0x2064334818281ab 0x2a820c1c67f1632) (w 0x223c45780d50632 0x35645c89530306 0xf243f785ff0595 0x175c789835307ee))) (q (q (w 0x2d433f881901aa 0x22e44a98183111e 0x3c00a80ba81ab 0x270423b845e8177) (w 0x303c62f4183869e 0x9662a089fb1cee 0x9be2fe83cb0c59 0x6461fe81911d65)) (q (w 0x4400b801b0129 0x35aa04ac4cb0976 0x53c2b18a150aae 0x24bc61a829f0ca2) (w 0x199c2eb86b50176 0x14fc618428787ee 0xff42fd8191046e 0x3bac0e0862a8537)))) (q (q (q (w 0x30fc61b41c18c16 0x18ac67a814e853f 0xec0bd42b38c4a 0x176c11e862e8577) (w 0x21a420542c187ee 0xd5467c42cb8ff6 0xca2180c67f0a12 0x7d410a430d88d2)) (q (w 0xc020fac5f70912 0x11a41ba86f9079e 0x33d210ac509080a 0xfa42fe862d0672) (w 0xc4647e8d80861f 0xc6e25c85050a71 0x6c00b80110171 0x18aa00dc3e90023))) (q (q (w 0x72193c3ef0bc2 0x7600c800f002a 0x29ec40284290021 0x176c51f432988d2) (w 0x3ab44f3433582da 0x17940b685648673 0xa8c44943518cce 0x18e4773435390ee)) (q (w 0xe0e44282a286f7 0x194c66b8c2508b9 0xe2633f86f70df2 0x146a12ccae504b1) (w 0x1cec3d440e981d2 0xfdc1a0438b82ca 0xc6412c43418e02 0x72463882a284b3)))))) (q (q (q (q (q (w 0x9ac00843938012 0x19fc58c821d0743 0x2ee35a80bb0e02 0xd040e8825912b5) (w 0xe4c05d88a310d6 0x2434484770d6a 0x72404d835284b3 0x129428d88c10012)) (q (w 0x240e4838318f6 0x137c555409b84b2 0x240416082ef145a 0x2c6400885e3074a) (w 0x1a9c3808d0b1e26 0x1b6c49b8b010b26 0x228a12cc21d0cfe 0x2ca41ae82590b36))) (q (q (w 0x47c58085930832 0x26e34484770136 0x219c49982a501d1 0x88c7808c6a81d3) (w 0xa240a385410722 0x166c19d86db0682 0x3dc0a987ea828f 0x204458c80bb0022)) (q (w 0x2ee10e8867112a 0x137c0768bb71ddd 0x9666148cd300de 0x1d643b085cb0145) (w 0x204c19682090466 0x47c15c89a5138e 0x2ec44d8f7504b2 0x1a2423b8867112a)))) (q (q (q (w 0x2ee04d88930b36 0x76c297851718a1 0x1e0412184110ede 0x3dd4636822306fe) (w 0x51c144889b041e 0x2ec446833b19da 0x225443388930b36 0x80a04dc6db0136)) (q (w 0xf7478e40bb85ae 0x22e438080d4828f 0x22bc1fb826c81ab 0x22c408f80d5071e) (w 0x71204dc09b111e 0x1a9c38189630bc6 0x107c1fc8d8083b7 0x424081835701da))) (q (q (w 0x76c0128b150666 0x5120edc0ab0cfe 0x231419f833701ae 0x1fea012c025162a) (w 0x6f43f940d7829a 0x80e7a088a6828b 0x375a111c8250021 0x1cdc38a806516ce)) (q (w 0x99c31c824902ca 0x25740698b4f04c6 0x7418381e318e2 0x96616e82f48493) (w 0x233c0de88a70fe6 0x2eb404a42498492 0xa262ee801084db 0xa1a124c2490135))))) (q (q (q (q (w 0x1c245808b2904da 0x924136c67f0136 0xa0c5a7895a8493 0x26c055824910aa) (w 0x177c04a86d48493 0x9216bc7091632 0xb5c467886903b6 0x26c05581c9060e)) (q (w 0x9b412482ab003a 0x7841508958804b 0x17416b85ff0022 0x76e4538bdb1632) (w 0x30da136c4cd0021 0x103c02e85df038a 0x924155802510aa 0x7404d80ab0e12))) (q (q (w 0x1ae41c58b88803b 0x34c5a7897b04ce 0x10ba012c2b912ba 0xae40698025044a) (w 0x33da00ec11f003a 0x5bc591801107d2 0xb5a012c70907ee 0x204418382030556)) (q (w 0x17ac48a8b8882df 0x1bdc37c87a50d36 0xbe410482dd077e 0x47c15c8ba5138e) (w 0xc1c0f1816f1136 0x166c44a88110e12 0x26c284801d1126 0x13ec121409b8cfe)))) (q (q (q (w 0x270c6408a63041e 0x33b419d859b01ea 0x224c04d888d02df 0x7636d801d10ce) (w 0x4428684c3053d 0x1c0458c8153198a 0x80e58c80948137 0x83e0288373085d)) (q (w 0xdcc39d816514dd 0x33c4098ba51bea 0x1d6411983e3041e 0xbfc17c82090146) (w 0x14a051c2b91026 0x14e62782a70732 0x223c44688951126 0x3c00a802e82cb))) (q (q (w 0x12a4297402f8032 0x3a6074889a841f 0x2042112c50d0021 0xa2c685402f805e) (w 0x740ca8ddc8467 0x3c0c1e4892a8487 0x9262fb867d0e02 0x162432180550706)) (q (w 0x17dc33e81c9032a 0x77a14fc43f07fa 0x1ad4500867300aa 0xbc3448243053e) (w 0x741fe85f70cfa 0xdb4517829c80ab 0x904316862707da 0x168414d8c290f9e)))))))) (q (q (q (q (q (w 0x8cc26f88a10632 0x227c38085431312 0x17dc33e835d10aa 0x77e500801d07fa) (w 0x2412185a1115d 0x15602a81df113e 0x115c0efc3ef0021 0x1424545865103ea)) (q (w 0xc9a0facc1b0e12 0x1bcc19e81c5047a 0x19f40ca85890ca2 0x8ce38483fd0bee) (w 0xbc00e80550156 0x9ac5a5801080ab 0x47a121cb190e02 0x2eb41d0405580aa))) (q (q (w 0xcb4743429f8e12 0x3dd44d28ba51746 0xb5e15c82a19026 0x162432182491136) (w 0x225433e802f032a 0xff42fb888f10ce 0x218a177c055003a 0x27c56086510692)) (q (w 0x15bc0ca8ddd0b12 0x223460d85f70cfa 0xbbc38483fd03ea 0x47c02a802f003a) (w 0xbf479c82f8803b 0x8e0c4802280ab 0x1c847a98df500a9 0x3bc07980690e36)))) (q (q (q (w 0x42177c1030212 0xcb632986ad0e26 0xb1633782cd0589 0x1fea166c3470621) (w 0x179450f43118afa 0x1c6a19bc2d102ea 0x30c713806380c6 0x344417e82ef1bea)) (q (w 0x1df2177c2ff056a 0xcf657781d11746 0xbba1a0c5a70039 0x7241a0801d18e2) (w 0x129c59842ef86ba 0xbfc416876910de 0xa140a18b5e868f 0x21543fd867f049a))) (q (q (w 0x22e20a1c66f1e26 0x50c348889f0402 0x38040f581a9030a 0x72417f82ab068e) (w 0xd04177801d06ba 0x50e16e82df05c6 0xd820f5c09b0fe1 0x31ec4608bc5051a)) (q (w 0x72417f82bd0ea6 0x129416f82e3054e 0xaf441642018286 0x22cc437828585fe) (w 0x50e0a1801d0402 0x72400e8c7b0f29 0x2c6413582248403 0x89633f870116b2))))) (q (q (q (q (w 0x1b0435f84af06e5 0xd1e43589b485df 0x126429988351635 0x2b4458d43538d12) (w 0x2ac0e48df506a6 0x1bdc356801107de 0x74384867f0a12 0xd4e16e81430166)) (q (w 0x740a180ab068d 0x50c05581c906a6 0x19fc2848aaa868f 0x27745b043538e12) (w 0xa0c14f81531142 0x30dc0e285050d02 0x21520a9c1e30e12 0x78c1a981530c42))) (q (q (w 0xb740a180ab068e 0x8020a1c2fd005e 0x1c0445c41538012 0x162c11140b5816a) (w 0x142433f8709175a 0x1bdc35680108403 0x142433f87090166 0xbc55e88548167)) (q (w 0x8b40e489b48447 0xcf402a434798e2 0x31c400481c900ab 0xab452a433d803a) (w 0x240e4834705f2 0x50c114822d18e2 0x31c402a4353803a 0x13bc5ca813680ab)))) (w 0xbc1128382826f 0x2d41a980090392 0x225803a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,262463237818372264577114202116),(4,66527433515093),(8,14631420108),(9,9298203939530951565417),(11,119860593524871),(13,123709689569484),(14,140201960611880),(15,2040039),(16,180229),(17,544992182982221831),(18,77077470622648143599534120),(21,490938544308133925),(22,515044718533180521813973803150),(23,1736867),(25,66498963705999737574629509),(27,139649050722388),(28,8117540287063797243956),(30,1117010363385962590),(33,172884047579944536825353180167725216137236),(34,4764893191),(37,262463237744567271133980827654),(38,7674638256168252833927),(39,9076770979996406718599),(40,68723436593172),(41,58281029279831),(42,3911146639523685244969),(43,3959857172),(45,1107994922492248199),(46,139103322087612),(48,8523053361275547402280),(49,14647012054641986838532),(51,80273342496888),(54,2751643665),(56,57177356402705),(58,79723788017704),(59,75325540171817),(60,62870636581019528467644549),(62,52291945363584463420923956),(63,77078356160941475810156706),(65,8117504253867792375965),(66,892973),(69,32040334672454706132516886),(71,8523413699279086829775),(74,1139534415615680718),(75,8523726907),(76,7859159749997756579892),(77,1148557007630123165),(79,1139477233024032821),(80,314473646126955815360006520848),(81,4612163454969980559400),(85,123703179010133),(86,138551150108828),(87,8043753310768690602117),(88,139104932773974),(89,1148541614467678398),(90,9408848352086244196393),(91,477434892654313538),(92,9798992004),(93,623993112917222048522187145269),(94,7748474770410060284051),(99,9150598493086072537208),(104,1040428281952796712),(106,9408848352086244196405),(107,138548935098421),(109,477417848411955241),(111,117107988783156),(112,1130498624762978356),(114,117108525670452),(115,117107988668468),(116,1135023664799686740),(117,1040421683607961640),(120,14647831753209508339741),(123,58278545891357),(124,76170886965371531002978344),(127,15504023604),(133,10404369013426366930965),(134,9408960997058885222496),(135,572014334193311791),(136,1769950940997263366),(137,1139534412393979956),(139,139102516093015),(140,9408965499556988289186),(142,467994533489602041545992814728),(143,426024),(147,8449599695888791928980),(148,66498963579883003948712076),(149,468430991934496847),(150,309516142871230884815804071958),(153,136904298946775),(154,51681207427091),(155,53331616055322),(156,9408979025201693687970),(161,1148534461332889648),(162,1139537164662259740),(163,6510313551),(164,68177841807427),(165,1121517267924459668),(166,138546787033117),(167,102266460979240),(168,77380587498686663619158069),(169,77076842982936343592312917),(172,468429889603969032),(174,55531914207237),(175,4612154448320548741165),(176,73752592532275843491405957),(177,5192928282312582728870102144778365),(178,1035951073960558676),(179,10773348927599370608644),(180,57179973910569),(181,262472608100382516160592134148),(182,125905692565544),(183,567520080415088706),(184,8560320698775009009704),(185,414377898519273492),(186,125905692565556),(187,8707908163811694452869),(188,125905155432500),(189,774709854475821097),(190,1121520017039089871),(191,1026915284114505769),(192,1026911433608568873),(193,5172628536712161275826427070169222),(197,76472417349469880168390677),(198,88859885123832280323784710),(199,11745419304),(200,1108012517094187048),(201,11208286248),(202,15503515688),(203,1139536064413335652),(204,8781505959783715446919),(205,68177841971287),(206,74357424381469331945603206),(207,1035923583015108649),(208,16643432489),(209,1463717712080592900),(210,73752924578173869939130501),(215,468400752277356551),(216,1144053407936053374),(217,105016045478050),(218,262468980880201815603684622340),(219,15436669071),(220,15637733416),(221,69827377856572),(222,1139537164662710374),(223,15637487656),(224,348491351847941164608785011853980995813417),(226,1148541615004549206),(227,628950013702551278729628917895),(228,876630),(229,1031448572635545640),(230,6510329935),(232,6510256205),(233,626472923480635260636018819192),(234,68725651185684),(235,1121517267924459716),(237,9408979012007084130466),(238,604183655912936430039433715860),(239,123709689569486),(240,102266259734690),(244,8264686338307594289193),(245,77078356079872830333550620),(246,4021840619162602684460),(247,309517049934575516557020348460),(248,68723033800733),(249,633901769136785821773651681321),(250,9408884439714115543202),(252,97926828761958441661038596),(253,604184865318429929678664278057),(255,9408852908468806017232),(256,1148557008301654231),(257,1148557008301695191),(261,477417848411856925),(263,37782510936674313947332668),(265,1148554809748234455),(266,633902378211949169247122006206),(267,2039848),(268,9445881507353825239200),(270,1148544363515281623),(272,9335083923479846879284),(273,9408879926767766175796),(274,5172569111056360887995381918269525),(277,468430991531565065),(279,68726725304380),(281,9408879932811724374056),(282,3911007015839400648708),(283,11879702568),(285,1035951067718557792),(286,11879686184),(288,11879456808),(289,77078356160950271567216692),(292,9408979022453585797282),(293,77380661398322226495422679),(294,1466420),(295,9002853371271070253108),(296,4464566976134622248968),(299,85771907293237),(300,12818227229),(308,5132058767558347808823805551616052),(309,77380661434359818466115636),(310,1013431426824650909),(311,77380661339767734288375984),(312,5192923327529778987907505672716340),(313,9002857882567748780084),(314,262472608100432061257272958998),(315,20605184110272661353157096541172285468),(317,4095636603756207259692),(319,77078356016807589391810612),(320,20771337627079353574700221342639341572),(321,1139536614907363414),(322,4612163446721562935337),(323,77380587539285588705968168),(324,139104127500494),(325,1139537714687484116),(326,8389402715),(328,69825297096763),(329,77379960255384546129690686),(330,8523726945),(331,66523675041828),(332,477417848411856900),(333,633899657575204949612581912616),(334,74357719601440902302318798),(335,77078356160943124942962740),(336,4612163453318632800309),(337,58280626528322),(338,954848891298807869),(339,6510313559),(340,1044962121573064870),(345,5192910948734107343373345679163554),(349,887303695665373225),(352,1153047412648288296),(353,1008922871139590228),(354,8449410521610939695156),(355,69219305198682468769243342),(356,1139514621251829812),(357,9297861642867379445813),(358,5192928279894472848735160969584790),(359,1035949974515990675),(360,139100905775156),(361,9334845229950213267601),(362,16712015912),(363,563008234047684661),(365,32038969464750270773895174),(368,8523309085),(372,218257487486980),(375,309521885748574968614087933996),(376,66525151658025),(378,4161183773),(379,68727664525357),(381,163422896224259110650398244873),(384,77077507516135194125549774),(387,1148541614467416226),(389,7674683292164526555269),(390,77380661335269082463379663),(391,5192928282916750504275337532514345),(392,1134992876326527017),(395,57177624879140),(397,77380661308244186030014624),(400,116556286443604),(401,11953940565911115702276),(403,9445804946159421489325),(404,1153045214095122592),(406,77078282306412835560415436),(407,125358017388676),(408,125358554259588),(410,1040457422299570216),(411,76473007492139706985095220),(412,1144000075715485737),(414,631413497568564009075789512757),(416,140201960611945),(417,9335065928869056684118),(418,12027736550504854511622),(419,3173222821284542816297),(420,77380661420849021799170253),(422,2109623158496576773982197005746180),(423,126457663250566),(424,9335097462319832473640),(425,9408794307240307367989),(426,9408852906269715611783),(428,9076811514592278274198),(430,8322211925),(435,1139536614906896436),(440,14563614787),(441,4021840609816753848364),(442,9076811516241478590662),(445,88255274626568174516207620),(446,968378385434992663),(447,15053020595190753755202),(449,1134975282932621397),(450,968371787560828991),(451,74357129229057796870897705),(452,77380661330763833635692734),(454,65289853495511063467188277),(456,468429893161197645),(462,73753182904656193364074549),(471,76473118411321321530704076),(473,6913007703),(478,968378385436033159),(479,213862125658156),(481,110621361619237330831917126),(482,77078245493993879883014278),(483,68725987065947),(489,507949),(490,9187491980684071469263),(491,218257487446025),(495,66527366520839),(507,15638241320),(509,128108608659496),(510,15638257704),(513,6308945939),(515,117112150016204),(516,1148548762098712766),(520,1842040974185308206),(526,1135035214705164388),(529,1121518367436087446),(530,139652339056681),(532,9445746394417000456352),(533,1144032512986611838),(538,990910679573102740),(542,9261364524272049627284),(545,57181383213061),(546,9335020892328060756020),(552,8412278300897062854697),(562,6510272582),(576,468412845562855429),(582,1139547059529613432),(584,8523849757),(597,20605184110272661131733090320148119556),(602,77380587606836831250038941),(619,8154424768003639320629),(621,1842020080779960361),(627,1130533264211607716),(648,1148557007093473442),(664,65289853135170858488602665),(673,140204712976574),(675,15436906723),(688,434181),(691,1062977070777794724),(694,1071984270166614182),(706,9335178527112722612397),(711,1148545463832068262),(725,572008835024666671),(727,218257487478802),(733,9408852909568585605265),(736,66527634972742),(737,414377898989232148),(738,9003002018649833971859),(739,1819524075560099884),(740,136904567431383),(762,1648386740299874350),(770,77380661434351572665778333),(771,139654620708924),(773,1144045712428351662),(781,74357129229057796870897672),(785,8275532635339926829490472726577196),(805,77078356151934826311049378),(806,9445746396616225120463),(813,38388006936220543708807228),(818,1040450275608535175),(823,16443547700),(824,16443416628),(840,1026874047126208553),(841,8523849781),(844,1139537163924217958),(857,9445746394416463192209),(865,57181517684783),(870,135251070722077),(874,1153060608667254972),(876,1148557009912430812),(878,69826102698050),(882,77682892848727232232439986),(892,1153061708313116862),(906,1751936540138848260),(907,5704687624),(909,1787965337157812228),(910,9076811516241478590614),(912,1823994134176776196),(913,1842008532686258180),(915,3318031),(918,3252501),(919,1026879545892315177),(920,3318037),(922,3318043),(925,3252517),(927,3350821),(928,563007134804353069),(930,3252519),(931,1153060607593242676),(932,3350823),(934,1787960941393371154),(935,1783483730447679532),(936,8707894651364685422644),(937,1819512527466643500),(938,1842030525603495980),(939,32038674262801896899411984),(941,1176501089039917271056484411686916),(946,1148541614803321039),(947,9261310487124506099878),(948,307041168527758110209454997532),(949,8117535783463230349364),(952,3318085),(958,14942340130748496445506),(959,544992186539229222),(960,14610298737421724516418),(961,851230912812589076),(963,3318109),(971,722988418703555085364703068164),(975,17281667831034415822194456043303616518),(981,127008962355252),(984,1153052362329948220),(995,1148541614467752086),(1003,8412679115216517505065),(1027,20251647521559262446026768),(1028,633901772789241148365995319316),(1031,9408960992110882447510),(1033,8389042221),(1035,69827377872919),(1039,139103723774005),(1041,1139534415213011092),(1042,1139534415682797773),(1043,1139547610023682263),(1044,544994935452770340),(1050,16644776003),(1063,9408956492909435781240),(1064,3837377668281373466665),(1065,8302007727800557142149),(1066,138552828133500),(1067,2039860),(1068,887265758219247657),(1071,53332018634781),(1073,68010121097625910757654649),(1074,572025875709927444),(1078,2150098844208105591415719610859524),(1080,1117012568181407864),(1085,633901772974213054940499288148),(1086,74357424422003927749927046),(1089,1116972980930379896),(1091,9445881522747256512685),(1093,1040444),(1099,1013428127953821748),(1107,1148557008301646014),(1114,9335065901383682261044),(1118,5704687657),(1120,68725986992205),(1125,127008962699471),(1142,69827377741886),(1146,5704736821),(1148,8449599695888791535749),(1149,76472970819351584565772492),(1150,1153061708313116883),(1151,3557163037),(1153,4026867729),(1155,2751627281),(1156,69826371108911),(1157,5838807047),(1158,9408852906269715611798),(1160,69827377725500),(1163,1153060609405583580),(1165,102266460979345),(1168,9445854497302006997205),(1169,1148557008099885108),(1174,9408979022453115945148),(1176,139104663568468),(1178,262470492037476332793191841836),(1181,8523259933),(1182,140204712501300),(1184,1564849),(1185,9335025395928627650708),(1186,454896551270359060),(1188,1153060606586618013),(1189,20605184110272963916698432820180697116),(1192,140200551743650),(1193,1139533865389334624),(1195,69825498669118),(1197,1139536064412590180),(1199,1148557008301629628),(1202,77380550686333686760734917),(1203,68914527372429977790414868),(1205,140204712829133),(1206,1040471),(1209,463926293466570793),(1210,14610298719827592052777),(1212,1139547610493419735),(1213,68725651447861),(1216,140204444524760),(1217,1040432),(1220,9445881522749001547998),(1221,8389484597),(1222,2150190453584585897409895756611588),(1225,130300517498933),(1226,1237033),(1229,463926291520200745),(1230,8523620432),(1233,9224480056518695862459),(1234,8389115957),(1235,9076897086833690337467),(1239,860291444220592181),(1240,9371972879434429931561),(1241,90713266470932),(1242,3911092585882863370281),(1243,69827377725493),(1245,1153058409375523029),(1246,9150598491986426708088),(1248,9408839394920943370390),(1250,1148555905367113890),(1251,8389042224),(1254,335894),(1255,712712),(1256,712745),(1259,563000534983155732),(1260,1237000),(1261,125351036878888),(1262,85767611654165),(1263,14026547292),(1267,335892),(1268,3556950021),(1269,32039670463549668285841449),(1271,1148544913942167758),(1272,8523620444),(1276,1071986469256175665),(1277,59380540940373),(1278,1153060607593127988),(1279,138555176222816),(1280,68725986992181),(1283,56630687858729),(1284,1153060607525888052),(1287,141303955308668),(1288,98410317651988),(1289,1122324),(1290,1139538264443338916),(1294,1130524467044843668),(1297,77380587552798587014054061),(1298,9002984003701568995476),(1299,69825297104947),(1300,712724),(1301,13355458647),(1302,53332622876701),(1306,1139534415615606868),(1307,42540427923887283726365839844911005749),(1308,9445881522749001547966),(1310,1148541614735728785),(1314,3557007368),(1316,55528894308390),(1319,16912310325),(1320,9224480056518695886995),(1322,32039670463549668084514857),(1323,9335092958719668560078),(1326,57177826205734),(1327,9445872504002122743953),(1328,8523669591),(1331,17047216301),(1333,38387305865350358824747049),(1334,9076811514592278274246),(1336,1117010915222388856),(1337,314470321470415540720478142508),(1338,1153052362329948209),(1340,7859209280796557885492),(1343,3557105693),(1344,103915594154037),(1347,1139547610292060348),(1348,9335178535360335151292),(1349,1153061709118496990),(1350,1139534415682314385),(1352,9408852906269715513494),(1353,1040457422433992870),(1354,1008859098793811989),(1357,1148557009576493229),(1359,1148557008301629492),(1361,8523849815),(1364,69827377872958),(1368,68725987065885),(1370,5704687633),(1371,4949472509238775234855552806846517),(1372,1144039658134380649),(1373,1026937271394050132),(1374,1148557008703864884),(1375,66525822763049),(1376,9408974512256620175567),(1379,9445872497402972487732),(1380,55531042111529),(1383,32039854985043497655132164),(1386,55531511914525),(1387,139653010940109),(1388,382843355748802580),(1389,9445881522749001294014),(1390,1130522268155822230),(1391,2751700997),(1393,1148557009576755388),(1395,69825498669085),(1396,71334740861516989099909253),(1401,702644564997996597),(1403,626471413061253001856599474333),(1404,454892702174257172),(1409,207993875794555023565875363844),(1412,468396903785209861),(1413,6571775565707734361445624574967812),(1419,1139534415213011077),(1420,140204712845519),(1421,218258762907689),(1422,544758907139085345617897300116),(1427,2515281262251981731506388558430236),(1428,1135033558257049705),(1429,8389361723),(1430,9408965508355497582782),(1433,69825296998447),(1434,130307430326404),(1436,314474552710721136029979852844),(1438,37480722203628425615786028),(1439,57181114761233),(1441,8523849787),(1444,3984965149810598518789),(1445,1153061708313092311),(1447,55531041947701),(1451,544991085953859592),(1452,1148557008100319422),(1454,8523620411),(1455,1135025313731870844),(1457,1139534415213011132),(1458,1148555359436914878),(1460,468429892288651341),(1462,1819512527466668073),(1463,468430992873758767),(1464,5704589317),(1465,486445391383175204),(1466,1040384846008320041),(1468,1639378441399312433),(1469,8302034751048125751441),(1471,4095636594410358423596),(1472,119688342092277903646015517),(1473,32040297616812779986280454),(1478,4575283464424686755886),(1479,4685968447862754230310),(1481,207993875794555024665588318212),(1483,9003002018100078477460),(1484,8523595835),(1488,1220649),(1489,794703),(1490,1024059),(1491,468430992672825423),(1494,1148557009711014095),(1495,123314344747337198137344066),(1497,9335183032362355490978),(1498,8523210793),(1501,3557064723),(1503,1139547610292060287),(1505,1153049061915754605),(1506,68725987065941),(1508,8523218991),(1509,127558852821167),(1510,2515281262251981731508037960089628),(1514,74961592143371466978656376),(1516,752158315127275528),(1517,1148557009174143191),(1518,9187478468785342161058),(1521,4464575992129231691817),(1523,604183655986736918782690312340),(1524,122408425186410819356295234),(1526,262470492037476332793527386156),(1528,6510190621),(1529,1148554809748152533),(1534,70126220933327874010955926),(1542,626473226745166385817501343876),(1547,468430988847120391),(1549,140203236532443),(1550,9371972933319761895556),(1551,8389492795),(1555,14966907031),(1556,6510329873),(1557,9445881522748464136354),(1559,9335178535360133865692),(1562,1153060609606852828),(1563,1153061707238965410),(1565,140200551743609),(1569,9445872500154771898583),(1570,9408852909568585629841),(1575,6510272592),(1578,9076770979996407218326),(1581,1153052362329686097),(1592,5704802357),(1595,9003002018649834406021),(1596,9187469459386929922181),(1597,68725986992195),(1598,3557007382),(1600,745559),(1602,9408965508355497230498),(1606,5839020054),(1608,968382232652865668),(1610,8120721449),(1611,69827377520690),(1614,9335178530960543547549),(1618,9076770979996205965462),(1621,463926292661051433),(1625,1153061707239252158),(1627,4161085457),(1634,1148557005885292701),(1635,1121530463204942039),(1641,180241),(1648,6979870728),(1652,7563957791726800871560),(1655,9224471042172615540923),(1658,1117020816129425449),(1661,468400752277233669),(1664,8388976681),(1667,1139536614907412668),(1668,968378385436033174),(1669,140204712960220),(1672,3557105669),(1674,1153060608063275196),(1687,32039855016569794759639046),(1689,495453140528414807),(1691,8389115933),(1693,1548415),(1704,1116978477548609557),(1708,9445872510600199495868),(1714,851282595832676493),(1715,14026547294),(1721,1062977067220328529),(1724,10773348927599706152964),(1729,9445746397714998100125),(1730,1139534415213011140),(1739,6510329933),(1741,110621398427152135985020977),(1744,2109623158496576760461501847879684),(1748,1071984268623061157),(1749,32038674249289998237229062),(1751,1008926177124515936),(1757,116558701961237),(1764,140203236565190),(1766,163857),(1769,1148522370530853014),(1771,46732801130504),(1773,1010196854899879905402200621122),(1774,140203236565158),(1776,9335079443514820132892),(1778,138001461330070),(1780,69825901322327),(1781,1153061709118496958),(1783,136349106503689),(1784,454896551270432809),(1786,217710416355372),(1787,572024229798355023),(1791,77379554490085665703985309),(1792,3020234781),(1793,17046528094),(1799,1842030525804879918),(1810,126457663250599),(1811,3837161484502868074504),(1820,118207835963539),(1822,1099008066954502340),(1840,88859885128367218314510359),(1845,1819512527668027438),(1850,1139538264443093156),(1851,468430992873914404),(1856,8389115963),(1871,2576121063724932449364843182899244),(1879,428359293447726618612752400430),(1880,1139533859148005463),(1882,9150598491985956544632),(1884,1139548160047980764),(1887,9261310487120478986302),(1892,9408956494009484279928),(1914,139103724937380),(1915,53332622761993),(1916,1824004582758588422),(1921,1148557009107083426),(1928,262473816140686350512724017158),(1929,140204712960188),(1931,1819524075560058921),(1932,126457864577158),(1933,9039904516195933970589),(1938,1139529467276009619),(1942,1819512527667970077),(1943,9335151509363181977757),(1945,990910679572848773),(1946,55531041890345),(1951,9335169515514951745656),(1953,1139532216055480348),(1955,2515276312909971341079932716826660),(1957,125358352932996),(1961,3557138452),(1963,1031444175731146949),(1964,47833252274185),(1978,8389402701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749552 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8944a8893d0705 0x240e4802f016a 0x188a112c353003a 0x1d54460851f07ba) (w 0xd4e63d84a51656 0x21bc1abcba514a9 0x8a4116835306c3 0x8940a1801d0a92)) (q (w 0x23121b6c0090392 0xc7c7a341eb83d6 0x37c44288639048e 0xbcc19e431f82b6) (w 0x24228433d863e 0x8b411483568707 0xe0c0a1801d10de 0x240e4801d044a))) (q (q (w 0x137c491422586da 0xdb6017885f145a 0x3c4c0cb8cab04fd 0x21541b687ed198a) (w 0x65e00e8009005e 0x65c1a9854908a1 0x228c44f8229045a 0x7400481c9044a)) (q (w 0x65e00e85a70286 0x3c4c12185ff0591 0xd1c02a42258cfe 0x7240cb814301fe) (w 0x1f4a02ac01d0012 0x177431583f303e6 0x1c0458c8b4b0022 0x17dc0a18227003a)))) (q (q (q (w 0x90c19e88c48487 0x8a402a81970462 0x743488143003a 0x7ca121c0550012) (w 0x215411188a10e02 0x65c00e80550486 0x15600e80b50012 0x22cc1b0415382a6)) (q (w 0x1540a1822d0452 0x742d38153003a 0x1f6c2dd80d680ab 0x9b20a9c5091a16) (w 0x126410182cb097a 0x89c344830f02a6 0x50c00e82310e12 0x54e0178055060e))) (q (q (w 0x23140f58259114d 0x54e02a802f02a6 0x279c0cbc0bf0589 0x248c12688c50622) (w 0xc1c0a9801d005e 0x54e02a8509005e 0x17dc0fa8bdb0839 0x54e02a802f02a6)) (q (w 0x54c450828310a9 0x233a0a9c0550156 0xc7c15581db1956 0x33d45e141db8452) (w 0x1f6c1fa854913f6 0x1a240ed8923119e 0x8c43848227005e 0x14240a98143003a))))) (q (q (q (q (w 0x23c008415380aa 0x23f43288951064e 0x17dc60d8a8b0df2 0x89c017850902a6) (w 0x23e0a180550e12 0xbe447a82ab04fd 0x215458d89b50e9e 0x8a4116808f10d6)) (q (w 0x2ac0e4801d0286 0xd5a047c34100aa 0x8b4114808f192a 0x50c05581c9003a) (w 0x9643f5405580aa 0xbc04d892316b2 0x37d40318106811f 0x2ae0618063846a))) (q (q (w 0x50e00e86890341 0x8d20a9ccfb0469 0x76e084810300d2 0x6a405c81850779) (w 0x3640b38179014a 0xbfc1558cfb04e6 0x2fc2a4824d0cde 0xdcc1178ba6814b)) (q (w 0xdbc10741a9926a 0x76c05282f30352 0x15241df872b0e6e 0xa3416f843f0d22) (w 0x219c44a80a585c6 0x226c68080e9022a 0x6a600e8055011e 0x424081806905d1)))) (q (q (q (w 0x4c4277808680d3 0x36417481350152 0x2c241be8020810f 0x9cc0aa8c17010e) (w 0x1a443378069017e 0x1c9c398824d087e 0x8a45b682ab0e9e 0xbf465b82f91d02)) (q (w 0x219c44a81430352 0x226c68080e9022a 0x21e00e8055011e 0x9343a7819700d1) (w 0x269474082290d22 0x21c16e895105fa 0x23c44d80e91a02 0x223c4338895005e))) (q (q (w 0x7402a843f1126 0x2dbc4b98bec810f 0x23fc17a8e01093e 0x9ac68587eb1122) (w 0xbc44d87010136 0x7433f8867112a 0x23e24c8055111e 0x2940ed8d110155)) (q (w 0x1a2052cd0105ba 0x1d3c39a81370216 0xbf41148b6d126a 0xa345d28d01014a) (w 0x146c6cb808f1562 0x137c287850d0022 0x744338895010e 0x59402a8893111e)))))) (q (q (q (q (q (w 0x246c62d406980aa 0x32dc2ef87cd189e 0xb7417686f112a2 0x1faa043c701005e) (w 0x21c44682f50136 0x2af42a1898905ba 0x17dc33e802f0e02 0x23e16f81ee810f)) (q (w 0x2d9434d86c10952 0xbe417f82dd0452 0xae443388951026 0x223c03480871136) (w 0x1a45ba8055003a 0x29602a801d111e 0x22541618d97016d 0x29402a888f10ce))) (q (q (w 0x219c44a82a0814b 0x226c02a888f0572 0x744478069010e 0x2dd400e408780aa) (w 0x219c44a80b68153 0x365c02a888f0152 0x223c05284df010e 0x2e32034c05500d2)) (q (w 0x1fac12388ff0452 0x1b541558cc51be2 0x56c5b985cd073e 0x28d4685889117c6) (w 0x154017889b175a 0x1a0400e80690e12 0x8a40018062810f 0x22544e382f91a22)))) (q (q (q (w 0xae400e805510ce 0x1a4017830703c6 0xe02a8893010e 0x273c09681a7138d) (w 0x7443382b901ea 0xc02a888d010e 0x248a001c0551126 0x21e340829f0a0a)) (q (w 0x32dc483815300d9 0xc3c008406d8462 0x1c2409d8a3d1b06 0x3040ed40a5847e) (w 0x1fac69b8adf00c6 0x1a2403687cd014a 0x226c6808867112a 0x7402a8003010e))) (q (q (w 0x1a4384802f186e 0x3d4640808a8007 0x14144468863072a 0xc26f850b0a12) (w 0x1a402a88951126 0xc9c0d986d48007 0x3c0c6158a350022 0x1a043848bad0a86)) (q (w 0x18aa036cc1b0bee 0x2a2c11f869b1326 0x2232043c5f7186e 0xfd4043850913a2) (w 0x1c2415c89030f9a 0xc036889b003a 0x21e02a802f00d2 0x89c1fa81630b75))))) (q (q (q (q (w 0xbe417e87cd054a 0x1c2437c82dd196e 0x226c2fb8681003a 0xbc034800300da) (w 0x34dc581408b80aa 0x242c201802100c6 0x223468080f51452 0x21c04584df0a12)) (q (w 0xbc001806d1136 0x1a402a8867112a 0xe00e85a7003a 0x27345d18f75159d) (w 0xedc49a401d851a 0xd6c4ec89c08043 0x1bc17d402f8666 0x1c84735886c80ab))) (q (q (w 0x42407980ef00d6 0x8ac031cf530206 0x12fc00840698212 0x25ac58c807f010f) (w 0x164233408b8cfe 0xbc24040599c4a 0x41c084861b1726 0xc202867f0826)) (q (w 0x3c00a80b88153 0x9dc28f400f8032 0x661db8010802b 0x10246f2817116bd) (w 0x7642ff818f0232 0x2ae00783f70116 0x126405bc0e311f1 0xbc233851f16be)))) (q (q (q (w 0xc202867f0666 0x1b9429f857281d3 0x78437e82530bd6 0x30ec61b80ab138a) (w 0xc33684050cfe 0x35cc1b240ab801e 0x159c29f83130ae6 0x8f42ed816d0aca)) (q (w 0x19b41fb80e90156 0x2ae00780030116 0x44401787af0785 0x1b0c1c88063002a) (w 0x2ac0f5854107be 0x104c36d80d7029a 0x2e8c442843f0392 0x233c00780030116))) (q (q (w 0x2ae00780030116 0x10fc0e485490145 0xbe4104808e81d3 0x42e15c881305fe) (w 0x21cc3bf8ba51b55 0x4b6182800510ee 0x4b421f81c905ad 0xbe4104881301d2)) (q (w 0x10fc0e482b905fe 0x15408340ab8156 0x204c06780c3046a 0x271c17c820900c6) (w 0x21bc45c80558572 0x724001808b0156 0x422055c00f087e 0x3442a9805f04be))))))) (q (q (q (q (q (q (w 0xf6c3148da90b9a 0x5345d18391002a 0x22e444288c505f2 0xb744d2823d07fa) (w 0x194429f8409190a 0xff40ca8ddd0b12 0x104c33f80ab0bee 0x10fc0e480030116)) (q (w 0x38946844015801e 0x321408c85fd04a6 0x63c4e240ab801e 0x2ae00780ab1bca) (w 0x2ca411d85a10145 0x10fc0e480030116 0x2692051c00f002a 0x4c20480e985ba))) (q (q (w 0x28c2fb81950b12 0x22c33f80150b26 0x5608f800f0006 0x28e00783fd03e9) (w 0x2adc03d80750139 0x25440a782c1027a 0x92c19487c705da 0x3c640db8709042a)) (q (w 0x132433f837506aa 0x101405183010eca 0x27203dc00f08d2 0x9bc0df832f006a) (w 0x53c512813d004a 0x132403d86af14f2 0xe042fe87650de6 0x21f412581b71e32)))) (q (q (q (w 0xdd419480a30602 0x54384846906aa 0x3c00184050cfe 0x9633681a4802b) (w 0xd60398e2713cd 0xa6417482ad0e9d 0x344401a8229045a 0x325421f81c9139a)) (q (w 0x305a01ac0150b4e 0x1c5439f80231af2 0xa4191876d0ee6 0x41c01780a705e2) (w 0x233c4f3838707c2 0x1a440398b750a92 0x10fc2d3808b110a 0xc20284130cfe))) (q (q (w 0x8e01a800f002a 0x740008adf0151 0x72400a85a700e6 0xbf417184108117) (w 0xdfc3be8b6d05fe 0x3dd41468ba51746 0x325421f808a8147 0x8e01a8023002a)) (q (w 0x307a045c00f1245 0x6ac3988b6d0056 0x11c06c82f114ba 0x2a4053802f0002) (w 0x19fc4f38387020e 0x21bc45984050826 0x22c45c807303d2 0x8c00a80350006))))) (q (q (q (q (w 0xbe15f820a8057 0x22c45c886f1166 0xac0118015006a 0x3b44e680148047) (w 0x5601180030f8e 0x1434008896b0005 0x49a011c0150a1e 0x2de42a9402b9eae)) (q (w 0x96c12e87a905fe 0x15041ef863d0e36 0x11fc23e802b118a 0x2f3405f80cf0186) (w 0x14745d1851b00d2 0xc2098b29119e 0x137c442850d0a1e 0xd600a85091172))) (q (q (w 0x190c05785c500c1 0x163c2c4844f0696 0xd41fe81950bee 0xc06b814d09a6) (w 0x143c28680110cfe 0x8c36d843f0392 0x201a011c11f002a 0xbfc5d2881305c6)) (q (w 0x30a415c810b05f2 0x143426f8011072a 0x72401180150a1e 0x21bc02a4047887e) (w 0x8c00a8509008e 0x8e08f843f0392 0x3cc0ad856f1b41 0x325403988c5006a)))) (q (q (q (w 0x30c0658d11139a 0x12644f380bf0056 0x169c52784df0a36 0x1434008896b0046) (w 0x7400180150a1e 0x3254008896b149e 0x143c28680231a22 0x1a4200ec003002a)) (q (w 0x7405f84990056 0xc21f89e70a36 0x54286850f09be 0xc4c0c5401d8046) (w 0xa040c688b917c6 0x1d0c01588af02b6 0x3cc3f7811109a6 0x344405f80cb0186))) (q (q (w 0xc20289e7020e 0x22cc287850d0022 0x8c2d3807310de 0xd600a8509003a) (w 0x8a43a08e771705 0x33ec5848027115e 0x1dac581802b0626 0x44209811509a6)) (q (w 0x11e05f886f1166 0x2e94023802f0fdd 0x41c05380f3016a 0x1434287800313ce) (w 0x169c039886f1166 0x54284801d0046 0x6542c74015806a 0xf741af81b4803b)))))) (q (q (q (q (q (w 0x236c15140358a3a 0xd2023cc71002a 0x19402384f11c06 0x34c0e8810900d6) (w 0x1b7444e4035802a 0xd44338895002a 0x11e0e486dc806b 0x289a030c35115ed)) (q (w 0x24d2034c245070a 0x1b72045ca731212 0xad474f40a9992a 0x24d205ac05705f2) (w 0xaac15a89490032 0x81415582ad1ab2 0x66445800f096a 0x182085c4ed0b55))) (q (q (w 0x3c1fe85d70a8a 0x5541fb8e7480c3 0x2b6413388c30626 0x732093c0d3169e) (w 0xad4735893517d2 0x234c173805705f2 0xbf202bc0d31102 0x34c27880b51b36)) (q (w 0x26c470805705ca 0x234c440877d0f6a 0x3c24d84a3042e 0x238402b82e50216) (w 0x126c25182170136 0x70c0454057801e 0x13b42f686e28117 0x1fc4b5884e816b)))) (q (q (q (w 0x16aa085c00f0cfe 0x222c15a8e0f0b8e 0x12dc276879b0f0e 0x4b644088d3164e) (w 0x255a098cc290fb1 0x226408588e105ce 0x24c2f78756826b 0x4c437182b5055a)) (q (w 0x234c278888b1306 0x226408588e105ce 0x4de1068b7e8127 0x260c37182b5055a) (w 0x50e27882e71116 0x4d4096836f0126 0x42c47081150d6a 0x15e24c80571132))) (q (q (w 0x24e1a281110ee9 0x2c04880790281 0x15e10b805680f3 0x1fe4085893b11c1) (w 0x12643fc84a71132 0x1434144405780ae 0x3c58c86d90272 0x15e10b80568123)) (q (w 0x672088c2d512f1 0x374a096caf304ae 0x27403c821b043e 0x50412083f300ea) (w 0x3600680810252 0x2f40f08d670105 0x34240c781930172 0x10c4216800d01d2))))) (q (q (q (q (w 0x137c20285150c8e 0x114c287850d109e 0x1bc4159400d801e 0x1d600782ed0dda) (w 0x1bbc37381b912c9 0x19fc12a8a511a12 0x98c061816a80f3 0x64c6e982450ac2)) (q (w 0x1d403c8067007e 0xac1d583a30a8e 0xae444088d3172e 0x143c286884f11be) (w 0x64c5088dd28057 0x2fc06e80e900ce 0x114c00681610056 0x3646f82b9109e))) (q (q (w 0x4640f18ba31269 0x234c57488711e36 0xae00786411102 0x29c403380591a11) (w 0x183c30b82cf0056 0xb7c37b8b2d0bfa 0x10b44d282dd05c6 0x19fc20286410c8e)) (q (w 0x226425687f9001a 0x237c254849d094a 0x3aba015c49900ae 0x27040c180ab076e) (w 0x19fc13c865c80b3 0x57c010887080cf 0x165c02c80670d5a 0x58446185470a82)))) (q (q (q (w 0x234c00580e311f2 0x8646684051102 0x270405581e3011d 0xb8c16f802114e2) (w 0x3401589a505ba 0x12a444088d30a2a 0x12b43fc8899093a 0x126402b88df094a)) (q (w 0xe8c04e8130801b 0x94c1c6814f075a 0x6740db804f00b6 0x143c0578a7118aa) (w 0x87433f84df109e 0x17f45964021801e 0x2f5463b80af0c82 0x269410e82dd0042))) (q (q (w 0x226420287f9001a 0x237c25284ad11c2 0x3422006c49900ae 0x16242b68409184e) (w 0x269416e81950b1e 0x342fb83fd0cfe 0x1a4c02b88df11c2 0x3610b805711be)) (q (w 0x864d282e3011d 0x82015cba10295 0xac44a88671a02 0x3425284a90342) (w 0x1e1c78b402b8932 0x4dc4c14057896e 0x166173836f0dc6 0x16e4c181370529)))))))) (q (q (q (q (q (q (q (w 0xde4085814311c1 0xad4156805900ae 0x238420988d31116 0xac46f84df0216) (w 0x1fa033c00d0932 0x1a0c01588df0932 0x19e00788cd00ce 0x16402b837900b5)) (q (w 0x13c444582b5055a 0x234c015806711c2 0x252a02bc00d0826 0x16617380b512ae) (w 0x126426f810b11c2 0x237c209888111a6 0x1fa02dc0570056 0xac46f84990cfe))) (q (q (w 0x13c402c4067801e 0x16c03388e100b3 0x104c015888111a6 0x15e0068a7f00ae) (w 0x15142d485d70739 0x19e007809a80b7 0x3402b88bd1131 0x26ec2d98c1c80af)) (q (w 0x2f740eb846b18f2 0x3c048870b080a 0x129c00c87f280eb 0x197c25188770936) (w 0x24446888c90e16 0x1d4190801f0932 0xac28a8499119e 0x227200cc057003e)))) (q (q (q (w 0x231a03ac89b0122 0xc4c2d9899b03d6 0x283c03a81d71376 0x16203ac00f022a) (w 0x1d44338895022a 0x1e624c80bf0296 0x194450a82bb0ac5 0x21640eb4081986a)) (q (w 0x74a055c89b011f 0x1c2c40440af838e 0x15c03c84990156 0x6400685990056) (w 0x221446b805880f3 0x2ae23580ae80b3 0x1640558bbf1121 0x1d436d81150a2a))) (q (q (w 0x3401580570032 0x25e200cc0790932 0x31e4096402b8b66 0x166202846b0296) (w 0x78203ac679003e 0x2a0432886ab1446 0x224454385b3186a 0x1e6007870b00ea)) (q (w 0x7c03c80591135 0x29fc3f540598cf2 0x3400c849900ea 0x175c040401980ae) (w 0x15e385865f0b66 0x3600688bd0031 0x208c194812116c5 0x1f3200cc8af1122))))) (q (q (q (q (w 0x1e643d807180e2 0x1664047888f08da 0x73c02b801902b6 0x3c385865f096a) (w 0x23e0de88b08103 0xb544dd8cc7111d 0x23c32f870b0102 0x2060068499003e)) (q (w 0x231a057c10d1175 0x1a4c05785c90a12 0x52c05f894508d6 0x2be00782b917ba) (w 0x4cc00886b300e1 0x1c44448815b0b32 0x223c2e4846d02fa 0x77a038c0af0642))) (q (q (w 0x1c410b40af8266 0x1264040807193fe 0x3cd44574081801a 0x73c10b805780ae) (w 0x3c32f870b096a 0x2b740768dd6817b 0xed4198800b069e 0x1b3c29e80730246)) (q (w 0x442ee894907de 0x11b40be88270222 0x104c38580bd0b92 0x126405ec01f0cbe) (w 0x279a06ec081001a 0x340408217152a 0x1f74069890681c7 0xfbc35981ff0d26)))) (q (q (q (w 0x5f438881330022 0x42074c46d0932 0x27fa085c3eb07e2 0x20400680dd01d2) (w 0x3592040c21701c6 0x30bc54083b50d56 0x17741f7805d0626 0x5f402c80111336)) (q (w 0x16600788270cbe 0x85c2e48af91121 0x1d444787eb1b76 0x16cc3288a2280eb) (w 0x3cd42ef88af0d9e 0x85c32f870b00ae 0x12643f784b113fe 0x182c48d832680af))) (q (q (w 0x2a040e086ab03c2 0x17741f7805d185e 0x197c00f817d0022 0x3c413870d0122) (w 0x24602b849913fe 0x12c415c85c912cd 0x14cc1ea80ae81bb 0x2be23687070a12)) (q (w 0x15c4ee80dd0121 0x3424c8075042e 0x48419440578102 0x1d64118b630e1e) (w 0x1d4040c69311bd 0x15c00688b71132 0xfbc1968a8a8123 0x1d940ff87090602)))))) (q (q (q (q (q (w 0x126404888e10a12 0x22dc44c8469080a 0x1ea048c00d00ae 0x33a206ec8e10a12) (w 0x4ec12080c71426 0x34c55a87d9151a 0x22dc071c8bd018f 0x20402b8091001a)) (q (w 0x2ad43ec408180ae 0x20447085090b76 0x3445b84990122 0x299c4d7408180ae) (w 0xadc28486068123 0x29fc3fc40e98ff2 0x44602b8081021b 0x2094621864d0021))) (q (q (w 0x24ec3fc41198e1e 0x1ec47080570102 0x46446f84b11132 0x22dc04080e90ff2) (w 0x44424c8057001a 0xadc09388de80f7 0x1ec23488990962 0x22dc04087f90222)) (q (w 0x872006c057001a 0x1d941f780111836 0x141c163405783fe 0x1304008407b8a06) (w 0x51c5d7408189a6 0x3bc391851b17e2 0x40c084804100d6 0x32c44088d3001a)))) (q (q (q (w 0x27c2020c8b70ff2 0x48645b8111801a 0x16ba091c00d03a9 0xa344d28781025e) (w 0x4a628d8f75028e 0x237c091812d8186 0x3409088e10136 0x3c45b888111a6)) (q (w 0x143c65940418082 0x48600781e08137 0xb22091c00f12a1 0x3c57b412f801e) (w 0x4de0078bb2826b 0x331209cc00f0969 0x3c3024141801e 0x51e00785108287))) (q (q (w 0x32420a9c00f158d 0x3c03f415f801e 0x586007891a80ff 0x192a0b1c00f060d) (w 0x3c1244165801e 0x53e007814e82d7 0x8920b6c00f0465 0x3c0364171801e)) (q (w 0x2adc0748460801f 0x24c42028469162e 0x2262036c0411132 0x1ec08c40e992f6) (w 0x226208cc469098e 0x49e0208119024e 0x1fe415b800d1221 0x3a406ec04101ba))))) (q (q (q (q (w 0xadc006812711be 0x192460641278ff2 0x1b458b8d85098e 0x1b602088991262) (w 0x226403680dd11bd 0x1fe409388c315aa 0x31c44c406d801a 0x2382063c04100ea)) (q (w 0x11a426480571222 0x3a415c8041001a 0x1b406380dd91be 0x2262036c10d001a) (w 0x1b4020807501c6 0x106006806d01ba 0x1b60c3810f0359 0x141c03d84c50021))) (q (q (w 0x3760698172818f 0x38e4718a011139 0x3a64578f35111d 0x1c1404d827d101d) (w 0x4364bd89fe8137 0x144a093c9f111c5 0x1ff42118ca50982 0x2fc06580ed0296)) (q (w 0xae44db89d7139a 0x10142e48679024e 0x85c2d9846b12f2 0x52e4db89fe824f) (w 0x11ac4bc81271176 0x170a093c5b30b92 0xaac5df889d01a6 0x226a0b9c127150e)))) (q (q (q (w 0x5cc07189b7117a 0x2a1a071c127042e 0x4342e4888f0f06 0x38c086c88f152a) (w 0x3292071c5c9024e 0x2fc3fe81dd132a 0x44403989e7148a 0x19e4202846b0cc6)) (q (w 0x34020821701c6 0x5ce4d8889c824f 0x85c07181270222 0x1fca088c00d0082) (w 0x162047c08f148a 0x2ac3f74059898e 0x1d402c40ab8082 0x23c52280ab00b3))) (q (q (w 0x10435a8413003e 0x10400680730296 0x104c35a8058811f 0x104047821680b3) (w 0x1324038408f8222 0x1ff2038c4130082 0x56c4ff807103e2 0x234445d88c700b2)) (q (w 0x85c071801f011e 0x166088800d0082 0x3743f88de10179 0x1e43f540719122) (w 0x1e40658af880f3 0x164c038815b1e6a 0x38c074846d198e 0x52c32f870b042e))))))) (q (q (q (q (q (q (w 0x38c088805902e6 0x1660068041042e 0x2f9a038cca517cd 0x87416a809b1742) (w 0x11ac3318bf31302 0x279a03cc01f080a 0x85c03c80671b76 0x226c09681d480cf)) (q (w 0x19c039871710ce 0x85c03c843f0392 0x19e006804100b2 0x23e03c85c90219) (w 0x60426683b10175 0x17f430a800b002e 0x194c47e83c50c1a 0x58c13e890d1522))) (q (q (w 0x142410983890402 0x3a42368133015e 0x1e4033808f042e 0x164382801f001a) (w 0x190421e400b8082 0x6541fd8588801b 0x28a445440178a8a 0xecc466401f8016)) (q (w 0x10645b800b1152 0xf1c13a84a9054d 0x207c46f80f509d6 0x22a446988810082) (w 0x24b2020c8b70016 0x31f447087f90282 0xd7449880f509fa 0x237c020848d098e)))) (q (q (q (w 0x233202cc00b1152 0x22a446f881f007a 0x7a01ec0590016 0x11ca00fc7f90196) (w 0x273c45440599bfe 0x16429d40678016 0x2c55188a880b3 0x3b2402c403d807a)) (q (w 0x1c2400f813b19d2 0xfd4120803d11c2 0x19c02f8def00e6 0x3cfa00fc00b0082) (w 0x1a9c03f86f30bfa 0x268c090403d8e02 0x17fc68588870a8e 0x2b6c51c8f3f080e))) (q (q (w 0x1c0435386810a86 0x51c79f404192d6 0x10409181651536 0x104c3408931007a) (w 0x10605888aa807b 0x8202cc217003d 0x340443588a50952 0x2c00f804100b2)) (q (w 0x21ac4f380c30252 0x7c0208059114a 0x14c445040218016 0x11bc33d89210b66) (w 0x1c4402c80410572 0x7c4468021113e 0x22f402c400b8016 0xfcc008400b8016))))) (q (q (q (q (w 0x1644e8800a803f 0x3c4c0a383ae8017 0xdaa010c96b1a16 0x186a020c065008a) (w 0x2a022cc2909be 0x1240494059806a 0xc4c17881690772 0x1fbc33484d5172e)) (q (w 0x2fc06980cb111e 0x32542d389e7020e 0x2c4a98eb100e6 0x1e634c88ce80cf) (w 0x2fc21a885302bd 0x3b40088103098a 0x29b41ba8c550a0e 0xccc62a407f88d2))) (q (q (w 0xc4c08282f101da 0x11a44118d85017e 0x219a047c68300e6 0x208c44e409398e2) (w 0x1ea04dc0bf01a6 0x338203dc71d0992 0x68c0fc40ab9eb2 0x43c03140af8202)) (q (w 0x18cc35180428177 0x1161f280448087 0x2c45880351145 0x223c01a888c817b) (w 0xd43e740dd8016 0x228a071c00b0fa2 0x22b2074c8d10046 0x2c00188bb006a)))) (q (q (q (w 0x22c443b86dc8203 0x34403489b2820b 0x424081805f01da 0x284c0684069832a) (w 0x14fc2a9815504be 0x5c2c485cd115e 0x89c75f8a89193a 0xb9c7a187ef0556)) (q (w 0x3dc36e888b1306 0xff40ca82a90d0e 0x2e2086c669020a 0x1f9c7a18f331e4a) (w 0x17c36687c901d6 0x33844378b3f0cca 0x1a240868303106a 0x65415486870016))) (q (q (w 0x1b72086c10507fa 0x49e45c8111910a 0x10c050410d821a 0x9044c18f5300d2) (w 0x24ec47a80e30087 0x37401a80d31b9a 0x2c0868093017a 0x227c43586dc817b)) (q (w 0x24ec0a240bd817a 0x24451b40e3919e 0x131c58b8669156e 0x1c3c08c807516c6) (w 0x2dea048c40508d2 0x373403487db09be 0x1bc1b4406988d2 0x10d409d83130fb6)))))) (q (q (q (q (q (w 0xccc03480bf163a 0x1324155822700fe 0x24406b888b1306 0x65436d8469080a) (w 0x342034c0e30d0e 0x18d402f826502aa 0xab411380a10212 0x37344458983056a)) (q (w 0x140c78d812080ff 0x345400885df1796 0x3afc02e86d30daa 0x36ec44582e70556) (w 0xaa4387809500fe 0x1f6a02ec3fd032a 0x34c55a88f50086 0x24c02e889b029a))) (q (q (w 0x2f4071851500d2 0x62c0208f108087 0xc4c1ed83e90556 0xa6c31686571a2a) (w 0x81411b85fb0322 0x54444686690272 0x1c3c45087ed099e 0x21ac45582830d9a)) (q (w 0xff40ca80430d0a 0x3aa020c0bd01c6 0x373408487dd00be 0xccc56b8bfc8087) (w 0xc41b4842b065e 0x2cfc3ee80eb00be 0x3bd4021818b0626 0xaa447188bb006e)))) (q (q (q (w 0xff40058015080a 0x5aa018c413032a 0xc445588ad0cd2 0x2c074810107fa) (w 0x234400a88a28063 0x22740a888c68087 0x1c3c0488095050e 0x65445688e30552)) (q (w 0x10c1fe816d0d0a 0x72400580410062 0x41407b81448063 0x1060058b2910ee) (w 0x17608483631339 0x1fbc2a28bcb00c1 0xdc436e405f915e 0x17c02e80bf086e))) (q (q (w 0xaa433486cd1e86 0x1a0c20281950026 0x10400585a10b26 0x101c67740138062) (w 0x2f2c09b85f90242 0x38f41928685002e 0x19a42a285d7066a 0x164c00988ab1142)) (q (w 0xc4020800b0b42 0x16e333805a8027 0x228202ec8b9115e 0x17401a88ab00b6) (w 0x2c2d0801301ba 0x53a009c0310082 0x3d2c617862f0d56 0x131c58b8119166a))))) (q (q (q (q (w 0xd0c334870f1b0a 0x164c07c805d8b26 0xa2c143405f8016 0x140c00840618e1e) (w 0x1f4c1208a8d14be 0xaa43668ab50fe2 0x1a0c0308abb032a 0x16842c983430e1e)) (q (w 0x4c02f80f90016 0xc42c9800b0082 0x2ae401b8ef48027 0x27bc1e68dc88083) (w 0x1a9c38088a11516 0x22aa020c041002a 0x22ea011c8e30046 0x104c00181b1006a))) (q (q (w 0x2c2d080230082 0x238c00a88aa8047 0x540308ab8806b 0x8c01a834300ba) (w 0x4a011c00b0086 0x4e01880230392 0x28ac00e402392da 0x10fc03c83fd11c6)) (q (w 0x19441a4401d8016 0x306c560829d0022 0x5c00e88b90e12 0x8c471867d0bee) (w 0x10fc04f807907fa 0x2a009c00b0026 0x5e00988c90152 0x5e00b80e31161)))) (q (q (q (w 0xbc40c283331525 0x38f40aa83130356 0x169c33385d71dea 0x34441a6401d80e6) (w 0x29240398c950b4e 0x8e005815b1776 0x169c00e872f0151 0x5c00980670016)) (q (w 0x161419987668063 0x1354178818503ee 0x223418981ab02f6 0x16a471e81550076) (w 0x199c2eb8ef500b6 0x2c03985a70a8a 0x10601188a08077 0xc453f87ed0076))) (q (q (w 0x62018c0170026 0x145403987f10e2e 0x7407b80230e1e 0x6600581c9192a) (w 0xc400c82830081 0x27c200bc013002e 0x11e41dc83e1164e 0xc4c7ab82f102d2)) (q (w 0x19b404080b703f6 0x325446585450b52 0x29fc3fd88cf11ae 0x22ac45c80590826) (w 0x2c00985a7002e 0xc601188c48033 0x6600b80130032 0x1cc06b89d900f5))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c44d403b9156 0x22ac34180730076 0x5c46780190062 0x8c46340178026) (w 0xd40218015003a 0x660058013002e 0x29fc38081430fd9 0x4c0808019115a)) (q (w 0x2c00b80350086 0x7404781728033 0x3a011c00b002a 0x8c14188ad0fae) (w 0x5c02180350032 0x4c4e880130016 0x112009c693001f 0x5445d401780de))) (q (q (w 0x21ac02a4019913e 0x269c7ab4023914a 0x236c02a40318242 0x2c01180151112) (w 0x32544c580da8047 0x3c00582b90046 0x3bdc08340138026 0x8e07a846509d6)) (q (w 0x204c06182e30eb5 0x1945d282f905fe 0x273c51489e919a6 0x4c00782b901ea) (w 0x6a007c01313a2 0x43c5e4401387de 0x36ac26f8b988037 0x1a1c2bc840508c2)))) (q (q (q (w 0x20d4638886b10ce 0x6c02383050612 0x4247a980ed00ca 0x7242cd86890206) (w 0x2ec4c1403b8016 0x3c0e4800b0b36 0x1a1c0c280908083 0x21ac44288670af2)) (q (w 0xc14184886f18e2 0x3c2cd803b0082 0x7e201dc6db0016 0x1c841eb833f07be) (w 0x250a020c74f0ee2 0x21ac44287e7080a 0x145406e8047106a 0x34c05f800b0d12))) (q (q (w 0xcfc0fc40438196 0x1d4a022c7710e42 0x6c020c59b0082 0x222c156800b0b36) (w 0x30c06780d30392 0x6c15a888a8037 0x1f9a00dc00f0076 0x21ac442886700ea)) (q (w 0x32c021801b10de 0x6e349803b01a6 0xee45684d715c5 0x83439e837b0ae9) (w 0x1b0c17e8721040e 0x1ac031823501de 0x166c081810900ca 0x35445d40438016))))) (q (q (q (q (w 0x3d4c02140478016 0x5446d4043801e 0x6c0218059914a 0x5444440438016) (w 0xb7c020405b90d6 0x2c17f82f90412 0x231c2eb813480bb 0x90416983131cee)) (q (w 0x5c26a87dd172e 0x1a1c20287fd006e 0x19a4005859b002a 0x104102803b002f) (w 0x17415582ad04be 0x40433480d3017e 0xd406780c30a2a 0x2c02c805b01ee))) (q (q (w 0x2dc2158d088077 0x1ff4463818f09aa 0x5e0058015002e 0x22b44ad83f70041) (w 0x9844148245002e 0xf4c17f82dd03ca 0x40401d82b5010a 0x16402d80f70a2a)) (q (w 0x2c01a80d3017e 0x2c00a809a802f 0x22340a0895e8043 0x11c01088ad0fda) (w 0x16c07b8035002e 0x154069800b00b2 0x6c02c805b0086 0x2a00bc00b001e)))) (q (q (q (w 0x86530801b82de 0x36ac3db88650be9 0x398402882110e92 0x32340558d330af2) (w 0xddc00283090292 0x5c19d85c10042 0x16005800f0b36 0x2924022401793ce)) (q (w 0x32542cd898d0ea6 0x33c06980730016 0xab444540218186 0x10e0ab83168077) (w 0x1b40e4803b0042 0xee039800b0b36 0x844c682290359 0x1cc0058c950b36))) (q (q (w 0xa62010c0c3019e 0x33c64a8021055a 0x10c005803b00b2 0x2c007859b002e) (w 0x136c1bf4017800a 0x325450383971bd2 0x17042cd8abf0256 0x325400d800b0676)) (q (w 0x3c00280170016 0x2fa40e6877c800b 0x295a005cbf115ce 0x1344043400f9196) (w 0x231c00a88a0802f 0x860cd81c88037 0x2e3a01dc19b1149 0x16742f7818705d6)))))) (q (q (q (q (q (w 0x11646b81108087 0x11e3fe80150fd9 0x376a028c0031139 0xc6c00840558952) (w 0x4638482190852 0x17600282d11939 0x232c0c880310395 0x19bc34185450f56)) (q (w 0x11401a4031800a 0x3fc0298078808b 0x14022843f11ae 0x2ca42d38030808b) (w 0x279c06080408063 0x47c08782af15be 0x260c44583d3119e 0x1fec01880ff05ce))) (q (q (w 0x104c4558035112e 0x11445c88d7110a 0x1408f4031800a 0x41c01480ae808b) (w 0x1cc50389e70676 0x3fc03c8b29008a 0x104c2a48031087e 0x3bd2018c005110a)) (q (w 0x175c341800f04d2 0x171c17c400f800a 0x32540058e011e5a 0x84054400b976a) (w 0x82c0234053808a 0x2fc04c82ab05a2 0x14c01b824d13ce 0xc408b84130042)))) (q (q (q (w 0x140228c95002a 0x5a44fc8296806f 0x3d5c30081550abe 0x3cbc09a80990626) (w 0x19bc26a82d1088a 0x1411085d70b4e 0x3804170804080a7 0x29c02987ef15be)) (q (w 0x104c4f38107017e 0x5445d8c9500e6 0x93408c801d1162 0x22ec4588043000a) (w 0xdc0e48119003a 0xc408b8015008a 0x1354006805c803b 0x279c3f680bf006f))) (q (q (w 0xec02281170016 0x7423a80310bae 0x5a005c5150d12 0x22b46858f13028e) (w 0xc408b801d0016 0x2c141889e8017 0x2e0188117003a 0x14005885711bd)) (q (w 0x760738024802f 0x18a2012c119116d 0x267409883db02c2 0x21c409a860109e2) (w 0x264192855f0d56 0x111402e8f2f058a 0x19bc26a80e505a2 0x5c0b888e10bae))))) (q (q (q (q (w 0xc6002800b049a 0x3cc28d80b50955 0x4244e684f105ce 0x233401887f915be) (w 0x5c0b8800f11c2 0x114039888111a6 0x2c01280050016 0x11ac015400f802e)) (q (w 0xda007c017001e 0x2e0200bc00501ca 0x220446984e901e2 0x9401e88e0804b) (w 0x11d42eb80170ff2 0x237c00788a90a2a 0x1ec2007c0450016 0x9c47ab83e90c02))) (q (q (w 0x54c15586530d52 0x175c3878d071d72 0x237c00788b7098e 0x215a005c0050016) (w 0x2e005800f800a 0x31a00bc0050039 0x76234871d06b2 0x205a012c0050f3d)) (q (w 0x2c24178818d0ae2 0x3640008029004e 0x1d3c053872d0e8a 0x34045da8b43020e) (w 0x1403981c913ce 0x45400584130003 0x28c00c4027808a 0x9c0058c950392)))) (q (q (q (w 0x6140124029808a 0x22b40918dd301e6 0x3b40538029112e 0x104c01389e7020e) (w 0x39412682c5022a 0x140228073192a 0xbc0008046804b 0x2e2013cc950392)) (q (w 0x7400b80fb01fa 0x9a00ec68708d2 0x1140058413004a 0x24440f681ba804b) (w 0x1144e88024804f 0x1042012c0450b4e 0x127402a82b10116 0x13c44f8888b0952))) (q (q (w 0x1a746fb888111a6 0x22dc00580ff119a 0x22a40028025003a 0x2341854029804a) (w 0x23e4040812507da 0x472015c00501ca 0x374c71c821b0236 0xac538888300ee)) (q (w 0x240c3ec81610332 0x26409082ab0bfe 0x48c022866f049e 0x94072824d058a) (w 0x2f646e9402b800a 0x5540bc802f94e2 0x1142cf80730056 0xb1409180ff119a))))))) (q (q (q (q (q (q (w 0x1401280e5049a 0x279c02582fe8057 0xc601f82d9051e 0x8fc0fe89df0099) (w 0x1fe444088d30062 0x374a018c9030fb2 0x141268123132a 0x3c641c0802c806f)) (q (w 0x137c2338183036e 0x1bda016c6870a36 0x114c27384090c26 0x5c19581770ea2) (w 0x8fc0168a7104fa 0xc40cf80370bb6 0x101407f86b5015a 0x12b448187d90d0e))) (q (q (w 0x11400587f9057e 0x74015813f116e 0x93404c8005004a 0x1140398109017e) (w 0x48c017400b800a 0x2c0aa817502f2 0x1142cf8073049a 0x1401280ff119a)) (q (w 0x94454802911c2 0x5e4e880448017 0x132401c400b8016 0x215c005401d800a) (w 0x14139400b800a 0xa600280de804b 0x19c2015c00501cd 0x14337402d800a)))) (q (q (q (w 0xc6002824c805f 0xb4201bc00502cd 0x140974039800a 0xf6002874c8077) (w 0x2e4a01fc0050ed1 0x143484043800a 0x12e00289da808f 0xd9a026c00513f9)) (q (w 0x145044053800a 0x176002879680ab 0x2a7a02fc0051169 0x143a34061800a) (w 0x196002889680c7 0x1f2033c00501fd 0x140894069800a 0x1b600280e080d7))) (q (q (w 0x7a2037c00502e1 0x1419b4075800a 0x1600282c480ef 0x2aa415882bd04f5) (w 0x29aa03cc65b11da 0x1a7417382f7174a 0x1c8c0c4805c80f7 0x27fc46f407d8e7e)) (q (w 0x146028889880ff 0x22b2040c019116d 0x223a042c8a90006 0x219c21f81c90dba) (w 0x21e005806f113a 0x1dcc0d58b0b012d 0x380403e81550082 0x3240608025176a))))) (q (q (q (q (w 0x152403989e7017e 0x10fc0e48031005e 0x1674037889d10ce 0x1fac0338893008a) (w 0x34ec005808700a6 0x2c44d806f113a 0x940078898804b 0xafc00040258016)) (q (w 0x10fc2a48d01004e 0x224c2ce8b43176a 0x114012805100ce 0x96007800b1132) (w 0x13c45ae8a2d007d 0xccc18a82f0804f 0x36bc1f6808d07b2 0x1e0203ec045072a))) (q (q (w 0x48403e88b10bda 0x137c27b8f2f00ee 0x25c5cc87ef0bd6 0x29ac2eb828f055e) (w 0x9c43787d11636 0xaac113822d024e 0xb9c4458983196e 0x2ed421f81c9005e)) (q (w 0xbe022802500ce 0x260c1168b5d14d5 0x10fc0e480451102 0xbe0178025116e) (w 0x940e4805b0545 0x1de21f802f0102 0x1be46f806f11c1 0xbc2017c02f00ee)))) (q (q (q (w 0x17b427b85711a5e 0x1cf404b8b9900ba 0x3cc1e9872114d6 0x10fc0e4854905ce) (w 0x1cc0838b710b3a 0x9402289e7018a 0x1760338885119e 0x12ec149810b0f7d)) (q (w 0x1d3c68386a5055e 0xf4c65b82270556 0xb9c4c1888b1636 0x14c012843f0392) (w 0x2ed464a85d70e1e 0x176017805d008a 0x14c03bcd5113cd 0x17446f8045004a))) (q (q (w 0x14c19c405d805e 0x10fc0058003006a 0x174022802f004a 0x279a017c05d00de) (w 0x1e2029c0451df2 0x14c60b81af05e6 0x1d3c39d80370ea6 0xbbc5b8843f0392)) (q (w 0x2d0c680869d0a92 0xde0228025176a 0xdc003803d192d 0x2d0c6808bb50e9e) (w 0x1e21f81c9008a 0x1c2ce88771635 0x19c6808bb50e9e 0x72402280251686)))))) (q (q (q (q (q (w 0x25d417e4007887e 0x34044da8b1b174a 0x10fc0e4802500b6 0x1e0178007008a) (w 0x23344408e811671 0x114116800700ce 0xde012802f095e 0xac43a78b1b0089)) (q (w 0x8a411680371222 0x2204012843f0392 0xbf40038045005e 0xfb400f403785ce) (w 0x8b44f5401f813a 0x10fc0e484a51656 0x11401788b71102 0x1141428025000e))) (q (q (w 0x94017843f0392 0x3542017c0071102 0x279c01880bf000a 0x94022802f02c6) (w 0x3c003803711c2 0xa0c36e889e800b 0x1234010896d10d6 0x1e002800b10aa)) (q (w 0x8602281c900f5 0x82012c96d1119 0x2c002802510d6 0x212003c0071546) (w 0x2c003802193a2 0x160078045000a 0x14003c0470089 0xa401580b88017)))) (q (q (q (w 0xe6c27b8b3c804b 0x2d2414883c102d2 0x10c01f8443063a 0x222c07982db0002) (w 0x41c5da89e70392 0x62d0807302b2 0x22bc45b886f008a 0x9a005c0050016)) (q (w 0x260c4458b3303ce 0x2c0e484f1178a 0xb9c1e98a6a804f 0xae43780299732) (w 0x13dc3c08b691591 0xac017cb1b09fe 0x1d443788af0392 0x140058027008a))) (q (q (w 0x2c00388b68017 0x2312003c00f000a 0x2e00288c312b6 0x22da003c96d000d) (w 0x2e844114027801e 0x14025402b808a 0x17c019817e806f 0x18c01c80550067)) (q (w 0x3346f087f1009a 0x224401b89e7017e 0x1c28a870f0056 0xae00288c51142) (w 0xac21f800f0015 0x224403d80368017 0x19424887f08057 0x21cc0158005000e))))) (q (q (q (q (w 0x1400588a1117e 0xbc014400b92da 0x2c0e48c950002 0x168c0224001808a) (w 0x7a000c00b0002 0x245c02780890472 0x2cd41d68025027a 0x131c19488fb0076)) (q (w 0x2d8c58b8d851046 0x143878c43080a 0x2fc019400b88d2 0x15403180730212) (w 0x1c3c267803900d6 0x1dc44c401f800a 0x1fc00f800b001e 0x400380450a2a))) (q (q (w 0x2c05888a88017 0x4003851500fe 0x4440807a8017 0x1c0328899008a) (w 0x1e00081c90016 0x7e44c8d510211 0x400384910ff1 0x22a2003c00f0016)) (q (w 0x25b40038001001e 0x1e00780508003 0x114005c9d1008d 0x274400c4025800a) (w 0x140058001008a 0x94013400b808a 0xd64038400b8016 0xb4343840508d2)))) (q (q (q (w 0x41c0768425000a 0x1140398109017e 0x4005889d0002 0x1b0c0ae80408033) (w 0x29c67088a30a82 0x56402c8109020e 0x1142d380730036 0x1fb200dc001000a)) (q (w 0x23f416e801d1a6e 0x18aa00ec0150df2 0x10d41d58deb1282 0x7429181c5001a) (w 0x4c2fb87090022 0x13242dd400d9836 0x34dc65b87ed0f9e 0x5438486f905ba))) (q (q (w 0x29d40d64011808a 0x374c50e81850756 0x1142fb80311bd6 0xbf41138326803b) (w 0x148400e82dd1876 0x4c0068011038a 0x2e9400d85f71836 0x42405f80150e12)) (q (w 0x1cc08380ed0b4e 0x2c00c8061006a 0x1144e880450002 0x8fc186830e801b) (w 0x15c194813d137a 0x1c24032816308d2 0x22a2008c045001e 0x3c0068011002e)))))))) (q (q (q (w 0x4003800b0032 0x40238080800f 0x1a005c045000a 0x24005400d8826) (w 0x1c47088c70b46 0x2600280450002 0x26d43c68cb707cd 0x94406280490e36)) (q (w 0x2da45ab8159020e 0x2b24039831913ce 0x168c004851516e2 0x236c44488c711c2) (w 0x140008007008a 0x22dc011800a800f 0x2600680070006 0x20a005ccb70089))) (q (q (w 0xfbc0368331099a 0x142433f80b30dee 0x16002800d0e12 0x1a475a85f70599) (w 0x2fc09d8c45014a 0xb7400581090fb2 0x58c039801f000a 0x2428480030e12)) (w 0xe0068045000e 0x4022800d0041 0xf0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h15 h28 h32 h36 h44 h58 h59 h64 h91 h92 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u16 := (R u32 (R u15 (R u12 Z783 12) 15) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3982,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u120 Z2842 120)⟩,⟨⟨Z291,Z4097,Z291,Z291⟩,(R u92 (R u91 Z1376 91) 92),(R u37 Z2287 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u12 Z567 12),Z1659,Z2403,(R u120 Z3292 120)⟩,⟨Z933,(R u101 Z1889 101),Z2630,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2902 120)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u85 Z1487 85),Z2335,(R u57 Z3112 57)⟩,⟨Z709,Z1732,Z2462,Z3325⟩,⟨Z989,(R u37 Z1913 37),(R u36 Z2661 36),Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1227 120),Z2183,(R u121 Z2931 121)⟩,⟨⟨(R u12 Z460 12),Z4143,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1518,Z2362,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1782,(R u57 Z2490 57),Z3498⟩,⟨Z1038,(R u37 Z1969 37),(R u37 (R u21 Z2719 21) 37),Z3898⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4047,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2219,(R u121 Z2974 121)⟩,⟨⟨Z502,Z4166,Z502,Z502⟩,(R u32 Z1557 32),Z2383,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z903,(R u36 Z1834 36),Z2586,Z3559⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),(R u120 Z2795 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),(R u121 Z2100 121),Z2852⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,(R u92 (R u91 Z1424 91) 92),(R u101 Z2310 101),Z3052⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2414,(R u120 Z3298 120)⟩,⟨Z946,(R u101 Z1894 101),Z2642,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1187 32),Z2155,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1496,Z2343,(R u121 Z3137 121)⟩,⟨Z719,Z1757,Z2472,Z3390⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),(R u120 Z2674 120),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z470 12),Z4148,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1533,Z2368,Z3193⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,Z2541,Z3506⟩,⟨(R u21 Z1052 21),(R u101 Z1986 101),(R u101 (R u85 Z2745 85) 101),Z3904⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4082,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1319,Z2250,(R u121 Z2978 121)⟩,⟨(R Z506 u76 76),(R u15 Z1569 15),Z2388,Z3242⟩,⟨Z920,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2591,Z3602⟩,⟨(R u21 Z1080 21),(R u120 Z2045 120),Z2804,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),Z2112,(R u120 Z2888 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4116,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1449 21),(R u101 Z2317 101),(R u92 Z3093 92)⟩,⟨Z654,(R u101 (R u65 Z1704 65) 101),(R Z2430 u79 79),(R u120 Z3307 120)⟩,⟨Z969,(R u101 Z1901 101),Z2646,Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1199 32),Z2159,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1504 32),Z2348,(R u121 Z3150 121)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R Z1762 u100 100),Z2479,Z3418⟩,⟨Z1016,(R u101 Z1940 101),(R u120 Z2680 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),Z2202,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z474 12),Z4153,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1545,Z2372,Z3206⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1815 u100 100),(R (R Z2562 u58 58) u178 178),Z3522⟩,⟨(R u85 Z1061 85),(R u101 Z1997 101),Z2771,Z3909⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4086,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1331,(R (R Z2271 u76 76) u100 100),(R u121 Z2982 121)⟩,⟨(R u12 Z516 12),(R (R Z1603 u79 79) u96 96),(R u15 Z2392 15),Z3257⟩,⟨Z925,(R u37 Z1874 37),Z2613,Z3639⟩,⟨(R u85 Z1103 85),Z2052,Z2826,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),Z2135,(R u120 Z2896 120)⟩,⟨⟨Z400,Z4121,Z400,Z400⟩,(R u85 Z1475 85),Z2329,Z3099⟩,⟨Z698,(R u36 Z1726 36),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3319⟩,⟨(R u91 Z979 91),(R u37 Z1907 37),Z2651,Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1218 120),Z2167,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1513 32),Z2356,Z3168⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u36 Z1772 36),Z2485,Z3489⟩,⟨(R u92 Z1024 92),(R u37 Z1959 37),(R Z2697 u100 100),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2209,(R u121 Z2943 121)⟩,⟨⟨Z484,Z4159,Z484,Z484⟩,(R Z1550 u96 96),Z2376,Z3210⟩,⟨Z896,(R u36 Z1824 36),(R (R Z2567 u58 58) u178 178),Z3546⟩,⟨(R u85 Z1066 85),Z2009,(R u120 Z2791 120),Z3915⟩⟩,⟨⟨⟨Z284,Z4090,Z284,Z284⟩,(R u92 (R u91 Z1370 91) 92),Z2276,(R u121 Z3028 121)⟩,⟨(R u15 Z530 15),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2399,Z3261⟩,⟨Z929,(R u37 Z1879 37),(R (R Z2618 u59 59) u179 179),Z3649⟩,⟨(R u85 Z1108 85),Z2064,(R u120 Z2838 120),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1128,(R u57 Z2080 57),Z2849⟩,⟨⟨Z293,Z4098,Z293,Z293⟩,(R u91 Z1384 91),(R u37 Z2290 37),(R u121 Z3039 121)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2409,Z3293⟩,⟨Z934,(R u101 Z1890 101),Z2636,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),Z2144,(R u120 Z2903 120)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u85 Z1488 85),Z2340,(R u57 Z3117 57)⟩,⟨Z711,Z1737,Z2465,Z3327⟩,⟨Z990,(R u101 Z1932 101),Z2662,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1229 u96 96),Z2188,(R u121 Z2932 121)⟩,⟨⟨(R u12 Z462 12),Z4145,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1519,Z2365,(R (R Z3183 u58 58) u190 190)⟩,⟨Z830,Z1785,Z2511,Z3500⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R u37 (R u21 Z2720 21) 37),Z3899⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4048,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2220,(R u121 Z2975 121)⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,(R u32 (R u15 Z1561 15) 32),Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z904,(R u36 Z1837 36),Z2588,Z3560⟩,⟨Z1076,Z2026,Z2796,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1132 21),(R u121 Z2102 121),Z2858⟩,⟨⟨Z333,Z4102,Z333,Z333⟩,(R u92 (R u91 Z1429 91) 92),(R u101 Z2311 101),(R u92 Z3087 92)⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1692 65) 101),Z2416,(R u120 Z3301 120)⟩,⟨(R Z957 u27 27),(R u101 Z1895 101),Z2643,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1190 32),Z2156,(R u120 Z2909 120)⟩,⟨⟨(R u1 Z414 1),Z4131,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1500,Z2344,(R u121 Z3138 121)⟩,⟨Z722,Z1758,Z2473,Z3412⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),Z2675,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1256 u27 27),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨(R u12 Z471 12),Z4149,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1536,Z2369,Z3194⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,Z2548,Z3517⟩,⟨(R u21 Z1057 21),(R u101 Z1987 101),(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4083,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u92 Z1325 92),Z2252,(R u121 Z2979 121)⟩,⟨(R Z509 u76 76),(R u15 Z1573 15),(R u15 Z2389 15),Z3246⟩,⟨Z921,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2592,Z3613⟩,⟨(R u21 Z1081 21),Z2046,Z2806,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2117,(R u120 Z2890 120)⟩,⟨⟨Z353,Z4117,Z353,Z353⟩,(R u21 Z1452 21),(R u101 Z2320 101),(R u92 Z3094 92)⟩,⟨(R (R Z670 u69 69) u79 79),Z1712,(R Z2432 u79 79),(R Z3313 u96 96)⟩,⟨(R u91 Z970 91),(R u101 (R Z1904 u69 69) 101),Z2647,Z3743⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1205 u56 56),Z2164,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),Z4135,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1507,Z2351,Z3155⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1765,Z2482,Z3420⟩,⟨(R u92 Z1017 92),(R u101 Z1941 101),(R u120 Z2684 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2203,(R u121 Z2940 121)⟩,⟨⟨(R u12 Z475 12),Z4156,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1546,Z2373,Z3207⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R Z2776 u56 56),Z3910⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4087,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1339,(R (R Z2273 u76 76) u100 100),Z2998⟩,⟨(R u15 (R u12 Z517 12) 15),(R u32 Z1608 32),Z2394,Z3258⟩,⟨Z926,(R u37 Z1875 37),(R (R Z2615 u59 59) u179 179),Z3641⟩,⟨(R u85 Z1104 85),(R u120 Z2053 120),(R Z2829 u56 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2897 120)⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,(R u85 Z1478 85),Z2330,Z3105⟩,⟨Z700,(R u36 Z1727 36),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3321⟩,⟨(R u91 Z980 91),(R u37 Z1908 37),(R u36 Z2655 36),Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2168,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1514 32),Z2358,Z3178⟩,⟨Z818,(R u36 Z1773 36),Z2486,Z3491⟩,⟨(R u92 Z1026 92),(R u37 Z1960 37),Z2700,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1294,Z2214,(R u121 Z2944 121)⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R Z1552 u96 96),Z2377,Z3211⟩,⟨Z898,(R u36 Z1825 36),Z2577,Z3547⟩,⟨(R u85 Z1068 85),Z2011,(R u120 Z2792 120),Z3916⟩⟩,⟨⟨⟨Z285,Z4091,Z285,Z285⟩,(R u92 (R u91 Z1372 91) 92),(R u37 Z2278 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u91 Z554 91),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u15 Z2400 15),Z3262⟩,⟨Z930,(R u37 Z1880 37),(R (R Z2619 u59 59) u179 179),Z3651⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),(R u120 Z2839 120),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3984,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,(R u121 Z2093 121),Z2850⟩,⟨⟨(R Z298 u69 69),Z4099,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1393 91),(R u101 Z2304 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2411,(R u120 Z3295 120)⟩,⟨Z936,(R u101 Z1891 101),Z2639,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2152,(R u120 Z2906 120)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u85 Z1490 85),Z2341,(R u57 Z3118 57)⟩,⟨Z713,Z1755,Z2466,Z3328⟩,⟨Z992,(R u101 Z1933 101),(R u36 Z2663 36),Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨(R u12 Z463 12),Z4146,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1525,Z2366,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u121 Z2516 121),Z3501⟩,⟨(R u21 Z1048 21),(R u37 Z1972 37),(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4049,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2221,(R u121 Z2976 121)⟩,⟨Z504,(R u32 Z1562 32),(R u15 Z2386 15),Z3239⟩,⟨Z906,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2589,Z3598⟩,⟨(R u21 Z1077 21),(R u36 Z2029 36),Z2797,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R u120 Z2886 120)⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u101 Z2313 101),(R u92 Z3088 92)⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),Z2420,Z3302⟩,⟨(R Z962 u27 27),(R u101 Z1896 101),Z2644,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4013,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1193 32),Z2157,(R u120 Z2910 120)⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1501 32),Z2345,(R u121 Z3143 121)⟩,⟨Z723,(R Z1760 u100 100),Z2474,Z3415⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1938 101),Z2677,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2198,(R u121 Z2937 121)⟩,⟨⟨(R u12 Z472 12),Z4151,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1543,Z2370,Z3204⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1813 u100 100),Z2551,Z3519⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z2753,Z3907⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4084,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u92 Z1326 92),Z2255,(R u121 Z2980 121)⟩,⟨Z512,(R u91 Z1592 91),Z2390,Z3247⟩,⟨Z922,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2593,Z3632⟩,⟨(R u21 Z1083 21),(R u120 Z2047 120),Z2823,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),Z2122,(R u120 Z2892 120)⟩,⟨⟨Z372,Z4118,Z372,Z372⟩,(R u21 Z1455 21),(R u101 Z2322 101),(R u92 Z3096 92)⟩,⟨Z671,(R u36 Z1723 36),Z2435,Z3317⟩,⟨(R u91 Z971 91),Z1905,Z2649,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1214,Z2165,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z440 65),Z4136,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1511 32),Z2353,Z3158⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u36 Z1770 36),Z2483,Z3447⟩,⟨(R u92 Z1020 92),Z1957,(R u120 Z2686 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2204,(R u121 Z2941 121)⟩,⟨⟨Z478,Z4157,Z478,Z478⟩,(R Z1547 u96 96),Z2374,Z3208⟩,⟨Z883,(R u36 Z1821 36),(R (R Z2565 u58 58) u178 178),Z3525⟩,⟨(R u85 Z1064 85),(R u101 Z1999 101),(R Z2777 u56 56),Z3911⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,(R u92 (R u91 Z1368 91) 92),(R (R Z2274 u76 76) u100 100),(R u121 Z3026 121)⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u15 Z2395 15),Z3259⟩,⟨Z927,(R u37 Z1876 37),(R (R Z2616 u59 59) u179 179),Z3644⟩,⟨(R u85 Z1106 85),(R u120 Z2057 120),(R Z2830 u56 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2898 120)⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,(R u85 Z1481 85),Z2332,(R u57 Z3106 57)⟩,⟨Z705,(R u36 Z1728 36),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3322⟩,⟨(R u91 Z982 91),(R u37 Z1910 37),Z2656,Z3756⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,(R u120 Z1221 120),Z2169,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R u32 Z1515 32),Z2359,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u36 Z1774 36),Z2487,Z3495⟩,⟨(R u92 Z1030 92),(R u37 Z1961 37),(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,Z2217,(R u121 Z2945 121)⟩,⟨⟨Z492,Z4161,Z492,Z492⟩,Z1553,Z2379,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z899,(R u36 Z1828 36),Z2579,Z3551⟩,⟨(R u85 Z1069 85),(R u36 Z2016 36),(R u120 Z2793 120),Z3917⟩⟩,⟨⟨⟨Z287,Z4092,Z287,Z287⟩,(R u92 (R u91 Z1373 91) 92),(R u37 Z2281 37),(R u121 Z3036 121)⟩,⟨(R u91 Z558 91),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u15 Z2401 15),Z3263⟩,⟨Z931,(R u37 Z1885 37),Z2623,Z3661⟩,⟨(R u85 Z1110 85),(R u57 Z2070 57),(R u120 Z2840 120),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3989,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1130 21),(R u121 Z2096 121),Z2851⟩,⟨⟨(R Z323 u5 5),Z4100,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 (R u91 Z1422 91) 92),(R u101 Z2307 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2413,Z3296⟩,⟨Z943,(R u101 Z1892 101),Z2641,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,Z2154,(R u120 Z2907 120)⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1493 85),Z2342,(R u121 Z3132 121)⟩,⟨Z718,Z1756,Z2470,Z3388⟩,⟨Z1001,(R u101 Z1934 101),(R u36 Z2667 36),Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,Z1532,Z2367,Z3188⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2537,Z3505⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4081,(R u36 Z151 36),(R u36 Z151 36)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2222,(R u121 Z2977 121)⟩,⟨Z505,(R u32 (R u15 Z1563 15) 32),Z2387,Z3240⟩,⟨Z908,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2590,Z3601⟩,⟨(R u21 Z1078 21),(R Z2035 u56 56),Z2799,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R u120 Z2887 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4115,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1447,(R u101 Z2316 101),(R u92 Z3091 92)⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),Z2425,(R u120 Z3304 120)⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),Z2645,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1196 32),Z2158,(R u120 Z2911 120)⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1503 32),Z2346,(R u121 Z3144 121)⟩,⟨(R u15 Z743 15),(R Z1761 u100 100),Z2478,Z3417⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2678 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2201,(R u121 Z2938 121)⟩,⟨⟨(R u12 Z473 12),Z4152,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1544,Z2371,Z3205⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1814 u100 100),Z2560,Z3521⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),Z2770,Z3908⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4085,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u92 Z1328 92),Z2261,(R u121 Z2981 121)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u91 Z1597 91),(R u15 Z2391 15),Z3251⟩,⟨Z924,(R u37 Z1873 37),Z2594,Z3635⟩,⟨(R u21 Z1085 21),(R u120 Z2051 120),Z2824,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),Z2124,(R u120 Z2893 120)⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4119,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R u21 Z1458 21),Z2325,(R u92 Z3097 92)⟩,⟨Z688,(R u36 Z1724 36),Z2437,Z3318⟩,⟨Z972,(R u37 Z1906 37),(R u36 Z2650 36),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1215 120),Z2166,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1512 32),Z2354,Z3166⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u36 Z1771 36),Z2484,Z3488⟩,⟨(R u92 Z1023 92),Z1958,(R u120 Z2691 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1280 121),Z2205,(R u121 Z2942 121)⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,(R Z1549 u96 96),Z2375,Z3209⟩,⟨Z894,(R u36 Z1822 36),(R (R Z2566 u58 58) u178 178),Z3545⟩,⟨(R u85 Z1065 85),(R u101 Z2000 101),(R u120 Z2790 120),Z3913⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4089,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u92 (R u91 Z1369 91) 92),(R (R Z2275 u76 76) u100 100),(R u121 Z3027 121)⟩,⟨(R u12 Z521 12),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u15 Z2398 15),Z3260⟩,⟨Z928,(R u37 Z1878 37),(R Z2617 u179 179),Z3645⟩,⟨(R u85 Z1107 85),(R Z2059 u100 100),(R u120 Z2837 120),Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2900 120)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R u85 Z1482 85),Z2333,(R u57 Z3111 57)⟩,⟨Z706,Z1729,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3323⟩,⟨Z985,(R u37 Z1911 37),(R u36 Z2657 36),Z3757⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u120 Z1224 120),Z2170,(R u121 Z2930 121)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u32 Z1516 32),Z2361,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),(R u36 Z1775 36),Z2488,Z3496⟩,⟨(R u92 Z1035 92),(R u37 Z1962 37),(R u37 (R u21 Z2716 21) 37),Z3896⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1305,Z2218,(R u121 Z2973 121)⟩,⟨⟨Z495,Z4165,Z495,Z495⟩,(R u32 (R u15 Z1556 15) 32),Z2382,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z901,(R u36 Z1831 36),Z2583,Z3557⟩,⟨(R u85 Z1073 85),(R u36 Z2018 36),(R u120 Z2794 120),Z3941⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,(R u92 (R u91 Z1375 91) 92),(R u37 Z2284 37),(R u121 Z3037 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u15 Z2402 15),Z3291⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),Z2626,Z3663⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),(R u120 Z2841 120),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

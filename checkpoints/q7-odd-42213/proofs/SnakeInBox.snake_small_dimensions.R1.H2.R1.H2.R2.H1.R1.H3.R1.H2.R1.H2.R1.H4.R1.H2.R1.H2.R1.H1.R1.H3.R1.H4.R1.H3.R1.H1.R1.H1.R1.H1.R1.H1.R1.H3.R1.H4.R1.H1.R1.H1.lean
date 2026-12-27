import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2637238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773776) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 1477224662940811272) (lf 130307497500845)) (node (node (lf 86321394720901) (lf 1736788) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 1744981) (lf 1153060609606910172)) (node (lf 99516071190661) (lf 1396146124410372118) (lf 1810525) (lf 3277083)) (node (lf 33537051025429) (lf 103915996946589) (lf 1843297) (lf 3408215))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 14027432133) (lf 1007715)) (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 140204578824415)) (node (lf 47832446984199) (lf 101717107974313) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 12819112091) (lf 12819325111) (lf 9445746397716005126304) (lf 3490145))) (node (node (node (lf 10134560903) (lf 116559507521576) (lf 10134560903) (lf 10134560903)) (lf 828759099802173604) (lf 14027448519) (lf 17181909208)) (node (lf 14161207443) (lf 3557187603) (lf 999917878962176150) (lf 3187075)) (node (lf 12282159239) (lf 4228358203) (lf 121510330736797) (lf 3424567)) (node (lf 2214830105) (lf 5704818693) (lf 7449927751) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 136351522422836) (lf 22541666230281) (lf 22541666230281)) (lf 3288702989) (lf 123709085573265) (lf 16846119099)) (node (lf 29139004465157) (lf 1387141674136010772) (lf 1117015867454570648) (lf 3178773)) (node (lf 119309428072601) (lf 4094124061) (lf 140202833862875) (lf 3424585)) (node (lf 1351717) (lf 127008023109831) (lf 6913040425) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 136349106503696) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1794253) (lf 138554371571884)) (node (node (lf 112710479093893) (lf 123159664394326) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 1531270608053633044) (lf 1153060608667254972)) (node (lf 117108525670533) (lf 101717107957927) (lf 68725718605909) (lf 3490077)) (node (lf 85837127663781805736230924) (lf 851282596235411612) (lf 1585320401457348640) (lf 3391835))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 14832738501) (lf 679987)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 1540282755446358038) (lf 1153061709118423230)) (node (lf 10268893331) (lf 136901614297257) (lf 139103322218715) (lf 3326251)) (node (lf 14966595727) (lf 140200551833775) (lf 15504023779) (lf 3309923))) (node (node (node (lf 13355835527) (lf 126455112319016) (lf 13355835527) (lf 13355835527)) (lf 828759099802157192) (lf 16040714439) (lf 140754200232120)) (node (lf 1220629) (lf 12550840499) (lf 123709622509781) (lf 3260675)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 8265136760400524181660) (lf 3391803)) (node (lf 2214797329) (lf 125907840311429) (lf 13208364209366475784230) (lf 3391859))) (node (node (node (lf 79790579942186610048679940) (lf 117659958689846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 1728595) (lf 1711436586065690684)) (node (lf 83417800140907063963435012) (lf 103916265447573) (lf 8255135771) (lf 3211543)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 15101321431) (lf 3244363)) (node (lf 55528894341157) (lf 126458200178887) (lf 991333) (lf 3359103)))) (node (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 5436448837) (lf 69826438094895)) (node (node (lf 9731956871) (lf 136353804124246) (lf 9731956871) (lf 9731956871)) (lf 12819243183) (lf 119311307530437) (lf 1720444884832075838)) (node (lf 7822122132367603810436) (lf 105015642841255) (lf 68725987057749) (lf 3227941)) (node (lf 121508719730843) (lf 4228341815) (lf 123710025179297) (lf 3277149))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 15906480269) (lf 2056371)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 97318390276241) (lf 119311441748167) (lf 141304359002337)) (node (lf 12282175639) (lf 136901614280857) (lf 139103053766813) (lf 3309873)) (node (lf 14966841499) (lf 4228358177) (lf 13134568224772871192612) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 139649252048936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 163831125229612) (lf 8781650092566125265038) (lf 8389615675)) (node (lf 29139004465171) (lf 12550824083) (lf 123709622509721) (lf 3416479)) (node (lf 1261025489527685140) (lf 12819325107) (lf 69825498701915) (lf 3375425)) (node (lf 10805813401) (lf 125358017388676) (lf 131407143297191) (lf 3424633))) (node (node (node (lf 84122371432581) (lf 1490998) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 6107619411) (lf 141304224768237)) (node (lf 99516071190675) (lf 828761849185206420) (lf 16846135515) (lf 3408153)) (node (lf 1270064574820999186) (lf 8389107741) (lf 140202699612375) (lf 3178833)) (node (lf 95119098552453) (lf 581701) (lf 1941613) (lf 3506559)))) (node (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 7315497029) (lf 131407143362735)) (node (node (lf 11745222791) (lf 126458870415456) (lf 11745222791) (lf 11745222791)) (lf 16040452263) (lf 119311307415701) (lf 141304358985951)) (node (lf 30238247673863) (lf 855785096552530070) (lf 68725987057693) (lf 3227943)) (node (lf 8117414157133615939732) (lf 8523341871) (lf 141302345441441) (lf 3318163))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 6376005711) (lf 137454121795762)) (node (node (lf 10403094675) (lf 2080894) (lf 10403094675) (lf 10403094675)) (lf 97318323159184) (lf 122609976631495) (lf 141304291885280)) (node (lf 118209782161559) (lf 1116994424628740248) (lf 139103322218701) (lf 3506485)) (node (lf 999903581619568782) (lf 175925887369248) (lf 125909249589412) (lf 3342701))) (node (node (node (lf 1677795335) (lf 123157382692916) (lf 1677795335) (lf 1677795335)) (lf 12483674284) (lf 6510223437) (lf 16980599003)) (node (lf 46731190542357) (lf 11363464594523139899412) (lf 136903762026649) (lf 3383707)) (node (lf 101715094462613) (lf 16845856923) (lf 69825364451415) (lf 3522881)) (node (lf 15100813465) (lf 5839052807) (lf 130857387475110) (lf 3187075))) (node (node (node (lf 756688309476966532) (lf 117661971955796) (lf 756688309476966532) (lf 756688309476966532)) (lf 12684992653) (lf 14295916691) (lf 139105067180221)) (node (lf 117110136283283) (lf 34638307680295) (lf 14967070875) (lf 3522841)) (node (lf 14698127515) (lf 95509714816837451367415836) (lf 14967038159) (lf 3473749)) (node (lf 125905424130181) (lf 581641) (lf 1639370194458083372) (lf 92368640737296))))) (node (node (node (node (node (lf 155655) (lf 125353990062096) (lf 155655) (lf 155655)) (lf 810742502202318980) (lf 647245) (lf 139104127393965)) (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 51132995510293) (lf 1153060609606910140)) (node (lf 117108257235077) (lf 1396149973036613654) (lf 53332555817045) (lf 3293467)) (node (lf 51129505521685) (lf 139100905971885) (lf 53332690051105) (lf 3424599))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 14832771277) (lf 1007699)) (node (node (lf 7674566190327676371080) (lf 126459138850916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 990910679573102740) (lf 140204578824383)) (node (lf 10256632912558071889926) (lf 101717107974297) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 10805764239) (lf 140200551866551) (lf 9445746397715736690848) (lf 3514795))) (node (node (node (lf 11208302727) (lf 117659019165736) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 14966989007) (lf 17181909176)) (node (lf 12013756563) (lf 3959873587) (lf 972895731106496662) (lf 3195139)) (node (lf 14429642887) (lf 8254890043) (lf 139103053717661) (lf 3473719)) (node (lf 53328528777241) (lf 55531042086981) (lf 7449927719) (lf 3342703))) (node (node (node (lf 1677860873) (lf 138550545711156) (lf 1677860873) (lf 1677860873)) (lf 7315267629) (lf 123709085556881) (lf 1144052860663316666)) (node (lf 46731190509573) (lf 101716973740197) (lf 6376104027) (lf 3227925)) (node (lf 6789122479188201341064) (lf 8389107771) (lf 15101321435) (lf 3457353)) (node (lf 29140078370853) (lf 118211393151111) (lf 991335) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 1794255) (lf 1957999)) (node (node (lf 112711552966797) (lf 125358687682646) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 12544200348022960848916) (lf 2089087)) (node (lf 117110136348821) (lf 105015777091751) (lf 51133398294557) (lf 3522845)) (node (lf 88521223397525) (lf 1135011022429913260) (lf 1585320401457250336) (lf 3440987))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 13221601413) (lf 13221601413)) (lf 819750800968704134) (lf 15906480325) (lf 1666398938913718322)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 1540278906820018198) (lf 1153061708313116862)) (node (lf 100615582834835) (lf 136901614297241) (lf 123709890977949) (lf 3178801)) (node (lf 10403111055) (lf 17114325175) (lf 1876069) (lf 3342691))) (node (node (node (lf 11208417415) (lf 1376296) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 13893165199) (lf 2056315)) (node (lf 15944596496403) (lf 12148170899) (lf 136903762043093) (lf 3293443)) (node (lf 18143619768341) (lf 12819341499) (lf 9298167940976811278492) (lf 3440955)) (node (lf 53328528744465) (lf 125908377182341) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 123157516910646) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 5839167571) (lf 1711436586065559612)) (node (lf 83418980732527781374738436) (lf 101716973625493) (lf 104576584825608357357961242) (lf 3277079)) (node (lf 7969822190145161576584) (lf 8389107765) (lf 140202833862863) (lf 3260747)) (node (lf 55528894275589) (lf 117661570228358) (lf 8120999977) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 6241787981) (lf 1648378493358686254)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 121510330785989) (lf 1720444884831944766)) (node (lf 1237015) (lf 100617327796375) (lf 53332555767837) (lf 3309861)) (node (lf 121506840682637) (lf 8523341883) (lf 141302345490593) (lf 3293533))) (node (node (node (lf 7231862348606289805445) (lf 125354795368476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 97318457409704) (lf 119311441748119) (lf 141304358969569)) (node (lf 14429659287) (lf 136901614182553) (lf 123709890928845) (lf 3375413)) (node (lf 855771900466610318) (lf 175926021685296) (lf 130307497435301) (lf 3178861))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 1712209) (lf 8523833435)) (node (lf 46732801122323) (lf 837769598330101906) (lf 136903762043033) (lf 3449251)) (node (lf 1261021641035644936) (lf 12819325083) (lf 53332690001999) (lf 3408193)) (node (lf 10805813393) (lf 1630279) (lf 130857387704518) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 136351656640566) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 5839151123) (lf 141304224768221)) (node (lf 117108257235091) (lf 846776247694688404) (lf 14832853147) (lf 3424537)) (node (lf 1270064576834265106) (lf 33538661785629) (lf 14967070935) (lf 3375445)) (node (lf 125905692598437) (lf 4765294601) (lf 68726792429645) (lf 3539327)))) (node (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 5167947789) (lf 140203773255855)) (node (node (lf 13892706439) (lf 1835104) (lf 13892706439) (lf 13892706439)) (lf 12819226767) (lf 990910679573217476) (lf 141304358985919)) (node (lf 47830433718279) (lf 828762948696850582) (lf 68725718556749) (lf 3309863)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 9445746397716005191888) (lf 3375457))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 101716168335525) (lf 7449747535) (lf 2039929)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 118211661586583) (lf 141304291852512)) (node (lf 12282159251) (lf 1116994424628641944) (lf 123709890863261) (lf 3522869)) (node (lf 999903581619536014) (lf 1613893) (lf 1062975421309026468) (lf 3211631))) (node (node (node (lf 13745036271621) (lf 125356405981236) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 53331750395921) (lf 16980598971)) (node (lf 29138736029701) (lf 1387141674136125476) (lf 136904298930329) (lf 3211529)) (node (lf 119309428007063) (lf 9224227824150620029082) (lf 69825364418639) (lf 3547567)) (node (lf 15100813457) (lf 56630687948871) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 756688309946753158) (lf 123159530176596) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906349229) (lf 14698602707) (lf 141304224653533)) (node (lf 86321931657349) (lf 34638307680279) (lf 14698569883) (lf 3162395)) (node (lf 14698373275) (lf 103916399665309) (lf 17114587351) (lf 3490133)) (node (lf 99517413499013) (lf 5436383241) (lf 1639378441399271468) (lf 100065222246416))))) (node (node (node (node (node (lf 141838207991812) (lf 126453501706256) (lf 141838207991812) (lf 141838207991812)) (lf 1026915284316102788) (lf 181425459019852) (lf 138554371768492)) (node (node (lf 112710479126669) (lf 138552693194836) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 1531274456545771588) (lf 1153060609606779068)) (node (lf 117110136316053) (lf 11437260579116744491030) (lf 68725987057755) (lf 3391773)) (node (lf 51131384569877) (lf 139100905971869) (lf 1585320401457348688) (lf 3490135))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 15906513101) (lf 1007667)) (node (node (lf 7674638247921714299016) (lf 1867876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719401) (lf 1761367) (lf 1153061709118554334)) (node (lf 10256777027746147745798) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3260715)) (node (lf 12819112087) (lf 17114325179) (lf 9445746396616225063072) (lf 3539297))) (node (node (node (lf 13355786375) (lf 123156577386536) (lf 13355786375) (lf 13355786375)) (lf 828755251310133384) (lf 16040730831) (lf 140754200232120)) (node (lf 14161240211) (lf 3691405331) (lf 999917878962077846) (lf 3227907)) (node (lf 14429905047) (lf 4228341787) (lf 139103053652125) (lf 3506487)) (node (lf 2214830097) (lf 125908377247941) (lf 6912794663) (lf 3482023))) (node (node (node (lf 2751602697) (lf 139650057355316) (lf 2751602697) (lf 2751602697)) (lf 4094009381) (lf 123159329751244) (lf 2072701)) (node (lf 46732801187861) (lf 101716973740181) (lf 6241869851) (lf 3277077)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 123710025162959) (lf 3162443)) (node (lf 29139809902597) (lf 127007486173319) (lf 8121016361) (lf 3506557)))) (node (node (node (node (lf 9798992004) (lf 85772107743256) (lf 9798992004) (lf 9798992004)) (lf 30239321546759) (lf 14631420108) (lf 69826438291535)) (node (node (lf 918828891648401540) (lf 126458199326806) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 1531274456545656852) (lf 69827243532351)) (node (lf 117110136283269) (lf 105015777091735) (lf 68725718605853) (lf 3178789)) (node (lf 103914654638235) (lf 1135011022429847708) (lf 1585320401323032608) (lf 3490139))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 1035923583082487942) (lf 13758931085) (lf 2056419)) (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 1540282755446259734) (lf 1148555359906676926)) (node (lf 118207768879251) (lf 101716973658265) (lf 139103053766869) (lf 3211569)) (node (lf 12819062935) (lf 17114325167) (lf 7315693605) (lf 3457381))) (node (node (node (lf 13355901063) (lf 136350717116456) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 16040845519) (lf 8523849851)) (node (lf 29138736029715) (lf 12550856883) (lf 119311441764505) (lf 3326211)) (node (lf 18143619768329) (lf 12685107355) (lf 1826911) (lf 3277117)) (node (lf 6509830169) (lf 125358554316997) (lf 131407143526567) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 125356540198966) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 6107603027) (lf 14020088513050138345532)) (node (lf 83418980840616371454885892) (lf 846777897163571364) (lf 14967087323) (lf 3326231)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 15101321423) (lf 3293515)) (node (lf 10773348923201055662084) (lf 126457663250566) (lf 827433) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (lf 10847144907794660253702) (lf 7315529805) (lf 140203773452495)) (node (node (lf 11745239183) (lf 139652339056726) (lf 11745239183) (lf 11745239183)) (lf 12819226791) (lf 117112149942421) (lf 1720444884026638398)) (node (lf 30238247673875) (lf 105015642742935) (lf 68725987057741) (lf 3162407)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 141302345474265) (lf 3342685))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 1695823) (lf 1859763)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 97318457409680) (lf 122610110881991) (lf 141304224751841)) (node (lf 100615582834823) (lf 833265998702641304) (lf 139103322218709) (lf 3391797)) (node (lf 999887088542466190) (lf 175926021685280) (lf 129757741859012) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 116560312827956) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 6510223439) (lf 8523833403)) (node (lf 15944596496389) (lf 1482805) (lf 136904298930389) (lf 3514795)) (node (lf 1261025489527685128) (lf 16845889723) (lf 69825498701911) (lf 3440961)) (node (lf 15100813469) (lf 5839118407) (lf 130857387704486) (lf 3506553))) (node (node (node (lf 92919001325701) (lf 138550679928886) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 14430150867) (lf 141304224768189)) (node (lf 99516339626131) (lf 846777897163456660) (lf 14967070931) (lf 3473689)) (node (lf 10537361555) (lf 68723570810925) (lf 17114587355) (lf 3391829)) (node (lf 99517145063557) (lf 663623) (lf 68726792429613) (lf 83572547584016)))) (node (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 7315628109) (lf 131407076245678)) (node (node (lf 13892968591) (lf 136354475212896) (lf 13892968591) (lf 13892968591)) (lf 16040583343) (lf 990910679573217428) (lf 141304358887647)) (node (lf 47832447000599) (lf 855785096552431766) (lf 68725718556701) (lf 3424553)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 8302034753247350751392) (lf 3408225))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (lf 97318121808009) (lf 7449731143) (lf 3080313)) (node (node (lf 14161191059) (lf 139654620758136) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 122609976533143) (lf 141304157634784)) (node (lf 14429642899) (lf 1116994424494424216) (lf 139103322218653) (lf 3359031)) (node (lf 999903581216882830) (lf 5704884293) (lf 129757741613220) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 6510223377) (lf 17114816731)) (node (lf 46730922074117) (lf 1387141674136125460) (lf 1008925627905638552) (lf 3178765)) (node (lf 101715631349909) (lf 1548349) (lf 12913153249393756520526) (lf 3342663)) (node (lf 88521223381137) (lf 56630687883271) (lf 8121016421) (lf 3375485))) (node (node (node (lf 756688309946753156) (lf 125358553464916) (lf 756688309946753156) (lf 756688309946753156)) (lf 15906218125) (lf 14430134419) (lf 141304224653501)) (node (lf 99516339658901) (lf 1396149973036711974) (lf 16846119067) (lf 3195163)) (node (lf 981886983818403986) (lf 139100906021045) (lf 17114587343) (lf 3539285)) (node (lf 125906229502117) (lf 565257) (lf 139104127590605) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 1179664) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 1695949) (lf 130307430383788)) (node (node (lf 95118293049477) (lf 139652204838996) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 1531274456545771540) (lf 1139548160517701820)) (node (lf 99516339626117) (lf 105015777091763) (lf 53332555816989) (lf 3440925)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 12986944728738600452128) (lf 3539287))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (lf 127005338427527) (lf 14027432077) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 136354743648356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 1540282755446358086) (lf 1153061709118554302)) (node (lf 10256777044238822162438) (lf 101717107875993) (lf 123709890978005) (lf 3309867)) (node (lf 14966595735) (lf 12819292335) (lf 194620404039779) (lf 3228003))) (node (node (node (lf 11208351879) (lf 125355600674856) (lf 11208351879) (lf 11208351879)) (lf 828759099802173576) (lf 14966972615) (lf 16711876792)) (node (lf 7748434236364146507923) (lf 12282405043) (lf 999917328870719638) (lf 3252619)) (node (lf 118209782145159) (lf 8254873627) (lf 9298167940976811344076) (lf 3522871)) (node (lf 6509830173) (lf 117111747289221) (lf 61029808136231) (lf 3359091))) (node (node (node (lf 2751668233) (lf 116560447045686) (lf 2751668233) (lf 2751668233)) (lf 7315234853) (lf 114912791199888) (lf 1711436586065690716)) (node (lf 46732801122309) (lf 103916265447589) (lf 6376087579) (lf 3293461)) (node (lf 7969822190145161576596) (lf 4094074925) (lf 140202833862871) (lf 3195211)) (node (lf 55528894308389) (lf 127008023044231) (lf 843817) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 1679437) (lf 69826438291503)) (node (node (lf 918828892453707908) (lf 1753174) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 121510599237843) (lf 1720444884832075870)) (node (lf 6641530511650192507012) (lf 101717107859607) (lf 53332555767885) (lf 3195173)) (node (lf 121506840682651) (lf 1564735) (lf 141302345490649) (lf 3178845))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 1035927981531652230) (lf 15906611405) (lf 2056403)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 122610110882003) (lf 141304359002361)) (node (lf 10268893319) (lf 136901614280873) (lf 121510733455517) (lf 3244337)) (node (lf 14966546583) (lf 1144019321196298414) (lf 59930162274341) (lf 3359079))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 16040714383) (lf 8389615707)) (node (lf 46730922074131) (lf 12282388627) (lf 136904298930391) (lf 3350935)) (node (lf 10330320810210796666888) (lf 16845873339) (lf 53332690034775) (lf 3277119)) (node (lf 6509830161) (lf 116561924366468) (lf 127008828350631) (lf 3408249))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 5704933395) (lf 1711436585126035516)) (node (lf 86321931657363) (lf 846777897163571348) (lf 14832853203) (lf 3375385)) (node (lf 1270046982634954770) (lf 8389107757) (lf 17114603743) (lf 3342667)) (node (lf 99517413531813) (lf 126458200121478) (lf 991273) (lf 3441023)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 6241755205) (lf 140203773452463)) (node (node (lf 13892722831) (lf 125359358771296) (lf 13892722831) (lf 13892722831)) (lf 11745419407) (lf 121510599237781) (lf 141304358985967)) (node (lf 47830433718291) (lf 855785096552530086) (lf 53332555702301) (lf 3211559)) (node (lf 8117288054694580748428) (lf 8523341879) (lf 141302345474209) (lf 3211615))) (node (node (node (lf 1543577607) (lf 1277980) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 5436465223) (lf 1728691)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 97318457376912) (lf 119311441649815) (lf 141304291885304)) (node (lf 118207768879239) (lf 1116994424628740264) (lf 123709890928797) (lf 3424565)) (node (lf 999903581619568790) (lf 175926021586976) (lf 129757741858980) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 117659824472116) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 53331750412305) (lf 17114833147)) (node (lf 29139004497941) (lf 33538661834773) (lf 123709622493337) (lf 3547567)) (node (lf 1261025489527668744) (lf 12550824091) (lf 69825498701903) (lf 3506497)) (node (lf 10805780625) (lf 6912925767) (lf 127008761233574) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 139650191573046) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 14698586323) (lf 139105067180253)) (node (lf 117108525670547) (lf 1499191) (lf 16846151899) (lf 3490073)) (node (lf 12550643867) (lf 68723570810909) (lf 140202699579599) (lf 3424597)) (node (lf 125906229469349) (lf 5436399625) (lf 68726792233005) (lf 85771570872336)))) (node (node (node (node (lf 9463472261) (lf 1245208) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 7315496973) (lf 139654017433774)) (node (node (lf 44533509398537) (lf 138553498501216) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 972894631594852500) (lf 141304358887615)) (node (lf 47832446984211) (lf 855784546461073558) (lf 68725718491165) (lf 3162411)) (node (lf 8117414157133615890572) (lf 11732696719070832541742) (lf 9445746397716005191840) (lf 3440993))) (node (node (node (lf 4765048839) (lf 100066832859176) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 7449862223) (lf 141303956054201)) (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 999917878962176198) (lf 3162371)) (node (lf 118209782145171) (lf 1531963) (lf 139103053717709) (lf 3408183)) (node (lf 1318945) (lf 6778691653) (lf 1892455) (lf 3285391))) (node (node (node (lf 1677795333) (lf 1474612) (lf 1677795333) (lf 1677795333)) (lf 4094042157) (lf 12396644407632502292496) (lf 17114816699)) (node (lf 46732801155093) (lf 1387137825643986964) (lf 1117012018962530456) (lf 3244301)) (node (lf 119307280490633) (lf 4094124085) (lf 123710025195735) (lf 3408201)) (node (lf 123705863938201) (lf 12027736550504854511622) (lf 843877) (lf 3391869))) (node (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 981902380739747986) (lf 141304224522429)) (node (lf 117108525703317) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3244315)) (node (lf 1286173) (lf 139100906021021) (lf 9371954918371161194702) (lf 3359063)) (node (lf 125905692565637) (lf 663561) (lf 139104127590573) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x129a460c3d7094d 0x20e21edc3db0aa6 0xd741b486870a86 0x1ac038800c9187) (w 0x231e3e9879e918b 0x232e2c488c98de6 0x41c0fd838105e9 0x233e1638318919b)) (q (w 0x234608381f505e9 0x12a2469c64d0d25 0x188c24248d588d6 0x188c34948d78cce) (w 0x1b643bf84ac91b3 0x23760aa88db8dde 0xaf446fc0df05b9 0x238e2bb84be91c3))) (q (q (w 0x1cf2472c7eb0efd 0x23a637788e78fd6 0x23ae15e815105fe 0x1f843ef48ed81be) (w 0x1752478c79d11df 0x4740a848f38c6a 0x7dc0f7860691eb 0x18dc24a842b05e6)) (q (w 0x23c04980a491ef 0x18bc3524093881a 0x23ee47286ee91f3 0x189417f48fd8952) (w 0x1fbc3a288ff8d26 0x1e0c3c286d30daa 0x15b42b1840c9203 0x241631484a89207)))) (q (q (q (w 0xbc483c0f70019 0x1272484c49b093a 0xbfa485c6810c5e 0x195c340490d857a) (w 0xb4416783ae921f 0x244e23584869223 0x3248ac1330981 0x1fa248bc0f10202)) (q (w 0x4bc00649198fd6 0xb7248ec1291237 0x18a41b4891f81ae 0xb3c166817c9243) (w 0x2496357890e9247 0x5aa493c32f0c8d 0x1f84382492983b2 0x1fa43f587cc8e0b))) (q (q (w 0x41424e492b8c7a 0x1dfc3f58772925b 0x1cdc3e98706925f 0xb6616c81891263) (w 0x1d9a499c7e10ea5 0x195c34249358fb6 0x24e63f5879a926f 0x24f62c5893b8fd2)) (q (w 0x1f1e36c87c70c55 0x190249fc1d902c9 0x1f4c39b49418d5e 0x251647387329287) (w 0xc624a3c3ab0639 0x1f843ba49498756 0x1dfa4a6c79d1297 0x253e25389399272))))) (q (q (q (q (w 0x1d5c4a8c7a30f41 0x1cd24aac58b12a7 0xd1c0b949579266 0x1f4c3bb434789d2) (w 0x624245870709d3 0x25662b484c08917 0x129c4adc6230d1d 0x257e32b868292bb)) (q (w 0x1d424b0c3970d25 0x1ac449b49638fd6 0x1bf63ed86fc92cb 0x1d42091c6e90245) (w 0xedc17e896791ce 0x139c272858692d3 0x139e0f7825889cb 0x25ae41481051059))) (q (q (w 0x6d24b6c1d102c5 0xaf416f496f83a2 0x2184082888292e3 0x1c2636a870892e7) (w 0x1e8431e86d50fa9 0x1c9c3cc876c92eb 0xc6a4bbc251080a 0xb2c1774979843a)) (q (w 0x25f607c800c92f7 0x14044bfc35d0d09 0x94436787289303 0x1cd43f087ce8e53) (w 0x26164b889838c7a 0x129a4c3c4750939 0x87418e498991b2 0x263610e80509317)))) (q (q (q (w 0x24524c7c3850d09 0x3fc42a49918af6 0x12724b5c96b01fa 0x150420649938a86) (w 0x1b3c37649958a5e 0x265e13682588ddb 0x1ce24ccc7e10e69 0x26763bd899b8f46)) (q (w 0xaf44cfc48905be 0x268e4a6858c9343 0xbba4d2c21f0bb1 0xe8c12c49a7870a) (w 0x258e4b187e88747 0x1dea4d1c9a30919 0x1abc32149a98f46 0x26b619786429357))) (q (q (w 0x1d544d7c7d30fa1 0x12244a587ce9363 0x13124d9c46b0c7a 0x1fac3d749b58ad2) (w 0x26de32986928f5f 0x13fa4dcc6370635 0x14c420649bb8cb2 0x26fe3148488937b)) (q (w 0x263a393c72704a1 0x5e40da49c18a7a 0x2716214840c9387 0x236425449c789da) (w 0x4dc096800c9393 0x2736368873e9397 0x269a4e7c5190311 0x4ac00649a7858e)))))) (q (q (q (q (q (w 0x95c16949d1826a 0x27564b383b493a7 0x275e36c873d0601 0x250c3f149d98e66) (w 0xddc33582dd13b7 0x24224eec0d70a32 0x1f4c3f149df932a 0x278e4ed866a93c3)) (q (w 0x324bec10d12f9 0x152a4f2c10301e6 0x12744ef83c709e2 0x271c24e49e7893e) (w 0x27a64f289c7893e 0x95c27b86990cc5 0x23160ba88c493d7 0x279c4f6c6ad0d71))) (q (q (w 0x12f409e800d021a 0x239c3ee49e788ea 0x11d44f484c093df 0x264431786ac93d3) (w 0x27bc17e49f18af6 0x27be32683970cd6 0x27ce40883251025 0x27cc195833110a5)) (q (w 0xb4c339863893e7 0x27a40ac812d093a 0x15344b049e988ea 0xbf408986250982) (w 0x1b6439e87e90606 0x27d61cb83b70ea2 0x324fbc39705f9 0x27ee07d89f981de)))) (q (q (q (w 0x27f61cb89d505f9 0xed4499c9330fbd 0x280607d816c93ff 0x280e38e87d30ea9) (w 0x15fa502c42b0c11 0x6ec0d9844709f2 0xda40e389fc89f3 0x282631482dc940f)) (q (w 0xbc505c0b70019 0x13dc24d849d0982 0xcd2506c47509e2 0x24d43dd4a0f8612) (w 0x277a508c613080a 0x284e02783eb08ea 0x1b543f787851311 0xbf43a087450da6))) (q (q (w 0x1e0a4c4c3970aaa 0x285e3f78a158fa6 0x18943148961094e 0x1d824c4c5551312) (w 0x195c35247618fa6 0x1fbc3e987409433 0x287634982fd1437 0x1b12032c0650fe9)) (q (w 0x143918a1f8f96 0x16e413b86089443 0x9dc1244a238b6a 0xbd2512c60904e2) (w 0x16dc2dc867d0932 0xe0c12c4a2783ee 0x28ae1778a2986fa 0x10140028a1f0ed1))))) (q (q (q (q (w 0xc641aa8662943f 0x198a516c2cf0c72 0x18c43564a2f86b2 0x18e434d83189463) (w 0x23c43354a33859e 0xbc251bc58d146b 0xf2c5114a3989ce 0x28f609d800c9477)) (q (w 0xbc251fc2bd05b5 0x15542534a41858e 0xd5c1a881bc9487 0x25a61cb8968948b) (w 0x291e0bc853109fd 0xeda524c2c904b1 0x17f42db4a4b872e 0x293e32d8638949b))) (q (q (w 0xaf417e4a5185a2 0xdfc1c3825894a7 0x26f62a289bc94ab 0x6ec0da8353075d) (w 0x1b3636786cc94af 0xbd2367c2cb018d 0x9c45024a5986ba 0x7dc2db82490b72)) (q (w 0x9cc12c4a5b865e 0x233c17882ef0742 0x3d40064a5d858e 0x2986166863894bf) (w 0x16d2531c1ff0b71 0x299e2428a658776 0x1e12534c79d0b11 0x29b63a28a6b8f46)))) (q (q (q (w 0x25ea507c2e3141d 0x3d44d3497b81ea 0x29c6166825894df 0x234a539c107134d) (w 0x1fbc2c4866b0762 0x1b64369879b0fba 0x11ac253877f0f06 0x199a3c1c5110c9a)) (q (w 0xe5c5294a758c9a 0x29e61cb8a1c94ef 0x121a53dc6590c71 0x190253ec51301ca) (w 0x23c42c64a7f89ba 0x2a0e3ee866a9503 0x16244a9c9530769 0x253e4a78588950b))) (q (q (w 0x2a1e39c836b11c1 0xb72544c1cd0b11 0x11ac2534a8b86d6 0x190425a84dc951b) (w 0x2a462408581151f 0xdac4ffc9ff0cd5 0x2a4e288885f039a 0xb7454ac9570769)) (q (w 0x2a6625284dc952f 0x190c115832f1525 0x1aac325838f052a 0x17440278a910d4a) (w 0x28d42c44a91903e 0xc2c54786aa946b 0x1622547c4810b02 0x2a3c3214a939272))))))) (q (q (q (q (q (q (w 0x1a92547c5d11522 0x12d43204a91896a 0x132c3204a9b8d56 0x1cf45298870953b) (w 0xdac1da87510db2 0x190c197885f039a 0x2a7e027822b0412 0x2a7a550c44707d5)) (q (w 0x1aaa54fc38f052a 0x13c54f8aa39542 0xc2c3214a9f894a 0x13c2528a9f1546) (w 0x220254fc81f0ba2 0x197c12c4aa5953a 0x2a7c552888e954f 0x24cc3344a8f951e))) (q (q (w 0x2a7e53683009267 0x2aa608e82bd095a 0xf4c555c98910e1 0x201a557c209155b) (w 0xa8c1dc4ab183a6 0x2ac655888369567 0x162c2c4845d0a32 0x28bc31c4ab58f36)) (q (w 0x1dfc2538469145f 0x111c0de8ab50db2 0x19941e983eb0816 0xfac225858109f2) (w 0xc2c1878309039a 0x173c0278555155e 0x23bc3784aaf911e 0x2abc45c4ab58cde)))) (q (q (q (w 0x2ade55688b8955f 0x55c37cc6d70df1 0x2abe5528aae9573 0x207a55dc5730981) (w 0x2abe3218a8f155e 0x121255ec3bf0919 0x3644144abf877e 0x2b0627487e29053)) (q (w 0x17c41dd8667091a 0x121a561c5b70b72 0x1f8c3bd866b0c46 0x1cdc39c86d30daa) (w 0x14441b588e1158b 0x2b1e4d6885f01be 0x21b43f289a91579 0x19341b58ac30cd6))) (q (q (w 0x190c11d8ac710ee 0x37c10f85110b9e 0x12563c9ad10be 0x22aa362c6c70d8a) (w 0x18940f081e71586 0xdac56282dd05c2 0x1ddc24346c78a22 0xb743f186290da6)) (q (w 0x21423bbcac50cd6 0x2a3c56385cf0d8e 0x1b1e557881f01be 0x11ac243892f1485) (w 0xb7c31484869587 0x232e46581569593 0x1444565c36b0eed 0x1934557881f01be))))) (q (q (q (q (w 0x13f406346c78d8e 0x80431c800d0cc6 0xcd412b82e305d6 0x13f632186650456) (w 0x212a566c32510bd 0x2b464528acf8bda 0x94c2db8a050b71 0x1994027822b09fa)) (q (w 0x2b4e0bb81b689fb 0x12c425b8acd09f9 0x1604240864109ba 0x207c56386c715a2) (w 0x190c2e78a8f155e 0x1b1e2aa878289fb 0x2b2a3c1c0310405 0x1ca43e14a8f81be))) (q (q (w 0x1eec3ed86c2958f 0x4642ab8613000a 0x2b2e18189610d22 0xc6256ac4190ccd) (w 0x2b661128ad794e2 0x341e784091459 0x28b62da85b70062 0xbb256dc0c90919)) (q (w 0x231c38e4add858e 0xd5431c471d8b1a 0x89412c8ad9059a 0x1d1e36b8746918f) (w 0x234456fc2cb0019 0x86c12c4ae185de 0x2b962c086b895c7 0x1a2c27e8ae78cca)))) (q (q (q (w 0x12dc2588a2c95d3 0x37c4b84a2d8c8e 0x1b5e36b873a95d7 0x199a39dca2104a1) (w 0x7f456e4a218be2 0x2bbe21583ce95db 0x296c2db85b9004a 0xc945164a5b83ee)) (q (w 0x18e433182570456 0xf3c23e82cb0812 0x16d42db8031001a 0xc945204a2d809e) (w 0x117438e823895e3 0x73403388070556 0xa3c052884b0e3b 0x197c12c8af3852e))) (q (q (w 0x10842168639145a 0xf3c03c847d0596 0x7840fb81fd001a 0x8242da85b70062) (w 0x10945794a2d809e 0x197c30482590862 0xb2c31c88b90412 0x804006807908fa)) (q (w 0x199402781e103fa 0x8ac129860895e7 0x10ac1e7802f15e2 0x28b452d8af30b72) (w 0x16e2516c665009e 0xb7252dc1e10776 0x2bce3128ac5958a 0x2a3e547836b01be)))))) (q (q (q (q (q (w 0x28b442f8af58a22 0x120440f85cf15d2 0x2a3c40f4a2d8a22 0x1c8c1284ae98a22) (w 0x1bc41ff81568e47 0x12344d187750da2 0x14444528af7877e 0x2b042434af9839a)) (q (w 0x2bf62f688a495f7 0x207a3b4c7690809 0x96257cca2d15f2 0x2b841bdc38106f6) (w 0x7d456f4ae1865e 0x20da56fc2f505de 0xd3c51c4aff86f6 0x2bfc56f4a398c62))) (q (q (w 0x2bfe027821b065e 0x1f7c24286230cd5 0x212a580c6d10eea 0x2bfc5684b0380ce) (w 0x2be442f80d90192 0x28b640f8a2d15d2 0x2ba645486af1155 0x22e457cc6af116d)) (q (w 0x195c548864095ff 0x2a4657f88b9116e 0xe144c7863105e5 0x15d40bc84fe960b) (w 0x17445484b078cba 0x2c2630085b69523 0x3412c847d14a1 0x268a528c1f903e6)))) (q (q (q (w 0x1f8437849a38a26 0x9cc1014b0b8e6a 0xf3c214868905ce 0x283a586c5b50062) (w 0x17f45864a0f8476 0x18e432c840d15a2 0x190c11d8481141e 0xf842e786410962)) (q (w 0x1dd44df82de961b 0x1bc43688b0f8e6a 0x19c42f80df02ae 0x16d41dd884b1623) (w 0x7342e7832515a2 0x2c4e40f81e10476 0x108421680790149 0x16d457e4b158062))) (q (q (w 0x27d41558807162a 0xa3c42581cd10e2 0x1034589822b052e 0x173c02786390cb2) (w 0x18fc5168a9107c2 0x824586823b141e 0x16d456849f5903e 0x27d423e800d0062)) (q (w 0x27d611d85cf009e 0x11ec20685fd15a1 0x283c4fa86710c72 0x2c341f085cf0476) (w 0x1e6011807893eb 0x18e2507c27305dd 0x231c338822b13a6 0xc40ff85b50402))))) (q (q (q (q (w 0x9dc53249d38012 0x78457e82031622 0x20dc289871c94cb 0xa5c14780f5162a) (w 0x8ac2da82ef081a 0x231c33886750cb2 0x299416581fd0c72 0x73457e89d3001a)) (q (w 0x173c02782091096 0x2c340f083e1103e 0x27d432384b1096e 0xb2c527825893a7) (w 0x27345874a4f83de 0x293c42f80df14a6 0x29441cb88a5077e 0x87c0f0820910e2))) (q (q (w 0x25144fb49cd8436 0x32527c2bd15d6 0x27362e7804f139a 0x293e4388a4f10bd) (w 0x274c10f89cd03ea 0x7844fa86470962 0x207c5168a910412 0x274e06f82de939b)) (q (w 0x1a424fac209149d 0xefc14384890c46 0x1c3439581ed055a 0x18c00286bf0d82) (w 0x1fbc0ab83b7002a 0x1b4c37787510ee6 0x1d0408c81150db2 0x27dc47683670e7a)))) (q (q (q (w 0x8c41cb82bd13fa 0x82443881cd01be 0x28b4548821f13ea 0xbb23a0c85f103e) (w 0x27dc1da82bb06ba 0x1b64369873d0eaa 0x1fbe1cb86ef0de6 0x36456f8385106d)) (q (w 0xb2431c49f58192 0x201c15882590cb6 0x55c02980630492 0x12c40e687ef13ea) (w 0x1d04197864710e2 0x2a442e7804f0412 0x87c4e6881f145a 0x19d431c47418436))) (q (q (w 0x1f143b1467585da 0x20a606f88288ec7 0x27d632d8a450c71 0x2582061c0c305a5) (w 0x1cf43f489f70c4a 0x1e6c527c6d9148b 0x1fe2528c1cd0b16 0x2b72532c1bb03a6)) (q (w 0x5dc1ad4b0d864a 0x19c03187f8961f 0x2c46464858c8ff3 0xc944674b1382ae) (w 0x2c5e2ff85b6962b 0x2c662068a4d15a1 0x2c6e18486390cb2 0x212c4638b1715f9)))))))) (q (q (q (q (q (q (q (w 0x2c6e1f085cf1636 0x2bf258cc47b1631 0x212c31c86710b6e 0x2c7632086470612) (w 0x2c6458e84b71635 0x55a58dc3e10b9e 0x2c7606f8a5311d2 0xaec0648a5913f9)) (q (w 0x217c3f7867502ae 0x7341cb8067163a 0x82432188711096 0x20dc4de8b048ceb) (w 0x2b2a3f7c0c901b2 0x18a416284890782 0x1fa43ba89f70c4a 0x1bc436c86d10e7a))) (q (q (w 0xe5c3f781570dde 0x19c4388335039a 0x8242df863f1096 0x13c115828107c2) (w 0x27343a08b1b0cea 0x173c40f8a2d1522 0x1fbe31286928ceb 0x140c50f4a5993ee)) (q (w 0x162406780dd0232 0x1bbc3cd815702aa 0x116422a8a450db2 0x552528c1cd14a2) (w 0x44c565c30311d2 0x19c528854d0982 0x21c442581cd072e 0x2a4458d82090cea)))) (q (q (q (w 0x207c4e68741145a 0x173c4e687411632 0x252c378467587c2 0x124e6c4890e83) (w 0x22da35fc6c10d7e 0x121a33aca2d0cea 0x1bc4360c6d10eea 0x1bbc0e68154945b)) (q (w 0x474255877f0db2 0x2a46289848694a3 0x21d4321839715fd 0xcbc033884e960b) (w 0x1b543a28303160a 0x21d408e84ab0f0a 0x2c16235820907a6 0x2c34177802d14bd))) (q (q (w 0x297e163832506f6 0x191a58ccac315fd 0x16041928b1b89ba 0x294258ec6750902) (w 0xf4c58e8875160a 0x19d4449846b103e 0x2c16472873294a3 0x11ac08e8aeb0956)) (q (w 0x22fc57f86aa963b 0xf4c2538a430a9a 0x19c0ab4b1f8ba2 0x1dfc36c86ef1643) (w 0xc2c42781cd163e 0xf4c58e8875043e 0x12aa58ec0df08d6 0x11ac08e88f511f6))))) (q (q (q (q (w 0x1b443788b20963f 0x16e41dd84890eea 0x87c42781e71152 0xf4c0e68b1f10ea) (w 0x78406f846b0b9e 0x224c5288863163a 0x22a2528c81f0cea 0x2c760f081e70b72)) (q (w 0x12042c08a511635 0x144c2c44a518cea 0x2c8e54f84aa9643 0x12b2592c11d057a) (w 0xeac3564b278226 0x19ac13489769653 0x189416183950cce 0xc0c2a9854f0822))) (q (q (w 0x12142c4858d0602 0x1dcc3cd87dd0e8a 0x1dfc3c286d90daa 0x11ac288811d0956) (w 0x82443886d5839a 0x2dc519478587a6 0xbbc016800d017a 0x28ce1638325161a)) (q (w 0xed4089838f1629 0x1b44378875302a2 0x2522595c4870eea 0x11fa596c2c7064a) (w 0x18e435680c109ea 0x9cc5968315154e 0xd7459580c915e2 0x217c24082c71466)))) (q (q (q (w 0x17440278785044a 0x734288846b0b9e 0x3641b88b2a862b 0x21dc1128a5f107a) (w 0x73436a831510ca 0x1444027820907a6 0x1d040a8431588d6 0x1b1c18a44f5890e)) (q (w 0x29a218acaf507a6 0x223a36ac6d10a9a 0x19d452884fd062a 0x2b841154315903e) (w 0x28ce1dd84848f0b 0x2bfa528c11902a9 0xfec2c54a5f8cca 0x1dcc3cd81570912))) (q (q (w 0x290c3bf86d90dde 0xf4c2358a5f0aaa 0x1032534c0df039a 0x1f4c3794ae182f2) (w 0x5443e9c7550de7 0x223a596c3b71657 0x29cc0064a6994d2 0x13c192883714de)) (q (w 0x29bc5568afe94df 0x29a442f86650412 0x29a640f8675062a 0x29be2aa8a931485) (w 0x29a428980d91631 0x207c18a866507a6 0x12341fd858c862b 0xc544474a6982ae)))))) (q (q (q (q (q (w 0x195c35343158cea 0x2ab62358a4294e7 0x29fa58cc38f0605 0x16042408675062a) (w 0x19d61f0888e862b 0x13c33a8aa507d5 0x8945398ab7062a 0x2a962e88209052a)) (q (w 0x29541a6827b0711 0x18e424786850d02 0x184c1c98ac6891f 0x2ade3478693051a) (w 0x162c06b845d1561 0x1b64377879b02ae 0x96412d8ab70fd2 0x6f4247864b0cb6))) (q (q (w 0x212c2aa80670376 0x112c22388b910be 0x16fc26e83eb086a 0x129432085cf0b02) (w 0x29cc184830f064a 0x13c552822b0616 0x207c0e685d10c86 0x2a9602f8156891f)) (q (w 0x2aa450c85551171 0x21c442f83eb088e 0x87c19784a507a6 0x17440278209091e) (w 0x223a247c643103e 0xc5424788810996 0xaf4180448f8c82 0x2ac618a88809553)))) (q (q (q (w 0x1272563c555111d 0x1032597c0c90a02 0x12742148b318a5a 0x14fc5984b33893e) (w 0x34017849b1663 0x11d42608b33016e 0x2b1c02783e10996 0x11d42604b358a9a)) (q (w 0x191c187888f166f 0x9643388a609673 0x290c47d81549677 0x18e456c84690226) (w 0x96432d82cd0742 0x74c0cf4b3d844a 0x20dc4038a550106 0x32406b845d0a02))) (q (q (w 0x1e6c0ab858b0b12 0x188c55b4b3f8dde 0x1b643bf87e91486 0x2cf43f4c25b167e) (w 0x734425885f00ce 0x132c1f58435111e 0x13c2df83d30c7e 0x123c5588b350b9e)) (q (w 0x2ade112821f103e 0x1e1a3f4c1cd0fd1 0x20dc52180d71572 0x9644fa817708d2) (w 0x19c0e681bd0fd2 0x112c223884b10be 0xf4c25283eb086a 0xf1456847e98b7e))))) (q (q (q (q (w 0x1964339840d0936 0x223c22384b90c72 0x173c02787e91672 0x207c2478ab1166a) (w 0xc2c1878225043e 0x1fa655b86470612 0x1d441da836910bd 0x21c41cb8a450db2)) (q (w 0x82459a8837039a 0x242423a888e93eb 0x2aac02789f50a86 0x1fa4558820907a6) (w 0x262444749f5903e 0x132c522c3d310e2 0x2ac410487e913ea 0x1fa6247866515fe))) (q (q (w 0x86c1978a2915bd 0x132c23a8b3293eb 0x27dc4384ab787d6 0x18a43cd86d90e7a) (w 0x14040e68a6f0b12 0x2ae61e9888f0aaa 0x11e400683cb15f9 0xc9455c849d0946)) (q (w 0x824027897d0c8e 0xf4c1128aaa9573 0xb1c5154b338412 0x18fc5998a2b8456) (w 0x2adc1f0888f1572 0x1fa452f804f12fa 0x8c440f848f1562 0x123c4fa884a891f)))) (q (q (q (w 0x13c55887e912fa 0x1284012800c891f 0xbc412486370596 0x25f456f81ef04de) (w 0x2ade23c800c8fd3 0x25f4178863903ea 0x1e142a587e91492 0x132c1f584070816)) (q (w 0xcbc56f86471472 0x25f42e7821f0436 0x1e6c2c44785809e 0x12ac31483008fd3) (w 0x123c3c2884a9573 0xf2c2dc4b338b02 0x2ce631889ec966b 0x2ae259ec6290955))) (q (q (w 0x55255cc73d0efe 0x1b643778b3f80ce 0x223c0e6811d1572 0x2ccc40f820907a6) (w 0x6360c681bc9683 0x2d061128b4110e1 0x132c23a89df0719 0x123c0278b4107c2)) (q (w 0x13024efc25704a6 0x132c23a89c713ce 0x17442c083e1153a 0xa54027897d091e) (w 0x18fc55788b6938f 0x324f3c48f062a 0x11e41798aaf8062 0x25f424e84a30c6e))))))) (q (q (q (q (q (q (w 0xb2c55784a09683 0x279c17782f50c6e 0x277c027897d1682 0x190c59c82ee9683) (w 0x2a40c980a49687 0xbcc0f080790e3a 0x2d0c4f386411672 0x8245a085010a96)) (q (w 0x1e144be881f0ba2 0xa5c5998581091e 0x101c4ef828f052a 0xfac22384410816) (w 0x55203cc04f138e 0x8e20c9c3b90fa6 0xd2c4f642399406 0xfac2238259069e))) (q (q (w 0x191c17782730996 0xc941638af10c86 0x25f43c280790456 0x123c2e8804f0b02) (w 0x1c7608e8ab880f3 0x22023c2c39713fd 0x1e1203cc31500f2 0x1f7c33343158c9a)) (q (w 0xdac33447858da2 0x271e06d815692fb 0x13024efc9d514a5 0x279e2c481130a9a) (w 0xfaa4f6c1750331 0x1a2c57249ff809e 0x18943354a03891e 0x1cd43ef8ae585ba)))) (q (q (q (w 0x1d4c1da4b338da2 0x1cd435686d1071e 0x7344ee82dd0c96 0x1cd25a0c0d706d6) (w 0x73416e8b410daa 0x1b5628c80d706d6 0x284a37dc7d90df5 0x277a509c9ff0996)) (q (w 0x1c7433a49df86d6 0xf4c33587dd0db2 0x1c76124884a8ceb 0x14c0f082370546) (w 0x1d440aa82db0772 0x2ae436c86ef0e66 0xdac0e682bd023a 0x1404484863f111e))) (q (q (w 0x1ab4317864b0cea 0x8241e989df071e 0x73455885d1009e 0x111c1f0836b103e) (w 0x123c2c08a130d72 0x19d641b88711562 0x132c23a89e70601 0x1b4444a873d0f3a)) (q (w 0x1ccc39a8b250db2 0x1b544ee82dd0c46 0xdac33a80d70a32 0x2ac42e8820907a6) (w 0x73443882bd1406 0x266c16e4675903e 0x24260a886d58dee 0x19d6501867515fd))))) (q (q (q (q (w 0x266e25689390b15 0x12842f683cb1151 0x248c006818f0316 0x13e40de8637059e) (w 0x22a20c5c5810632 0x124400685ed14c6 0x198c12c863908f2 0x191c0c583110742)) (q (w 0xf2c251418b809e 0x55c2f680c91152 0x1dfc28086d90dde 0x11e45218a6f001a) (w 0x28bc03383d308d2 0x18fc1858309037a 0x155446e81130316 0x111c0338af915fe))) (q (q (w 0x13c1e9840b0896 0x7341128ab10b9e 0x19d410f884f103e 0x13c1f5848f1126) (w 0x2c741e288a88317 0x1b4439a82e10bda 0x55c50686f1081a 0xc241b480d70c72)) (q (w 0x284c32380671076 0x62c1f084cb08ea 0x123c2e7804f109e 0x73433a821f1562) (w 0x17b4419418b903e 0x126c41383c51153 0x103451a85010a32 0x15343258a0d1426)))) (q (q (q (w 0xc3c18484c10c72 0xf8426584750c8e 0x87c55885cf009e 0xdac40f81cd0cea) (w 0x13dc2bf49238316 0x6f234cc4470d32 0x1274017800d0172 0x8dc53240b9809e)) (q (w 0xee42c682e1013e 0x1d4c3ce873702ae 0x1f8c36886d30de2 0x14042a5866b0fbe) (w 0x8de1b581cd0b02 0xc2c11b80b90935 0x198a05cc647061e 0x231c18c82550d36))) (q (q (w 0x223a11bc6310c5e 0x1cd416e86290956 0x1bc436c86d10efe 0x8dc08981510dde) (w 0x173c1e980b90c7e 0x192c317836b039a 0x102c20385810d32 0x62c49189ff0896)) (q (w 0x123c5588675043e 0xf2c51e40b9903e 0x18bc28084a115a2 0x55234dc64b0cd6) (w 0x1b4437886d39606 0x734089869b0fbe 0x63c0dd469b86d6 0xc2c24e854b037a)))))) (q (q (q (q (q (w 0x32434d82370c7e 0x101c205844b0172 0x1604317869913fe 0x2ac424785cf009e) (w 0x62c40f8675043e 0x2ca435c40b99246 0x17b4445418b8b02 0x174405c818a831f)) (q (w 0x2e633a8447091e 0x62e23c82cf0c71 0x3dc11bc175018d 0x1a6623c82cf0ceb) (w 0x2e603c80b910bd 0x123c05c84fd116d 0x123e54e83ea8173 0x1e41f5892310bd))) (q (q (w 0x13c55880b9091e 0x1f9439c8ae480f3 0x215c1f089e88173 0x1abc12b88651312) (w 0xcc419988630456 0x191c320832b13e6 0x13c1e9820909b2 0x13f603c81490b9e)) (q (w 0x1e434dc33110bd 0x223c5558afe8da3 0x27d4515822509a6 0x245c32383d30412) (w 0x2bfa36cc079009e 0xf4c10488751312 0x18e4095847e8e6b 0x9641a5834f119e)))) (q (q (q (w 0x89457882ef04e6 0x1b644498735058e 0xfac205885f122e 0x13c368864709a6) (w 0x13f627e80790b9e 0x111c50c898910c9 0xcc41f5886310ae 0x190432184d313e6)) (q (w 0x13c1e9820909fa 0x13f603c81490ba2 0x2b0a36cc0c508fd 0x1cde07287358a26) (w 0x151c45f81991076 0x197c1ac88851126 0x1dfe2c0865b069e 0x218e19584d30c8d))) (q (q (w 0x1c405148c780f2 0x2c5c23f8b3a9247 0xf3c01880090b6e 0x11fc31c43cd879a) (w 0x80c166800913bf 0x16e433885ff04b2 0x1cdc41949e78b6a 0x209a39bcae91116)) (q (w 0x1cd445c488b8bda 0x74439ac88b01ca 0x279c357888f114a 0xf4c45b8407079a) (w 0xfac20582d5044a 0x1e427e821f118e 0x223a445c04f0b9e 0x96404387370e6a))))) (q (q (q (q (w 0x58c18986390efe 0x9e195801f004e 0x18e4188831309f1 0x29544fd819f0ce6) (w 0x1cd439b477f809e 0x9c447877f0e6b 0x1604004847f1116 0xf344f386af0896)) (q (w 0x102c1e988b7080e 0x1e4463804f07d6 0x13f416a821f044a 0x5d44b740278b9e) (w 0x2744006888f0e6a 0x1abc1e689e7004e 0x101c11282d5116e 0xfac22584470816))) (q (q (w 0x87c2e788c7009e 0x220403c83d309fa 0x9e03c832b0c86 0x9c1e6c4d90c8d) (w 0x6ca013c0790656 0x1cd616a86390186 0x192c43882bd14f1 0x1cd62a682090e6a)) (q (w 0x1cd239bc7830b69 0xa5c12b84b9097a 0x12e6027822b052a 0x12e448a84bb0375) (w 0x13c1158297052a 0x191c199864115fe 0xda441b44b989a6 0x21c40e882bd13fa)))) (q (q (q (w 0x82425c8aff037e 0x1e42e784d30c82 0x291225cc02709fa 0x1cd625c80270412) (w 0x1cd457f8a191171 0x13c25c83eb088e 0x23140b244b98ba2 0x6ce40581330366)) (q (w 0xaac0d94735839e 0x13c4fd8735076e 0xf4c4c48893072e 0x29dc39e87eb0ea2) (w 0xaf450341b38412 0xedc155880a8e6b 0x20ec0d981bf03ba 0x213c14b82950e6a))) (q (q (w 0x191c3a883330456 0x224c39e84d30fd6 0x8244c4839714ee 0x2bfc43a804f07a6) (w 0x9c25c84fd00f2 0xa5422381ba8367 0x56c11583eb052e 0x190419984d302c2)) (q (w 0x1e402781b30c86 0x3945624027804e 0x8244c441b386ee 0x2a5416d44b987a6) (w 0x198c36c863889fb 0x13e40da83530186 0x1cd657380268db3 0x18e239ec3330799))))))))) (q (q (q (q (q (q (q (q (w 0x2a821acc35906ae 0x1e842c644bd897a 0xee43ab87a308ba 0x74436c477f8556) (w 0x2c8c0d98113107a 0xb5433283d30412 0xaf4443889508d6 0x1e8c05c46d990ee)) (q (w 0x2e653e80e50ef6 0x1dee20289350f2d 0x248a3c1c2970141 0xd341c547978102) (w 0x202e03a800c8717 0x3448e81750369 0x111c220844b0f2e 0x20dc40383eb109f))) (q (q (w 0x13c0df81c7039e 0x44c255487780f2 0x11ac28880b89117 0x213c41b40b986d6) (w 0x13c1f581d70172 0x2e60138079111e 0xeec1df85b51149 0x1dd433784850be2)) (q (w 0x1e743d187e10fca 0x201c22e858d0f42 0x9c1b585110b9e 0x1e8615583b88eeb) (w 0x11ac43b80b90ee9 0x29b425540b9911e 0x1272182c3050eeb 0x188c253484f8a96)))) (q (q (q (w 0x23161e6888090ef 0x5760e8815d109d 0x12743f585011505 0x56608981591572) (w 0xfac203815d0375 0x192c32e888102b2 0xa5c14a86ad0c5e 0x824199863f0456)) (q (w 0x16042e8804f07a6 0x2e439a866500f2 0x231417b802706d6 0x25220acc0b900f2) (w 0x219c09883ab1462 0x57603c85d1079a 0x5640ae832b10e1 0x223c05c873500f2))) (q (q (w 0x27c205cc04f1542 0xcac199822b052a 0x13c0acc4d30c8e 0x1e42e887350172) (w 0x57619886468173 0x1744027815915cd 0x1b420acc02700f2 0x2e442f46d18172)) (q (w 0x924165880a8173 0x1b44462473585e2 0xa545a147eb80f2 0x2b7c17782c70456) (w 0x213e3328b389017 0x11ac255811312d9 0x1f7c3f08781111e 0x18e4011864b0cd6))))) (q (q (q (q (w 0x14441e6800d08fe 0x8123efc91705e2 0x1f7c00483cf1446 0x86c1c6884f05e2) (w 0xf4c1298257052a 0xd7420583cd0b9e 0x101c223880b0fd6 0x1e448b815907d6)) (q (w 0x160433286d10172 0x1f7e013804f0ba2 0x18e456c80c108fd 0x9cc12c834f0696) (w 0x1fae2e782c715e2 0x964139826f0e69 0x28e435c86ad0696 0x202c3ef87eb0456))) (q (q (w 0x245c1f5840b088e 0x56436883cd0172 0x1e42c085d1009e 0x190a05cc0270cca) (w 0x1e4027822b0666 0x4c418c41598172 0x1e419586428da3 0x19344b047358172)) (q (w 0x19023f5c5550fbf 0x12e4433480b89b2 0x134c32044b99016 0x12e640584b910f2) (w 0x221a427ca9b1545 0x223a25cc80b0972 0x19041e984d30d8e 0x13c14a884f0972)))) (q (q (q (w 0x1e405c873502b2 0x2192462c0270ba2 0x111c32183310db2 0x190426983eb0816) (w 0x213c25c8511118a 0x56414b82951016 0x1e401380b90e6a 0x17442e7804f0b02)) (q (w 0x1e626d8640804f 0xccc11540b99142 0x213c14a86430656 0x213a05cc04f0172) (w 0x566027822b052a 0x1354592846b1101 0x226c42f8871111e 0xf4c1048641103e))) (q (q (w 0x173e4a282dc8973 0x1b661db89670605 0x9c0ac89ad0971 0x133c44d41598ba2) (w 0x9c0ac86410973 0x564185884e82b3 0x22e432185d1009e 0x2e62e880270172)) (q (w 0x2b820acc3250c85 0x240c0dd81b70896 0x213e21585b68e6b 0x1672462c4db02b9) (w 0x2b0424248c78882 0x226a48ac3bf0cde 0x2e445c86b3004e 0x248e1b583b88173)))))) (q (q (q (q (q (w 0x127a49acb2b0771 0x14740d9494588ea 0x25b6359889a8367 0x19aa368c32b0da1) (w 0x39428e89131582 0x132c32349e786ee 0x27c61f084dc93d3 0x1a0c318826d05d9)) (q (w 0x2740dc49f584e2 0x280e04a80a893ff 0x175a503c51d090d 0x159425f4a0d8b52) (w 0x11ec2af84be9427 0x28be2b786a89457 0x19aa0a7ca2d029d 0x1934516c51d15f6))) (q (q (w 0x134027831a9463 0x2916224861e9473 0x298e306860f12ed 0x12aa532c5a90ba9) (w 0x11ac1eb8913125e 0x1ec63e287b0925f 0x29b630583d30bb5 0x59a3d6c7c50f59)) (q (w 0xbd23e2c16b0042 0x89418b4a6f81fa 0x19ac4f087d094f3 0x278647287cc8fa3) (w 0xbd2541c4c9166d 0x66254ac0210046 0xf5c4474a9b82ee 0x265e14889969543)))) (q (q (q (w 0x127a551c0450bad 0x18b43534aab820a 0x2ae631a82ec9563 0x2aaa562c63505e1) (w 0x1b340024aab88ea 0x2b7e2b384c48d9b 0xc6a572c5eb1149 0x8a418d4ae78086)) (q (w 0x2bee04a81ba95d3 0xe321d1c3a90745 0x804178438d84ae 0x233c14a831a9607) (w 0x258c34a4b1d858e 0x283e50782f0964b 0x1d62595c2ab100d 0xa5c0dd47598eb6))) (q (q (w 0xaca59cc3a7063a 0x2c7452e4b3b84da 0x2d06326866a94bb 0x2d0e02180470141) (w 0x44600580070221 0x12725a2c04b062d 0x3945034b478a6a 0x2d2e2d485d29693)) (q (w 0x2d3631e89b1076d 0x2d3e16381311291 0x2a9c12c83a50d51 0xa413a820496a3) (w 0x30e1ab80c296a7 0x2aaa1abc323169d 0x7743cb4aab899a 0xe0e1c189f48f2f))))) (q (q (q (q (w 0x1239ac1d50e69 0x1b0c00246cb8d96 0x1636480048d87 0x942364c71f04a1) (w 0x1c94128471f8e42 0x1c863a4834884a3 0x10121a4c74b0691 0x1d9c20247258eca)) (q (w 0x1d2e3b584048e93 0x10123b2c76d0809 0x1e2427544058ede 0x1dae3c684ea8ecf) (w 0x169a275c78b09d5 0x1eac2d3476d8f4e 0x169e3d485a68edf 0x1c82315c7c90c55))) (q (q (w 0x1f843b347218fc2 0x18ae3f0862a8ecf 0x1daa37bc7a30ded 0x1d6c385476b8f46) (w 0x1c563ec87148e17 0x1c92364c7d90d91 0x1f6c38747258fb2 0x1b0e3ed86c28e1f)) (q (w 0x1d2238fc7db0e3d 0x1f2c37147498fb6 0x1c463e587108dc7 0x1db238cc7cb0e31) (w 0x1efc002475b8f96 0x9463df8250800b 0x1b9a3a5c7bf0e95 0x1e6438146e78f32)))) (q (q (q (w 0x1db63cc87928e07 0x1d92365c7990d95 0x2b6418e47658f32 0x24e00380928f13) (w 0x18cc33785f10b75 0x1e2e251849f0a02 0x1e361b4836b1075 0x1e4e16082bf0e75)) (q (w 0x79617082dd03ca 0xbc450780230409 0x1e8e10f85d68f33 0x1fcc3d3c74705fd) (w 0x181c13d86848f53 0x1efe215862f0f57 0x14d4485849d0946 0x1f2e1d183188f93))) (q (q (w 0x1b123ecc3d710b9 0x12a4256847307b2 0x1f860fa82f08fb7 0x17a443649f5858e) (w 0x2d3e2f4887c95b3 0x2d564dc821d0019 0x23523d5c7ab0d01 0x26c431e4b579202)) (q (w 0x2d6610f85d49363 0x2d6e0a38b430635 0x287a5aec65512c1 0x12325afc46f08da) (w 0x2d8e0ab8b618e82 0xb725b2c51301b2 0x26fe4cc894b137e 0x19123bbcaf30eed))))))) (q (q (q (q (q (q (w 0x195c3544af38996 0x2da608a86c496cf 0x5c24dbc551136d 0x18bc2614b6b8166) (w 0x14375812696db 0x2dc61648b0e96df 0x19642b9847b148d 0x11f409e80c6948f)) (q (w 0x31e07a81750596 0x26dc5b9c93b0b11 0xbfa5bac5030aa2 0x2de608a8b77858a) (w 0x140c5bdc5510b11 0x2dfe2bd8b6696fb 0x1a125c0c62905fd 0x9443a64b838cb6))) (q (q (w 0x14372437986f2 0x1d362838b7a8dcb 0xf425bdc26d0409 0x1a125c2c42b0062) (w 0x43424e4b87885e 0x2e2e06586ca9713 0xc025c6c62505f9 0x20c0504b8f841a)) (q (w 0x4645b44b918122 0x23fe48c88fe96d3 0x2e4e3d2879b0e8e 0x13125cac5110b19) (w 0x19443354b978af2 0xa1414386909733 0xbcc163833a9737 0x1ecc2fd433b85ea)))) (q (q (q (w 0x2e345cd45fb8e4a 0x1dc25c6c2850506 0xeac5b347718e4a 0x1bb63768404973b) (w 0x2e7e14282830605 0x2e625d0c25f0cdd 0x1b940764b9986c6 0x17406e815681db)) (q (w 0x2e8e37c87d68dcb 0x22fa397c6c50e5d 0x11543b44ba58af6 0xbcc3188684974f) (w 0xe4c32a86929753 0x2eb623a84a09757 0x155c2c5843b0d1d 0x2ebe1c983b48877))) (q (q (w 0x29425d8c225063d 0x2d42434a5180ae 0x98c5d040b5819e 0x2ece0a2831e9743) (w 0x1a4a3dec7bd0c25 0x19543484bb58aae 0x127c214854a8cab 0x1f0e3e18612976f)) (q (w 0x1c9a5d7c363175d 0xeda5dcc2a5054e 0x24643494bbb8732 0x1d3c1cf4bbd8ea2) (w 0x1d3e3ac83b4873f 0x25da5decbbd0769 0x11b42424bbf9756 0x1bcc3aa83b49783))))) (q (q (q (q (w 0x2f163e981569787 0xeda5e3c9190d29 0x196c3434b25964a 0x23fe47388fe9793) (w 0x1a3a5e5c39d0e4d 0x68c0524bcd8c16 0x10a41e84bcf8156 0x3e45e8c49d093e)) (q (w 0x2dcc4694bd38012 0x2f563268a3496e7 0x271624e89c5093d 0x1d92499c9330769) (w 0x1da25ebc5570aa2 0x29625ecc5570aa2 0x132c24e4a599232 0x1fcc34a4bdb88ea))) (q (q (w 0x2f7e0a2894897bb 0x16325f0c6af12bd 0x14642c44be388b6 0x2f9e31882f097cb) (w 0x2fa60ab88c90b15 0x2fae26386330bad 0x2fb61798b530329 0x2fbe3a888e705fd)) (q (w 0x8aa47fc39711fd 0x2fc62eb85d30532 0x16245f9c94d090d 0x2fde14e861c97eb) (w 0x2f825fccb671432 0x13c43314b87970e 0x2ff623e800c97f7 0x29e25ffc64d0d1d)))) (q (q (q (w 0xdec1774a79874e 0x2440504c018216 0x301627786389807 0x16221efc75d07bd) (w 0x10ac1e8475d92ea 0x17cc1e188d692eb 0x90a1e1c8ef1296 0x84417e48d780a6)) (q (w 0x17a44234c07872a 0x2a400f80a6908f 0xaa615483b8814f 0x12fa604c5e91065) (w 0x1f3c31e4c0b8ae2 0x174c05c85d4981b 0x149c2064c0f8d16 0x13425e4c118a66))) (q (q (w 0x304e2698644897b 0x2c8260ac45d0b15 0x3f41774c17838e 0x306e35a86449833) (w 0x129a60ec6b30c89 0x136c60d4c1f8a9a 0x308629a84a29837 0x3072551c0431545)) (q (w 0x188c2544c2389b6 0x162449c84a8984b 0x309e3118a349273 0x30a609c89b90985) (w 0x30ae260844707d9 0x5aa616c47d0986 0x30be03581d7025e 0x2122618c13702d5)))))) (q (q (q (q (q (w 0x1040b64c338bc6 0x2a043374c3582ce 0x174c01385d49503 0x30e62d485b6986f) (w 0x17c461dc5a90b69 0x25414780a0987b 0x31060a0800c987f 0x11d42614c438276)) (q (w 0x311e1148a0c988b 0x2d161638b451629 0x30da624c04b0459 0x101c2a44c4b8b52) (w 0x313601480a08a93 0x2bb2627c8e50955 0x41c5814aed8702 0x69c0d7819698a3))) (q (q (w 0x153c2388938834f 0x2e841dc41af8a0a 0x12aa629c36f1743 0x278431e4c55823a) (w 0x316647387cc98af 0xaf462dc2ff0c7a 0x317e2d4863898bb 0x1272630c2bd05b9)) (q (w 0x2d92631c49b005e 0x2d840a84b658386 0x31964a5848496c3 0x2aba500c0751401) (w 0x319e17a82ef0596 0x542634c0d702a1 0x319c2504c6b839a 0x364289848c98db)))) (q (q (q (w 0x15541cb890098df 0x305e2aa8c1698e3 0x1aac639c29f0375 0x31de3e6863c98eb) (w 0x12aa496c4d71259 0x315c2534c7998ae 0x11d4266899098af 0x231e2b288c698f7)) (q (w 0x319631e8c650f9d 0x80a63ec0e505b9 0x16cc2504c7f84ee 0x320e2b786aa9903) (w 0x1e1a642c6571381 0x19c5b247a78f4e 0x270635a89c0990f 0x130a644c3310c85))) (q (q (w 0x1302645c4c1088e 0x133c4ac4c8d8996 0x75c03b816292b3 0x32463578b66991f) (w 0x324e24e8429093d 0xed25dbcbb70939 0x325e1b58c9597de 0x317a155c2ab076d)) (q (w 0x1acc3204c9988fe 0x327626d86469937 0x130264fc3970d21 0x1312650c4bf009a) (w 0x132c6504ca387c6 0x113430f4ca588ea 0x329e2eb85d3044e 0x131a654c2211419))))) (q (q (q (q (w 0x329c2624cab8286 0x175c02584cf15be 0x18041014adf87ce 0x32be0ea859e995b) (w 0xaf4658c39705fd 0x32d63168c0e9967 0x1aa265bc06302a9 0x27da352c6a517ee)) (q (w 0x83c4c44bf78e8e 0x32e61cb86949313 0xb740f080c90f15 0xda416e478b85b6) (w 0x189462d4cbb857a 0xf8e1f184c698b7 0x133465ec0ff1325 0x13cc24e4cbf88ea))) (q (q (w 0xaf431544f389f6 0x330e0e083b49983 0xf9c6544cc586e2 0x193449589609953) (w 0x33263ea863c998f 0xee2665c4790939 0x4dc65149b19362 0x333613e86089947)) (q (w 0x542667c5a90b71 0x15b42ce4cd18382 0x33561cb83b299a7 0x335e2b0865d09fd) (w 0x336622184450d55 0x167266dc0850335 0x32ca66ec53b03aa 0x9ec3044cdf823a)))) (q (q (q (w 0x338e23d8ca099c3 0x19ba672c6b50c81 0x1d1c5ee4ce786d6 0x19f401782f497bb) (w 0x16e42db8a4d079e 0x33a619781f713d2 0x54a675c93d0d29 0x7842de4ced8e82)) (q (w 0x33c60e383b499df 0xfb425f4cf3871e 0x414266898699eb 0x2aee23d8aba930f) (w 0x130267bc32b0c8d 0x31fc2da4cf988f6 0xda41da4cfb8b72 0x33fe10f824499fb))) (q (q (w 0x1912680c3ab063d 0x13c1f6464589b2 0x14d4358890e9a07 0x341610f831a921f) (w 0x5a2683c1d902cd 0x30a2684c025005e 0xf32614c043008a 0xaec16e4d0b8656)) (q (w 0x7dc07882f09a1b 0x344613a82029a1f 0x344e19081f71481 0xed268ac4990b71) (w 0x37c47a4d1786d6 0x346e48283009a33 0x2ff25b8c3a516e1 0x2ff626284c107ce)))))))) (q (q (q (q (q (q (q (w 0x27f44f785831439 0x187a4f7c3970c9a 0xb241764d1d8526 0x11ac63c4d1f83ee) (w 0x1074271840498f3 0x348e26a86409a43 0x2f22692c5a90f45 0x1b325e4c25914aa)) (q (w 0x2c02693c0d301ce 0xd4c0be4d298a22 0x34b62f188ac9a57 0x9ec697c34b04b1) (w 0x2202698c6850d02 0x35c06f88370a86 0x34d63a3877c9a67 0x302a3c9c79305b9))) (q (q (w 0x34ac0da4c0b88f6 0x7c415882429a57 0x2e3c0f64d3780e6 0x1c8c36587110242) (w 0x99c3374b8f8e4e 0xa7c227861c9a73 0xdd469c82da9a77 0x12aa69cc8ef1332)) (q (w 0x1d1c4728301007e 0x34f609087d70f9a 0x28d269fc3f10909 0x5426a0c51906e2) (w 0x4343f04bc39786 0x25e60a389788fc3 0x2e8e31e8ba302ad 0x544664c6f71991)))) (q (q (q (w 0x29961128a649a87 0x55a4adc95b0951 0x18dc1784d4580c2 0x352610083ce9a8f) (w 0x131a6a5c1fd162d 0x304a6a6c6390b96 0x286c3484c138662 0x1acc3214d4f872e)) (q (w 0x19342aa868e9aa3 0x355628889129aa7 0xfaa6abc45d0b19 0x356e2ea8d598892) (w 0x357609a806f02c5 0x1922445c3d31115 0xca4323464989b6 0x358636b82da9abf))) (q (q (w 0x358e218827d0c0d 0x87c69285a91ab5 0x359e19486429acb 0x1a126b4c4dd1abd) (w 0x1ad46914d6b8a7a 0x35be31784a09adb 0x280a6b8c98305b5 0x110c2d24a03855e)) (q (w 0x35ce20985248b4b 0x290a544c5551511 0x35d621d84370c46 0x256a587c2cd161d) (w 0xf3a6bbc4ad14da 0x13245a34d798062 0x10c46664d7b88ea 0x2d161928b44999b))))) (q (q (q (q (w 0x27d2646c4751919 0xcb468749f58642 0x35f619883cc9a1f 0xf0a6aec3271ab9) (w 0x2c61643c38a36 0x2e1e32b8b86985b 0x1ee03d800700f9 0x1f615b82530571)) (q (w 0x2f4a15bc2cb1a1d 0x1abc5c342b988f2 0x10a4216819a970f 0x140c287840497a7) (w 0x2e2e06a8b8a9a1f 0x1a245d4862f1901 0x42c1c285430d0a 0x18bc5c284a09903))) (q (q (w 0xe144c78ba90d12 0x30ca5c2c5430216 0x19c0324c338bde 0x358e6b1819e80cb) (w 0x298c3ad4d7f8d12 0x9a414683410e46 0x1fc433388d30d1e 0x29ac477862b0ece)) (q (w 0x47c05888d50f02 0x1c8a058c46b058a 0x1a3c134828d0682 0x23bc3f8866711a6) (w 0x484255878114d6 0x1b8437186bf07b2 0x9a41a08bca851b 0x23bc3f8866711a6)))) (q (q (q (w 0x1c8a371c78114d6 0x1f1c3ee866704d2 0x1d9e17d8341073a 0x101407481810ed5) (w 0x1fb43f8862b05ae 0xf5c3b787670d26 0x1b3437184a707aa 0x48408e86c50d96)) (q (w 0x1ecc2fc40e9851a 0xd041ce81818d92 0x1fc433388d304d2 0x23543c08a6b11de) (w 0xefc23580b101d2 0x1f1a058c3bd0782 0xbec36680e98ede 0x234c1ec83d7023e))) (q (q (w 0x239448c84a70952 0x19ac0588486851b 0xf0414687dd0ee6 0x1f0a058c46b077e) (w 0xe74134828d8e52 0x19ac1ea83d70682 0x129c469868f0cce 0x26a447289190fca)) (q (w 0x11ac05884850ee6 0xb5e0f582de8163 0xb8217dc6b11431 0x7540cf46e3933a) (w 0x14c44c7476796a6 0x239468d476b8cb2 0x23ec62a47c391ce 0x47403383d702a6)))))) (q (q (q (q (q (w 0x11cc08b84aa8f8f 0x23ec46a498f87ae 0x2b045034b5382a2 0x281e31286290cd6) (w 0x54a5e5c72f0559 0x195c31c4d1b823a 0x30661968c189b03 0x360e037821d0489)) (q (w 0x5f26c2c3d70955 0x5f60dd81bd03a2 0x361e08f82c50601 0x252c28d8ad50909) (w 0x17a44524ad591de 0x362e30b85d89b13 0x201a6c6c6970c71 0x185c3564d8f88ba))) (q (q (w 0xaf41b589ee9b23 0x16962d2859e93df 0x1a1a6c9c6af1431 0x1f4431e4d958a7a) (w 0xaa60e482a88fa3 0xeca4ffc3ad13fd 0x2fbe1cb82bd17de 0x66414d82791a5d)) (q (w 0x9e60db896f032e 0xbfc17e803d0249 0x10402284c4824b 0x15a409e8bfc8537) (w 0x15643474d2f8012 0x316c3484d978ca6 0x15642ad897698b7 0x237e15f88de9b33)))) (q (q (q (w 0x366e23184610819 0x12826cec6b11739 0x104c2c44d9f8c66 0xdac5a04da18b16) (w 0x207c26c88809b47 0x1b2c38d82149b4b 0x1e463a587909b4f 0x23cc18d4d739ae6)) (q (w 0x36ae06f8a969b53 0x1fca5acc5a916b1 0x1b2c389474f8e9e 0x140c5fa4dad83da) (w 0x4745a94daf8a9e 0xee41c88bb896a7 0x71c5f24db1876a 0x11f409f84c097cb))) (q (q (w 0x91c01182409b67 0x36de31886809b6b 0x6ca6dcc0d71059 0x67a4f3c9e70c4a) (w 0x17626ddc27d04f6 0xc8c58e4dbd95c6 0x4dc14d81649b7f 0x2ff41f684c48537)) (q (w 0xb7400c8dac9b83 0x1b0c0914dad85b6 0x94c12b83888247 0x946128839e9b87) (w 0x175a1cfc32115b9 0x371e1108dc587ce 0x37262a9854f0ed1 0x29c26e5c2870c25))))) (q (q (q (q (w 0xc7418c8a71842e 0x29c43e54dcd8652 0xc8c5814a71863a 0xe8c3564dcf8202) (w 0x31f61b48c7c9ba3 0x1f826e9c3bd143d 0x43425047e18642 0xaf408e82fe9bab)) (q (w 0x1b5c4a58ac89baf 0x16da564c7d70f9e 0x1141f54d799af2 0x175402785d29bb3) (w 0x32ae1f38caa9bb7 0x2c632685550161 0x37760b580b702d9 0x54a6efc0df02a5))) (q (q (w 0x11d467a4de18df2 0x312418c4cf5994a 0x40c0b64c49862e 0x37961e985d89bc7) (w 0x2c9a6f3c11d0959 0x176c593c31f07a6 0xc043148c549bd3 0x1cde39b85b69bd7)) (q (w 0x12a26f6c0fb02c5 0x4d41f54def823e 0x134024817c9be3 0x11c0be4df38016) (w 0x12b26fac00b0096 0x287a6fbc55518e2 0x1d1c52c4df98872 0x315252cc7d70f9a)))) (q (q (q (w 0x1d1c08e8b819702 0x37ee3e688e50fae 0x13026fec4cf07d5 0x4c418e4dff9372) (w 0x380e16383169c03 0x38161af83670e51 0x239448c88d91181 0x255e4ab83b29c0f)) (q (w 0x84c3068d271a41 0x258416e86691682 0x26644778a530d22 0x1d443a988e71232) (w 0x19341cb82bd0766 0x44c18f4e0986d6 0x7341db4e0b871e 0x3bc0948c8e9c1b))) (q (q (w 0x5144dc84c69c1f 0x27564ea8dd69373 0x1a52708c64d0cd1 0xe5c63889050f52) (w 0x191a709c555023a 0x171c50e4e158666 0x15546388df7120a 0x287608e83971c26)) (q (w 0x26fa6fbc1e105c1 0x2f141dc4e1381be 0x240448287a8978b 0x1ea61cb811d0fbe) (w 0x199c560cac1157d 0x79e0f382da8ccf 0x122270bc04907d9 0xd7416e4e19877e))))))) (q (q (q (q (q (q (w 0x379e2aa8de69c37 0xb6a70ec11502a1 0xb0c17e4e1f857e 0x155c306868e9c43) (w 0x37c1df89be9c47 0xefc2848bc09c4b 0x117e3b8845e9783 0x11e4167813b0ce9)) (q (w 0x17c02c872e8ceb 0x2d45b7472f855a 0x1c8c10686c4816b 0x45c08d86cc841b) (w 0x389e19088ce8ee3 0x26ca714c04d07d5 0x73468b4e2b8776 0x38b6287858c9a2f))) (q (q (w 0x47401d80391bd5 0x38be38f87169bd7 0x852718c38f0769 0x5145414e2f9c5e) (w 0xe641c987269507 0x2b562358ad49c67 0xc0a71ac009079d 0x97416d4e378412)) (q (w 0x37b603a8dec9c73 0x38ee28a84590b19 0x1b125f1c51517c5 0xe443914e3d8242) (w 0xecc1198a529c7f 0x49400286ea8467 0xaae0e782aa8dd7 0x390663e862914f9)))) (q (q (q (w 0x3672721c0e70d89 0x4843664d9d8ade 0x11c14b822c9c8b 0x34041d58e478376) (w 0x32144594e4983aa 0x321644c88351162 0x392e4158d011079 0x2ffa724c56f1c91)) (q (w 0x39362ad84a7087a 0x19a2727c46b1c31 0x252c70c4e518bea 0x395632886689ca7) (w 0x122425583f302a5 0x7040ab43f388d6 0x39661ea84049caf 0x396e1b381e905c1))) (q (q (w 0x29ca728c36f1ca1 0x269a72ec617075a 0x395272fc0fd0646 0xf5450f4e5586c6) (w 0x8a42eb4e618782 0x78c1b382e09cc7 0x1e3c1ea87249ccb 0x169a291c4170a46)) (q (w 0x14243b447258eca 0x14f4419478f8a36 0xd9470f4e67912e 0x48e05781229c3f) (w 0x3982116c0470459 0x3442730c3bd07b2 0xdcc17040298052 0x1a34074437383c6))))) (q (q (q (q (w 0x3a618082ff041e 0x2dda17dc61705f5 0x17fc101468d823e 0x6140c183b496ef) (w 0x616094800c8307 0x34f2688c3950e4d 0x39ae6938e69857a 0x962538c3ab14e1)) (q (w 0x34ac0dd4e6d875a 0x204a695c12f0136 0x11ac7354e6f81be 0x39c604080329cd7) (w 0xeca739c62505b5 0x39d616d8dad04ba 0x39de1af83670e4d 0x39e640c80df10b1))) (q (q (w 0x103273dce730cd5 0x7243fb4e7d8a72 0x4841ec84aa9cff 0x1aac69d81ba9d03) (w 0x31d61d68c749d07 0x3a1640f80df10bd 0x20a440680e51021 0x36461d68d909d0f)) (q (w 0x3a260e881d70fed 0x333a745c36712ed 0x44c63c4e8d83ee 0x295415780a09d1f) (w 0x2040cb819f0356 0x15602a81549d23 0xfca4c5c1351315 0x5dc12c4e93823a)))) (q (q (q (w 0x29540cf81990106 0x1874205817c9d2b 0x34c6d6417d9a76 0x3a660fb839e9d2f) (w 0x3a6e1d383a104b1 0x9e274ec2730d11 0x28a43424e9f82ea 0x3d4083800c9d43)) (q (w 0x22da752c80d1d47 0x7a416d4ea78d62 0x86c52a4ea986ce 0x14f42d489650bae) (w 0x3ab61638d049d57 0x2a6e52a8a9b04b1 0x1a34757c2890429 0x23947494eb19b0e))) (q (q (w 0x1f3c3e686f91296 0xd6c12c4e938fae 0x1bc09781629d67 0x3a7e0948e9e9d6b) (w 0x374a75bc28b0429 0x3743664dd38782 0xdec1794eb9819e 0x34945228b589d77)) (q (w 0x3afe13382da9d7b 0x3b0674d8ad304b1 0x31ca761cb9b0765 0x1e8c2ea8a45074e) (w 0x3b1613281ec98e7 0x3ade5298eb70d29 0x327a763c55b1ba5 0x4c46834ec99232)))))) (q (q (q (q (q (w 0x356e6ad85d69d97 0x59a766ca450ba9 0xca767c1df09b6 0x2062768c5bd199a) (w 0x2912769c83101b2 0x3b5e18e8ed5853a 0x2fce60b851317e5 0xdc45164ed988d6)) (q (w 0x34ec0dc4a2d8c9a 0x24de35789369a77 0x357276dc6b509b9 0x1ad46b54d5d83a2) (w 0x3b766ec82469ad7 0xc744798ed50f45 0x2c5a76ac31b0c6a 0x33b42444edf83e6))) (q (q (w 0x9645538b7099db 0x12243a088f496e3 0x73c6ab474188d6 0x355e0e084f491eb) (w 0x2352770c5750819 0xfca771c55518e2 0x252c37b8ee594d6 0x2e42773c73f0e8a)) (q (w 0xe145374b9180da 0x3ba62ff825894df 0x347c55c8b1704b1 0x914124828f1452) (w 0x2b06560866a9a3f 0x4be037812f1251 0x303a058c5110161 0xdec5b84eeb8c2e)))) (q (q (q (w 0x3bb6037800c96e3 0xb2460c4eef80ea 0x16da778c37b04b2 0x2bbc2db4a05940a) (w 0xbd277ac5b91de7 0x91a77bc0fd06f6 0x17546ad829300de 0x3bc460c821b0c6a)) (q (w 0x2afa60cc1ef070a 0x20dc2898c17129a 0x19f42db494d88d6 0x347a33ec2f5158a) (w 0x3ae42024d1f83ee 0x3be639f82fe9de3 0x2bba6f0cde10f0d 0x2bbe2dc85b7005e))) (q (q (w 0x139a77dc6af1359 0x139e17782f50592 0xac45c84efd86f6 0x3bfe6f581549723) (w 0x1032780c11d1dc5 0x214a781c52b0a76 0x11840464f019e02 0x3c1630d86ac811b)) (q (w 0x28ba783c3cf1445 0x28343ec4f098cae 0xc0c62a820907a6 0x1df43b9874711ca) (w 0x308c45c47d9823a 0x285c5464c239136 0x285e2ad83d50fbe 0x54a546c3991d85))))) (q (q (q (q (w 0x3c2e08d8ec380b2 0x3b52786c60b0bb1 0x3b9c6eb4f0f843e 0x18541f54f11823a) (w 0x3c5648282dc9e27 0x239437b89a907e5 0x23841f9c7330e72 0x3c6610f8d5a9e2f)) (q (w 0x373264ec3331939 0x47478b4dcd9d36 0x1a7c4794f1781be 0x3c6e10f8d05063a) (w 0x3b6278eca390019 0x267463e4f1f81ca 0x3c8615e8a7d133b 0x1822791c28f045d))) (q (q (w 0x1d1c6eb4f2584e2 0x30f61dd8c3c9e4f 0xaf44cec99d1691 0x2b4e1d28ad29693) (w 0x3af4794c3a7063d 0x15842064f2b843e 0x3cbe0a08f189e5b 0x1b0260fc3d3183d)) (q (w 0x32ba360c73f0a02 0xec47934caf8ade 0x3c5c24487410efa 0x3c9e06f846b077e) (w 0x3c32368c3ab0da1 0x148c2554f0d87a6 0x29ac63e8489090e 0x1cfc3a289991296)))) (q (q (q (w 0x148e15e846b05fe 0x2352798c2af04b1 0x171c75b47a78f4e 0x239448c8aad0d2a) (w 0x1e6c3a38a770b8f 0x1c5c2e34eb78f4a 0x7ac3a386c314ee 0x12244d0877d0ee6)) (q (w 0x47c090839708d6 0x394c37845c79dc6 0x84c1ee8b229343 0x2c8e1f585da87bb) (w 0x34422e3c3bf0b8d 0xe5c2914d118722 0x17fc4af45238ab2 0x2b4c52a82591ca7))) (q (q (w 0x2e7445e4c7598ea 0x2382799c54d0aaa 0x1e9c1d887870dae 0xaf406f8b5311aa) (w 0x2c2c68c47a7823a 0x346615e81c118fa 0x2664394836711c1 0x1bc46878391072a)) (q (w 0x31ac2a988ed09ea 0xca47874f35839a 0x3cde3a38cb29e1f 0x1a122e3c5550b8d) (w 0x95c39a86590712 0x291414e804d081a 0x28342ea8d5b07ca 0x16e42ff85fd0476)))))))))) (q (q (q (q (q (w 0x121c1dd85011876 0x190c23584a50912 0xccc60d4f398b52 0x3cf652a86849e77) (w 0x277a4c0c98105b9 0x1d024efc0c302ea 0xec431685b90776 0x2bac6eb868503c2)) (q (w 0x22ac1f98ee706ba 0x37c29e8f271e2e 0x1d0608e8d19107a 0x1e9c06f846b1e69) (w 0x1d044504f35823a 0x2f3461b47419e6a 0x356c00383ce9e7f 0x7841048ccf149a))) (q (q (w 0x34c27a0caeb0602 0x12a2360cdd70d82 0x4841ee4a9f953e 0x24be4c0892e87bb) (w 0x1864226844f14ad 0xa7c27c8a0c94af 0x3d0e30f8299053a 0x195c353844d16cd)) (q (w 0x3d1631982368d4f 0x2fc27a1ca571e85 0x2abc2da4f479ab2 0x3b040ba85ff162e) (w 0x1864227844d12de 0x28324b7c1310b52 0x3d2630f83eb0532 0x3b5c623496f92de)))) (q (q (q (w 0x25be098896f0452 0x54a76bc0df1e21 0x1e1c57586f9046a 0xaf446a83f3153e) (w 0x2a7e06f846b023a 0x1bba788cde111a9 0x8d4394815301d2 0xe741808aeb03c6)) (q (w 0x3b5c77383f30736 0x37c235811d057a 0x37846c240e9953e 0x8d614c831c83c7) (w 0x10320f2c37303c9 0x19c788437389da 0xb821cec0df0aaa 0x394c5a84a9f8dae))) (q (q (w 0x37865b383ad1452 0x120477383f31e81 0xaf406f85a9094a 0x3b5e14f84f89ca7) (w 0x2dde2da8b770b71 0x225a025c04b0bad 0x211a773c8450bd6 0x185c2ea484795ca)) (q (w 0x17ae2f5881a95cb 0x175a7a0cecd0bad 0xc2447982591dae 0x181c3434ed7859a) (w 0x18f44f088d49e97 0x3b1447049e1823a 0x3c5c42d4ec595d6 0x9645718ae49e9b))))) (q (q (q (q (w 0x3d3e298868495cb 0x20d2587cb0f04b1 0x13726b5c8991ad6 0x3d4632186410656) (w 0x20c23f7c9630fdd 0x1c10149638382 0x1cdc13685b69ea7 0x196429886869eab)) (q (w 0x3d661048f0c9eaf 0x1a4c347839314c5 0x39b61d28e6c9eb7 0x25827aec5e71145) (w 0xf5c4c44f5f9232 0x129c08d8ec69313 0xb04730846b0956 0x1bbc4cc88e505ba))) (q (q (w 0x70428581570de2 0x3b1e0418e9a8a17 0x39942878503177d 0x388a5dfc5551586) (w 0x2efe5df82dd0c4a 0x29527b0c62d0e6d 0x2ec27b1c6851cba 0x192c79f4f659d36)) (q (w 0x29f441b4f3f8c5a 0x18745394f679136 0x29ce2a68b9c8c3b 0x3b5a7b4ce9b0f11) (w 0x3b5e7b48e9b0c6a 0x5aa7b5c4570b15 0x3ba27b6c32b0262 0x3a6c5874ee98cb6)))) (w 0x1a02587c6870bfe 0x2a2c5fd0a8a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(19,1121523314164293729),(20,98967322140813),(37,1040455772025315463),(42,10330320810210796642311),(50,83572547723273),(60,140754200305817),(61,92369178460297),(62,11879645328),(70,68009789024702986265403524),(73,4422080338314117699579800034803847),(83,7674638256168252850309),(88,4686035998007800537143),(90,6896247072203837765527830072967172),(92,1121523314164293758),(97,100067639189659),(99,118209647976595),(116,314466996334093260587660550169),(118,25389360799403214108672004),(136,954848893111279751),(145,1992356458997481521156),(146,767606847874518221259964350482),(151,8302007711855222661255),(167,227806659927586938473215590408),(172,140754199961781),(174,136903694655641),(190,4848065414793214095374973951721618),(192,4021840609816753848364),(193,1441203012210237461),(194,84122774061188),(197,1126024165952250003),(198,67102393602628779622187150),(199,125358687567913),(201,2213825479221123923976),(211,8228238735114278961292),(215,4612122917624860639254),(217,562996686222671901),(241,31133049957854441526951944),(242,762589200042650528713487319046),(243,11363649245956354228265),(262,143617668984422448746939432964),(278,1035923583082487951),(281,792375319181330021054232731685),(282,8818399452329718177942),(283,7748434238013413949587),(284,11843025890646184722440),(296,4648863265240792809516),(316,549711874266452900061037904020),(326,4095636594410358423596),(333,67103352950413652806238343),(340,1441184869127495697),(341,1441205211233591313),(347,1031423831812808851),(348,1026939476591943827),(363,11363649242107861958661),(364,1866130252360779871084523250941964),(381,9408979015306290380975),(386,215426352397781691466688806934),(394,4686035995257209282592),(413,74960337607122626161082516),(419,155039394127890),(420,126941712344346214680379418),(427,140200014946457),(428,124258908332187),(441,122610379243724),(444,37478951172067865758367772),(445,103915996954781),(449,9445872477612233072813),(453,1135011022027194523),(454,1135011021691650204),(462,314466089639728548515462455318),(463,846777347407683748),(465,140200551833772),(481,1878069770868924493),(486,136903493353625),(493,12618036870511105556559),(494,3800421137435417001991),(495,15053002578593220976646),(497,8191322758109539254407),(505,11400479697451006214164),(514,224306412503116),(541,115465402853049207104331808),(559,3542180230654153293840),(581,1866192158128120523177374324523020),(583,9445854479158320095366),(604,136903762042976),(606,14966907031),(626,12986944727088527310875),(627,6936804533563708219540),(628,3449173),(629,126941712488478997090025498),(633,986407079945396372),(634,27808430166941764950343700),(636,628941247698974383220416757902),(638,2287666510258040504352),(645,172878896436067845266974885210480980426760),(657,21104009689589595030605671798556246036),(674,9445872513899338244253),(676,8265136760400524206236),(722,9445746396616225054880),(723,222108194734179),(739,2576116112871359032616621938376724),(743,1400652473018236948),(757,1026904286044692504),(765,4575283472122610548780),(782,77380661434351022440431790),(789,1878068121400131634),(802,1153058408100200601),(804,1153058408905506969),(810,1720444884026376251),(819,37783433354955438108090450),(826,117110270566547),(830,77682818994166703393636500),(838,1396163717401862163),(844,959367336481177747),(845,136901614051380),(850,9445881521098660233422),(851,1153061709319626942),(863,213856219611140),(864,23386847581876166583778888216587726184587355955220),(865,216055242866692),(866,218254266122244),(867,4686035998007800537158),(868,213858904293420),(869,222652312633348),(870,224851335888900),(871,7748447747163028619411),(872,1148554806459515033),(873,1261100256788160534),(874,1265544484197122068),(875,3547445),(876,2287643989510319243286),(881,1535760461839237140),(882,10330559509787811454981),(883,3318037),(885,6287759921559154487898967522721796),(886,153387912511564),(889,3449113),(891,3514649),(892,3547417),(893,3186971),(894,3219739),(897,3318043),(898,3416349),(900,3514653),(901,3547421),(903,3219749),(904,3252517),(906,3186983),(908,3252519),(910,828759099466383400),(911,216057927548972),(912,126035017979635242799349786),(913,217707194990636),(914,3763586205431351590988),(915,222105241501740),(916,224854020571180),(919,121332028120386471392262094857),(922,8301953676907440742550),(923,8707894651362471149736),(925,2140029502323630850052),(926,136903493230745),(928,5192925808543991663701915708334105),(931,3547447),(932,216060075294796),(933,220458121805900),(934,12987079838376621506589),(935,210560637960224),(940,3547457),(941,218259904036963),(942,544988887534764064),(944,3449161),(945,3481929),(946,222657145061452),(947,564568668108900889777277214868),(948,217709342736460),(949,1153060607526084765),(950,3318109),(951,224307217989731),(952,1842020078028251140),(954,1400667318371532822),(955,4612100396326377136148),(957,192970331111500),(959,3579082714453471658001),(961,53199193175658590463164552),(962,1878069772278399068),(964,8523251547150365327510),(965,63144577348983256523580516646682796082),(966,138548934582325),(967,1783494178157273166),(968,191870819483724),(969,762589200042650530362150666244),(971,7674552683927042113669),(972,68915560935102388437680265),(976,1441184868859117585),(977,1040455772025577641),(979,3468379745757912539161),(980,4686035996358532849689),(981,9445872513899271258316),(982,3481957),(983,3383655),(984,3481959),(990,1783486482179801134),(991,77380587575316034992365765),(993,15237433991081509568534),(994,7969822190145161576581),(995,31133049957870935476477972),(996,77380587534781988810170516),(997,9408668240540568223894),(1000,563017031751532604),(1001,2629913),(1004,6916868705788084304188312807440409),(1005,14648255077280829849604),(1007,1720444885033271351),(1008,7859137233649826865285),(1012,1855536379099578400),(1013,14093884498192760496183),(1015,1445725305683034163),(1020,92368640614409),(1029,140754200207513),(1044,810733700538114069),(1059,15302197369),(1063,1031448573240713380),(1073,136903627563161),(1083,1540298698834763846),(1093,1540340484101824594),(1108,125354794885148),(1120,1540287703718486098),(1121,626473226892776360600414953525),(1122,136904298635417),(1123,68010194893611054185111712),(1124,2892057),(1125,29319919527889374464344072),(1126,828761848849604741),(1127,855785096552554646),(1128,6936804533563372576901),(1129,1720444885033271358),(1130,1540282755446382614),(1131,792726454291169289),(1132,1720444882952806462),(1133,1265563178176659478),(1134,28412966809682178847457288),(1135,11363577188362718978073),(1136,11363577188362450542617),(1137,9408812373322977894598),(1138,3383639),(1139,3383607),(1140,2547993),(1141,18740379584583234373206036),(1142,25691961310803128658108438),(1143,3416445),(1144,3121505),(1145,130857387319462),(1146,193520556802065),(1147,71636714075510014758789289),(1148,1153061708313116883),(1149,2810137),(1150,1265563178176757782),(1151,1860056471401062422),(1152,12655038443398636167190),(1153,15101321420),(1154,1540282755446104086),(1155,959353042293014660),(1156,18135842874288826065534996),(1157,77380587570808037050065044),(1158,1396149973036736534),(1159,1148557009039925461),(1160,1144019320726470803),(1161,1531274456680013844),(1162,37782916814591228576940092),(1163,99516071190662),(1164,3383679),(1165,84122774159492),(1166,10268893316),(1167,11363464594523139842073),(1168,1387154318519672857),(1169,1441220603792457760),(1170,1148557009912430812),(1171,136903694655657),(1172,8302007711854148894856),(1173,3137657),(1174,8302025742199402438809),(1175,419270416474529935171375716958606995931156),(1176,2531613),(1177,4612235516959716245536),(1178,2213825479221123923988),(1179,1148557009912299708),(1180,29319919527919614859411478),(1181,3137889),(1182,1724931989905735712),(1183,8302007694811517321352),(1184,140204713124056),(1185,3449141),(1186,972895731307806868),(1187,1148519072331514006),(1188,1148519072331612310),(1189,3416405),(1190,5755956163681903632469),(1191,29319919527919614859722784),(1192,3514721),(1193,194067963543584),(1194,1445708813008764960),(1195,169878707732528),(1196,1121520016703504534),(1197,115465033918161135642271766),(1198,115465033918161135642271814),(1199,1153061709319864508),(1200,1720444884831944759),(1201,1008892084880678937),(1202,1148557008301686972),(1203,2629943),(1204,4685720720192743718944),(1205,689132662241525788),(1206,141304358969440),(1207,345768926475108069633067469223369750323353),(1208,1387138925356941332),(1209,9150274193224595308596),(1210,130307430326404),(1211,3320765255823988736044),(1212,7932928714643804070023),(1213,846777897163399315),(1214,1711436586065690677),(1215,1153060609606778941),(1216,762648444787428037939765329940),(1217,2531449),(1218,544965795038658580),(1219,990910129817165977),(1220,4685936918815998140457),(1221,7010591510957722378375),(1222,59848580340445931772117127),(1223,1540287703248216083),(1224,1148536666665402521),(1225,9335025395928627650708),(1226,121510330744989),(1227,105015844151461),(1228,3416373),(1229,29319919505397767626555414),(1230,4612068869479248314397),(1231,25692699239112873404039188),(1232,1265567026333237268),(1233,29319587432472643843104788),(1234,1071983718196240553),(1235,9334881264245931221140),(1236,3514709),(1237,140204713124024),(1238,140754199945385),(1239,3449209),(1240,66524480405536),(1241,544983389372448788),(1242,1013428677844189334),(1243,1720444883154198590),(1244,8191322751510926254246),(1245,9335052421375286984858),(1246,139103053660317),(1247,15384967400829514850324),(1248,9335178538108174377117),(1249,8191340745016902598798),(1250,8043753310768959438996),(1251,10330415389651463372805),(1252,115465033918152339079282710),(1253,118207768879236),(1254,1265558230038773780),(1255,703187724824897537175839735820),(1256,100615582834820),(1257,11363577184513824161817),(1258,26296424243129542303285273),(1259,1860016886029533206),(1260,1391642524783001622),(1261,3121461),(1262,37783433305389451108917273),(1263,5071162015705027928195093576786075),(1264,4464535452037144829977),(1265,1391681012522254396),(1266,117108257235078),(1267,562997787881807901),(1268,136903627808952),(1269,1157563659545469103),(1270,8117414157133615890579),(1271,4686035998005652791334),(1272,69823731201487537983512728),(1273,1121498015665127448),(1274,824258248953725061),(1275,1396185707164614694),(1276,707149264137011332),(1277,86321931657350),(1278,4685743240939793858592),(1279,9408839390520346411162),(1280,65288783422205409042309253),(1281,7674633757517434462344),(1282,9298190461722317652132),(1283,37782326446705681365180436),(1284,1387154318989631508),(1285,83023128215684),(1286,127008962560166),(1287,828761849185280148),(1288,4095636601008770613294),(1289,8302007728900404797638),(1290,3449175),(1291,4686035992510108131383),(1292,1153061709319880926),(1293,3137847),(1294,38387896242242555199545369),(1295,3320765255821304053764),(1296,1711498158918287452),(1297,1135033015347019972),(1298,9298226478423836270728),(1299,5213205735017699780030608983892137),(1300,139100905971886),(1301,1013430327178879174),(1302,4686035991410394767380),(1303,1153061709118447806),(1304,38388006841633956014825492),(1305,1531332181376016466),(1306,37783433305411993916112928),(1307,37783433305410893599178784),(1308,896317493198864519),(1309,9298190461723391656069),(1310,100615448477828),(1311,1387141674270367780),(1312,828762948898160788),(1313,12618144956902162448454),(1314,139654017376430),(1315,139102919516317),(1316,99517816225964),(1317,1441221703438303264),(1318,1139536614974398628),(1319,1860056471401062438),(1320,10330424401798990340103),(1321,1396149973036736550),(1322,139100905914525),(1323,76775608129641511350698134),(1324,13909417040410885677094),(1325,125909248548901),(1326,828762948898046100),(1327,141304224751742),(1328,1126024165750956215),(1329,38387490413869084560539692),(1330,1071983720276615343),(1331,102767402561894836414881874),(1332,7140250064340488503568602849550356),(1333,3514711),(1334,1040455769877504071),(1335,9334881263145278742681),(1336,9408668240540165546134),(1337,1153061709319430239),(1338,1711437685778645084),(1339,1396185707164639270),(1340,1040432681274720431),(1341,1139534965237235890),(1342,12544222866021097578525),(1343,9445854485206171025560),(1344,37782916796576829731733536),(1345,1013431976379195575),(1346,3579091739246321958944),(1347,15790975923781733097497),(1348,12987079838376689066009),(1349,1387177408264028180),(1350,14094753694022032130095),(1351,563000536660877337),(1352,12544222866021097381908),(1353,1544788004811014176),(1354,846777897163235461),(1355,2287666510258040471572),(1356,1008925627770929239),(1357,76472675441738631404036244),(1358,140754200223957),(1359,1950091627557322772),(1360,14362140743),(1361,127008760733831),(1362,1261025489527668741),(1363,140204578291884),(1364,1396146124611698710),(1365,968391031027835033),(1366,12618144956902162473030),(1367,108312969494662),(1368,1153061708313157822),(1369,175933739204640),(1370,1265580222016356412),(1371,117112149426308),(1372,1022420481855627428),(1373,120411020517526),(1374,1531279404817883156),(1375,1531279404817883218),(1376,37783433323425292444385340),(1377,38386973855493776128655380),(1378,1022418282630906004),(1379,117656267792479),(1380,13909259409475521249300),(1381,18740379517029239962648584),(1382,136901614297140),(1383,1376357),(1384,1867944),(1385,9408839379524223475862),(1386,15385147574503235821645),(1387,7010591510958058078358),(1388,125356540370998),(1389,1531305793096949828),(1390,846777897297813668),(1391,9187519004481194483847),(1392,113263389155483),(1393,1040433780048076967),(1394,9408879933363091505321),(1395,6789226075723526119559),(1396,8523224525002509566087),(1397,11363577185613537116185),(1398,8449437548707872874653),(1399,1031448573710205077),(1400,1121496924677243028),(1401,1153058408234655928),(1402,563003285439946777),(1403,30528956027997583424299028),(1404,141304358969468),(1405,8191210148874247389329),(1406,1867817),(1407,141303955308668),(1408,15385147558010427047996),(1409,8449437547608159715461),(1410,2810165),(1411,1148538865957093533),(1412,1031448573240516772),(1413,2531609),(1414,1121499673590669476),(1415,626473226191728014465747501213),(1416,1265564827779727392),(1417,29319845686869884097691656),(1418,1121500773102297238),(1419,1139536614974136484),(1420,1396220891536605206),(1421,9187487472685860454552),(1422,828762948898250902),(1423,26297272838392927807021076),(1424,12986944728738130296861),(1425,71939609680763667063554182),(1426,4685968442362444513312),(1427,846811137941312940441556729943),(1428,1148555359906676919),(1429,9664077865),(1430,2287612455515962130452),(1431,972894631594008597),(1432,139103053717710),(1433,15385147558008749203476),(1434,1031448573777313925),(1435,999917878962200726),(1436,8191183131675536392342),(1437,97318457376933),(1438,1540278906014556182),(1439,1261030437799796758),(1440,1711437685778513980),(1441,6494006103054195196039),(1442,1121500773102297223),(1443,9335065929974743187604),(1444,4612068869479382556701),(1445,130857387729094),(1446,66524614623264),(1447,125358553636948),(1448,1153061707238981804),(1449,28412966877248818111520788),(1450,63777626210742464689619076),(1451,38386863152510234679238678),(1452,1071983720276615337),(1453,4361173682034490242070852326752391),(1454,1720444882952609847),(1455,3136320334185749331972),(1456,27808430103891370167156756),(1457,27808430103891370167140360),(1458,3579051193653321211912),(1459,1153061709319749822),(1460,1787959290313760772),(1461,1270064574820999191),(1462,1130522268155822230),(1463,3173083187703512612868),(1464,1148517422460141725),(1465,38388006895683750760792096),(1466,4685909893919564873760),(1467,76473007717332334281031812),(1468,1396149973036507155),(1469,1026918033095172228),(1470,12987079838376621940768),(1471,1153061709319692478),(1472,846844681832268996679970267158),(1473,1153060607593251003),(1474,9445872501803636400285),(1475,1148557009912176828),(1476,8117540287063797440645),(1477,1823973793681547270),(1478,14094708658021262041135),(1479,421966752096624259329823143097241952206852),(1480,6383334645811997974663),(1481,13023973324872827199510),(1482,12987070831176964505632),(1483,972895730905170070),(1484,208915598639163),(1485,1720444884831576111),(1486,1153061709319749815),(1487,1396146124343336982),(1488,114859759342597480693211168),(1489,544953148775759880),(1490,1135029716073300092),(1491,1783478784793124940),(1492,77380587498732848476881044),(1493,210015244501051),(1494,990910129817288852),(1495,1441221708136013856),(1496,8523251546600273993878),(1497,968378385771675814),(1498,14093884496543492988990),(1499,623989487689483388551901184148),(1500,222105241526313),(1501,1441221702968533024),(1502,4686022485557973057568),(1503,34896786078916439061968400926277350550219581104148),(1504,1531292599561445461),(1505,2287666498711490576404),(1506,2213825479221123907592),(1507,1860056472475123774),(1508,9335115471767049961629),(1509,121332028120386467543837097988),(1510,1720506457818873950),(1511,7674638251220450508936),(1512,8412688192243149996164),(1513,7564052382712339865754),(1514,38388006895683750760775712),(1515,1824027674583752780),(1516,1783495277937418316),(1517,1121517267924459668),(1518,1400689310483333182),(1519,1148536114828992690),(1520,1148557009912430780),(1521,12987070831176427241489),(1522,1585335794821480477),(1523,1130504673687797908),(1524,29319919473846178935898120),(1525,8523395679381877997718),(1526,4624854909797813294788254985568404),(1527,4685743240939995267094),(1528,8523413684433464918150),(1529,38386973832974678278512660),(1530,29319919527918515347783700),(1531,1950128461331185702),(1532,9445881522747927675086),(1533,1144052860663341242),(1534,8523395679932774531204),(1535,1720444885033402462),(1536,7859141737249454276765),(1537,6493974569610130817159),(1538,1126024166489415858),(1539,1396172513025081391),(1540,125354795540508),(1541,1148538315999994054),(1542,3407993),(1543,1148554810150936802),(1544,123709890928846),(1545,1153058408234393753),(1546,1585320401456857105),(1547,12987079838376353505309),(1548,5132021622706343029391896293384345),(1549,1139547610023395481),(1550,1148554809278398648),(1551,1540353681462583378),(1552,9335065929974743072916),(1553,1121497472553697376),(1554,1540298698834763798),(1555,37782510954696409440813088),(1556,65289927187904617560219783),(1557,69521204589670402033369222),(1558,1035946675980648595),(1559,972878684850626695),(1560,65289927187891973176492167),(1561,15436415097),(1562,7969822190145161560199),(1563,1121527164602957921),(1564,129757876101284),(1565,129757876101316),(1566,127008961830981),(1567,6457112614906776092808),(1568,100615448576132),(1569,12282159236),(1570,972895731307823254),(1571,1040457421293019271),(1572,69520245219352135872135336),(1573,1121527164602982497),(1574,53198824209243672341971077),(1575,1860034480363323414),(1576,8449437547608159789189),(1577,14020966716625668907040),(1578,12617964804669589348377),(1579,544987237797478470),(1580,3088695),(1581,115457101791187840623108118),(1582,544969643463712790),(1583,1126026915805282482),(1584,1387141674270367764),(1585,990910679573217413),(1586,544986138151632964),(1587,7268863942938726662278),(1588,10330415389651731947542),(1589,1261061223655587860),(1590,544758000333941088814342766726),(1591,12544222866020157857817),(1592,12655038445049581330454),(1593,5152304035938174120216532316586134),(1594,633902378470199081026469470358),(1595,3375225),(1596,544983389372465174),(1597,140202162692249),(1598,1387155418031472669),(1599,1067452079008948356),(1600,9445872502353392214173),(1601,1153061708313141438),(1602,633894820027031418338370387996),(1603,3579051193654126551065),(1604,140754199945369),(1605,972895731106570390),(1606,1121518367436087446),(1607,6789163011584847675537),(1608,1148557009912316094),(1609,972894631594926228),(1610,2287666511357552099350),(1611,37781219506949421613187094),(1612,619039843558363570424115511442),(1613,140204444491992),(1614,136904298537113),(1615,1720444884832075831),(1616,999917878962176135),(1617,8191327264457945718919),(1618,1121518367436087431),(1619,9371986445218155643015),(1620,1040457422433755271),(1621,1040453574143393927),(1622,71637304344289428509073540),(1623,9445881507354093748381),(1624,1396185707164614678),(1625,1396185707164639254),(1626,1148555910400819431),(1627,1261025489527685137),(1628,1720444884026638391),(1629,1387138925356883988),(1630,9335025395928627650713),(1631,1139528917520195737),(1632,15385134050509878386741),(1633,1441185969645789209),(1634,1441220604396281881),(1635,572025880273731639),(1636,2302073),(1637,990910679572709523),(1638,16913375373),(1639,127008962543780),(1640,1261023840260243476),(1641,8302025743848535875744),(1642,1441221703773904944),(1643,9408852908469007302810),(1644,1153061706366836926),(1645,66498484090639526938230929),(1646,8302034751047790600349),(1647,11437553330685045284889),(1648,138554371571901),(1649,999919528296767623),(1650,139104932864216),(1651,1711436585126035509),(1652,636377653938286083874718392489),(1653,38387453493361538668937248),(1654,25692699239097478362071048),(1655,129757741613093),(1656,1441205211233746973),(1657,1441256890629062685),(1658,75264118773202451481403598),(1659,136903694672025),(1660,999919528296767638),(1661,8449626707038980866180),(1662,1441185969176051741),(1663,8523224525001905701000),(1664,1148518522240155798),(1665,126457663250599),(1666,8523224525002509721750),(1667,8302007711854148894868),(1668,7969880750134456926341),(1669,136903493345433),(1670,1387207095547764756),(1671,1837521980522930254),(1672,222105577119788),(1673,1031424932129874068),(1674,8449626718586067517589),(1675,11806479210458009477145),(1676,3210116305033915244569),(1677,10330568524683177787400),(1678,139654017433777),(1679,9335083926778918805640),(1680,1837528577726980174),(1681,140754200305877),(1682,1040457421293019305),(1683,1842018980395655174),(1684,15385147560759206117436),(1685,549711271537550547573542109319),(1686,1884281),(1687,1040455223477985427),(1688,9445872513898734149806),(1689,1139532205316579349),(1690,2793783),(1691,779215655408902277),(1692,15385147558008279416877),(1693,8818579617206003564698),(1694,13909236889828251287559),(1695,1531274456545771591),(1696,4612235510914549547037),(1697,544953148775776276),(1698,10330361346455935025169),(1699,950360688592978068),(1700,8449563661043385147557),(1701,1139536614974202029),(1702,619042261483807790925434208406),(1703,1400689311288770615),(1704,140204444491960),(1705,14093884498193632993367),(1706,12544348973408069525524),(1707,27808430166940115682902036),(1708,131406002446470),(1709,1040455773099180166),(1710,6752269525636653154439),(1711,136903694672041),(1712,1950091627557437476),(1713,71637267518359673010102420),(1714,8523427204028507168902),(1715,140754199961769),(1716,75263897376242568776720536),(1717,626473226929642813404966813724),(1718,139104932864213),(1719,1130524467044843668),(1720,544968543817842724),(1721,307037240588872628475169177628),(1722,7748752081750438496603893685411872),(1723,7748727289405614060789395989651478),(1724,8707894651364618895557),(1725,1139534415213011092),(1726,136903493329049),(1727,633901773084911518938060529812),(1728,1148557008368713906),(1729,6789226070776663449735),(1730,1540287703248683030),(1731,1396163716931960851),(1732,1867897),(1733,1148544911861473446),(1734,9482775003198496850098),(1735,9664471121),(1736,1148555359436914863),(1737,1148557009912447198),(1738,9335178530961348853917),(1739,1720444884026613847),(1740,38386900045993434027507756),(1741,123709689569425),(1742,140204712927415),(1743,1022438075987951764),(1744,1585320401457225760),(1745,1711437685778513973),(1746,136903760969752),(1747,30829305680793252013326340),(1748,8781690611767021191318),(1749,25691961333321128002977817),(1750,6247229764068414440926157362839558),(1751,29319808824936074953621524),(1752,14906410396427116421152),(1753,999917878961954963),(1754,828759099802173573),(1755,1153060608667254963),(1756,7822122094977765023765),(1757,8744747577974843482260),(1758,8781690619463803961513),(1759,824258249356419222),(1760,67103352950438941372235908),(1761,103915929854108),(1762,1040455773166289031),(1763,1040455773166313607),(1764,1783478785128718412),(1765,1648378493358686257),(1766,1121496924073304214),(1767,8449433044008532385925),(1768,9408965508355497320620),(1769,3320796782121629925382),(1770,8117526774614708363397),(1771,11437373172956055117849),(1772,117661570228361),(1773,130857387704455),(1774,7969822190145161552008),(1775,10330559516384411435016),(1776,9445881522747860566197),(1777,65289853400915678338285701),(1778,130857387212871),(1779,103367843486942513972305945),(1780,56829324605287432133439569433671221335),(1781,103374594950219900188172295),(1782,55616823422432118175875205),(1783,12617996332616565317651),(1784,7896134314484615553175),(1785,67103426665348848495566983),(1786,67103426624814251550908551),(1787,1387199398966370324),(1788,28715308994614063085436932),(1789,13909236883231651323929),(1790,9187491977934352736390),(1791,67103352950426848959185046),(1792,855785096552431769),(1793,855785096552554662),(1794,224854221955118),(1795,15237582618667923464254),(1796,38388006922700398239588400),(1797,824256599484260375),(1798,1441205211233648665),(1799,6789163013784072249489),(1800,1711437685778645052),(1801,15384967400829514850329),(1802,136903694557337),(1803,126457663250575),(1804,1531279404348096532),(1805,1387212592636117012),(1806,10330424396850718212115),(1807,1387177408666705956),(1808,1396149973305188390),(1809,14093884496543895789647),(1810,15385039467769401614361),(1811,855784546662424726),(1812,117661570228375),(1813,887275652884635668),(1814,12986944723789992796192),(1815,30829748429675369062522886),(1816,175934678728736),(1817,222109872152620),(1818,116561924366483),(1819,1396207697866973206),(1820,11363464594523140005933),(1821,1585335794821341216),(1822,14647106637931078631428),(1823,1783460090746355756),(1824,12545173132139743846429),(1825,14647097629632178044934),(1826,15089828495700107870212),(1827,69521425837986203972141206),(1828,631418941572030871145016434838),(1829,53803323994527483543601180),(1830,115465033918169381509677135),(1831,1531279404482338836),(1832,1711436586065633325),(1833,5132021627236235752188212137893910),(1834,208915598770235),(1835,1261023840260227080),(1836,1837518131829506119),(1837,1387164214124453908),(1838,1153061709319823535),(1839,1139511323186667673),(1840,3320805793169309999122),(1841,1040455772025577607),(1842,1387137825308483604),(1843,9335079443514820132892),(1844,13909236889828251312135),(1845,123626574292487310632460309),(1846,17114325164),(1847,6715299436706505596949),(1848,59243416400319521383055493),(1849,1387176309222187044),(1850,53175367061161308051770947012514693126),(1851,222105442885678),(1852,8264952076524132671509),(1853,114859316620739711664037924),(1854,1139534415615705294),(1855,702640708921819161),(1856,1540278906819895303),(1857,77380661330763831890411670),(1858,98966247743509),(1859,810733705034899477),(1860,88520953921552),(1861,27203708975711765798494254),(1862,1040457421158785193),(1863,680110070025592902),(1864,42041297915282863952277048821665562757),(1865,13909236891477518524436),(1866,76472675441732034132869265),(1867,51177306289147568795227908702914912262),(1868,1031427681043259561),(1869,12819292332),(1870,9445872506202152607909),(1871,67103500276666613709832339),(1872,9445872513898734067886),(1873,99516339626118),(1874,6678405983748827086872),(1875,141304358772860),(1876,1387164214124494893),(1877,631425893117061775570681274525),(1878,8523224525002711048342),(1879,10847144917140509089798),(1880,767611684168205080125381959686),(1881,75564874335436931207626906),(1882,6789163015433339699335),(1883,3936481720707616067690205556493691343780249606),(1884,1842018978516606982),(1885,6678523091085048389780),(1886,9371986446864738533545),(1887,11363685274753373192237),(1888,67102135280663800793243798),(1889,1261021641035644935),(1890,6247705145133938837241673724141572),(1891,860288144678985869),(1892,1860056473280561207),(1893,8302007711856162185364),(1894,9371986445216544833702),(1895,75263934134592488791523476),(1896,76170776127303093832450181),(1897,8264843990133075779605),(1898,76775312770053954499559574),(1899,5152304035333416062509536337199254),(1900,4685909891720541347860),(1901,77682819084256840097890456),(1902,64685132304258521911074982),(1903,1139536614974136489),(1904,140202699505868),(1905,4685909891720541560854),(1906,1062255322732092060519150829588),(1907,1026943871618064480),(1908,1139548710340698286),(1909,1148554809681133743),(1910,761192459464155268),(1911,92919001399433),(1912,27203967239144241109311494),(1913,8449626715836214706308),(1914,1031448573710205060),(1915,6789217066326187810969),(1916,1873531533537984534),(1917,1148557009911980201),(1918,6789217066326523355284),(1919,6937351691901245574968838457573383),(1920,450664580647670970096684531737),(1921,123709890871453),(1922,9408965499558397722799),(1923,9298190461723324547204),(1924,1153061709319774398),(1925,1261055726097432583),(1926,127004733988935),(1927,9372067512757542789270),(1928,28412966877232324765974536),(1929,9408915964910768808070),(1930,846844077627690166491336065044),(1931,3210116307782828728345),(1932,8523413693229625057414),(1933,77682892790150197620842646),(1934,7342632904285098229892),(1935,4685909891720541544477),(1936,3579051201351647666205),(1937,1035927981732978822),(1938,138554371571889),(1939,3726634162789846261785),(1940,824256600089084054),(1941,76775312972715938335236246),(1942,1148541615004565708),(1943,8523413693229625057431),(1944,837766849014079633),(1945,633901773822614611312606175319),(1946,3579060210200169848857),(1947,1950128461331210262),(1948,31059764634436025609522584937149896968325214937108),(1949,1139547610023272601),(1950,9445872513898734010525),(1951,115461677160245397711233118),(1952,1144041314113142950),(1953,5152323844490218399908573912236182),(1954,8375623536519538704531),(1955,72241841135667322746634374),(1956,76775608129653608126464134),(1957,76473782489603825087250604),(1958,564555063265756738309625143321),(1959,9445872513898667016349),(1960,9445854485206171025591),(1961,810742502202318983),(1962,8707894651362471190696),(1963,1139540462795194525),(1964,127001042673703),(1965,945824577910272770929064509484),(1966,126459138834473),(1967,1860056473280430135),(1968,9261328500420416733352),(1969,77380661434362019234676893),(1970,8523220018653901979798),(1971,12544794862206637981749),(1972,1040432681274671254),(1973,12986944728737727643665),(1974,9187451426842921345160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2637238,get4 s2637238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2637238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a027b7c7651c65 0x15c7884f619ec2 0x3d0c62540578236 0x2d4e0e68b529e87) (w 0xdce5c383730d09 0x3dc62c084a514fd 0x20dc2a28ee118e9 0x56c30a88711e42)) (q (w 0x312c4d58f5102c2 0x11ac25284810c82 0x22b263ac6570b02 0x3dc463a8ee18bce) (w 0x17b424088a51172 0x7340338be898eb 0x3c860038f4697d3 0xcd263acc751095))) (q (q (w 0x190426d8d511b3a 0x3dce21287aa9ee3 0x31d445c8f711135 0x3dc62f6889698eb) (w 0x29543428ee90d11 0x1876353861c9dd3 0x1a027bac34b0711 0x5847a14f739ee6)) (q (w 0x19043218f5102b6 0x2bf434584a50902 0x12942408a7f02b7 0x2efc325897e82c3) (w 0x3ba473282811eb6 0x143c28186d70fe2 0x2b0c3c38a6b0a02 0x11ac45683d71182)))) (q (q (q (w 0x58441b8afd0aaa 0x58663a889b1e3e 0x28347a4804d0e69 0x299411285fd0c32) (w 0x94c4388f611d36 0x229440f8ee901d2 0x3a629e868b094a 0x2dda4bfc2251e51)) (q (w 0x3d260038bbf879e 0x5842f680e918e9 0x2f12074c16100f2 0x244a5e2c0670382) (w 0x1bc44a589bf0a16 0xda403381c102ae 0x142e26d8837103e 0x2c5a489c009177d))) (q (q (w 0x190274ec5ff1d3a 0x58463a80e90a16 0x58615e8c7c81d3 0x226a074c0e91dc1) (w 0x31d40748e8502b6 0x3a14074415b9dc2 0x29fa03cc15b00f2 0x212a074c4a50902)) (q (w 0x374c4e6407980f2 0x36bc0ab8455022e 0x7345f4839d00ae 0x15e235855500ce) (w 0x56e19581d112dd 0x3d0c43881131dc5 0x312c25281d102b6 0x3c7c41b815b9136))))) (q (q (q (q (w 0x15c40f85ed114a 0x2bf202bcee11136 0x15c7428ee102b6 0x1ad444d8f1f106e) (w 0x212c03c8a5f0d5e 0x1e629e8ee880af 0x299202bc05710bd 0x1854594439d8c2e)) (q (w 0x21604284328a17 0x3ba44b7ced71ec9 0x2f224e6c5a91d3a 0x2a5a53fce9b1762) (w 0x185447c47ef8fde 0x31427d847e9763 0xb34530835b018b 0xe5c4ab82dc89f7))) (q (q (w 0x15c45a4c75857a 0x26414f8b229b5f 0xb1c3f04099813a 0x2c8e1638dce8fc3) (w 0x3ab24c5c3271315 0xc9c6c14dcf8642 0x27fe2be89fe9b07 0x3c6a67ac4cb19e9)) (q (w 0x14745034ead8652 0x34ae0058d2a940f 0x26252bc61514ad 0x74413c4099852e) (w 0x3ac60018eb084f3 0x25d276bc38512f5 0x12842d98c6d000e 0xbbc31886870c6e)))) (q (q (q (w 0xe1408582f50a86 0x2e166408b8498db 0x34aa5c8c1d31721 0x3bc74f4c818816) (w 0x2c3e52a8b0e9a57 0x562748c1d31d21 0x3a7e02b866515fe 0x355a78fc50109e9)) (q (w 0xbec6984d57823a 0x301420642fb96ce 0x9645c386850592 0x301635786571452) (w 0x346a78fcf1f1a61 0x17b440d4f5180ce 0x185430b8c049eb7 0x2bf42d48d4b181e))) (q (q (w 0x301602b884b1172 0x214645985e710a1 0x364c5b3829d1e3d 0x22645a981cd0a9a) (w 0x474357865708d6 0x2d9c4738b189167 0x2d4c635854d0dde 0x83c44d8b19823a)) (q (w 0x2fd2459c8b30d5e 0x171458f4b5388d6 0x21ba5fac1cd1632 0x14040a74f1f8bce) (w 0x2d9c0e0829d1a62 0x16042a68c851b26 0x4743e388b31e22 0x195c235866500ce)))))) (q (q (q (q (q (w 0x26aa0a7cf1f0d5e 0x179c40e87c78662 0x209a0a7c851029e 0x2c7c42281c11382) (w 0x22ce357865717ea 0xf5c45987c7101d 0x21440a78849107e 0x53e02b8c051d3e)) (q (w 0x137443883250c8d 0x1f1e0a484a50902 0x1f1c41fc6b502b1 0x398424447c790e2) (w 0x239c472868d18aa 0x1bc437785591296 0xe5c08e8f511e22 0x1f1e23580670f8e))) (q (q (w 0x20da424c94d1135 0x2146235889b17e6 0x120432384dd1cbe 0x1f1c16a89f3094a) (w 0x20fe41f88b390e2 0x1ad441f86491025 0x1f1c16a89f31166 0x212642488a4907f)) (q (w 0x2bf4428868b02b5 0x22b2459c7c7103e 0x22cc4a6c89b1312 0xcc4324483f907e) (w 0x20fc35a881f1167 0x120458d47c78f8e 0x1ad4321483f894a 0x53c3e3884a9383)))) (q (q (q (w 0x1d04432414f80ae 0x219479a88a08e83 0x171458c47c78d5e 0x2c7c79a886510ba) (w 0xeb436045c5839a 0x195c2a68b67071e 0x171442c88a10f4e 0x9622e2c7c708d6)) (q (w 0x2c3c316865b1dbe 0x3b8c29187a68d83 0x270426e4523823a 0x120443883291abe) (w 0x21923d3c149094a 0x13743208f350d5e 0x52425284810b02 0x216479388968f8f))) (q (q (w 0x23941fc8c5493e7 0xefc70c8ced0ee6 0x259258cc11d08d6 0x3d3468c835d1cce) (w 0x27ce4f988ab10b6 0x47442c8e530b89 0x24bc6b545c58f8e 0x346472983f306ba)) (q (w 0x217c08e82bd1e2e 0x171435a87410cae 0x1e9c58c87c713e6 0xccc194881287e7) (w 0x1d064d588b88b8b 0x1f1e78781351ac9 0x207a497c3330e81 0xfcc3a089f38666))))) (q (q (q (q (w 0x18c0ab43f3829e 0xff42444b1f8392 0x47423581e307fb 0x78c79c885c83c7) (w 0x216c42c87d90d6a 0x148c58c83971e02 0x11ac33287a705ee 0x44c46a41e38d16)) (q (w 0x21c444d8f0f0aaa 0x190c47286b5115a 0x11ac70c85df0ee6 0x4c478745238d16) (w 0x373412986c08f4f 0xf5c56185010262 0x3b6441b87c7115a 0x229434584a51136))) (q (q (w 0x148c252864709ba 0x1b0624081e30b8a 0x21c23e3ce891e85 0x359c40946c18d82) (w 0x191c36086b509b6 0x226a2e2c1e30b8a 0x8c42e2885f0b8e 0xfcc0f189f28b8f)) (q (w 0x56c42846c1829e 0x56e34588a5115a 0x1fc453b85c30d29 0x2ab43c38a6b0e8e) (w 0xf5c42f889b0aaa 0x171c2e2839702b6 0x1b0424084a51636 0x19220adc14f07e6)))) (q (q (q (w 0x56c35a881f0666 0x56e0a783f303c6 0x19f4323815f1db5 0xcbc68f81f7135a) (w 0x784537883682bf 0x184c12585fb0b62 0x161428787490f76 0x1a541ea83f50c42)) (q (w 0x3b6452189b712c2 0x24641df86650aaa 0x252c3ce87790f5a 0x1dcc47283970bbe) (w 0x2c6c44d846b1c32 0x120425288b90a46 0x57c4528efb065e 0x26b20f1c481094a))) (q (q (w 0x56c0f183f38d6a 0x5e44ef414f829e 0x78e214868082b7 0xc7a291c21f18e5) (w 0x53c45a45b18c62 0x17f45e985b4829f 0x171e2248e288b8b 0x3b022fdc5ed1099)) (q (w 0x1bba309ce9b15f6 0x1fbc1da464993ae 0x1b0606c88368cfb 0x24e23a4c0c9134e) (w 0x209440685550a26 0x3244d3846b0e92 0x71c0e6880c8e93 0x44c76987490ef3))))))) (q (q (q (q (q (q (w 0x32419289a714ba 0x47477188b8864b 0x226c192881f10e2 0x2972192c14f00ae) (w 0x53c06480570262 0x1f1a3a4c3250656 0x1d644a882ab182e 0x182c34a87f30fe2)) (q (w 0x2d5c089894d1896 0x15542528871072e 0x226c45c8ad11096 0x229a192c3250e92) (w 0xc9445a45fb8bf6 0xc9435780e8864b 0x1d263578de081d3 0x1abc6d78c8901d1))) (q (q (w 0x12f46e840e9864a 0x89430b831f0bb6 0xe8c2d484fb04b2 0x3a607488b4864b) (w 0x12f62be83ad1e09 0x1eb62d48615181d 0x14f41c287671751 0xcc460d47678d6a)) (q (w 0x3d6c06c88a88f77 0x1f1e06487670f76 0x1f1c40780d9104d 0x53c06487670f76) (w 0x16823b3c05701d2 0x2342d047bb88c2 0x10340ea856d033e 0x1a240fe82010bfa)))) (q (q (q (w 0x14f41c2876b1752 0x1b0440f408d8d6a 0x53c064808d0d83 0x22cc3b3805701d2) (w 0x22d402b80e90d6a 0x23943798efe80af 0x2363a8875511ce 0xe5c3078bdd180d)) (q (w 0x183e742814e81d3 0x22b23b3c057125e 0x15c34588710f4e 0x3d123d3c7670c1e) (w 0x37340068edf059e 0x7446ae81311bda 0x21c445288370666 0x15c06487a70bbe))) (q (q (w 0x1e9e0a780e50c1e 0x73c22e8eb70b15 0x323c36588070e36 0x155477181130242) (w 0x39c1cb82311136 0x32402b833301a6 0x183c3b387a7029e 0x15c3078f3b10be)) (q (w 0x53c197883e829f 0x177c44b460f80ae 0x22b460c8a6e8ecf 0x12940af88b91092) (w 0x183c1978efb0902 0x2292307c057029e 0x57c30787a78bbe 0x15c0a78481094a))))) (q (q (q (q (w 0x15e02b814f07e6 0xc920a7ca2909cd 0x15c45a415f859a 0x26643a88e7480af) (w 0x39dc53b873f11ce 0x1b2c1cb82bd1b4e 0xfce30c83ea864b 0x2262273c2a706f1)) (q (w 0x2072307c8450bca 0x203a3e3c80f0bca 0x17bc42545eb8bd6 0x29647ac86948fb3) (w 0x246447285551486 0x57c12c47ef8f9a 0x17fc7ab840c82bf 0xe7432b8a5502be))) (q (q (w 0x26cc52d82e082bf 0x1f5c36b80e506d2 0x19ec533483f8c7a 0x1f6402b48498a02) (w 0x1fbe1cb87ee90a3 0x1e2242dc6350631 0x175c14e83d31d1e 0x22a62d4822514ca)) (q (w 0x29c2451c5e31145 0xe3c34a48b3864e 0x176431a860b063e 0x12a41e981130bae) (w 0x155447289191486 0x9e60648278925f 0x20722e0c5c1094d 0x9622eec81b0bba)))) (q (q (q (w 0x228a49cca291706 0x18b434248a38bd2 0x18d41668ae4929b 0x258610f83a3062e) (w 0x3af24d3cd8900ad 0xc7c0af89d7853a 0x112410f82f71c96 0x21920afcd2516b2)) (q (w 0xaec16682df15ca 0x7842fe851302be 0x24bc66785b5090e 0xeec08986d71296) (w 0x31e43eb87cf0f9a 0x1204252863d1366 0x16a476f821f08d6 0x214469283d300ae))) (q (q (w 0x226c02b8d2d134e 0x277e06f881c82bf 0x3af20afce8502bd 0x16a476f88a912c2) (w 0x214419389a700ae 0x15c0af8d2d1153 0x1b5c4b8887082bf 0x214a4b0c63d0fae)) (q (w 0x7844b088111d26 0x18f44d983bb199e 0x269c02b815f1d0a 0x2582408c0571a5a) (w 0x26cc1dd8ccf03c2 0x217c4d3805710a7 0x1a9c206496182be 0x6642e288490a62)))))) (q (q (q (q (q (w 0x7440ad83a506fe 0x120445c8f6715ca 0x36b20adc5a91dbe 0x56a1d2c24d06be) (w 0x39ac3b78cc10c96 0x11ac25288710fde 0x252c4d385ab10a2 0x15c0af863d0f9e)) (q (w 0x258406485bf1022 0x15c696885f1136 0x25944eb831e82b7 0xb8416f835d0576) (w 0xeec2808ccf03c2 0x2d6423589b3090e 0xf4c63c8113043e 0x1b5c4d388511a4a))) (q (q (w 0x18f43e7894b0fae 0x22a40ad8e8500ae 0x57e02b8d2d10be 0x14c602b89a710a6) (w 0xa0457283251171 0x14f40ef8a9b04ae 0x21c441b8e851cd2 0x56c2d5823108d6)) (q (w 0x214476f85bf0c7a 0x269c2d4815f107e 0x39c06980c900ae 0x15c696885f0a62) (w 0x15c7158e8c82b7 0x57e42889a702b6 0x2dc2192c0571a5a 0x22e441b8ae504ae)))) (q (q (q (w 0x226c43887ef0a26 0x1f3c4a5848508d6 0x324689846b0c7a 0x15c2d48edf064a) (w 0x56c4288e8d0776 0xc9602b8d2d134e 0x14c60648d1310e1 0xbcc45c82bb1961)) (q (w 0x20dc1e983851d56 0x207c08e80d918aa 0x14c406481f708d6 0x239442889a702b6) (w 0x18f43eb87cd0e8e 0x57e0af832500ae 0xadc1968eef1a3d 0x56c4d3885102be))) (q (q (w 0x211202bc0571a5a 0x23f40a8415b9ee2 0x57a192c11302bf 0x5420afc473022e) (w 0x7ac3c9453191b6 0x12a22e2ce5b05c2 0x38cc1da476f8236 0x20fe6b6889a9023)) (q (w 0x3d8a424c8b51102 0x3dba428c6570d5e 0x2fa434a8da108aa 0x1bbc48c85551b2e) (w 0x19c0ab86f90f4a 0xa944bb4853839a 0x9642838bc5067e 0x1a1474e883706ba))))) (q (q (q (q (w 0x368422a85011dd2 0xe745398be90b12 0x214c57f88b90cae 0x1be44cc87a51cca) (w 0x21c403381570de2 0x182c0e685a90cca 0x2b4402b88491896 0x2a6c31b8a78867f)) (q (w 0x310c1e581090942 0x11842ce45079ed2 0x212c19f88b490a7 0x264a19fc81f10be) (w 0x542454c0f708f2 0xb425148c99192 0x23f61e58b3511b7 0x142a4b0c6150d59))) (q (q (w 0x2a242c4883d0a9a 0x103431e87d512a2 0xeac67e8864934f 0xaec18f49f3871e) (w 0xcfe3ec833e9487 0x29660408109033d 0x5e40d58d9b0145 0x1a6452c800c94b7)) (q (w 0x12946b488828d33 0xe3c5214a6780ae 0xda454282dd1487 0x87c6b388391e66) (w 0xca47568ed494df 0x290c1da4a71843e 0x1d6453888c305ba 0x142c45e48c3843e)))) (q (q (q (w 0x15342aa8a71081a 0x19ec46187a50b12 0x14040898a6f0ce6 0x150c0e6853f0a5a) (w 0x290e6b38f329187 0x103445e89f312c1 0x290c3398a5f1072 0x1e942c4854d0aaa)) (q (w 0x54437b86f90eae 0x14b429f81cd1186 0x22d229fc5010a86 0x18c40898d050652) (w 0x239448c8d769187 0x22f40e681510dde 0x290c32b88c31ace 0x230e10f894d0d0a))) (q (q (w 0x9046da8277040d 0x1bdc3ab8e0c92c3 0x9c474d49f382a2 0x16a4343831712c2) (w 0x29c4797862d0c6a 0x22d410f84a50652 0xcfc533853f1186 0xe3c33e88bc8a7f)) (q (w 0x18a4192831f1a02 0x90a192c2dd0576 0x734192467d9a3a 0xc9610f8a431ace) (w 0xd2c148c29104b1 0x3cbc1378635062e 0x87c1948a710482 0xb840f08325116a)))))))) (q (q (q (q (q (q (q (w 0xcfc252853f06ba 0xe240e98a02864b 0xb346db827b04b2 0x27c1c78809063e) (w 0x230c1ae83b9076a 0x14c089850108a6 0x55c0a885890b16 0x87c5218d67039a)) (q (w 0x29c40898c6a8a7f 0x25443a9853f116a 0xc9439c89990dee 0x217c02b8849067e) (w 0x1ad46b3432590e2 0x1e8c4bf8a448a7f 0x1a144a686310baa 0x14fc45a4849843e))) (q (q (w 0x1a1c0158d6e8a7f 0x7540848d63033e 0x35b443348c38a6a 0x15c192853f10e6) (w 0xe647454325867e 0x11c446c82dd0876 0x2eac6d086290c46 0x1f5c36b8555125e)) (q (w 0x1f544a887cd1232 0x26042c4453f8c7a 0x2e74680854d0576 0x44c29f88870cae) (w 0x1be436b895102a2 0x73431e87d70faa 0x14fe02b885510f6 0x150c4188a891079)))) (q (q (q (w 0x382c1da48558a02 0x235a4b0c1c119a2 0x235e1dc81570546 0x7341d886911141) (w 0xa742d8811302a2 0x17543d1860b148a 0x2154342894d0c96 0x24643eb86f9043e)) (q (w 0x16c63ea89510f9a 0x14b441881cd134d 0x1a1421785010a86 0xda42d8865712be) (w 0x14b631e821f0a7e 0x195c3d1888b1091 0x20c42a18685129a 0x7844b088d7039a))) (q (q (w 0xb7417082bb0c52 0x1d6410f853f0a5a 0x1be43e688e50dae 0x310a296c63d0fae) (w 0xabc4bf824300e6 0x724418880114aa 0x7844b088d7039a 0xd7416e82e10576)) (q (w 0x1d6437c86d70a5a 0x217c10f863d0fae 0x14fe6fb88d68a5b 0x16c61b48d0d12c1) (w 0xb345728edf169d 0x215610f8d010c6a 0x90c1388b310d0d 0xb7c572861503c2))))) (q (q (q (q (w 0xaec31a82cd11e6 0x87c6808657043e 0x222c1ae853e9117 0x55c089805310aa) (w 0x215610f81cd02a2 0x55c08980531115 0x18d455148d782a2 0x87c680888b0d32)) (q (w 0x3a4234cc8310a86 0x1a64621810900e6 0x235c0df81c91002 0x307a34cc8310a86) (w 0xb746c88d8b0c52 0x20c434c835d14aa 0x23942d8885510f6 0x1f343ac86f90dae))) (q (q (w 0x87c02b863d0fae 0x7e459a46998cae 0x1a6442f48558b52 0xc94296863b0d76) (w 0x23cc593452d867e 0x1a3c1c7860b0bb2 0x1554497862311b2 0x20b2347c91911ca)) (q (w 0x148a34cc5350a7a 0x66c34381b10c5a 0x90c103827504ee 0xe3c46183b70546) (w 0x75410f831f1e56 0x784224867c840f 0x18d447982df0f46 0x302233ec21f0576)))) (q (q (q (w 0x1a644408f2b040e 0x14fc1ae80530cfa 0x15c0a881570226 0x1b5c3ac86f90b62) (w 0x81e10f863d0fae 0x3c6229fcf2b1b11 0x19f631a867d1546 0x18f43eb86d70a7e)) (q (w 0x5dc798453f894a 0x204016819b0486 0x1ff40068d371d22 0x10c4051419b905a) (w 0x5ec0d586071b36 0x5ee32d835b0d0e 0xabc04a8c4d0485 0x1fdc69b817b04b2))) (q (q (w 0x87c00688551186 0x33fa0bdc13b0282 0x341868e9b03e2 0x66a0d5c1410276) (w 0x50434c821f02f6 0x12aa0bdc1ab0276 0xd7416e862907f2 0x44c0a9805302f6)) (q (w 0x1f3447280570a7e 0x87c3ac86f90b62 0x18f43eb86d70cfa 0x275c5ac417b894a) (w 0x6fc0e4817a8337 0xc9442f8d9d040e 0x296a0bdc52d067e 0x1c9a0f8c08103aa)))))) (q (q (q (q (q (w 0x13aa103c36106da 0xc362ac84710ca6 0xbea192c42107a1 0xbee32b86b10ade) (w 0x5ee40f817b10e1 0xcfe1d182cd063d 0xb721adc21f0d1d 0x18d418b4361857e)) (q (w 0xf4c305838f0bb6 0x12a4256895b11b2 0x1f5a275c8e51232 0x14b608e863d1e6e) (w 0x18f43058de51bf5 0x38dc08e891918b6 0x217a29fc11d11ce 0xec463045b18a5a))) (q (q (w 0x1be436b82ff02a2 0xaf431e87d70e8e 0x1a6417d43b1823a 0x4746358cd110b2) (w 0xec44328cc900ae 0x14fc63b43b18b62 0xec61d8817a8b63 0x37ac13283411c5d)) (q (w 0xc0468d8c610512 0x1be436b88e51bae 0x18f43eb87cd0e8e 0xd0608e82bd130a) (w 0x379c3e18f5912b5 0x5dc66d86068cfb 0xac415782591792 0x181e07b89ec82ef)))) (q (q (q (w 0x22041d88d6d1169 0x239c65947c380ae 0x3b3450648598dde 0x90c15781770b52) (w 0x2964303800d0442 0xb7416f835d03c2 0x200441889990a86 0x32cc6358cd10e7e)) (q (w 0x54c029868b057a 0x5de08e8151037e 0x18c0bb81cd10f5 0x47402b815302a2) (w 0x5ec08e87c310b2 0x1f0e17d88bc82ef 0x1f0c6b682fb110d 0x216602b8cd10d32))) (q (q (w 0x1f0e29a8d6d0f85 0x220c44386b51e11 0x239c6eb838f0f86 0x15c08e88590dde) (w 0x22842a188508f87 0x31ac418889d10f6 0x214602b811d19a2 0x2e1a42cc3b11169)) (q (w 0x1a9c2ba840d1c36 0x219645086af1922 0x16341ec84170801 0x25dc38c8459042a) (w 0x105e2a785530e46 0xd9c170825d0771 0x37ac20b87da9117 0x1c8c38c82150002))))) (q (q (q (q (w 0x16fc0e6888b023a 0xe4415e811d0602 0xaf44328dd7072a 0x1e9442c8dd7071e) (w 0x239c47287630eae 0x1bd437b86f91332 0x8c442886f10dde 0x5ec1d881770f86)) (q (w 0x239448c867c82ef 0x217a20bc555023a 0xe3c432417782ee 0x26644738dd71966) (w 0xaf408e86f10dde 0x190a33ec8451ea2 0x32cc3a047c395fe 0x47463586ef11ce))) (q (q (w 0xcd445a89c10cfa 0xec40bb817b05ee 0x23643f7417790be 0x24641cb855502f7) (w 0x5dc40f43b18f9a 0x1f3448c817a82ef 0xfc256417b8aaa 0x3cf233ec1210602)) (q (w 0x366c23347ef8a86 0x22d2422c4210882 0x11142ed48518bd2 0x10844228ae3081a) (w 0x12846bf85a1070e 0xdfc316862f0cb2 0x14d42d08d7f1ee6 0x2166419884583aa)))) (q (q (q (w 0x3af2432c4410819 0x148a46bc82b1b86 0x16a46928f19009a 0x24be34588710a47) (w 0x175c2ea84490819 0x19642508ae3078a 0x257e2d4862f0cb6 0x257c34281d511ad)) (q (w 0x21642d48e9d125e 0x129442cc5350d16 0x15340bb80d70192 0x1efc485485190a2) (w 0x13842a189930946 0x6344e647bf894a 0x66c621829f1092 0x1efc42a8b591d7a))) (q (q (w 0x214443588310a86 0x1a2c06484a50a9a 0x37a20c6c17701ae 0x18b4318864b179a) (w 0x367c1668de89093 0x101c21583890c3e 0x1a043d5827b1b86 0x212634588490d0a)) (q (w 0xe9c349864b1a61 0x239448c8849071e 0x20e410f863d0f9a 0xf1c62148499056) (w 0x18c429a890314fe 0x18bc33c84a110e2 0x21c2428c3870a6a 0x65c31b81b1063e))))))) (q (q (q (q (q (q (w 0x10ac21884a1034e 0x2b8c42886810f56 0x16446bf838706fe 0x3243e48535108a) (w 0x3242d588490363 0x20ca1bfc53501ae 0x1a120d8c0d70362 0x16a474e88d712be)) (q (w 0x182c4ae45918a6a 0x1eae6928b5907a6 0x21644af85451205 0x164429a85a91d3a) (w 0x1a2c06b837f0362 0x6c625281770192 0x239448c87ab0f7d 0x2274418863d0f9a))) (q (q (w 0x35c06481b110d6 0x20da0c6c18d02ee 0x211c2fd41b181ae 0x16461e2840c86ff) (w 0x94c29a81d50a0d 0xdfc3ec887300f2 0x226c0bb833d0362 0x1e602b8881031a)) (q (w 0x1f340c6c35b10e1 0xdfe03c88b50c7a 0x141e2c080c90f7d 0x18bc31b8a79161d) (w 0x141c27085431326 0x20dc2c080c9094a 0xdfc19e887101ae 0x15c440807902ee)))) (q (q (q (w 0x36541e88d6e80f3 0x230c6b1819f0116 0xdfe0ea8a551536 0x7542a685231b11) (w 0x141e0d884a50d16 0x256c3ed843d0f79 0x3aa4393443d895a 0x46c4bf86cb0576)) (q (w 0xdfc140843d0226 0x16fc5d587ab114a 0x35c34c80cd01b6 0x24643eb86d700ae) (w 0x18f43e688e50192 0x1aec43881b10a0e 0x10f60bb80790d16 0x141e02c83d911b9))) (q (q (w 0x175a21ec43d1169 0x23cc0a083f387e6 0x89453c8b390c6a 0x8a40a080508a47) (w 0x3403d83e50136 0x128404380830b22 0x18bc32c819f0c0e 0x21e5878a551536)) (q (w 0x50425083cb0019 0x29e459c8637059e 0x148c1bf4087810e 0xdfa043c1d5010e) (w 0x128c31b859114f2 0x163c2b685631326 0x1a6406484a5010e 0x21cc06b883900ae))))) (q (q (q (q (w 0x1aec21e833d0fb2 0x1e60bb80790d16 0x1e4043c0571101 0x46c283407990be) (w 0xdfe29688b48137 0xdfc43083970b61 0xd6c418407980f2 0x940d5437f9056)) (q (w 0x356c31a8d9f062e 0xca410f8c430282 0x12944358d6714e2 0x359a0c6c18d1ada) (w 0x3240c6443d94e2 0x14c0d58316831b 0x73479781550c6a 0x1294194821f087a))) (q (q (w 0x21c421e811300f2 0x5dc0c686ef107e 0x15543f4418d80f2 0x20c40e6837f0a0f) (w 0x35b40c685010a86 0x220403c817701ae 0x20fc03c418d80ae 0x148e6258ad086ff)) (q (w 0x1a3c79f8225161d 0x35c41b8d3315fa 0x14b642589190aaa 0x14b437781cd0da5) (w 0x3a54129896e8ac7 0x117441b880703a6 0x52c2c4858b0a02 0x14b43cd85630226)))) (q (q (q (w 0x35c34580c9094a 0x5dc43885550b02 0x21c1bf818d00f2 0x31c450d89c880f3) (w 0x6362aa83971966 0x21c03c811d06fe 0xdfe0e48cb680f3 0x217a296cf4f0819)) (q (w 0x3974774407980f2 0x16c610f833c8ac7 0x5541ca80671b4d 0x17ee7408dd70602) (w 0x22e469982fb1135 0x1fba17dc17700f2 0x22e2303c6571cba 0x37ac6d3469980f2))) (q (q (w 0x69c285840c8f57 0x128c621802b078e 0x34042d88318834f 0x18dc32b83ab034e) (w 0x1294270899308ee 0x6c42a180c90b02 0x69e0bb82fb0d32 0x73408e82bd0bf5)) (q (w 0x21c43a386f911ca 0x36c31e87d70f9a 0x13844c98469019a 0x142e25280c90b02) (w 0xabc04a83ad0541 0x74c74a86170436 0x69c28588b48b63 0x5dc17d81b10b7e)))))) (q (q (q (q (q (w 0x364a0d3c0571102 0x6c217dc6150afa 0x5dc34c86af0c0e 0x2e1c29641b1834e) (w 0x195c72e82fb14aa 0x6c4443882d0d5e 0x5dc06b807900ae 0x5de42f8079834e)) (q (w 0x28a0d3c34d0711 0x207a0d8c02b004a 0x11c425442fb82ee 0x1afc37080ea8a17) (w 0x17ee2398dee8a5b 0x2e9a303c1d31d29 0x1a666d0858b0e9a 0x14b409184730951))) (q (q (w 0x16c62a185b08247 0xe3c0b581bf152d 0x341418e806f0576 0x87c19389d1001a) (w 0x1ef653684a68e9b 0xb740f286251519 0x1f343ac86d71232 0x3431e80350fae)) (q (w 0x1d3445a88b91096 0x32426b883706d2 0x226c07f810301e6 0xc9c76541e585f6) (w 0x1efe3ec88b48e9b 0x212a3a6c4d70e9a 0x1d3444d47c99656 0x1a520f2c1e505f6)))) (q (q (q (w 0x217a3a6c8d90f7a 0x32ec43841e583ca 0x1f5c36b87bd906e 0x32407f88b50c7a) (w 0x1d449f47db85f6 0x1bc49f47e989ae 0x2d1c23c87e9001a 0xcdc3ed82fb09ae)) (q (w 0x1bc3ec41e583ca 0x40c45a800d1252 0x79468384d701e6 0x79642f82fb09ae) (w 0x40e07981031235 0x10343edc4450ba5 0x15341e9859d0842 0x1f3447284a90956))) (q (q (w 0x1fa431e88b48fd3 0x3084089853503b2 0x2d1c23b863308d2 0x79417d84d70206) (w 0x21c081c83f1136 0x79e4ab81e683cb 0x21c23f4c4db19c9 0x212c1ad83b18762)) (q (w 0x126a1adc63d0f9a 0x4c44a347ef88ee 0x5445858c609067 0x70c06b8908907f) (w 0x26644728f14908b 0x21260a886f10dde 0x126a428c4770c71 0x21663408c6312ea))))) (q (q (q (q (w 0x211615e83691089 0x20fa430cee71139 0x32f40d3483f823a 0x259423b8cd7125a) (w 0x3dd20d3c4d70a6a 0x111466c88f9125a 0x135c2d2859b03be 0xf942ed45a58ad6)) (q (w 0x43a2edc619044e 0x173c6eb48c3816e 0x235e770884a8b9f 0x239c47283d31701) (w 0x55410486ef0bb2 0xf3a46cc11d1596 0x36c2481cb77080e 0x145c2c64207840e))) (q (q (w 0xa941db451788b2 0x81e10383951213 0x14b2484c3991211 0x9bc159490b8bf6) (w 0x1e463c885249253 0x19f2496c5fb1c89 0x1d1c366892d120a 0x1f3447285fb0fae)) (q (w 0x23946ba858a8bf7 0x11542c549059232 0x1e5c48d81ba925b 0x201c30383ad012a) (w 0x744695845308ba 0x10342fe80848f2f 0x1e5c2be85750b22 0x21607f854308a6)))) (q (q (q (w 0x1012229c32314b9 0x47c71e479788b2 0x1d9468883b49237 0x1c7a497c51706d2) (w 0x474634493f8722 0x36c06686cc92af 0x162c1fb84ac92b7 0x1b141fbc5171b92)) (q (w 0x3b24aec0130196 0x4c01d895d08e6 0x5540a884a9095a 0x3b617d881c8077) (w 0x1012239c5bf1a59 0x1ef423880e10bf6 0x115404284a7106e 0x1f5c36b880707ea))) (q (q (w 0x18f43e6845d11ca 0x1f544a8858b1b42 0x2166c488710c7a 0x17ee21284210b69) (w 0x38e41dc47bd88ca 0x24be15e892f06d2 0x3fc0e885431535 0x195c6c8892f106e)) (q (w 0x362443885a91dbe 0x2142a685530a9e 0x1f543ac86d712a2 0x217c3ec863d0fae) (w 0x21623980ed1a5a 0x22e2076c17b0c79 0x34b4042863d0762 0xc043d58154810b))))))))) (q (q (q (q (q (q (q (q (w 0xe543a386f911ca 0x36c06687d70f9a 0xaf41a0863d18ba 0x178c437885d023a) (w 0x8c4042814902ee 0x1bbc01d40858fb2 0xe5c20b8b931202 0x347a01dc11d0aaa)) (q (w 0x207c19682b71dda 0xb2447b863882ef 0x5ee32b8ae506fa 0x16dc0bb803b1172) (w 0x3a342d488551a96 0x15c6c481f71a5a 0x21443882d50fb2 0x2162d888068077))) (q (q (w 0x3fc042835b1171 0x73c0e38231106e 0x207c3ec803b1a5a 0x207201dc03b039a) (w 0xe8c0cd40858bc6 0x1346e782fb1316 0x16a42248edf07d6 0x34b46c48b591a4a)) (q (w 0xee25287d90076 0xc7a0cdc477160d 0x69c20642b78282 0x14d44b286b10b4a) (w 0x69e48785ff0bfa 0xe921adc56b1e59 0xe5c29f43a5857e 0x2e2c55286ca8763)))) (q (q (q (w 0xade11482b688e7 0x14fe10f83211c05 0xbca2d2c0af0a59 0x16ce34385b18b66) (w 0x40a3d5c03b1135 0x34b401d82fb034e 0x90a01dc7ab1b12 0x96455188f30526)) (q (w 0x70441b410395c6 0xec43a883b5034f 0xd740bb88b9072e 0x3242ec871070a) (w 0x40e16582c90206 0x344c4af885d0b65 0x1eac2db817b0a6a 0xec0fb8e8d0206))) (q (q (w 0x16a43ec88551dbe 0x18e22d9cd2d1b12 0x7dc08185b70cf2 0x20da081c5a91dbe) (w 0x22e41d886ef19a2 0x21c40648177023a 0x42c24a81031d32 0x3b7c42a817b0b66)) (q (w 0x16a40fb85b71d1a 0x34b46c487d90076 0xab4364872a8077 0x229c2f0884c8207) (w 0x28746388c2482ef 0x1fda0bdc555023a 0x6121d8c1c7039e 0x27940b6816700e2))))) (q (q (q (q (w 0xb6a0c2c1d7185e 0x1c5c0f5871f06be 0x48475482151b4e 0x1b5c529868d05fe) (w 0x8fa10ac2bd0e8e 0x7d477b82af0f06 0xcb403b81dd0102 0xca47568642847f)) (q (w 0xc7434f86428b67 0x133c64d478391e6 0x1fde0868b028f57 0x54242eca09090d) (w 0xddc51a48a781be 0x82c10648f78a32 0x8362f8897c8417 0x1da43c7850d0a59))) (q (q (w 0x15b4429450d8d8a 0x107e20f807e8a5b 0x8aa20cc4190bf1 0x214e2ea85d3009e) (w 0x147416e89db0cd9 0x3b92336c37701ca 0x119a480c6f71352 0x76c2cd84090816)) (q (w 0x55a487c5290b3e 0xa741d7492f806e 0x257603187fc875f 0x1232487c55f121d) (w 0x1be406e8157002e 0x257e3ce894b0f4a 0xfba0cdc52f0335 0xf842e943ef896e)))) (q (q (q (w 0x3c3425349618c2a 0x4c0a8496597fe 0x2e64391401382aa 0x94121496f98a6) (w 0x324a4bac1f90b72 0x242c09149818c6e 0x8045628b348247 0xdc00b8b5e9217)) (q (w 0x5440ab848d090e 0x18f462c8b9e9317 0xe439d4993969a 0xc0c00981550586) (w 0x2de437c899305fe 0x1cee31e87d70e8e 0x219a495c92b1719 0x36a24c9c86900ae))) (q (q (w 0x94c1128789053a 0x269e0e487a08f13 0x16f24e0c0251449 0xb740f08625041a) (w 0x173a106c36b05c2 0x24846c245cf857a 0x1bc4377899911ca 0x35c24e4c0d719a2)) (q (w 0x1abc30e49cd86d6 0x15763bd855c93af 0x1baa2ddc5fd0b75 0x1bae15e80d301ce) (w 0x121a3bdc0d31c85 0x11041f649ed88de 0x19561cd86549407 0x286e17f89671c19)))))) (q (q (q (q (q (w 0x128a50ecb0518a9 0x326c5224a258a6e 0x3512521ca0d0baa 0x15643b74a598392) (w 0x33429086cb08e2 0x1db406d80df01ae 0x184e0a286128a43 0x1db626881331369)) (q (w 0x325a3b7c6af1539 0x37436549b5857a 0xa6430f4a5b819e 0x127a52fc5d70ba6) (w 0x19c6ef4a678996 0x29be264849a94db 0x25da538c0830329 0x29ce28a85050aa6))) (q (q (w 0x307253fc6b3195d 0x26847a84a8589aa 0x7844e649a188d6 0x289626b8a249513) (w 0x2a6e2b681d91901 0x12aa552c55f1941 0x19744284aad8c46 0x2bee06686c290a3)) (q (w 0x28762358a1d11c1 0x1e82582c8ef1cf5 0x266458247a1839e 0xa141c88a72960b) (w 0xee41da858d0b16 0x22fe28888be94e7 0x191a583c4d302b9 0xf5446e4b1989aa)))) (q (q (q (w 0xc446d4b1b8aa6 0x28fc585815491b7 0xdac27e4b27823a 0x154c22a899a89fb) (w 0x84c32481549673 0xa1c2e44b4780b2 0x1d0c50d86270f62 0x8446038395060a)) (q (w 0x36d46214305823a 0x4f40a1800c8c4f 0xc40168a668e87 0x111c2c8402d88ea) (w 0x11d45fe84c309da 0x174c22684be89db 0x112422684c48f63 0x16401e81549437))) (q (q (w 0x12e0258bf094cf 0x126a509c3e11425 0x98c4d84b4f87a2 0xaf44e6426984d2) (w 0x46c02a82ac939b 0x1c9c38f86cb0e5a 0x1561dc83b5050a 0xe2e0cb838b033d)) (q (w 0x8325abc55f19f1 0x1f5c3e786d711de 0x2e062b9859096cf 0x28925c1c3cb1ce1) (w 0x3e424e4a2581fe 0x35c54b4b8b88f2 0x1a425c9c2bd0382 0x246428687df087e))))) (q (q (q (q (w 0x1d4400c80d1007a 0x13f454b8c950a3e 0xaf44fe8315076a 0xdc41cb8b930c9a) (w 0x14362b48dc089fb 0x5b424e8025156d 0x77c29b8a25186a 0x24245eb87268a3f)) (q (w 0x289609684c28e4f 0x152e203840b0a95 0x191a55bc55517a9 0x2fc25cec4db0d36) (w 0x1acc5d84b9f87d6 0x2ea60778ece974f 0x190432184d30669 0x11745888b1e9757))) (q (q (w 0x2ec62698e149623 0x12dc3c48a451b51 0x1d0e3a18bfc978b 0x167a087c007021d) (w 0x10ac4e04bcd8ad2 0x27060fc85b70b72 0x30da5a9c51116a5 0x13dc31c4ab19562)) (q (w 0x2ee05b80bb0982 0x13c427680bf0c71 0x11d405d849d093e 0x23242c640bb8b52) (w 0x13c6664815489db 0xfb227bc0090175 0x131a464cc0b19c6 0x1643624bd3828a)))) (q (q (q (w 0x19343e84bd580be 0x2fce0998cf897bb 0x2a625facd3b0d59 0x134c5f94a998b02) (w 0x132c23a84be97e7 0x30161ed8976897f 0x184a605c623193d 0x11542c2461383a6)) (q (w 0xf9c2614c178aae 0xb3c09f831a9833 0x32945058c8c9837 0x30760a18c189417) (w 0x1a92087c00b021d 0xf2c5d646a58cba 0x1cee12f873a975b 0x1aa4698829d1431))) (q (q (w 0x282c5ed4c1f8cae 0x308623a84cb18c6 0x23da1f1c14307c5 0x282453e48f78c9a) (w 0x1e9436b80e51413 0x1ab2612c79d1296 0x7740474c35896a 0x187a047c0a50152)) (q (w 0x16a476f41dd853a 0xac21683ce989b 0x316e792824298b3 0x241257dc0db15f5) (w 0x9bc14849058aaa 0x544c242918696 0x20ba4c2c9c701b6 0x31a642b881701ae))))))) (q (q (q (q (q (q (w 0x1b3a638c1c71a81 0x1b3e16382ef061e 0x894532829d063d 0x16a46ac85d698e7) (w 0xbba63bc47d0016 0xd2e163834b0616 0x13ec46782e71de9 0x11e431780090b52)) (q (w 0x1752060c0c108fa 0x2f4060834b18ee 0x4fc1f540c18b52 0x175c2ea831f0892) (w 0x30431c83550016 0x2bba1a5c5a9058e 0x2dc46784fb85d6 0xd541a586cf01f2))) (q (q (w 0x30431c8359069e 0x2bba060c2c70b52 0x16dc13d82f301f2 0x16a4112825903fa) (w 0x7721a5c0c1058e 0x2f418f86390d46 0x175c22482c7016e 0x2de2d4834b0baa)) (q (w 0x7f42db827b05e5 0x96409d8c72817b 0x16a406080b7017a 0x31cc30f40b7858e) (w 0x175c2ea804d07ca 0x342d482c70452 0xfcc53240c1816e 0x2bbc1798a29044a)))) (q (q (q (w 0x16a406080070402 0xdf412c40c1858e 0xf2405e82f30c12 0x8042dc85b715de) (w 0x17545328229001a 0xd2e05b82c70b52 0xe8c0628a291d65 0x3046c086570c2e)) (q (w 0xd2c16385a91a96 0x288c6a485b68183 0x18e423f84090c12 0x2dc16385a9154e) (w 0x2bbc05e434f8182 0xd5616385a903fa 0x16a41148a450bad 0xd3c05b800d0696))) (q (q (w 0xf24304434f86aa 0xd3c10085b90b6e 0x3061aa80c10b52 0x18646398e290bad) (w 0xb1c2d480c1044a 0x2cd400640c18696 0x8a41a5c00d0402 0x30405b85a90baa)) (q (w 0xfce100800c869f 0x7f405e84950b71 0x291435183a30c72 0x175c0268c73063e) (w 0xb1c2d4834b0452 0x3061a780c1016e 0xd3e2d480b70695 0x1822367c3e71cc5))))) (q (q (q (q (w 0xf2417985b706fa 0x16a4006802f155e 0x29941f985b894cb 0x175c112835504b2) (w 0x1b3c1a780b7058e 0x18221f9c5a90182 0x103423d86390cf2 0x16dc57783c905e6)) (q (w 0xd5400682010b72 0x1b3c1a780b7058e 0x3041f983e10b52 0x30623d8a7a816f) (w 0x80420683c90b75 0x212c4d38806869f 0x198c205861e86ab 0x1854428840c87e7))) (q (q (w 0x205402b88168b77 0x210402b884290a3 0x18e4351831e94cb 0x6cc0728a0694f7) (w 0x281e623800c8367 0x96263bc5910b69 0x333c1ce81f3067e 0xcfc19e8946867f)) (q (w 0x13405b84df0b22 0x2672642c22907ce 0x22dc41b888f08d6 0x28ba647c8811913) (w 0x190c53d8631060e 0x13543598c0f08fe 0xf9c11485a9190a 0xc1e0068a07009a)))) (q (q (q (w 0x31fe6678c7f1875 0x137421e8c858b22 0xf9c05b830709c2 0xc1e0068a07009a) (w 0x8a419587831471 0x1e0e3df84e1809a 0x28e60068a07060e 0x22ce45981f31b05)) (q (w 0x281c02683071472 0x22cc3c14a07801a 0x22423c1c00d009a 0x31fa459c88300ae) (w 0xdac3bf4a39816e 0x203c41187f50a22 0x217c4cf80df1cf2 0x222263fc88108d6))) (q (q (w 0x215c40b889315ea 0x6ec0df8c7f10f2 0x1a7c15d81e1014a 0x1a746c685b71eaa) (w 0x19046078c9b0d5e 0x2dc23f85a9067a 0x10b421584210776 0x10341148a39128e)) (q (w 0x13402283e7140e 0xcf63c1800d0092 0x260424d8541021d 0x180461d48578c6e) (w 0x164442b831f0746 0x103411480b7067a 0x1e0c006804d140e 0x1e0e2c8833e867b)))))) (q (q (q (q (q (w 0xb342db81f315c9 0x16a419f8a7b0856 0xcf43c1847f16b2 0x103411483e7009a) (w 0x32b4667433d801a 0xcfe2d4859118ee 0x10c6218842d1875 0x1e0e52282570cc5)) (q (w 0xa1c21f84e31421 0x1d641d986930d22 0x10743e689190fae 0xdac5a0864d12fa) (w 0x265a349c7cf11de 0x10544bb4857859a 0xee41da866f050a 0x2b9220acc531732))) (q (q (w 0xc024c0c62d0cbe 0x1b12503c2ff1d5e 0x28e63c780cf01ba 0xdbc1d982630cd1) (w 0x76426d8f6c96b3 0x1b8e37184889733 0x11ac08e87750605 0x9ae135841e8eeb)) (q (w 0x2a0a1f7c04d07dd 0x15cc5f9441f8ad2 0x242e086890a8ae7 0x2892541c47b1549) (w 0x15ac5d34a2588fa 0x2a960848b828ad7 0x6ca3d8c3e10f61 0x16a452141b386ee)))) (q (q (q (w 0x2ce61ea8b389487 0x2c42209c4131ae5 0x4645a341cb8396 0x1dfe0e7877e9623) (w 0x2d1e31e8e2b16cd 0x339c58285f119dd 0xdac47783bb0906 0xe2c139819e8907)) (q (w 0x36ec1c540298052 0x17045ff4b67999a 0x2e0e1b782a88b83 0x18f25d3c5e31069) (w 0x16f407281e11592 0x140429d842f106e 0x36246968e8d10be 0xcf2072c63b0f7e))) (q (q (w 0x349478c800b000e 0x14ee20484070b52 0x2d9a544ca890b79 0x2d1c0648e8503be) (w 0x322407288b71512 0x217c29d8871057a 0x1efc6c48d2d1d1a 0x39625280570c76)) (q (w 0x217c15e8e691d2d 0xd34572825b0702 0x7540cb819f06ba 0x252c242851d106e) (w 0x1f5c3e780c90dae 0x1efc235863d1366 0x16a42d585ef0c76 0x15c45b8d2d1b12))))) (q (q (q (q (w 0xeec62c842910e2 0x34b429d848101ca 0x129431d87bf1b12 0x252c5198e8c81cb) (w 0x18f40d987cf10be 0x34b46c4863b0f7e 0xf4c62b434d8a3a 0x9e44d9453b9a4a)) (q (w 0x10341f881790a56 0x20dc2b780e5103e 0x11ac02b88b7069a 0x16a41e985d30c2a) (w 0x23540898d2d1b12 0x27843e688e5094e 0x34b429d88710c7a 0x18ec23587bf1b12))) (q (q (w 0xfc60038f0684f3 0x270a253c5a91e32 0x14ae1f5840d0092 0x217c15d81071d75) (w 0x5d452982fd001a 0xf942ea81b50412 0x7cc29586150896 0x1cd41c78e6d075a)) (q (w 0xf4c63c811303aa 0x18f43eb87470b52 0xd3441b84a710e2 0x9e42a6846b116e) (w 0x1efc6c48d2d01ca 0x18ec252848100ae 0x14ee7518eba8a57 0x294c17e885f0576)))) (q (q (q (w 0x7cc57081b7071e 0x18ec3df8ad315ca 0x1cd66968d890b52 0xaf442f81f70a75) (w 0x362431d87bf0576 0x75408987348a77 0x86c30a853b0602 0x175c2e982090442)) (q (w 0x1d1c25388710a56 0x18f41a687d7106e 0x22dc07282790a9a 0x1efc6c48d2d0b52) (w 0x18ec02b8481094a 0x5bc18640e588d6 0x1d6c38187650f1e 0xbf4315839b0b4e))) (q (q (w 0x82410d8d870a76 0x19342df85ab08d6 0x1d1c41b89af0f9e 0x3c64438863d0fae) (w 0x16a431d87bf094a 0x15c45b8d2d1b12 0x9e6392862a82df 0x94c74681f71409)) (q (w 0x9e415e853b10be 0x21c40b789650ab2 0x16ac3df84a51e32 0x34b42df8d890b52) (w 0x2b5431d834d106e 0x2464726864d0f9e 0x22dc31e87cd11ca 0x3bca0b7c46b00ae)))))))) (q (q (q (q (q (q (w 0xc362d48e8d03ee 0xaf443881411e55 0xc3442f82790576 0x1c11089650ab2) (w 0x239448c8e4d02de 0x18f43e787cd15aa 0x22e42d585bf0c9a 0x1efc6c48d2d116e)) (q (w 0x11ac31d80570902 0x179442040e581ca 0x94c1c6416f90fe 0x193c271866a84f3) (w 0x55408c8eb8869b 0x10145ea838d82ae 0x38b21cdc55717b2 0x3ae470e44a788b2))) (q (q (w 0xe3402f80590d9a 0x14f41c2819e8a57 0x169e1bb891e8a77 0x179629b84d514fd) (w 0x327a315c5671941 0x1c0e0e083970e9e 0x54a07bc0f71995 0x82a02ec05d01ba)) (q (w 0xb0c31282f916b2 0x114286420b858a 0x13440ec87c502d6 0x21fa162c1330eda) (w 0x2f3217cc0570076 0x133c35a853d03aa 0xbfc10583028a1b 0x367c2dc420b872e)))) (q (q (q (w 0x167c21185a28607 0x14f6099816a8847 0x295a2cfc617154d 0x23ec53645a38096) (w 0x297a392c46b1b0a 0x1d64119473587d6 0x1ae432142338e8e 0xfac02684f88e9f)) (q (w 0x29142248099053a 0x2fc420383f08133 0x2fd21f8c5a914be 0x1aa227cc65d02f2) (w 0xe2a3adc65d0aea 0x30ec2db8c5903e6 0xc321c5c5a916ce 0xaaa186c5a91382))) (q (q (w 0x11bc6e942ab8eb2 0x121e246848708da 0x117e284851b08bd 0x2e52420c0671195) (w 0x146c33348cb839a 0xb0c64a46678be6 0x47404648d586c6 0x239459e82fe811b)) (q (w 0x15343d448fb91ce 0x25961e384a2923f 0x26be23a8a0b17a1 0x151a155c2ab0f49) (w 0x16e42da8029085e 0x24122a3c63308f6 0x24163a8875712a2 0x26ce6ec8aa317e1))))) (q (q (q (q (w 0x10f24e1c39719e1 0x1e74253443d9e5e 0x28ce295840493c3 0x16ce2d984b71a49) (w 0x253a4f0c3c313c1 0x3842238c54f08e2 0x2a9c5304a6d84d2 0x17443564a6184b2)) (q (w 0x195c35e45d1898e 0x2b260e78c149513 0x1b22569c4150b19 0x15546634b3d872a) (w 0x8be021822e968f 0x1a925cac1191d85 0x112c70b46a58816 0x11942218c80979b))) (q (q (w 0x1ac05480a1084e 0x14a473e406b8122 0x110e32e86a88153 0x2fce55c8d1505e9) (w 0x5940b38077066d 0x1a341ca8e3e866f 0x1c4c38886e701d6 0x48a373c01903da)) (q (w 0x260c47041238cfa 0x260e0e689b08cfb 0x8ce36b8233147d 0x25925fac3331c1d) (w 0x4dc60c49658a66 0x1a962b886a497ff 0x210a483c109120d 0x298c1464c15953a)))) (q (q (q (w 0x2d4e2aa8b52851b 0x33e262bc03b010d 0x4646fc4c798ae2 0x11bc23680170822) (w 0x2c840a8858d02ae 0x144c06c8a9118de 0x252c3eb86f90386 0x18f43ea89510f9e)) (q (w 0x2c8663389449523 0x319e2028dc91ed5 0x4fe0a3813f0019 0x20a642f88291b71) (w 0x31fe41780e51059 0x320602180410639 0x322644680e510fd 0x324e28885191059))) (q (q (w 0x1b8a17cc2f91119 0xf143044c9588d6 0x325e2d48ccf0b6e 0x276e4be89db05c1) (w 0x302656c203192d 0x94c39b4caf85a6 0x80439b4cb18c3e 0x288c30483cf0b6e)) (q (w 0x94c11383eb080e 0x16a442985d50ba6 0xa7c02681ba996f 0x112452281dd1bfa) (w 0x25dc22a8be89977 0x2fa60e689090e4e 0x2df45f4835f11bd 0x1d5c3d28e65094e)))))) (q (q (q (q (q (w 0x1bc437b86f91332 0x19c0e680df02ae 0x16dc24c802891bf 0x17c428081d30b6a) (w 0x1e844be866b0fea 0x31c43ac88ef101a 0x354c2aa87f30fda 0x136440788250c9a)) (q (w 0x30ea014c85f06d6 0x28ec1e58499885e 0x2204407c5a911fa 0x2fa605b885f15ea) (w 0x217c65ecaf51101 0x43c2794cc1816e 0x13419e819b037a 0x62c0068c470092))) (q (q (w 0x2dc67b8be91982 0x30dc34b869f0d3a 0x190435c87ad0b52 0x203c00644f38b02) (w 0x22da5f4c5a90316 0x13ce67b881f09e6 0x330627984811b49 0x137419584e10e9d)) (q (w 0x13cc2c08c471982 0xc6434f86b889c3 0x1604195812b0c86 0x4ae16785a9186e) (w 0x1d3e32e87ad1909 0x137440b818b0052 0x2dc270800d0256 0x16a461b860b0b02)))) (q (q (q (w 0x16a421e88b709e6 0x62c3a783f28053 0x32b412a82530b52 0x18fc221412b816e) (w 0xeac4a384e18aea 0xf940268a45060e 0x4ac0068229188e 0x52426e8cad04a6)) (q (w 0x160405b843d0052 0xa627985a9186e 0x131a095c6090e6d 0x187c53d86a1004e) (w 0x31cc31c8f07080e 0x4fc00682cf08fa 0x30dc01484cb0d9e 0x1aa2014c4f30b52))) (q (q (w 0x12bc183c3190c7e 0x2a9c1d186370966 0x12be2d4839d14c2 0x207c259ccbd116d) (w 0x134c3a7c4cb0aeb 0x29ee05b885f09e6 0x19459582390f41 0x22dc425880706d6)) (q (w 0x217c66781f903c2 0x11fc26c8209016e 0x30ec3008a5f14c2 0xfac2eb82250792) (w 0x10242d48007080e 0x13cc014800914f6 0x68c0d4830680cb 0x18dc03280ab014a))))) (q (q (q (q (w 0x298455383a31676 0xfac2eb8a5f044a 0x18040fc802314f6 0xf243de8c3b199e) (w 0x16042d484070862 0x196014800709e6 0x15d20d1c44508c9 0xa42d480651476)) (q (w 0x223a0d4c0b710be 0x1f8c274848508d6 0x22dc440851119ce 0x16dc2f881a909a6) (w 0x288c51d83bb155e 0x16a405b885f00ca 0xa4003800909e6 0x1961ce8a608053))) (q (q (w 0x349421e85b31789 0x16a4194821f1abe 0x17fc1398be08353 0x16a44a084af162e) (w 0x6a446f884a8473 0x286a183c0b710be 0xc1c45c4431861e 0x223c40f88810472)) (q (w 0x21c401480b705f6 0x187c0ff89028473 0x4c47b48789162e 0x8e419589ab0352) (w 0xa42d48c37016e 0x23f400641ff90e2 0x1cdc338867b0316 0x11d43d8861f04a6)))) (q (q (q (w 0x6a42658a9d0d9e 0x223a0c5c5a9016e 0x2dc014823985f6 0xc1c3b7818a860f) (w 0x16a461b81ff1a16 0x317a014c8710052 0x1b3c55782cf08fa 0x1c39a418b8b52)) (q (w 0x288c13b8203080e 0x7fe2d48c3b199e 0x3a141b5864d13b5 0x22dc42f88811172) (w 0x78413b8203005a 0x218c61d85f1199e 0x133c487402d816e 0x17f4206889b0d6a))) (q (q (w 0xc7a183c3e11876 0x2e4232c6370976 0x1a2c1ce8a610746 0x9dc2d48307005a) (w 0x1312016cc3b199e 0x1904323869d061e 0x16a42e985d7095e 0x12e421886468173)) (w 0x175c2e980b914be 0x30ec6678277005a 0x2d8b52 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(9,1261025489527685125),(19,1121523314164293729),(20,1121523316176986166),(22,616563963479779289177884262496),(29,139102516093015),(37,8523413684433464918167),(42,435607954403371911142128581328360312029188),(43,16979255381),(46,10330559509787341668357),(50,77077544427643237276508332),(53,67706339872994892100804743),(60,76473081297118850762317849),(61,92369178460297),(62,11879645328),(66,126454038732824),(67,16980279383),(70,11843201538727830822919),(71,4219246330294658315468693994274948),(73,4422080338314117699579800034803847),(76,628945781798108852471207616672),(77,423386195876323335),(83,7674638256168252850309),(84,139103322218702),(88,4686035998007800537143),(90,6896247072203837765527830072967172),(91,127008962437301),(93,571997517233665424539738333316),(94,8449626698792509481108),(96,1139534965237276850),(97,100067639189659),(98,117661972979867),(99,118209647976595),(114,123703179010133),(116,4685936917164583174191),(118,69820152100728444130148407),(123,990910679572783251),(129,2140043014223769698320),(135,810733705035423879),(136,954848893111279751),(145,465557787439442413207535740459815706730500),(146,767606847874518221259964350482),(149,76170776262433075033899176),(151,8302007711855222661255),(159,118209782145156),(167,9334881263145949929620),(172,140754199961781),(173,125359359328352),(174,136903694655641),(175,3468379716618840866835),(176,1387155418165714973),(183,1035944473803038804),(187,1117018063188721767),(189,4685936918815998140441),(190,4848065414793214095374973951721618),(192,4021840609816753848364),(193,1441203012210237461),(194,972894629849669777),(197,75566387153118902621757605),(198,4685909891718528278550),(199,125358687567913),(201,2213825479221123923976),(205,140202431127709),(209,131406673617100),(211,10469253145),(212,1121523316177690793),(213,8523256050199297187976),(215,4612122917624860639254),(216,7674732831760427630725),(217,68725181423645),(229,436899743067701265),(238,139654017433791),(241,9445872513899808006341),(242,9372085527155850346583),(243,30527664611779644701933609),(248,68007870329103000978653317),(255,628949710807036105316141269160),(259,14906410393677397753885),(261,7708108024709214460584566936748036),(262,114859317089171251877290004),(266,8782535928677774469136868375380008),(278,1035923583082487951),(279,1035927981531652233),(281,15975159623998408925225),(282,8818399452329718177942),(283,7748434238013413949587),(284,1139537713680515224),(287,6678482549341814923397),(296,4648863265240792809516),(308,66527768715296),(309,1207024624592855044),(316,138551150108828),(326,314470320990746151607964385324),(328,12819341489),(333,67103352950413652806238343),(340,1441184869127495697),(341,1589823998936817681),(347,1040435979809603719),(348,1026939476591943827),(354,1013428127484280985),(363,11363649242107861958661),(364,1866130252360779871084523250941964),(380,1139537163924217958),(381,1139537711398584407),(385,8449599694788139188372),(386,255044967753962742426009722905),(390,76170850062924567069237417),(394,4686035995257209282592),(402,125358352932996),(411,5030572426815351890409900714655889),(413,74960337607122626161082516),(414,5172586446448372684998147017162884),(415,4685803660875844981924644397580420),(416,299612320325443395514253123604),(419,155039394127890),(420,126941712344346214680379418),(421,8449626716384896630918),(422,1711436584253612092),(423,76473007717344430653874309),(426,1441244249399459865),(427,140200014946457),(428,124258908332187),(429,140202833862860),(432,1387141674538803220),(441,633902378470293671466279485628),(444,37478951172067865758367772),(445,103915996954781),(447,153933305790481),(449,9445872477612233072813),(453,41875367670886330267351052827533484180),(454,123622995615113317506555912),(461,381137354413513131984105391761274007920658),(462,1148544913941913775),(463,846777347407683748),(465,140200551833772),(466,93090977724882706120196102),(471,1144045709810942134),(472,85771571437601),(481,1878069770868924493),(486,136903493353625),(493,12618036870511105556559),(494,3800421137435417001991),(495,15053002578593220976646),(497,999917328870793351),(503,126458401448087),(504,628949710807036104216763875496),(505,9372081034555299414190),(507,8032705816200455032828496296722441),(510,1531270608053239817),(514,224306412503116),(521,37480131907821365780660252),(522,7708107968795103873711117114507296),(523,124830113842983000930181145),(524,1639370194458026028),(527,123709488275639),(529,9445746397715736666272),(541,115465402853049207104331808),(542,9187519004480456024233),(545,1153061707239350462),(553,824258247879999636),(559,37782474056700813969571856),(562,7933050320630641516710),(568,3579082731498989207584),(569,122414069556793613960232966),(577,126038965866607537734197269),(579,12544200348022692020230),(581,1866192158128120523177374324523020),(583,9445854479158320095366),(588,1040457422836703428),(595,1585320400853245984),(601,1135023660839903257),(604,136903762042976),(606,140204511453359),(607,1121518367436087494),(624,9408960994310173999289),(626,12986944727088527310875),(627,307027568001579957941950554140),(628,3449173),(629,8377207150223629689048501349703702),(630,29319845686869884097708052),(632,544953148775776264),(634,27808430166941764950343700),(635,69823915677937673894011027),(636,77077507502626042832748701),(637,8449626715835409539221),(638,4686035974915774218269),(643,15200689127221835259936),(645,1540282755714834454),(646,1139547610023649437),(651,1585320400316006429),(655,68010047306130619840536724),(656,67299104185161602566683815973759426581),(657,1121527164602482785),(661,15090697706923012390937),(662,8302025743848468381841),(664,28412966809682178847457300),(669,76472859940697968619978892),(670,7969961814928219381896),(671,1040435979809628329),(674,9445872513899338244253),(675,2810205630885703220458817229862172839292149908),(676,8265136760400524206236),(677,1135030266232430748),(686,3542202753600629358668),(689,77380661434351573739995293),(693,9408961000907780808911),(697,136903896260761),(698,1135023664531251253),(712,1031444175731146949),(719,1148555909729673388),(721,591805162583355191540070023328),(722,25388475337674377253666820),(723,11363757328498918924313),(728,71637304308265030409142420),(733,77077839584555616085573810),(736,945889557857643582124173484114),(738,93091014622874453569339398),(739,131406002446487),(743,26296424243129542303227924),(744,5172633488774476053746941877870742),(749,1040455772629491847),(750,1035953268822319128),(754,1148554809278374045),(757,1026913084218744856),(765,125909249695949),(771,9335043388883103547537),(775,1035951070872805472),(777,8191322743263783526545),(782,9445881522747927412910),(787,6789226074625289797783),(789,9408852906269715611783),(802,1153058408100200601),(804,1265541735216627734),(810,1720444884026351671),(819,4612235513112969232461),(822,37783433354946639397535773),(826,117110270566547),(830,4464494904795078238233),(838,1396163717401862163),(839,124830114095222515898785879),(841,13909417057456000319541),(844,119696643221686665118744605),(845,136901614051380),(850,1153061707776221399),(851,1153061709319626942),(863,213856219611140),(864,85772108210197),(865,216055242866692),(866,218254266122244),(867,4686035998007800537158),(868,213858904293420),(869,222652312633348),(870,224851335888900),(871,1040455773166428295),(872,1148554806459515033),(873,1261100256788160534),(874,1265544484197122068),(875,3547445),(876,2287643989510319243286),(881,25692699239116721896062996),(882,10330559509787811454981),(883,421966752096688632211644594917205533196309),(885,6287759928510736227634058669236230),(886,153387912511564),(889,3449113),(891,3514649),(892,3547417),(893,3186971),(894,3219739),(897,38387896273747409478328345),(898,3416349),(900,3514653),(901,3547421),(903,3219749),(904,3252517),(906,3186983),(908,3252519),(910,828759099466383400),(911,216057927548972),(912,126035017979635242799349786),(913,217707194990636),(914,31133049971380634846961686),(915,6490685539258469371587167560998944),(916,224854020571180),(919,121332028120386471392262094857),(923,8707894651362471149736),(925,299600230108016555190049251350),(926,136903493230745),(928,139104932528254),(929,1040453574210543748),(931,3547447),(932,9408979025202163466421),(933,220458121805900),(934,7748727289405614060789395989651518),(935,76171514091669672203919413),(940,3547457),(941,140754602909886),(942,544988887534764064),(944,3449161),(945,3481929),(946,222657145061452),(947,125359358795872),(948,217709342736460),(949,1153060607526084765),(950,123709488152729),(952,1842020078028251140),(954,26297272838396777641328665),(955,4612100396326377136148),(956,85772108308513),(957,1787975784867209222),(959,436899745416683537),(961,9372081034555299676359),(962,1878069772278399068),(964,1040432681274695830),(965,63144577348983256523580516646682796082),(966,138548934582325),(967,1783494178157273166),(968,37480131907821365579317276),(969,762589200042650530362150666244),(971,1837521980321570894),(972,68915560935102388437680265),(977,1040455772025577641),(979,1867879),(980,4686035996358532849689),(981,140204444491991),(982,1148554809681158351),(983,3383655),(984,8523413694331284504783),(989,77379554490089513927573649),(990,1031448574515880142),(991,2031784),(993,136901546721404),(994,7969822190145161576581),(995,1035920283473485848),(996,11275468849),(997,9408668240540568223894),(1000,563017031751532604),(1001,2629913),(1004,1376377),(1005,1040455772763971782),(1007,1720444885033271351),(1008,959367338091946117),(1012,139104932864153),(1013,14093884498192760496183),(1015,990912329042010308),(1019,8449568153646822473861),(1020,92368640614409),(1029,140754200207513),(1031,9298199470572115239045),(1032,14906410433261091520544),(1044,954862087518232597),(1049,1148519072331514009),(1055,26296350433634148407255060),(1056,29319919527894322736472084),(1058,3578916077418162888726),(1059,15302197369),(1060,232759023736076107084845989908),(1063,1031448573240713380),(1064,1139528367697231896),(1065,8781690634856698331304),(1066,1040457422299537541),(1067,860288146155643045),(1068,633901773896604304574244364498),(1069,1022421581367271574),(1070,102770058275970783923052564),(1072,1117018066947211360),(1073,136903627563161),(1074,119860794851527),(1083,1540298698834763846),(1093,11807303344999421444116),(1105,15436906617),(1107,10330559516384881221654),(1108,1139529467276009619),(1113,1139547059529613432),(1119,9372080965826292457557),(1120,1540287703718486098),(1121,6641530511650326749316),(1122,136904298635417),(1123,68010194893611054185111712),(1124,77077507502626044578029774),(1125,12987070831176964505625),(1126,828761848849604741),(1127,855785096552554646),(1128,6936804533563372576901),(1129,1720444885033271358),(1130,4611965274043569143830),(1131,1884328),(1132,589329277375936477927898816520),(1133,990910679572848773),(1134,28412966809682178847457288),(1136,11363577188362450542617),(1137,9408812373322977894598),(1138,3383639),(1139,3383607),(1140,2547993),(1141,18740379584583234373206036),(1142,25691961310803128658108438),(1143,3416445),(1144,3121505),(1145,130857387319462),(1146,193520556802065),(1147,38388006895683748143300637),(1148,1153061708313116883),(1149,15237402456538739040278),(1151,1860056471401062422),(1152,15827698275141298602004),(1154,11843381705806361255968),(1155,117108525670534),(1156,1441221702901375008),(1157,1031441425005715589),(1158,1396149973036736534),(1160,1144019320726470803),(1161,626466879220458553219195666579),(1162,37782916814591228576940092),(1163,99516071190662),(1164,3383679),(1165,1787976884513071108),(1166,10268893316),(1167,8227819882752451731481),(1168,1387154318519672857),(1169,1441220603792457760),(1170,1148557009912430812),(1171,136903694655657),(1172,103915728519336),(1173,11437553349376742924335),(1174,1585320401457242144),(1175,10330320810210863775751),(1176,2531613),(1177,4612235516959716245536),(1178,2213825479221123923988),(1179,1148557009912299708),(1180,9445872497403442348204),(1181,3137889),(1182,1724931989905735712),(1183,1769949291864244268),(1184,140204713124056),(1185,3449141),(1186,972895731307806868),(1187,1148519072331514006),(1188,1148519072331612310),(1189,3416405),(1190,1153060608063275196),(1191,29319919527919614859722784),(1192,3514721),(1193,194067963543584),(1194,1445708813008764960),(1195,84628017354219986402648089),(1196,1121520016703504534),(1197,1842001386330562566),(1198,954842291477094409),(1199,13023815693936053395461),(1200,1148544913740849359),(1201,1008892084880678937),(1202,8302007727800557142149),(1203,2629943),(1204,4685720720192743718944),(1205,689132662241525788),(1206,141304358969440),(1207,119697677108564913964826656),(1208,1387138925356941332),(1209,9150274193224595308596),(1210,8449626696043126374533),(1211,3320765255823988736044),(1212,7932928714643804070023),(1213,846777897163399315),(1214,1711436586065690677),(1215,1040432131183337622),(1216,1148555909192319145),(1217,544988885252702233),(1218,84629271732816998652125189),(1219,990910129817165977),(1220,4685936918815998140457),(1221,6896712539471997906047565113270292),(1222,59848580340445931772117127),(1223,1540287703248216083),(1224,1148536666665402521),(1225,1139528367697477686),(1226,121510330744989),(1227,105015844151461),(1228,3416373),(1229,29319919505397767626555414),(1230,4612068869479248314397),(1231,25692699239112873404039188),(1232,30528587061574419771236372),(1233,29319587432472643843104788),(1234,1071983718196240553),(1235,1441184868859060241),(1236,3514709),(1237,140204713124024),(1238,140754199945385),(1239,75264044986226156643197060),(1240,66524480405536),(1241,69823804974949733726748809),(1242,4611965271844411670550),(1243,1720444883154198590),(1244,8191322751510926254246),(1245,9335052421375286984858),(1246,139103053660317),(1247,15384967400829514850324),(1248,9298190461721445212293),(1249,11806488217657130016797),(1250,8043753310768959438996),(1251,10330415389651463372805),(1252,3800421121490753363990),(1253,118207768879236),(1254,563016477566214180),(1255,703187724824897537175839735820),(1256,100615582834820),(1257,11363577184513824161817),(1258,26296424243129542303285273),(1259,9408979025202230313134),(1260,1391642524783001622),(1262,37783433305389451108917273),(1263,8486186877130551762965),(1264,4612140935321771155488),(1265,1391681012522254396),(1266,117108257235078),(1267,562997787881807901),(1268,136903627808952),(1269,1157563659545469103),(1270,1531274456545263635),(1271,4686035998005652791334),(1272,69823731201487537983512728),(1273,29318738738110273448755220),(1274,824258248953725061),(1275,1396185707164614694),(1276,707149264137011332),(1277,86321931657350),(1278,4685743240939793858592),(1279,1148531716178313370),(1280,65288783422205409042309253),(1281,126457864577158),(1282,9298190461722317652132),(1283,767611684168060962188527058950),(1284,841892317581220102634742194196),(1285,9187478466036428349572),(1286,127008962560166),(1287,828761849185280148),(1288,4095636601008770613294),(1289,8523409190731657134287),(1290,3449175),(1291,4686035992510108131383),(1292,1153061709319880926),(1293,1076479072627450006),(1294,26297272838395678129823769),(1295,3320765255821304053764),(1296,1711498158918287452),(1297,1135033015347019972),(1298,972895730300821651),(1299,5213205735017699780030608983892137),(1300,139100905971886),(1301,1013430327178879174),(1302,4686035991410394767380),(1303,1153061709118447806),(1304,38388006841633956014825492),(1305,693273625967052098186632232985),(1306,37783433305411993916112928),(1307,37783433305410893599178784),(1308,37782363340203722644037638),(1310,100615448477828),(1311,1387141674270367780),(1312,828762948898160788),(1313,75264155698220744161214630),(1314,139654017376430),(1315,139102919516317),(1316,99517816225964),(1317,1441221703438303264),(1318,1139536614974398628),(1319,1860056471401062438),(1320,10330424401798990340103),(1321,1396149973036736550),(1322,139100905914525),(1323,8818584112558756855958),(1324,1261030437329993745),(1325,1824004580007124998),(1326,828762948898046100),(1327,1144041314113405126),(1328,9408857406568660320428),(1329,38387490413869084560539692),(1330,1139528367697362984),(1331,1261029338288168967),(1332,7140250064340488503568602849550356),(1333,3514711),(1334,114852638899400971724890144),(1335,8302025743299115630788),(1336,56825896815999337094086801),(1337,58492522495123796424867687039706169376),(1338,1711437685778645084),(1339,1396185707164639270),(1340,1040432681274720431),(1342,12544222866021097578525),(1343,9408960997608910422173),(1344,37782916796576829731733536),(1345,1013430327178879111),(1346,1148554809278374072),(1347,15790975923781733097497),(1348,1157565308813115616),(1349,1387177408264028180),(1350,14094753694022032130095),(1351,563000536660877337),(1352,4464548961734501834777),(1353,1544788004811014176),(1354,846777897163235461),(1355,2287666510258040471572),(1356,977397677573283927),(1357,1013423726082072711),(1358,140754200223957),(1359,1950091627557322772),(1360,14362140743),(1361,127008760733831),(1362,69218862224589580804358277),(1363,140204578291884),(1364,1396146124611698710),(1365,968391031027835033),(1366,1540298698364862486),(1368,77380661416341023655182433),(1369,175933739204640),(1370,1265580222016356412),(1371,38388006895682650913603616),(1372,1022420481855627428),(1373,120411020517526),(1374,1531279404817883156),(1375,1531279404817883218),(1376,37783433323425292444385340),(1377,38386973855493776128655380),(1378,1022418282630906004),(1379,117656267792479),(1380,193520556818449),(1381,18740379517029239962648584),(1382,136901614297140),(1383,1376357),(1384,1867944),(1385,63145470000283397004509128841547448352),(1386,15385147574503235821645),(1387,7010591510958058078358),(1388,125356540370998),(1389,1531305793096949828),(1390,846777897297813668),(1391,9187519004481194483847),(1392,113263389155483),(1393,1040433780048076967),(1394,9408879933363091505321),(1395,6789226075723526119559),(1396,8523224525002509566087),(1397,11363577185613537116185),(1398,8449437548707872874653),(1399,1031448573710205077),(1400,1121496924677243028),(1401,1153058408234655928),(1402,563003285439946777),(1403,30528956027997583424299028),(1404,141304358969468),(1405,1769943792292634630),(1406,1867817),(1407,141303955308668),(1408,15385147558010427047996),(1409,8449437547608159715461),(1410,15385147558008749203492),(1411,136903627546777),(1412,1031448573240516772),(1413,2531609),(1414,1121499673590669476),(1415,76473782494107423305220253),(1416,3800277004653611393031),(1417,29319845686869884097691656),(1418,1121500773102297238),(1419,1139536614974136484),(1420,136904298897592),(1421,29319661214925547374821384),(1422,828762948898250902),(1423,153933305774097),(1424,534855084593248318371994435718),(1425,1031424932129742981),(1426,4685968442362444513312),(1427,215419702752330945951726510088),(1428,1148555359906676919),(1429,9664077865),(1430,2287612455515962130452),(1431,972894631594008597),(1432,139103053717710),(1433,15385147558008749203476),(1434,1031448573777313925),(1435,999917878962200726),(1436,436896997912608790),(1437,97318457376933),(1438,1751934893556162604),(1439,1261030437799796758),(1440,1711437685778513980),(1441,6494006103054195196039),(1442,1121500773102297223),(1443,4686036011202611175479),(1444,4612068869479382556701),(1445,130857387729094),(1446,66524614623264),(1447,68916889258320926755881092),(1448,1153061707238981804),(1449,38388006895679902000087060),(1450,63777626210742464689619076),(1451,1013430327178879126),(1452,14020966716627682312237),(1453,4361173682034490242070852326752391),(1454,1720444882952609847),(1455,3136320334185749331972),(1456,27808430103891370167156756),(1457,27808430103891370167140360),(1458,3579051193653321211912),(1459,76171071383303461140668564),(1460,1787959290313760772),(1461,1270064574820999191),(1462,1130522268155822230),(1463,3173083187703512612868),(1464,1148517422460141725),(1465,38388006895683750760792096),(1466,4685909893919564873760),(1467,76473007717332334281031812),(1468,1396149973036507155),(1469,1026918033095172228),(1470,12987079838376621940768),(1471,1153061709319692478),(1472,8449613206687674122437),(1473,1441220603255398417),(1474,1153060607123431581),(1475,1148557009912176828),(1476,8117540287063797440645),(1477,990910679572979859),(1478,14094708658021262041135),(1479,421966752096624259329823143097241952206852),(1480,779215654804922503),(1481,2287666511357753401369),(1482,1261038133911388167),(1483,972895730905170070),(1484,1121520014555553928),(1485,1720444884831576111),(1486,136904298405940),(1487,69823804974949733726748806),(1488,114859759342597480693211168),(1489,544953148775759880),(1490,1135029716073300092),(1491,126454307168284),(1492,75263934134592488791523475),(1493,9445854480256220954792),(1494,8449599695888791535749),(1495,1441221708136013856),(1496,136903627448473),(1497,968378385771675814),(1498,14093884496543492988990),(1499,623989487689483388551901184148),(1500,222105241526313),(1501,1441221702968533024),(1502,4686022485557973057568),(1503,626466879220458553219195666564),(1504,1531292599561445461),(1505,2287666498711490576404),(1507,1860056472475123774),(1508,9335115471767049961629),(1509,121332028120386467543837097988),(1510,15436669071),(1511,7674638251220450508936),(1512,8412688192243149996164),(1513,999917328870719671),(1514,218254735982601),(1515,1824027674583752780),(1516,1783495277937418316),(1517,1121517267924459668),(1518,572025880273715260),(1519,1148536114828992690),(1521,12987070831176427241489),(1522,1585335794821480477),(1523,1130504673687797908),(1524,623997346186984778002609922182),(1525,8523395679381877997718),(1526,4624854909797813294788254985568404),(1527,4685743240939995267094),(1528,8523413684433464918150),(1529,69219010019235597269770404),(1530,9187239743366313959569),(1531,1950128461331185702),(1532,9445881522747927675086),(1533,1144052860663341242),(1534,8523395679932774531204),(1535,8523368657784918974599),(1536,7859141737249454276765),(1537,6493974569610130817159),(1538,56826586148181901351099326660969087020),(1539,1396172513025081391),(1540,125354795540508),(1541,1720444884026548279),(1542,3407993),(1543,1148554810150936802),(1544,123709890928846),(1545,1153058408234393753),(1546,9445854479155769032744),(1547,1585336894333091919),(1548,8523368657784918950023),(1549,968375087236694163),(1550,1040450275608510599),(1551,1153061709319749852),(1552,1121518367771648213),(1553,1121497472553697376),(1554,13023838211936069525533),(1555,37782510954696409440813088),(1556,65289927187904617560219783),(1557,69521204589670402033369222),(1558,1035946675980648595),(1559,972878684850626695),(1560,65289927187891973176492167),(1561,15436415097),(1562,77078245444445487419154622),(1563,1121527164602957921),(1564,129757876101284),(1565,129757876101316),(1566,127008961830981),(1567,6457112614906776092808),(1568,100615448576132),(1569,12282159236),(1570,972895731307823254),(1571,1040457421293019271),(1572,69520245219352135872135336),(1573,1121527164602982497),(1574,1139537714687090857),(1575,1860034480363323414),(1576,8449437547608159789189),(1577,14020966716625668907040),(1578,12617964804669589348377),(1579,16979533911),(1580,14228693133),(1581,76171071311239820191498376),(1582,544969643463712790),(1583,1126026915805282482),(1584,1387141674270367764),(1585,990910679573217413),(1586,544986138151632964),(1587,8276203673190046753957665977925649),(1588,7896017197252722999317),(1589,1261061223655587860),(1590,1139527816062607517),(1591,12544222866020157857817),(1592,563017030140936221),(1594,4685743240939995267092),(1595,8707894651365021622478),(1596,1148538315999994006),(1597,140202162692249),(1598,1387155418031472669),(1599,8301998720048258031644),(1600,855785096552194183),(1601,1153061708313141438),(1603,3579051193654126551065),(1604,8486515701484524347494),(1605,972895731106570390),(1606,1121518367436087446),(1607,9298122900028573261874),(1608,1148557009912316094),(1609,954848891298914397),(1610,26297272829388478740725780),(1611,9298199470571913576612),(1612,619039843558363570424115511442),(1613,140204444491992),(1614,136904298537113),(1615,1720444884832075831),(1616,999917878962176135),(1617,8191327264457945718919),(1618,1121518367436087431),(1619,9371986445218155643015),(1620,1040457422433755271),(1621,1040453574143393927),(1622,623991603715482554831193047172),(1623,626465972267852926118792691858),(1624,628945781982589805106159845544),(1625,1396185707164639254),(1626,1148555910400819431),(1627,623993719409525933015507058856),(1628,1720444884026638391),(1629,628948804407801289524559536288),(1631,1139528917520195737),(1633,1441185969645789209),(1634,1441220604396281881),(1638,16913375373),(1639,127008962543780),(1640,1261023840260243476),(1641,8302025743848535875744),(1642,1441221703773904944),(1646,8302034751047790600349),(1647,11437553330685045284889),(1648,138554371571901),(1650,139104932864216),(1651,1711436585126035509),(1652,636377653938286083874718392489),(1653,38387453493361538668937248),(1657,1441256890629062685),(1658,9187514498681872752846),(1659,136903694672025),(1661,8449626707038980866180),(1665,126457663250599),(1666,8523224525002509721750),(1668,7969880750134456926341),(1669,136903493345433),(1671,1837521980522930254),(1672,222105577119788),(1675,11806479210458009477145),(1678,139654017433777),(1680,1837528577726980174),(1681,140754200305877),(1683,1842018980395655174),(1684,15385147560759206117436),(1686,1884281),(1687,1040455223477985427),(1689,1139532205316579349),(1690,2793783),(1692,15385147558008279416877),(1694,13909236889828251287559),(1695,1531274456545771591),(1697,544953148775776276),(1699,950360688592978068),(1701,1139536614974202029),(1702,619042261483807790925434208406),(1703,1400689311288770615),(1704,140204444491960),(1706,12544348973408069525524),(1707,227807264501402406704572997652),(1711,136903694672041),(1712,1950091627557437476),(1715,140754199961769),(1718,139104932864213),(1719,1130524467044843668),(1724,8707894651364618895557),(1725,1139534415213011092),(1726,136903493329049),(1730,1540287703248683030),(1732,1867897),(1733,1148544911861473446),(1734,9482775003198496850098),(1735,9664471121),(1736,1148555359436914863),(1738,9335178530961348853917),(1740,38386900045993434027507756),(1741,123709689569425),(1742,140204712927415),(1743,1022438075987951764),(1744,1585320401457225760),(1745,1711437685778513973),(1746,136903760969752),(1747,30829305680793252013326340),(1748,8781690611767021191318),(1749,25691961333321128002977817),(1750,6247229764068414440926157362839558),(1752,14906410396427116421152),(1753,999917878961954963),(1754,828759099802173573),(1758,8781690619463803961513),(1759,824258249356419222),(1760,67103352950438941372235908),(1761,103915929854108),(1762,1040455773166289031),(1763,1040455773166313607),(1764,1783478785128718412),(1765,1648378493358686257),(1767,1040432131384615062),(1768,9408965508355497320620),(1769,3320796782121629925382),(1770,8117526774614708363397),(1771,11437373172956055117849),(1772,117661570228361),(1773,130857387704455),(1774,7969822190145161552008),(1775,10330559516384411435016),(1777,65289853400915678338285701),(1779,103367843486942513972305945),(1784,7896134314484615553175),(1785,67103426665348848495566983),(1786,67103426624814251550908551),(1790,9187491977934352736390),(1791,67103352950426848959185046),(1792,855785096552431769),(1794,224854221955118),(1795,15237582618667923464254),(1796,38388006922700398239588400),(1798,1441205211233648665),(1800,1711437685778645052),(1801,15384967400829514850329),(1807,1387177408666705956),(1808,1396149973305188390),(1809,14093884496543895789647),(1810,15385039467769401614361),(1811,855784546662424726),(1815,30829748429675369062522886),(1816,175934678728736),(1817,222109872152620),(1818,116561924366483),(1821,1585335794821341216),(1824,12545173132139743846429),(1827,69521425837986203972141206),(1828,631418941572030871145016434838),(1829,53803323994527483543601180),(1830,115465033918169381509677135),(1831,1531279404482338836),(1832,1711436586065633325),(1834,208915598770235),(1835,1261023840260227080),(1836,1837518131829506119),(1846,17114325164),(1847,6715299436706505596949),(1849,1387176309222187044),(1850,53175367061161308051770947012514693126),(1855,702640708921819161),(1856,1540278906819895303),(1857,77380661330763831890411670),(1858,98966247743509),(1859,810733705034899477),(1860,88520953921552),(1868,1031427681043259561),(1869,12819292332),(1872,9445872513898734067886),(1873,99516339626118),(1874,6678405983748827086872),(1875,141304358772860),(1880,93702598165064096694992915),(1882,6789163015433339699335),(1884,1842018978516606982),(1887,11363685274753373192237),(1888,67102135280663800793243798),(1890,6247705145133938837241673724141572),(1891,860288144678985869),(1892,1860056473280561207),(1893,8302007711856162185364),(1896,76170776127303093832450181),(1899,1139511872942481555),(1902,64685132304258521911074982),(1904,1884201),(1909,1148554809681133743),(1912,27203967239144241109311494),(1915,6789217066326187810969),(1916,1873531533537984534),(1917,1148557009911980201),(1918,6789217066326523355284),(1921,123709890871453),(1923,9298190461723324547204),(1925,1261055726097432583),(1929,9408915964910768808070),(1933,77682892790150197620842646),(1934,7342632904285098229892),(1936,72241841135667322746634373),(1937,1035927981732978822),(1940,824256600089084054),(1952,1144041314113142950),(1955,72241841135667322746634374),(1956,626466879220458553219195666567),(1957,76473782489603825087250604),(1961,810742502202318983),(1966,126459138834473),(1967,1860056473280430135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2637238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e60608b570d71 0x226a183c3c90819 0x95433183c98d6a 0x11f421586390e6e) (w 0x1644183800d079e 0x190432383090172 0x51401680b70d9e 0x174c1f08c0f0baa)) (q (w 0x291205cc4b90b52 0x62c1298b6d0d2e 0x2dc2d485b70e6e 0x2aec206418b8c82) (w 0x12e450d818b0856 0xa401681450172 0x3140de402d90e2 0x11342278be90c72))) (q (q (w 0xfcc62383090616 0x9545228a430c3e 0x1ad409580b984a6 0x190405b86470b52) (w 0x222417d86b8818b 0x31621580c48317 0x1ad406280b90e6d 0x191c32085a90316)) (q (w 0x25f205cc0b719ee 0xb742f880c58c4a 0x78436b87e50b6e 0x1224371877d1352) (w 0x10c61b580df08d6 0x2e6320896d0171 0x2e418785c71419 0x1940ff40b98c8e)))) (q (q (q (w 0x288c407840908fe 0x9dc10180090b52 0x19666780b71876 0x12be17d86b51111) (w 0x2fa423f80091e0d 0x4ac12a86630c72 0xc241f584070816 0x17542e98c0f0452)) (q (w 0x191c25780650172 0x2dc2d48cf70c82 0x190c2cc81ba80cb 0x2e618483130622) (w 0x95423f86630c72 0x111c1e7812b0012 0x7fc203840b0896 0x174c05b84d51bfa))) (q (q (w 0xc462d485d50452 0xc4e62f82550cc5 0x101c20584910256 0x13742d4848f03fe) (w 0xc4435c86430612 0x8a42e980b700ca 0x37f2114c5a90baa 0x2e462f43118892)) (q (w 0x95400483f308fe 0x1134227812b1e0e 0x297c11284070816 0x135405b85a90bae) (w 0x1cdc215812a8173 0x7fc05c8a4504a6 0x7fa05cc0b70b52 0x94c39b812b0856))))) (q (q (q (q (w 0x18e20ffc5a9148a 0x10c41f9887b0922 0x288c09583bb04aa 0x297c1128309080e) (w 0x1ae432181ff0bae 0x16a411480b91032 0x2dc42f88b700ca 0x3c1c204833c8173)) (q (w 0x1eb4188800b000e 0x4ae26a85a9181e 0x32520ffc5610885 0x217c4408e8506d6) (w 0x16d42db83bb03c2 0x13543548aa70c02 0x7fc206856f0d66 0x1acc09585d70616))) (q (q (w 0x1eb41ce889b1aa2 0xb403285a90172 0x21c405b8029116e 0x226a05cc02d111e) (w 0xb403280b909b6 0x222205cc8710052 0x342c095c88100ae 0x19405c823909b6)) (q (w 0x21c401480b7005a 0x19842778c5e8053 0x21c40d48028805b 0x1e8c25b843c8053) (w 0x1a7c18b80658c6a 0x357c10f83291e36 0x19418e40b99ace 0x357c10f8329062e)))) (q (q (q (w 0x113410f89b880cb 0x19414e8a4503ba 0x1ae20d4c3290172 0x9b47a541ff8472) (w 0x7fc0a782ed092e 0x3a6a0a7c4dd0d72 0x18d414882ed04da 0x2e414e8a450f46)) (q (w 0x20320ffc32900ca 0x2f0a112c8251462 0x3a1c11281b31cfe 0x3401080730332) (w 0x50409d81ad0356 0x3414089838f08d6 0x19414883290c6a 0xdac6af85950b32))) (q (q (w 0x359c35a88b710be 0x223c6af84d51102 0xa440a781ff0333 0x101c6af8d670652) (w 0x1e8c31a862d03ba 0x2e4032829d148a 0x87c31381a90052 0x29143d186351a0a)) (q (w 0xca405c8065053a 0x1e8c31a8d050262 0xca405c829d148a 0x31a44f940b980ca) (w 0x62c17d83b1102e 0x283c0ca81990d72 0x3c740108073003e 0x6b40d281ab1d36)))))) (q (q (q (q (q (w 0x359c15182910276 0x12dc0988113071e 0x7e1948d5f00ca 0xca400f8db51479) (w 0x90200fc04d043e 0x7a039c26f04e6 0x17546d488f30756 0x87c03280b9134a)) (q (w 0x2a4c256401f8652 0x7e00f887080cb 0x171205cc21b1b15 0x18cc025414f9e16) (w 0xf842b28a13098a 0x6661b787288317 0x20ba062c0c505b9 0x201a0d2c82d00ae))) (q (q (w 0x3ae472c41a9830a 0x7c0148ad0835b 0xa65ef86b8803f 0x318a0ffc37b033d) (w 0x24045434225932a 0xfe40a9422981be 0x252c2358d3e82a7 0xaf454542398de2)) (q (w 0x15c6aa88b684db 0xc261e78cfa84e7 0x3d22185c009195d 0x291430f8bf1080e) (w 0x3e417943118b52 0x97402a43f38596 0x10c62a7850a87f3 0x10f61f08579097d)))) (q (q (q (w 0x111e23a84cb0935 0x112e4e58c190019 0xaf44ab80d70da9 0x3bf45628eea891f) (w 0x33845f944918216 0x16a42db8ccf078a 0x12f41578edc892f 0x3bf44c0821b0172)) (q (w 0x12b6248810b03de 0x12b2257ccb50d59 0x8945e844ad865e 0xb6c1fc83b8897f) (w 0x239c4cc86f70ea2 0x3340e6873f0e8a 0x19aa1fcc36b01b6 0x2ab4394897d1a42))) (q (q (w 0x9742a988ef11ca 0x64c46e86f10dde 0xe401f8155164e 0xe441fc83011b4e) (w 0x4741b589d5072a 0x36c06682bd039a 0x16fc00f8231116e 0xfe0a482d500f2)) (q (w 0x64e30a857d095d 0x52416a8079116d 0x67c0d0819c87f3 0xfe2045c5410116) (w 0x31ac378899904da 0xfe00f811d007e 0x29cc395845d0559 0xe5437c87a50d92))))) (q (q (q (q (w 0x1bdc3ab83b50722 0x24d40cec231003e 0x7c08e8c6b039a 0xfe60a48a988343) (w 0x3bf417786351dd5 0xfe441b832f0216 0x249c0d0835d06e2 0x273c25688368343)) (q (w 0x24d41308881100e 0x9cc0d0836f0552 0x1bdc382894b0eae 0x4742528c6b0de2) (w 0x2e820d0c1cd003e 0x1bc437b88ef0eae 0x23c428b426186de 0x2f543b485f70cde))) (q (q (w 0x1464065826102aa 0xdfa130c36f039a 0x201a154cb830fa6 0x98441b82a9095a) (w 0x4740d784a51672 0x13740e6885f003e 0x249c0a484a50b02 0xe4446a426190be)) (q (w 0x14542a680648553 0x26044bb86ad07a6 0xa0430b80b9075a 0xcbc2488efd03de) (w 0x19600f811d035e 0x8c41dc819d00a9 0x7c08e81cd0552 0x1b141fb81548173)))) (q (q (q (w 0x23447286f312a2 0x2e43a887550eae 0x4741b880d50196 0x20da046c1cd003e) (w 0x137459c808d00ca 0x68406482610552 0x4740a484a50b02 0x217c49381cd003e)) (q (w 0xfc42f8efb116e 0x35843be403f9172 0x19655f89150b5a 0x270478384290931) (w 0x19445285a90716 0x323c3bb81d10192 0x7c16a82bd06d6 0x19619984810cca))) (q (q (w 0x3f45fa8eb50019 0xccc41b8e89047e 0x38c0c3408d900e 0x1c0408f891b068e) (w 0x37241fa874b0956 0x145c33585530a9e 0x71c1b88be50b1a 0x23943cf88f5011a)) (q (w 0x26a4274870b0fca 0x229455f877d0ee6 0xccc032885f061a 0x12042358511103e) (w 0x196332801f094a 0x23640f873d1101 0xa0c10a406580ca 0x3562bd87428173))))))) (q (q (q (q (q (q (w 0x207a071cb49003d 0x4a45d4419d918a 0x77c500812f001a 0x207c19984db106e) (w 0x11ac0ce885f01c6 0x38e44d888f011a 0x15c4288c9d1111 0x23424080e3116e)) (q (w 0x223a032c88f00ca 0xf437540e380ae 0x32cc53b82df025f 0xaf41cb87470dae) (w 0x38e07188b6833b 0x32ca032c08d00ca 0x2d043f38747025e 0x2361b5839713de))) (q (q (w 0xaf417f812f05f9 0x3041a88c90825f 0xb4462f41a18ae2 0x302c24242158cb6) (w 0x1cfc3a3894b0fe6 0x2ec440f423f94ee 0x4dc006406580ca 0x2c0461e866e84c3)) (q (w 0x187c42942df91de 0x22e21fac2530717 0xfe600f83f7872e 0xfe444d84db1935) (w 0x37d450643f9903e 0x79c2fc445d9be6 0x28443db824b054a 0x138c20e843f0eca)))) (q (q (q (w 0x2d0433487df0d22 0x193411987e70fe6 0x22e20f3c36b057a 0x16fc0f3824b9936) (w 0x1fa445b84db003e 0x212c40f83f91136 0x9845fe42a580ca 0xfe6516883684c3)) (q (w 0x207c44d82a51739 0x318c079844a854b 0x217a225c47517b6 0x95416944859642) (w 0x9840968bfc8923 0x12660998b9684c3 0xb4c2dd8409067d 0x1864188433f84aa))) (q (q (w 0xc4600f82f70f5a 0x12fa256c4bd06f5 0x18d431b8c0f0c2a 0x12fe1cb81e6895f) (w 0x1ae465684910b75 0x333c1e78d7d1016 0x1604032801f05ee 0x2c1528c4b0b52)) (q (w 0x1ccc48c87ea8923 0xaf41b582db1172 0xb4c42f83090b76 0x7c17b825503fa) (w 0xa9462585a900ca 0x3c1a184c1e10016 0xc241018331079a 0x16a433280650922))))) (q (q (q (q (w 0x185c5248d8c8613 0xf3423f86b90923 0x19410183310c86 0xa9462585a90b02) (w 0x1a8422e42038812 0x11fc62f86630d46 0x18040fe82d318ee 0x7c17b820304aa)) (q (w 0x2c1528c4b0b52 0x333a101c409080e 0xc24101845d909e 0x19400f82f71e8e) (w 0x312c2d4881f0cca 0x16a46258f21054a 0xa94032801f05ee 0xbdc7a38c0e8407))) (q (q (w 0x80c4524309803e 0x16ac57e4203911e 0x194425820309c7 0x32474485468407) (w 0x1dfc4528837060e 0x138c5a483e10eee 0x220423484c50a22 0x31ec4c8857b01aa)) (q (w 0x217c1b584bf1172 0x199400f85810b7e 0x4cc2b984d3054a 0x12fe032884b0406) (w 0x207c25f8b070405 0x12fe57c86408407 0x12fa271c20309a6 0x17f40f144bf8406)))) (q (q (q (w 0x26ac1988bbf16ee 0x22dc00386570d5e 0x16a425f84d90612 0x138c568820300ca) (w 0xb420641e380ca 0x3a8412c8b870592 0x185c19a8d4b1452 0x1eb432b86af1356)) (q (w 0x206c41185a91896 0x19400f82f703c6 0x1262016c203054a 0x9d458b41e389a6) (w 0xa8c59580a5011e 0x15540f1888e811f 0x23c52b81bf164a 0x12c5f88043000e))) (q (q (w 0x212c45285a9141a 0x113c2248445116e 0x80c03282f70c16 0xb445c801f072e) (w 0x78e203881f054a 0x148a184c3e10931 0x78e152806503c6 0xcc62d4815d1961)) (q (w 0x77452f82571be5 0xbdc2bf8b9f0c3e 0x7c01680650b02 0x312c2d481e3103e) (w 0xcc224cc2a5114a 0x160403286b90bfa 0x19041528c4b005a 0x1264206881f09a6)))))) (q (q (q (q (q (w 0x317a0f1c1e3114a 0x187c23b825705a6 0x7c17b8659177e 0x1ae42d484090816) (w 0xb42c0864102ba 0x2c1528c4b103e 0x22942d48b9f000e 0xbdc03281e30816)) (q (w 0x2b1c592415d803e 0x12640df80988933 0x297c0d18049011e 0x57426c88b714ca) (w 0xbdc5cf89b3000e 0xe5c10180650b02 0x207c00f802d1172 0x16a40f184090816))) (q (q (w 0xa944528c4b0c16 0x112c48982d2811f 0x30430f867b04ae 0x1024205802d0662) (w 0xa9462585a903c6 0x2c1c032801f05ee 0x207c04784d30c82 0x134c32086b9114a)) (q (w 0x1604016881f011e 0x1abc60f402d854a 0x16ac0328ad0811f 0x71c4d1402d805a) (w 0x2662bd8c1e80cb 0x36445b8837b14e1 0x6f20aec65d02f2 0x17410541a382ea)))) (q (q (q (w 0x1d443ee86ef0e8e 0x47462a88fb0f0e 0x1b6202ec46b072e 0x1bba0f1c3970f92) (w 0xdc438142039d92 0xa9620b85068417 0xf2c2248c3702b5 0x18cc23a84a307d6)) (q (w 0x249c0068b89021a 0x18cc5f8415b9716 0x249c00f82f71712 0x56e5c5800d02b6) (w 0x1ae2198c92715a1 0x363462f85b70ce2 0x190424e82e505d6 0x16c2225c5a90c8e))) (q (q (w 0x333a24cc637092a 0x1a1a25fc4a305d6 0x96435c837d0932 0x12541e280bd0b76) (w 0x112c3178637097e 0x16a45a58a0d044e 0x56c32386410662 0x191c2c884be844f)) (q (w 0x56c1f284770662 0x112c2ea437d844e 0x13c1be83310b52 0x325a0adc15b044e) (w 0x11dc129849d05d6 0xf9402785911486 0x12fc5c585a90696 0x325a113cce50c8e))))) (q (q (q (q (w 0x127417582e50626 0x82c41742e58c8e 0x4740f1420b8c9a 0xacc0ea80930416) (w 0xb9431b8495017a 0x182c104859d037e 0x329c20585db088a 0x89c52f8b4b141a)) (q (w 0x339464d88b71172 0x12fc1e28adf1546 0x7c2d4834b0c8e 0x56c4938b8b005a) (w 0x1fcc3ac83548127 0x814179835d193e 0x182c68e8253014a 0x12402785d51e82))) (q (q (w 0xb400f8aa314be 0x108421680071172 0x18dc31983d1080e 0x24c0858bd10946) (w 0x35b445b88b90c9a 0x126003815b124e 0x209a052c3e70bb1 0x1d6466280bd95fa)) (q (w 0x23620f1c3970fe6 0x182c425888f00ce 0xe5c32683710e06 0x16740df80bd040b) (w 0x812105c02d003e 0x1f7c2a689af0382 0x35b445b88b903c6 0x2f4003801f005a)))) (q (q (q (w 0x56c49380930092 0x11043ed404990be 0x327c20e8a10817b 0x23fc4778933069a) (w 0xc543a887531232 0x78e1cb864d076a 0xa040f181bf19a5 0x78e21a835d06f6)) (q (w 0x4740f1891f0415 0x249c016801f0b7e 0x2f445c888f116e 0x11d44b282f3081a) (w 0x236c31b863308ee 0x1240068b89021a 0x56c6b680931716 0x318c5a7404990be))) (q (q (w 0x24c0ad84070ad6 0x1f413f8b5083c7 0x185c2318427084a 0x23e420682eb05d2) (w 0xc9424d87ef0946 0x1acc04989270b36 0x56c2b7815b03c6 0x11dc4b2840c8127)) (q (w 0x78c0498b89021a 0x191c42f815b0092 0x317c12b8bfa8093 0x347a382cb10a6) (w 0x24e2d4801f05ee 0x24c6ed83e50b45 0x288c24985911426 0x165c19885a9101e)))))))) (q (q (q (q (q (q (q (w 0x249c00f82f70d66 0x190429a85330a4e 0x317a086c89b0127 0x30ec2db849305c6) (w 0x56e2d486730cf6 0x16ec23b842f18ed 0x16a40fe82e30922 0x47455a815483c7)) (q (w 0x20dc447806706e2 0x17c4016801f116e 0x16a428081e30b6e 0xb40e68c4b02b6) (w 0x341658c5e83c7 0x1a5c0f18ca508ea 0x152c0868c4b0d3a 0x56c40780930d72))) (q (q (w 0x249c42583310c82 0x43642f80490c8e 0x288c35c87ad0b21 0xbca0adc5a90c82) (w 0x2f4424f8031095a 0x1854607862d0c66 0x42c32086b9095e 0x14bc2a0815b081a)) (q (w 0x124049810d0a86 0x3c84783403190be 0x313a024c5a9196e 0x47459f86ef0472) (w 0x223c0e6851108d6 0x7c016889b1102 0x22dc42f89271096 0x21c44740938062)))) (q (q (q (w 0x24e0188093010f 0x2682086c0311101 0xfc445286671de2 0x156402e83d307b2) (w 0x7c17b8a170f52 0x22e432689271096 0x339445b885f1936 0x11ac01680310126)) (q (w 0x131202ec88f021a 0xc1c66740938096 0x31e45fe810d8402 0x363c200415b8f5a) (w 0x7340aa86f50ec6 0x945e787f91136 0x3466682710776 0x7f416585b7199e))) (q (q (w 0x44c25d84911b1a 0x24c0ad83d307ce 0x1eb460787bd0d3a 0xbdc493802d0d66) (w 0x24e2d48641003e 0x317c4f5878310a5 0x346e082cb08fa 0x62c3208b57021a)) (q (w 0x2b7c493801f05ee 0x95c429415b8b52 0x102462f87830cc6 0x16a40068f070596) (w 0x78e00f82f707e2 0x16dc20483f50c11 0x12ec0f18201021a 0xfc40c58adf02b6))))) (q (q (q (q (w 0xbdc2d480930d72 0x24e3208927003e 0x2b840cb808108cd 0xc40498ad0821b) (w 0x17602e885f124e 0x33aa049c33110bd 0x14ac1cd840508aa 0xa9c393415b96ea)) (q (w 0x1d5c32a86951c1a 0xe5c37786f71232 0x4540ad418b839a 0x7341cb818b167e) (w 0x242432a84e682b7 0x1d6448c8e0d076a 0xef43d2879b190e 0x182c440815b094e))) (q (q (w 0x19940168c4b039a 0x7c1cb80310126 0x226c02e89411172 0x212c02e86410d6a) (w 0x1572018c85f124e 0x16a422e405d887e 0x167c3c183f08127 0x24c0fe82e318be)) (q (w 0x2c024840908fe 0xbdc2d4832f1e8e 0xb9c3444049803e 0x62e52685fd0a72) (w 0x1a1430c86590819 0x19dc64c41979272 0xb8c17381970a52 0x62c1e78ccf1876)))) (q (q (q (w 0x2c00380491a96 0x16a400f82f71e8e 0x21c65b4049865e 0xbdc197863f0092) (w 0x52426e885f003e 0x32da024c031005a 0x163c18683f11976 0x190c6a886b50b32)) (q (w 0x7c17b84dd0092 0xc442f802d0292 0x21e25c80308093 0x52426e40498092) (w 0x62e0438031005a 0x393c62a8e810359 0x252c1e188e51782 0x65e23586f10dde))) (q (q (w 0x11ac7278a39157d 0x2b420d6c3d907aa 0x2b041ae82ef065e 0x17b450382bb0c4a) (w 0x296c362871b0f1e 0x16fc06480dd019e 0xf54235811d10be 0x6b43be874707b2)) (q (w 0x65c0a9801f005a 0x33e00f802d023a 0x1ea42ad8a11193d 0x354414088b90c9a) (w 0x212c360832f1dfa 0xb40a4801f0b7e 0x393c2f680c910be 0x252c1e187f11782)))))) (q (q (q (q (q (w 0x33c255878114d6 0x7c016846b023a 0x26b442140cf911e 0x22dc35a80570bda) (w 0x62c452885f019e 0x12644080870092 0x21e30a85771431 0xc402484d51135)) (q (w 0x33e2d48a268093 0x22e20a9cd8f0b19 0x12a42a685550d52 0x474024862f08d2) (w 0x1b4a0c5c01f005a 0xb408e81978dde 0x164456841ad803e 0x18544ca84a10eb6))) (q (q (w 0x7c20b88b91562 0x42c0d688e50316 0xb40a484a509ba 0x217c02485810062) (w 0xdbc6888e0c8317 0x103c3b28db11772 0x66c37b840d0eae 0xaa44258b3f0326)) (q (w 0x22e408e8b39035e 0x52426e801f082e 0xc40248581005a 0x18fc63688b7094a) (w 0x129426e885f0316 0x1604018802d0292 0x7c08e81970092 0x18fc5c2418b805a)))) (q (q (q (w 0x7340c5419398da 0x1ae20c5c049005a 0x64c4d6803f0d16 0xb40a484a509ba) (w 0x217c01880490b02 0xf7c200418b8316 0x1be43b0852b14a2 0x11641de87a50f3e)) (q (w 0x22040ad8403094e 0x2bf40338c4b0c16 0xb42df81cd1096 0x217c0c98049003e) (w 0x24ec64f41938062 0x22040ad864d094e 0x312c265860b116e 0x7c0188afd111e))) (q (q (w 0x65e0168049039a 0x6b60c581931096 0x1abc5c3876b0819 0xbd4270840c835f) (w 0x2dc40fe8aef0126 0x185c1bd888f0996 0x2bf42d48c4b0f5a 0x124018885f1096)) (q (w 0x6b60d688b90316 0x2920f1c2df0de1 0x2f1a052c00d0442 0x55c5f586ef0a9a) (w 0xf9c12380530082 0x371c26e40418442 0x1ae2102c10b1d46 0x3b5c006420b870a))))) (q (q (q (q (w 0x91c6ec86b907ce 0x186430b8db50bae 0x81477e821b0526 0xbbc30b820a840b) (w 0x50c6a6420b9dfa 0x160435c869d0287 0x113c0898050844f 0xa8c11e8d1d165a)) (q (w 0x22e417683970082 0x137411386af070a 0x82c064810b1d46 0x18d431985cd0b96) (w 0x7c30582050c5a 0xcbc2c080310292 0x7340d6885f135a 0x1372020c02d0092))) (q (q (w 0x42c08380f5014a 0xc442f802d0292 0x223a028c0490b02 0x36f41c286b9186a) (w 0x3bf450782ef04ae 0x30dc316863500a2 0x1242c080310082 0x217c4d6832f0316)) (q (w 0x11340a14041835a 0x82c34f861f1d46 0x18cc31a862d053a 0x29408584dc814b) (w 0x29614e82051dfa 0xbbc1c283ad0d71 0x30dc02886351dfa 0x52419789ad014a)))) (q (q (q (w 0x1604018885f005a 0x2b44028c0410092 0x1442918048814b 0x66c045840c8287) (w 0xa741bd810b1cda 0x50c020861510be 0x201c15581528117 0x9f40bc819503a6)) (q (w 0x7f404985b7081a 0x22dc44085111cda 0xe3c0e6884b035e 0x185414e837b00a2) (w 0x1a7c32185a909f6 0x217c0a180a50082 0x22e024802d0116 0x65c1f886b91829))) (q (q (w 0x1fe4565811d0326 0x8240da81bf03a6 0xd4c227844d0096 0xebc0ee8a451e82) (w 0x2942d4808b1172 0x1242c08143053a 0xb40288041071e 0x1d92020c01f05ee)) (q (w 0x20dc10385170862 0x1be447287570f4a 0x2cfc58d86ef0dee 0x12402081cd00ce) (w 0x212c00f802d023a 0x78c0ab404b911e 0x22dc360851106e2 0x7340a48881106e))))))) (q (q (q (q (q (q (w 0x12401680670082 0x56c3a488b880a3 0x2d9442083bd0a9a 0x220441b86c10a26) (w 0x1040e6814900a2 0x182c03380310996 0xb40258afd1896 0x212c024801f10be)) (q (w 0x1bbc0c181508097 0x47420b82a50ea2 0x73441b888f072e 0x1b042898af680a3) (w 0x52441b88a51102 0x22e402884cb039a 0x7c01680490082 0x33a426e40518062))) (q (q (w 0x1ae402885a9019e 0x1604018802d0292 0x217c4d6832f0092 0x125c18640518096) (w 0x217c197803103ee 0x314c03f848a80cf 0x1d4c5af86df0fca 0x17c5ea89a908aa)) (q (w 0x19469481150232 0x2d845b181cb157a 0x144c1df837113c2 0x22944408af90d82) (w 0x26b40e68149003e 0xfc033888f0996 0x14477d802d0d16 0x124020885f0096)))) (q (q (q (w 0xc602088370062 0xdca020c11518d5 0x2efa024c6570d5e 0xda45c9404b8616) (w 0xb5403c888e80a3 0x19601681490062 0x19e2d48d791875 0x283411d8f530455)) (q (w 0x7c17b84490c32 0x2e7a045c03105aa 0x2962d4800710aa 0x31dc067c5fd0819) (w 0x17fc5718a0c8287 0x26ec0338bbf096a 0x16a403284cb0812 0xb4c00480c30c6e))) (q (q (w 0x7c17b803105aa 0xa7c25a81bc8013 0x249430f81dd14be 0x2fc004840d0bfa) (w 0xb5417b80c305a6 0x16a4032801f0062 0x299c71740099896 0xed44fb825f06be)) (q (w 0x1fcc3ac87471496 0x73415e8397193e 0x12c462f864b0406 0x187c52f82310502) (w 0x17f44928cb11172 0x16fc00480c1081a 0xc416a802d003e 0x1942d48c4b0c16))))) (q (q (q (q (w 0x2fe4a584868013 0x22e41cb8051106d 0x7c6268ae50183 0xb400489bd0b52) (w 0x19ec65841538062 0xbdc19a8bab1356 0xb540168149003e 0x240a985a90062)) (q (w 0x20c2004cc4b00ca 0x12d4028800d0346 0xa7c1cb8975096e 0x22e468e81dd14be) (w 0x2b9457182590baa 0xb400f8c4d1952 0x19426780090b52 0x12c20640098062))) (q (q (w 0x94c492838a8097 0x17f461d87370852 0x7c17b80090096 0x194265803105aa) (w 0x68420640098b52 0x1cdc42985fd0c3e 0xc416a801f05ee 0x12e12b82550b52)) (q (w 0x26f41cb80511061 0x187c25a8c4b09fe 0x6841ac88b914be 0xc4016801f08f6) (w 0x196c12b85a9099e 0x8520a9c0650012 0x24c0fc800d08fa 0x12c6548153081a)))) (q (q (q (w 0x1222004c0650012 0x37c53b804b9a6a 0x18fc124415390f6 0x25a41ae82a30d0a) (w 0x196c15e81cd13fa 0x19c2ff829904b2 0xeec0a98025080e 0x11f400681f9199e)) (q (w 0x283410484691952 0x174c188801f1172 0xb40a484cf13e2 0xb5403284cb0b52) (w 0x54e00487ad0062 0x54c280823f1101 0x340fc8ccf0776 0x1eb445c801f08fa))) (q (q (w 0x32a43058a0d0412 0x133c4f885d30622 0x132c2d4802d0292 0x194004803105aa) (w 0x20a40e9895c82a7 0x1bdc0a8815501be 0xc040dc8745037e 0x317c26383510226)) (q (w 0x96432d815306b2 0x82414c844d089e 0x19c50685d30bfe 0x16a4004840713e2) (w 0xc415e82d50292 0x132c267802d003e 0x132c440400980ca 0xb5a0a9c06500cf)))))) (q (q (q (q (q (w 0x56e02f89c71616 0x1c8c22a861119d5 0x143c5b48bd90ed2 0x2dd44768af702b6) (w 0xe5c54b836706be 0x229415e81cd01be 0xb400f803102b7 0x133c44d81530012)) (q (w 0x140404c415380ca 0x238439c89a9157a 0x54c45c86af00ca 0xb400f803101be) (w 0x1a144de88368133 0x195c04c835d06d2 0x54c45c86af010e 0x24452803100ca))) (q (q (w 0x2603284cb1102 0x11d46318c1d0019 0xb5403c888f0012 0x22a401681490062) (w 0x1902032c5430012 0x19444040998012 0x26435780c080cb 0x7c016803100ca)) (q (w 0x3062a68c8c80cb 0x7c1cb80510061 0xeec0254051805a 0x44c66782090602) (w 0x286c0458a0d08d2 0x37c15e83e10f62 0xcd462685a900ca 0xc416a801f05ee)))) (q (q (q (w 0xb40a480090c8e 0x188c76487328097 0x24c0f0899f15d6 0x120415e83bb1c6a) (w 0x3445c860b01be 0x297c0138d1d12ea 0x25040328c4b0096 0xbdc19a8ca90b52)) (q (w 0x191c01882d5003e 0x22e004802d0292 0x13fc48c854d1971 0x317c57580c30e66) (w 0x19ec33881e1081a 0x22c61d8ccf0bfa 0x9c4ba800d08fa 0x32a40258a5f1a3a))) (q (q (w 0x312c30585a900ca 0x190419a89411172 0xc416a801f05ee 0xb40a480090c8e) (w 0x38bc1408f408013 0x223a013c5bf0412 0x52416a80790012 0x3d7a004c02d0062)) (q (w 0x267c399854d0c46 0x3c0f582d70e86 0x56c45c400f857a 0xc400f80990d5e) (w 0x26004802d00ca 0x2600483c90131 0x32ca025c1c109f9 0x2772032c64d1a9e))))) (q (q (q (q (w 0x440028701068e 0x273c0c381150232 0x1bdc384815702a2 0x169c1bb85190e72) (w 0xc406b801f057a 0x29a203cc02d0386 0xb437b89a912a2 0x22c39c8c7c8117)) (q (w 0x70c03c88850a26 0x35c004801f057a 0x395a045c031005a 0x169c39c86f701ae) (w 0xc415e8009116e 0x294a04cc02d003e 0x93c1a280611b4e 0x1b7c37f817304d6))) (q (q (w 0x5345b481870312 0x239c1bb80d70232 0x169c39c87090e66 0x5c3368cd1057a) (w 0x1234311846d08de 0x35c2df851d133a 0x169c39c89a90dee 0xb400f8031057a)) (q (w 0x70427e824a80c3 0x18443d8879099e 0x2404588b70132 0x186016801f0062) (w 0x11d45098c111841 0x12c00f408b8ad2 0x226c1258031005a 0x2222025c009116e)))) (q (q (q (w 0x18402584d50996 0x2403c88928097 0x2e9464640998096 0xc400f88450226) (w 0x144016800900f2 0x12e030804b0132 0x11d4265843d0449 0x18600488b680a3)) (q (w 0x1840188af50059 0x31dc217844680f3 0x3405d8591081a 0x132c23a88550f62) (w 0x1e44408ca90b52 0xcd44f4857480f3 0xb540a482f700f2 0x24016801f0062))) (q (q (w 0xb400484b280f3 0x14406a40998062 0xe5c45c84cb106e 0x14441b40bb803e) (w 0x2ec54b80c917a2 0x1e404c84cb08ea 0x7c15e81cd06d6 0xc40258061005a)) (q (w 0x3c08c8bca8097 0x32cc5bc8b8d1ca2 0x239c48c87e7077e 0x1b5c0e488a503ce) (w 0x23846d58c750e66 0x193415e85bf01be 0x7c440839706d6 0xc400488b7005a))))))))) (q (q (q (q (q (q (q (q (w 0x22c267824b099e 0x32007c89b099e 0x133c2d48adf1a5e 0x8245fb87e680a3) (w 0x942f88c5b0cd2 0x7e466780930b6e 0x7c15e836b00a2 0x19342d480310012)) (q (w 0x191c19a87ab1172 0x22dc007889b099e 0x52400f82f70096 0x2401882d5005a) (w 0x2f540aa400f911e 0x32b4005833e8097 0x1463d680a5173e 0x1e61ba8ebf0cd1))) (q (q (w 0x28444be841d1681 0x15642ad828711de 0x337c3d480650e7e 0x193408e836b17de) (w 0xb400f80310b7e 0x22e00780611172 0x22c345803f159d 0x312a049c00f005a)) (q (w 0x24c45285a900a2 0x2416a82f71102 0x7c0188af5094a 0x1a2c016803f00c2) (w 0x2202004c00f0116 0x226c3598d230452 0xb4007811d0012 0x22c0188061003e)))) (q (q (q (w 0x3e197885e8013 0x3da00fc3bb0419 0x4f4260402d8a6e 0xe5c4da403188fa) (w 0x1460e08e7e807f 0x18615e8397152d 0x22e47289190b81 0x235a049c3911679)) (q (w 0x3c0c0cf40998012 0x2ac04a80971252 0x74c01780250362 0x164424d40978102) (w 0x2ae3a38a52814b 0x1b146d685f30ed1 0x193c06880e11a7a 0x1f44630866f0c46))) (q (q (w 0x1b5c15e83771a72 0x2ee3e788ef0fae 0x2ec3e8843710ed 0x3463e688e506ee) (w 0x105206aca6d1c65 0x26442640f7869a 0x536085885e8133 0x24b20a9c50508e1)) (q (w 0xa14602415b8aa6 0x345c1dc8629057e 0x1d5c16e888b0a0a 0x1bdc4cc8b3311ca) (w 0x7341b586f10dde 0x60e2418d2882f3 0x1dda07ec0fd10bd 0x2c5442f418b86d6))))) (q (q (q (q (w 0x5e428a8b328327 0x15c446441978de2 0xb2c42f419b8816 0x68e613894e8343) (w 0x5e60e6817902ad 0x6b632785051469 0x222a085c10b03fd 0x39ca0d7c1c101ae)) (q (w 0x9a41dc897d04ba 0xe0442f41b186ce 0x6f60fd885e836b 0x217a0eec1ef10bd) (w 0xbc442f41e385da 0x7ae466885e83cf 0x217a0f7c8cf10bd 0x41442f41fb85de))) (q (q (w 0x7f6179885e820b 0x217a0ffc2f510bd 0x41c42f420391a2 0x3d607a885e820f) (w 0x217a078c0f110bd 0x40442f40f981f2 0x816196885e8203 0x217a0fac1f510bd)) (q (w 0xc8c42f42078642 0x836163885e8417 0x217a10ac2d50711 0x7dc42f42258592) (w 0x806100885e83ef 0x217a113c2d50671 0xe1442f422985ce 0x8c656e885e8457)))) (q (q (q (w 0x217a11ccb0d10bd 0xdec42f423b94ba 0x8fe578885e847b 0x217a061c2d50185) (w 0x2a5442f415982b2 0x92e1ab885e8493 0x217a127caab10bd 0x283c42f42558706)) (q (w 0x9ae514885e84d3 0x217a13ecb1d10bd 0x2ae442f42999606 0xa8e562885e853f) (w 0x217a063c0c710bd 0xcec42f42a58f32 0xace15c885e8557 0x217a15ccc0110bd))) (q (q (w 0x2fb442f42c7968a 0xb2e576885e8593 0x217a169cc5110bd 0x290442f42d79826) (w 0xb8e4c3885e85bf 0x217a172cd7d10bd 0x375442f42e78fc2 0xbae1cf885e85d3)) (q (w 0x217a176cdbf10bd 0xb546e142ef9646 0xbce713885e85e3 0x217a17acea510bd) (w 0x2dc442f430b9b9e 0xc4616a8e84861b 0x217a189c97b10bd 0x3bdc42f43219d32)))))) (q (q (q (q (q (w 0xc96636885e8647 0x217a0f2c2d503c9 0x242c42f432d8a7e 0xbee16a82fa865f) (w 0x217a198c2d51185 0xd2c42f4335960e 0xcee1a7885e8673 0x43a19fcea310bd)) (q (w 0x1fdc42f410f85aa 0x2de05b885e868b 0x217a1a3c2d516cd 0x2f9c42f434b8a76) (w 0xd466a3885e869f 0x217a1a9c9f510bd 0x114c42f4355922e 0xb5616a833686af))) (q (q (w 0x217a19bcbf310bd 0x57442f435987e6 0x42e085885e82bb 0x54244862913a5) (w 0x2443f4371802e 0x17446943739106 0x1aaa02ec64d0d22 0x18f21bac6ad1512)) (q (w 0x161205dc5190176 0x254405d855301a2 0x2ee28c863d0faa 0x3461b980571119) (w 0xdce32f82250c71 0x147a1bdc2a30b71 0xd8c0cc437d89ae 0x32e065815e8333)))) (q (q (q (w 0x3120afc62318e1 0x922062c99911de 0x3a6c0d5800d00e6 0xc2c196813b0282) (w 0x18f2039c21f040e 0x15c45b41ab8d26 0xe0e63f88388703 0xe164cc894b10b9)) (q (w 0x19ac4be841d0bf1 0x10ec4bb438986d6 0xe460048ee08717 0x236288808d0315) (w 0x1a0c4de84bd14a9 0x60a1cdc6570d02 0x60e288818b06d6 0x1ab21cfc29f15dd))) (q (q (w 0x146459942938526 0x1ebc2e443af86ee 0x70c1bb848e8773 0x8f40de82aa86ef) (w 0x1f3c47780d48557 0x18f43eb8759076a 0xef60de81fc81ab 0x14141318baf0715)) (q (w 0x73454689b10a2a 0x19341b58b4112fa 0x1f3448c87d70eb2 0x98e31e87d512a2) (w 0xe2e2a885050b11 0x235a04cc7d90131 0x37c58f43bf8b7e 0x37c00f8e128787))))) (q (q (q (q (w 0x303200fc8ef06d6 0x97451f43c98306 0x1f3c36b801e84bb 0xf4631e801f8fae) (w 0xfb2097c0df025d 0xf4e2678a2b1506 0xf4a1eac9e70701 0x1821e9c0090816)) (q (w 0xf448643d986d2 0x10444c5403d94a6 0xdac07b43df891a 0x2b6c0fe40f78872) (w 0x34a42d78b0487cb 0x23bc288836b19ce 0x11ac06c8d5687e3 0x23a06cc3810a3a))) (q (q (w 0x1abc3528bf90a92 0x10d420643f38012 0x14e4294848707eb 0x15b43dd44038a02) (w 0x102608e8530880f 0x24fa205c03d1c5d 0x281c4868717072a 0xe15e8003015e)) (q (w 0x1a12035c1d700d5 0x2be32b861d05e2 0x248a058c0b10701 0x207c44d88b7039a) (w 0x2dc03985ea85e3 0x88c7944073810a 0x2cbc3354085828e 0xc8619080988447)))) (q (q (q (w 0x18f4207c3970d25 0x45408c86be8823 0x377c01c8a06822b 0x1c3438a81151552) (w 0x3c4c2eb40399d8a 0x1b5c01c41158baa 0x18f43eb87470df2 0x188c3c287ce8073)) (q (w 0x21a220acc650c7a 0x105e435886701ca 0x13d201cc2bd0071 0x151410a44258c52) (w 0x94c12b8049081a 0x275c3538c910eb6 0x12635786570012 0x8561638a3d0325))) (q (q (w 0x23bc3eb875915a5 0x95e3ea89510f9e 0x3540cc8b9b1775 0x2f8c1c58765080a) (w 0x1f5c3ac864d039e 0x1f544a887cd1232 0x7dc04c40d58c7a 0x7de31b81fa8333)) (q (w 0xe2e07881a103cd 0x5a402281f70985 0x2c443641f7826e 0x2b0a058c8971156) (w 0x262213c3811926 0x4b4616406f80de 0x3182096c4d30012 0x88e4cc88ef0446))))))) (q (q (q (q (q (q (w 0x2621bec0ff06f9 0x2e45294245848a 0xa143c940b98e8e 0x1d6436b83b5035e) (w 0x350c4d887d7006e 0x35c1b4863d1746 0x10a600c85a4835f 0x8f2216cc5d007a)) (q (w 0x81c1068317042e 0x10d648c805c885f 0xc340408023187d 0x4ec11f8269001a) (w 0xb1c0c9831705ea 0x8fe1d5820d159a 0x4ec00682d30bb9 0x208410689490282))) (q (q (w 0x81c3e342c7847e 0x1de411f8821058e 0x71c0e7824b0fea 0x2b346a8423f837e) (w 0x10de0728821058f 0x208221ccacd1509 0x205417384391866 0x4ec40b800d086e)) (q (w 0x8fc40c81450282 0xbcc723831e886f 0x8342b783ab086e 0x92c11f8819037e) (w 0xbcc04a822c847f 0x392c2b783ab0376 0x6fc10682f700a2 0x14611f81c10d16)))) (q (q (q (w 0x146028820d1c91 0x83402882071291 0x8b6307889c80a3 0x1441d5819305e6) (w 0x1d9a028c23f039a 0x2264106830f05a6 0x8f41de42f39886 0x2b341164437861a)) (q (w 0xeac10682f3062e 0x81c2178202845b 0x20c462183ab045a 0xc340ee82ea8407) (w 0x81c2178317042e 0x137a116c3ab041a 0x108c2d0842105d2 0x10da174c40d1e06))) (q (q (w 0x320c31782e90c36 0xba6083856f145e 0x27415081f100f9 0x8c100830d0592) (w 0x6f608381fd037a 0x366c29683ef08a1 0xa844ff807d0322 0x1a5c0de823d013a)) (q (w 0xaac186407d8ade 0xba4083807d097a 0x6fc0a4856f09f2 0x10cc19c860480fb) (w 0x337426f83c71b3e 0xca04ec089020e 0x274231842100f6 0x6d41148089020e))))) (q (q (q (q (w 0x10347818089033e 0x834566830f00fa 0x13e4083822d1b3a 0x5140a0813b001a) (w 0x70402882030ade 0x6fc11f8149039a 0x7c440340338756 0xb4c14b81b9054a)) (q (w 0x41c01983171892 0x50409d822d001a 0x80c106856f0756 0x7240e681c100a2) (w 0xe0a019c1bf047e 0xb9c1df407b858e 0x50409d800d00f6 0x80c0198835028a))) (q (q (w 0x8fc0e681c100a2 0x1460d3881e8067 0x14dc0858d6f1b21 0x2046cd80971102) (w 0x22d440380e502ba 0xadc19f856f0012 0x63c1d5832d041a 0x264028881f0392)) (q (w 0x51409d832d001a 0x83409883ab056e 0x1ee01980b7037e 0x2403ec1cd10c1) (w 0x1ec1d5832d016e 0x17ac410407b8066 0xeac196807b0113 0x92c01980b70012)))) (q (q (q (w 0x1de44b1881880f7 0x5d41de800c812f 0x6dc760823d067e 0xeac15b897f0ade) (w 0xcc03d81bf041a 0x24044405180a2 0x2dc004805100fa 0x92c019807b0616)) (q (w 0x202407287fc8067 0x83457340518ffe 0x28b203dc20b0262 0x224445d807d88d6) (w 0x22661988bd1166 0x2634044816f12e5 0xe0c0e280510122 0x58c5cc80c9020a))) (q (q (w 0x2ba416283e900f6 0xcc0df820d1536 0xd5a028c1310416 0x146098805106aa) (w 0x4c403dc0fd06ad 0x714418405180a2 0xbb419183b11002 0x4040b180710046)) (q (w 0x4c4028820b037e 0x226098835680e3 0x4ac444807d116d 0x9d45ad407d90f6) (w 0x1f44bc83be813b 0x3c40068ae91132 0x20c404480c9020a 0xcc10688a100f6)))))) (q (q (q (q (q (w 0x1c409880510416 0x8c44cb809c80a3 0x7bc1358e9b0742 0x1ee10681a5010a) (w 0x83457489791865 0x22c3b9407d8416 0x20bc235855504e6 0x20d44b580c900fa)) (q (w 0x3f4105820d15d2 0x20bc1eb842680fb 0x22dc03e883909a6 0x2ba4617883500f6) (w 0x25ac1d8883d001a 0x32407e810501e2 0x82c01981bf041a 0x8ec0e380710262))) (q (q (w 0xce105813100a2 0x20412481f10329 0x2204072888e80a3 0xe9c2178c3280e3) (w 0x53415c81fb14f2 0x211a038c20d00e2 0xb2c78e8bd316aa 0x31c0f78e9b03d6)) (q (w 0x83403881450ad2 0x1fd40e6880080e3 0x7240e7881880f7 0x1cc0e6889a80fb) (w 0x2d0a038c03300e2 0x20c0068239132e 0xe8408380f5047a 0x8ec18d827d1d36)))) (q (q (q (w 0x1ce106889d0326 0x2e445a18b7b0471 0xbd411e82cb0106 0xc6c13e8e9b020e) (w 0x73441081930476 0x5fc0df820d00e6 0xcc03e807b00e2 0x8c61f831680e7)) (q (w 0x79c0408e9b047a 0x310c083826903f6 0x83403e807b00e6 0x432039c033037e) (w 0x29c23084631e06 0xa3c0068095020e 0xe9c18b813b0282 0x41c028407b841a))) (q (q (w 0x4ec0a0823d001a 0x14603981bf00f6 0xd4c40d85e10131 0x4ec17a800d0532) (w 0x2084004881d0282 0x1c40bf8033041a 0x1ee2ef880280e7 0x3440281070532)) (q (w 0x20240a0813b0012 0x83402880730392 0xb2c03d405180e2 0x240c988051d36) (w 0x14403881c91012 0xb2c2f0881a80e7 0xbd410e8e9b0132 0x64c11d881d0636))))) (q (q (q (q (w 0x83403988210012 0x144038817f0066 0x2cec76380a080e7 0x340218047043a) (w 0x8e407a8107037e 0x8ec18d827d047a 0x1cc028820d0326 0x7ac189800c808f)) (q (w 0x7bc1d38e9b047a 0xb2c5c8817680f7 0x2ba445781ef1d36 0x144039804700f6) (w 0x207a023c20d00e2 0xce02381a70066 0xcc1038acd0f7d 0x21a401d89928067))) (q (q (w 0x15c42bb840c808f 0x1c61a681ac80a3 0xe02039c2f901a1 0x2467a407b8d8e) (w 0x2065a9838080fb 0xe02042c1db080d 0x241ba408995aa 0x2561b580c48117)) (q (w 0x8da04ec51108bd 0x3741b840a19222 0x3161998098814f 0x262063c2b10131) (w 0xca404c40d183ba 0x3c6157809881bb 0x26203bc0770131 0x1b404c407580ea)))) (q (q (q (w 0x3d60fa809880db 0x26207ec3270131 0x85c04c4107840e 0x43610c80988217) (w 0x262095c21b0131 0x87c04c413b8442 0x5be0f9809882bb 0x2620bac1f90131)) (q (w 0x81404c4177843a 0x3e0078098831f 0x2620c8c2410131 0x90c04c4193848e) (w 0x6561b581968133 0x65e5a6873b0769 0x191a0cfc1990b71 0x69e26981a5818a))) (q (q (w 0x20420d6c36b0629 0x2a020dbc1c91706 0x6e622c85150bee 0x25bc156851518cd) (w 0x2bec36286cd0e5a 0x1c42e280db019a 0x345c14281cd06d6 0x6fe06e8642837b)) (q (w 0x2620eecb9b0205 0x306c00641eb82de 0x2a7a0f7c0fd00ea 0x6bc5d187d7002a) (w 0x6be06b83690c7a 0x185c04541f18382 0xfec272408b875a 0xdc002870102e6)))))))) (q (q (q (q (q (q (w 0x115c03f40058166 0x145ec824d0b0e 0x31bc53e841b16be 0x238436e87391352) (w 0xdc5b786bf0d8a 0x30941c286f102ae 0x2382002c0b301be 0x145b781891262)) (q (w 0xe143788157006e 0x122a002c0b301be 0x5c00882d90c52 0x250c5044011802a) (w 0x140c3870709d2 0xe1437881570022 0x1444673400581be 0x223c23a8a6e8023))) (q (q (w 0xc0a00ac533078a 0x3200bc0230042 0x866ee816b026a 0x129417d803b00e5) (w 0xe3c31a874c8047 0x13ac089831d0636 0x1ce48c88e502ba 0x387c16e801903d9)) (q (w 0x1c3c38f8365057e 0x5dc0a3831c80ff 0x59c61489f88167 0x4d63e2813902d6) (w 0x17f4526816f1791 0x5ce2bd8c8c828f 0x1d9a0c3c1091415 0x251409e800d0796)))) (q (q (q (w 0x22642bd8ca1030e 0x22740b984750012 0x5ce6158c44827b 0x61e2d481751669) (w 0x93a0c4c3cb1289 0x378c01041f38796 0x40407a81fe8043 0x40623a817281eb)) (q (w 0x79a0b9c15d03dd 0x63c15981a10332 0x1c74791824483df 0xc6c42b819283eb) (w 0x42c12c4193863a 0x1f2c1d182cd063a 0xb3c0bb800c83f3 0xb7a0fdc949128e))) (q (q (w 0x1dc0b142018332 0x301c05c8e748407 0x8cc01e83b30d1a 0x1d1c3ac8395057a) (w 0x6c4b840b98dae 0xd941b0401b803a 0x8160ae85d4803b 0xa9c5dc8d111c41)) (q (w 0x82e0ae8a0c840f 0x912036c06d1805 0xa440c841938326 0x2a460f4217862e) (w 0x121a043c567010e 0x6642de40a98426 0x9640b78b088433 0x1aac32f840d0c2e))))) (q (q (q (q (w 0x86e2d486a90886 0x5bc04180c704fd 0x17fc0b785b68107 0x1bc03a800c843b) (w 0x9c413b871c843f 0x8a6167821e8443 0xc8a116ce050809 0x1c443da40d181a2)) (q (w 0x1c820f6c38903da 0x1c7c0b886510586 0x5c6156872d0dfa 0x3460c780d10619) (w 0x7600e81810129 0x94432881ed1c3d 0xab45f1801d01b6 0xed4142807f0e5a))) (q (q (w 0x6c43ea89511306 0x1f3c47786d7039a 0xdac31e87d70eb2 0x223c1e48380803b) (w 0x17fc041407f9136 0x6c42c18d388107 0x23bc3eb86d70eb2 0x1d1c37381230f9e)) (q (w 0x6415e87cd11ca 0x1f5c36b826d139a 0x18d41f241238c7a 0x6062de85b70776) (w 0x13c0fa42318be2 0xd74118404f848a 0x291c0a3840c8463 0xf2441b88b7137a)))) (q (q (q (w 0x25842bd808b02c2 0x18f43eb86d70b52 0x226c6c48d2d10e2 0x64a03fcd8900fe) (w 0x57409c80fd02e6 0x207c0a3c5a90d9e 0x1fc6968d8902c3 0xe8c2328a608467)) (q (w 0x28341ce85a9043a 0x2bd445b423782ba 0x362444d8d2d046e 0x207a119c07f0466) (w 0x2a8c026819301fa 0x5742d48a0d022a 0x2bd407142399b12 0x1fc11982391136))) (q (q (w 0xc1c2dc407f9a5a 0x1ac4043423398f2 0x5d40998232810f 0x258440f84d104c2) (w 0x1fc2b38d2d0b52 0x100c2b142339b12 0x252c75388b7106e 0x1f3c00f800106d2)) (q (w 0x21c431e80390cfa 0x362406f85bf0b56 0x223c03f8d2d0466 0x22da000c07f01ca) (w 0x34b411b816107a2 0x3944478d890002 0x4a410f400180fe 0x33840ff403982da)))))) (q (q (q (w 0x16dc2dc8aef0856 0x362203fc5a90332 0x46968871016e 0x17c41dd84148253) (w 0x16a40cc85b70b72 0x78e11281e282c3 0x11ec1b9808b04b1 0x2584526840d0ae2)) (q (w 0x36242d48199043a 0x22e45b8d2d0002 0xe34688809f1699 0x1be422b84050eca) (w 0x116c0e6863d0fae 0x5860b08d88813f 0x22c28880011a5a 0x582045c0e31136))) (q (q (w 0x4696808b0a22 0x44c2e8408b9136 0x1d1c17e8301071e 0x18dc104863d0fae) (w 0x7f404c82bb0c62 0x9c413d83cf004a 0x16e4577842b0c12 0x34b42d481990b6e)) (w 0x159c04381291b12 0x223c04580011a5a 0x6440808b01ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140201960611880),(1,767553653994716506561653678099),(2,172879561151480266458951538454463410020375),(4,2040039),(7,136901613223976),(8,14020088505352818696245),(9,1261025489527685125),(10,1031448024021835862),(11,8449599694788138967173),(13,1387146622072692741),(14,2555893131643627647522207114264601),(15,13909876424616851185689),(16,65289853400928323191906440),(17,9334737114967692730421),(19,628943363761245478770639691782),(20,77682782078177600469393586),(22,1013428677709635731),(24,122060287959187),(25,12281348129),(28,65288783381669163702583336),(29,139102516093015),(30,1396149973036736519),(31,4686035974915774218262),(32,10330613560679451492371),(35,1139528365683712054),(36,9408979025202163204149),(37,14647975820014911668242),(39,69520577260744911948415016),(40,140202699579596),(42,435607954403371911142128581328360312029188),(43,16979255381),(46,945824578020921707974638534718),(48,4685743240939995136020),(50,4686036005152478371862),(51,136903762042964),(53,8264934064328472141959),(54,6493974569610130808872),(55,84121834545192),(56,14020088499305101885472),(57,1022608294705032899583736995880),(58,84121834528808),(59,84122371432488),(60,114859316620756203868667949),(61,572010484829167686),(62,1121518367436087502),(63,76170850062924567068180520),(64,4685909891720541372436),(65,76473007546182902513541160),(66,1153045214430617745),(68,1878068120661958733),(70,314474552489405253586629599256),(71,1148557009912316124),(73,213859239911468),(74,1878069771338424340),(75,123155772538913),(77,423386195876323335),(78,4612104899927413997584),(79,2454411749613440737714444230139921),(80,628937015609942896494368686227),(82,69219120722233432773116110),(83,102770058244427991996243973),(84,841830359948497422048181936148),(85,1950092727203307558),(87,633902378470203583528598470709),(88,76775202269732942950096981),(89,7932955736791659372584),(90,6896247072203837765527830072967172),(91,127008962437172),(92,15975272213989093187631),(93,309521583406448604964677025821),(94,127008761323727),(95,15384998935373962969094),(96,1121514519010656351),(97,100067571884085),(98,136901614051368),(99,97318390079528),(101,3468379716619109343251),(103,1139541013222342862),(104,9408623190248964653096),(106,4686036011202611101713),(108,391859900516638745),(110,136901614297128),(113,14362312789),(114,123703179010133),(116,4685936917164583174191),(118,69820152100728444130148407),(120,97318524297256),(122,6936804518167793008680),(123,940931148534572090232270135328),(124,117107988783156),(126,101717107744808),(128,8486475169637701173382),(129,2140043014223769698320),(130,117108257234996),(131,101717106917416),(133,100617059360808),(134,96218475716648),(135,702645114753835061),(136,954848893111279751),(138,9408879933364970504326),(145,170161290062386625614289257315413407268888),(146,767606847874518221259964350482),(149,127005338427432),(150,136903627317395),(151,93694924242954495960981525),(154,534855083523314630902953484438),(157,127004801294376),(158,631417127851404190303273287776),(159,118209782145156),(161,9335083949871146377422),(163,8523427204578262851624),(166,117108525670452),(167,6247675434875301252513026816548884),(169,4612122917624860950560),(172,140754199961652),(173,1585320400987480096),(174,127005875298344),(175,563003286044172317),(183,125905692565544),(184,38091780342023520295215826314350236083968960249872),(185,69823399006939383589814312),(186,125905155432488),(187,100616522227752),(188,2535556245424212792756328995127304),(189,4685936918815998140441),(190,4848065414793214095374973951721618),(192,841870561786871402707760619572),(193,15385615950514420883509),(194,972894629849669777),(195,1040457422299242536),(196,8449581681490282053765),(197,563000536660877332),(198,4685909891718528278550),(199,101715093651496),(200,828759099600830504),(201,6789226069126456344616),(202,695760084810712847835352735764),(203,96718529960489587302408214),(204,125905154768936),(205,1148544363515281623),(206,1072094460589134899425434697752),(207,1031448572635545640),(208,12013690932),(209,309514329740872988338835390496),(210,136903694426152),(211,136903627317288),(212,972894629849669648),(213,4686036011202946514997),(214,4686035995256873721888),(215,544964694117687321),(216,940931155286215545139826630688),(217,68725181423645),(218,103915459944500),(219,122113314269310596937883665),(220,4612122909926467412000),(222,284381915163660232042091898648244630021552336604962822),(223,140754199961640),(229,436899743067701265),(238,945824577910070084203733909520),(241,846779546632224820),(242,9372085527150213128245),(243,828760198978109492),(245,8449401514412288835624),(246,7707625171273383191944584199708676),(247,65289853261297492416692264),(248,66524010487833),(249,8449577176787116400692),(250,69520023849405603923410984),(251,534855083670893083243362443316),(252,9408668240540165390376),(253,9408668240538688847912),(254,846774597487591476),(255,846777896022474804),(256,8449437548705657290792),(257,55616491349509745386070056),(258,1071983720075288616),(259,14906365357681660993574),(261,1040457421293019176),(262,12282388532),(266,1121500773101895732),(267,57128534202866953104949288),(268,1062975419294580776),(269,633902377658542341786336477224),(270,1139536614974136360),(271,84122438541352),(272,1067454278367510568),(273,8458299659202765941071749430304821),(275,1116994424628510773),(276,824257148368265256),(277,139100905775156),(278,3320765255824190119982),(279,1035927981531652233),(280,841868443768254523571012345908),(282,8818399452329718177942),(286,103915527053364),(290,828753601908244520),(298,9445872477611964604468),(299,933444572132122415384278564896),(302,11363464595622852960301),(304,8523395679932774555780),(305,114852638899400974207983641),(309,139100905914420),(310,1387177408398270484),(313,1531277205459083284),(316,138551150108828),(326,314470320990746151607964385324),(328,12819341489),(329,9408965499557256765615),(333,67103352950413652806238343),(335,1022420481855488052),(337,1022418281489924148),(340,562982392705581078),(347,1040435979809603719),(354,1013428127484280985),(362,5030572426814613989120105539313717),(363,1153058408234164276),(369,990910129816936500),(370,136903493099572),(375,1031424930250530868),(376,11807051237435713691696),(380,1139537163924217958),(386,255044967753962742426009722905),(388,1040450275608486041),(390,1148513574035103796),(392,83568588398613),(394,4686035995257209282592),(400,1031427681042202664),(402,1139527816062410804),(407,1031441425005322292),(408,5756068781163868618805),(410,136903627317300),(411,69219010019235597269631028),(412,8449626716382547722292),(413,76473007717344430653481012),(414,5172586446448372684998147017162884),(415,86321663098932),(416,299612320325443395514253123604),(418,8449568153646620778548),(419,76171071383292465822990389),(420,126941712344346214680379418),(421,76472859846120726573711412),(423,1130504672546816052),(424,950360687451996212),(428,959370085729984564),(429,140202833862860),(443,37782510923150869070585881),(444,37478951172067865758367772),(445,8449491592452016078900),(446,1013427026496037017),(447,153933305790481),(448,8322211925),(450,15384998935372755279892),(453,828752501658509364),(454,123622995615113317506555912),(456,2039849),(461,1153061709319864477),(462,1148544913941913775),(463,69218825439202669124296756),(466,93090977724882706120196102),(471,15385147560757058314260),(476,15237506057474526461990),(481,1261054628464893969),(486,136903493353625),(489,136904298946775),(490,47834460495901),(492,4685720721840937345044),(493,12618036870511105556559),(494,3800421137435417001991),(495,6896712539471997919559463507009556),(497,999917328870793351),(504,15385147562959034818613),(505,631425893781122042577962041500),(506,14631403599),(507,17046167607),(508,5755956176875237818388),(510,1531270608053239817),(514,224306412503116),(516,28412966809694823700963348),(517,51509653795967158870557896596041039911),(519,13909417057456000262197),(520,4686036011202946457653),(521,37480131907821365780660252),(523,7896161326732369723446),(524,1639370194458026028),(527,123709488275639),(530,27808430027330176501858324),(532,25388807397082652425232390),(534,51510039216220198906672293369675448341),(536,1540284404982276118),(538,1022576860456615285018384236606),(541,115465402853049207104331808),(547,1121517267924459716),(569,122414069556793613960232966),(578,534855084593248318369779728436),(595,1585320400853245984),(630,29319845686869884097708052),(632,544953148775776264),(635,69823915677937673894011027),(638,4686035974915774218269),(646,1139547610023649437),(651,1585320400316006429),(656,67299104185161602566683815973759426581),(661,15090697706923012390937),(670,7969961814928219381896),(674,9445872513899338244253),(677,1135030266232430748),(697,136903896260761),(698,1135023664531251253),(712,1031444175731146949),(743,26296424243129542303227924),(754,1148554809278374045),(765,125909249695949),(771,9335043388883103547537),(777,8191322743263783526545),(789,9408852906269715611783),(802,1153058408100200601),(804,1265541735216627734),(810,1720444884026351671),(826,117110270566547),(839,124830114095222515898785879),(841,13909417057456000319541),(844,119696643221686665118744605),(845,136901614051380),(851,1153061709319626942),(864,85772108210197),(865,216055242866692),(866,218254266122244),(869,222652312633348),(871,1040455773166428295),(872,1148554806459515033),(875,3547445),(882,10330559509787811454981),(886,153387912511564),(889,3449113),(891,3514649),(892,3547417),(893,3186971),(908,3252519),(910,828759099466383400),(913,217707194990636),(914,31133049971380634846961686),(919,121332028120386471392262094857),(928,139104932528254),(931,3547447),(935,76171514091669672203919413),(940,3547457),(942,544988887534764064),(947,125359358795872),(948,217709342736460),(950,123709488152729),(952,1842020078028251140),(954,26297272838396777641328665),(955,4612100396326377136148),(957,1787975784867209222),(964,1040432681274695830),(965,63144577348983256523580516646682796082),(966,138548934582325),(968,37480131907821365579317276),(971,1837521980321570894),(979,1867879),(980,4686035996358532849689),(981,140204444491991),(984,8523413694331284504783),(993,136901546721404),(1001,2629913),(1049,1148519072331514009),(1055,26296350433634148407255060),(1060,232759023736076107084845989908),(1068,633901773896604304574244364498),(1069,1022421581367271574),(1073,136903627563161),(1074,119860794851527),(1093,11807303344999421444116),(1105,15436906617),(1107,10330559516384881221654),(1119,9372080965826292457557),(1120,1540287703718486098),(1123,68010194893611054185111712),(1125,12987070831176964505625),(1134,28412966809682178847457288),(1136,11363577188362450542617),(1137,9408812373322977894598),(1138,3383639),(1139,3383607),(1140,2547993),(1141,18740379584583234373206036),(1143,3416445),(1146,193520556802065),(1147,38388006895683748143300637),(1149,15237402456538739040278),(1154,11843381705806361255968),(1155,117108525670534),(1158,1396149973036736534),(1164,3383679),(1166,10268893316),(1168,1387154318519672857),(1173,11437553349376742924335),(1175,10330320810210863775751),(1179,1148557009912299708),(1182,1724931989905735712),(1184,140204713124056),(1187,1148519072331514006),(1188,1148519072331612310),(1189,3416405),(1190,1153060608063275196),(1191,29319919527919614859722784),(1192,3514721),(1193,194067963543584),(1194,1445708813008764960),(1196,1121520016703504534),(1197,1842001386330562566),(1199,13023815693936053395461),(1200,1148544913740849359),(1203,2629943),(1211,3320765255823988736044),(1218,84629271732816998652125189),(1220,4685936918815998140457),(1223,1540287703248216083),(1228,3416373),(1229,29319919505397767626555414),(1235,1441184868859060241),(1236,3514709),(1237,140204713124024),(1243,1720444883154198590),(1245,9335052421375286984858),(1246,139103053660317),(1247,15384967400829514850324),(1249,11806488217657130016797),(1250,8043753310768959438996),(1251,10330415389651463372805),(1252,3800421121490753363990),(1254,563016477566214180),(1256,100615582834820),(1258,26296424243129542303285273),(1260,1391642524783001622),(1263,8486186877130551762965),(1265,1391681012522254396),(1266,117108257235078),(1268,136903627808952),(1270,1531274456545263635),(1275,1396185707164614694),(1277,86321931657350),(1281,126457864577158),(1282,9298190461722317652132),(1286,127008962560166),(1289,8523409190731657134287),(1290,3449175),(1294,26297272838395678129823769),(1295,3320765255821304053764),(1296,1711498158918287452),(1298,972895730300821651),(1305,693273625967052098186632232985),(1307,37783433305410893599178784),(1310,100615448477828),(1315,139102919516317),(1317,1441221703438303264),(1319,1860056471401062438),(1320,10330424401798990340103),(1321,1396149973036736550),(1322,139100905914525),(1324,1261030437329993745),(1325,1824004580007124998),(1328,9408857406568660320428),(1329,38387490413869084560539692),(1331,1261029338288168967),(1338,1711437685778645084),(1339,1396185707164639270),(1343,9408960997608910422173),(1344,37782916796576829731733536),(1351,563000536660877337),(1352,4464548961734501834777),(1355,2287666510258040471572),(1358,140754200223957),(1360,14362140743),(1362,69218862224589580804358277),(1369,175933739204640),(1371,38388006895682650913603616),(1373,120411020517526),(1375,1531279404817883218),(1380,193520556818449),(1387,7010591510958058078358),(1388,125356540370998),(1399,1031448573710205077),(1401,1153058408234655928),(1402,563003285439946777),(1407,141303955308668),(1415,76473782494107423305220253),(1416,3800277004653611393031),(1417,29319845686869884097691656),(1419,1139536614974136484),(1420,136904298897592),(1423,153933305774097),(1426,4685968442362444513312),(1428,1148555359906676919),(1429,9664077865),(1432,139103053717710),(1433,15385147558008749203476),(1435,999917878962200726),(1436,436896997912608790),(1440,1711437685778513980),(1443,4686036011202611175479),(1446,66524614623264),(1451,1013430327178879126),(1452,14020966716627682312237),(1454,1720444882952609847),(1461,1270064574820999191),(1463,3173083187703512612868),(1465,38388006895683750760792096),(1466,4685909893919564873760),(1468,1396149973036507155),(1470,12987079838376621940768),(1471,1153061709319692478),(1472,8449613206687674122437),(1473,1441220603255398417),(1478,14094708658021262041135),(1479,421966752096624259329823143097241952206852),(1482,1261038133911388167),(1484,1121520014555553928),(1486,136904298405940),(1489,544953148775759880),(1491,126454307168284),(1494,8449599695888791535749),(1495,1441221708136013856),(1497,968378385771675814),(1498,14093884496543492988990),(1499,623989487689483388551901184148),(1500,222105241526313),(1502,4686022485557973057568),(1505,2287666498711490576404),(1508,9335115471767049961629),(1510,15436669071),(1512,8412688192243149996164),(1514,218254735982601),(1515,1824027674583752780),(1516,1783495277937418316),(1517,1121517267924459668),(1518,572025880273715260),(1527,4685743240939995267094),(1535,8523368657784918974599),(1539,1396172513025081391),(1540,125354795540508),(1547,1585336894333091919),(1552,1121518367771648213),(1553,1121497472553697376),(1560,65289927187891973176492167),(1564,129757876101284),(1568,100615448576132),(1577,14020966716625668907040),(1579,16979533911),(1580,14228693133),(1582,544969643463712790),(1583,1126026915805282482),(1584,1387141674270367764),(1585,990910679573217413),(1589,1261061223655587860),(1594,4685743240939995267092),(1600,855785096552194183),(1604,8486515701484524347494),(1605,972895731106570390),(1607,9298122900028573261874),(1613,140204444491992),(1615,1720444884832075831),(1617,8191327264457945718919),(1618,1121518367436087431),(1621,1040453574143393927),(1631,1139528917520195737),(1633,1441185969645789209),(1638,16913375373),(1642,1441221703773904944),(1647,11437553330685045284889),(1648,138554371571901),(1650,139104932864216),(1653,38387453493361538668937248),(1657,1441256890629062685),(1659,136903694672025),(1665,126457663250599),(1668,7969880750134456926341),(1669,136903493345433),(1671,1837521980522930254),(1675,11806479210458009477145),(1683,1842018980395655174),(1684,15385147560759206117436),(1686,1884281),(1687,1040455223477985427),(1689,1139532205316579349),(1692,15385147558008279416877),(1697,544953148775776276),(1702,619042261483807790925434208406),(1704,140204444491960),(1718,139104932864213),(1725,1139534415213011092),(1730,1540287703248683030),(1732,1867897),(1738,9335178530961348853917),(1740,38386900045993434027507756),(1741,123709689569425),(1744,1585320401457225760),(1745,1711437685778513973),(1746,136903760969752),(1747,30829305680793252013326340),(1753,999917878961954963),(1762,1040455773166289031),(1764,1783478785128718412),(1765,1648378493358686257),(1768,9408965508355497320620),(1769,3320796782121629925382),(1771,11437373172956055117849),(1772,117661570228361),(1779,103367843486942513972305945),(1784,7896134314484615553175),(1791,67103352950426848959185046),(1792,855785096552431769),(1794,224854221955118),(1795,15237582618667923464254),(1796,38388006922700398239588400),(1798,1441205211233648665),(1800,1711437685778645052),(1809,14093884496543895789647),(1810,15385039467769401614361),(1816,175934678728736),(1817,222109872152620),(1821,1585335794821341216),(1824,12545173132139743846429),(1830,115465033918169381509677135),(1834,208915598770235),(1846,17114325164),(1847,6715299436706505596949),(1857,77380661330763831890411670),(1860,88520953921552),(1869,12819292332),(1880,93702598165064096694992915),(1890,6247705145133938837241673724141572),(1893,8302007711856162185364),(1896,76170776127303093832450181),(1904,1884201),(1916,1873531533537984534),(1952,1144041314113142950),(1966,126459138834473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2637238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3ac21680930dc1 0x6431e87d70e8e 0xe09181e90006 0x21e38c8eb10d89) (w 0x2ec4e6800304d9 0x11402681928007 0x5742d48a0d022a 0x1362158ce0808b)) (q (w 0x94c1d482351ba1 0x62f780008117 0x19ba049c0d313d9 0x14444778d290832) (w 0x2ee22a80be8133 0x1063658a5b0081 0x41433f81f70909 0x1cba05fc4cd05c6))) (q (q (w 0x5d455240eb80c6 0x30c4dd81428247 0x16a432b8b3118be 0x16dc13881908187) (w 0x317c168825902de 0x185c3518227001a 0x131c2ea84cd07ce 0x294c08982090982)) (q (w 0x18ec3eb8747121a 0x16a4000818708ea 0x1af410d863d071e 0x36242d489610186) (w 0x34b423a863b10e2 0x13dc00640c38002 0x362400a8187081a 0x30c264862b1426)))) (q (q (q (w 0x46968475094a 0xf9c167800c802b 0x57409f84c7063e 0x1a8c1678d4c8187) (w 0x30c36785d5001a 0x36240c385a9027e 0x34b423a801502ba 0x4ec6e240158002)) (q (w 0x317c0d0800d0187 0x25842dc85910cba 0x36240c381990b52 0x423a8d2d002a) (w 0x3200ac57b0bde 0x4e40b1412981f6 0x3540ee413b81fa 0x3ec09d40d5975e))) (q (q (w 0xc64167821f001a 0x1b0a059c0fd0166 0x4bc374848d0036 0x24c15e803d024a) (w 0x4ec0bb89fa8037 0x282049c0fd0326 0x1bc10f89fb08fa 0x21c40598093074e)) (q (w 0x207c00a81d10266 0x28610e8bc88127 0x29c5b7846f07f9 0x1f3c01b86d71296) (w 0x18f46a18ba30fae 0x24c06f84a5039a 0x20ac0a3880c806f 0x252c7208c09174e))))) (q (q (q (q (w 0x18f43eb87cf0dae 0x7340d788368127 0x22e201bc0370126 0x25340134093802a) (w 0x18ec35d8d2d116e 0x9941ae835f002a 0x4bc0ce850118c2 0x23453b803d0036)) (q (w 0x16042528093072e 0x252c3eb86d70e8e 0x6e01b863d0f9e 0x10438985e91d89) (w 0x73463589850232 0x1b5c37c801b01be 0x220401b863d0fae 0x25dc30183f48037))) (q (q (w 0x96452a825b0d0e 0xc7431882cd0216 0xe3c1c983990632 0x14f201bc145148e) (w 0x74403b84d3018a 0x2362bd808e80ef 0x23e29588e9180d 0x3a459284570205)) (q (w 0x29e1cb855719d6 0x2ce3ac86d71115 0xe5c1da8967025d 0x1fcc14180aa81f7) (w 0x155c3088695164a 0x183467540ab872e 0x24ba092c55708aa 0xb043aa81270de6)))) (q (q (q (w 0x49e54b83b51786 0x49a030c0fb00c1 0x22e207dc1250dda 0x23c40f408d811a) (w 0x29c0d38d0f12ee 0x143c28188ad14c6 0x1841b3835f0012 0x140425282bd011a)) (q (w 0x19c4050406190e2 0x38141408b0f0c5a 0x140409280fb1a1e 0xdc17b850f0a06) (w 0xc4440f85df114a 0x140c28088ad1172 0x26ac32184a50a1e 0x2403080dd10c6))) (q (q (w 0x1dc4034037916a 0xdc0e781cd103e 0x38144a94037916a 0x115405587950b16) (w 0xe5c3c885250aae 0xd9c1af810280c3 0x25441da83b71592 0x26dc3f987f10eb2)) (q (w 0x170c52740778aa2 0x7346d08ceb0f36 0x151442c408d872e 0x22e457f865700a2) (w 0x132c61084750cca 0x104c046806080a3 0xe5c0e6812500ee 0x14443882bd01d2)))))) (q (q (q (q (q (w 0x5fc33288ad103e 0x30842a68cbf0012 0x22044f480dd0a02 0x20da01bc037116a) (w 0x14601b88810a26 0x186198810f0201 0x18403bc0c50799 0x11d42658bdb18c6)) (q (w 0xdc45a800900a2 0x1ae454e40378a02 0x140461085810af6 0x236288888080a3) (w 0x22dc01b88b500a2 0x3a6c56b4037806e 0x23e2bc8b8080a3 0x286269832b0269))) (q (q (w 0x22d40048ee1006d 0x29e2f088a4806f 0x182050c1390141 0x11d42658bdb18c6) (w 0x23c44b40618012 0x226a047c8990bc2 0x14044408c210ad2 0xe1c04140ab806e)) (q (w 0x3a601b889a8107 0x1f4c4d340fb8a1a 0xf040f6410194b2 0x43e21a87328207) (w 0x131431985fb10c9 0x16740a2895916ae 0x1fea093c569099e 0x4064098e6f0202)))) (q (q (q (w 0x40470489df18e9 0x49c1e98d9b1656 0x133c2ce836b0012 0x22e40048f5d0ad2) (w 0x133c53f81d50bda 0x2ac07d88b70a02 0x31d4438410181d2 0x366c14d8b2b0192)) (q (w 0x15cc2ce88c707da 0xdac00485690eda 0x14040ef80a1099e 0x133c53f88b88143) (w 0x140408080a1024f 0x28607480fb116e 0x37fc26288c71a05 0x15a400480dd028a))) (q (q (w 0x43c4704101899e 0xdac40f8871072e 0x49c0ea8101094a 0x5b409b81288203) (w 0x314096821f02d6 0x133c050810103be 0x22dc284851b01d2 0xdc28080ab01f6)) (q (w 0x2ae03088808143 0xc7410e810b00a1 0x147441b405190b6 0x133c67288b681d3) (w 0x140405580e91136 0x23a055c0a1006e 0x308422380770012 0x1644053408f90f6))))) (q (q (q (q (w 0x308422385650abe 0x23c00488ad1102 0x164c10f8c30814f 0x2f6c32280f313ca) (w 0x31426988811842 0x3392047c08f014e 0x3a445b40a789a6 0x2ac047889b014e)) (q (w 0x22d401b85010142 0x2f3450180a2806f 0x23604688b6811f 0x32050c8bf110d) (w 0x16a43678907175a 0x32ac0c3800c8147 0x24f471140a788ea 0x278c63040ab88aa))) (q (q (w 0x257c4a580b481d3 0x116411640b58f3a 0x292c2c68c170506 0x1e9453b89b7076a) (w 0x1be447389190eae 0xe5c0e686ef0dee 0x162407b858c81f7 0x1be447787570f4a)) (q (w 0x229a07bc6f10dee 0x37c1c280050de2 0x15a430940058386 0x2aec59880a48203) (w 0x87a052c4751916 0x5d42dc40f381e6 0x36cc00686331a12 0x4e42b28ca31916)))) (q (q (q (w 0x87a087c0fd09a2 0x3be0b5816701de 0x29dc092812f0151 0xda400240a9872e) (w 0x226c440881f106e 0x19c45a40059172 0x3740a2805080cf 0x16405a41279d36)) (q (w 0x1be44a580a902ae 0x16343d2879d0e8e 0x1012054c1cd09da 0xe5c07d852b16ea) (w 0x49c43840b5839a 0x2a422c8455016a 0x72c45288070106 0x207c45683110bbe))) (q (q (w 0x2401b84a500ce 0x22d4267889b116a 0xdc25280051172 0x1645a84cf0996) (w 0x19e002874f1169 0x21ec07dca8f113d 0x132c01b80671032 0xe4400288b5099e)) (q (w 0x17fc3d34005916a 0x15ec73683f30736 0x2445686af16fe 0x1445a84cf0996) (w 0x19e45a84cb0aea 0x39b41f985ff0735 0x1d9c3578b7f0af6 0x133c26580091132))))))) (q (q (q (q (q (q (w 0x19c40c887b01f6 0x22d426784cb006e 0x244564005800a 0x21c41cb88ea80cf) (w 0x191c05280dd0226 0x2960e688b50f4e 0x2940648d3317b5 0x37443840a5916a)) (q (w 0x115405a80fb8c8e 0x220406f80a908b2 0x19c25288b9014a 0x19e01b88b5000a) (w 0x73406e831510e1 0x15d445b8af306d6 0xdc03386b91172 0x19e40f8581116a))) (q (q (w 0x19c00289411169 0x152c0848188814b 0x3084652807d001a 0x16042ba857b0062) (w 0x44c06085888063 0x2a659981510f3a 0xdfc40381d3011d 0x1c4718c8b0226)) (q (w 0x2edc4e280250056 0x2a4064849f17a2 0x11d40e6836b01ee 0x29445b80310aea) (w 0x19c0cd8581006e 0x207c45a8009000a 0x9645a80091dc2 0x1445a8ce51135)))) (q (q (q (w 0x52c77c402b804a 0x6b41cb80e90446 0xc61b582bd0c9a 0x22e4018841f10e1) (w 0x11d445b881f1136 0x152c2bd807c8063 0x326c45a813d00c2 0x14012802b0062)) (q (w 0x2202002c8b5006e 0x22dc01b881f151e 0x22d2002c0050056 0x322a002c005034e) (w 0x12012c00d026e 0x270a002c8b50722 0x8bc38e402b86d2 0x12c6e440318322))) (q (q (w 0x256c42440378b06 0x12e04d8b39080a 0x5e2030c19502a1 0x37242028bd512b6) (w 0xf5c0e681530aa6 0x1f62d4820480cf 0x266447289211181 0x381a047c6f10dde)) (q (w 0x1e943cd80b31c66 0x55c2398bd50d32 0x35c0e68555011e 0x23e4e481170236) (w 0x256c02f8195138d 0x1454202804b0ee2 0x155455b80ab0136 0x17e1b581cd0c9a))))) (q (q (q (q (w 0x5c2030c1cd00c1 0x266447780cd00f2 0x19439f85cf050e 0x47466f839717de) (w 0x196326836b057a 0x389417082670205 0x26644778095137e 0x87c0b140a586d6)) (q (w 0x71c4aa802a8153 0x3843298a1e8157 0xf645de890508b2 0x71c1b4802b0156) (w 0x48408f83970aaa 0x3f403940ab831a 0xc6c114819280e7 0x2a2059c0fd02ba))) (q (q (w 0x3f409881d10cea 0x150c30340a981fe 0x6ec0638e6c816b 0x1ae0eb809100d6) (w 0x71c28c815f129d 0x3b2c07980208123 0x8626b80fd03b2 0x2722060c1c509f9)) (q (w 0x23dc45c40e1823a 0x223c2aa88b7106e 0x342c43840e9800a 0x22e2055c8810156) (w 0x23c40f40e981d2 0x144478009115a 0x226c45c8837116a 0x15c05588b4811f)))) (q (q (q (w 0x20dc45c8005111e 0x226c41b81c701d2 0x384438408f811e 0x24456881f0157) (w 0x38600288b5111e 0xeac05786a71661 0x1abc00480e11102 0x22d44478057011e)) (q (w 0x1902057c837000a 0x15c04786af1b4a 0x1444780af0292 0x144474057916a) (w 0xddc03b881e815f 0xaf445b8c8f1dc2 0x2402b80af000a 0x19a03bc871116a))) (q (q (w 0x45c08d879d0a2e 0x2a844e48091075e 0x22d400488ad000a 0x22dc40f81c301ae) (w 0x5f206bc057015e 0xb3416786ad0116 0x1b441d581310c62 0x22dc55080910a9a)) (q (w 0x2bc06b832b115a 0x23c004800500ee 0x226c41b8057116a 0x22b4055888e80af) (w 0x1de45a8009000a 0x3741ea8b191101 0x1403b888f1dc2 0x1de02b88b50012)))))) (q (q (q (q (q (w 0x22d2045c2bb152d 0x35b4440408f8722 0x2ae45a88b70702 0x2be61180c10351) (w 0x323c0578ee10189 0x136c0048581057a 0x207c0558665116a 0x15c0028077111e)) (q (w 0xe3c045831a815f 0x27940e28c810086 0x61476588070192 0x136c1b48b990262) (w 0x6cc44040438656 0x2ac05788710086 0x1403b888f103e 0x2762021c057116a))) (q (q (w 0xaf41078c61023a 0x10e021883680af 0xe60e8803901dd 0x27541c780490f4d) (w 0x5ec45c893706ba 0x73445b8009115a 0x23741ff899a8093 0x3743e181cd0aaa)) (q (w 0x22dc2a1804910e2 0x2c3a03bc3811102 0xe9c0b78b170c5a 0x1e9c06e80511d36) (w 0x22b455080770226 0x150c02488710012 0x22dc02183811102 0x22d4002888f1136)))) (q (q (q (w 0x31401c4049811e 0x21c2028c0ff0073 0x2bfc0288cf71312 0x12440f8da50c82) (w 0x24456889b1102 0x22d444783810086 0x35b445b4049800a 0xe0444088b50092)) (q (w 0x3b42024c005111e 0x4240ba83cb002e 0x14662081fa802f 0x216c029811311b9) (w 0x5d41e585b91da2 0x256c3cb407781ba 0x10245888b391336 0x1c8a045c2bd023a))) (q (q (w 0x33436280670372 0x2c4418282a901b6 0xdac15e811d107e 0x140400b40ab839a) (w 0x177c0aa88a501ee 0x73400488ad0cca 0x2a042f988a4802f 0x201c28a84590246)) (q (w 0x14c02c806300ce 0x22b403080cd002e 0x5e0e6836b0012 0x1e6c30586210771) (w 0x116471d8b29146e 0x19c10486310a2a 0x45c08d89471292 0x19d402880170226))))) (q (q (q (q (w 0x1534055887101ba 0x54c02f88b906d6 0x10c0248aa1039a 0x223c45a8009115a) (w 0x1dc3d34017800a 0x44c1d581fb0212 0x1454438804b01ba 0x22e400b81a30116)) (q (w 0xdac0e6815300be 0x12433280431542 0x223c45a8009115a 0x5e047889b000a) (w 0x3fc2408da50071 0x5c45a8043103e 0x5e45a80091dc2 0x19201cc0c506f9))) (q (q (w 0x1ea401f85590392 0x179445c403f823a 0xe440f817f007e 0x1444784d501f6) (w 0x12445a8043002e 0x5e45a80091dc2 0x7ec0a08a3d03f5 0x1a422c84008073)) (q (w 0x23d42a78dc91ba6 0x1e043ce88c107b6 0x1b0c36d846b0ebe 0xfc469c8098807f) (w 0x349c3bd87b9007e 0xdac23582bd07ba 0xfe07380d315ea 0x44c4038e890405)))) (q (q (q (w 0x1e043ce8d8511ea 0x27440fc404b88d6 0x22942de817502de 0x441dd85f1157e) (w 0x12c4a588ef1a52 0x62c064803f10e2 0x5fc550807b1172 0x23400488ad0086)) (q (w 0x14447888108d6 0x15d445a80c506d6 0x5c02486651136 0xeac7414011811e) (w 0x136c0d2403f8ade 0x374c5ea84008097 0x393404e811b0ed2 0x1fb41e1898f1b0a))) (q (q (w 0x294378875f0f02 0x146c326846b1542 0x223c06f87770a12 0x220400488ad06d6) (w 0x22d40248005002e 0x22d400488ad0bce 0x28740df887080a3 0xdac00488ad1542)) (q (w 0x1444780171102 0x14445c86b30092 0xfa02fc011116a 0x21c4392811303aa) (w 0x22e4359805f00ae 0x10c06f836b00a2 0x5c44080110092 0x223c45a8009115a)))))))) (q (q (q (q (q (q (q (w 0x12c40f4005800a 0x4445a80050722 0x1d641fb83b4800b 0x46002863d0fae) (w 0x29dc5258b8d0815 0x1f5c3a38759072e 0x1431e87cd1232 0xd9c1af88b9039a)) (q (w 0x207c44d81cd0022 0x28a008c0050bc6 0x2ecc4de801b059e 0x112445b8837111e) (w 0x6bc7a0868f053a 0x16a403e820b04c6 0x34b46c4887102ba 0x1f3c3e688ef039a))) (q (q (w 0x22e400280110c7a 0x12008c81f1136 0x17bc00840178bde 0x7345334011800a) (w 0x36c06682891b4e 0xd0408e8dd70602 0x26a01fc005057a 0x6f4066811b006e)) (q (w 0xa140388257029e 0xdac68b81b1003a 0x1a2c71d815b05e2 0x1f5c36b86f90eb2) (w 0x1f544a887cf11de 0x4400a888f0c7a 0xfc0e68005116e 0x18f43eb87470df2)))) (q (q (q (w 0x4400a888f0046 0xbe44584011800a 0x20ec01d882e803b 0x142f780108047) (w 0x207c44d80050bc6 0x298406381ea8023 0x3764005833d08ee 0x82c08a839d0c2a)) (q (w 0x5742d4818700fa 0xde0f880048017 0x2e541b3835f004d 0x1d1c15e89f718c2) (w 0x18f43eb86d70df2 0x21c201fc5a9000a 0xfe041803f0202 0x1f3c712841f1101))) (q (q (w 0x2202021c0050c7a 0x12606480df1af6 0x2c7c403803f1b11 0x22dc01b88370092) (w 0x1f5c37c88ad0022 0x1400a88b90c7a 0x229400f8880807f 0x103c4388043083e)) (q (w 0x18f4008803f06d6 0x5c00280151172 0xfe61c8d88803f 0x25417085f103c2) (w 0x1f3c3eb86d7115a 0x315c45b836b0c7a 0xd1c01f4043800a 0x22b44e681e103aa))))) (q (q (q (q (w 0x20dc29b8c57116e 0x10c0648881006e 0x7c447800501ca 0xadc1f5403f8022) (w 0x229415d80850416 0x6dc2fa8079100e 0xe3c20e85211c66 0x1a4c5ee8e110d6e)) (q (w 0x160431d868b0c9a 0x1f5c36b8759115a 0x1f3447287cf11de 0x315c45b836b0c7a) (w 0x220401b88370a6e 0xde002888f01ca 0x7245c183a500a9 0x2c08a8807006a))) (q (q (w 0x1be43ac88a50b52 0xdac31e87d70dae 0x144478c57116e 0x17a4002400b82ba) (w 0x21c401b88b90016 0x10c06d80cd007e 0x440728881115a 0x17bc002801f111e)) (q (w 0x207c00285e3000a 0x15a469780a68017 0x2f5434c40118992 0xd60238874803f) (w 0xde1b3825d19a9 0xfe1cb840b14ed 0x219a021c093111d 0x368a023c87d0416)))) (q (q (q (w 0x362400240498a22 0x1466f880b28097 0x1f410581470892 0x43c16240558016) (w 0x12c02a8899111a 0x1202ac00b01fa 0x182c32a40578822 0xf410480270baa)) (q (w 0x1b5c48c803714ee 0x1f5c3e687590e8e 0x10c438863d072e 0x223c00280150b52) (w 0x56456804b00aa 0x3802013c1310165 0x21a41c780fd02ba 0x2234005840f0d26))) (q (q (w 0x18646f8878880ab 0x57403e820b1e82 0x3f4022405f81fa 0x17e2d4805e808b) (w 0x17c4388057116d 0x12c002803b094a 0x15e345800b002a 0x21c4022c04500bd)) (q (w 0x2c00a84a50096 0xb5405e846680bf 0x76448e85010b3a 0xf14064866f06b6) (w 0x30e42dc826d0be2 0x1f3c0f086d711de 0xdac31e89cd0fae 0x16a431d88b9116e)))))) (q (q (q (q (q (w 0x1426b81870076 0x17c00584a5008a 0x5444d804b00ae 0x1124028800a80af) (w 0x16ac20b804700fa 0x1a4c45b4047800a 0x221c1cb863d03ca 0x12c02b80470002)) (q (w 0x129444d800501ca 0x846444047802a 0x5425280471136 0x228a010c00b000a) (w 0x2e3a025c005008e 0x140432881c518a6 0xb424e8223106a 0x87c40280ad08f2))) (q (q (w 0x76448e816505aa 0x1e2c00c80c90796 0xaf44e680b904da 0x1b5c477802110de) (w 0x1f5c3e787590e8e 0xdac02585ab0c7a 0x322426b801d0c76 0x226c2528005008e)) (q (w 0x21a200ac00b002a 0x5a200cc00b004e 0x2b6407e813902e6 0x133423a8bff13ca) (w 0x76002800b0032 0x344f284f71389 0x133423a87b117fe 0x740c385a90032)))) (q (q (q (w 0x11400540198016 0x7600c84a510e2 0x20f2010c00515b2 0x20cc18e878d19e6) (w 0x1d6401d81310152 0x3f4002863d0fae 0x54010815d0016 0x2b62010c0190b7e)) (q (w 0x74010855500e6 0x5431e87cd0016 0x6600280190b7e 0x1d1c00581490005) (w 0x5431e87d70dae 0x16fc01d88b7000a 0xe00c80050902 0xe00180430009))) (q (q (w 0x52416d842905b9 0x3fc05a401d8016 0x2c00280230ffe 0x8e2668b368043) (w 0x153401180211125 0xa2c1db8695039e 0xd7c01f82810506 0xdc4fb803d003a)) (q (w 0x1d1c36b89190056 0x1f5c3e681130eb2 0x54005863d18ba 0x1415e84810b7e) (w 0x6ac0018019072e 0xc1cb80050b7e 0xc1cb80ed0032 0x6400285bf002a))))) (q (q (q (q (w 0x60c55f80b08007 0x2d1c44380a108d6 0x252c17b80010b02 0x1994002863d0f9e) (w 0x6402a88948033 0x16fc00a863d0002 0x1200cc0050006 0x6445b888f18ae)) (q (w 0x16fc00a80030036 0x445c4019800a 0x124433401d800a 0x1f3c3e688ef00e6) (w 0x155400180190016 0x1431e85bf002a 0x18f2010c003003a 0x74002802100aa))) (q (q (w 0xd200ec5bf0006 0x64005801d004e 0x54001801b000a 0x1469680050b7e) (w 0x146c284805c8007 0xe00b8002800b 0x133408281ef0049 0x2e00181f308ea)) (q (w 0x22dc1718b310bde 0x289400640158006 0x2fa00bcbff07c2 0x6600182d70d36) (w 0x5c45785e70015 0x11d41718b3103e6 0x540018019099a 0xec447400b916e)))) (q (q (q (w 0x2e0058015916e 0x22d400bc00305c9 0x19e462f400b8016 0x6600181a106b2) (w 0x30e400c80c30671 0x11d40cc8d2d0b52 0x17bc00a88b70006 0xc0078646802b)) (q (w 0x22d400dc4cb0033 0x5445a401d802a 0x7600e8391002b 0x85a005c00b103d) (w 0xc8410a826b052a 0xc0078199041a 0x23743cd801e8043 0x21c46f3811d11ca))) (q (q (w 0x15540e180cb07ae 0x8444d8837115a 0x240078325065e 0x35b400e888f0016) (w 0xe4400188b7002a 0x3c3a0400b802a 0x22dc00580030bce 0x3c321400b802a)) (q (w 0x2c456401d8006 0x16da005c0150012 0x1342dc4015853e 0x66400586651872) (w 0x7fc696801f8006 0x63c08281990546 0x22d42f788b50006 0x3e40f34021903e))))))) (q (q (q (q (q (q (w 0x35470640238342 0xe5c0e68b59176a 0x1f3c47787d70eb2 0x193431e87cd1232) (w 0x10c010889b0016 0x1640438768804b 0x38ec0ad84f10026 0x1be43a385e3039a)) (q (w 0x10c43ea89510fae 0x47431e87cd11ca 0x226c01080250016 0x96036800c8027) (w 0x4c44780111a59 0xd6413880248023 0x67c2158ccd0c12 0x16a461c8187003e))) (q (q (w 0x201c2f181db115a 0x4740cc866506fe 0x2c31e87d70df2 0x4c01080110006) (w 0xc0114011916a 0x22d42f780108027 0x320200fc8710023 0x41c0c882450522)) (q (w 0x34010c00302ee 0x41c1908013068a 0xc009c20d0332 0x7e00f85ef0047) (w 0x7c008801310e5 0x2dc45785e70006 0xc00f801110e6 0x441c8801a8023)))) (q (q (q (w 0x16dc1e28ce08027 0x7e00c80108037 0x19941bd82a30035 0x223a00dc0030016) (w 0x5c40f40138026 0x53400d40258022 0x3c0cc8017012e 0x2aca00bc0030022)) (q (w 0x9e437b80310eae 0x6c064814d02a2 0x240058665023a 0x5c012835d0026) (w 0x7c0cc833709aa 0x21c40018011001e 0x461c880108017 0x44011400b8016))) (q (q (w 0x8c453a400b8016 0x3403a81f48023 0xc0c7881e8027 0x9ac0f18258802f) (w 0x1c741228255021a 0x9aa00dc00300de 0x1d407a82450256 0xe2c00d800d0026)) (q (w 0x5c0cc88b70006 0x6e00185810d76 0x4600180111681 0x1fc00fcd2d1169) (w 0x6c001800b0cca 0x445a4017802e 0x17bc40f800b002e 0x88400a4017916a))))) (q (q (q (q (w 0xc0cc871d04de 0x83c21d8dca802b 0x2ee410383430caa 0x7341cb8a4b076a) (w 0x2c440401b8f82 0xe3402d82ac8047 0x2f5c68786c50e62 0xd0c5ae843b17b2)) (q (w 0x97c288850f06f2 0x1cc415640258006 0x155c1ef809f14b6 0x464012875d0b1a) (w 0x2de4548892b04be 0x292c5be8197076a 0x1d1c3ac81cd072e 0x1f3c4a587d70df2))) (q (q (w 0x1f544a887cd1232 0x8c00088b90c7a 0x6c45c40258016 0x9452886e50082) (w 0x1d1c37c891912a2 0x1f5c3e687d50eb2 0x2c00080230c7a 0x600b8871039a)) (q (w 0x60200bcb7d1465 0xc4a588ef1442 0x77422d828c8037 0x292c4658c9f171a) (w 0x1d4c39f879d0fda 0x2dcc5ba85570036 0xe5c1ae836306de 0x19340cc81cd062a)))) (q (q (q (w 0x445a401b8006 0x54421286488003 0x220419a80e2804b 0x4001800b103e) (w 0x1ac2a68090804f 0xa3c06882b5106e 0x247438e8015048a 0x190c003806f0d72)) (q (w 0xe2c4478aa10026 0x19942c08199034e 0x22b440f869b004e 0x179c00180010012) (w 0x1e0008009115a 0x4e1ae839f03fd 0x1bcc4a884a7002d 0x5e0e687550eae))) (q (q (w 0x49400b80130769 0x3c00e8aff072e 0xc0e6800b0332 0x220400488ad1dc2) (w 0x2ec37840138016 0xa4a00bc1571626 0x7fc1a7823d0522 0x14c00b80c90d82)) (q (w 0x8241098191048a 0x5a013c0030292 0x281200bc0250232 0x7fc151837b036a) (w 0x2c44080c90d82 0x4441a8402b8006 0x13c07884c7061a 0x14c0fa871d002a)))))) (q (q (q (q (q (w 0x9400b88070226 0x15ec013802b0396 0x6c32388b909ba 0x5242c08199001e) (w 0x14443328009115a 0x4c0e6800b1102 0xc000800710e2 0x600080091dc2)) (q (w 0x832003c00303f9 0xc115400f8006 0x560018b9c8027 0x9aa00bc00302b1) (w 0xc177401b8006 0x9e001833a804b 0xd2a015c003016d 0xc19f402d8006))) (q (q (w 0xd6001819e8063 0x63a01bc0030331 0xc019403b8006 0xf600181068067) (w 0xc8201fc0030715 0xc10040418006 0x11e0018218808b 0x7a001c00300fd)) (q (w 0x39444785bf034e 0x226c0118015116a 0x562f3881f0002 0x98200fc0011135) (w 0x4cc2b48b57004e 0x134418484d10b52 0x207c00f80e5111e 0x22b400488b50046)))) (q (q (q (w 0xec0014027802a 0x22d401385ef0016 0x54456881f0012 0x246400280108007) (w 0x1f3c3e6894b11de 0x400588810c7a 0x1bec3d94001872e 0xbfc1a485f916d6)) (q (w 0x366416183631caa 0x1f743a3808916b2 0x1e0450a82110ea2 0x36143ba88fb0f0e) (w 0x474326839707ae 0x1ea42ac80d908d6 0x316431a8034800b 0xdc005802d000e))) (q (q (w 0xf8c06740078026 0x2bbc31686331b2a 0x4c52380070062 0xdc2528001116e) (w 0x7c00581d50ad2 0x22d426780188003 0x3b8400f85e3000f 0x24ac07540118b7e)) (q (w 0x330c5a6815706da 0x441b86c10382 0x2de437c87590292 0x220431e87d70e8e) (w 0x22b400488b50016 0x17bc1cb80030022 0x444568009116a 0x22e43d588b48003))))) (q (q (q (q (w 0x7c25280010086 0x22b42d580048003 0xe0407288b50012 0x72002c00b1102) (w 0x1445c86b30bce 0x39445a8009115a 0x7c4408001111e 0x6438800b0006)) (q (w 0xe00584dd0031 0x44c3ac8e310631 0x3c31e8d430fae 0x114064804106ba) (w 0x160008033007a 0x85c085801b116d 0x10401e8037001e 0xfc006400b8002))) (q (q (w 0x401e8037004a 0x10401b8021103e 0x16002800d8002 0x3c45a8029002d) (w 0x140058665007a 0x1e00280070002 0x19bc01785f1008d 0x22f44d487e50072)) (q (w 0x2274040851104e6 0x324020835d1122 0x4019803d008a 0x3c0a48002801f) (w 0x340118005000e 0x1445a40038016 0xc423583f8800b 0x3544010888f1172)))) (q (q (w 0x8c0038003000a 0x32402080370016 0xe000803d008a 0x4001802b1dc1) (w 0xe45a8d890003 0x22b2000c0011149 0xc00480010bbe 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2637238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3909,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R (R u36 Z1840 36) u44 44),Z2798⟩,⟨⟨Z284,(R (R Z4120 u56 56) u120 120),Z284,Z284⟩,Z1129,Z2117,(R Z3205 u122 122)⟩,⟨Z499,(R (R Z1365 u28 28) u59 59),Z2329,Z3446⟩,⟨Z677,Z1543,Z2435,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,Z1180,(R Z2168 u122 122),Z3251⟩,⟨Z532,Z1422,Z2351,Z3519⟩,⟨(R u79 Z753 79),(R u79 Z1591 79),Z2485,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1037 u116 116),(R u101 Z1985 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z447 65),(R u57 Z1245 57),(R Z2219 u123 123),Z3318⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),Z2373,Z3575⟩,⟨(R u32 Z789 32),(R u36 Z1727 36),(R u52 Z2600 52),Z3824⟩⟩,⟨⟨⟨Z158,Z4047,Z158,Z158⟩,(R u21 Z1079 21),Z2046,(R u121 Z3150 121)⟩,⟨Z476,(R (R Z1314 u28 28) u58 58),(R Z2274 u100 100),Z3412⟩,⟨Z610,(R u32 Z1503 32),Z2411,Z3654⟩,⟨Z883,Z1808,(R u52 Z2651 52),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u101 Z1891 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z291,Z4124,Z291,Z291⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),(R Z3210 u122 122)⟩,⟨Z503,Z1369,Z2335,Z3456⟩,⟨Z697,(R Z1547 u96 96),(R (R Z2458 u44 44) u64 64),Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,(R u32 Z1196 32),(R (R Z2193 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨(R u79 Z539 79),Z1429,Z2358,Z3525⟩,⟨(R u79 Z759 79),Z1597,(R u121 Z2516 121),Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u116 116),(R u101 Z1996 101),(R (R Z3104 u116 116) u122 122)⟩,⟨Z459,(R u121 Z1268 121),Z2250,Z3323⟩,⟨Z565,Z1470,Z2377,Z3591⟩,⟨(R u32 Z794 32),Z1757,(R Z2620 u59 59),Z3835⟩⟩,⟨⟨⟨Z162,Z4055,Z162,Z162⟩,(R u21 Z1085 21),Z2064,(R (R Z3180 u58 58) u64 64)⟩,⟨Z480,Z1326,(R u37 Z2296 37),Z3424⟩,⟨Z615,(R u32 Z1512 32),(R u79 Z2415 79),Z3665⟩,⟨Z901,(R (R Z1812 u97 97) u100 100),(R u52 (R u36 Z2661 36) 52),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3923,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u37 Z1906 37),Z2826⟩,⟨⟨(R u79 Z331 79),Z4130,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1157 85),Z2145,(R (R Z3233 u59 59) u64 64)⟩,⟨Z507,Z1378,Z2341,Z3491⟩,⟨Z707,(R u32 Z1554 32),Z2468,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z411 1),Z4152,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1220,Z2198,Z3293⟩,⟨(R u79 Z544 79),Z1436,Z2365,Z3550⟩,⟨(R u79 Z766 79),(R u32 Z1609 32),(R Z2566 u58 58),Z3789⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2009,(R u57 Z3112 57)⟩,⟨Z465,(R u121 Z1280 121),Z2256,Z3331⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1484 85),Z2385,Z3614⟩,⟨(R u79 Z804 79),(R (R Z1761 u97 97) u100 100),Z2639,Z3860⟩⟩,⟨⟨⟨Z178,(R (R Z4061 u56 56) u120 120),Z178,Z178⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z3186⟩,⟨Z488,(R Z1338 u122 122),(R u101 Z2310 101),Z3433⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1516 32),Z2420,Z3689⟩,⟨Z921,(R u52 (R u36 Z1821 36) 52),Z2753,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u37 Z1911 37),Z2851⟩,⟨⟨(R u79 Z343 79),Z4134,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1168 85),Z2158,Z3240⟩,⟨Z520,(R Z1390 u123 123),Z2345,Z3501⟩,⟨Z720,(R u32 Z1562 32),Z2480,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z437 65),(R (R Z4164 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1234 u96 96) u120 120),Z2207,(R (R Z3314 u96 96) u120 120)⟩,⟨Z548,(R Z1443 u96 96),Z2369,Z3569⟩,⟨(R u79 Z774 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2591 u116 116) u122 122),Z3817⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4041,(R u36 Z150 36),(R u36 Z150 36)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2022 36),(R u121 Z3137 121)⟩,⟨Z472,(R Z1309 u28 28),Z2265,Z3341⟩,⟨Z594,(R u85 Z1493 85),Z2394,Z3619⟩,⟨(R u79 Z810 79),(R u36 Z1774 36),(R (R Z2645 u116 116) u123 123),Z3866⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4114,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1110 85),(R u121 Z2100 121),Z3193⟩,⟨Z495,Z1352,(R u101 Z2317 101),Z3439⟩,⟨(R u79 Z648 79),Z1525,(R u79 Z2426 79),Z3712⟩,⟨Z925,(R u52 (R u36 Z1828 36) 52),(R (R Z2776 u53 53) u56 56),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z930 u81 81),(R u37 Z1873 37),Z2799⟩,⟨⟨Z287,Z4121,Z287,Z287⟩,(R u21 Z1130 21),Z2135,(R Z3206 u122 122)⟩,⟨Z500,(R (R Z1366 u28 28) u59 59),Z2330,Z3447⟩,⟨Z684,Z1544,Z2439,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,Z1182,(R Z2169 u122 122),Z3252⟩,⟨(R Z533 u15 15),Z1423,Z2353,Z3521⟩,⟨(R u79 Z755 79),Z1592,Z2486,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1038 u116 116),(R u101 Z1986 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z449 65),(R u57 Z1248 57),(R Z2220 u123 123),Z3319⟩,⟨(R u79 Z556 79),(R u21 Z1456 21),Z2374,Z3577⟩,⟨Z790,Z1729,(R u52 Z2601 52),Z3825⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4048,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1080 21),Z2052,(R Z3155 u117 117)⟩,⟨Z477,Z1316,(R u37 Z2278 37),Z3415⟩,⟨Z612,(R u32 Z1504 32),(R u79 Z2412 79),Z3656⟩,⟨Z894,Z1809,(R u52 (R u36 Z2655 36) 52),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,(R u101 Z1895 101),Z2806⟩,⟨⟨Z293,Z4125,Z293,Z293⟩,(R u21 Z1142 21),(R Z2142 u58 58),Z3211⟩,⟨Z504,Z1372,Z2336,Z3458⟩,⟨Z698,(R Z1548 u96 96),(R (R Z2460 u44 44) u64 64),Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z983 u81 81),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R u32 Z1199 32),(R (R Z2194 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨Z541,Z1430,Z2359,Z3545⟩,⟨(R u79 Z761 79),(R u79 Z1598 79),Z2541,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4030 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z3105⟩,⟨Z460,(R u121 Z1271 121),Z2252,Z3325⟩,⟨Z566,(R u85 Z1475 85),Z2379,Z3593⟩,⟨Z795,Z1758,Z2632,Z3854⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R u21 Z1086 21),(R u57 Z2067 57),(R (R Z3181 u58 58) u64 64)⟩,⟨Z481,Z1328,Z2299,Z3427⟩,⟨Z616,(R u32 Z1513 32),Z2416,Z3666⟩,⟨Z903,(R (R Z1813 u97 97) u100 100),(R u52 Z2662 52),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R u37 Z1907 37),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u85 Z1159 85),Z2148,(R (R Z3234 u59 59) u64 64)⟩,⟨Z512,Z1381,Z2342,Z3495⟩,⟨Z712,(R u32 Z1557 32),Z2471,Z3747⟩⟩,⟨⟨⟨Z87,Z3953,Z87,Z87⟩,Z990,Z1957,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1230 u96 96) u120 120),Z2200,Z3296⟩,⟨(R u79 Z545 79),Z1440,Z2366,Z3563⟩,⟨(R u79 Z771 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2586,Z3810⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R u85 Z1060 85),Z2011,(R u57 Z3117 57)⟩,⟨Z469,(R Z1282 u81 81),Z2259,Z3333⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1487 85),Z2387,Z3615⟩,⟨(R u79 Z805 79),Z1765,(R (R Z2641 u116 116) u123 123),Z3861⟩⟩,⟨⟨⟨Z179,Z4062,Z179,Z179⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z3187⟩,⟨Z489,(R Z1339 u122 122),(R u101 Z2311 101),Z3434⟩,⟨(R (R Z644 u5 5) u15 15),Z1517,(R u79 Z2421 79),Z3707⟩,⟨Z922,(R u36 Z1822 36),Z2770,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u37 Z1912 37),Z2852⟩,⟨⟨(R u79 Z344 79),(R (R Z4137 u56 56) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1169 85),(R Z2164 u122 122),Z3241⟩,⟨Z521,(R Z1391 u123 123),Z2346,Z3505⟩,⟨Z721,Z1566,Z2482,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1017,(R u37 Z1961 37),Z3052⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2211,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u79 Z550 79),(R Z1445 u96 96),Z2370,Z3570⟩,⟨(R u79 Z775 79),Z1712,(R Z2592 u122 122),Z3820⟩⟩,⟨⟨⟨Z152,Z4042,Z152,Z152⟩,Z1076,Z2026,(R u121 Z3138 121)⟩,⟨Z473,(R (R Z1310 u28 28) u58 58),Z2268,Z3352⟩,⟨Z601,Z1496,Z2399,Z3620⟩,⟨(R u79 Z812 79),Z1782,(R Z2646 u123 123),Z3868⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4115,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1111 85),(R u121 Z2102 121),Z3198⟩,⟨Z496,Z1353,(R u101 Z2320 101),Z3441⟩,⟨(R u79 Z660 79),Z1532,(R u79 Z2427 79),Z3713⟩,⟨Z926,(R u36 Z1831 36),(R (R Z2777 u53 53) u56 56),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3911,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z932 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z288,Z4122,Z288,Z288⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨Z501,(R Z1367 u59 59),Z2332,Z3452⟩,⟨Z690,Z1545,(R (R Z2456 u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z402,(R (R Z4144 u56 56) u120 120),Z402,Z402⟩,(R u32 Z1187 32),Z2170,(R Z3258 u123 123)⟩,⟨(R Z534 u15 15),Z1424,Z2354,Z3522⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),Z2487,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u116 116),(R u101 Z1987 101),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z450 65),(R u57 Z1251 57),(R Z2221 u123 123),Z3321⟩,⟨(R u79 Z557 79),(R u21 Z1461 21),Z2375,Z3578⟩,⟨(R u32 Z791 32),Z1755,(R u52 Z2604 52),Z3830⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4049,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1081 21),(R (R Z2058 u100 100) u120 120),Z3158⟩,⟨Z478,Z1317,(R u37 Z2285 37),Z3417⟩,⟨Z613,Z1507,Z2413,Z3661⟩,⟨Z897,Z1810,(R u52 Z2656 52),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3918,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2823⟩,⟨⟨(R Z296 u69 69),Z4126,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),Z3227⟩,⟨Z505,Z1373,Z2339,Z3488⟩,⟨Z700,(R Z1550 u96 96),(R (R Z2461 u44 44) u64 64),Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z985 u81 81),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z406,(R (R Z4150 u56 56) u120 120),Z406,Z406⟩,(R Z1205 u56 56),(R (R Z2195 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨Z542,Z1434,Z2361,Z3546⟩,⟨(R u79 Z762 79),(R u79 Z1599 79),(R u52 Z2554 52),Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R u101 Z1998 101),(R u57 Z3106 57)⟩,⟨Z462,(R u121 Z1274 121),Z2253,Z3327⟩,⟨Z570,(R u85 Z1481 85),Z2382,Z3602⟩,⟨(R u32 Z796 32),(R (R Z1759 u97 97) u100 100),Z2633,Z3858⟩⟩,⟨⟨⟨Z173,Z4057,Z173,Z173⟩,(R u85 Z1103 85),(R u57 Z2070 57),(R Z3183 u58 58)⟩,⟨Z484,(R Z1336 u122 122),(R u101 Z2304 101),Z3430⟩,⟨Z617,(R u32 Z1514 32),(R u79 Z2417 79),Z3668⟩,⟨(R Z906 u17 17),(R (R Z1814 u97 97) u100 100),(R u52 (R u36 Z2663 36) 52),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z959 u17 17),(R u37 Z1908 37),Z2849⟩,⟨⟨(R u79 Z334 79),Z4132,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1166 85),Z2152,(R (R Z3236 u59 59) u64 64)⟩,⟨Z515,Z1384,Z2343,Z3498⟩,⟨Z718,(R u32 Z1558 32),Z2473,Z3749⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z992,Z1958,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z421 1),(R (R Z4162 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1232 u96 96) u120 120),Z2201,Z3302⟩,⟨Z546,(R Z1441 u96 96),Z2367,Z3564⟩,⟨(R u79 Z772 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2588 u116 116) u122 122),Z3813⟩⟩,⟨⟨⟨Z146,Z4039,Z146,Z146⟩,(R u85 Z1062 85),(R u36 Z2016 36),(R u57 Z3118 57)⟩,⟨Z470,Z1288,Z2261,Z3337⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1488 85),Z2388,Z3616⟩,⟨(R u79 Z807 79),(R u36 Z1770 36),(R (R Z2642 u116 116) u123 123),Z3863⟩⟩,⟨⟨⟨Z181,Z4063,Z181,Z181⟩,(R u85 Z1108 85),(R u121 Z2093 121),Z3188⟩,⟨Z491,(R Z1340 u122 122),(R u101 Z2313 101),Z3436⟩,⟨(R u79 Z645 79),Z1518,(R u79 Z2424 79),Z3708⟩,⟨Z923,(R u52 (R u36 Z1824 36) 52),Z2771,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u37 Z1913 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1170 85),(R Z2166 u122 122),Z3245⟩,⟨Z522,(R Z1392 u123 123),Z2348,Z3510⟩,⟨Z722,Z1571,Z2483,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u37 Z1970 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),Z2214,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u79 Z551 79),(R Z1446 u96 96),Z2371,Z3572⟩,⟨(R u79 Z776 79),(R u36 Z1723 36),(R (R Z2593 u116 116) u122 122),Z3821⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,(R u21 Z1077 21),(R u36 Z2029 36),(R u121 Z3143 121)⟩,⟨Z474,(R (R Z1311 u28 28) u58 58),(R Z2271 u100 100),Z3372⟩,⟨Z603,Z1500,(R Z2404 u15 15),Z3651⟩,⟨Z814,Z1785,(R u52 Z2649 52),Z3873⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4116,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3199⟩,⟨Z497,(R (R Z1363 u28 28) u59 59),(R u101 Z2322 101),Z3443⟩,⟨(R Z669 u69 69),Z1533,(R u79 Z2428 79),Z3715⟩,⟨Z927,(R u52 (R u36 Z1834 36) 52),Z2796,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3914 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R u101 Z1889 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z290,Z4123,Z290,Z290⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨Z502,Z1368,Z2333,Z3454⟩,⟨Z694,Z1546,(R Z2457 u44 44),Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,Z981,(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨⟨Z403,Z4145,Z403,Z403⟩,(R u32 Z1193 32),(R (R Z2191 u44 44) u59 59),(R Z3259 u123 123)⟩,⟨(R Z538 u15 15),Z1428,Z2356,Z3524⟩,⟨(R u79 Z757 79),(R u79 Z1596 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u116 116),(R u101 Z1995 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z455,(R u121 Z1265 121),(R Z2222 u123 123),Z3322⟩,⟨Z558,(R u21 Z1467 21),Z2376,Z3579⟩,⟨(R u32 Z793 32),Z1756,Z2613,Z3833⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4054,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1083 21),(R (R Z2060 u100 100) u120 120),(R (R Z3179 u58 58) u64 64)⟩,⟨Z479,Z1325,(R u37 Z2291 37),Z3418⟩,⟨Z614,(R u32 Z1511 32),Z2414,Z3663⟩,⟨Z898,Z1811,(R u52 (R u36 Z2657 36) 52),Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z945,Z1905,Z2824⟩,⟨⟨(R Z298 u69 69),(R (R Z4129 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),Z2144,(R (R Z3232 u59 59) u64 64)⟩,⟨Z506,Z1375,Z2340,Z3489⟩,⟨Z701,Z1553,Z2467,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z988 u81 81),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,Z2197,Z3291⟩,⟨(R u79 Z543 79),Z1435,Z2362,Z3547⟩,⟨(R u79 Z763 79),(R Z1601 u96 96),Z2560,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R u101 Z2000 101),(R u57 Z3111 57)⟩,⟨Z463,(R u121 Z1277 121),Z2255,Z3328⟩,⟨(R Z587 u44 44),(R u85 Z1482 85),Z2383,Z3610⟩,⟨(R u32 Z797 32),(R (R Z1760 u97 97) u100 100),Z2636,Z3859⟩⟩,⟨⟨⟨Z175,Z4058,Z175,Z175⟩,(R u85 Z1104 85),(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64)⟩,⟨Z486,(R Z1337 u122 122),(R u101 Z2307 101),Z3432⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1515 32),(R u79 Z2418 79),Z3670⟩,⟨Z920,(R (R Z1815 u97 97) u100 100),(R u52 (R u36 Z2667 36) 52),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,(R u37 Z1910 37),Z2850⟩,⟨⟨(R u79 Z335 79),Z4133,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1167 85),Z2156,Z3239⟩,⟨Z516,(R Z1389 u123 123),Z2344,Z3500⟩,⟨Z719,(R u32 Z1560 32),Z2477,Z3752⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3957 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4163 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1233 u96 96) u120 120),Z2205,(R (R Z3312 u96 96) u120 120)⟩,⟨Z547,(R Z1442 u96 96),Z2368,Z3566⟩,⟨(R u79 Z773 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2589 u116 116) u122 122),Z3816⟩⟩,⟨⟨⟨Z149,Z4040,Z149,Z149⟩,(R u85 Z1066 85),Z2020,(R u121 Z3132 121)⟩,⟨Z471,Z1294,Z2262,Z3339⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1490 85),Z2390,Z3618⟩,⟨(R u79 Z808 79),(R u36 Z1773 36),(R (R Z2644 u116 116) u123 123),Z3864⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u85 Z1109 85),(R u121 Z2096 121),Z3192⟩,⟨Z492,Z1341,(R u101 Z2316 101),Z3437⟩,⟨(R u79 Z647 79),Z1519,Z2425,Z3710⟩,⟨Z924,(R u36 Z1825 36),Z2773,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3936 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R u37 Z1915 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z372,Z4139,Z372,Z372⟩,(R u85 Z1171 85),(R Z2167 u122 122),Z3246⟩,⟨Z528,(R Z1393 u123 123),Z2349,Z3517⟩,⟨Z723,(R Z1579 u15 15),Z2484,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,(R u37 Z1972 37),Z3097⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1242 57),(R Z2217 u123 123),Z3317⟩,⟨Z554,Z1447,Z2372,Z3574⟩,⟨Z777,(R u36 Z1726 36),Z2594,Z3823⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4046 u56 56) u120 120),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1078 21),(R Z2035 u56 56),(R u121 Z3144 121)⟩,⟨Z475,(R (R Z1312 u28 28) u58 58),(R Z2273 u100 100),Z3375⟩,⟨Z606,(R u32 Z1501 32),Z2409,Z3653⟩,⟨Z816,(R Z1791 u33 33),(R u52 (R u36 Z2650 36) 52),Z3874⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4117,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,(R Z2112 u97 97),Z3200⟩,⟨Z498,(R (R Z1364 u28 28) u59 59),Z2325,Z3445⟩,⟨Z671,Z1536,Z2429,Z3716⟩,⟨Z928,(R u52 (R u36 Z1837 36) 52),Z2797,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

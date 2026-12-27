import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2400002 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16108044394) (lf 90119) (lf 90119)) (lf 94569476931722) (lf 8120901705) (lf 3457327)) (node (lf 5301854223) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 100615582834835) (lf 5436416071) (lf 130307900154029) (lf 100065759117336)) (node (lf 10551960965571011592206) (lf 113813011087502) (lf 16712106216) (lf 12214362166))) (node (node (lf 4764917767) (lf 7717937171) (lf 120960977617050) (lf 3375425)) (node (lf 7674566190327676371080) (lf 499765) (lf 56631493189671) (lf 3359091)) (node (lf 828750302635278484) (lf 58829979639883) (lf 64329148555315) (lf 10469531676)) (node (lf 270361) (lf 63227757764691) (lf 139104597409980) (lf 15704342595))) (node (node (lf 110512261243017) (lf 7852236853) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 14161191059) (lf 499745) (lf 136905372803303) (lf 3441021)) (node (lf 6107127827) (lf 981897982156300426) (lf 66528306159701) (lf 10603905054)) (node (lf 1384611) (lf 5973385299) (lf 3514795) (lf 827478))) (node (node (lf 13624369291) (lf 1396146674501730326) (lf 6376087583) (lf 3359067)) (node (lf 1237015) (lf 1630279) (lf 130307900334283) (lf 1179715)) (node (lf 121506572230805) (lf 15906611405) (lf 139104933028053) (lf 1335382)) (node (lf 127005875314855) (lf 48934106587159) (lf 3522845) (lf 15435874405)))) (node (node (node (node (lf 1138823) (lf 16242311282) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 51133398278219) (lf 3326259)) (node (lf 87420906365063) (lf 136901614280857) (lf 1089999767986790562) (lf 3309929)) (node (lf 100615985488019) (lf 7047094345) (lf 8855504637150434525356) (lf 119856968712216)) (node (lf 10671579287) (lf 1513254010252525640) (lf 16712007864) (lf 12214640694))) (node (node (lf 10134610055) (lf 133602810945683) (lf 1810525) (lf 3522881)) (node (lf 936836693155217544) (lf 8389107765) (lf 1612345298024710182) (lf 3277173)) (node (lf 1269787) (lf 99739700883462732043010058) (lf 1666395641519816754) (lf 10469810204)) (node (lf 88521223381137) (lf 63228026183699) (lf 1139544861982818492) (lf 16912449603))) (node (node (lf 1006739467) (lf 16443154611) (lf 121510733389981) (lf 3539279)) (node (lf 12013756563) (lf 614467) (lf 136904835915945) (lf 3383707)) (node (lf 87421711769739) (lf 5436448843) (lf 68727597867093) (lf 126454441230366)) (node (lf 1482921) (lf 7852466261) (lf 3293455) (lf 1966166))) (node (node (lf 112709673787531) (lf 12416639143) (lf 6241853521) (lf 3244381)) (node (lf 47832447000599) (lf 56630687948871) (lf 129758144315562) (lf 1179749)) (node (lf 8117288054694580748428) (lf 44535523139599) (lf 9298276040563618513076) (lf 15435874339)) (node (lf 1035920284480454790) (lf 12617996333166656897046) (lf 3473695) (lf 1966181)))) (node (node (node (node (lf 1335435) (lf 138554706460786) (lf 1335435) (lf 1335435)) (lf 352271) (lf 12765570287955625000986) (lf 3522871)) (node (lf 113810124955783) (lf 4094058539) (lf 958565) (lf 3457387)) (node (lf 819742003734659206) (lf 13490512009) (lf 132506990739664) (lf 128653061865496)) (node (lf 2214846493) (lf 114912858284177) (lf 1711436585663037532) (lf 16107618358))) (node (node (lf 13355901063) (lf 1089970077883973778) (lf 6241869853) (lf 3227973)) (node (lf 1812127763) (lf 139100905971869) (lf 127558852821190) (lf 3375481)) (node (lf 50029725442067) (lf 129206509478091) (lf 134706483716275) (lf 133051376877596)) (node (lf 352291) (lf 133605361361107) (lf 3195139) (lf 15369617486))) (node (node (lf 2885902347) (lf 16443220149) (lf 995415378645057692) (lf 3162451)) (node (lf 15944596496403) (lf 696393) (lf 8855486620552901755048) (lf 3506559)) (node (lf 120407194820755) (lf 7315529805) (lf 112434676543674628493180980) (lf 136350046027806)) (node (lf 1026919682631073954) (lf 14832804051) (lf 3277079) (lf 14630559834))) (node (node (lf 918828891648401546) (lf 3825655833) (lf 1585318752055656528) (lf 3408225)) (node (lf 30238650327047) (lf 98531217785703672605851654) (lf 68726792478797) (lf 1966224)) (node (lf 8117414157133615890572) (lf 12322848423588720623630) (lf 2039929) (lf 1966115)) (node (lf 15637881001) (lf 66526426882133) (lf 3195173) (lf 16643981413)))) (node (node (node (lf 1543626759) (lf 3691421747) (lf 121510733439131) (lf 3473723)) (node (lf 79724190736521) (lf 172627352502298) (lf 2007269) (lf 3309933)) (node (lf 101715094462613) (lf 1044949476249747592) (lf 16175136976) (lf 138548666662936)) (node (lf 270367) (lf 941365585509941392) (lf 139104664527069) (lf 13825065027))) (node (node (lf 92918464454791) (lf 4094074931) (lf 6241820701) (lf 3342663)) (node (lf 5570256915) (lf 1499295) (lf 1908841) (lf 3219847)) (node (lf 50029859659795) (lf 129207314800843) (lf 134156727763122) (lf 10940039198)) (node (lf 1400995) (lf 119860996235410) (lf 3326211) (lf 133054732320846))) (node (node (lf 10403045515) (lf 31339772796967) (lf 778319) (lf 3408215)) (node (lf 99516339658901) (lf 1876169) (lf 1630362445917470794) (lf 10604380190)) (node (lf 1286173) (lf 14832738507) (lf 136905641320629) (lf 1335363)) (node (lf 6912532487) (lf 14832803989) (lf 3293467) (lf 16107913306))) (node (node (lf 5301723147) (lf 8120639541) (lf 1859683) (lf 3539297)) (node (lf 84022336846697872777953286) (lf 127007486173319) (lf 132507057873101) (lf 85772107743256)) (node (lf 17044242358287) (lf 113813078204559) (lf 1693419988130267224) (lf 16643981347)) (node (lf 352267) (lf 66526426882121) (lf 3326245) (lf 16108011622))))) (node (node (node (node (node (lf 155655) (lf 133056611369066) (lf 155655) (lf 155655)) (lf 12684992683) (lf 5973286937) (lf 3522863)) (node (lf 9961593097067773902854) (lf 101717107875993) (lf 133606435250403) (lf 3457383)) (node (lf 87421443301511) (lf 5973286983) (lf 139104396091597) (lf 10201096216)) (node (lf 10805829787) (lf 1712209) (lf 136905574121656) (lf 113261912113206))) (node (node (lf 4765048839) (lf 92487031301390908245950482) (lf 120960977551514) (lf 3408193)) (node (lf 936828446616682632) (lf 499741) (lf 1612345848116297798) (lf 3391859)) (node (lf 828746454143238280) (lf 50033081278475) (lf 64329148424243) (lf 113260167282716)) (node (lf 88521357631641) (lf 63228026216531) (lf 139104597278908) (lf 1966147))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 139103053766869) (lf 3359055)) (node (lf 10403111059) (lf 466977) (lf 132506789404873) (lf 3506557)) (node (lf 6107127819) (lf 1053955576194228362) (lf 66528306159669) (lf 119857371365406)) (node (lf 1417379) (lf 6241820755) (lf 3547567) (lf 1876054))) (node (node (lf 13624500363) (lf 1396146124410372118) (lf 6376054863) (lf 3391835)) (node (lf 17044108140563) (lf 47834058006599) (lf 130307900137643) (lf 13825605710)) (node (lf 103914654638221) (lf 15906480269) (lf 139104933028021) (lf 14630469667)) (node (lf 127004935774343) (lf 48934106488855) (lf 3359007) (lf 15436914790)))) (node (node (node (node (lf 1204359) (lf 16644964472) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 51133398278171) (lf 3359031)) (node (lf 113809185431687) (lf 136901614182553) (lf 827491) (lf 3342697)) (node (lf 100615985488007) (lf 7047159881) (lf 9298226494919463764140) (lf 10201374744)) (node (lf 10671546511) (lf 132505178595533) (lf 2072701) (lf 15369420854))) (node (node (lf 11208351879) (lf 133602945163411) (lf 6241869909) (lf 3547567)) (node (lf 1204243) (lf 8389107741) (lf 128108608643271) (lf 3309941)) (node (lf 2080612379) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 88521290514576) (lf 102157552558725185994768402) (lf 3129438) (lf 13825130574))) (node (node (lf 1812062219) (lf 12685090997) (lf 139103053766813) (lf 3178833)) (node (lf 14161240211) (lf 680003) (lf 136905372803273) (lf 3408255)) (node (lf 120407194837147) (lf 6241755211) (lf 68727597867061) (lf 128653464518686)) (node (lf 1482925) (lf 5973385237) (lf 3277077) (lf 16241279062))) (node (node (lf 95118293049483) (lf 828762948696850582) (lf 6241853473) (lf 3293533)) (node (lf 30238650327059) (lf 47834057990151) (lf 1062978719843958954) (lf 1876112)) (node (lf 8117414157133615939732) (lf 44535523106831) (lf 9150688575524852891828) (lf 15436374118)) (node (lf 12416524455) (lf 12617996333166656798742) (lf 3490079) (lf 1966309)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 319503) (lf 12765570287955624935450) (lf 3211577)) (node (lf 711647915559436422) (lf 4094058523) (lf 1876195) (lf 3539307)) (node (lf 1253401) (lf 15638077641) (lf 16175169768) (lf 16107372568)) (node (lf 2214846493) (lf 132505178595473) (lf 1711436585663037500) (lf 133053121708086))) (node (node (lf 13356032135) (lf 1089971177395601554) (lf 68725718605909) (lf 3293509)) (node (lf 3422740499) (lf 139100905906333) (lf 127558852821158) (lf 3424633)) (node (lf 1946378251) (lf 113813212455051) (lf 134706483585203) (lf 136349911810076)) (node (lf 417827) (lf 120410819158163) (lf 3227907) (lf 126457662455886))) (node (node (lf 5033385995) (lf 16443154581) (lf 1135028616360984732) (lf 3293523)) (node (lf 46731190542357) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 3539327)) (node (lf 120407194820747) (lf 5436448781) (lf 112434676557187076642734132) (lf 138549069316126)) (node (lf 1368103) (lf 16443416787) (lf 3293463) (lf 15369715802))) (node (node (lf 1171471) (lf 8120639543) (lf 1585318752055656480) (lf 3440993)) (node (lf 47830836371463) (lf 127007486189767) (lf 1639370194860933196) (lf 16241524850)) (node (lf 1302559) (lf 12322848423588720590862) (lf 66528306077785) (lf 1966243)) (node (lf 15637749897) (lf 5973401673) (lf 3227941) (lf 16644874360)))) (node (node (node (lf 2617368583) (lf 7717953587) (lf 120410684874907) (lf 3506491)) (node (lf 114908697059469) (lf 172627352436762) (lf 1892455) (lf 3342701)) (node (lf 101715094462601) (lf 1663051) (lf 132506990739664) (lf 86871887822876)) (node (lf 2214830105) (lf 1080978823225868432) (lf 139104664395965) (lf 704579))) (node (node (lf 92919001325703) (lf 7852171315) (lf 8389369933) (lf 3162443)) (node (lf 5570453523) (lf 1491102) (lf 66527500755017) (lf 3375485)) (node (lf 2080595979) (lf 120410416439435) (lf 133605831098546) (lf 100066161770526)) (node (lf 1466531) (lf 133055135768722) (lf 3350935) (lf 136353267253326))) (node (node (lf 11476787339) (lf 31339772796951) (lf 778271) (lf 3424599)) (node (lf 117108525703317) (lf 1745101) (lf 1630362445917470762) (lf 1179683)) (node (lf 85837127663781805736280084) (lf 15906480331) (lf 139104664576213) (lf 13825064995)) (node (lf 56628540137479) (lf 16443416725) (lf 3375389) (lf 133055537627226))) (node (node (lf 2080497671) (lf 8120639513) (lf 63229100089443) (lf 3162467)) (node (lf 84023517438318590189256710) (lf 113263121064070) (lf 132507057873069) (lf 86871619387416)) (node (lf 10551960966121102983190) (lf 114363102478534) (lf 1693419988130267192) (lf 16644333688)) (node (lf 876587) (lf 66526426882073) (lf 3162407) (lf 133056342933606))))) (node (node (node (node (node (lf 155659) (lf 136355146301546) (lf 155659) (lf 155659)) (lf 11611234445) (lf 8120901657) (lf 3162419)) (node (lf 87420906365067) (lf 136901614297257) (lf 1053968771944571042) (lf 3178857)) (node (lf 100615985504407) (lf 7047028807) (lf 139104396091565) (lf 113259898847256)) (node (lf 10805829783) (lf 5436465229) (lf 16712106168) (lf 12214517814))) (node (node (lf 11208302727) (lf 100617462112403) (lf 990912328639266970) (lf 3440961)) (node (lf 936836693155233932) (lf 1024061) (lf 1612345848116297766) (lf 3424627)) (node (lf 828750302635278472) (lf 58829174300683) (lf 63228563054643) (lf 10469687324)) (node (lf 88521357631633) (lf 50033618214931) (lf 139104060407996) (lf 16241279043))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 121510733455517) (lf 3457359)) (node (lf 12013723795) (lf 175925887434784) (lf 132506789404841) (lf 3539325)) (node (lf 85232590831888008332066826) (lf 1053962173263995018) (lf 68727329415253) (lf 10604027934)) (node (lf 1482915) (lf 7852433491) (lf 3383707) (lf 15435874390))) (node (node (lf 7453250302387237781643) (lf 12416639155) (lf 6376054815) (lf 3490139)) (node (lf 17044108140551) (lf 56630151028807) (lf 129758144512202) (lf 1179734)) (node (lf 121506572181645) (lf 1695823) (lf 136905641074869) (lf 14631067738)) (node (lf 127005875298439) (lf 47834326425623) (lf 3408159) (lf 15704342629)))) (node (node (node (node (lf 1335431) (lf 16913399932) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 51133398212635) (lf 3424567)) (node (lf 113810124972175) (lf 833265998702641304) (lf 860261) (lf 3359083)) (node (lf 711652314142883974) (lf 14027399367) (lf 9298240007367613317292) (lf 15369175064)) (node (lf 720663361889681550) (lf 114912858316945) (lf 68727329366077) (lf 126456051843126))) (node (node (lf 13355835527) (lf 819754100241744018) (lf 6241869901) (lf 3178821)) (node (lf 1543675923) (lf 8389107765) (lf 128108608643239) (lf 3342709)) (node (lf 50029859676187) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 1335331) (lf 102158438002440724053245970) (lf 3162371) (lf 119860592590926))) (node (node (lf 2885804043) (lf 12416622741) (lf 139103053717661) (lf 3211601)) (node (lf 14161436819) (lf 811075) (lf 136905372803241) (lf 3441023)) (node (lf 120407060603027) (lf 7315497035) (lf 66528305913909) (lf 16107421726)) (node (lf 1876141) (lf 7852499029) (lf 3162391) (lf 16643981398))) (node (node (lf 95118293082253) (lf 1515577) (lf 6241787937) (lf 3318163)) (node (lf 47830836371475) (lf 56630151012359) (lf 129207784521898) (lf 15436218470)) (node (lf 8117414157133615939724) (lf 43435743043599) (lf 9298262528114529304756) (lf 15704342563)) (node (lf 11342766217) (lf 12617996332616565440534) (lf 3522847) (lf 16241279077)))) (node (node (node (lf 89070240874630) (lf 166029074677774) (lf 12765570287405265141786) (lf 3359035)) (node (lf 927820697673220230) (lf 3422904347) (lf 1908965) (lf 3178861)) (node (lf 48932092846101) (lf 14027399305) (lf 132506990739664) (lf 133051108442136)) (node (lf 2214846489) (lf 132505178579089) (lf 1711436585662906428) (lf 136351656640566))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 68725718605853) (lf 3342661)) (node (lf 5570224147) (lf 103915929829532) (lf 127558852591782) (lf 3449251)) (node (lf 6107144219) (lf 129207314784459) (lf 134156727894226) (lf 138548935098396)) (node (lf 811043) (lf 133604958691475) (lf 3260675) (lf 128656685744206))) (node (node (lf 11476770955) (lf 9002857885867424759956) (lf 778331) (lf 3342675)) (node (lf 10182981059645284720658) (lf 1679561) (lf 9150666052578913616040) (lf 10201727000)) (node (lf 711654513434574986) (lf 7315496973) (lf 139104933028083) (lf 12214255651)) (node (lf 3691307015) (lf 14295916693) (lf 3162395) (lf 126458467762266))) (node (node (lf 2080497675) (lf 66524279136281) (lf 1585318752055590944) (lf 3490145)) (node (lf 47832447049751) (lf 113812943986823) (lf 1639378441399468108) (lf 16644178040)) (node (lf 18144022454287) (lf 12322848423038629232654) (lf 66528305946681) (lf 16241279011)) (node (lf 1044936279962468488) (lf 8120901719) (lf 3260709) (lf 16912449637)))) (node (node (node (lf 4764852231) (lf 3691405331) (lf 120960977617098) (lf 3522875)) (node (lf 114908697059465) (lf 172626681348122) (lf 57731273482279) (lf 3285391)) (node (lf 6789122479188201341064) (lf 50033081294923) (lf 1990771) (lf 10469269532)) (node (lf 2214830105) (lf 1728595) (lf 139104127525053) (lf 14630469699))) (node (node (lf 92919001391241) (lf 3825639445) (lf 6241755165) (lf 3244363)) (node (lf 10403094675) (lf 499769) (lf 1621353597059760200) (lf 3391869)) (node (lf 50029859659787) (lf 129206509461643) (lf 2007157) (lf 10603749406)) (node (lf 1859747) (lf 133055538421906) (lf 3449251) (lf 138552290541646))) (node (node (lf 13624270987) (lf 1396146674501828646) (lf 6376087639) (lf 3490135)) (node (lf 954862087250813074) (lf 1876181) (lf 1630362445917274154) (lf 1335440)) (node (lf 85837127663781805736280076) (lf 14832771277) (lf 139104664576181) (lf 13825761358)) (node (lf 10847144912192639614982) (lf 1098999269653364884) (lf 3391773) (lf 136354072559706))) (node (node (lf 43432789794823) (lf 11511308765289750364184) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 84023517546404981246148614) (lf 126457260597382) (lf 139104127639757) (lf 10200834072)) (node (lf 10551960966121102983182) (lf 114363102478478) (lf 1693419988130136120) (lf 16912449571)) (node (lf 7181000715) (lf 8120901717) (lf 3211559) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554169589866) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 1794139) (lf 3309875)) (node (lf 113809185431691) (lf 136901614297241) (lf 1089997568963535010) (lf 3211625)) (node (lf 100615582834823) (lf 5973352521) (lf 132507057627309) (lf 10201251864)) (node (lf 10805829775) (lf 5436465225) (lf 136905574121656) (lf 119858981978166))) (node (node (lf 13355786375) (lf 133602945179827) (lf 120410617757850) (lf 3506497)) (node (lf 936836693155233928) (lf 4094074909) (lf 1612345848116068390) (lf 3539315)) (node (lf 828750302635262088) (lf 58829979607051) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 88521357598865) (lf 63227757748243) (lf 1139544861982818492) (lf 16643981379))) (node (node (lf 1138699) (lf 12148170901) (lf 139103053766861) (lf 3490127)) (node (lf 14161207443) (lf 581699) (lf 136904835915977) (lf 3359103)) (node (lf 87421711769747) (lf 1679437) (lf 68727329415221) (lf 15369224222)) (node (lf 1417385) (lf 6241853525) (lf 3211535) (lf 15704342614))) (node (node (lf 86321394720907) (lf 101717107957927) (lf 6375989279) (lf 3195229)) (node (lf 47830836387863) (lf 56630687899719) (lf 129758144512170) (lf 14630912090)) (node (lf 6936696433977169445004) (lf 44535523139655) (lf 139104664330421) (lf 1335397)) (node (lf 819747502366670982) (lf 12617996333166656897094) (lf 3440927) (lf 15705350250)))) (node (node (node (node (lf 1204363) (lf 136355683172466) (lf 1204363) (lf 1204363)) (lf 352295) (lf 12765570287955625001034) (lf 3506487)) (node (lf 113810124955787) (lf 1116994424628740264) (lf 893029) (lf 3391851)) (node (lf 819738705199775878) (lf 15638012103) (lf 132507057856721) (lf 126454038577176)) (node (lf 1318945) (lf 132505178595529) (lf 68727329235005) (lf 128655075131446))) (node (node (lf 11208417415) (lf 1089971177462849698) (lf 8389369947) (lf 3195205)) (node (lf 5570207763) (lf 8389107741) (lf 127008828350631) (lf 3252619)) (node (lf 1946378259) (lf 120410416455883) (lf 134706483716307) (lf 16107405340)) (node (lf 319523) (lf 102158438020455122562727954) (lf 3187075) (lf 13825253454))) (node (node (lf 5033287691) (lf 16443187381) (lf 139103053652125) (lf 3342673)) (node (lf 7748434236364146507923) (lf 630857) (lf 132506789159081) (lf 3473791)) (node (lf 120407060603019) (lf 6241787981) (lf 112434528969722038816768052) (lf 133051511095326)) (node (lf 1876149) (lf 7852433429) (lf 3211543) (lf 16912449622))) (node (node (lf 112710479126669) (lf 3825655861) (lf 5973352481) (lf 3375457)) (node (lf 47832446984211) (lf 56630687883271) (lf 1941613) (lf 15704653930)) (node (lf 8117414155484147122316) (lf 12322848423588720623686) (lf 9298276040562678857908) (lf 15704809578)) (node (lf 15637749927) (lf 5973401685) (lf 3178789) (lf 16242221170)))) (node (node (node (lf 1105927) (lf 1466419) (lf 121510733439179) (lf 3391803)) (node (lf 927828394254614662) (lf 172627352502314) (lf 1941733) (lf 3244397)) (node (lf 84122774184073) (lf 15638012041) (lf 16175169744) (lf 136349643374616)) (node (lf 2214846489) (lf 132505178546321) (lf 1711436585126035516) (lf 138550679928886))) (node (node (lf 84122371432583) (lf 3825639475) (lf 8389369941) (lf 3162439)) (node (lf 3422773267) (lf 138551150149804) (lf 127008761233574) (lf 3187075)) (node (lf 2080595987) (lf 120410282221707) (lf 134156727894194) (lf 10603487262)) (node (lf 1368227) (lf 133605361344659) (lf 3293443) (lf 16107814990))) (node (node (lf 13624254603) (lf 1499191) (lf 778327) (lf 3359063)) (node (lf 86321931657363) (lf 1745097) (lf 1925227) (lf 10470162460)) (node (lf 981871590588432522) (lf 14027432139) (lf 136905641320661) (lf 12215148598)) (node (lf 6912663591) (lf 16443482325) (lf 3277083) (lf 128657491050586))) (node (node (lf 43432789794827) (lf 3825639449) (lf 1585318751787155488) (lf 3514795)) (node (lf 47832446984199) (lf 127007083520135) (lf 139104396091627) (lf 16912613500)) (node (lf 18144022421519) (lf 114912858300615) (lf 66527500640313) (lf 16241680498)) (node (lf 1400875) (lf 5973401625) (lf 3309861) (lf 128658296356966)))) (node (node (node (lf 2617434119) (lf 7717969971) (lf 990912328639266970) (lf 3350935)) (node (lf 720655664502898824) (lf 1548349) (lf 57731273252903) (lf 3482023)) (node (lf 720660063086346376) (lf 58829174317131) (lf 64329148555347) (lf 100066027552796)) (node (lf 270365) (lf 50033618231379) (lf 139104597410012) (lf 15435874371))) (node (node (lf 110511187435657) (lf 7852204085) (lf 8389369885) (lf 3293515)) (node (lf 12013707411) (lf 4094107681) (lf 1621361843598295112) (lf 3416479)) (node (lf 6107160603) (lf 129207314768011) (lf 68727597867123) (lf 113260301500446)) (node (lf 160535408967714) (lf 1744981) (lf 3482023) (lf 14630469718))) (node (node (lf 11476885643) (lf 1396146674501828630) (lf 6376087631) (lf 3539287)) (node (lf 954862087519248530) (lf 125358554317000) (lf 1630361895557480490) (lf 12214992950)) (node (lf 86322065875085) (lf 15906513101) (lf 134706483601589) (lf 704547)) (node (lf 100616656707719) (lf 48934106587207) (lf 3490077) (lf 138553095848026))) (node (node (lf 5301723143) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 87421443301523) (lf 1646665) (lf 139104127639725) (lf 10939990040)) (node (lf 10551960966121102950414) (lf 114363102445710) (lf 1693419987324829752) (lf 16912769148)) (node (lf 129204227498123) (lf 5973385241) (lf 3309863) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x128a40ac45906dd 0x129240bc2c7059a 0xdf240cc1af036a 0x178a40dc381061a) (w 0x1014389481d8d92 0x4fc0bd481f9016 0x1d4422a81991043 0x170c31448238fba)) (q (w 0x209635a86b28c53 0x120c25846258c4a 0x1acc35a8672904f 0x66422d84768d67) (w 0x20ae40e866e9053 0x1704416c6d10b55 0x5fc418c5eb105f 0x171436385aa9067))) (q (q (w 0x1ac241bc6b1106b 0x9ec2be48398d92 0x19bc36486c69077 0x20f623b86c78b56) (w 0x17da30ac6c90c29 0x20fe0df86330cda 0x20dc2be484185a6 0x1a0e2df86829087)) (q (w 0x20e430548458952 0x211e19c841c9073 0x21261c6839105bd 0x1cba2f6c5c30bd9) (w 0x1b4a425c7d90862 0x1cba426c5ab0b86 0x115c3df484f8546 0x4fc0be485188aa)))) (q (q (q (w 0x1d0a42ac19910a7 0x181242bc45508b6 0x6fc11185ef0d6e 0x2166139825c8c0b) (w 0x8b242dc24f0add 0x81c2d0485d8486 0x1854310485f8406 0x218e162829710c3)) (q (w 0x1442432c199054a 0x155429c486789ee 0x21ae27b84e490d3 0x21b635e86bf0ce1) (w 0x52437c4cb0b01 0x171435d48718ec2 0x21d6141811c90e7 0x189c43bc6770ce9))) (q (q (w 0x191634f864490f3 0x1832323c6770c8d 0x21cc2f145bd8b7a 0x183641584748bc7) (w 0x21ce35e86bf0c45 0x186a43dc6c90cc1 0x1afc30b487d8b82 0x1992440c5e510ff)) (q (w 0x1d9400a487d90fa 0x220e43d86ba8ecb 0x17d23bfc77f0029 0x3540df85cb0d3a) (w 0x172e36685aa81ab 0x108a366c84d0c21 0x1802426c447065e 0x11943d545bf8b7e))))) (q (q (q (q (w 0x118c3a048858e7e 0x182a442c88508ce 0x18942be460b8d92 0x22263058620910f) (w 0x1704307488b84c2 0x125c24c859e911b 0x196e35a865a911f 0x224e1f588918bce)) (q (w 0x1ac432bc6c90cad 0x225e2de85e6912b 0x1b3a3abc7570029 0x18062d586010d3e) (w 0x1f32301c5c30c05 0x226e3c2889984e6 0x1e5244ec44705bd 0x19ba44fc78507ea))) (q (q (w 0x1afc35e48a18cae 0x17062e085ea9147 0x6fc30986b90be1 0x1f0c3b081d08c27) (w 0x229631682d28ec3 0x229e24b84990b41 0x16ee0df85bb0bf1 0x17e6169823d107d)) (q (w 0x161241fc0c70841 0x155429b48a98aaa 0x22b624184e69157 0x190e33786c90c85) (w 0x1602331c6bf0cc5 0x13043e248af8aaa 0x140c28b48b18f92 0x22d6449817e9167)))) (q (q (q (w 0x1cd245bc33b0839 0x1caa45cc2a50546 0x184c13e48bb8546 0x1d7400a427d8fe2) (w 0x115c22d87408c27 0x22f623d874a8ebb 0x91c06f48bf8e9e 0x230e22481689183)) (q (w 0x231624984990a69 0x14620f4c1b703d1 0xc4c26948c783de 0x1caa464c5170a26) (w 0x1b42465c7490256 0x17ae2f586d18cee 0x233624a84990b05 0x233e03084e90911))) (q (q (w 0x23461c784c30631 0x234e101820b09d1 0xdfa346c6c90d19 0x7ec14d48d585f2) (w 0x1ad435248d78556 0x1a8636486a08d4b 0x72c14746c98c42 0xd641a148d9838e)) (q (w 0xb1246dc421084e 0x1ac246ec59510e6 0x125c28548df8c2a 0x238e31082c491c3) (w 0x239616288610531 0x17bc473c6b70b59 0x15ea474c1bf000e 0x10142be48eb8972)))))) (q (q (q (q (q (w 0x23be29f875091db 0x852351c6bf0d45 0x9cc40248f183f6 0x23be477875291e7) (w 0x16b62d785ad000d 0xdfa2d7c30d05f9 0x14fc29548f58062 0x98441c857e91ef)) (q (w 0xe042d7837c9073 0x114e1e884528b5f 0x23e613882730e2d 0x187247dc38f05bd) (w 0x14fc2ca45c38b86 0x23f613887068c3b 0x12a2476c27511d9 0x124c24348ff83ae))) (q (q (w 0x1842764487837a 0xce41c0490180be 0x16c02e84ec9207 0x241e22b87aa920b) (w 0x242622c88510672 0x14a2485c4f709cd 0x14f42cf490d8a7a 0x239615188e4921f)) (q (w 0x14f4488c29f0b45 0x245627b859e9227 0x149a48bc21f0a59 0x110c44e45738ae6) (w 0x241a48cc41d113b 0x222412f490788b2 0x13bc487491b858a 0x1a7c348490f8a4e)))) (q (q (q (w 0x1694128859e8d23 0x247610f82988d3f 0x1a3a48fc1fb09b9 0xf4c1dd468f8d7e) (w 0x248e1c7837e9243 0x1b92492c4ef0b49 0x170c14b4927834e 0x24ae26185109253)) (q (w 0x1942496c3d70b49 0x24be31686518d6e 0x18ea498c4b90945 0x14fc3de463b8d6e) (w 0x24d619c84269267 0xdfa49bc4b90b01 0x1ad4340493985e6 0x1ad602c837c8d03))) (q (q (w 0xb7a49dc3590841 0x93c2b6493d87a2 0x15f249fc5810b12 0x243c26c494187f6) (w 0x251629e85809287 0x251e13684b90b11 0x16042c281f109a1 0x252e34884dc9293)) (q (w 0x165a37fc6ff0029 0x18b22e2c5c50d76 0x18b6169800711ce 0x239e10c821d11d1) (w 0x25362cd82510add 0x24fa0e0c1c10029 0x16924a7c5810932 0x4d43924951853e))))) (q (q (q (q (w 0x124c24249538f7e 0x25560308380890b 0x255e22383350845 0x10844acc3d70a69) (w 0xce41bd495b8762 0x16040f8858492bb 0x24ee49d842692bf 0x258623280e702f5)) (q (w 0x210a4b1c4af090d 0x1b1c23949658a7e 0x25a633186ca92cf 0x10bc4b5c5ab081e) (w 0xc8c316496d88aa 0xc3425a496f863a 0x120c29a49718626 0x1074030834292e7))) (q (q (w 0x14cc2b549758842 0x221c16249778492 0x142e1b0850a910f 0x171620785c50cc1) (w 0x198625c853d0af1 0x11601383110089 0x18b24bcc4c10a31 0x16aa4bdc3a5073e)) (q (w 0x12e428c46cf8d9e 0x25fe13d857f12fb 0x11da417c82f0cc9 0x4ac0bd482b9056) (w 0x39c1fb88929303 0x18435a498392c2 0x1b2e36585aa8d6b 0x2042d585eb02f9)))) (q (q (q (w 0x16e430f86408bd7 0x13924c2c0070656 0x1b3412f498789fa 0x2236446865c9313) (w 0x97a4c5c83102f5 0x20ac0bd4897912e 0x3d4449817a9057 0x263626284b29127)) (q (w 0xe1c23b498f83c2 0x16ac368865c9323 0x20824c9c3eb0da3 0x10fc4b348319062) (w 0x265e35f86ca932b 0x10bc4b346bd8d7a 0x18d631a82d29333 0x74428681e31319))) (q (q (w 0xb14439859683c7 0xe02439c2a50342 0x143c2c0498d811e 0x266e49b84a28a1f) (w 0x264a32ec6770cb9 0x170c369499381ea 0x18424cec5ab053a 0x6844b346118c56)) (q (w 0x161e1438586933f 0x26861be802d06f5 0x19d433b86c30b2d 0x1b0e15582988ceb) (w 0xbf24d1c61104c5 0x16224d2c37b1342 0x3d40bd49a7850a 0x26ae36883e69353))))))) (q (q (q (q (q (q (w 0x1544319866d0d55 0x9942c249ad85a6 0x12cc0f58588935f 0x78425949b18992) (w 0x14da4dac4c91367 0xb4a4dbc559044e 0xcc17d46318c62 0x26ee25889b98966)) (q (w 0x185a4dec2f9096d 0x265e14d8617932e 0xdfa4dfc4c10b01 0x15542cf49c18056) (w 0x7dc18d84e89387 0x271e09f829c938b 0x16524e4c3311349 0x89c29c49cb8a7a))) (q (q (w 0x4fc20949cd8ab2 0x18ce31982d2939f 0x14d429d82490add 0x1ace359857893a3) (w 0xb4a4e9c4bf0945 0x19dc332492f925e 0x275607a825e8ccb 0xf724ebc07102dd)) (q (w 0x185c14c43dd81b6 0x2766221859e8c2f 0x139c27280630681 0x1b1e363847493b7) (w 0x25a62d589690821 0x8024eec2e906dd 0x130428849df8406 0x230605f88c093c3)))) (q (q (q (w 0x8c2242c1bd0909 0x6dc0f342318376 0x15ae24c856a83cf 0x12222b6c4990ad9) (w 0x6e41004489837a 0x8ce0dd82328403 0x8ba2b4c4990ad1 0x6ec116422f8376)) (q (w 0x216e24c885a845b 0x14222b7c4990add 0x12542684509892e 0x135624a84d489a3) (w 0x134a286c4970a19 0x6ec42e44d3892a 0x25de24c897690bb 0x277a4a6c3d71299))) (q (q (w 0x123425e49df8376 0x15462488550897b 0xcaa196c2c90659 0xb24194432b8592) (w 0x12fe24684be8653 0x153a2a9c4910aa5 0x6cc111454f8922 0x13d624784f48447)) (q (w 0xeba279c48f09e5 0xb2c1d543af8596 0xeb616583ac8757 0xbc20eec1af03b9) (w 0x6d423f42f1858e 0x11f60da847c88ff 0x2342240c1b50901 0x118441048d185e6))))) (q (q (q (q (w 0x215622d88549043 0x9f2302c1b30c09 0xb244c2427d8ef2 0x233e0de88ce930b) (w 0x26624b7c2c912dd 0x116c4c1499988aa 0x25ee165897a9307 0x78a415c45b1055)) (q (w 0x16dc00341e3801a 0x16e62dc80068b6f 0x1a2d8c5b1000d 0x16d400345b38b66) (w 0x16d62f781be800f 0x6fa2f7c5f1037d 0x17d40df45f18be6 0x6fe2fb81be8be7))) (q (q (w 0x16aa169c62f05a5 0x1afc2ee45ab8da6 0x177e33b85de8bbb 0x19ea2f0c62b0bc1) (w 0x1adc31b45f58d6e 0x173635b85cc8bef 0x17ea2eac6b70ba9 0x1ae433345fb8d6e)) (q (w 0x16c635c85b08c57 0xb4a2f7c6b90bdd 0x1abc2d942d38d72 0x17c635785f08b67) (w 0x1a317c6af0c61 0x1a742f940078d3a 0x172633685c88be7 0x17622e9c66d0ba5)))) (q (q (q (w 0x19b431f45d98cda 0x18de33686528c63 0x16da31fc66d0cd5 0x19b431945b78cda) (w 0x182630f86088c67 0x522dcc61f0b71 0x71400a41b7836e 0x6f60de8014838b)) (q (w 0x520d6c1ad0029 0x6ec00a41b98372 0x70e0e180148377 0x5230fc7590029) (w 0x1ce400a46538ece 0x19ae3b580148ccf 0x52336c7770029 0x1dec00a46778ee6))) (q (q (w 0x1a763b780148cf7 0x74200ac6dd0029 0x440e8400d801a 0x4e00981d08023) (w 0x11f20e8c2cd08fd 0xb34240447d859a 0x74624581d088ff 0x11fa23ec48b08f9)) (q (w 0x124c244447f8916 0x12261e989768903 0x26a2357c4991299 0x17c46746b788ca) (w 0x1afe0cb89828d73 0x78a369c4651325 0xb841bd41e3892e 0x1ce60f2822c8dbb)))))) (q (q (q (q (q (w 0x14623acc32113b9 0x1d9e47081c709a6 0x6ea361c1350d85 0xb123b5c011001a) (w 0x33429b476f8546 0xd8428b47738772 0x1dee25d88408eef 0xa62467c8350c41)) (q (w 0xcdc211494d854a 0x260e095829892ef 0xcbc4d249938546 0x2776308825e9353) (w 0x14ea4acc3d112b1 0xd124f1c53707a6 0x27961bf837b00ba 0x279e2d1820b0a11))) (q (q (w 0x5fc07980ed0b71 0x165c441841293d3 0x220e1558435026a 0x19fa4f5c557137d) (w 0x16e432a49ed8b72 0x27c6417841293df 0xb124f9c6bd0b29 0x233c16249f58c52)) (q (w 0x27de2778516919f 0x17400482fd06fd 0x165202ec9a5068a 0xf4c2d149f98a46) (w 0x27f6103850c93f7 0x280627289ff89da 0x25ba501c0e907d1 0x1a22502c2eb05c6)))) (q (q (q (w 0x13dc4ed4a078c66 0x13cc31986989413 0x17bc34384bc8d33 0x27b64f6847c9417) (w 0x28362dc863905e1 0x15844f3c9e70b3d 0x28462b0859e941f 0x26ea500c3391401)) (q (w 0x14f42c24a138982 0x15aa50bc26d142b 0xc844b54a1984a2 0x167c50c85a492d7) (w 0x286e27a84d89433 0xb7a1d6c92f0759 0x1a6a497c44d089e 0x6841624a1d8b76))) (q (q (w 0x13ce34b84f2943f 0x14a2510c4c30961 0xc342884a2388f2 0xc4c2894a25861e) (w 0x120c4e84a278a2e 0x28ae24184e49453 0x15e42bf823f0aa1 0x28be2ae8536945b)) (q (w 0x28c61a7834b06dd 0xdbc02780190b71 0x2d41d74a3386e6 0x195251ac3e707d6) (w 0xfac05a83af1466 0x52c2114a3787ce 0x28ee25e85789473 0x19a631786690881))))) (q (q (q (q (w 0x28f627c833509c9 0xdcc1b7804f0659 0x29064368472947f 0x108a4fac9f50cf1) (w 0xf40fa4a43867e 0x291e29e8536948b 0x292625b830f0965 0x33a306c60d02f5)) (q (w 0x32c1dd4a4b81ae 0x3c1dc4a4d8846 0x13bc28d4a4f8682 0x294e17483e694a3) (w 0x165252ac39d07cd 0x12e45284a578aea 0x296618d842294a3 0x32c52dc3430845))) (q (q (w 0x29764ba83bb001e 0x291a52fc4c310cd 0x244c1624a4788f2 0x9b41624a619086) (w 0x29960fb829694c7 0x299e224844505bd 0x1394276836113f9 0x9b429e858293fb)) (q (w 0x18a445182c50b2a 0xe0c23a86790ce2 0x2512338c4c112f2 0x19d423a4945898e) (w 0x79a33ac43f0556 0xc6c4a14a698066 0x250e2108423073a 0x29a62598a690961)))) (q (q (q (w 0x29ae162826d0b09 0x26c42c4826914d1 0xe5428842698966 0x3b41f64a6d89f2) (w 0x13e42724a6f874e 0x29ce26582de94e3 0x13b4280805f0401 0x131c2584a7589ca)) (q (w 0x29e61eb893e94ef 0x24fa53dc4c1137e 0xb1249fc2d70996 0x29f61528595142e) (w 0xb12526ca4d0839 0x5342104a7f854a 0x2a0e26082689503 0x2a162b182810b05))) (q (q (w 0x19024c3c335130d 0x28fc03b807d0b72 0x28fe1748a6f06e6 0x2a1e2e586a50a4d) (w 0x1612544c4b9094d 0x9442b64a8b8502 0x2a3e15985a4951b 0x13342894a9189fe)) (q (w 0x49254ac4f71527 0xc6c2754a97807a 0x2a661c1851889d7 0x294a54dc6a30d95) (w 0x1b463688a538746 0x14ea545c5591515 0x22744e14a9d876e 0x19c61528670953f)))))))) (q (q (q (q (q (q (q (w 0x8b2550c20b0b45 0x2a8e12180c904ca 0x2a961b0835b0839 0x27a553c35d05bd) (w 0x14142d04aa980da 0xb7c28189c29557 0x1dce3b98534955b 0x9a2557c0b10b6d)) (q (w 0x17d42da42698906 0xc6c36e4ab188fe 0x21ec1f3840f0dbb 0x13e416f4ab38cae) (w 0x2ade1978a4c956b 0x261431c82cf05e1 0x8402980b10b72 0xfa41f3840f0822))) (q (q (w 0x2ae610382008c73 0xcae452863b0655 0x18ee1eb83d3108d 0xb7a501c3f71405) (w 0xb6c55b4a0f941e 0x227450882de956f 0xcae029832a9423 0xbc255dca670845)) (q (w 0xbc61f483e70042 0xdf231cc3a30c71 0xcf4276805b80b6 0x29c61988a70957b) (w 0x5fa55fc2d708a1 0xe8c5594ac181ea 0x2b0e11b86049567 0x153a562c3b505bd)))) (q (q (q (w 0xdf2563c6330d56 0x155c29a4ac9867a 0x35c07f811e9597 0x2b3e198837a959b) (w 0x146247dc38b11f5 0xb7c1c78ad18996 0x9a6260826895a7 0x14d24e4c2d51391)) (q (w 0x3d44104ad58762 0x1d9e1ad876695af 0x145a56cc2450459 0x14f429c47678ece) (w 0x20de41b857e95b7 0x19bc32b887b0c71 0x131c2c0463988e6 0x2b7e1d9842095bb))) (q (q (w 0x26f2570c1fd09bd 0xedc54049bd83ca 0x79417c84b49503 0x1ace359847695c7) (w 0x2862572c53d0a55 0x1622573c2db0a06 0x29da574c4c90516 0xe0c41e4a7785e6)) (q (w 0x2bb61af82de95d7 0x2bbe26482850b05 0xfa2578c0db023d 0x51c0c64af38746) (w 0x2bde1d183e695eb 0xa6a57cc53f110d 0x158c2c24afb90fa 0x2bfe308826095fb))))) (q (q (q (q (w 0x6da580c1350821 0x1e5a581c02f018e 0x352582c71f087e 0x4541e5823d015e) (w 0x21ec162815b0822 0x19e433786290bc2 0xf2c2fc40af8546 0x3560ae815b06a6)) (q (w 0x1e5208ac1470ead 0x120c276423d84f6 0xe041c683448797 0x17e615585968bc3) (w 0x181208ac1490229 0x4ec2dc4b07816e 0xab41624b09826e 0x8fc2ca4b0b84f2))) (q (q (w 0x16da586c2ad058a 0x13d2587c139027a 0x9dc1624b1186a2 0xe544594b138542) (w 0x4c0088756962b 0x168a58bc00d0f16 0x22844144b19848a 0x2c7602789849637)) (q (w 0x10724b1c51d12c5 0x22d258fc4230196 0xa9457c48b581ce 0x2c8e18d83749643) (w 0x5c258bc78b162d 0x27fa592c16d017a 0x5f24ffca2b0906 0xb7a593c12d08c2)))) (q (q (q (w 0x2cae4268b2985e6 0x1c6a596c3930e99 0x22742104b2f8556 0x29e653c85809663) (w 0xdea599c21f0a51 0xd7c55e4b35871e 0x12e40e98838966f 0x246a41cc4b1096e)) (q (w 0x2ce6151891b84e2 0x2a9a59dc0c50375 0x2a9e213842307a2 0x14ec29a82490459) (w 0x9c444582c4967b 0x7bc0f3488b8546 0x1b9a59fc4b1096e 0x6843844b418726))) (q (q (w 0x2d1606b81209687 0x246a5a3c47909bd 0x24446a4b49843e 0x2d3618985889697) (w 0xa6c0df81f90b6d 0x13b455c84e4969f 0xcbc553837a96a3 0x115c3724b5385aa)) (q (w 0x2d563ae8907011a 0x16141ed825301bd 0x9b444d88fd0242 0x1e14428818d0296) (w 0x37e3ae82b908ae 0x8743108615169d 0x37c47282c50432 0x1c9400b819f0546)))))) (q (q (q (q (q (w 0x1e6c3e088710f0a 0x4a40a581530ebe 0x21443ae818d0572 0x2d1a06fcb5508ae) (w 0x1f1431084b70d1a 0x222c15181d7058a 0x1f1c18d819d03f6 0x241c42883810672)) (q (w 0x23f20cecb5508ae 0xe3c378425388ae 0xa7c5a4488b8722 0xf541d8816b0f96) (w 0x222c53382df0842 0x52c1bf8b530342 0x1c1c129819d0e4a 0x1d74081802f0062))) (q (q (w 0x241c0708b5510a2 0x2a9a0cec4570f86 0x94e1c0837d061a 0x1e12445c33b02a6) (w 0x222c438810b033a 0x21443ae89070f86 0x37e06f8b5508ae 0xdfc13081d312e1)) (q (w 0xb7c34982f30c22 0x11e424283d709be 0x1f3a085c53b0a72 0x246c39282a50896) (w 0x42c3e5821f1672 0xc6c19c87c703f6 0x108449d81a104e2 0x1f0c3c28707084e)))) (q (q (q (w 0x3fc06280c7120e 0x54415c818d01c2 0x21443ae8b5501be 0x76447440df88ae) (w 0x67610f852a8217 0x14aa445c4ef09d1 0x87c12e48e58d46 0x24ee1ad85169237)) (q (w 0x2ce6166848b11d1 0x125424b85130fd5 0x2d261078296968f 0x12da546c59b1519) (w 0x108a016c02b005a 0x43a5a7c14b0896 0x94a5a9c009001e 0x242642889071212))) (q (q (w 0x137241dc3fb1075 0xf441dd4b55924a 0x2d6622b87c896af 0x13bc44c88b10a25) (w 0x137c26e82c508f6 0x186430a86910c42 0x226610f818f052e 0x248428280c113ad)) (q (w 0x112c2d184210b4a 0xa8c3e78725034a 0x1f2c44c829f054a 0x141406e89d69133) (w 0x169454083d30aba 0x69422585a30842 0xa7c15187250346 0xb1449388fc81bb))))) (q (q (q (q (w 0xae43c280df031e 0xbd449148fd8eba 0xedc16f88711247 0x85c23c853b12b6) (w 0x1854346829709be 0x7ec44c88fd0c42 0xcbc19d89090f8e 0x61c3e182530636)) (q (w 0x241c0c182b90f0a 0x1d7406f885116b2 0xa9406e87ce91fb 0x1f1c0fd889911fa) (w 0x242418d832f0676 0x2d643e1878504a6 0x60c0c382b9120e 0x376428875d01be))) (q (q (w 0x37e16f83b11661 0xb5c22189fb1661 0x37622b80dc8307 0xa5a0c3c4c10965) (w 0x1d923aec2190552 0x1f5a428c0ff0206 0xc3c17e489988f6 0x4c4068815a91fb)) (q (w 0x4c623d852881a3 0x1612483c4cb0a21 0x14dc29a80cd10ba 0x13b2493c5551213) (w 0x1b624ebc4e706b6 0xdca4fdc6e30102 0x180410a4b5985d2 0x2d76040883296b7)))) (q (q (q (w 0x1c8a5afc0f507d1 0x1cba5b0c73f0256 0x139a5b1c74d0256 0xba41ba4b6589f6) (w 0x16aa5b3c7b70ff2 0x2da615289299252 0x1fbc008800d0cd9 0x34008866696d7)) (q (w 0x2db63a380130e8e 0x216e29b89e310b5 0x14645b7c35f11c1 0xbe401a4b718a26) (w 0x2dce52482fa806b 0x12ca5bac483096d 0xf441dc4b778906 0x24b6496856a96f3))) (q (q (w 0x1064550caa10b3d 0x24b42b444198912 0x10bc21887348ad3 0x2dee27b8512925b) (w 0x2df62dd867f03a1 0x1f7a5bfc32106dd 0x24b64968727087e 0x1ffa499c9330f71)) (q (w 0x14fc2a1877d0ef6 0x15542d04b81891a 0x2e1617487829707 0x25ea5c3c47b0f19) (w 0x14225c4c323063a 0x12544dd450986c2 0x14242d14b8b85b2 0x81c5b645098b42))))))) (q (q (q (q (q (q (w 0xd7444e8450971b 0x108a228c3d7125e 0x16825c7c33f029e 0xb6c1cc4b918566) (w 0x21c04586669727 0x12c418688c6972b 0x47a5cbc4cf0966 0x11442d24b99807e)) (q (w 0x130428944518b42 0x2e762828a269737 0x1b625cfc0dd0d8d 0x2bc4b34ba1872e) (w 0x1cdc218813508ea 0x552057c19f0e8a 0xfd43a04ba380c2 0x1d4428984b90d66))) (q (q (w 0x2844221859f0a7a 0xb7c0cf80af0e86 0x1c6c36c839501ba 0xe0c5d084510566) (w 0x14b2057c5050e8e 0x158c2c04ba18d4a 0x2e9e2668518974b 0x87c45f8a9b0a51)) (q (w 0xa14259873b0e92 0x2a542c4848103d6 0x15543a7853d099a 0xeb254dc95f01ba) (w 0xd4c069830707ee 0x56c23a8473043e 0xa6458080d102ba 0x185443d85dd10ee)))) (q (q (q (w 0xb1431086230c4e 0x1d0c38d82a3026a 0x168c214889d125e 0x1bec39d80dd0342) (w 0x9b412582890502 0x158c3a2873d0e8e 0x158c5d285850996 0x104a068ca9b16da)) (q (w 0xe5c16f40d38642 0x19664518658875b 0x14da54dc2b10b45 0x2e962708909135e) (w 0x1d0a5d4c1fb09b5 0x3c5a84bab885e 0x2db45d6c1e1045a 0x120c29a853b0ab2))) (q (q (w 0x2ec64d88b6c975f 0x2cda5d9c4830ab2 0x2cde19e8a2b0906 0x249c11389b516d9) (w 0x199c19e8b3713fe 0x2ecc29b89bf019a 0x2b1259bc2f90906 0x7fc51586670662)) (q (w 0xbe43a38b37040e 0xed43334ac585e6 0x13b44eb833d05be 0xbe42418747158a) (w 0x13242594ac585e6 0x140459bcbaf16da 0x156416f83311456 0x1d1c56285350aae))))) (q (q (q (q (w 0xcaa280c2f30906 0x103c20883f107f2 0x1aec32b887b07ce 0x5bc38d84350b22) (w 0xedc065874310ae 0xe743a087450e7a 0xfc655e86668657 0x14f42b782510655)) (q (w 0xfc41db80c10ee6 0xd7c27e875313a2 0x28ac277836106c6 0x1d1c16d83470662) (w 0x1d441b2848309ae 0x1c6c14f816e8183 0x267443f8135052e 0x7dc02f80550d96))) (q (q (w 0x215c333833d09da 0xec41ea83b50e86 0x120c4f1821712b2 0x13145d684b284a3) (w 0x13b44ff820716da 0x15e2195c4831456 0x1c6c25c86c311be 0x71c102816f14d2)) (q (w 0xd1e10b820113be 0x12cc30881d310b1 0x2db42c884c50d8a 0xd1c2738b6509de) (w 0xcf410b842f07ea 0x5bc38d43478e76 0x1434441820d0416 0x29a21f8c75309de)))) (q (q (q (w 0x22b410081c709aa 0x8ac064834707e2 0xcac18d833d0cce 0x156c3a188570ea6) (w 0x211c29e855f07b6 0x25644f182510a6a 0x14043a880c105be 0x1d1c17c82f30e82)) (q (w 0x802060c2e10906 0xc3c17d425180c6 0x8ac12881c714d2 0xcae06084830016) (w 0x13541a3c1c70401 0x138c1a083570a2e 0xcac33382f71376 0xfc624180c100c6))) (q (q (w 0x4a414b816f165d 0x80c365899d10fe 0x1d4c1a38b6d040a 0x14d42af83db0ab6) (w 0xcd416f89590762 0x199c17b888507e2 0x30424187470656 0xcae10b806303ee)) (q (w 0xd1e17d800b0771 0x199a1f8c2df066a 0xb5417b89db076e 0xcac29d89e307e2) (w 0x120c3a384e300c6 0xcfc333432b8182 0x1d321fcca4f076e 0xfe44e884e389ee)))))) (q (q (q (q (q (w 0x3043a382d705ee 0x120c19589d709ce 0x164600582fa8a03 0x26ec0e38b6509a9) (w 0x156c2c8866703c6 0xcfc1d885350abe 0x140416f84e70182 0x120c3a3832b13ae)) (q (w 0xd0400482fa8b23 0xcac4eb85010b22 0x2742195c0c10906 0x120c16f834709fa) (w 0x9d42178872868f 0x91c39d81230df6 0x1d4c0f182270486 0x13b4515820709de))) (q (q (w 0x138c24189e305b6 0xbec0138031068e 0x1d4406087470e86 0x78a1a3c32b1456) (w 0xec429a855f0ab6 0x28f43a644e385b6 0x1d1c17d84e305be 0x13b451582070182)) (q (w 0xd1e1a384830656 0x180410a80a313f5 0x13b40fb890500aa 0x2214188830d0656) (w 0xd1c52481d30182 0x120c5a840558906 0xcac02a8b50868f 0x81c5d840558906)))) (q (q (q (w 0xbdc1fc8a2b09da 0x155c060848305aa 0x2e3217bc0550ab2 0x26ec4eb8a2b0992) (w 0x1d1c17b82df07e2 0x15642ab80c10906 0x81c59b42f780aa 0xcae02a84831456)) (q (w 0x29a4019822b0ccd 0x27843a643f18966 0x275c195835706b6 0x15642ab874705be) (w 0xfc2195c48300aa 0x131c5d88483038e 0x156417b853b0656 0x242217bc0550906))) (q (q (w 0xcae2418537044e 0x14dc06689af0459 0xbdc19584830a6a 0x2e9427642f780aa) (w 0x15417b81ff09ce 0x99c2c4432b8906 0x155c16f84c71492 0x2db40ff89d70656)) (q (w 0xbdc3a38227136a 0x8b2133c48300aa 0x15417b800f0ab2 0x120c133890904ce) (w 0x275c1fc426780aa 0xbdc00480c109da 0x120c13389e30a76 0x3040ff8bb08183))))) (q (q (q (q (w 0xbdc13385370ab2 0xb7a02ac48300aa 0x27fa060c4f90986 0x157406084d505aa) (w 0x89c29b89e30ab2 0x7fc5158b3f16da 0x7bc3a3800900c6 0x1544138483096e)) (q (w 0x802133cab903ff 0x1d3217bc1ff0396 0xbdc1e9856f0982 0x199a195c055104e) (w 0xfe606683f18e72 0x7fc1fc832b0a6d 0x120c25b82f70b16 0x8ac59f432b80aa))) (q (q (w 0xfc625b83f10016 0x1d4c3a680af0a2d 0x2db41f8853b0656 0x7bc0ff826705ee) (w 0x1544138483096e 0x99e356855083ff 0xfd413a80e91071 0xbc01281230df6)) (q (w 0x1d0439d84b7167e 0x278c1138243048e 0x2d94060875116da 0x7bc3a3874d0982) (w 0x139c02a8827096e 0xdf202ac48303fe 0xacc2d441ef8672 0x211436741ff925e)))) (q (q (q (w 0x4d44f8424788f6 0xfd41fb871684eb 0xcae202870685ef 0x8c21f8c4050df5) (w 0xfe61248533019a 0xcae17b832b0f99 0x1d3a038c36300e1 0xd1440d436380aa)) (q (w 0x13345b844e385aa 0x126424a85808a03 0x16460cc86d88a67 0x16e2300c0d9024d) (w 0xb7a361c63500ea 0xa2430046c58ace 0x3fc08187568e73 0x21161eb8a8c9073))) (q (q (w 0x2e52285c4970a15 0x41441c4857811a 0x21ce2ad89d89073 0x1daa441c461139d) (w 0xe3c483476b8026 0x237e2328b5e910b 0x1ae24e7c45d15e5 0x117c3ac46b98926)) (q (w 0x214e23088528eb3 0x24fa4ecc45f14a5 0x1194537493f85b2 0x27c62328ac093bf) (w 0x2ce24ffc45b1059 0x125c0604a4f836a 0x231646289d08183 0x1b424e8c491158d))))))))) (q (q (q (q (q (q (q (q (w 0xb740c146d188be 0x7fe0e681fe8307 0x26a2280c1c70a01 0x6bc08549a985aa) (w 0x1dee246877a8217 0x2e0245ac4651169 0x11944f44a538a82 0x28fe2338a3e93d3)) (q (w 0x280a31cc4550c71 0x117457b445788ae 0x25ae22f896a9407 0x14da22ec45d1565) (w 0x10822b7c9e30ade 0x120c4dc4a6f8852 0x11ec25249b9904e 0x2ace19c8252951b))) (q (q (w 0x144a55cc2e9094d 0x1ffa560c495092e 0x1352562c7bd05d2 0x128a563c4b31492) (w 0x22744bb4af38a3e 0x944272497781be 0xb9c4bd425189ce 0x139c4eb850c95ef)) (q (w 0x2cde15a85a2965f 0x3400880130cf5 0x2dcc25b47f38fe6 0x2419e85ae9673) (w 0x1f2c29f87ce96bf 0x2dce19084de96e3 0x2aaa5c0c3a30a4d 0x6f22b4c5050ad2)))) (q (q (q (w 0x124c00680110026 0x2e5600981b6971b 0x20222b6c3d30ad9 0x1e525d2c80d0a7e) (w 0x3942dc4bad8a7e 0x29be1ce8a6e975f 0x187235ec6bd0c39 0x14aa436c47310da)) (q (w 0xba439f4bb194de 0x28de1748a369767 0x1d2a5dac3391349 0x97a02ac74f00aa) (w 0xa145c64bb7843e 0x2e5c0f34bb98502 0x2eee59f82fb1672 0x4c008800d0d39))) (q (q (w 0x340dc47e78fce 0x343094bbd8026 0x184e3d880130022 0x29a25dfc12b0e4d) (w 0x15542c14bc18982 0x281e50384be9787 0x1e3a5dfc13f177d 0x3400a4bc583f6)) (q (w 0x1c6a5e3c0110026 0x19aa5e4c135027e 0x1f8c0088013001a 0x2dae0098b6a8fc7) (w 0x2f2e277831b09b9 0x2f363ca81d70ff9 0xdd25e7c3930a31 0x14525e8c2e90102))))) (q (q (q (q (w 0x8741314bd38726 0x6725ebc0b117ab 0x1824356419d8746 0x182611d82230a9e) (w 0x1efc392844b0b45 0x3c1164bd98f9e 0x2bee57d841297b7 0x165429f854b1561)) (q (w 0x18cc58581be9563 0x228c558843b08d6 0xff42d586cb0c52 0x10dc3194ab18802) (w 0x2f7e13d8a1e97bb 0x18d2156c2ad0b75 0x26425f0c43b086e 0x10ec5ee49918802))) (q (q (w 0x14fc2a58b7c97bb 0x2f8e184857896fb 0xb7a5f2c06702cd 0x2dc45994be79492) (w 0x22c46a4be98f96 0x1efc540872491ab 0x2fae214842f087e 0x2c7a5f6c69109b5)) (q (w 0xb459c4bef8672 0x2fc64d08870805b 0x20d435d8a5712cd 0x26442dd8be117e7) (w 0x20d43378b0b058a 0x20d45f988e297eb 0x20d43108bf491c7 0x2fd619c89a097e7)))) (q (q (q (w 0x2fde043833b06f9 0x160a5fcc13b0b59 0x17c42794bfb8982 0x17c6144858489e7) (w 0x2ff622d8199119d 0x2fac211814f17e1 0x2fc621787bf0852 0x2ffe27c833109d1)) (q (w 0x23ea600c4fb0ec1 0x300e3e1897913d6 0x301646a833b10e1 0x301e30b825b1315) (w 0x302629d89e30771 0x302e06e832b1079 0x18b2606c0f10b59 0xf3c0568019060e))) (q (q (w 0x11d42ca83530092 0x56c0be817b08e6 0x170443b86bb02ba 0xa6430d86150bbe) (w 0x116c155812b087e 0xac415987608093 0x56e2628b7a815b 0x14142d28a27125d)) (q (w 0xf3e29e88ea86a7 0x146230dc26d17f9 0x227218ac317062a 0x108c3df48eb944e) (w 0x257a607c129027e 0x10c45804c118aaa 0x154e1e285529827 0x5bc2d481a900e1)))))) (q (q (q (q (q (w 0x2fc0e5824902d6 0x8cc117800f0192 0x6a410680708467 0x32405f816b02de) (w 0x14c41fc8b3d001e 0x1c611985a30b4a 0x2672106c53d1229 0x1b3448d42338286)) (q (w 0x15542d143f98f96 0x305610f86168d9b 0x1b1a60bc3210f55 0x3c40bf4c198862) (w 0x4dc09d85ad00f6 0x27fc60385b50b82 0x2ff2603c19917fa 0x1622603cc0704de))) (q (q (w 0x241412948b19162 0x306e19c8b5102a6 0x85425481fb08fd 0x173407d80190042) (w 0x86410e85b50bea 0x75c12e82611236 0x2fa45588964983b 0x10bc2cb4ab18f96)) (q (w 0x306c28b87bf09de 0x1efa5f4c7c30726 0xc6c1ce814b12da 0x40c5a88b3d031a) (w 0x2eec004800b0112 0x135c558848317d2 0x1a9441a86bb0f36 0x1c1c0c786e50f92)))) (q (q (q (w 0x1f14162819f0e4a 0xa943148a1f183a 0x180c30885cb0d02 0x5cc06e87cf0b56) (w 0x1f3444d87c10ebe 0x305a558c7850576 0x14c28b81450726 0x7445d484df09de)) (q (w 0x8742da85f50baa 0x2da43ae829b043e 0x307455887c703f6 0x287c3e486e5033e) (w 0x170c340868f058a 0x1b2c31486030c22 0x1f0444d85ab0b96 0x1f3c15287850ebe))) (q (q (w 0x2ac606e82bb02e6 0x1efc39283391471 0x28e6214842f087e 0x30725ddc387097d) (w 0x18a45354be98586 0xb845444a6b8b56 0x1f241c9837f0a22 0x165c27786e5011a)) (q (w 0x20d435d82a51472 0x12fa51cc5cb0d02 0x12fe25284a9060a 0x16b427682ed1645) (w 0x2f5c0fb81f90422 0x11fc10f891d16d2 0x17d434584bf08f2 0xb1413785b50b76))))) (q (q (q (q (w 0x20b432381d7054a 0x16ac2e186110c52 0x2a2626b85cb0d02 0x184410e8bd70c2d) (w 0x6845f44b238b56 0x1e6c51c87ab1512 0x15c40b9875f0f82 0x16ac308860303ae)) (q (w 0x28e63e285cb0d02 0x1eac25384b9179d 0x1b942d6807f003a 0x8542da804b0f92) (w 0x1f1c0fd875d0536 0x170c3408b231472 0x75c2d585cb0c06 0x1d7c3e0879b0f8a))) (q (q (w 0x9b44584a39854a 0x16ac31482a5058a 0xa246004a898f9e 0x1f244588b9b0516) (w 0x126c54481a10e0e 0x2ea2544c7cf1472 0x17d45cd81d109de 0x1d7410f85b50f92)) (q (w 0x2a243e381fb16d2 0x16ac36585c30d1e 0x28e424d875f0f82 0x131c2c44a398f9e) (w 0x37451c8ab09513 0x164a51cc2bb0f0a 0x2fe2523cba9148e 0x2f5e2da8ab1826e)))) (q (q (q (w 0x12fa5f4c0eb1819 0x2fe633f868b08fe 0x24a2600c40108e1 0x2f7c60e492983f6) (w 0x18a430186110d02 0x37a606c5ab0b96 0x13dc0a58a2712ae 0xb140cf87c90e4a)) (q (w 0x301c60649578f86 0x1f043cd87cd1136 0x30363c280dd0ebe 0x249a60bca1f1839) (w 0x160c25c84a508f2 0x172c34081d70aaa 0x2dec3e44c1b8f0a 0x16dc01084a70972))) (q (q (w 0x98c3e381f9037e 0x1f2c10f8929052e 0x305c136826f1836 0x18a430186110d02) (w 0x16ac2e58b2310fe 0x1f043cd86cb180e 0x1e140eb80dd0ebe 0x22b2603ca39181a)) (q (w 0x7dc0fd87c709ee 0x174c07d8019042a 0x98410c87c9037e 0x180c3088bdf10b2) (w 0x16ac5fe8b230c52 0x28e43c2875f0f82 0x3743c283f901ba 0x255c26f87c687f3))))))) (q (q (q (q (q (q (w 0x14c2fa87bf03a2 0x86447385b50286 0x1d0410782970536 0x2ff443f868f0c52) (w 0x1e6c28e86cb0b56 0x37451c875f0f82 0x2d224abc78503aa 0x1f2c10f86cb10fe)) (q (w 0x3743c283f912ae 0x301c3e6889b0f8a 0x13bc5cd87c887f3 0x120c3e381fb09b6) (w 0x1b2c347892708f2 0x255e51c80dd0f8a 0x14b2591c56111f5 0x11f42a9c5290aa6))) (q (q (w 0x16d42dd85f50d5a 0x83c12e4bdf84de 0x1a8c308829717be 0x24a436585ab10fe) (w 0x1f044ab87cb043e 0x28e42c587850ebe 0x249a4abc57101ba 0x255c1fc4c0d8906)) (q (w 0xf342a843f9980e 0x307420288ed133e 0x239c2dd80750d5a 0x246c14882150032) (w 0x2094340885904c2 0x16ac2e586030c22 0x25fa476c2a103ae 0x3ec3d584050726)))) (q (q (q (w 0x1b942e6807500f2 0x642da88e70f92 0x98410e8291042a 0x1d7c3e0879b10b2) (w 0xf3c25944058542 0x13d21e7c4830a6e 0x255e26f84db069a 0x85c14883cf0f8e)) (q (w 0x1d7c3e085bb0d36 0x1c4195499f8542 0x292425c892f0afe 0x1f0c24183cf0966) (w 0xfe41518725053e 0x1c651c889b0f9a 0x137c4ce8053155d 0x262403887c703f6))) (q (q (w 0x16d42fa81d1133e 0x10140e981d5037e 0x1a3c3018611104a 0x147436585ab0b96) (w 0x226c47687c50542 0x162c06e83f90f9a 0x1f043af87851472 0x7e411940718f36)) (q (w 0x150405a83ab0b6e 0x1b2c35185290a5a 0x2c4426e42338c6e 0x44c0d080531816) (w 0x2ac405880fb0b6e 0x8cc23e81fb133a 0x16ec2e985f50d36 0x246c0ea81bf0b6a))))) (q (q (q (q (w 0x16ac4c4868f0c22 0x1c43e5821f0d96 0x1d7c3e0879b11da 0x37451c858b0f0a) (w 0x226c3e683f90542 0x3ee49b84a480e3 0x1134225877308f2 0x8ce0eb85550d9a)) (q (w 0x1f2c1e7c2bd1235 0x172c30886810466 0xa7c06e81d70b56 0x24ba119c2a30e4a) (w 0x1f0c2aa86cd15ba 0xaf412e44058f8a 0x137422589249137 0x23b60a180530f7e))) (q (q (w 0x50405c8ae517b1 0x7ec4ce88ed0b6e 0x17d4356855308fa 0x7540df85b50b76) (w 0x1a3c3518611079e 0x1f2c10f86cb0b56 0x1f043cd8233080a 0xa7c06e858b0ebe)) (q (w 0x15c415187250542 0x28e43c283f900e2 0x11f42a1852880e3 0x16da119c67d037e) (w 0x8b21fcc07b00ea 0x13c20a4785819a 0x24962ad85a291db 0x2f9a4cfc4f70a2d)))) (q (q (q (w 0x243251cc4830ab6 0x13dc48585a108f2 0xa740fb81fb0f8e 0x2ff214ec87f0d46) (w 0x1c2486c7cf054a 0xc8457d4aaf8572 0x2434557874095bb 0x2b962418b38921b)) (q (w 0x13b4482805f04a5 0x1eac1528bf297b3 0x2fc45da876697cf 0x1b945ee839305fe) (w 0x1f043cd81bf0f92 0x1efc21f87250ebe 0x1f3406e88e3085e 0x2fc23b3c7cf054a))) (q (q (w 0x1f243728393180a 0x10bc3df843f0e4a 0x238c13c876717d6 0x1f343a0819901ba) (w 0x1d9e3e7890d054a 0x2f9a471cbdd037d 0x1d7c3e0879b0ece 0x1f343a0819901ba)) (q (w 0x1d9e03882b90f9e 0x2f842008be31079 0x1af441a86b10b76 0x1f043cd8199054a) (w 0x1f2c3e680dd0ebe 0x2fae15c874097cf 0x9e43b38b7117ce 0x1f3c03887cd121a)))))) (q (q (q (q (q (w 0xa0414287608ecf 0x1d841d889cc921b 0x13e426684cb05be 0x1f0c28b851909f6) (w 0x2dc62ab8584939b 0xc6c35d887b1105 0x132c27789a50b2e 0x1b941c98bcf0a2e)) (q (w 0xa9406e842f0ce2 0x132c2c4487b8332 0xe4c3724bb5976a 0x23ea5f3c071139a) (w 0x4a4242851712b6 0x291c14d8c0309de 0x85c30a868d1146 0xb1443286210c46))) (q (q (w 0x1efc0cc82a50f86 0x188e3e381fb10f6 0xb7c346c55715a9 0xe4c5e789a90996) (w 0x22c424d84850dca 0x1efc5f3862304da 0x1d9c3e787c310f6 0x1822311c7c90e82)) (q (w 0x10442ca83c50176 0x21fc33188a30532 0x10bc09f88530bca 0xec44d785388177) (w 0xe5c432c2df0aae 0x1f0c4e686e5072a 0x1eac04080bb0f7e 0x14743a081990c46)))) (q (q (q (w 0x1f3c15287670ae2 0x2ee038825701ba 0x1f3c152861b0e81 0x14642838a728c37) (w 0xe541d645078a2e 0x2dc4283c507075b 0x126c24289b70ec2 0x1f0c280861b1162)) (q (w 0x2ec37280710ece 0x7ec14b40bb8f92 0xa5c05b8ac28c37 0xae405d46238536) (w 0x272c53540bb80e2 0xb941c3836e90f7 0xdbe3208635065a 0x190606e826d119d))) (q (q (w 0x2924d7c7cf054a 0xe4c5da49cd80da 0x2c241768374948f 0x4ec607836f0636) (w 0x291c3d5808102fa 0x10bc21d84370f7e 0x191c43d86e50852 0x16ac41686bb0bda)) (q (w 0x26bc458849b106a 0x1d7c3e0879b0f92 0x1d9c3e782a501ba 0x303a176c4d70e82) (w 0xa6c26f84290636 0x1aec2e1868f10f6 0x11ec41a85ab0d96 0xa9406e89af1162))))) (q (q (q (q (w 0x2ec3e587670f9e 0x1d0417687c703f6 0x6645f540bb955e 0x2ee03880bb05db) (w 0xdbe127824b0b41 0x1c1c1958aeb12fd 0x37441a86b10f9a 0x21ee14f85a88ecf)) (q (w 0x26ca438c10110e1 0x72446448b183e2 0x26be05d84f70f86 0x156c16f83950dc9) (w 0x114415a892f122a 0x267c4648a27038e 0x26bc05d84f70f86 0x80410185689367))) (q (q (w 0x121c48584e500c6 0x2ec27b89af1366 0x26ce1138a2e935f 0xe5c4954a2f8906) (w 0xe4c2f587aa948f 0xae43a0812b0dca 0x289c22880ad0e4a 0x13dc4d7899f02b6)) (q (w 0x2ec06e80710f86 0x26be27e8a388bd7 0xc622f5c5eb0f91 0x289426780410706) (w 0x10a449787610d8e 0x1f0c2d085a50aba 0x28e631182c48083 0x15ec2bf83c90aa1)))) (q (q (q (w 0xc7c1fe84408aa3 0x1eac363883d0642 0x12e428c8bcf0706 0x1ab427784dd0aa2) (w 0x6fc2dd80410c7e 0xa8c15082bd0e4a 0x1f043728a39053e 0x162c03882570ebe)) (q (w 0x20d4358862103f6 0x1b2c34785ab0b86 0x141446440418a3a 0x13d2535c7c3038e) (w 0xb943174a1d943a 0x1a5c25187ab077e 0x12e41c9839505be 0x145c51386e509ea))) (q (q (w 0x137c277834d0a26 0x1043e5847b1752 0x1f043cd876714d6 0x7ec3e6858b0f86) (w 0x1a04365868f0f8a 0x1f1c3e480dd0b96 0xb9634789568083 0xa5c14d812f0c09)) (q (w 0x186434889568c5f 0x11e4392869b0c5e 0x8d44d982b10b76 0x1c412b875f0f82) (w 0x186628e81fb0b16 0x1a4c0fa862914c5 0xbec23c8ba90072 0x12cc25a84ef12e2)))))))) (q (q (q (q (q (q (q (w 0x7842898519179e 0xe5c28c4039898a 0x140c49e41f58986 0x186429c85a10b46) (w 0xe43b082270aba 0x18660fa80710f86 0x168c281855b05bd 0xa8c392892f0b4a)) (q (w 0x2b72317c7c3053e 0x167c3df89530852 0x1eac16f855b10e6 0x11441c983950566) (w 0x18bc30c85050a2e 0x18660fa81fb0f86 0x1c4392812b17d5 0x6a406c816a8c5f))) (q (q (w 0x4a431780ad125e 0x1f0c01c829b0ec2 0x1a4e0fa81fb00e2 0xb7c10b856704a9) (w 0x5c4094806f053a 0x1c413f80d902d6 0x9560d487c3125e 0xa7c056862f0535)) (q (w 0x24bc0d4816c853b 0x1a4c094862f00da 0x7d40fd87c30536 0x5c41ed856a8acf) (w 0x1d84282806d03fe 0x1c9449781a904aa 0x263c14e85670546 0x16ac36587670b86)))) (q (q (q (w 0x7d430c87cb0902 0x37403887c30dca 0x1f2402087c703f6 0x27d2020c0bb0bd6) (w 0x161423a825584da 0x1efc2b087250862 0x284416f80ad053e 0xe0c1ca84cd08a2)) (q (w 0x267c5bd8a270dca 0x2432056c7c309ee 0xa762aa88a91556 0x22a410b826d10c5) (w 0x1a6c27a45679156 0x2ea426f85bb069a 0x1b2c494868f0436 0x1f042b387cb08f6))) (q (q (w 0x159e0fd858b0ebe 0x1f2c23d82e50d95 0xa842dd829d0d36 0x12140fd8567053e) (w 0x1f043e280ad0f8e 0xa762c580710ebe 0x1d82172c4c116f5 0x2e6c37285050072)) (q (w 0x1f1c03884c1150a 0x26ec59181fe8073 0x1d8428289e1144a 0x101424089b50962) (w 0xe414f82a30e4a 0x126c2608a85015a 0x1c406e87c3053a 0x2b62b185088073))))) (q (q (q (q (w 0x2ec02080390f91 0x1061438a888073 0x11ec365868f09bd 0x1c417680388177) (w 0xa7655a85168073 0x6fa176c08110a5 0xc8448f440587f2 0x1cc429f87348a13)) (q (w 0x17ae139871e8acf 0x1866409842f0fb9 0x165a317c4c5179d 0x9bc0df863306a2) (w 0x2c5c26687908d27 0xb1c16583ec8d2f 0x1c962e089fe8dcb 0x1d7e07a88970d6d))) (q (q (w 0x23fa3b3c42f0b29 0x9bc2da47c385d2 0x1f361058b9a8f8f 0x2e9a431c42f13e5) (w 0x8f438048978726 0x2040bf423d91f2 0x2ef248fc0e7121b 0x158c2f8493d8022)) (q (w 0x19941f084108be3 0xd2403d86c292a7 0x104c59383a90782 0x198c18385ed0822) (w 0x1b2c36385ab12ce 0x262a096c12d0862 0xea64b3882d12a6 0x262c32e840b07d1)))) (q (q (q (w 0x2daa361c82d12ce 0x9cc36f49538fde 0x233a4f9c2c50dea 0x12e454c49f584e6) (w 0x1bdc21786e694c7 0x23061ed88c094d7 0x2032539cbab0ea5 0x1a52157c72f055e)) (q (w 0x10e431a4a858b5a 0x27d43a84439887a 0x2e42d6443d8e76 0x1e41b48413081e) (w 0x4fc1d449f580fe 0x2d745b0898a8753 0x2abe1808a349513 0x265c2e0821110a5))) (q (q (w 0x2ad609f82a5105a 0x2b56248848d0af1 0x1622392c72505d9 0x3d43c34add8982) (w 0xd242094aeb8f7e 0x1b2c3638663164f 0x79401a4b6b885a 0xd601b81070116)) (q (w 0x27325b8c06d02d9 0x26643cb4bab8726 0x2dc61598b70976b 0x11145dec0db02d1) (w 0x2fae06c811c97cf 0x2fc606c82b102d5 0x262a5f9c1fb1009 0x1e8c4744c0381da)))))) (q (q (q (q (q (w 0xa0c54b48e98fd2 0x173e2e780fc952f 0x301627f82b31705 0x1ec1fc8b0f1805) (w 0x300e2678bce961f 0x17ee2da85fb03b9 0x164a603c235037d 0x67c36b4c0b847e)) (q (w 0x305e0808666981f 0x1612600c3871801 0x2ae260dc2890ab2 0xfd42bf4ab983ae) (w 0xba42544c1d84e6 0x13602685b6983f 0x1eea2f5c5eb0e65 0x1fca610c78304e6))) (q (q (w 0x160a611cb1704e6 0x482264c28b0992 0xe1c41e458381b6 0x4c33b4c2587e6) (w 0x1c8a613c011001a 0xe8c2964c29833e 0x1e8c4204c2b843e 0x1f5a616c7710fd2)) (q (w 0x5a2617c807085e 0x16da618c2b70412 0x25ea619c1410286 0x109261ac385070e) (w 0xe843164425873a 0x16e45b58634986f 0x1d403d817702f2 0xfa457b83ea9873)))) (q (q (q (w 0x18d425d8a2c95ef 0x2c3c2dc842b0d56 0x5dc076899912ce 0xfd403d807515ee) (w 0x172c32d88350d62 0x11c40ba8b2682ef 0x198c0bb842d12ce 0xfd441a86cb0cde)) (q (w 0x271e0fd89c682ef 0x105257bc28715b9 0x2a32193c13d064e 0x27643fb4a8d83ae) (w 0x4ac0be4b0f8f6a 0x30ee1fa8842964f 0x302261ec1930dad 0x4ac46b4c3f8ed6))) (q (q (w 0x235e40987330ea2 0x1d4a620c1fb1001 0x30f436c4c4390a6 0x31160c98980987b) (w 0x1bea623c1a10e25 0x1b0a624c1990342 0x30fa361c3f701ce 0x1d9261fc013171a)) (q (w 0x312e0098011001a 0x1fe2613c7eb184d 0xbb43ec4c4d85d2 0x1f4e3e98c4a989f) (w 0x28aa625c28115f9 0x1ef2628c3cb040e 0x2d42629c723087e 0x1dac4554c558672))))) (q (q (q (q (w 0x316627b825098af 0x1f7a62dc90516bd 0x4fc3ef4c439886 0x5ec09f86e698bb) (w 0x235e46b880498bf 0x1cca20fc14f083d 0x1de43f888130092 0x259440440498f4e)) (q (w 0x7ec4034c61901a 0x854028817c98c7 0x20b42d585c10c06 0x31844054c6580ea) (w 0x440068b9498c3 0x319e09f87ac972b 0x5ee0bf817b0102 0x122634c03303d1))) (q (q (w 0x181a635c7330326 0x11ec4a14c6d87f2 0x31be0dc84ec9287 0xb6c19a89fd1499) (w 0x31ce1ea812298e3 0x31d638983f70f91 0x2dfa5acc46316b1 0x11546094b7f88be)) (q (w 0x311622d8c449827 0x2f42193c461064d 0x11644c8446188c6 0x232656088c89323) (w 0x1a622b4c1cb0ad1 0x6d45be4699891e 0x13ce24784f29583 0x247a4d7c499135d)))) (q (q (q (w 0x1194449491f88c6 0x224e2478a1c88cb 0x239a22dc45b0c19 0x734283460d8366) (w 0x119e2338b5c8a0f 0x27d21a9c1cd06a5 0x115409648e788be 0x116622c8c00825b)) (q (w 0x2b02069c45f01a5 0x1154431445f8922 0xd4e159835288ab 0x28da431ca3d18e1) (w 0x64c096446388c6 0x27d616b8b92825b 0xeec1e882db14b5 0x280c3cd4a1d91b6))) (q (q (w 0x24f251bc2c70f4a 0x4d43964207840e 0xe8410d877a927b 0x2ea4543852909e2) (w 0x1b3c348853f08f6 0x1d22278c5cb0d4a 0x149426f4a5b9766 0x273c17487d49583)) (q (w 0x1b943cd4b5d87d6 0x4c0db8b3896fb 0x1f525c9c00d0022 0x159a5d9c72b026a) (w 0x159e2cb8593087e 0x1f3a021c3150085 0xaac4c1431587ea 0x1cd459387528f9f))))))) (q (q (q (q (q (q (w 0x17f400181dc9307 0xe0d985ef0c0a 0xc245848f1751 0x271c14d82150472) (w 0x21fc34785bf03f6 0xe09f85e50bd2 0x1fca2f4c1fb1339 0x1f223b0c76107ea)) (q (w 0x1f72593c80b07ea 0x2efc3a14bd18862 0x6e45974c019792 0x31c60f681e8965f) (w 0x58e05381630145 0x14e263bc2b91891 0x238c4b34c7987ae 0x66415c874c98f7))) (q (q (w 0x15e425d8c7b18fb 0x1e8c40687f9174a 0x318456a82790ee2 0x9aa5d2c8350d62) (w 0xfd401c4c7f84da 0xe25d2cba51903 0x1d9a641c0e107d6 0x2d7a520c42f1482)) (q (w 0x53c55d4c85810e 0xbfc620833f190f 0x2a0463d86230cee 0xb14214872f0fb2) (w 0x259c4ca89991616 0x1fa43d187710a3a 0x20d431082a50fd6 0x95c63e85ab0b86)))) (q (q (q (w 0x2e966408ba5101a 0x169a5f2c1a917c9 0x4b43fd45a789de 0x1f843a4872b0faa) (w 0x305a096c7690f3e 0x21c5644105820a 0x24bc5de82de9593 0x21c0528391071a)) (q (w 0x6a408e4bbd80ce 0xac40094c1781ae 0xfc4978b7102d6 0xe2644c0d7007a) (w 0x2cc4744c8b87d2 0x31044e3829b0472 0x16ac2e187711002 0x6a45de48e9827e))) (q (q (w 0x20a4363881f1096 0x1bc44748ac90706 0x20c442a87b700f6 0x11c3f587d9189e) (w 0x20b42e088350cde 0x85425083748d8f 0x31043db84df0102 0xc6c19f833b1002)) (q (w 0xa8c10889968943 0x2d8c3f5c72f02fa 0x1b1c25084230896 0x180c34782b90e9a) (w 0x16ac36585c10c8e 0x12863fc8ba5105a 0x1ec3db8b5f11d1 0x1d344c5817d189e))))) (q (q (q (q (w 0x4a402387d90572 0x1b1e41685c100b2 0x54c0a787eb0e99 0x4a441685c10d8e) (w 0xc0457944a18942 0x12ec41e8579145a 0x10542158c391902 0x1aac26b89851106)) (q (w 0x1d41fc8b6b11d2 0x20c442a813f00f6 0x1f6415c874d189e 0x2ac3f487a30ee2) (w 0x19942e088350d62 0x1b1e2e58681105a 0x25744008c410175 0xf9c23082e10f6e))) (q (q (w 0xe741db80391012 0x10a421184210636 0x191c41e89670706 0x1d34593882d0cba) (w 0x19dc2c586c70572 0x5440a3884a8d8f 0x147c1f380fc8fd7 0x15e451684a304f6)) (q (w 0xb4425d8301106e 0x1aac32585d10712 0x1d41fc85ad000e 0x262c0be808100f6) (w 0x1a041a787eb0e9a 0x259c35885c10cba 0x20d441685cb107a 0x4a405587a30ee2)))) (q (q (q (w 0x128433b86c71902 0x1fe45d2858b04ae 0x6a40b340fd98fa 0x67c0cc871a8943) (w 0x192e0cc873e8a3f 0x1d22355c44b0841 0x66433346c78332 0x215601f80a0903f)) (q (w 0x1360df80190099 0xb1207ec0fd1015 0x112c39948e99816 0x28b61158a9c930b) (w 0x14b254ec2a10445 0x16e4579c1b3036a 0x3cc07682e70c6a 0x2e961d189cf1406))) (q (q (w 0x1f2a02dc06300b5 0x1ea45294bbd87ea 0x20dc421842d1022 0x31ea529c9671332) (w 0x14fc58585790976 0x20d431085cb104a 0xc6c4c687529817 0x2ec5d282e1158a)) (q (w 0x204461787ff1406 0x172c352804718c6 0x10ac416865d146e 0x5dc429498d885a) (w 0x1cfa627c74f1873 0x1d22646c9d9174a 0x3234647c7b305da 0x324650182e113ca)))))) (q (q (q (q (q (w 0x32443fd8775189d 0xe0c4c682b915ce 0x2b54214842b085a 0x26644b3883d146e) (w 0x1704023803907ea 0x1a94412882d0cba 0x2ea24c6c0fd0b96 0x1ffc13c847b1126)) (q (w 0x20445298c2f0efa 0x10b44cc86cb0d1e 0x2a4462c4c4f92ce 0x324640887311523) (w 0x32345628a910259 0xae455e8c911406 0x10b41c18a3715aa 0x1a94214842b0862))) (q (q (w 0x259c41e865d104a 0x11c41685cb1332 0x263401c83f5090e 0x266437b412d81fa) (w 0x6c40d9899c931b 0x1d4c0bb8c429523 0x1e8461c874a9923 0x271c3a94c398eda)) (q (w 0x10345aa4c93900e 0x7ec494899d053e 0x324c61c8b558852 0x16ac2e1882d0b82) (w 0x2b544cc86cb0d1e 0xfd44b385cb104a 0x271c3a44c398572 0x302410b8c390fee)))) (q (q (q (w 0xe42d585c30572 0x324e242851d001e 0xb7a5aac21716a9 0x324c0964c959166) (w 0x324e6408998825b 0x1df43fa82b91921 0xbb43de4c918f52 0x17044c687531592)) (q (w 0xae441e8383105a 0x2636649812d062a 0xe0c48a866110cd 0x259c41e88250852) (w 0x263464086618b96 0x1cfa096c12d01fa 0x27645878c8d064e 0xbb43dc498d8746))) (q (q (w 0x1d3a4c6c98d0e9e 0xb840398a0310a6 0x323a4ecc9e50b5e 0xe451b89d9131a) (w 0xe0c15c8ae7068a 0x2b54214842b085a 0x3f4627847308ee 0x170441a86b10cde)) (q (w 0x1a9441686650cba 0x2636640812d0b96 0x30224eccc910ffd 0x27a2587c69d16aa) (w 0x1cfc3ad8c6502ee 0x20b42e082e9093e 0x27943438a3b058e 0xb1c17082d30c6a))))) (q (q (q (q (w 0xf9c16a82ff0af2 0x14dc1ce8c950a7a 0x2c3c115853b13c6 0xe415c89d9111e) (w 0x170428e848501fa 0x10a456a86cb0d1e 0x10ac21684770706 0x19744cc866f08e6)) (q (w 0x263441a86b1105a 0x2102096cc81025a 0x280c529830104f2 0x20443fa877d0f52) (w 0x266432e842b085a 0xfd44168967107a 0x242c101856882ef 0x5dc01c449f98b2))) (q (q (w 0x14fc1528a4082ef 0x121c24f81769083 0x27620bbc0fd025a 0xfd441689990b82) (w 0x263628e83f50cc2 0x7140dd890b0add 0xe20dcc1bd0372 0x5dc09680fd131a)) (q (w 0x279449d837a825b 0x19b4420877e82ef 0xb6c1c58c949083 0xdec17487ac9277) (w 0x144425c88fd0946 0x136c18d84ef0faa 0xe0c0fd847b0176 0x20f43eb86810d1e)))) (q (q (q (w 0x1f7c33085cb0d96 0x1d8c3e8879d1816 0x26361fa87db0faa 0x14fc585877b0af1) (w 0x20d43588621086e 0x1dee41e8967069e 0x4b407e898d0071 0x27661c18516931b)) (q (w 0x6fc63d8637155d 0x20f44b384371616 0x197441a862107ea 0xaf461d4a41905a) (w 0x294e14f85a30a7a 0x24a414d8279160d 0x1f5c0fd8a53119e 0x10a452087df0cc2))) (q (q (w 0x1e742d589670b86 0xfd428e87630fa2 0x2982557c2570072 0x3f2530c8350c42) (w 0x4b6096898d155e 0x2c3e485820318b1 0x6b430f8c0b0cd9 0x23aa5aac6530cd6)) (q (w 0x6cc60548eb8b3a 0x2ec4034c3b91ee 0x238a632cc3b18c6 0x238e3b487ff1616) (w 0x319440887751481 0xf9c163830111c6 0x188441e89670072 0x172c352882d0cba)))))))))) (q (q (w 0x319641a86b115aa 0x31925aacb550efd 0x1084211839d0636 0x4b420389670852) (w 0xba461d87b898cb 0x2b14163830111c6 0x108c1ce833907ce 0x1a942148ad50842)) (w 0x20f431086b10cba 0x20d441685cb12ce 0x30ee0968c650072 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,710612040883729943690815463438),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80274013634694),(22,1040455772562309263),(26,8523328107792261324935),(28,86),(32,1121523314298642585),(33,1085459878837821574),(34,109412682498185),(36,76171476923409713867259935),(38,247607957051754753504219119631),(42,1040418382992457758),(45,114363102224523),(46,70730646931628794983317704),(56,1491030),(86,76473745650166568704188588),(87,9335137983717805637662),(93,4243233078744483184682),(96,8892398125847945208020),(104,9335174030106943537182),(105,12765628834750780792858),(106,25942769225122153660684405521167855158816384720922),(110,95),(111,76473524235186243397812378),(125,13208990287230585815078),(126,9150666050926625734750),(130,6752197464743073595422),(133,31133529501157608485175306),(138,6715331001493094449206),(150,614087780763781106072084529184),(152,13651113095330943262770),(173,1139543212648358057),(177,7674696801314141225096),(187,8892384605701536342214),(189,86446239810655325788561430),(193,1139531116543705242),(195,1121528813870399654),(206,13651113095329869389879),(214,80273610948643),(219,91819019944070),(220,74962367019223544285446278),(221,98416089710726),(222,124804368777350),(223,222108060123170),(224,92918531571846),(225,95117554827398),(226,99515601338502),(232,194621209362531),(238,1324114369164140550),(241,623993417178057513059625566343),(243,100066833784966),(244,126455112851590),(247,1058466322915647630),(250,132506654941329),(255,9335151509361906786461),(256,11544125578),(259,1067478468093370536),(262,1139543212648267893),(273,11289920813158069854226),(278,100067639189650),(279,133053122248883),(280,133052988022930),(281,8195009592078595304595242908794914),(286,136351656902713),(291,4243233078744483151910),(296,129758144512172),(297,8412701699742960402574),(298,194076217933856),(307,15053101674829869383732),(308,1121529914053189863),(314,423388948615217181),(318,9150125523854927757336),(334,8892389114798990295240),(342,1842040973782655010),(343,138554572505149),(361,14499591248083033849922),(370,1139547611097555175),(374,1288079526508888095),(376,6937391252185562137352696987500616),(379,136349643120727),(394,138546787590233),(403,12765628834200420605963),(404,12175256455500821782538),(405,16644243545),(406,12175328519691929477130),(419,1094503917571096714),(425,139104395567261),(433,1058472916629209118),(439,139104060121269),(468,3468402267056731586591),(469,12470404365078758055954),(470,1085492868750647441),(471,12470512453668838203410),(485,1094503917571096746),(487,1396179110497542182),(494,9003002017000365203609),(504,711652312129151006),(508,14942159955973921456143),(514,30225580694789333429927951),(524,76473708662090184122540187),(527,8117553796212875042955),(530,990912328102002771),(540,15052993575241854238749),(542,74960116142570261306408990),(552,9335115476167445512380),(553,1135028616293875868),(554,68727262109756),(555,1540278906819895321),(556,1585333595462557769),(557,3394561215127013769238),(558,1022601344229814078840305811543),(559,563016481727365219),(560,12322888959833657655327),(561,3813882065134531181969828853543102339344777250),(562,26599578080272879938953242),(563,43432857034774),(574,194620672491619),(575,194621209395299),(576,16242262243),(578,15705358563),(579,16242229475),(580,136355885244595),(591,9335169527061703123170),(592,56825306493165181198278796),(606,197919140266056),(607,13283268087715086483494),(612,1121530463137374361),(616,1080992019110232232),(617,1117020816129196200),(618,1117024664621220008),(625,8634058125027780444298),(629,1062978719843696715),(632,20771641890459904041835615415018471458),(633,490950638600355874),(634,200119438647372),(640,1135044011470176425),(643,1121528812594897041),(644,1630362445917413455),(645,1135037413930541228),(646,1135039063399170220),(647,1121530463809020113),(655,10604478497),(665,2040037),(679,13724918087124272185396),(680,931043344219167655751412285492),(681,921139219441970303187357696050),(691,940910601112451492506231472188),(692,9335169527061702738093),(693,1117027414004367540),(694,1135041812513841332),(695,9298276039463032750258),(697,111830102944390724457275474),(705,7859141725703172726934),(707,1121530463204597913),(712,10604380193),(723,1139544860908814445),(725,3539038),(726,14351864145614343323654),(727,1035941727305842822),(728,14499438098204019736582),(729,14647012050793696149510),(730,213311967100962),(731,14942159955973048975366),(732,15089733908562725388294),(733,224856839192610),(734,3449143),(735,3481903),(736,3514655),(737,3547451),(738,309517654286876930768894509116),(740,3318031),(741,3440734),(742,3186967),(743,118477903405421912725274630),(745,3318039),(746,3186971),(748,3318043),(750,3416349),(751,3514653),(752,579421832554398342737652990090),(753,3121439),(756,58830180728858),(757,1116992773615460380),(758,3547423),(759,216060746170402),(760,139104932503705),(761,220458792681506),(762,3187043),(763,3187015),(764,1711436585126035485),(765,30831297992210755663183878),(768,6789217058629136621704),(769,3547439),(770,4206308038458818846738),(772,36272091640008663909163026),(773,3383607),(774,3689646082557309173766),(776,3547447),(777,927840490828922958),(778,3383611),(779,51681073446938),(780,1135043460169924701),(781,172630506700850),(782,14020088512500852293692),(783,80273610948675),(785,94904883147790147903733802),(786,3088705),(788,3547457),(789,3219805),(790,2028448957264014187361744988487686),(791,1085494517682217105),(792,3318091),(793,14942313105852063088706),(794,15052993570294320398402),(795,3318099),(796,156547503123609431374476603121202731696160),(797,1103511116020621519),(799,3318109),(800,12415631392),(801,2892111),(802,3481935),(803,3514703),(805,113260301500449),(808,3187027),(809,80273610948709),(811,3383639),(812,3121495),(813,3449175),(814,3514711),(816,76473450479681262498545696),(817,3416411),(818,3514715),(819,711649014735487006),(820,2515266406971510306941989988876316),(821,1035908187906162790),(822,1089951383434608754),(824,75264524642054433837645856),(826,4612172458869559394333),(827,131951194357894),(829,1116972981198831736),(832,3449191),(833,3481959),(838,1121529913046425813),(839,3416427),(840,3481963),(841,4237311745521495003116912528502995573461671970),(843,9187527987488173162550),(844,4021867635813772755010),(846,1053922586415644778),(847,139104060407989),(848,3383667),(849,3416435),(850,3449203),(853,1139531116342124698),(855,136355885326525),(857,36574286156393677350109216),(858,114363102093451),(859,10551929453568162258970),(860,1090000867430719627),(862,4612231017210527318076),(863,391851652568793113),(865,3468397761254389964825),(866,9335156008563756302517),(867,126454441230369),(868,3039553),(869,3407966),(870,1139547611231649980),(871,3473502),(872,4243215057748501389391),(873,396364600662482975),(878,114363101438023),(882,1540282755446235158),(895,684627416971264024),(914,50033080926239),(924,9187293788211378331784),(939,819735405792378934),(940,100949254004974105169363023),(942,1414199006162493482),(943,26296202859679909463449626),(944,1116991675178483801),(946,981864992377716826),(947,1711436585662898236),(949,1026919683100868776),(951,175925618802717),(953,1099011914909565140),(955,132505983910093),(957,2535600816706383631606452853162016),(959,1134987379708313724),(962,116010692018355),(993,13208332681419566997559),(995,1747451634826797090),(998,1121528813870096557),(999,1414199005826768925),(1001,981883686357368922),(1009,1035926881885814886),(1011,1053941280395296874),(1013,1080951332146405469),(1017,1116991675178483832),(1034,1504246261309063238),(1035,196819561537603),(1036,196819561537571),(1037,113813011112078),(1038,3383583),(1039,711649014735487009),(1040,1288079523354763286),(1041,10552654622726823018518),(1042,3449209),(1043,1094503917638443206),(1044,193519952723999),(1045,3246987262537337356310),(1046,3506270),(1047,2842718),(1048,423388394899628054),(1049,423355959239426062),(1050,3383390),(1051,544992735825428536),(1052,716156463526002742),(1053,1693419988130127897),(1054,51682952740896),(1055,990912324880752787),(1056,41875590571869138057092661602939502624),(1057,544999332895195192),(1058,134706416558269),(1059,1058466873409683663),(1060,1026937277300465809),(1061,131956026343517),(1062,1139531116141191322),(1063,16107405373),(1064,8043496572600890507354),(1065,1288079523354763278),(1066,62871558931738411075223692),(1067,932325396946477086),(1068,1396182408629731366),(1069,9298276039463032791218),(1070,101717040849042),(1071,139104596893867),(1072,2629947),(1073,9298249013467222335693),(1074,75264598415571614223106231),(1075,1139543212648366288),(1076,1139547611231568050),(1077,1139543212648317130),(1078,309521584070562937158926565408),(1079,136905574195401),(1080,6752197464743073595478),(1081,1139544312226996437),(1082,55314591967526261657600136),(1083,3514721),(1084,2892097),(1085,1139544861982818365),(1086,2842939),(1087,3416379),(1088,2580767),(1089,1558296054712582175),(1090,1121528814205788361),(1091,4464634531777025081376),(1092,2629943),(1093,129206173646957),(1094,2810167),(1095,16980418780),(1096,2810143),(1097,558506282278354978),(1098,3088727),(1099,1121528812259319953),(1100,8634058074443668545626),(1101,1396149423280898086),(1102,1139536064883155144),(1103,136351656386614),(1104,2892119),(1105,3416445),(1106,14315123807345938333762),(1107,16980418748),(1108,139104933011640),(1109,1139547611231699122),(1110,1094504467595583658),(1111,139104933011688),(1112,1040455771153162409),(1113,139104395854029),(1114,26599578080260235488075790),(1115,990912328639307915),(1116,16912711741),(1117,126454307012669),(1118,8633787858466026315806),(1119,8929278060856559296542),(1120,134702188167317),(1121,66196252509633430609363084),(1122,9298276039463033012434),(1123,132505111175335),(1124,1117025214578606248),(1125,1035914786183626779),(1126,16711983288),(1127,51681073496096),(1128,1085494517682479240),(1129,129206173802669),(1130,1040445877024596103),(1131,94909975115782900881260664),(1132,136351858475181),(1133,8634062630277010899082),(1134,4612208486565724749856),(1135,12617969311018801094687),(1136,1135037413930401964),(1137,53174231568105746978003588236278513696),(1138,1878064824006098994),(1139,7890714018136336801458602056630287),(1140,114859759342606276786298912),(1141,9335137994166387826877),(1142,104575551794423928820195339),(1143,9298275992726473170974),(1144,166033436753934),(1145,1117021357562339383),(1146,936862532081139847),(1147,13651153631026661179442),(1148,136349642858551),(1149,1085492868750647503),(1150,128108541304966),(1151,1612345298024710199),(1152,129207784136843),(1153,1058466322848465038),(1154,129207784038539),(1155,1121528814205796553),(1156,1121530463943147702),(1157,1139543212648317098),(1158,10551960991959693385750),(1159,111834973357709642949214290),(1160,139104597278781),(1161,139102985822269),(1162,1139544862318485724),(1163,1666395090623021111),(1164,9335079442422691348680),(1165,1396179110161997862),(1166,1414193508939915290),(1167,10551929466762301792281),(1168,134706416476306),(1169,1085481323139809415),(1170,1139544311153205436),(1171,1139547611231699126),(1172,58830180810802),(1173,1085497268072218825),(1174,138553096110173),(1175,1139536064882999453),(1176,1612416766616289350),(1177,9298248997517256466510),(1178,1058466323049865370),(1179,16712106089),(1180,1040445877025054862),(1181,9335137994165448188104),(1182,1053928081825947675),(1183,1135044011537342665),(1184,13872496542762007986201),(1185,7505387898412236316570225952514151),(1186,136904701452405),(1187,16710967353),(1188,9187577558973267345608),(1189,1914089222441615402),(1190,172631714578458),(1191,1135044011537268948),(1192,139104060407869),(1193,1089970077414260850),(1194,932353984919879819),(1195,13430860056902564069418),(1196,133605831188693),(1197,1094498968963555482),(1198,1058466322915647686),(1199,16712106153),(1200,10551929440923711389721),(1201,124807925784691),(1202,4612231017210527285304),(1203,51683221241888),(1204,423388948615282714),(1205,481935743771099215),(1206,68725584314442),(1207,2028466290842674116885172300431366),(1208,127007620407462),(1209,1099011915513651410),(1210,8634067138824709456076),(1211,76473524235186243129000075),(1212,136905372786896),(1213,2028466291749516060052333485178886),(1214,16174940265),(1215,13873037025297109286937),(1216,10551960966121103007766),(1217,708177870627746995890423070734),(1218,9335169515515353694236),(1219,1139539913509396685),(1220,423369154989801494),(1221,423355959239458838),(1222,5030636814205906621681691613970464),(1223,1085494518957400233),(1224,1585333594590093344),(1225,172626681258013),(1226,563001636373659677),(1227,51681073381402),(1228,68725584363552),(1229,13208990287230585815110),(1230,51680402292762),(1231,139104396075216),(1232,114363102478471),(1233,1950088878576943126),(1234,1035942277397692616),(1235,136904768413865),(1236,1035948324778795213),(1237,423386749323591750),(1238,2515308503280075497729613917339700),(1239,76473598089726430331855014),(1240,136904701657257),(1241,1139544311555612853),(1242,1121523315976364201),(1243,1121529913046130869),(1244,8966176093294126809288),(1245,1044962122311254216),(1246,1040455772629557383),(1247,136905574195431),(1248,936862535235461255),(1249,1139547611231781084),(1250,129758143275051),(1251,1414189112973738015),(1252,1058472370229600461),(1253,1711502556964552764),(1254,7674624745370176069774),(1255,12618090910408166268950),(1256,297140974714950986839901093940),(1257,891425031574011810672575840326),(1258,11437373169657520209951),(1259,129207784546474),(1260,16175169617),(1261,8707921672962785788108),(1262,1950089428668399638),(1263,12618090908207934595091),(1264,1121528814205984976),(1265,133605831123122),(1266,8634058125577939419334),(1267,9335151511563212128460),(1268,8296213655892576140887563882840074),(1269,1121529914053157077),(1270,262474119589653374185372729350),(1271,12507189738243388162054),(1272,10551929453568162258958),(1273,11807033199946923212832),(1274,117112015798416),(1275,16174940269),(1276,114852565067372739238002739),(1277,113260302041103),(1278,9298240006267967611082),(1279,3506207),(1280,76171182131347190535807180),(1281,12618090910408166268998),(1282,2028466291749552967052931537059858),(1283,36271648855100501573304386),(1284,76473450479738995181469900),(1285,3874275677621411282978),(1286,2068998919981883390543564107759622),(1287,626472924366164552817562976456),(1288,76473745632148873740386504),(1289,9187564043226314293448),(1290,16711614581),(1291,16711065657),(1292,9335169527061367455956),(1293,110025605586145804856950858),(1294,73148646149313139567640714),(1295,175925887434777),(1296,1085494518957547718),(1297,1666456664482406450),(1298,132506990485703),(1299,16175169737),(1300,623996742166823858302160109778),(1301,1094504467595583690),(1302,1094498968963309715),(1303,9335147005214604058805),(1304,12322848430735546228806),(1305,67963555842068352477073370509482319890),(1306,6937420966373282454330931436748870),(1307,1540364119575298115),(1308,792376530025791166083141812256),(1309,113652309244507546731610184),(1310,1085496717980950733),(1311,31243321878943707634555287773012210295862385197087),(1312,20771641887981907937193608997698289696),(1313,1058466873409224843),(1314,8560118005452541993105),(1315,1085497268072161425),(1316,127008761258150),(1317,63475173277808086433841299),(1318,1089992070801293514),(1319,445884951620042758),(1320,132505110683753),(1321,9335043359741817053245),(1322,12618523257621661278278),(1323,114852565094394337404878905),(1324,120960977158219),(1325,8486430102296889712670),(1326,73148646153823889913397452),(1327,9335137998015349522633),(1328,76472675203004965367250976),(1329,16174096465),(1330,172634801668146),(1331,1026942225773822109),(1332,1044962122311057576),(1333,138553096011869),(1334,1085496718383489169),(1335,120406858768467),(1336,1085496717980852429),(1337,1135026963468754974),(1338,1058470171004977307),(1339,1121523315976560841),(1340,9298280542513307353309),(1341,76171514204273961842016477),(1342,14020966784797604806688),(1343,175930249510944),(1344,1094495670428213395),(1345,136905372786914),(1346,13466420430076284846086),(1347,522480785271013458),(1348,62265509583893915779719190),(1349,136905506611381),(1350,13208386729564038815799),(1351,1139540462862180509),(1352,6308519962),(1353,136905372827817),(1354,1139547611097555113),(1355,6752269527285920612497),(1356,16175136849),(1357,1139544860908757149),(1358,11289920817006494769170),(1359,76473745663678469782593736),(1360,139104597278893),(1361,12416606363),(1362,130306826453197),(1363,8412701700842472407194),(1364,6383294111765278867592),(1365,1139544862318100653),(1366,626472924476876542457211945160),(1367,601711704916931236404686176288),(1368,14351864145615215878150),(1369,8670996655768945770638),(1370,563001636574986271),(1371,1089992070801252557),(1372,13208337187767973437495),(1373,8412701696994047139994),(1374,1058470171206344843),(1375,995415378108162204),(1376,109412029908191688335450154),(1377,4206308040108220506130),(1378,9298194954321929101383),(1379,9150666051479267508390),(1380,1058460275534078091),(1381,1121529913046376658),(1382,5903674262249740066952),(1383,1058460275534569670),(1384,136905372598473),(1385,9187564041576107335884),(1386,206716307021912),(1387,10551947485560401297439),(1388,103916064104594),(1389,133604757094517),(1390,136905372786872),(1391,990912328840200339),(1392,1630361895557480459),(1393,1044962121035997319),(1394,8966176092742692946054),(1395,9335169527061703000269),(1396,136904701190297),(1397,981884780364947479),(1398,1067478470241165512),(1399,1121530463137489065),(1400,7859033637662579933320),(1401,203417369329699),(1402,5903674262249538740366),(1403,1121528813870047385),(1404,37783396492985339107278880),(1405,28413151371721600210911258),(1406,139104932528309),(1407,1950089428668301334),(1408,12765570287955625000989),(1409,116009685147786),(1410,1135007172125237302),(1411,4206308038458818846747),(1412,15089733908563597942790),(1413,1441220608355901472),(1414,14020966716625668972576),(1415,1139543212648317117),(1416,200119438647377),(1417,175925417476121),(1418,139104395829393),(1419,819754099772031030),(1420,1139544860908757171),(1421,188572150399007),(1422,262466865186225991416331493382),(1423,120960977551507),(1424,4612231017210124369952),(1425,76473745672688417816322255),(1426,8117414157133615882380),(1427,16644964441),(1428,8523422699330979070151),(1429,626467483757186866425871523994),(1430,941366132178296862),(1431,623994324019996159026714984582),(1432,9335079442422691332250),(1433,1666395641519816759),(1434,1085481323207401670),(1435,9335151500564471578780),(1436,1040455772562309254),(1437,98416425255046),(1438,1094498968359321746),(1439,1040455772025569414),(1440,1085487370991165530),(1441,119856968712225),(1442,6789122481387425939603),(1443,229),(1444,172627352502311),(1445,1040445877024710791),(1446,136903225057464),(1447,1139531115805270173),(1448,129207784521866),(1449,100065759912075),(1450,41875590779845482656308291272782315552),(1451,133055739748498),(1452,12322888959833724805134),(1453,51679865389070),(1454,6937153602757642903437406078885910),(1455,1058472370161959051),(1456,927828395126538267),(1457,131951999811611),(1458,1085496717980573866),(1459,827016490278240968495615000590),(1460,68725785378858),(1461,423388397919535130),(1462,810742502202261534),(1463,1135037413930442924),(1464,76472675437228434505547921),(1465,13355924648408021327914),(1466,1094503917571063974),(1467,1094503917638443174),(1468,121510666330258),(1469,139104396075240),(1470,188022797131798),(1471,12322906976431257542726),(1472,13651113095330339184727),(1473,1139547611231781052),(1474,7600878270131204579382),(1475,8486321992267675230262),(1476,2028466291749516073564784185065478),(1477,127008962789582),(1478,124806650757288),(1479,1058466873409249419),(1480,1139544861982433437),(1481,69823878815969223959216296),(1482,1026919682631073959),(1483,1085494518957547689),(1484,7416311777694326096017),(1485,136905372827879),(1486,139104395796653),(1487,6174670880),(1488,1896078671618916402),(1489,914317596245057682),(1490,33801038947253083342561130401299748573454094557194),(1491,136905372598441),(1492,199018853261410),(1493,72845418363038630533013646),(1494,9150404784419448447030),(1495,1012654900665982928595003260938),(1496,111833718681875605451677746),(1497,1035947771532460059),(1498,9297978718315480530976),(1499,1396179110161997846),(1500,1121521114201645228),(1501,1621361843598139471),(1502,133049028067417),(1503,119857236664347),(1504,9187564043226314096808),(1505,1139547611231748280),(1506,128655074705451),(1507,1026919682631073936),(1508,86871888322587),(1509,1630433370859986986),(1510,1117019163639873575),(1511,132506722099345),(1512,1117012562409136157),(1513,1085497268139319441),(1514,1396146123604934675),(1515,30225580694789333430001670),(1516,71032804635591001771688075),(1517,100067639189643),(1518,14942425704639981224002),(1519,503638508511097502809358322315360639270946),(1520,15053106169082238533698),(1521,13872496542762075299913),(1522,56825306493165181198278795),(1523,66196547657538609962229900),(1524,117570471175457090184601610),(1525,55617266144289887205113992),(1526,1914089222441812010),(1527,1058466873409659027),(1528,76472675473257231524511897),(1529,136355146301483),(1530,1058466322915647623),(1531,986402681496150155),(1532,123323642009943586420613158),(1533,1121530463808970936),(1534,4026990623),(1535,1085496716705767594),(1536,119857371906075),(1537,1085481323140030609),(1538,9335174031210683146397),(1539,222113496334370),(1540,1094498968896159890),(1541,20771641890458694931508024352157483040),(1542,9335174031210683621558),(1543,10470162465),(1544,139104933011625),(1545,190221619183645),(1546,517965638221094938),(1547,55616380669045303061651592),(1548,423388398120861725),(1549,136905506594969),(1550,1693419987324821559),(1551,13208332681419566997542),(1552,1117005969499996217),(1553,9150404814659709632569),(1554,423386199030833184),(1555,131953476337832),(1556,113260167282721),(1557,13651108582384393183287),(1558,1080910095158149172),(1559,1135035763588415581),(1560,623988277693590458920372224148),(1561,14942272563556993163270),(1562,2028466291749516082574179912728582),(1563,156546505898354161178027518096747805097990),(1564,38883630857282205231497649900011012128),(1565,343045836833087935378955587924643570974752),(1566,86871888756769),(1567,8966144560396730990760),(1568,16108044331),(1569,86447494243330724112629774),(1570,157232243384342),(1571,16107372577),(1572,10604445729),(1573,139104932520117),(1574,1080990360245231687),(1575,41875590789774393364223730839408279584),(1576,1094503917571096749),(1577,1135020366264770638),(1578,1058470171944542346),(1579,626472924476817994559859818664),(1580,1139543212648317100),(1581,1058472371437559947),(1582,1135026961186545691),(1583,86446239531432148891590678),(1584,76171477310785255472037944),(1585,138554169589803),(1587,981897973699174427),(1588,126457193234599),(1589,9298275991627162337311),(1590,11326598117526849339407),(1591,8670987639219748421766),(1592,126455045496966),(1593,7859263336086982803592),(1594,16107372633),(1595,12282167329),(1596,1094496219781808306),(1598,16107626529),(1599,824256599484973113),(1600,991321),(1601,1540314091997560902),(1602,1058472370161983627),(1603,8412701696994047139979),(1604,5132014178744612506526785484234889),(1605,1540282755513466902),(1610,9335137994165783757000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ea632c2a50b29 0x3846454c3b9902 0x322e46381e898f7 0x8c458cc2491631) (w 0x31ec645826b019a 0x1084530839d04da 0x259c41e84290706 0x30ec416865d025a)) (q (w 0x48a61dcc8101fa 0xba447143118622 0x2902471c2c70072 0x2b161638ac50eb6) (w 0xcec3bf81ad1481 0xb1c18088e3158a 0x1ac432e8ad507ce 0x20b44b3883d0c42))) (q (q (w 0xe41fa8407106a 0x1084211839d076e 0x6b60968c3b0a3a 0x2b162148c8112cd) (w 0x133c28c41ad835a 0x167c2828011099f 0x9b4645826b0912 0x384447897714c2)) (q (w 0x20b432e803907d2 0x12144d98421073a 0x6ec63f8a6092ef 0xe0c0708977036e) (w 0x197441e83e90cc2 0xedc01c882d07ea 0x30ec0d68421073a 0x6b656280fd025a)))) (q (q (q (w 0x1f7a330c8fb06f5 0x1e743ea87db1816 0x20d43588c4f15aa 0x6b40948a911902) (w 0x1d96420876492ef 0x7ec63189950e59 0x53c420c8b9132e 0x5344204ac58252)) (q (w 0x32040948ac516aa 0x6b2420c1ad12ee 0x25de42084871202 0x20445d283a311d9) (w 0x26642158a370ffe 0x1f6c3bd87de91db 0x5f4476879d0faa 0xd3c56a814714e6))) (q (q (w 0x197433286a5125a 0x259c41e86b10b82 0x2a4441a882d0b96 0x25dc3b280390252) (w 0x322c1354765835a 0x32043b2477b84da 0x1d4c1fc89828ecb 0x6fc27985670f52)) (q (w 0x22e430b82c5046e 0x1aec2e0834f15aa 0x259c41e86210d62 0x135c5488835105a) (w 0x2d540558151029a 0x320424389010252 0x159e0d688410eca 0x265a3b2c3210f65))))) (q (q (q (q (w 0x210634e81fb14a6 0x141415a8633180d 0x167c2d182c70602 0xe7449083bf07ce) (w 0x1840a7841d149a 0x4a454880391082 0xd3c416865d0852 0x1ac456a8967107a)) (q (w 0x263407e81ad106a 0x1dec53048ed8ace 0x10a41c180c30192 0x6b44768967107a) (w 0x16ba476c56701fa 0xbf2480c06100b2 0x320447643118622 0x3f42438567093e))) (q (q (w 0x30e42f487f68acf 0x121428e8c09042e 0x17a601c8aaf0252 0x23b606480cb0a75) (w 0x6b407e84850bd2 0x187c52045e98ace 0x2b14548877f0ca6 0x187e1fa84070252)) (q (w 0x9ac2448419166d 0xfa40708a6104da 0x1840a7841d073a 0xe0c2148c8b1082) (w 0x172c41e89670cb6 0x12144d983f50252 0x14742f480390c3e 0x23b407e81ad0ace)))) (q (q (q (w 0x10660d68567090a 0x20f442183830ef5 0x30944718a548913 0x10a46298ad5083a) (w 0x259c412865b0c52 0xe41fa85cb0b56 0x53c27484f716be 0x6e4030805900be)) (q (w 0x159c20c80fd035a 0x14f4244412d825a 0x30c06585391902 0x6b407e812d0192) (w 0x68436a412d8ace 0x1d2c069873e835b 0x23bc152845481a7 0x6643a1874f0ea6))) (q (q (w 0x12261c985168833 0x13bc26f83210e7e 0x22fc3a58ba903f6 0x664365868f0e86) (w 0x16443638419093e 0x121c09680fd0572 0xe4c42b837e8833 0xb8417481990e7e)) (q (w 0x16442e5865b1906 0x2c1c4cb456787ea 0x1ac456a81fb1252 0x1a622f4c2a5106a) (w 0x1d2c642873f08b2 0x152c2a483510bd2 0x11c415284550b2e 0x1aec3378a730ea6)))))) (q (q (q (q (q (w 0x1cf43a183f5106a 0x85c160892888b3 0x17a6242874b1812 0x17a427b8a971191) (w 0xe42b3819908b2 0x164428e818f04ae 0x2b2222cc6c71892 0x116440f45678726)) (q (w 0x4b415c845981fa 0xc6c0a184148bd3 0x17441c9837b000e 0x1d0c39b80f90e7e) (w 0xb8417782e90332 0xfd41f383e9058e 0x35c067839d0072 0x17a4055822b0202))) (q (q (w 0x172c365865b0cc6 0x164428f86c70226 0x3f412b82b91892 0x4b2177c419025a) (w 0x2b6c2be445988b2 0x31c408e45e984da 0x32c64085e904d6 0x116406480c3017a)) (q (w 0xae462488350d62 0x4b40c7841905de 0xe4c19d837a817b 0xbbe17082e90e7e) (w 0x164c21b843b0d31 0xa9425d84f10d7a 0x1cf447787530af2 0x20d435d86b10e6e)))) (q (q (q (w 0x250c3a5441987ea 0x11663a7844b093e 0x1a3c22c84190071 0x1d3c2e586cb0d4a) (w 0x147c07e84870332 0x4b405e82b90d8e 0xcfc24288c48833 0x116621084270896)) (q (w 0xfd40cc82ef1355 0x2f9c22c839d0072 0x1644624818f00ce 0x292a177c6c70a3e) (w 0x207c1db822b0202 0x312407e841905de 0x4b405e82b90a3e 0xbbe0a6881e81fb))) (q (q (w 0xae428f80fd029e 0x2dca05ec12d017a 0x6643a340fd88f6 0x10661d38c36825b) (w 0x2cda22cc39317ed 0xbe424344f19542 0x2419c890316a2 0x187e45c861a8bd3)) (q (w 0x47a329c3370839 0x54456f474787aa 0xb6c1ad8a4c8ef7 0x125424b85109083) (w 0x194e3298974917f 0xc64463802503cd 0x216218cc4c3096a 0xec44ba48e383ae))))) (q (q (q (q (w 0x238c3fc494385b6 0x70c59749778f22 0x12145a581bc9307 0x6dc0e08ac6931b) (w 0x260e0de89829357 0x2b4a51bc1531485 0x14045e04a41917e 0x290e1a283808a03)) (q (w 0x27b2529c35f09c9 0x37441a49ed859a 0x10f606e843c906b 0x1d0c39f896b0e95) (w 0x37409f841094ab 0x2abe0cc87429523 0x20ba562c1990e95 0xaac57d482f81ba))) (q (q (w 0x1c42564c0dd026a 0x3744b34adb8342 0x1dde1ae877695bf 0x259c5fe88a314ad) (w 0x2d6a4b3c0dd0d96 0x2db252bc0dd03ae 0x146428b84cd09f6 0x1f4e26687d295f7)) (q (w 0x25224d3c4cd134d 0x12ac29a49498a66 0x1aec3b34b2f8b02 0x2d5610084e8966f) (w 0x289a393c19f0e4d 0xb5455f4b5b89ee 0x2e9613c85b4957f 0x1d325f3c03f0c01)))) (q (q (q (w 0x3744674bf78332 0x301e1e88c78919f 0x200252ac19914a9 0x302e06e83750642) (w 0x30963fc81d70f21 0x172a08cc11902cd 0x67c39745cb81ba 0x30e60cc8750986f)) (q (w 0x25a261dc1990e75 0x2e3462b496981ba 0x24ce49987ba989f 0x5fa024c0490ea1) (w 0x3741f3417f81ba 0x11de06e847687cf 0x5f2239c0dd08e5 0x3740c0417d81ba))) (q (q (w 0x104e06e84128303 0x103a208c0dd0821 0x37423a440f81ba 0x11c606e847088eb) (w 0xfb21f5c0dd07d5 0x3741f443ed81ba 0x105606e841487d3 0xdca1b8c0dd06e1)) (q (w 0x3741ba437381ba 0x20ce06e883286eb 0x25922e2c0dd0b89 0x3744c0496581ba) (w 0x262606e89889303 0x16aa421c0dd1085 0x37436545ab81ba 0x20b606e882c8d97))))))) (q (q (q (q (q (q (w 0x28ca367c0dd0d9d 0x3744ce4a3381ba 0x28d606e8a34933b 0x28c24c5c0dd1315) (w 0x3743384a3181ba 0x19d606e86748ce3 0x2d9a178c0dd05e1 0x37441e4b6781ba)) (q (w 0x2da606e8b68907b 0x2c0213ac0dd04e9 0x3741234b0181ba 0x2a1e06e8a86848f) (w 0x1af2359c0dd0d65 0x37430b46bd81ba 0x24a606e89288c2f 0x2ea60cc0dd1831))) (q (q (w 0x3741d440bb81ba 0x2dae06e8b6a8753 0x1b924cbc0dd132d 0x37455a46e581ba) (w 0x1b0e06e86c2956b 0x318260ac0dd1829 0x3745ae4c5781ba 0x317e06e8c5e96bb)) (q (w 0x2a2241bc0dd106d 0x3740bd4a8981ba 0x265606e899482f7 0x21b25bec0dd16f9) (w 0x37405e486d81ba 0x20c606e8830817b 0x2982486c0dd1219 0x143c2cf40dd81ba)))) (q (q (q (w 0x223e4478aac94c3 0x2172556c65d07d5 0x10d4564426584ca 0x217627d8516886b) (w 0x15b2564c89107d9 0x15b64df8add049e 0xffe1ff84030c69 0xdfa146c24f0519)) (q (w 0x10b423a4403810e 0x4ac0be4c61870a 0x31e607185b898e3 0x31ee004800f0219) (w 0x31fe40e866f08ed 0x320e1e180b90c59 0x2f842dd82ad11d1 0x23a62828516855b))) (q (q (w 0x78426282831489 0x322e2b089be948b 0x2e6a321c64308e9 0x7c44a94c8d89f6) (w 0x26c1588c170a32 0x35c0b4816b0132 0x2e643f78353125e 0x92c60b435381ae)) (q (w 0x5ac0368099056e 0x47a15bc0d702d2 0x165c2778517013a 0xd4c40882b70852) (w 0xb0440488350d76 0x1bcc06b8147031a 0x68438a819f0e62 0xade0cc874f031e))))) (q (q (q (q (w 0xd4e04480850cd9 0x11c4647c8350cdd 0x282649c3831923 0x36c0af8c97875a) (w 0xdc40487ef023e 0xd4c0c681490cda 0x67c39886f3056e 0x6643a781a10e2a)) (q (w 0xcfc5a742b7831e 0x45c06d8c969933 0x24bc1d68854992f 0x12e455c4855889a) (w 0x26fc53c86830ff6 0x1ee41fa880f0d9e 0x211405283931926 0x5a40b3842910aa))) (q (q (w 0x19c0a48809192e 0x40c1a9866d0f96 0xae43c982b701fe 0x1d3c38a87310de6) (w 0x1fbc0cc81a1033e 0xfd46484167831e 0xd4e2f685aa856f 0x1882336cb890825)) (q (w 0x228c3654715906a 0x19c0a481689923 0x326e0fd899c9927 0x25a264ec6630829) (w 0x19745014c9f8746 0x328e1c188149943 0x168a652c3a30829 0x158c2c28ca78496)))) (q (q (q (w 0xb8403988b49953 0x2a1654284f4916b 0x5f2655c3590681 0x172324c6490bda) (w 0x25e428c85030996 0x1ada02ec99f0a2e 0x186c49e4cad9102 0x1a5427a493d8fae)) (q (w 0x2a160fe8a84995f 0xd02658c2b90f21 0x12045414cb3801e 0x19241b84cb589ee) (w 0x32de28289068c93 0x2a3a287c5610a1d 0x2a542404a8f8a0a 0x32e626688af1362))) (q (q (w 0x184c65dc5070dc5 0x26fc2b18cb91916 0x32f447d8978997b 0x32f64df8c8b0932) (w 0x1a3c25186dd09b1 0x11ec2e586cb0d02 0x1f9c3f188ab12a6 0x141427b8b8d0ed6)) (q (w 0x133425c88bf09de 0x20ca36ec5170a32 0x22742d147e380e6 0x1614125805d12a7) (w 0x146426586dd0ac6 0x233a02eccbd117e 0x2e7a36ec29f0b22 0xe4c2c888bf8706)))))) (q (q (q (q (q (w 0x143c47d4cbf80ba 0x143e1c788a708a2 0x2c8a660c24b0b09 0xa7c46744998932) (w 0xe4c13686dc9647 0x10a424c85a30b0a 0x2f1a36ec05d197e 0x2a4c1c986eb1982)) (q (w 0x2e7a375c59d0b36 0xe4c37582b3181e 0x1142287c50f0706 0x126453046eb89ee) (w 0x1262287c50f0933 0x290a24cc50f0852 0x126402e450f8012 0x13941ab89da80bb))) (q (q (w 0x66c5918aaa8933 0xa1c0ff87050e46 0x16042c284cb04da 0x269c62586130a0a) (w 0x137c1a688929487 0x158465d4a619752 0x269c62586131486 0x1ddc10185a49487)) (q (w 0x290a3bbc5051216 0xf943d54a4380ba 0x12e413684a31312 0x172c34085810b0a) (w 0x87c294852d0a7a 0x1e0c2e586a50f66 0x1eae02e8cbd1486 0x132c6148a99173d)))) (q (q (q (w 0x1743d88429113a 0x1743d587b89527 0x241c61488be8f57 0x290c4934a998896) (w 0x1ee423d87aa9487 0x1ecc26b84851486 0x2a4a3d5ccbd00ba 0x18c48a8cab0896)) (q (w 0x1ed448584f709ca 0xb7a521c05d0f56 0x10a41ac8cab1532 0x2a5430947b18f62) (w 0x15843d885a50406 0x13940318a430ac6 0x1eac3da84f71216 0x7fc614456380ba))) (q (q (w 0x132c14f82c5171a 0x15545c1826d06de 0x121c54a88a9115e 0x1eac3da84f70ac6) (w 0x32f402e88350c42 0x1eae21484748ac7 0x12c64dd830d0961 0x1b2a3d8c2e70945)) (q (w 0x87c4c449bb8d46 0x6560ca89609487 0x20b2549c65d07d9 0xf941ba4a958cba) (w 0x1b2a54cc6470302 0x6d426f48e591ca 0xdb41f64aab8362 0x1b3a1b6c4150302))))) (q (q (q (q (w 0x252c3674b238c8a 0xec08388749297 0x21d621784728077 0x47a5e3c15f013d) (w 0x131428c4cab8052 0x32f606b81689977 0xa362c0828d0b11 0x1b3a65fc6910d9d)) (q (w 0x12962528cc18d06 0xdf41bf832f1651 0x72c0564b299092 0x330e12c84be815b) (w 0xdfa662c273119d 0xc844a54cc7811a 0x33261a9817c9297 0x165a665c3210829))) (q (q (w 0x13c3164ccd9922 0x2c0444180b50782 0x5f400c866516d6 0x4ac4c5882d0b82) (w 0x18b65cf8adf060e 0x262c0be804d0535 0x1b2c43f882d0b82 0xfbc1f986349107)) (q (w 0x1d6659187589603 0x265a4bfc6b112fd 0x20b2667c1350546 0x33461748aad955a) (w 0x12a2666c2a51999 0x1fe2669c47f03b2 0x2e8c2104cd588f6 0x6443b74ba3883a)))) (q (q (q (w 0x9fc1418c2699af 0x32fe65f84de99b3 0x142a66dc13f0fb1 0x16aa285c20b0b3a) (w 0x7ec65f459d9346 0x71c28288c89347 0x337610f899c9193 0x29fa3e7c8810f9d)) (q (w 0x1372440cbb71112 0x25f4253488993ee 0xfb41e083ae99bf 0xeb414e4ce187d6) (w 0xa7c5de8886853b 0x59c48a85a50a7a 0x13dc15c879304e6 0x2ef423948879012))) (q (q (w 0x1cc43b7862710ee 0x1e4c1398167089a 0x1bca5dec4290572 0x221c5de8517075a) (w 0x221e40487ef09ee 0xefc4a5831f0881 0xeb43dc84dd08ea 0x14645e784ef0706)) (q (w 0x1aa42a884b90a26 0xa840df85f30c7e 0x1bcc337876f058a 0x20d4314868f104a) (w 0x7ec2d586cb0b96 0x1fb42c588871006 0x9cc0b387ef0eea 0x18fe40482b90f26)))))))) (q (q (q (q (q (q (q (w 0x204438ac71514fd 0x1e4c13981670c7e 0xf342a7463f8572 0x1aec1528ccd0b26) (w 0x2ae43e5454f906a 0x144c3fd87b90972 0x153c2778b9b0912 0x29fc13785f30d52)) (q (w 0x172c31086810de6 0x59c3ba87ed106a 0x18fc40782b90f26 0x226c494454f9022) (w 0x184403c807f0c1a 0x200c0fd85ab14ae 0x221e0eb87ed0f4a 0x16941a08b5b1139))) (q (q (w 0x139458780630eee 0x221c27b890b18b2 0x1e4c3f784870ff6 0x203c2b183650572) (w 0x144a031c54f0c7e 0x153c03184c1196a 0x139a031c63f101e 0x20222a7c5a50406)) (q (w 0x31b4429406380c6 0x17b407682a10446 0x16ac4188997133a 0x200a31fc13f03f6) (w 0x1e943e5863f133e 0xaec12b83930eea 0x1d3c4048ab51022 0x214a31fc16700c6)))) (q (q (q (w 0x12ac5e7479386a6 0xe4c62a895d090e 0xa8451c47fb88b2 0x5f400f8ab10b6a) (w 0x18840fd8833042a 0x170c2f68603106a 0x13bc244480f8b56 0xdf418d84dd110f)) (q (w 0x1b2c347880f00e6 0x1f6c3fd880303f6 0xe4c15d82570c7e 0x59c3ba87ed0f4a) (w 0x18fe40480630e9e 0x16d23fdc257101d 0x5e45f482990542 0x262455887c6901f))) (q (q (w 0x170c306880f1316 0x18fc379480f8b56 0x13bc1568ccc8c7f 0xbfc5ad8a271022) (w 0x59c3ba87ed0f4a 0xab641a86bb0c42 0xb8c4f483850c69 0xc6c1b883750f96)) (q (w 0xab414e8abb077e 0x4ac09d86f30e62 0xbb40be87db0252 0x16ac41685ed0c8e) (w 0x1dd43f687a50102 0x18c3a781670fde 0xaea14ec7b91012 0xa7440180810ff6))))) (q (q (q (q (w 0x1fb43d2863f0f72 0x18c3a781670eea 0x227431d891480c7 0x2f620b3c38f11f6) (w 0x30c41f429d8672 0xbb60d48b98855b 0x21c231fc3391035 0x212449c46f3820e)) (q (w 0x1d3e04083748e63 0x114e2118453084d 0x1b523bac1a11079 0x29bc1f446d587ee) (w 0x1e962e5865b15be 0x1cb23dcc5b91601 0x2d743d641318262 0x1f6e5398b9e8f97))) (q (q (w 0x1fbe39a8c710ea5 0xe09f800302f9 0x2fea3fdc9eb0a0d 0x16222acc2810ab2) (w 0xfe44194803850e 0x2b743f48809837e 0x39c11b826d0366 0x2022408c0e70dca)) (q (w 0x8dc0d988110fe2 0x1b9613d80e70dca 0xdfa404c0091201 0x2602408c38106ae) (w 0x31a44e047cf8f9e 0x111c55b483f83d2 0xb5c2b0895290e3 0x24061fa84729137)))) (q (q (q (w 0x17249cc3f508ed 0x22c491405d86ca 0x81e24b820692a7 0x14d2082c1070209) (w 0x111c57344978aaa 0x2ade0d28c929383 0x210216ec2dd1135 0x22dc329436186c2)) (q (w 0x21062998a788ca7 0x218a228c8a708a1 0x12345054863930e 0x1cc616b87309137) (w 0x16920cbc1970d85 0xb2c64148a78a06 0x10661658418916f 0x21524c3c1a9192d))) (q (q (w 0x6c454248558352 0x1a4e15e86929417 0x1cc205ec5710179 0x15c462b42d985b2) (w 0x25e43fd8b6e8e63 0x9cc39d47fb9736 0x206c576837c94f3 0x2b9e2ab8b2e950b)) (q (w 0x145a576c50d13b5 0x5aa24cc4f90932 0x319c39f4b2f9862 0x2dbe09f8cca96bb) (w 0x1daa5cccbdb0401 0x22ac36689c30416 0x63c0b6851e977b 0x29e653c875097b3)))))) (q (q (q (q (q (w 0x2f6e3c882731015 0x270a5fdc4991411 0x29fa618c6cd0416 0x31fc0be4c5784e6) (w 0x31a621787bc98cf 0x1eb254dc55d1535 0xba41f34c6998d2 0x108c5ab842698db)) (q (w 0x172c34084a896af 0x320e0398a5698ff 0x81e272820709d9 0x112272c33b190d) (w 0x11605280a30352 0xfa2051c2b90b21 0x31343db44ed8656 0x1e3407a8748989b))) (q (q (w 0x324e6238472990f 0x325e01b81a7023d 0x32e06580c910d1 0xf9c46f8b85190d) (w 0x237e1f38a5b07d2 0x11cc23b838717c1 0x1bec13d8750970b 0x35618380d4990f)) (q (w 0x229e49788a705bd 0x6002800101f1 0x2472002ca95139d 0x87c472487d90fa) (w 0x494126811e996b 0x332e1518722849b 0x25fa54cc5c11531 0x7ec4cb4ce387f6)))) (q (q (q (w 0x2474489819c99cb 0x1e1a0cec6a310fe 0x30446274913827e 0x1f7441d870899cf) (w 0x2f6c16247bf8f7e 0x1d340c8872e9077 0x20b454c8c9c8323 0x2a6604083210d96)) (q (w 0x32763a883fb0df5 0x329a674c1991569 0x354239424f849e 0x188433782c508ea) (w 0xa8c2f2881d0bba 0x18b6218862c994f 0x33ae39981a50de9 0x295a49fc51d127d))) (q (q (w 0x2f52676c1f900f2 0x13fc2a74bd581de 0x2e6c1af89788a9f 0x14e4551858486bf) (w 0x23ec55385570762 0x313a551c339071e 0x22a460885330496 0x120c4764aa78d9a)) (q (w 0x1c5c47c8a1e91db 0x24962268924943f 0x1be224cca3d0931 0x30460d086f9833e) (w 0x26cc61882b50d99 0x1b365c3878e856b 0x2a9a5c3c3f51079 0x10bc15b4aa79862))))) (q (q (q (q (w 0x224081818c989f 0x33c609f841499df 0x2e043e04cf38746 0x124424587d10fda) (w 0x1fb61fa83e68f83 0x1f163e289390ff9 0x48c0d488c10b09 0xcc45a84b81824a)) (q (w 0x33de0d486f099eb 0x7cc09181251182 0xd6c1ab851709a2 0x23ec37848c185aa) (w 0x23044d0838d19f3 0x16242c28531137a 0xa1c083826b119a 0x9242c2453185b6))) (q (q (w 0x9ac00585310462 0x1bc2298c287020e 0xb7c18b84cb1702 0x161412482310aae) (w 0x233400585310b12 0x926143810704d6 0x2d342c283db05bd 0x20fc40885330246)) (q (w 0x7940158287020e 0x924012803303be 0x1d3455881948247 0x1dc458982b90b6a) (w 0x18a438987a30fd2 0x5c41685ab0b82 0x9265b4880c83bf 0x2c4c298cbd712c1)))) (q (q (q (w 0x1ea429845338e9a 0x1fd43be87530e32 0x48c0ef80388a63 0x1fa43b8853283bf) (w 0x2b8a299c7130f46 0xa8429848c18982 0x233c29986dd14fe 0x48c01c801704da)) (q (w 0x16ac314882d0b82 0x2044432453186ca 0xbe45718495098e 0x125404586f0892b) (w 0x230437844959182 0x120417c89030116 0x1dd224ac9bd092a 0x2304091871318ea))) (q (q (w 0xe0c5a5874c8a67 0x1c4c3ec8533032e 0x230424a80390246 0x1d4c62e8960832f) (w 0xd9436e44958e32 0x1dd64d48a408a67 0xa447a4865832e 0x72c47085169183)) (q (w 0xce44d4800b0462 0x1a3429981971342 0x2194460848504d6 0xce428c84cd107e) (w 0x31dc29881971342 0x1c62118c2b90246 0x1a363ef87530d86 0x1b0e3a48ab50fa9))))))) (q (q (q (q (q (q (w 0xae40918c770a61 0x16d455886168a63 0x29cc248823f042e 0x20fc666859304d6) (w 0x133427788171032 0x1a0c28c85170972 0x20d436788cf0d76 0x14cc34682a50d86)) (q (w 0x8c415c85311182 0x5c01c812318ee 0x1b5401c4197832e 0x48c63b883d0726) (w 0x65e0ef81970706 0x48e0cb812318ed 0x21220cbc27f17d5 0x77e03680a115e2))) (q (q (w 0x65c0ef8a970019 0xdc15c851f025a 0x41c0c780a30116 0x5de47d81768147) (w 0x31da0efc8d316a9 0x16c27440a38146 0x30c49a4231867a 0x16c03240c3818e)) (q (w 0x21c35a833300d2 0x2b7c2ba845480cb 0x7c45634069919e 0x7cc26a43338966) (w 0xe4c46041f3862e 0x2b643578538862f 0x524042818c8967 0x2e545c681868293)))) (q (q (q (w 0x2ffc42e820089ab 0x6940a445318716 0x89e1138c088aeb 0x6c40da8b730ed9) (w 0x10cc1cf896a8d5f 0x205e14e8c548867 0x18d2311c2bd0c45 0x2b7c41e842b070e)) (q (w 0x20b443b8c6107fe 0x262c05a84149033 0x20fe41686650272 0xc6c214864306e1) (w 0x1072321c4270842 0x207418d866f0f56 0x190c094817d0c92 0xc2c2bb8a068c87))) (q (q (w 0x15de47589148617 0x2052324cb5b0dd5 0x3b41b647ab8812 0x10a406e436d874a) (w 0x2336258851890cb 0x234e4bc84c10961 0xffa470c19f1831 0xc2444d48f598f2)) (q (w 0x1926324899e92c3 0x2dfa503c2f31669 0xa4c4c44a419646 0x372578c98b119e) (w 0x6021fdc27b07f6 0x2dd40314181827e 0x11bc5c48814966b 0x33441f68b5587e6))))) (q (q (q (q (w 0x20b432e864705d2 0x1c5c260871296b7 0x2dd625a84b9183a 0x2d6c3588b7f8e1e) (w 0xf842084b81906a 0xb044cb441188d6 0x1fc175837297af 0xfbc235840f12de)) (q (w 0x246a4b7c3f308de 0x10b44524bff8f8e 0x2c42084c198856 0xba4636896f07da) (w 0x2d6403f8b5a8823 0x1994208846f07c2 0x104641686470cba 0x2e22237c7ab08e1))) (q (q (w 0x239c1ba832119a6 0xe1423688a50bea 0x21dc341846f070e 0xe8c41686cf0cca) (w 0x191c3d5c2e9073e 0x1c2c38186fd105a 0x104438348e78e0e 0x239e38586fd11ce)) (q (w 0xc6c19083470e21 0xd1e416864706ea 0x11ba5adcb530ae9 0x1fc03c8b55186a) (w 0x18c38586fd068e 0x191c41a866f0746 0xb0c1304347905a 0xb841f28b7503a6)))) (q (q (q (w 0x1844473870f068e 0x1c0441a86b10b56 0x312437c8b5b0e0e 0x50c5eb4347835a) (w 0xe1423843e583f2 0xd9c238446f885a 0xb8c2d68c19081e 0x25bc1f483e70042)) (q (w 0x19bc323865d0cca 0xf9641a882d07ca 0x1bf437f80ab0e0e 0x1c1a473c70b0e06) (w 0x384018802f1702 0x239c00b8089031a 0xae4380870b0dfa 0xae45ad8c49031e))) (q (q (w 0x13dc38948e79892 0x105419087110b4a 0x20b44b486650852 0x185a473c8e70252) (w 0x1c1c1f2821d0282 0x1c0438587030dfa 0x239c14f8c490572 0x312437c82b9068e)) (q (w 0x5044b44703835a 0x1d74279414187ca 0x1c4427784e903ee 0x33342e1831b063a) (w 0x1bf42d5896d12d6 0xd1c3818719085e 0xd1e62482b90e02 0xe361c6806f0149)))))) (q (q (q (q (q (w 0xdf4381c3930e25 0x331a473c483068a 0x75c25482e10e06 0x30ac03188e70e1e) (w 0x1c14046840708f2 0x172c35286cf0d06 0x1c0e49380628953 0x1c64277842f1999)) (q (w 0x8041a2890b09ce 0x101c1c98bab06fa 0x2d6c2548713071a 0x234380838d0e0e) (w 0x1be415c83470e0a 0x8060c781ad1892 0x1bfc16f8a670ef5 0x144466388c1061e))) (q (q (w 0x137427787130726 0x7ec18d86cf0d22 0x6343888253071a 0x52c386808d1566) (w 0xae45ad82010e12 0x63c0d68c490df2 0xb841748b7e868f 0x1c141ce8b0307da)) (q (w 0xe5c4fb44a981c2 0x1c642148a67199a 0x197425486ab0842 0x1c3441a882d0d62) (w 0x312415c87010296 0x87c5a4891a8953 0x1c3e2778ccc8a23 0x299c2258a270e32)))) (q (q (q (w 0x14440318a810852 0x22437f82c10586 0x12a430885c3031a 0x1c040a5870d0b56) (w 0x1c4c0c78c490572 0x1c1c5ad82010e12 0x6b462486f90572 0x3a43c84347868e)) (q (w 0x14ec03144a98e26 0xb5c18781768a77 0x289c228417789a6 0xe8c207430f8a2e) (w 0x1d0c5e480d288a3 0x134e306829681a7 0xe7423c85250a75 0x676214819c8a4b))) (q (q (w 0x60237cc86900c5 0x1aec4fc41818102 0x1bfe41a861712d2 0x1eb2383c0811991) (w 0x1c3638387bd156a 0x25ea434c0e9068d 0x5b2473c3870286 0x163426c406b80d6)) (q (w 0xe8c29f8a86924f 0x253609f894c92d7 0xc8e09e83230829 0xdc21b6c13906d9) (w 0x157c4b9496f940a 0x299c20f455f9452 0x22b4031441f8676 0xfc61f88750915b))))) (q (q (q (q (w 0x18a114c22900c5 0x14dc031455d8aba 0x14d629a80628a6f 0x18a29cc53900c5) (w 0x14742b544838906 0x120628e84808ad7 0x18a297c52f00c5 0x156c03145558aaa)) (q (w 0xec61d880628ab7 0xeea1dac3b500c5 0x14741de43bb8a3a 0xede1db8062877b) (w 0x18a117c51d045d 0x8ac03145578aae 0x1ae628e86b88457 0x121a490c51d1241))) (q (q (w 0x14744a744878a3a 0x256e4ad8062929f 0x18a462c8c500c5 0x28a4031497b9386) (w 0x27e628e8a189387 0x18a4f5c9eb00c5 0x25640314827904e 0x278e4f1806292b3)) (q (w 0x29ea439c87300c5 0x9a40314a058a3a 0x2866515806284d3 0x2932514c51d14b9) (w 0x1dcc0314a2b8a3a 0x293654580628ee7 0x18a484c90900c5 0x147442040df81be)))) (q (q (q (w 0x211628e88449083 0x18a42dc85b00c5 0x15bc03148ab9156 0x26e64dc80628adf) (w 0x18a2b4c51d0ad1 0x2f0c0314a5d9706 0x2a0659e806294f7 0x18a545ca9f00c5)) (q (w 0x28bc03148a99152 0x26ce4d98062945f 0x18a4dbc9b700c5 0x30340314a9f9812) (w 0xf2e1e58062967b 0x18a4d7c9af00c5 0x14743984b4998a2 0x25ce4b980628e63))) (q (q (w 0x18a431c51d10c5 0x147424f4a2d945a 0xd8628e8360893f 0x18a4e0c51d1381) (w 0x14742f441b98372 0x250e4a180628bd3 0x24ca5aacc0500c5 0x14742b649338a3a)) (q (w 0x287628e8a1c8adb 0x18a5adcc3f00c5 0x22bc0314497892e 0x223e4478062915f) (w 0x18a5bacb7700c5 0x1fec03145598ab2 0x21c628e88708ff7 0x18a573cae700c5))))))))) (q (q (q (q (q (q (q (q (w 0x14745ab4acb9596 0x2dde618806296af 0x18a065c0cb00c5 0x2a6c0314b7f99ce) (w 0x2e065de80629537 0x18a551caa300c5 0x89c0314925924a 0x23b64768062844f)) (q (w 0x1f02259c4b300c5 0x2a9c031451d8a3a 0xad615a80628f83 0x18a553cae500c5) (w 0x306c0314ae5980e 0x18e2af80629707 0x233a2afc1a91185 0x87c2ce48c384e2))) (q (q (w 0x168c28186c48b3b 0x1e0a0e7c1cf0b4a 0x11ec5f645039296 0xfd43ee46c58d9e) (w 0x140e281878e9297 0x2eae2ac8485136d 0x1d243a588bd1751 0x186c12088e4977b)) (q (w 0x2f0e2d585c30436 0x55e592815702d9 0x2b7a0b6cc130e65 0x6841004b258852) (w 0x1e441388a428403 0x87c64d4bc98e26 0x14e429e884297db 0xcd42238a2a980b)))) (q (q (q (w 0x13c6524c0785b6 0x30642d6813d02fa 0x3cc41e8adf0602 0x19942e0800501da) (w 0x6843804c09905a 0xbb406b8756981b 0x166c08c41498292 0xadc3ca8581169a)) (q (w 0x19c05083830626 0x4540a48839010a 0x24bc038803f0852 0x58417641198f16) (w 0x24bc08c8cef0206 0x19c41c41198f16 0x30ea0a4c18d0142 0x67c38f86df0232))) (q (q (w 0x1d5a08cc18f181a 0x2140448115197a 0xc4e04f81618136 0x63408a815f192d) (w 0x58418980671072 0x57c41c8c9682c3 0x2840a48067022a 0x35c08f40a182c2)) (q (w 0x21404488390eae 0x2fc458b40a18142 0xdc01e811516e2 0x4640c78c3b0142) (w 0x4660cf871e8143 0x28636f8c0d0142 0x1d5a0a4c3d90241 0x30ec0b0c0850112))))) (q (q (q (q (w 0x57c67787568627 0x63c41c811f01ae 0x57e61d811900ce 0x30ec41c8085013d) (w 0x27a1ecc15f031e 0x35c189818f02be 0x4640c783d9023e 0x58407f8b44813f)) (q (w 0x63c0e5828f1876 0x3fc090415f8232 0x12841258c3b02c2 0x63c0af8b1701b2) (w 0x45461d40d98232 0xf401b811901b2 0x1e4206cc09f0132 0x4820afc20b0a2e))) (q (q (w 0x12840af8b170512 0x58408a80ff01ae 0x4640c780d91876 0x26404e803d006e) (w 0xd74052403d813e 0x14e4259855705be 0x273a052cad90f16 0x1e5444f861d0cb2)) (q (w 0x2de405288450b0a 0x19c2148a670f0e 0x20e407f8071156e 0x634070811b022e) (w 0x1e2c14f8c3b022a 0x4640508797031e 0xf404f8037007e 0x45c5f288388143)))) (q (q (q (w 0x4640c78115031a 0x28401e809f006e 0xf660686df1876 0x1e5a04fc1291315) (w 0x2e7a050c03d0e2a 0x2fcc14b40a5885e 0x2ddc4758a5c81b3 0x46628281cd022f)) (q (w 0x227208dc3f515bd 0xada0afc1cd173a 0xa7c4f941618706 0x23a41d68a8f181e) (w 0x57c2d281cd04ae 0x16ac314850510e6 0x45e28281cd022e 0x22745cf8383120d))) (q (q (w 0x57e28281cd0852 0x57a105c3970a35 0x2274265820b181e 0x57e2258505039a) (w 0x1092189c1291829 0x87c60a852b0252 0x1a9429e88e906ae 0xa7c2658a110b96)) (q (w 0x73408b85050b4a 0x1414289815f1542 0x2fcc139851082bf 0x87c2e182970c22) (w 0x57c2b4829f0b56 0x95c15d4357822e 0xf4c1898b30872f 0x289c1ab857705be)))))) (q (q (q (q (q (w 0x57c4e08569053e 0x45e28281cd022e 0xa3c09080e11485 0x57e0e382570396) (w 0x197435889cf0f7d 0x21a45db860f0c16 0x1c40c7815f0656 0xacc55f415f84ae)) (q (w 0x57e08b815e8627 0x14142b4831313f1 0xd5e08b831385ae 0x7fc60783950a2d) (w 0x7340e5856b05be 0x67c39943d98a0a 0x290c1f08cb4884b 0xf6c0ff84251086))) (q (q (w 0x14140af835707b2 0xada0afc25700e2 0x145c1c18aa10852 0x1c428281ff084a) (w 0xc4c0af853d04ae 0xacc2b4415f822e 0xade282830e83ff 0x14e406281491821)) (q (w 0x156c2cf83d10966 0xa3c6078517075a 0x95c0af82b70566 0x14140e681c70396) (w 0x9cc2124149831e 0xa3e0e88cbe82bf 0xadc0a482b302bd 0x50420887aa8293)))) (q (q (q (w 0x1c7439487210e56 0x10a40388727033e 0x191412b8b7702bf 0x24f215bcc290d9e) (w 0x87c60a8b0f1252 0x16ac2e182b7090e 0x45c2828c0f0912 0x52415987cd053e)) (q (w 0x30a412b815e856f 0x2e6c36786450b4a 0x52415b8c0f0912 0x82a0afc505022e) (w 0x24bc547420b8996 0xc3e28281cd0416 0x14f447283a300e1 0x297412b821f0b42))) (q (q (w 0xadc18786e70a0a 0x5260a4811702be 0x24ba0afc1c71781 0xade54781cd196e) (w 0xe0c189c429173d 0xade5478149056e 0x7fa1abca251441 0xadc46441ff856e)) (q (w 0x229c45f892a856f 0x16942148925039a 0x52415b82b30a0a 0x5b43ee41cd83fe) (w 0x7fe07a898a82db 0x2e7c5c38bd10e65 0xf461518c14856f 0x1aa43458cc30aa5))))) (q (q (q (q (w 0xf6613785f30b76 0xf6e3bb805d1411 0xf465d983d10e55 0x1f44485889907b1) (w 0x9cc09a81b103ee 0xa8c3b7891d052e 0x87c24381490b16 0x1a042d585c30c52)) (q (w 0x7341e885cb0d4a 0x11ec3964411822e 0x14f41ed81308967 0x4c628285a10ad2) (w 0x242c13984b307b1 0x4c414f8203119e 0xf44208871d0e52 0x87c2e586810d4a))) (q (q (w 0x7340a4858b090e 0x288c0af4131822e 0x14142d085690a7a 0x14f4189859e82bf) (w 0x172c35284790a52 0x33145f943d18706 0x23a414b83d11216 0x57c14f87cd0406)) (q (w 0x5242828257043e 0x1a942d585c30262 0x189416241318b96 0x145a0afc2730af6) (w 0x14145bb8429117e 0xe0c0a482b687a3 0x14140e6851700e2 0x5241e88257022e)))) (q (q (q (w 0x1e4c39d41178262 0xdbc30041318f0e 0x14e20a4c03f031e 0x29541ce83a30452) (w 0x10a40a484f70b32 0x24bc01c844b155e 0x5266248591025a 0x1ce446881770a31)) (q (w 0x112c27b85050026 0x300c01f844d075a 0x4b40c78489125e 0x5260a48c490b22) (w 0x4a0bbc06d0151 0xfc0a48177099e 0x4b4624892f075a 0x147c226818f0b22))) (q (q (w 0x215c65580968293 0x2a4053816500ce 0x164462483ad007e 0x66416f8149031e) (w 0x4b428f844d089e 0x4b615c803c8153 0xd1a0a4c2c10a21 0x67c39541658342)) (q (w 0x28d4448817c839b 0x2c242dc865100ee 0x3b40798635114a 0xb7c52f8796856f) (w 0xe0c15b83bf086e 0x24044c88477069e 0xf43c087550f12 0x28f403884070f16))))))) (q (q (q (q (q (q (w 0xd5c16f43d18906 0x120c51e84f710e6 0x12e416b89b887b3 0x14f41ec8579118a) (w 0x20941f3839d12e6 0xf4433786730cae 0x120c4698795113e 0xf461b280710f16)) (q (w 0x2e1c4c88385056d 0x1d543c48795113e 0x1c4203803d0f02 0x266a15bc82d10ee) (w 0xadc565855708f2 0x172c34083bf0762 0x146c1ca86de87b7 0x13e423c84a30972))) (q (q (w 0xf0c6364411947a 0x1e5444f82b71202 0x21dc32e8071007a 0x9b453f42b7905a) (w 0xadc265803d0b12 0x1a041ed841105be 0x1e5c2d585cb0c52 0x1e441e8878d0f16)) (q (w 0x2a2c2aa886e87b7 0xf6c15b841189ee 0x1e2c3c883d10f1a 0x2a040058b3e856f) (w 0x28f426182df0762 0x1e3424188270f22 0x1e2c15b82e105d2 0x95423a42b780e2)))) (q (q (q (w 0x10a428b83830b0a 0xf463448a3a84ab 0xbc21edc3090f61 0x2eb41e842f18746) (w 0x1e543c0878917ba 0x113e0a18cdc87a3 0x11da259c245045d 0x124c5c544cf9142)) (q (w 0x213c43e8c128927 0x115a289c72f0f22 0x2ee45c9451b8746 0xa0624982850502) (w 0x20b2249c2730589 0x24fc509456b9526 0x327c2c788e48aef 0x166610f83a3182a))) (q (q (w 0x166e24988791201 0x16862c88087103d 0x199c08281231939 0xb8459684028be7) (w 0xe742e5865b07da 0x41407086d90e82 0x180654a83e88807 0x3842018c7b0be6)) (q (w 0x100e3a080c7073a 0x1d442f9c3f50c01 0x2efc4c546018e82 0x172c32d84ec8c4b) (w 0x43409184ed8072 0x436063839d01c2 0x1d841e984d10b0d 0xfa442483930722))))) (q (q (q (q (w 0x1cc32d801506fe 0x7041ce88330b96 0x1bcc5a381c50386 0x31c070810d020e) (w 0xe74276410d8806 0x134625b81bd0246 0x12044b883b105bd 0x12dc48188c11022)) (q (w 0x1342276cb470052 0x43425b81bd020e 0x66458180c701c2 0x16841c0410d8806) (w 0x5a2268c0090676 0x16842c8806712aa 0x161e28f818f0012 0x15e02b806102d1))) (q (q (w 0x2de41dc83d50b0d 0xd4c62f406189a2 0x19c04f816886a7 0xe0204fc3530352) (w 0x27c31243538fc6 0x3845bc83b907aa 0x100c0868c7b00c2 0x3841a9409f818e)) (q (w 0xcec063840300c2 0x15aa030c10d013e 0xe4170809f873a 0x1bba030c06101c2) (w 0x24dc36f86ed151a 0x240c49085cb0d02 0x31c08880310052 0xe4c4a4410d80c2)))) (q (q (q (w 0xeec49082d7021a 0x18406381111182 0xec44248cf8821b 0x31c08888c1021a) (w 0x204a086cb4700c2 0x2c9c1f44315862a 0x33e21a9c82d0cba 0x31c08888c10762)) (q (w 0x27ca201cb4700c2 0xa7c268c8350c42 0x249c54341838306 0x1f141f4847b062a) (w 0x1b2c337865d0d1e 0x60c2688835105a 0xe7407084030776 0xc6c460838300e2))) (q (q (w 0xa401883810836 0x43403080c70222 0x133c1f441838b22 0x60c40283f50807) (w 0x1c41ce80e10b22 0xe0c01480311206 0x18406381111182 0xe4c1a94183821a)) (q (w 0xe74070810d0306 0x31c08888c100e2 0xc401784ed00c2 0x43603080c70222) (w 0x184088839b1181 0x4341dc82db05ae 0x29ac23a4183818e 0x16441a9c8350cde)))))) (q (q (q (q (q (w 0x60c48a88c10706 0x4345bc83b907a6 0x60e03080c70222 0x60c01480310a1d) (w 0xee416d80610222 0x18020c1c0c7021a 0x1d0c4b687530f82 0x2c6c1f4439b81c2)) (q (w 0x1fc43dc441b87ea 0x10b409e81390ef2 0x2df4207841507ea 0x20b432e866507d2) (w 0xc6c1cd801701c2 0x1c401480310702 0x1f041ce80610222 0x31c0868b79077a))) (q (q (w 0x105420d87dc882b 0xc6c1cd80e10f82 0xe0c01480310702 0x4345bc83bd1182) (w 0x184063811100e2 0x313c406439b873a 0x252403887d91016 0xe0c1a28b350736)) (q (w 0xbc00488c10702 0xb5c1de80290062 0xc5c1dc83d305b6 0x31c088810d0306) (w 0x120c59f402980c2 0x172c10f8ba080c3 0x43634e866b08f6 0x4320c1c2e10ad5)))) (q (q (q (w 0x60c1bf410d967e 0x6b436a8402862f 0xe6e1ce83830726 0x100e1ce80e10ad5) (w 0x2de220ac2b90051 0xe0c267441b882e 0x43c19588c107d2 0x31c1ce80e100e2)) (q (w 0xe6c46044cf882a 0x31c0708071021e 0x13b41a2439b882a 0xa4048802f1022) (w 0x10540878b530062 0x212437844d1818e 0x2522276cb470762 0x13b41dd892105ae))) (q (q (w 0xa4048837f099e 0x1344063810f0062 0x10545a983450736 0xb6c19783b889a3) (w 0xf4c4a484ce865f 0xef41dc8b3505ae 0xc419784d10672 0x31c1cd810f005e)) (q (w 0x7145ad402f882a 0xcf41de81c30382 0xbc08180c70672 0x5b2018cb470052) (w 0x197433283e907ea 0x22fc4f2410f905a 0x242449684850956 0x15c08787c10b02))))) (q (q (q (q (w 0xd141ea83d3030a 0xe7407083bd0772 0xcbc20d841500e2 0x43e01880c70052) (w 0x6f43ab810d0a6d 0x5b647d8676821b 0x62c086837f07a6 0xcec59d856b05c2)) (q (w 0x40c0388031021e 0x31c1ce80e1005e 0xbe5a384150052 0xa40c4818b04a5) (w 0xfb40384031968e 0x4361ce80e105c2 0x43e03882e10805 0x7ec52b4189882a))) (q (q (w 0x6240c583808383 0x1672017c029005e 0xbc01e81d701c2 0x278c0b64189882a) (w 0x62406381bd1676 0x1974086416d968e 0x62c087837e821b 0x43e0b68029082a)) (q (w 0x19ac0388183167d 0x10541ce80e1021e 0x115a087c0c7037a 0x1c41a3882d0cba) (w 0xa41ce810f0206 0x43e20a802f007a 0x24b4332840f0e4d 0x303c1c989e7105a)))) (q (q (q (w 0xe0418d833d00ae 0xf4c0c1808f031e 0xee45bc82db07aa 0x43c063839d01c2) (w 0x1054017802900e2 0xc619d8030805f 0x1c4018802f062d 0xe74070810f011e)) (q (w 0xc52014c4150052 0xbe2bd857f0a7e 0xb7a018ca710931 0x2d1c44e4057968e) (w 0x5b65a389c2821f 0x42009cb470025 0x2d1c0064011968e 0x60e5a38ad2801b))) (q (q (w 0x28420c4cb471409 0x2d1c50741c5968e 0xc5e5a38a6685bf 0x94a197cb47125d) (w 0x2d1c3b54253968e 0x37e5a380de8737 0x2cc21decb471231 0x2d1c59543ed968e)) (q (w 0x10565a388fa8807 0x325220dcb471575 0x2d1c3304457968e 0x133e5a3893a8933) (w 0x2d6a1d6cb470759 0x2d1c37544d1968e 0x143e5a3898689db 0x21222c3cb4710a9)))))))) (q (q (q (q (q (q (q (w 0x2d1c594459d968e 0x59e5a381668c03 0x2e5214ecb470539 0x2d1c5424625968e) (w 0x19665a38b7e8caf 0x229a330cb471701 0x2d1c2724673968e 0x1aa65a38aa289cb)) (q (w 0x135236acb471565 0x2d1c40b44d5968e 0x18e5a380628dd7 0x107a324cb470c91) (w 0x2d1c644441f968e 0xf665a383d88de7 0x16d2208cb470821 0x4bc49485ad054e))) (q (q (w 0x7545f6821f0266 0x2e44f783ae825f 0xba4668856b0782 0x20cc4c5804b00fa) (w 0x4ce07b83ea8173 0x25a42098b8906ce 0x199432e846d070e 0x25bc1b942a7905a)) (q (w 0xf0621487c0875f 0x1ce616682c91345 0x1d0618b814d02d5 0x1d86249829f0c91) (w 0x1dae16582cd122d 0x33c23bbcb230e9d 0x1daa3c5c2cb0592 0xb1c3bb476b9376)))) (q (q (q (w 0x1eae3cc87778592 0x5bc3ce84350e41 0x2fc064895912b6 0x15bc3d48057045a) (w 0x45c10182050062 0x2e6c12881f70396 0x95c16488ad06ae 0x32639c87a10906)) (q (w 0xbec5ba8377118d 0x2cfc1e584c5172e 0x15bc0f18b990736 0x13ec27c84f70906) (w 0x1e7421785c482df 0x18c53480c10762 0xa94134816f0392 0x32427784f70f52))) (q (q (w 0x120c12b82cb0592 0x18e3b587390f42 0x1e2a060cb2306e9 0x31fa064c73d105e) (w 0x1e7c16682c703ae 0x155c02b406380c6 0x18e03187a282df 0x1fb20f1c4830dd5)) (q (w 0x1e82101c2cb058e 0xae43c042058e72 0x2a5410142c780c6 0x29345c642038f36) (w 0x1aa4375885d134e 0x1ddc3d087990593 0x1e8c163873d0e72 0x80c3d380630f02))))) (q (q (q (q (w 0x1e2c15c873c8407 0x18c3c082030f3a 0x322101c82d0cca 0x18e03187810572) (w 0x1e843cc86eb0f39 0x198c39c87770f16 0x1cf410184870d96 0xe4c3d140c9858e)) (q (w 0x80e03981ef0dc2 0x111417984990f45 0x1c8409484230836 0x17041018c7102fa) (w 0xb1c39e819913fe 0x18c3ce83390192 0x814163873d0f56 0x3261da8aca80c7))) (q (q (w 0x80e179833100ad 0x5f2102c9b103cd 0x2eba09ec077027a 0x2622071c06301c6) (w 0x145a163c8e5142e 0x150c44d42cb875a 0x2fd2166c57f0afa 0xcc6500833914a6)) (q (w 0x5562118b1f02a9 0x26b21abc8b707d1 0xdde031842d0856 0x1dba1cdc4830add) (w 0x315c405419b8336 0x20ea1dac80d0f22 0x16b221ac8350c42 0x1316031807f00f2)))) (q (q (q (w 0x18c383805117d1 0x1e444f880708adf 0x16d22e2c82d0b82 0x98412e8be90472) (w 0x16f42e2821300ea 0x1dc43f485cb086a 0x10d60318bdb0f22 0x20622e2c1a515e9)) (q (w 0x2832370c0630b76 0xfcc0258139003a 0x14419898b0ad6 0x15e209cc0630746) (w 0x1c8625d84a30606 0x1ce610b853d0a6d 0x6bc0da8c1f0ed1 0x1dae5c387ba8e7b))) (q (q (w 0x30623bbc9f5129d 0x17041c3813d17d2 0x18c416883d15be 0x30641818a408f03) (w 0x165a181c06308d2 0x644157817d0bc6 0x13ca2cbc80d0e9a 0x165c0ae8b0d06aa)) (q (w 0x228c2ee82af0ee2 0x1884397880d0bca 0x5763a6817d103a 0x31c21aac84f119d) (w 0x265c2e085978422 0x213c397874d105a 0x54409485dd8322 0x13463845e3829a)))))) (q (q (q (q (q (w 0x185c4cb85c10436 0x1fa43b8882d1316 0x644427872f0e9a 0x7fc3e4404d80c6) (w 0x18a42e18a388f17 0x1e6e632880c8f33 0x178c2548c750f49 0x1cc053479d8f92)) (q (w 0xbec1ba803f034e 0xc6c00587b70de2 0xe0c2f183b7084e 0x69c378479f85c2) (w 0x1e7c1bc818d0f43 0x2e7c3ce80ff084e 0xedc2f184210852 0x9223cfc6cf0c8a))) (q (q (w 0x11e429d8497042e 0x24d44008c41197e 0x13140308b668f47 0x1edc46d8385114a) (w 0xc1c1f7879f0f46 0x1b3c5cf8adf0c8a 0x1dc4055800f0016 0x10a4213831b0fd2)) (q (w 0xedc2f187c90842 0xfc053406180c6 0x2d8c18b86f10352 0x20cc4c5838300e6) (w 0x3d43a68429173e 0x10843ce80610e9a 0x1e443e483b70bc6 0x228c4e5853880c3)))) (q (q (q (w 0x26043e785e5042e 0x16523cec2ab01ea 0x1e6a3cfc53d1922 0x1084214853d0aaa) (w 0x2523cdc3b70bc6 0x30dc3d1831705da 0x2fc59d818d188e 0x1b2c451879b0a72)) (q (w 0xc6c210800f0016 0x63c2f183b7084e 0x1860308bf700c2 0xa9404ac6ab1019) (w 0x1d340cc859b109e 0xedc2f184210852 0x213a3cdc80b0f92 0x1e441da859b0d56))) (q (q (w 0x202c48086790c52 0xedc2f184210852 0x1aac61b80610f92 0x2d9a33cc3b70bc6) (w 0x236c24186cf0c8a 0x634039808d118a 0x111462380ff0de2 0x1084007818f186e)) (q (w 0x178c1db84270636 0x19e440682a5119e 0x1f243cd825717b6 0x14e4152879e8cf3) (w 0x1e6e40683b70456 0x1863c880610cf1 0x1e6c37c8b2715bd 0x8ac2f184210852))))) (q (q (q (q (w 0x18463e83b700c2 0x2ab41b5883c80c3 0x39c4198c750cf3 0x1e6e0cc87c90e26) (w 0x48435e82871015 0x203459782a50852 0x264c39786ab0352 0x1d34365887f0de2)) (q (w 0x2cec05f82170bc6 0x184066800b001e 0x1cba112c2b9044a 0x1e7e0c781a90f9e) (w 0x1d0439781910f9d 0x85c3cf811d007e 0x2c0078b3b017e 0x1bcc08e47418e9a))) (q (q (w 0x1d040c78191101a 0x178c3a680f5121a 0x2c0078b3b017e 0x1d040d381208e83) (w 0x2c0078b3b017e 0x20b42e086f10f6e 0x1e44259822f0486 0x2fe3e48061044a)) (q (w 0x10842148c751925 0x3342f188350cde 0x310405d40bf817e 0x89649a88010ff2) (w 0x24a45b48095109d 0x24d410b88011882 0x25606685e3017e 0x20ca026cb630099)))) (q (q (q (w 0xe4437840bf81ea 0x2992117c2f312ba 0x1a9c27482ab0b86 0x14b43978361101a) (w 0x11e420d8057021e 0x1840078c55045e 0x178c20b83b3073a 0x13742c6880c845f)) (q (w 0x293c39780530896 0x23c429681d5025e 0x2f0c2df86910d46 0x24a436786cb11ca) (w 0x8bc4008c4117da 0xe7420b825300e6 0x178c3f487710156 0x4be0318061043e))) (q (q (w 0xde425b81d311e1 0x1204400842700e6 0x178c49a86cf0b7e 0x14842ca424380c2) (w 0x111440688b90c3e 0x1bc21b0c4290886 0x1aec43f83610c02 0x310441a86cb197e)) (q (w 0x109c18d84210486 0x178c49a80611002 0x1842f1822486c3 0x178c213831b06c2) (w 0xfb418b82ae844b 0xdfc0b0880a855f 0x90c15782f314ee 0x1f242f184210852))))))) (q (q (q (q (q (w 0x16342d4880c8487 0x14f418d84dd09de 0xe7409788e50846 0x1b3c14f86910486) (w 0x20042408c411252 0x4be030821f0bc6 0x4bc5f7822f1269 0x4be030821f0bc6)) (q (w 0x5fc0be80f31561 0x17043b8874d0332 0x23c2117c063105a 0x18c36785bf080a) (w 0x84c11785b48487 0x2ac15c874d0486 0x2f0c3e487e90ee2 0x8be030839d1002))) (q (q (w 0x87c0978cd50a59 0x1b2c351822f0f22 0x4be030839d1002 0x106c0c88b6302b9) (w 0x121c214840305e6 0x2fbc4ae8073011a 0x135c19c86d518aa 0xecc378859d025e)) (q (w 0x89403085e3001e 0x57623d8800825f 0x6462f2887f1325 0x8963a6879b0f6d) (w 0x4bc3db819908cd 0x8be3a687c901ea 0x33620c8c1911889 0x6a401f8c171552)))) (q (q (q (w 0x3c00580970de2 0x1bc2af40978202 0xecc04b80570de2 0x40402680d7019e) (w 0x2ac112822f0f22 0x254030812f0bc6 0x25e1618148812b 0x68c406844b02d5)) (q (w 0xd5453f829f01ae 0x25441a8621119e 0x3dc131412f8bc6 0xa5c0fc820f0b6e) (w 0x1b2c43f81bf057a 0x18c13785cb0b7a 0x1f243f487710293 0x2ac10f8097025e))) (q (q (w 0x172c2de86cb10fe 0x4be04a8cb100c2 0x1f2204ac2b90129 0x4bc04a8bc90952) (w 0x290c3c8406180c2 0x1cbc09a8512812b 0x4ba117c1a3025f 0x254136822f168a)) (q (w 0x1f643e483a301fe 0x176c06a409580c2 0x11d42398835119e 0x1fa43b8884b033e) (w 0x1f643978135109e 0x1bc2097c06100c6 0x2f6c130422f811a 0x120c55381d3040a))))) (q (q (q (w 0xfbc18542058f22 0x2ae46688261063a 0x1fa43fc8c2516ce 0x1a0c41686470f6e) (w 0x1e442e585bd0d9e 0x11e459f42af80c6 0x31046058b7305c2 0x16f415782051002)) (q (w 0x1b3c2e586470d22 0x1cc11787b7105a 0x2c09781a3031a 0x1f2407f80610fb2) (w 0x63204acc8f012a 0x1bc4102c1a7011a 0x96c0a442af81fe 0x11bc47382a68293))) (w 0xf941cf83e1075e 0x18c416864701ee 0x6ab 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,282282671486287042299224645646),(2,517963990832963606),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,80274013634694),(20,14161666199),(22,1040455772562309263),(23,113648325319747527796129848),(24,132506923581645),(26,8523328107792261324935),(28,86),(29,6752269527285920596103),(30,12214255649),(32,1121523314298642585),(33,1085459878837821574),(34,62871485180793112279236748),(36,76171476932436709029068832),(38,1080950782457438226),(42,1040418382992457758),(43,14228750536),(45,114363102224523),(46,139104932995279),(48,16107921555),(49,67),(50,936862535705043083),(52,4612231004565942009888),(53,66497856833787026402918539),(56,1491030),(74,72542264507877594175266838),(75,1414300715014610977),(79,116004315774998),(80,138550679371830),(81,113811735502881),(82,68725584298016),(84,1139543211708235809),(86,9335174029561348718773),(87,9335137983717805637662),(92,18943588250979731433760804757630607382),(93,517972787932512298),(94,126456119214201),(95,391843406298734606),(96,43435675926542),(97,1058466322848080019),(100,1121520566324584562),(101,1139547605325471858),(104,9335174030106943537182),(105,856725237389638850569405431838),(106,3166841946426044148030950735741811172514701338),(108,11585672299648100302898),(110,9335043359741414146080),(111,9335038901779036323954),(113,15089589791725851959306),(125,13208990287230585815078),(126,109412029908202684592807978),(130,824242854582894622),(133,31133529501157608485175306),(134,1932160251974828183),(135,139103053766856),(138,6715331001493094449206),(139,139104395567159),(140,9335174030110097776754),(141,66526628208672),(145,136903090692231),(150,10670751777),(151,193530153894035),(152,8043600158134588669966),(153,12617969311017995788295),(156,2332729671694228797331117286088726),(158,10551947481160811274251),(160,2028468768838668051405550337146913),(164,30226355480569972441407506),(170,8117553791811875733642),(171,544759510679432752772762665098),(173,1139543212648358057),(174,1080992561147732067),(175,4464634540573118095392),(176,114907086028887),(177,7674696801314141225096),(178,1245217),(179,9335137998014544224463),(182,76171477279255118197964914),(183,1121531011081502834),(187,7674624745370176069768),(189,10552519508132475691030),(190,1288047087694594062),(191,1288047087694561294),(192,1288079526508879894),(193,1121528812595175628),(195,1121528813870399654),(196,9298280541963484373107),(200,27489871306774),(202,1288077324264357913),(203,55315034689386229911437448),(205,175925618778137),(206,1032518461565267796313330081818),(214,10201727009),(219,91819019944070),(220,74962293205176722878677106),(221,98416089710726),(222,124804368777350),(223,222108060123170),(224,58830784749582),(225,95117554827398),(226,9335174027361318961352),(230,126454307012641),(231,9335137989766931775669),(232,194621209362531),(238,1324114369164140550),(239,1062978718233239690),(241,1058472920723611762),(243,100066833784966),(244,126455112851590),(247,1058466322915647630),(249,136355549880457),(250,132506654941329),(255,391843406298734618),(256,10201292833),(257,8671010162719537586375),(258,7637668203529170501777),(259,1058470170803470504),(261,1121528814205739153),(262,1139543212648267893),(273,11289920813158069854226),(274,131955221053592),(275,8338910206652945940594),(276,99517816004722),(277,100617327632498),(278,100067639189650),(279,131955288170639),(280,1062978718636040331),(281,8195009592078595304595242908794914),(286,136351656902713),(289,32342455257714145959862290),(291,517972787932479526),(292,138554571636778),(294,815239503753166984),(295,139102986379445),(296,129758144512172),(297,986402131404865678),(298,75264635367615903786565664),(306,12416606354),(307,15053101674829869383732),(308,1121528814138876018),(314,50583642390557),(318,9150125523854927757336),(320,9187518993483393589420),(326,1121523862779265176),(327,13060808273374600577066),(334,1058470171944542347),(339,16617195864489124752838068570528423962),(342,120960977133715),(343,8855369487924960895123),(346,76473745587108477003858034),(347,581898013867880926772034002967),(355,9186996507748172447766),(356,75264524660120516977680498),(357,132506990575761),(358,930967483791859861755208859682),(361,14499591248083033849922),(364,1040445326866129038),(366,1139547609620979900),(367,76473745650166570851860680),(370,1139547611097555175),(374,7416298266895443984529),(375,66194518502178602443915297),(376,6937391256114866212516770131591240),(379,136349643120727),(385,117269752556261899925921871),(389,31737992514565309171515449),(391,9335174030107010637969),(392,69520577260728968090386566),(393,14831714336),(394,138555109113945),(395,121510733349021),(396,8892371089404626256054),(401,12765556771658379026443),(403,12765628834200420605963),(404,12175256455500821782538),(405,16644243545),(406,12175328519691929477130),(407,139103053611165),(408,76171182131347190535807111),(409,9150666051479267647654),(419,10200817688),(425,1135026962529124384),(426,479134189820543367382294641976780527910926),(427,3813563557349565451057300626683036591835922438),(431,136905372786893),(433,1058472916629209118),(438,856757880895007686586643243027),(439,139104060121269),(440,1504246261309063182),(441,1504246261309030414),(442,1504245711217672206),(443,307044495029306095980255969332),(454,7637875372410832822414),(459,1294391),(461,76171477279255116050219122),(468,414381199335882783),(469,12470404365078758055954),(470,132505379938449),(472,120410819158130),(474,11807051250635759861792),(475,120410684416114),(477,116562393710707),(478,1139531116342493384),(480,139104931954781),(485,1058472919582457970),(487,1396179110497542182),(488,62478746290120709115696003224871436342),(492,9335137998015349612658),(493,13208332681419567013961),(494,9003002017000365203609),(498,2028466291749479180071686413492242),(499,1540279456911474758),(500,1540279456911474710),(501,1540279456911376406),(502,1139531116342476954),(504,1116979579207753758),(508,14942159955973921456143),(509,9335043359741346840601),(511,15052993573043099418649),(513,76473081472792229632860314),(519,1558296054712647754),(520,9335174030111171895410),(521,1558296054712582170),(522,132505379938511),(524,2332724718724998253256490438705158),(525,986399382491603098),(527,8080619774019407945867),(530,136349911810081),(537,4612167953621134778447),(538,1117024661197291551),(540,15052993575241854238749),(542,9150404802557564420126),(551,517963988618002443),(552,12765664863547799822410),(553,9298145413631751454874),(554,68727262109756),(555,1139543211104665800),(556,1085487920612253835),(557,3394561215127013769238),(558,1022601344229814078840305811543),(559,563016481727365219),(560,12322888959833657655327),(561,3813882065134531181969828853543102339344777250),(562,26599578080272879938953242),(563,43432857034774),(568,193520221225040),(569,193520221224992),(570,193520221159456),(571,193519952724000),(574,194620672491619),(575,194621209395299),(576,15705333875),(577,129208120270962),(578,15705358563),(579,15436898419),(580,132506990534801),(585,1441218405239021600),(586,708177872841365307330000511008),(587,1139547610090717298),(588,1085484072322023622),(591,9335169526511544582259),(592,56825306493165181198278796),(594,57181517660198),(596,1080963976328306711),(600,1044962122311278798),(606,197919140266056),(607,13283268087715086483494),(610,1751943688038268943),(612,1121530463137374361),(615,1139543210769096904),(616,981883686357368946),(617,777456570251949642312709128198),(618,9187564043223227007144),(625,8634058125027780444298),(626,986402131270672523),(629,1062978719843696715),(630,9335137998013873062076),(632,1139544860908748956),(633,490950638600355874),(634,200119438647372),(640,76171514199766513923932342),(641,70729761325728686972256298),(643,1121528812594897041),(644,1630362445917413455),(645,130307833176253),(646,1135039063399170220),(647,596734554919356978718689050764),(648,11585951457400028856375),(649,72542264494345350655131674),(653,12618090910408098897945),(654,203424281813093),(655,10604478497),(658,97863179329587),(663,134705409843314),(664,1085496716705767562),(665,1139547611097325726),(666,134155586912370),(667,134155586650226),(668,134154512908402),(669,124258908258418),(679,1139539913509404845),(680,931043344219167655751412285492),(681,921139219441970303187357696050),(682,139104933027954),(683,136905641074802),(684,9187564043223428407410),(685,139104664330354),(686,139104664068210),(689,139104932995150),(691,1085496716705276043),(692,9335169526508390031475),(693,47834259308566),(694,9298280541963484291187),(695,963141228878298764383592112151),(697,111830102944390724457275474),(698,716158662482206859),(699,76171514199764864320782451),(705,7859141725703172726934),(707,626470505813202230350223360140),(712,10604380193),(715,1288053135075696669),(716,4612203982418153496602),(717,4464526444836212367392),(718,116562259992721),(720,7637663695530825400353),(723,1139544860908814445),(725,432),(726,14351864145614343323654),(727,1035941727305842822),(728,14499438098204019736582),(729,14647012050793696149510),(730,213311967100962),(731,14942159955973048975366),(732,15089733908562725388294),(733,224856839192610),(734,3449143),(736,3514655),(737,3547451),(738,5866771763054372855950),(740,3318031),(741,420),(742,3186967),(743,118477903405421912725274630),(745,3318039),(746,3186971),(748,3318043),(750,131951999811610),(751,3514653),(752,579421832554398342737652990090),(756,8670956116770867437683),(757,1116992773615460380),(758,3547423),(759,216060746170402),(760,139104932503705),(761,66526292623382),(762,3187043),(763,3187015),(764,1711436585126035485),(765,30831297992210755663183878),(768,8523382166934332252302),(769,3547439),(770,4206308038458818846738),(772,36272091640008663909163026),(773,3383607),(774,3689646082557309173766),(776,3547447),(777,927840490828922958),(778,3383611),(779,4026941466),(780,1135043460169924701),(781,172630506700850),(782,14020088512500852293692),(785,11585068743626525687850),(786,98967590600871),(788,3547457),(789,3219805),(790,30226503095043413757911069),(791,1085494517682217105),(792,3318091),(793,14942313105852063088706),(794,15052993570294320398402),(795,3318099),(796,156547503123609431374476603121202731696160),(797,1103511116020621519),(799,1058466322848489614),(800,12415631392),(801,66196436616743308373516302),(802,3481935),(803,3514703),(804,139104396075196),(805,113260301500449),(808,3187027),(809,1053963273782313099),(811,1067469673812541582),(812,1139547607003398258),(813,3449175),(814,3514711),(816,76473745587108476802629746),(817,3416411),(818,3514715),(819,711649014735487006),(820,2515266406971510306941989988876316),(821,1035908187906162790),(822,470967413034733159802024464445375066095622),(824,9187564043219535364128),(825,9335137985368885264541),(826,563009332418183197),(827,131951194357894),(828,3247018813573319278607),(829,1116972981198831736),(832,3449191),(833,3481959),(838,76170370127790087701454880),(839,3416427),(840,3481963),(841,517249968935729370497669986389525625495586),(843,9187527987488173162550),(844,4021867635813772755010),(846,1053922586415644778),(847,139104060407989),(848,3383667),(849,3416435),(850,3449203),(852,75264524660120517112094834),(853,1139531116342124698),(855,1630431714076123171),(857,4464634540574997348384),(858,114363102093451),(859,10551929453568162258970),(860,1062974317032202355),(862,563016481593065532),(863,391851652568793113),(865,8486484145494968549408),(866,517973337956999210),(867,126454441230369),(868,3039553),(869,416),(870,8634112154473641828406),(871,424),(872,4243215057748501389391),(873,396364600662482975),(874,1058466322848104590),(878,9335174030109292347470),(880,30226503153600104652603417),(882,6937156039043260865820726036471826),(885,129207784661199),(889,626446022704158281875865084041),(892,1139547609016713330),(895,4612203982968177786906),(897,1139547610090487922),(899,43432857034778),(902,9298140911120226181146),(903,15905824860),(906,8389066784),(912,113652235457531251960594505),(914,50033080926239),(915,119857237147681),(920,9298239943588354654264),(924,124252666609715),(926,1612415116274950179),(931,7859263322892843270280),(935,1504245711217672223),(939,819735405792378934),(940,3948067152569081397327),(942,1414199006162493482),(943,26296202859679909463449626),(944,96723400707168341942788128),(946,8486430074260350001227),(947,1711436585662898236),(949,9150512849917301080096),(951,175925618802717),(953,1099002568523808882),(954,75264524637602519176577231),(955,76171514159220371703857267),(957,990912328840241299),(959,1134987379708313724),(960,2028466292051599846406918072688663),(962,116010692018355),(965,1080894149286420506),(969,50029926801422),(972,130870426281325365649817632),(974,4259615536234452585867547886477341),(976,131952201162905),(978,8080367507011749019670),(992,139104932823154),(993,13208332681419566997559),(995,1747451634826797090),(997,6937153602761000305435512970862614),(1001,75264524651112766155096154),(1005,9298140884735168348190),(1011,1053941280395296874),(1013,1080951332146405469),(1015,86447493973113646958772238),(1017,1116991675178483832),(1021,76171514199766513923268722),(1025,136904768413849),(1028,126457729998987),(1031,2028404385074337255021406727520262),(1034,1504246261309063238),(1037,113813011112078),(1038,3383583),(1039,711649014735487009),(1040,1288079523354763286),(1041,10552654622726823018518),(1042,3449209),(1043,1058473471284658290),(1044,193519952723999),(1045,3246987262537337356310),(1046,428),(1048,50029926801430),(1049,17594266599438),(1050,413),(1051,66527433523256),(1052,716156463526002742),(1054,5906235424),(1055,409868250168680467),(1056,1135044010866090099),(1057,66528238829624),(1059,1058466873409683663),(1062,1139531116141191322),(1063,16107405373),(1064,8043496572600890507354),(1065,1288079523354763278),(1067,932325396946477086),(1068,1396182408629731366),(1069,9298276030114432434290),(1070,132506923434157),(1071,139104596893867),(1072,2629947),(1073,1058470171944525939),(1074,9334597487985141678112),(1075,1139543212648366288),(1077,1139543212648317130),(1078,37783396492987540009615392),(1080,1139531116141191283),(1082,1585335794418778144),(1083,3514721),(1085,1139544861982818365),(1087,3416379),(1088,4612203963174552338454),(1089,2028404386586158621334096824188946),(1090,1121528814205788361),(1091,132505043869805),(1092,13356528191232302202922),(1093,129206173646957),(1094,2810167),(1095,76473745654662473360932978),(1097,558506282278354978),(1098,3088727),(1099,1121528812259319953),(1101,472934040799182882),(1103,136351656386614),(1105,3416445),(1106,14315123807345938333762),(1108,139104932528242),(1109,1139547610090455154),(1111,139104932921458),(1112,1040455771153162409),(1113,139104395854029),(1114,60149335690997480485543961),(1115,2028471242300489109506482273075206),(1116,16912711741),(1117,126454307012669),(1118,8633787858466026315806),(1121,32989040082969),(1122,9298276030116244635762),(1125,1035914786183626779),(1126,1085495069049110734),(1127,4026990624),(1129,1121528813870399694),(1130,1040445877024596103),(1131,94909975115782900881260664),(1132,136351858475181),(1134,4612208486565724749856),(1135,846820507706706249576388157522),(1136,6107562013),(1137,1396182411850997810),(1138,63779392602162),(1142,1058472916428152946),(1143,9298275992726473170974),(1144,166033436753934),(1145,1117021357562339383),(1146,16617155269953007911884985071055224838),(1147,13651153631026661179442),(1148,136349642858551),(1150,128108541304966),(1151,1612345298024710199),(1152,1585333595462623264),(1153,1058466322848465038),(1154,129207784038539),(1155,1121528814205796553),(1156,1121530462801936498),(1159,111834973357709642949214290),(1160,139104597278781),(1161,981884777949028379),(1162,1139544862318485724),(1165,1396179110161997862),(1166,1414193508939915290),(1167,10551929466762301792281),(1168,134704335569011),(1169,1085481323139809415),(1170,1139527816330846322),(1172,7181140018),(1174,138553096110173),(1176,1612416766616289350),(1177,9298276019114752237646),(1178,1058466323049865370),(1180,1585333595127021600),(1183,1135044011469906035),(1184,13872496542762007986201),(1185,8634067138824910782578),(1186,136904701452405),(1187,16710967353),(1189,1117012560395837527),(1190,1414199008578387999),(1192,139104060407869),(1193,1085481323139833991),(1195,13430860056902564069418),(1196,124259646742642),(1197,1017933926604423282),(1198,1058466322915647686),(1199,16712106153),(1200,472934041403162658),(1201,124807925784691),(1202,563016481593032760),(1203,4612231004563861405727),(1205,4612231017210795745367),(1206,68725584314442),(1208,127007620407462),(1209,1099007517198532722),(1210,8634067138824709456076),(1211,11438062316066542919730),(1212,136905372786896),(1213,1139547610761887858),(1214,16174940265),(1215,15201202598604197003289),(1217,9298240006262598221958),(1218,9335169515515353694236),(1220,30790016974870),(1221,17594266632214),(1222,70730536206127803474788490),(1223,1085494518957400233),(1224,1585333594590093344),(1225,172626681258013),(1226,68725382578205),(1227,4026875930),(1228,68725584363552),(1230,3355787290),(1231,139104396075216),(1232,114363102478471),(1234,1035942277397692616),(1236,1035948324778795213),(1237,74962256293718157952106630),(1239,76473598062703732787036274),(1240,136904701657257),(1241,1139534962821079154),(1242,1121523315976364201),(1243,1121520564311597170),(1245,371),(1246,1040455772629557383),(1247,136905574195431),(1248,9335169526510470668403),(1250,129758143275051),(1251,1414189112973738015),(1252,1058472370229600461),(1254,7674624745370176069774),(1256,297140974714950986839901093940),(1257,891425031574011810672575840326),(1258,11437373169657520209951),(1259,129207784546474),(1260,16175169617),(1261,8707921672962785788108),(1262,1950089428668399638),(1263,12618090908207934595091),(1264,1121528814205984976),(1265,124259109585010),(1266,8634058125577939419334),(1267,9335151511563212128460),(1268,8296213655892576140887563882840074),(1269,1121528813870293106),(1270,32040297801453765893636102),(1272,10551929453568162258958),(1273,11807033199946923212832),(1275,16174940269),(1276,9335169523761758765171),(1277,113260302041103),(1278,9298240006267967611082),(1279,3506207),(1281,12618090910408166268998),(1283,1085494517682487497),(1285,307042076919304348452287299590),(1290,16711614581),(1292,1062978720179503218),(1293,110025605586145804856950858),(1294,70730241049186286936604787),(1295,11807033183452638183479),(1300,70730278001253119375802483),(1301,990912328773484659),(1302,1017933924591100018),(1303,9335110974215340597362),(1304,1504253408134668358),(1305,8296332496021207130562548075782162),(1306,846853145309220565352855535686),(1307,1058466873409265803),(1310,1085496717980950733),(1311,31243321878943707634555287773012210295862385197087),(1313,63225677144086),(1314,8892371075658583056529),(1315,1085497268072161425),(1316,127008761258150),(1317,63475173277808086433841299),(1319,445884951620042758),(1320,132505110683753),(1323,56628540162062),(1324,120960977158219),(1325,8486430102296889712670),(1326,1139547610761625714),(1328,109412361949593259968118818),(1329,16174096465),(1332,1044962122311057576),(1333,138553096011869),(1334,1085496718383489169),(1335,120406858768467),(1336,1085496717980852429),(1337,1135026963468754974),(1338,1058470171004977307),(1339,1121523315976560841),(1340,1116992773749678110),(1341,1139547610493157490),(1342,14020966784797604806688),(1343,175930249510944),(1344,1017928976721657970),(1345,136905372786914),(1347,63779392733266),(1348,7600770212873514508310),(1351,1139543211641249949),(1352,1558296054712647711),(1354,343),(1355,6752269527285920612497),(1356,3948013107173992423450),(1357,1139531664151781490),(1358,11289920817006494769170),(1359,1017933374499733618),(1362,130306826453197),(1365,199018785882147),(1366,48384350666774),(1367,119857371365409),(1368,14351864145615215878150),(1370,68725583904799),(1374,1058470171206344843),(1376,109412029908191688335450154),(1377,4206308040108220506130),(1378,128653464518689),(1379,9150666051479267508390),(1380,1292580927314640918),(1381,1121520566325100658),(1382,5903674262249740066952),(1383,1058460275534569670),(1384,136905372598473),(1386,206716307021912),(1387,10551947485560401297439),(1389,128653061865505),(1390,136905372786872),(1391,6174736416),(1392,1630361895557480459),(1393,1044962121035997319),(1394,121510330515570),(1395,9187518997333362139250),(1396,136904701190297),(1397,981884780364947479),(1398,623994324019996184319509495980),(1399,1121530463137489065),(1400,252231817850249238),(1401,203417369329699),(1403,1121528813870047385),(1404,37783396492985339107278880),(1405,75264524660114467851583518),(1406,139104932528309),(1407,1950089428668301334),(1408,15052993573043837698114),(1410,1135007172125237302),(1411,4206308038458818846747),(1412,15089733908563597942790),(1413,1441220608355901472),(1414,14020966716625668972576),(1415,1139543212648317117),(1416,200119438647377),(1417,175925417476121),(1418,139104395829393),(1419,819754099772031030),(1420,139102986346675),(1422,262466865186225991416331493382),(1423,120960977551507),(1424,4612231017210124369952),(1426,14831779872),(1427,16644964441),(1431,76170444013849974603464852),(1433,1666395641519816759),(1434,1058472919313989746),(1435,1855551773738754108),(1436,1040455772562309254),(1438,9335174026812368273522),(1439,1040455772025569414),(1440,1085487370991165530),(1441,119856968712225),(1444,1058472919582482546),(1445,1040445877024710791),(1447,1139531115805270173),(1448,129207784521866),(1450,9335174026808475754610),(1451,986399379404505203),(1452,12322888959833724805134),(1454,981897979068268571),(1455,1058472370161959051),(1456,927828395126538267),(1457,131951999811611),(1458,1085496717980573866),(1459,100954161410918086504693774),(1460,8389017642),(1461,50032946708506),(1462,810742502202261534),(1463,12765628834200420999199),(1466,1058473471284396146),(1467,1139547609687761010),(1469,139104396075240),(1473,136901345615986),(1474,1010265462141132818458998226976),(1475,66526292607008),(1478,124806650757288),(1479,1058466873409249419),(1480,1139544861982433437),(1485,136905372827879),(1487,6174670880),(1489,8117553796209922244754),(1490,1747463182584586274),(1491,136905372598441),(1492,199018853261410),(1493,9187564044872695849074),(1496,111833718681875605451677746),(1498,9297978718315480530976),(1499,1396179110161997846),(1500,1121521114201645228),(1501,1621361843598139471),(1502,109416420787265219813277726),(1504,9187564043226314096808),(1505,63229099917365),(1506,128655074705451),(1507,48362825760364177378099336),(1508,1080963976328536086),(1509,1630433370859986986),(1510,1117019163639873575),(1511,132506722099345),(1513,1085497268139319441),(1514,1396163716931960851),(1515,2818842650),(1516,8117414156033902870561),(1517,136355549462585),(1518,14942425704639981224002),(1519,503638508511097502809358322315360639270946),(1520,15053106169082238533698),(1521,13872496542762075299913),(1523,60755311652693745165607057),(1524,117570471175457090184601610),(1525,55617266144289887205113992),(1526,63229099696154),(1527,1058466873409659027),(1528,76472675473257231524511897),(1529,136355146301483),(1530,1058466322915647623),(1531,16107421729),(1532,123323642009943586420613158),(1533,9335137998015014060238),(1534,4026990623),(1535,117277242001913666288795682),(1536,119857371906075),(1537,1085481323140030609),(1538,7748434218219788238904),(1539,1139539913039519859),(1540,19109680905700217568058613775313666079),(1546,63225945579546),(1547,55616380669045303061651592),(1548,14315123812294747291714),(1550,1693419987324821559),(1552,1117005969499996217),(1553,9150404814659709632569),(1554,131956831862823),(1555,131953476337832),(1557,13651108582384393183287),(1558,1080910095158149172),(1559,1135035763588415581),(1561,14942272563556993163270),(1563,16107405345),(1564,136350046027809),(1566,86871888756769),(1568,16108044331),(1569,86447494243330724112629774),(1571,16107372577),(1572,10604445729),(1573,139104932520117),(1574,1080990368231252039),(1575,563016479982411856),(1577,1135020366264770638),(1579,1441220608355917856),(1580,1139543212648317100),(1581,1058472371437559947),(1582,1135026961186545691),(1584,1585317101915709472),(1585,138554169589803),(1587,3246987262537337356302),(1588,1135026966689980494),(1589,9298275991627162337311),(1590,12618036865563303231567),(1591,8670987639219748421766),(1592,1288047087694618638),(1593,7859263336086982803592),(1594,16107372633),(1600,991321),(1601,78621994049578),(1602,1058472370161983627),(1603,1116979579207491614),(1605,1139547611097522389),(1606,1121528814138876077),(1611,5866753748655930482823),(1612,9335110967616660021387),(1613,7181058074),(1615,517964540790104090),(1616,15827824379233628250182),(1617,1504317179809054790),(1618,12765664862997775466522),(1619,710607809089796809353274302490),(1620,139104932823221),(1622,11621840609843316252698),(1623,213313578180684),(1625,981897982156300435),(1628,1139547611097522345),(1629,132506654998697),(1630,66496823744058005826723980),(1631,58830449360938),(1632,359),(1635,936862535235395729),(1637,113260167282749),(1638,8389492828),(1639,6107250717),(1640,463919145969901590),(1643,175925618794525),(1644,1080965627676819609),(1645,131956025319451),(1646,63225609928730),(1647,13208954238642357321766),(1648,846853145309220564801958363154),(1649,15201202598604196995097),(1650,7181139994),(1652,8389353503),(1653,1116981228945211420),(1654,56630150881291),(1655,5903674260600472608903),(1657,12765664862997775466527),(1658,1058470171139219594),(1659,131952201146521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec2148b0115bd 0x318414f82a102d6 0x35c0a48355058a 0x1e840c68073025e) (w 0x1edc41a86210cde 0x1fa43b880ab055e 0x1f2407f80610fb2 0xae403180950f22)) (q (w 0x17e2097c7eb012b 0x310435d831b1116 0x265c41a827503ee 0xaac03081290fb2) (w 0x32c1d185128293 0x5242cd880d1016 0x4a403087d9109e 0x1f243c881470e5e))) (q (q (w 0xae40978147186e 0x17143974095812a 0x9c4117819b0de2 0xae43c888350c42) (w 0x982065c0950e26 0x4be12b8271184a 0x202a0a4c2710335 0x2504271838d02de)) (q (w 0x1cbc29e84830de2 0x9c40a485390a76 0x614097818b1792 0x16ac31086b10c22) (w 0x3143c887c9106a 0x32c0708109018e 0x18404a8713001e 0x311c58986e0818b)))) (q (q (q (w 0x1fa43b888350c42 0x1843ec80950e26 0x286a04ac0c50f6e 0x8444cb40c58642) (w 0x1843ec87930197 0x42604a874d0332 0x35c0808cf70241 0x52621483a8825f)) (q (w 0x1bc40d4806d02ae 0x66403087d9001e 0x42414f80950e9a 0x213c3e4812f19b2) (w 0xc141bb41098212 0x9ec4a086bf0afe 0x179c41287e91016 0x2074337887508e6))) (q (q (w 0x4be0cc87c9032a 0x2ddc4558bb91151 0x10a44068b13025e 0x1884337847310ea) (w 0x1f2463a8195103a 0x8ac0cc81090e26 0x2543a680610fb2 0x1e440cc878a8213)) (q (w 0x42604a874d0212 0x11cc43a823b06ed 0xc04412866f0afa 0x20ac3af85e7103a) (w 0x66407a86b708ca 0x202c3c887e917b6 0xc2441b412f964e 0x5be03185b282af))))) (q (q (q (q (w 0x16da003c063000d 0x18c2dc418580c6 0x65603189e88317 0x18ca117c0630cd1) (w 0x18c452427580c6 0xb160318634855f 0x16b2169c06305a5 0x18c2d8435580c6)) (q (w 0xdde0318a3286c3 0x28fa1bcc06313a1 0x18c31c438d80c6 0xebe0318b08873f) (w 0x1a62085c0630215 0x18c5ee43e180c6 0x105e0318462880b 0xfe2221c06317c1))) (q (q (w 0x18c5f443f980c6 0x118e031860c888b 0x10e2232c0631561 0x18c349443980c6) (w 0x12ce0318c3288df 0x282a1ffc06307fd 0x18c44144e380c6 0x1486031880e8a27)) (q (w 0x18b22afc0631601 0x18c06a457f80c6 0x16360318b8481ab 0xc2a2d4c063194d) (w 0x18c0a0430b80c6 0xf9603183e48283 0x3062269c06309a5 0x18c47a45ad80c6)))) (q (q (q (w 0x16ce0318c088b63 0x16aa031c0630171 0x2e63c88c2515fe 0x15fa185c48d0615) (w 0x5cc54441938326 0x4a40a785dc8aff 0xae419d84270b6f 0x16de15c85b68b73)) (q (w 0x1642db841506f9 0x235a2dbc3b10676 0x196c43f83e707ea 0x139401c85cb0d96) (w 0xf2c201897905e6 0x105402d839d0572 0x109c1d8849905c2 0x2f437a405b8676))) (q (q (w 0x16c4d480090306 0x109c1d88459082a 0xcec129405b8676 0x109e04386f08807) (w 0x16e19d805b04a6 0x16c02c833b1035 0x2e8c1ae86b48933 0x53c2db82b9001e)) (q (w 0x2d7c24244e580b6 0x164272805712b2 0x3c0a78ba30932 0x139615c805b0b6e) (w 0x16e602d85b70b71 0x16e44df8b870091 0x15c1eb8539042e 0xdf401c838306ba)))))) (q (q (q (q (q (w 0x147c24c83bd09ca 0x53c02c85b71746 0xcec00782b900b6 0xe404f841e8093) (w 0x292436b8023003e 0x6fc0e9812b030a 0x1cc04788f10db2 0x116437486db008e)) (q (w 0x4a412985ab0c06 0x24a4672821b0442 0x116437b86ef054a 0x8e19d80490902) (w 0xcec007880916ad 0x1b5a011c0230092 0xe0c27786f70cea 0x53c35a86b9187a))) (q (q (w 0x8c14e82b916ae 0x12419d800f08b2 0x54c09485dd0047 0x8e011842680b7) (w 0x100a04fc12b132d 0x2d5a011c05b0046 0x16e024833b001e 0x20f2011c023029e)) (q (w 0x10c0d5812505ee 0x1bac4f384590a3e 0x312c125826b095e 0x168c27881c9048a) (w 0x21c40a782b90012 0xe0451583d30072 0x8c20e80291012 0x16c02c833b0092)))) (q (q (q (w 0xa602d86b50706 0x164014881b021d 0x8e011833b00b6 0x1ada014c3b115cd) (w 0x1072021c0f51592 0x2012024c1890ada 0x16e403878f18ae 0x23c00780090b41)) (q (w 0x1cc05f41ab8806 0x6ac20180870dbe 0x21c36c802300e2 0x1b7a043c403011e) (w 0x202404340bf81ea 0x54c0a7851e8357 0x19d43a94253810e 0x26ec296839d077a))) (q (q (w 0xa74274847909de 0x4a45f6821f0e96 0xdf41c1881b00be 0xcec011873b04a6) (w 0x54c0a7871b00b2 0xa8c67242f7810e 0x4a438d82f700aa 0x21c0d58153029e)) (q (w 0x180405f898a85ef 0x1640d580710252 0xbdc1298023010e 0x201c3ce872c817f) (w 0x14e410b8c9b0f1e 0xef4329842907ae 0x53c09480bf0762 0x8c02c80711036))))) (q (q (q (q (w 0xcec1e582f704a6 0x2fe0d5808700be 0x10c5e28911132d 0xef4087839d1242) (w 0xb8440d8129001e 0x1c417b82530702 0x2fc01180590676 0xaac4cb40bf810e)) (q (w 0x7fc5e2871f0f2e 0x94c0a78129017e 0x8c043807105ee 0x211c214845a817f) (w 0x4a407a8043073a 0xdf41c1838105c2 0x8c03882f704a6 0x21c02c833b017e))) (q (q (w 0x2e1c2c087948087 0x12ac32b863b0086 0x94c05f829d09d2 0xe041be80710706) (w 0x21c02f80590356 0x31ba011c33b0046 0x8c0de802317de 0xfbc1174043963e)) (q (w 0x2e7c4148a3107e6 0x20d433786cf0c8a 0xe1c120889a80b3 0x2e1c421883717fa) (w 0x6643a9405f8332 0x2fe1aa82ae810f 0x14c2067c217019d 0x6ae1c584f90462)))) (q (q (q (w 0x1c1a0ffc14f0835 0xd3c45b42318252 0x148c12f42418602 0x20ca129c2730afa) (w 0x2d8c2ee425f8cf2 0xbde1928ae0853b 0x1b1426d849d0aa1 0xaf42dd88930d5a)) (q (w 0x1b3c34882a50542 0x2ea42ca84f4864b 0x15ec421849d078e 0x1a5415782790a9a) (w 0x339405b83550216 0x1a4441a86bb1252 0x14414c433b8d9e 0xdc33b435d852e))) (q (q (w 0x6a4090812501ae 0x185c12d898a878f 0x100e0fe852087af 0xd5432680770711) (w 0x10ac21685ad05a6 0x107e1aa85b485a7 0x109e5fa83390085 0x2a02216c2f30631)) (q (w 0x3fc2e244598906 0x1b4159817088b7 0x5c65c6820680db 0x1cdc53c8965082d) (w 0x20b436986470cba 0x105e17483f5189e 0x1e42060c2e90181 0x21842494499843e))))))) (q (q (q (q (q (q (w 0x177c06a449d923a 0x27fc56f8b9f17fa 0xac419781ce895f 0x13362668612839f) (w 0xe141b8834b173d 0x16b21b8c82d0c8e 0xd842e744e586aa 0x1e041fe82ae89d3)) (q (w 0x20b42e0813d088a 0x148e27c805689eb 0xd54298c4910b69 0x6c410f81f90a52) (w 0x265c0fc84628a9b 0x15ee2d585c30532 0x4a2d0c48314d1 0x106a036c0d700da))) (q (q (w 0x2fac11645b7866e 0x184404b426584ca 0x51c65e40978b86 0x25e04b85aa8b73) (w 0x290a2dfcc011829 0x33722e7cc15057e 0x16ec16245db8252 0xe1c1e483788bbb)) (q (w 0x1d9c37f8069161a 0xa9421780a51332 0x188436588a316d6 0xae43a54069906a) (w 0xa6c10f813b0f1e 0x20022f1c1f906ba 0x1d1c1dc45e5979e 0x23cc60245e7831e)))) (q (q (q (w 0x11c461786f9100a 0x1e3c3f2876d054e 0x20b443b87b50fae 0xa9e56280390572) (w 0xfcc235866d0281 0x1ed44168665054e 0x1f5c01c87e50eda 0xa9e17c85e08283)) (q (w 0x2a7c2428141131a 0x99404480170012 0x52c2f381290572 0x67c396818f19de) (w 0x2b1408186ef006e 0xa9c46a414195b6 0xafc48d42658012 0x75c2d58c150c22))) (q (q (w 0x3bc1f242a78fee 0xa9c13287b50b9e 0x52c3eb81410746 0x1db40448cef0252) (w 0x1cb415c878f0fca 0xe456d86ef033e 0x118a0a0cac5031e 0xb0c4c4826103aa)) (q (w 0x1e3c3f285ab0c22 0x15d407080470572 0x2b14377819f0e5a 0x2b320a0c1410d3a) (w 0x51c06b84a10132 0x92c0f88012828f 0x26404d8c170a32 0x27428b409b8412))))) (q (q (q (q (w 0x26c2dc811f0a16 0x35c22d8801028e 0x67c396814101fe 0x63c5628adb0dde) (w 0x5bc31e832c8137 0x20c463084f4813b 0x11da0a0c8350cde 0x110c2af83eb0602)) (q (w 0x298c41b41478876 0x1a2425e41f1907a 0xb3c194420984ea 0x1440298cbe8497) (w 0x99610f826280a3 0x9d607683e306ed 0x22bc153c4c7021d 0x11e449842bf8f82))) (q (q (w 0x1d8c03187d4859f 0xca615288c285f3 0x1f0c13182170a49 0x1b443c6437783ae) (w 0x2b7a1f1c7830f0e 0x163c46743e590ca 0x116e13d8adf1086 0xfa2235c48317f5)) (q (w 0x20942de865b04a6 0x11de44d857884a7 0x12864ff85b31941 0xd5a0fec1fd06a9) (w 0xc0400e804b069e 0x262c4198adf0cba 0x1f4441e882d155a 0x9021abc0050ec6)))) (q (q (q (w 0x2b7c41e87af0eb6 0x20cc025801d04be 0x20b432e83e91316 0x13d61d88aca8483) (w 0x20b432e824107d5 0xbc42fb85ac8483 0x20f432e8a030602 0x25e2178c82d15be)) (q (w 0x1944157450b8706 0x28c421b8387146a 0x2b7c41e865b0c8a 0x141a292c5cb0d9e) (w 0x296c556458f93d6 0x143e545b38482 0xf8c2e580e90cb6 0xc9e193835487c7))) (q (q (w 0x1dc0be80530181 0x28c41c38c6d0832 0x3cc2f6865b0c8a 0x172c3678adf107a) (w 0x10661748cd10b56 0x319a2e7c1850bfd 0x3d413245e18252 0x17de030867684cb)) (q (w 0x2c9c3fc87e90831 0x17fe2e586810e7a 0xfd443a877d0941 0x3b4079818a8c03) (w 0xbc409c8b6b0abe 0x1a0439e84188273 0x3cc193460d8b96 0xe8c1d485ad01da)))))) (q (q (q (q (q (w 0x208c3a888050ef2 0xe41f983f51296 0x1dc425087d8864f 0x1f7c56b87968943) (w 0x6c40d782148c3f 0x18ce16a82fa8c5b 0x292a21ec2a50879 0xedc1158101029a)) (q (w 0x3d415b87828c6b 0x18e61fa825e856f 0x1de43fe80630f75 0x1492031c24107ea) (w 0x1d4a120c7830f12 0x1e642d5463b887a 0x19fa329c1fb0c9b 0x16d232dc47f0316))) (q (q (w 0x2b543f846699616 0x2e7c1b484128cdb 0x66e13d819a86d3 0xac4159815b0fe5) (w 0x1a7c5c6415b8c92 0x1114181427b951e 0x1fc43ca88050f02 0xc0e41685c1027a)) (q (w 0x1a5424580c50fc9 0x104e1fe82c4818b 0x25ac543820d010d 0x2b140c5867f08fa) (w 0x2dbc19180f30852 0xe8c1b681811522 0x126c39280391872 0x17040b986cb0cc6)))) (q (q (q (w 0x204316882d0cba 0x7720c0c5ab0c06 0x12f42a082a102be 0x1a2c16285b50bfa) (w 0x7c0c5835506c2 0xcb4010874e82bf 0xa541198631030a 0x57c478820d842a)) (q (w 0x1c1c0bd813b026e 0x2abc3ee899106e2 0x20431681810fa2 0x170432388770c06) (w 0x1b2c41685ab0d46 0x5ee1b2849b02e6 0xabc190883f06a9 0x170409e87890f1e))) (q (q (w 0x11140624181905a 0x10ac4c881810282 0x21dc63083690606 0x1f44c5813d0d5e) (w 0x31641685c102fa 0x2b1209ec9250ce5 0xe41b2846b1532 0x275c659414182e6)) (q (w 0x85c0fb8a9f0796 0x120c152894d132e 0x5040438a99158a 0xe409f86cb10fe) (w 0x5ec1b281730e4a 0x9cc5758af08283 0x188c02f41818f0e 0x95c01c894b03f6))))) (q (q (q (q (w 0x1f5c365887f0302 0x1d8c1b2849b08d6 0x5cc55787dd0fa2 0x6fa0bdc17b0282) (w 0x26445858233880a 0xa9443b862912ce 0x5ec3ef882d0b56 0x1d8c3e88aaf0fba)) (q (w 0x24720a0c1730282 0x5ee3ca8813054a 0x442181c2a50939 0x49c0908037018e) (w 0x44609c8038818f 0x14741d18af30271 0x1e4c35180750072 0x50409f849b0d96))) (q (q (w 0x337407884028243 0x1ed43c188310f26 0x5cc3d7875b16ba 0x1e0c62b87bc8273) (w 0xe4c37b43238f76 0xda655a8806865b 0x88c1b6c3f90c0d 0x3b4201c2390797)) (q (w 0x20c43c98c9b19ca 0x2d743ad82570072 0x48423587b502e6 0x3d401c44bd8282) (w 0x3084311caf10a83 0x12f60a084bd0f06 0x10b2276cb0f09d9 0x10b6226832f082a)))) (q (q (q (w 0x267c241838f09d9 0x5260a48038889b 0x293a276c8b313c9 0x326c6728cbf0472) (w 0xc6c218872d03f6 0x1d403d80ed06fa 0x1e4c41883a900e6 0x12f42268039027e)) (q (w 0x32ec26846318242 0xbcc31881cf151e 0x12f4226814909da 0x339437746318242) (w 0x156c0a485a3053e 0x4fc3188393082a 0x52609084bd089a 0x20c411c80b30795))) (q (q (w 0x12f60b982ba8797 0x5240a08ab50f79 0x89c5a481708c63 0x89e241800f067a) (w 0x15c17984c3104d 0x89c0dc822b13c6 0x120c4c789bd14e2 0x19d655a86f6844f)) (q (w 0x326c41f840319c9 0xc6c55a813f0efa 0x1cc33a839306fa 0xda424d82570006) (w 0x4840a48631044e 0x2d044cf4121897a 0x74c03988f08293 0x11021b4c4b706fe)))))))) (q (q (q (q (q (q (q (w 0x17f410b862b1326 0x90c0e981dd04d6 0x100e12b826d04f2 0xb841f383a103e2) (w 0x38407680f306d2 0x2b7c5c38357069e 0x19743328393064e 0x180c2f685c30dce)) (q (w 0x12043eb85ab105a 0x126c0b980390292 0x1eb43ee87d10ec6 0x5262c581410242) (w 0x3b407983c30805 0xb841f583e701c2 0x10a41a784ed01ba 0xe4c4a58adf170e))) (q (q (w 0x20b42e186e70cba 0x113401c87d70b56 0x1d8c24d858b0292 0x4843d687dd0fa2) (w 0x25f42bc41498282 0x13bc2c986c1104a 0xd5e29f82a50a2e 0x2d043ee80391296)) (q (w 0x194c3eb44418fbe 0x1f7c1528441044e 0x1eb43e882570292 0xb32090c1210282) (w 0x48425e41418612 0x5260b9864a8243 0x89e27b827b093d 0x2cba090c1990241)))) (q (q (q (w 0x80c4ac89e30452 0x2cfc5a888ed01ae 0x235424185670372 0x1c943db42038726) (w 0x48413dc7d90453 0x1e4c03a8110859b 0x44609f83650936 0xb3409087710fd2)) (q (w 0x110409087d88883 0x1c1c3db44418332 0x3846398712889b 0x20ac35f897303e6) (w 0x2c9c170855b16ea 0x195c0f088b10072 0x28640b883830702 0xcf455e89051692))) (q (q (w 0x120c51789bd0cee 0xf2c00141098212 0x4244008c9b19ca 0x1dc466d8ab5101a) (w 0x110409082570936 0xe09087d9059a 0x1104090812f0071 0x1f72084c13f0006)) (q (w 0x66400181090302 0x4dc0af820c8007 0x20cc41686470276 0x1c1c2d586030c5a) (w 0x1ba4084c99106e2 0x1a8c4fd86e30dea 0x5cc41a86cb0cde 0xc26b84070936))))) (q (q (q (q (w 0xe1421d84748243 0x16ec1ff858c825f 0x6fa0c0c12f04ee 0x16c42c641e184ee) (w 0x29fc3138877025e 0x394071818503c2 0x86c5d88b0c81c7 0x29fc071827d0a8e)) (q (w 0x1ccc0ad84671026 0x4a4095813b026e 0x1fc43bc87bb0e0e 0x1aec2d5862904ae) (w 0x38e36586a3106a 0x108409480cb02f9 0x24542d283d3053e 0x13dc523810f00ae))) (q (q (w 0x3962d585ed1382 0x19bc3de87f50211 0x10ec2794109906a 0x2c2c35e81e18b26) (w 0x18b408482a50a7e 0x1aec2d586030c52 0x11943344109906a 0x1ec3d7875b0f7a)) (q (w 0x18a4084820d8102 0xa9406541098b56 0x1c1c0be87bd0197 0x1a8c07180e50212) (w 0x4842d586cb0bda 0x135c00184070936 0x1b2c351810881c7 0x1c1c3dd40e58e0e)))) (q (q (q (w 0x127438387828213 0xa7c21081290212 0x15c48a85a507a6 0x270427b8a47021e) (w 0x2da42b787c68213 0x87c1528467119e 0x1de43dd87951026 0x101c07242778fe2)) (q (w 0x484084827709ae 0xb3624d800301c6 0x23dc200843b116d 0x2be446e813b01e2) (w 0xa9418188810d42 0x24cc3de8621043e 0x1d6c19187831842 0x42413b82cd0f5e))) (q (q (w 0x38e00180e30242 0x11f40df8543150d 0x5c1d781850cfe 0x112c5c7839d0cee) (w 0x4ec09b8b630d56 0x5cc26b849b0252 0x1c1c03087e90ee2 0x38c40580e30006)) (q (w 0x202a084c0e30f6e 0x135c203849b01ca 0x1edc08480e30006 0x19c02240e381c6) (w 0xcfc48286f508a6 0x209c25881e50372 0x256c02b84c31492 0x120c4c78a2d147a)))))) (q (q (q (q (q (w 0x2e92022c23107b2 0x19b4316805f08ca 0x16ac07986b10c06 0x20412f8707106a) (w 0x126c022805f87ea 0x11607180030072 0x19bc1d7812f0abd 0x97c41a898b00fa)) (q (w 0x1de440981099066 0x11415b86390fe2 0x38c00183d90072 0x48602f8038808b) (w 0x48440541b98936 0x28d2022c0450936 0x6fc32884050602 0x9e432e84370b6a))) (q (q (w 0x2e1c5fe89ff12ce 0x1ef4090c3f5054a 0x1ebc3ad87bb0463 0xc1ec8039080e) (w 0x11607180450f6e 0x38e27b81670a2d 0xc5c135821718d5 0x19ec17989630186)) (q (w 0xe4c01a837b084e 0x8c37580e30672 0xcac45a8716806b 0xe4c01a81ef06f6) (w 0xd601c83390dea 0xbcc63883170e65 0x7bc1bd842700e6 0x188440e86f50726)))) (q (q (q (w 0x204c01a826d14fe 0x1aca01ac33901c6 0x10c1c18ae30972 0x21b2061c339084e) (w 0x30c21483171172 0xcb421340c38a7e 0x55212fc0e3062e 0xfd4061825f164a)) (q (w 0x8c0b980e30072 0xc01a8339140e 0xe0c2f04035808a 0xd440540c380e6) (w 0x30e06185e882ab 0x1842fb8b5717ea 0xe41fa80230672 0xc022803502aa))) (q (q (w 0x59c656817a806b 0xc5c20d84270252 0xe407a81910e66 0x281c01a8795043e) (w 0x55602280030672 0x59e0b3810f084d 0x87c13981290ebd 0xa9445c87970836)) (q (w 0x21b42cd87968323 0x108a0c8c19107ea 0x10a421380430186 0x59c01c819107ea) (w 0xc19c8a07006a 0x94a061c155008a 0x46c01c415581ea 0xd406184348237))))) (q (q (q (q (w 0xd6001804503c6 0x1162022c7070f79 0x120c4ad83b111da 0x59e152861c8187) (w 0x64621480a9010e 0x109a01ac1990069 0xce41c98a07062e 0xbcc1c8837a84a7)) (q (w 0x43c26188cc84bf 0x2043f742778902 0x170c46b86bd0f7a 0x5cc41685ab0b82) (w 0xc13b88b9056f 0x1c1a13bc429006a 0x12ba166c17316c6 0x1d6c3918b611996))) (q (q (w 0x9dc0b982cd0f5e 0x1af43cb42778852 0x17ac095891d02f6 0xb362d588cf0b86) (w 0x1eec402808111e1 0x16ac33786031202 0x292401c81d3106a 0xed2181c0350902)) (q (w 0xc5a196c8350c42 0x10a400182770606 0x14c454342778332 0x6dc0238a4f06aa) (w 0x3cc1358af303ca 0x2c6435280e101da 0x172c2bf8235049e 0xecc1e9803909e2)))) (q (q (q (w 0x25d4514839d0006 0x93e01a80031382 0xdc4316872902bd 0x4ac09d813711e2) (w 0x39438380811322 0x20d4337849b18a6 0x235c2bf85ab0c06 0x22e42d582b70b86)) (q (w 0xc2038173049e 0x2ce2127c277006a 0x360e78625001a 0x2a3c00682d71451) (w 0x29fa006c4811382 0x173c0ee42b78302 0x4ec09b862d003e 0x1c1c040846711e2))) (q (q (w 0x180c12b849b01ca 0x7c41940e58b56 0x8342328243003f 0x2da44cb85b50442) (w 0x1ef40fd82a51616 0x3943d7875b0f6a 0x1632072c8350c42 0x5e40ca83038abe)) (q (w 0x1c1c084812f0276 0x1fc43bc87bb1026 0x20b42e088350cde 0x101c01c80e50723) (w 0x93c240898f001a 0x36001803504ee 0x1e54399821f1325 0xb342498b0481cb))))))) (q (q (q (q (q (q (w 0x39441a86211172 0x31c2127c5ab0b86 0xf9c61085eb06d6 0xe45c383f501ba) (w 0x93c4e08975073a 0x170413b800301ca 0x16ac2e1882d0cba 0x24a2127c035001a)) (q (w 0x1e54409821f054a 0xd441a862100b6 0x6a406342cd801a 0x8f46118cbb0732) (w 0x168c14f88cf04da 0xb5c1ea83d3039e 0x270454789751452 0xc8c02f82cc818f))) (q (q (w 0x18841278039018e 0x126c0b9800d106a 0x3613b80350006 0x1fa4400815f11e1) (w 0x18b41b8813b026e 0x20438384671322 0x19bc2d586030936 0xd440587b7106a)) (q (w 0x10dc1f0400d801a 0x360cc800c818f 0x264416283fd0b19 0x2544672415f825e) (w 0xfb426e812909de 0x15c58f83b30636 0xe4c1b482f3021e 0x20144388bf30dea)))) (q (q (q (w 0x26f433d85ab0c06 0x9f211ec0230902 0x29fc494821b0dca 0x1a3c11e8813054a) (w 0x20b436586210cba 0x19ec0558039106a 0x8c2408257137a 0x8f601a88050006)) (q (w 0x27c409d801b0a41 0x16f401c82650d6e 0x1e5441685cb0b82 0x6e3f88779047a) (w 0x82211ec0f31065 0xd52104c5790612 0x16d42f183f9047a 0x1a7405582bd037e))) (q (q (w 0x26f42d585c30eda 0x2aaa11ec2790902 0xe8420e84030636 0xf9c07080f3073a) (w 0xda417089df155a 0x126c2c580dd047a 0x180c0118481080e 0x20b432e85ab0b86)) (q (w 0x8f621486cb0d1e 0x15e42c9830907c1 0x201c152853f086e 0xd3c41a86bb0d62) (w 0x9e42fd8242849f 0x8be184822e84ef 0xd3c53f876f005e 0x6cc5b4877c859b))))) (q (q (q (q (w 0xe8416682d784ee 0x277c55683e701e6 0x93c1b481fb05c2 0x19b41c1834f047a) (w 0x126c1fa8b871202 0x16ac3018629080e 0x197441a86b10cde 0xe400d8257105a)) (q (w 0xc01a8481001a 0xc6c44984dc847b 0x1b7c46a8757163e 0x162c06e8279178a) (w 0x2404214834f0046 0x2e1c1c188350cde 0xfd40aa878f0eaa 0xf42127c5cb0072))) (q (q (w 0x93c3cb853f17c6 0x2e1c48083f502aa 0x1ac433785cb0936 0x1a3c11e8039106a) (w 0xd4001801b0d96 0x26f42fb401b801a 0x3400d80030046 0x1e42006c0350902)) (q (w 0x202c2e583f502aa 0x3600d8039001a 0x15c49483b3019d 0x5a4179829f00de) (w 0x180c0c8836902d6 0x40441a85ab0d76 0x35c562818f0902 0x235440f814d1892)))) (q (q (q (w 0x147c01185910726 0x360cc800c8037 0x4a418d8ac11935 0xe740fd83ed077a) (w 0x137c2258a58819f 0x4ac3478bf30e66 0xe4438386cb0252 0xe43dd880508f2)) (q (w 0xc01a81731872 0x1ccc2258a8e82ab 0x1c1c4d9812b0fe6 0xe40aa898f0722) (w 0x5cc61c8003001a 0x2f4a0aac80b0f76 0x2ea41bd84ef0956 0x1bd418d868f0726))) (q (q (w 0x11e45f98cbf0d96 0x19ea0c8c035100a 0x8f60118a2d137a 0x55411e81911015) (w 0x335a0aac00d0006 0x188409582a307ae 0x2c5406f4191906a 0x16541a8837881bf)) (q (w 0x1aec1528b9f199a 0x16ec0a3423d906a 0x1e941f983ef047a 0x19bc32e812904de) (w 0x20d4416898b15e2 0x55425e423d81ea 0x93e6658ce482ab 0x17a166c7b516c2)))))) (q (q (q (q (q (w 0xd40b982cd0936 0x6e60dc8154859b 0x184c1b5c3831975 0x2a6c54781b90ed6) (w 0x55401c82cd0896 0x8c20dcc003001a 0x6e402f87af0eb6 0x3400184070936)) (q (w 0x1eda0dcc1550072 0x55424d803900be 0x20da02fc1990372 0x11e429b41b99136) (w 0x9ac25685e48463 0x1a74516822b0202 0x8c38886ef11aa 0x262c09487a4859b))) (q (q (w 0x18b40bc8c9a86f3 0x9b416682770366 0x95c24d83fb01ba 0x3cc07685ab0c06) (w 0x1db4090880681bb 0x9dc0fd82d684ef 0x8ba13bc2570936 0x20dc66b8a7f079a)) (q (w 0x3cc06e82771086 0xd3c336837901da 0x188435883830852 0x101c41a8b8715be) (w 0xc01c803507ea 0x376006815500be 0x147c0518635103d 0x340b980dd1892)))) (q (q (q (w 0xe001805f0046 0x168c282855d1845 0xc25e400d8b4a 0xbcc1c783188007) (w 0x1c7c2ad867280bf 0x37614f82a30b46 0x16d20aac29504c5 0x5f4316822f88ca)) (q (w 0x5fc106898a84ef 0x20b42e088350c42 0x3104152879882ff 0x8362d587e9101a) (w 0x252a127c707049d 0x17040b985b31042 0x2bcc27242cd905a 0x280c1d180750602))) (q (q (w 0x1a94416865d0f26 0xb5e41e8adf0b96 0x1d8c3ea84190f59 0x17040b9832705ae) (w 0x1a9428e882d0cca 0xb3407680f30b96 0x121c5fd80030072 0xa8c04f42cd8006)) (q (w 0xb5e243849e813f 0x76419d43198006 0x7ec4788991064a 0x18b439687330e52) (w 0x232c095813b06e2 0xc0b987070102 0x180c41a86b10cde 0x2d8412741d98b56))))) (q (q (q (q (w 0x7660ec81730f6a 0x2f0c2da424f8632 0x2f41aa87f1100a 0xd0c3a780090042) (w 0x4ec09b84230636 0x191c23387070252 0x172c3528af3105a 0x11ec48786c4864b)) (q (w 0xc943da87b303f6 0x25d41ce85cb0d4a 0x270418c824f0896 0x144a127c003059a) (w 0xa7c27786c5052a 0x86c29e85a30b3e 0xe7429685270442 0x1b340ec844b12ea))) (q (q (w 0x1e343c487550f1e 0xc642e586a5049e 0x76600182cd1382 0x20b4332813f0189) (w 0x4e609c87ac818b 0x1f543eb80810381 0x95c09c8257018a 0x31600186cb0d1e)) (q (w 0x76c17b80eb083d 0x216423d8af10542 0x1c7439485eb0926 0x95c072872b0e5a) (w 0x172c2de88350c42 0x64410f85ab0b86 0x23cc23d87fc81cb 0x168c14f88cf0926)))) (q (q (q (w 0xe74296852b0a7a 0x1a9441a862112ea 0x39439141398b96 0x87c0c881390896) (w 0x1b2c34780c51382 0x162c00181d90632 0x136441f84e2818b 0x20c43c98019197e)) (q (w 0xe0c193883c81cb 0x1a3c072831b06fa 0x2dac03985c10cca 0x1e4c416847b0d96) (w 0x1f743fe8805027e 0x4e600181730fe2 0x6461c18b870071 0x248c267834506fa))) (q (q (w 0x214c37341c18012 0x17040e080730116 0xc09c80bd105a 0x76618c80c50b16) (w 0x20f425184090ae5 0xe041c182e1173e 0x1a3c072831b06fa 0x1b2c5b586810d4a)) (q (w 0x1b3409880730b96 0x1e343c389130f1e 0xc0b9813903b2 0x39618c80c50b16) (w 0x16ac2e1821f138d 0x4e413986228263 0x39418c80c50b16 0x20145f98cbe81cb))))))))) (q (q (q (q (q (q (q (q (w 0x4ac4c284228273 0x92c4e941d98252 0xe04342863d05c2 0x1cc027835502de) (w 0x262c0be80f301da 0xd9418d803903b2 0x17043bc87f1080e 0x4e42e58681105a)) (q (w 0xc3fe880508f6 0x36c01d87e68273 0xe745d181cf0352 0x338c28283e70e22) (w 0x43c28b82e107ea 0x254c1bf84570072 0x2c37783930116 0x20d40b9878f017a))) (q (q (w 0x13720b7c82d0cba 0x3b444985b503fa 0xf941bc827901e6 0xfd4480834f0cda) (w 0x162c5558039170e 0x5bc41a86b10cde 0x2c7c05e875683b7 0x24041c184291342)) (q (w 0x76c18d8039170e 0x76e41a866f0046 0x87c13989d50071 0x1b2c2de868f03b6) (w 0x39409c80030b96 0x1282062c0c50632 0x1a9401c851d07ea 0x1f442da40e58b96)))) (q (q (q (w 0x202a09cc13f08ca 0xd2c58e40e581ca 0x6464f8cf301da 0x39606280e483b7) (w 0x13a20fec5ff0071 0x7f43db424b9626 0x121c37580c50006 0x42a0fec00301ca)) (q (w 0x2f0c449424f8442 0xc6c1a6841d073a 0x11ec2258cbf09b6 0x1fe4400829d1882) (w 0x1b2c347858b0ee2 0x3140fe800302e6 0x4fc03440c581ca 0x1a63ee88130f76))) (q (q (w 0x2c2c072c4f30b25 0x1f7c29f812f054a 0x19bc31087250ec6 0x1ef20fec8350d76) (w 0x1a40fe8c6902ce 0x1a606288350d76 0x86c5868a6f11c9 0x4a40c0827d0a8e)) (q (w 0x204c3dd8a7f0e0e 0x19bc31087f10ef2 0x59e12b88350d76 0x1ffc0af8b0b0b75) (w 0x92a0afc7e10ed2 0x4ec09b82770182 0x5fc38380810636 0x121c3fa877d16a2))))) (q (q (q (q (w 0x95c301882d0b82 0x2f400b815f0012 0x20d4310866f0b56 0x1654063859282bf) (w 0x57c29f812f054a 0x1aec33784d71322 0x7842ca40c7906a 0x1ef449982a51616)) (q (w 0x135c0b380c70eb6 0x31e41a86bb0c42 0x2da4233856f0b69 0x1e5453f821f04de) (w 0x18843f887791026 0x87c471415f906a 0x13ca0b3c7ff0f2e 0xa9458585930eaa))) (q (q (w 0x59c29f8c57025e 0x1884063832302be 0x16f441a86bb0cde 0x135c03480c50b96) (w 0x4fc37f40698006 0x1bac40987dd0c32 0xe2063c813054a 0x19bc3ef87f50c02)) (q (w 0x1d8c279415f906a 0x259c2c984550876 0x57c29f82a51616 0x1bac41a86bb0c42) (w 0xc26b8487018e 0x1f62034c069018a 0x119465740c7956a 0xe4c4d0415f8e0e)))) (q (q (q (w 0xd3418d815f0f7a 0x318c5d48cbf0dee 0x11ec3be80bd002e 0x1b2c34787ff100e) (w 0x4c432a83aa82bf 0xa8407583c50b76 0x26244ea852d0a52 0x1e5c10f82730926)) (q (w 0x18a430886a502be 0x201c2d5847b0b96 0x1ffc40987f50efa 0x3ae00180c500d2) (w 0x86c098c10b0485 0x3394494813b026e 0x1ff440287790fe2 0xc03480eb054a))) (q (q (w 0x10ec13c80e482bf 0x20d44b388cf0d76 0x59e3b680e5854a 0x4ec09b81b3083d) (w 0x123c0b38ce51252 0x233c35d82790b26 0xa9405e8017106a 0x1d5439085dc82cf)) (q (w 0x9e4366878d0f12 0x1a0421d843704e6 0x172c4b388cf0d62 0x59c29f82a5106a) (w 0x1a4075815f0a7e 0x11ec39040eb8006 0x10dc40087f9185a 0x14fc58589670876)))))) (q (q (q (q (q (w 0x1a0440682a51016 0x20d42e586210d62 0x1a4062800301d6 0x154c148895680d3) (w 0xa842dd869b0d5a 0x233c062c5cb0d4a 0x13c0c240eb88f6 0x262c0be8cbf0032)) (q (w 0x154c11082930522 0xa842dd81bf0d5a 0x172c352882d0b82 0x17042cb809e809f) (w 0x86c289409f905a 0x57e4c586170166 0x1924244834103bd 0x2f400486e7162a))) (q (q (w 0x188427b87611226 0xa843cc4167906a 0x5c0fd808104ee 0x5fe3018257017a) (w 0x11141fe8371055d 0x9cc57883e502f2 0x4ec4c8817f1226 0x19bc2d587d10ec6)) (q (w 0x1f5c41685c1106a 0x1b9a0bfc13f02ce 0x1f7405e81c10116 0xa8407881388117) (w 0x1d8c139849315e2 0x3c641a8621027e 0x59c0bf808b16b9 0x1f74078891302e6)))) (q (q (q (w 0x4fc62e87d9027e 0x115a045c0690006 0x1bd43dd83ad1806 0x20b432387fd08c2) (w 0x4e620a837e81e3 0x2a6c54780f10fe5 0xec401c880b0896 0x764399831b0d56)) (q (w 0x3c609581291026 0x5e41ce83e90071 0x9e421482770842 0x32041f284730cda) (w 0x19bc09480bd002e 0x19742e088350d62 0x59e2d58603105a 0x3cc13c8755045d))) (q (q (w 0x1e941f2866d01ea 0x4a40b3803907ea 0x59e00188350d62 0x31b41f382e70711) (w 0x10840ca839d0c9e 0x1e94214834f02f2 0xe418a8b871202 0x170441a866f0252)) (q (w 0x1df43ff882d0cba 0x22c078813b02ce 0xea045c00300d2 0xbf402b87f301b6) (w 0xbfc54d8a8f0352 0x64c21485ad0e66 0xe4c459837f0752 0x1eec37a871706aa))))) (q (q (q (q (w 0x39c076807300ea 0x262c3c987070032 0x1f743bc87f10072 0x15044c5403b9016) (w 0xc409803b0f2a 0x4c201dc08b00d2 0x326c03a82a10166 0x1ebc3ad817d19ca)) (q (w 0x1c1c2e087b30f6a 0xb4a078c82d1316 0x5f41d4893907b6 0x1ecc3d687af0eb6) (w 0x170434080f301da 0x172c4c587070cde 0x11e401c8835105a 0x24e2078c0f117f6))) (q (q (w 0x2f2098c4f713b2 0x5f403981310382 0x20d4416866f0b82 0xc25e80f10072) (w 0x22c01d844d01e3 0x138443d86168263 0x156c29c8535042e 0xbd41f38057073a)) (q (w 0x27244d0837f05c2 0x240449c84290706 0x20d4337803907ea 0x59e05e882d0cba) (w 0x2a7c10b8c9b1001 0x2f40058167090a 0x20b42e0817d00e6 0x1a401d80f10262)))) (q (q (q (w 0x1812098c08b0006 0x3c421a41678542 0x3c604581310076 0x4c601c86b70f21) (w 0xe0c0d48037014d 0x1254480893914d6 0x2f40c987350072 0x1cc3be87f502e6)) (q (w 0x20d433787df0f26 0xc078882d0b82 0x187c01c403b8076 0x3c441685c10076) (w 0xf9413c81be8077 0xe407683f91902 0x1eec3d7875b02fa 0x20b44c587070b82))) (q (q (w 0x33943038a9c81e3 0x20140bfc3f91936 0x59c67241938ef2 0x32040b7866d1936) (w 0x5f40c988350d62 0x262c076882d0b82 0x3c412b80e30072 0xe7459383e682cf)) (q (w 0x18fc48183bd05c2 0x1cc416865d0672 0x5fc400416f8072 0x3b4078816f0ee2) (w 0x262c2e0817d0072 0x3c612b8167105a 0x85c019885b04d5 0x201c5168c9b0efe))))))) (q (q (q (q (q (q (w 0xe4c0f7837f090a 0x2043de86f70046 0x384406817d00e6 0x3c4416898b0b82) (w 0xec04580690006 0xee2a087948067 0x1dc4c883c3017d 0x24040b98c2111be)) (q (w 0x374601800c817f 0x9e405f8513053e 0x24041f28429069e 0x1d5436f889f170e) (w 0xe435b80ed0f12 0x5f400c865d0cde 0x20d401d882d0b82 0x1a4019808b1316))) (q (q (w 0x20b42e081310006 0x1e5a006c08b0066 0xcc4c5800d0a82 0xe0c213400d8116) (w 0x240449c84290067 0x1e541eb88ce8077 0x233c0768ac28117 0x95c01c898b0c2e)) (q (w 0x1f74152813f0116 0x2fe00680690fe2 0x4fc3b187d10241 0x340348039017e) (w 0x2fc065817c817f 0x2fe006882d0b82 0x32e111836d02f9 0xdd41a480530139)))) (q (q (q (w 0xba40bc80f316b2 0x20b432387bb00c6 0x157a04ec7fd0ef2 0x333456f8b9f06a2) (w 0x108c0398429032a 0x135c04e83390daa 0x4dc09d8129080e 0x1de43f8882d0b82)) (q (w 0x2745f98798813b 0xa942d5803904ae 0x1244072409d8fe2 0x18c0798185037e) (w 0x9e42e586810e7a 0x482031c2a5119e 0xec03187af0eb6 0x4dc09d840709ae))) (q (q (w 0x9da031c8350cde 0x5e407983f50cda 0x256c462839d0be6 0xe40948063090a) (w 0x20b42e088350d62 0x27413c85ab0c06 0x18e152858b119e 0x276248848f0b25)) (q (w 0x2fc034800300c5 0x2743024003801a 0x185c35d80ed046e 0xe441a88cf1316) (w 0x1a412b82a50006 0x8f43ca4003801a 0x20d435d809d0ef2 0x3400182a50072))))) (q (q (q (q (w 0xf9a031c069017e 0x6541ce84430602 0x1e9421481790842 0x1d5444f8901170e) (w 0x4a409d806318ae 0x19742e0866f0c42 0x20d435d809d105a 0x2fc00182a50072)) (q (w 0x2cc3024063801a 0xf5c30b898b04f2 0x1aec04e80630116 0xc1528835119e) (w 0x2452001c069001a 0x16a40be400d8ab6 0x1a62fa85ac80c7 0xe7401c83f518d9))) (q (q (w 0x664001408b8d56 0x474141806c8007 0x35c379810117e2 0x63c051881f029a) (w 0x8c2c8851f1892 0x25e4260877680db 0x2fe00184c116f6 0x219c2c085610759)) (q (w 0xe8c15287de81bb 0x9b429e88cf0a4e 0x172c3528add137e 0x25e401c84b108f2) (w 0xc26080bf01ba 0x25e464583ac817f 0x2fc2408a8281cb 0x130445740bf8006)))) (q (q (q (w 0x3c64bc800281db 0x3c41c180ed06a5 0xeb2076c003017e 0x2fc07680f113d6) (w 0x158402b40bf8006 0x2fe05f827a81db 0x20343c882a51829 0xf041d440f199b6)) (q (w 0x1a3c062815e823b 0x1ed4090c6cb08f6 0x15c43d987af0eb6 0x2fec09f87070006) (w 0x112098c4870b16 0x10bc37f4045827e 0x4c409f8045054a 0x1c3408e8038808b))) (q (q (w 0xc05f8045027e 0x86c1b88892808b 0x170c040861b1752 0x1f5c23d80c50b56) (w 0x1d8c2b887df17f6 0x1f5424387ad0fa2 0xe342348a7c823b 0x1d8c26b80390c1a)) (q (w 0x191c35d86210fa2 0x19bc097882d0cba 0x4c63d687d5106a 0x186c478821b0215) (w 0x57c17b81370102 0xa9409887d708f6 0x180c2e1868f023a 0x1f5400185ab0d96)))))) (q (q (q (q (q (w 0x1eb43e88763017e 0xa1c454410b808a 0xe417c80e70e12 0x11a413a411d8f5a) (w 0xfbc0978a7d058a 0x19bc35d864707e6 0x20d441685250c42 0x1f7c01c82f905d2)) (q (w 0x1f443d6810b023a 0x2fc02287d50ec6 0x1f6411480458006 0x1352022c4bd008a) (w 0x15642aa811915de 0x42e29789be817f 0x25e429783830c85 0x12044694119937e))) (q (q (w 0xa0208ec4c116f6 0x15dc2408add191a 0x2b7208ec003023a 0x57e53f813184da) (w 0x112c5b180630e5d 0x1fa43b881730852 0x5be4fe842282cf 0x59c1438b8f078d)) (q (w 0x3843788713053a 0x5cc0408467123e 0xc01c882d0b82 0x3841e386f082f3) (w 0x2d5c0848287067e 0x1fa4406822516c6 0x4a40b980610ee2 0x5e400180390e0e)))) (q (q (q (w 0xb7a0bcc11d008a 0x2874020844b066e 0x1841128b6316ae 0x10638381730252) (w 0x4bc07983af0605 0x1dc43f4880d0212 0x20d433780410213 0xc0bc80390e0e)) (q (w 0x4743db811d008a 0x292401480568083 0x9a44c181e5166a 0x81c19a833f057e) (w 0x120c4da8a2d136e 0x20408c8a828053 0x47615f80028233 0x8320a7c14f0b6d))) (q (q (w 0x46408e802904ae 0x46602280410006 0x2a0a08ec35f00ad 0x47416a89750216) (w 0x1ef433884291286 0x4643db8029017e 0xa602280030082 0x18a020cb0f0c91)) (q (w 0x1f843b4872b1196 0xb74339406382e6 0x157a05fc29f1176 0x10a42258adf0e52) (w 0x1fdc0ee88f08217 0x42c211831b0182 0x1cf40ca83610bfa 0x4ac09d813701e6))))) (q (q (q (q (w 0x170434086030252 0x16ac383846706e2 0x10401c882d0b96 0x46624382570102) (w 0x2b7c2af8a7d0fe9 0x47641a86bb0c42 0x4de3f083030ffd 0x3020bcc55f0831)) (q (w 0x4dc214817f94b2 0x4ec0ca8193823a 0x20438383710252 0x19bc2e086810e7a) (w 0xe441a882d0b96 0xa400180450232 0x10a422580628233 0xebc3f4817880c7))) (q (q (w 0xdc4419817d01e6 0x16209dc82d0b82 0x1340bc8159070a 0xba44ef81730fd2) (w 0x5e2026c82d0cba 0x134152812f013a 0x4ec03e80770316 0x1aec33782e913be)) (q (w 0x1fe4416865d106a 0xe42e586810e7a 0xa402284070232 0x265c10d822e809b) (w 0x1ef4152821116d2 0x2d94266851880b3 0x160c3da81f7075a 0xa1c0d4861b052e)))) (q (q (q (w 0x1c1411a821b0542 0x3cc0738b6104ee 0x5cc419817d01c2 0x170c301882d0b82) (w 0xc3d786e30b56 0x1f62b1800280ef 0xe403b807b00b2 0x1edc3ad87af090e)) (q (w 0x108a026c029009a 0x4a4084831b02ce 0x20d4337817d16ce 0x16641686470b82) (w 0x132c330828514f5 0x250c15a888f0562 0x104403185a3090a 0x2b4418b40638aaa))) (q (q (w 0x18c085817e80ef 0xebc0c9805906e2 0x4a409580f30e7a 0x119c1b8866f0d02) (w 0xe441a85cb0e0e 0x13401480030102 0x6545fc4045808a 0x7ec0fc8211041e)) (q (w 0x1f43de82a50f32 0x1d6c3d782570ae2 0x1a0441685c10b56 0x1ecc02680390b96) (w 0x1edc0018029008a 0x251c2514029808a 0x1e3c36682e901d6 0x1cf42b8878d0f12)))))))) (q (q (q (q (q (w 0x12f2022c5cb0d02 0x2da43ff404d8052 0x18e2ab858480b3 0x1ee0c4856d108d) (w 0x8fc49a854d0bb5 0x14a40ea839d074e 0x16f435282650a5a 0x3d410f85cb1312)) (q (w 0x30c51e805680fb 0x6d432d40e78906 0x75c0aa8a5681e7 0x3d601c80f502ea) (w 0x42610d82a91251 0x170405982390195 0x20b464d8ce51316 0x32e26585228167))) (q (q (w 0x215c1db848716a1 0x8c19c89350daa 0x20c1b085c68217 0x27b461540198032) (w 0xc4c5f7411981ee 0x240c4ae88570706 0x137429e85a68257 0x10a4205840d11ca)) (q (w 0x227a09dc6cb0d1e 0x55656f8b9f0a16 0x3c0a9833f16ad 0x3dc1bb856a82cf) (w 0x1f0c6768bd501e6 0x184426b81d705d2 0x5d62e586810b56 0xd9c174867d051d)))) (q (q (q (w 0xfd44808525080a 0x20b443b8991170e 0x5f64cc852482f3 0x16520bfc43f0bf1) (w 0x1aec21f82ab142a 0x1e1424b4189906a 0xcc49641939156 0x21dc239883d0852)) (q (w 0x146c3ef4033905a 0x8b429b41958e32 0x70662688fe836b 0x3ca0cec19d193d) (w 0x13bc27540f381ee 0x7760de89aa83b3 0x23f20f0c4cb00ad 0x2d7a013c0a7004e))) (q (q (w 0x33b4079408f811e 0xe8c16340a78f86 0x11e4615848281e7 0x2cfc319834083cb) (w 0xfdc03841fd96a2 0x886001874c841b 0x882111c4b3037d 0xb2c2c8422585ae)) (q (w 0x1d84054800d09ee 0x88411288350c42 0x10f2006c0030ea2 0x2fd417742258006) (w 0x147c2c883930216 0x42e0018023044a 0x152425d835107c1 0x11546278837199a))))) (q (q (q (w 0x29cc01c83f5054a 0x1d4426b810b0e86 0x1d343a98a790e92 0x1c3c28a410b8006) (w 0xf1420b838308da 0xfd463684b91086 0x1ac432e8039183a 0x1cfc41a882d119e)) (q (w 0x1d4c152874d0216 0x1d443a48a79001a 0x238a006c00304ae 0x87c2d587f90c22) (w 0x42e243849f1016 0x8961398b2707c9 0x33bc29c814b0bcd 0x19dc0708217006e))) (q (w 0x30dc05c86f112ee 0x210c308853d012a 0xe41fa818f0b56 0x95c114c1a1068e) (w 0x34112808f04e6 0x117c80b0216 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10256632915856673923083),(1,2031647),(2,517963990832963606),(3,1805962143481282566),(6,1117021915640479799),(8,98967590600843),(9,98967590600851),(10,80274013634694),(12,23575307996202915569197066),(13,40047740028862339638352271415559741473),(15,175657979733983239),(17,14698537099),(19,70428415431684190459011214),(20,113261978845215),(22,1040455772562309263),(23,113648325319747527796129848),(24,132506923581645),(25,9298217472871969259552),(26,136355214319647),(28,86),(29,106394143082204136831901728),(30,12214255649),(32,139104396075234),(33,8670960626971927199878),(34,492770244269541055284772819643760617373728),(36,76171514199764863850987635),(38,13824688159),(39,20605468108577185721562238704500867103),(40,58830448975883),(42,1040418382992457758),(43,14228750536),(44,1135033556780073002),(45,96723363845204846253522976),(46,139104932995279),(47,1085494517682479286),(48,16107921555),(49,136903493353586),(50,936862535705043083),(52,1598832849539784776),(53,66497856833787026402918539),(54,76472675644419857632706593),(56,1491030),(59,9187564037728286408861),(61,623997044324491785664011559027),(62,581898014790222644504714207263),(67,138549069316129),(69,846827459509671787423098265679),(71,1058472370162098315),(74,16107430035),(75,7717969953),(77,15704342561),(78,208915598712892),(79,2147737629),(80,138550679371830),(81,113811735502881),(82,68725584298016),(83,7261384920476589719399252239769618),(84,1139543211708235809),(86,9335174029561348718773),(87,9335137983717805637662),(89,34458333705461779046588442),(92,1080990366620385302),(93,517972787932512298),(94,126456119214201),(95,626472924403040021617327259709),(96,463918595677175822),(97,8671010166568230764658),(98,7342539321923665289293050673602594),(99,1080983765725216799),(100,1121520566324584562),(101,9187564046525453377748),(103,109417121714023514619338835),(104,9335174030106943537182),(105,856725237389638850569405431838),(106,386577386038335467288713041531779894452250),(108,11585672299648100302898),(110,9335174030111172001937),(111,76473450407667103196913778),(113,1139543212648259791),(114,1139547611097522321),(115,72846451641947975134396530),(117,60150082125198666049902183016210645024),(118,1139547611365736648),(120,9298239996919165116447),(121,75259875432023017860251670),(122,11437445226700325773339),(125,13208990287230585815078),(126,109412029908202684592807978),(130,824242854582894622),(132,68727195131957),(133,9335169523212673245239),(134,1932160251974828183),(135,139103053766856),(136,571990864304212291009181384735),(138,6715331001493094449206),(139,139104395567159),(140,503637012845616319352831071158308473815050),(141,8120926240),(142,123319731881152216023269408),(144,20605468108577185832251695502471716890),(145,136903090692231),(149,71032472508617733045485598),(150,10670751777),(151,1585335793613381664),(152,136905372786745),(153,12617969311017995788295),(155,8276094704248351038094547958202400),(156,1085484072321990798),(157,5131915129939209256279175743225883),(158,9335137978771009937522),(160,7626485627223026731022305789935650),(163,8276094731445308154164325199904790),(164,113254932422687),(167,986401031759044747),(170,8892371075103659048992),(171,544983938859868216),(173,76473708761182573553754232),(174,1080992561147732067),(175,11807037735987982606368),(176,114907086028887),(177,7674696801314141225096),(178,1245217),(179,1058466319626756211),(182,76171477279255118197964914),(183,76171182131347190535766170),(184,1058456975187476648),(186,8670483181631697444919),(187,7674624745370176069768),(188,20771641887984023778738863484141125664),(189,94909975115754311028465690),(190,309519467896949264999437090848),(191,208915598770205),(192,871547570278475301141528969241),(193,1121528812595175628),(194,1823976541990764550),(195,1121528813870399654),(196,136901546713117),(197,1841990940500246534),(200,14026743840),(201,9335174021861277597810),(202,846827157241300861127171432503),(203,55315034689386229911437448),(205,175929980854297),(206,126039851265290379261829146),(213,132506923425997),(214,10201727009),(218,9003029021553685839986),(219,91819019944070),(220,36573769575489922669117474),(221,98416089710726),(222,124804368777350),(223,222108060123170),(224,886437612163939226639313592375),(225,95117554827398),(226,9335174027361318961352),(230,126454307012641),(231,1139543210299138205),(232,194621209362531),(236,1058470168655405131),(237,470969905621178990970224874893613757292559),(238,9150666051473898553478),(239,1062978718233239690),(240,1121528814004502732),(241,1058472920723611762),(242,111834309324524156749537335),(243,100066833784966),(244,126455112851590),(247,1058466322915647630),(248,1085434036555808800),(249,136355549880457),(250,132506654941329),(254,581901642269121693334824370310),(255,986399382491603083),(256,10201292833),(257,2810231495170604398057571760087330314591019122),(258,7637668203529170501777),(259,1058470170803470504),(260,7626485627525147496454321773092940),(261,1121528814205739153),(262,12214542361),(272,16644964510),(273,3689758670897585283078),(274,9335169525954136956960),(275,626472622171607636505779216499),(276,4868347812306463655318137673809953),(277,100617327632498),(278,100067639189650),(279,76473708756678973859684407),(280,134152364900451),(281,4612136429522247909410),(288,34231312599528915859304573726594875424),(289,32342455257714145959862290),(291,517972787932479526),(292,138554571636778),(294,815239503753166984),(295,34760417793588326402678794),(296,129758144512172),(297,72846451641947975603953809),(298,75264635367615903786565664),(303,1040445326933696657),(307,15053101674829869383732),(308,1121528814138876018),(315,747802225614055151541862645766),(326,1121523862779265176),(334,16107421852),(339,9335174025712856965339),(342,120960977133715),(347,871606506334613305686076162073),(356,75264524660120516977680498),(357,132506990575761),(359,1612416774937829446),(364,1040445326866129038),(366,1139547609620979900),(367,76473745650166570851860680),(370,1139547611097555175),(374,7416298266895443984529),(376,284757040333796326963105349664),(379,1630361895557521419),(385,1010265462141132817909242495008),(389,472926894779105337),(391,9335174030107010637969),(392,69520577260728968090386566),(394,138555109113945),(395,121510733349021),(401,96723363845189453090504736),(404,68723167985689),(405,16644243545),(406,1135043461646827552),(407,139103053611165),(408,76171182131347190535807111),(409,9150666051479267647654),(419,10200817688),(426,1751918947952836614),(427,8892267460978094792792),(430,172627352502283),(431,136905372786893),(433,1058472916629209118),(436,91282422794594435391340651),(437,132506654679121),(439,139104060121269),(441,1504246261309030414),(442,1504245711217672206),(459,1294391),(461,76171477279255116050219122),(463,19109802627393729415829663466943430688),(470,132505379938449),(472,120410819158130),(475,120410684416114),(477,116562393710707),(487,1396179110497542182),(494,9003002017000365203609),(496,490950639137423432),(497,569518312129322200471960215577),(498,1139477232084254752),(499,1540279456911474758),(501,1540279456911376406),(504,1116979579207753758),(508,1823976542863245327),(519,1558296054712647754),(520,9335174030111171895410),(521,15053088154683460649032),(522,132505379938511),(530,136349911810081),(534,76473450461721847154524317),(537,4612167953621134778447),(540,1837523629790265373),(546,14351814606019314769930),(551,517963988618002443),(552,12765664863547799822410),(554,68727262109756),(556,8671010161618347769970),(557,563016479780634649),(558,1022601344229814078840305811543),(559,563016481727365219),(560,12322888959833657655327),(561,450390202729447430),(562,1751918948825391110),(565,76473450479741743960539250),(567,63140865348599776672078855759836143650),(568,193520221225040),(569,193520221224992),(570,193520221159456),(571,930967483828753349902627930146),(574,194620672491619),(575,194621209395299),(576,15705333875),(577,129208120270962),(578,15705358563),(579,15436898419),(580,132506990534801),(585,1441218405239021600),(588,131953610088499),(591,9335169526511544582259),(594,57181517660198),(596,1080963976328306711),(601,1824007879146037254),(607,13283268087715086483494),(610,1751943688038268943),(612,1121530463137374361),(616,981883686357368946),(617,94904366458809349155405830),(618,9187564043223227007144),(633,490950638600355874),(634,1121520566727778418),(640,76171514199766513923932342),(641,70729761325728686972256298),(643,1121528812594897041),(644,1630362445917413455),(646,1135039063399170220),(647,596734554919356978718689050764),(648,11585951457400028856375),(654,203424281813093),(655,10604478497),(665,1139547611097325726),(667,134155586650226),(668,134154512908402),(669,124258908258418),(678,916110389304304889030890373126),(679,1139539913509404845),(680,931043344219167655751412285492),(682,139104933027954),(683,136905641074802),(684,9187564043223428407410),(685,139104664330354),(689,139104932995150),(692,9335169526508390031475),(693,47834259308566),(698,716158662482206859),(699,76171514199764864320782451),(701,450392951777083398),(705,7859141725703172726934),(707,626470505813202230350223360140),(711,9187564043222757023858),(712,10604380193),(716,4612203982418153496602),(718,116562259992721),(720,8671014676762847412338),(725,432),(726,1747451637243011144),(727,1035941727305842822),(730,213311967100962),(732,66496823753066854348906636),(733,224856839192610),(735,8043492070648114020407),(736,3514655),(737,3547451),(738,5866771763054372855950),(740,3318031),(741,420),(742,3186967),(745,3318039),(746,3186971),(748,3318043),(750,3689727158896883564578),(751,3514653),(756,8670956116770867437683),(758,3547423),(759,216060746170402),(760,139104932503705),(762,3187043),(763,131956093304966),(769,3547439),(770,4206308038458818846738),(772,36272091640008663909163026),(773,3383607),(776,3547447),(778,3383611),(779,4026941466),(780,1135043460169924701),(781,172630506700850),(782,14020088512500852293692),(786,98967590600871),(791,1085494517682217105),(795,3318099),(797,9298276005923363487774),(799,1058466322848489614),(800,12415631392),(802,3481935),(803,3514703),(804,139104396075196),(805,113260301500449),(806,4206308041757487874080),(811,1067469673812541582),(812,1139547607003398258),(814,3514711),(817,3416411),(818,3514715),(819,711649014735487006),(821,1035908187906162790),(822,206724829847640),(824,9187564043219535364128),(825,9335137985368885264541),(827,131951194357894),(832,3449191),(833,3481959),(838,76170370127790087701454880),(839,3416427),(840,3481963),(843,9187527987488173162550),(846,1053922586415644778),(850,3449203),(852,75264524660120517112094834),(853,1139531116342124698),(865,8486484145494968549408),(866,517973337956999210),(867,126454441230369),(868,3039553),(869,416),(870,8634112154473641828406),(871,424),(874,1058466322848104590),(878,9335174030109292347470),(885,129207784661199),(897,1139547610090487922),(906,8389066784),(915,119857237147681),(920,9298239943588354654264),(924,124252666609715),(926,1612415116274950179),(939,819735405792378934),(940,3948067152569081397327),(942,1414199006162493482),(944,96723400707168341942788128),(946,8486430074260350001227),(947,1711436585662898236),(951,175925618802717),(953,1099002568523808882),(954,75264524637602519176577231),(957,990912328840241299),(969,50029926801422),(972,130870426281325365649817632),(993,13208332681419566997559),(995,1747451634826797090),(1001,75264524651112766155096154),(1005,9298140884735168348190),(1017,1116991675178483832),(1021,76171514199766513923268722),(1025,136904768413849),(1034,1504246261309063238),(1039,711649014735487009),(1043,1058473471284658290),(1046,428),(1048,50029926801430),(1050,413),(1051,66527433523256),(1052,716156463526002742),(1054,5906235424),(1056,1135044010866090099),(1057,66528238829624),(1062,1139531116141191322),(1064,8043496572600890507354),(1068,1396182408629731366),(1070,132506923434157),(1071,139104596893867),(1073,1058470171944525939),(1075,1139543212648366288),(1077,1139543212648317130),(1078,37783396492987540009615392),(1082,1585335794418778144),(1083,3514721),(1087,3416379),(1088,4612203963174552338454),(1090,1121528814205788361),(1091,132505043869805),(1092,13356528191232302202922),(1094,2810167),(1095,76473745654662473360932978),(1097,558506282278354978),(1098,3088727),(1099,1121528812259319953),(1101,472934040799182882),(1103,136351656386614),(1105,3416445),(1109,1139547610090455154),(1111,139104932921458),(1116,16912711741),(1118,8633787858466026315806),(1121,32989040082969),(1126,1085495069049110734),(1127,4026990624),(1132,136351858475181),(1136,6107562013),(1143,9298275992726473170974),(1144,166033436753934),(1148,136349642858551),(1150,128108541304966),(1151,1612345298024710199),(1152,1585333595462623264),(1155,1121528814205796553),(1156,1121530462801936498),(1162,1139544862318485724),(1165,1396179110161997862),(1170,1139527816330846322),(1172,7181140018),(1180,1585333595127021600),(1183,1135044011469906035),(1186,136904701452405),(1198,1058466322915647686),(1199,16712106153),(1200,472934041403162658),(1202,563016481593032760),(1206,68725584314442),(1208,127007620407462),(1212,136905372786896),(1213,1139547610761887858),(1215,15201202598604197003289),(1220,30790016974870),(1224,1585333594590093344),(1226,68725382578205),(1227,4026875930),(1228,68725584363552),(1230,3355787290),(1231,139104396075216),(1232,114363102478471),(1234,1035942277397692616),(1239,76473598062703732787036274),(1240,136904701657257),(1242,1121523315976364201),(1243,1121520564311597170),(1248,9335169526510470668403),(1250,129758143275051),(1254,7674624745370176069774),(1261,8707921672962785788108),(1262,1950089428668399638),(1264,1121528814205984976),(1267,9335151511563212128460),(1273,11807033199946923212832),(1275,16174940269),(1276,9335169523761758765171),(1278,9298240006267967611082),(1281,12618090910408166268998),(1290,16711614581),(1294,70730241049186286936604787),(1295,11807033183452638183479),(1300,70730278001253119375802483),(1302,1017933924591100018),(1306,846853145309220565352855535686),(1307,1058466873409265803),(1310,1085496717980950733),(1314,8892371075658583056529),(1315,1085497268072161425),(1317,63475173277808086433841299),(1319,445884951620042758),(1320,132505110683753),(1323,56628540162062),(1325,8486430102296889712670),(1326,1139547610761625714),(1328,109412361949593259968118818),(1332,1044962122311057576),(1334,1085496718383489169),(1337,1135026963468754974),(1338,1058470171004977307),(1339,1121523315976560841),(1342,14020966784797604806688),(1343,175930249510944),(1351,1139543211641249949),(1354,343),(1355,6752269527285920612497),(1357,1139531664151781490),(1359,1017933374499733618),(1362,130306826453197),(1367,119857371365409),(1370,68725583904799),(1378,128653464518689),(1379,9150666051479267508390),(1383,1058460275534569670),(1390,136905372786872),(1391,6174736416),(1394,121510330515570),(1396,136904701190297),(1398,623994324019996184319509495980),(1403,1121528813870047385),(1405,75264524660114467851583518),(1406,139104932528309),(1411,4206308038458818846747),(1413,1441220608355901472),(1416,200119438647377),(1417,175925417476121),(1418,139104395829393),(1419,819754099772031030),(1423,120960977551507),(1424,4612231017210124369952),(1427,16644964441),(1433,1666395641519816759),(1435,1855551773738754108),(1438,9335174026812368273522),(1439,1040455772025569414),(1441,119856968712225),(1445,1040445877024710791),(1447,1139531115805270173),(1448,129207784521866),(1450,9335174026808475754610),(1452,12322888959833724805134),(1460,8389017642),(1462,810742502202261534),(1466,1058473471284396146),(1467,1139547609687761010),(1469,139104396075240),(1473,136901345615986),(1475,66526292607008),(1478,124806650757288),(1479,1058466873409249419),(1480,1139544861982433437),(1485,136905372827879),(1487,6174670880),(1491,136905372598441),(1492,199018853261410),(1493,9187564044872695849074),(1498,9297978718315480530976),(1499,1396179110161997846),(1501,1621361843598139471),(1502,109416420787265219813277726),(1504,9187564043226314096808),(1506,128655074705451),(1507,48362825760364177378099336),(1509,1630433370859986986),(1510,1117019163639873575),(1511,132506722099345),(1514,1396163716931960851),(1515,2818842650),(1516,8117414156033902870561),(1517,136355549462585),(1519,503638508511097502809358322315360639270946),(1523,60755311652693745165607057),(1526,63229099696154),(1528,76472675473257231524511897),(1529,136355146301483),(1531,16107421729),(1533,9335137998015014060238),(1535,117277242001913666288795682),(1538,7748434218219788238904),(1539,1139539913039519859),(1546,63225945579546),(1547,55616380669045303061651592),(1550,1693419987324821559),(1552,1117005969499996217),(1554,131956831862823),(1555,131953476337832),(1563,16107405345),(1568,16108044331),(1569,86447494243330724112629774),(1571,16107372577),(1572,10604445729),(1573,139104932520117),(1575,563016479982411856),(1579,1441220608355917856),(1580,1139543212648317100),(1581,1058472371437559947),(1582,1135026961186545691),(1585,138554169589803),(1590,12618036865563303231567),(1600,991321),(1601,78621994049578),(1602,1058472370161983627),(1603,1116979579207491614),(1606,1121528814138876077),(1611,5866753748655930482823),(1612,9335110967616660021387),(1617,1504317179809054790),(1618,12765664862997775466522),(1620,139104932823221),(1628,1139547611097522345),(1631,58830449360938),(1632,359),(1635,936862535235395729),(1638,8389492828),(1639,6107250717),(1640,463919145969901590),(1645,131956025319451),(1646,63225609928730),(1647,13208954238642357321766),(1648,846853145309220564801958363154),(1650,7181139994),(1652,8389353503),(1653,1116981228945211420),(1654,56630150881291),(1655,5903674260600472608903),(1657,12765664862997775466527),(1658,1058470171139219594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1edc05c8bd5014d 0x184434087f9184a 0x9cc12b85ab0b96 0x42c1178039014f) (w 0x1f0a05cc80b09ae 0x10a40b0410b9982 0x14f425c891510ce 0x5861fa8843106e)) (q (w 0x582117c393133d 0x8d601c80b904e6 0x1bd4117810b0f75 0x11e401c82350ffa) (w 0xcb205cc0b90082 0x8d605c810b84ae 0x95c1fa87310451 0x2e404782730072))) (q (q (w 0x612114c00d046a 0x1cc4053423581ee 0x9cc01c84d707ea 0x29e40582290172) (w 0xb8433f847f11fd 0xa841bf85bb1236 0xe4c04686110d02 0x1bdc2d585cb119e)) (q (w 0x1df43fa87ff03ae 0x3426b871504e6 0x29e13980a70172 0x216403880f708c5) (w 0x1ffc67681d704c2 0x184415283230fea 0x20d42d588cf0c42 0x29c13980b904ae)))) (q (q (q (w 0xa54641818c814f 0xa442bd42298252 0x38407b822917ae 0x16ac308885904c2) (w 0x63c3fa87ff03ae 0x15ea11cc2730072 0x8a607080f70452 0x18440eb885904c2)) (q (w 0x28d211ec2730b56 0xc141848637189e 0x8f43b4889b037e 0x197424685490a96) (w 0x20b441b89651086 0x8fe152827307ea 0xe40c780b90472 0x292a053c00d014e))) (q (q (w 0x2eec1b94239876e 0x81401087bb094e 0x2c410880e1149e 0x2da4131835d0252) (w 0x12fc23f821f182a 0x1f1c2fa85ef0d0e 0x95c46789f304de 0x188415287f10ef2)) (q (w 0x16ac2e18611106a 0x172c340882d0c8e 0x984114825c8043 0xb0c108c5ab0c22) (w 0x840c780390453 0x2f3441a8621143e 0x1fc440987fd054a 0x95c00680b9014e))))) (q (q (q (q (w 0x1ce412e400d89ae 0x5c0a183548043 0x246c5ea87c7033a 0x25461287d90cee) (w 0x1c4047851d0ee2 0x1b2c12b84870dd6 0x172c35285ab0c22 0x1fe461280fa814f)) (q (w 0x29c2aa870308f2 0x172c3408257072e 0x122c29440a7801a 0x3dc1aa40b98922) (w 0x1f1c676807117aa 0x1edc24c891b04c6 0x1dc43f487f9184a 0x3ee2d5861104ae))) (q (q (w 0x11e403881c10ff1 0x95c05380fb0e06 0x29e00685cb0d02 0x10a07dc1d70949) (w 0x50e19c833113fa 0x95c37580f10e99 0x1d32078c487014e 0x812078c0f1009a)) (q (w 0x1c4c070819d8252 0xca413186f1182a 0x95c4068c25054a 0x16ac308821f014e) (w 0x5fc21781448383 0x175427980b1199a 0x4bc6768c1504de 0xa9453f87c704c6)))) (q (q (q (w 0x1dc43fc8c250f6e 0x3c40b981c1101a 0x1aec30886a50172 0x172c10f86210cde) (w 0x135c12b88350b56 0x7dc0ec40f1814e 0x29cc5b4896d199a 0x2abc1d18599027e)) (q (w 0x4fe10f80870072 0x4aa078c09701e1 0x1fe437888ff05c2 0xe5c0b986eb08f2) (w 0x1c2095c5cb0d02 0x4ac3fc87b702ea 0x11ba078c0f104ae 0x266421783c9060e))) (q (q (w 0x1fa43ec8455014a 0x20341528a7f0ee2 0x3c441a86bb0c42 0x4ae5fb80f1814e) (w 0xe40c781d70451 0x76627789c48383 0x7de3ff81750f79 0xa9404e81c10ff1)) (q (w 0x29c41a86bb101a 0x2ffa053c12b01e2 0x20c40eb8075088a 0x1df43ff8c430fbe) (w 0x151423740758ea6 0x1f6c4cc8455060e 0x1754222814514e6 0x98c2da80b102b2)))))) (q (q (q (q (q (w 0x30542df835d0362 0xa945b481d704de 0x1bac03a86c314fe 0x1aec310821f0172) (w 0x170c30885ed106a 0x1742e586a50b56 0x1d600680a7090e 0x3dc1aa81f9089d)) (q (w 0x98c3e3807117aa 0x1ffc3ef81d71236 0x16ac30882570efa 0x172c352821f0172) (w 0x4ae0c4814481e3 0x1aec310842f14f9 0x2c40958205906a 0x4ae2da82630baa))) (q (q (w 0x30541ae81b1041e 0xa945b4826d04de 0x2e437580f114fe 0x17403a8173043e) (w 0x20d431080a7090e 0x1a942d585c30c22 0x60a03ac00d0b96 0x92e53f826d00c6)) (q (w 0x122448484e106f9 0x1bdc2ab8393011a 0x6ac12b85630306 0x92c00680a706ca) (w 0x188403a81ab072e 0x1d600680a7106a 0x16142c485650fa5 0x9c407489dc8497)))) (q (q (q (w 0x6560ca87190cbe 0x78603181e10b11 0x305209fc487027d 0x1b9c1528851033a) (w 0x76466642659686 0xe8c10f8b6912da 0x23c132842f0072 0x174375813f01e2)) (q (w 0x340538075090e 0x2345c181ac811f 0x7bc5d3885d02e2 0x273209fc6a90672) (w 0x1bb40e68393011a 0x11e425c80fb031e 0x15c2ab89090b02 0xa2426884fb110a))) (q (q (w 0x4fc12b81e10516 0x23c0d582bb02ca 0x34053825700ea 0xc6c651890680eb) (w 0x28f427b886b038a 0x9c40748880811f 0x3ee102874281d3 0x3dc0a280070bad)) (q (w 0x262430b835d01de 0xc0a09fc5ab0b86 0x4bc5ea80f70316 0x2f5426287c682e3) (w 0x1ffc0eb80c11236 0x98a0c5c7bd0efa 0x83c0df8bd5046a 0x2da413781b103f2))))) (q (q (q (q (w 0x87c05c818b14fe 0x16ac30888350c42 0x2d4418d85cb0d4a 0x1d412b807102ce) (w 0xe5c05384870082 0x83c0958c1482cf 0x9b413781b103f2 0x2e453f8b69054a)) (q (w 0x20d4310821f01e2 0x172c35285ab0c22 0x3dc03840f182e6 0xe5c0b380f08257) (w 0x29c2438041001a 0x13e416540f1812e 0x59e37181e100c6 0x1cf42dd812f026d))) (q (q (w 0x9bc04e816702ea 0x7dc53f82a504da 0x1aec3378621014e 0x1d42e58681106a) (w 0x95c03880f1001a 0x297414f8254826f 0x4dc27b855512f6 0x4de078800d014e)) (q (w 0x59e3d781c10f65 0x73406e84cb065d 0x1ebc0e040dd8dda 0x297414f80dd02ea) (w 0x29c15d84f712f6 0x4dc01c8257001a 0xf7206ec07501e2 0x5d62ab83b115ca)))) (q (q (q (w 0xeb416580cb0a31 0xb0c09f821702ea 0x2052065c4070072 0xf8418e840f07be) (w 0xefc1c1847107e6 0x333427782cb0a2e 0x73406587d5085e 0x59c0e0873d0dda)) (q (w 0x135c0d0819f068e 0x20b433286470cde 0xe40b985cb0d02 0x20d435d82a5013a) (w 0x4dc01c80dd03ee 0x3412b80f10576 0x2fea006c075014e 0x54436a4075811e))) (q (q (w 0x29e1588b6c811f 0xfd40b089650ea5 0x2c841f2880c8197 0x25c4058273164e) (w 0x18442e1851081bb 0x5045c340f1854a 0x1df40388315005e 0x95c139876118ae)) (q (w 0x20d435886210936 0x2f7c3b7402f801a 0x135c2c5815b0e66 0x2e441a86210936) (w 0x1de410f85cb0d4a 0x11f4095854c826f 0x16ec131867f0162 0x29fc5b4826f041e))))))) (q (q (q (q (q (q (w 0x1de409b881302f6 0x170c35280b9005e 0x16ac2e586210c22 0x135c12b821f106a) (w 0xbe06e800d0936 0x462048c0910bd1 0x3bc353861506ba 0x29fc44080f10c42)) (q (w 0x11d206ec2a5043e 0x75413140ef88de 0x25c017411981ee 0xfac1708b3e805f) (w 0x6e2095c0e10206 0x233c3b88b270542 0x55c5c3413784e6 0x95c0388137164e))) (q (q (w 0x4fe24d813784e6 0x3401784830082 0x120c020880a8283 0x5060a0800d005e) (w 0x4fe405813f0019 0x29a40e4822d0735 0x39c0b684c3076e 0x3072073c4830186)) (q (w 0xa843be8b8712c2 0x9cc35888cf054a 0x34038849b106a 0x11ba0abc14104ae) (w 0x233c35d83f307de 0xa9441a8999014a 0x19bc35d80ee814b 0x464111829881df)))) (q (q (q (w 0x204a0adc60b0c2a 0x18643bc87f1014a 0x4fc07381570fba 0x34017814100e2) (w 0x184401040a584ae 0x2dd2010c5ab1086 0x8441b81d30972 0x7b4534413f8906)) (q (w 0x50624181f316ea 0x93446c81eb0c49 0x22341304157824a 0x74c0ab80e10256) (w 0x2254095416184ae 0xccc25c8125183a 0xfd41a3816116ea 0xe40c784830342))) (q (q (w 0x4ae13982570282 0x116459f810d0c1d 0x38407f810304c2 0xd41b181d302ae) (w 0x1040a080a5031e 0x95c006802f0906 0x3fc4d781b4821b 0x7240e3812504a2)) (q (w 0xd8c0868ac70666 0x504052818f006a 0x3401784830082 0xcac09f410d84ae) (w 0xbc0068273021a 0x77464c83b882af 0x3fc08180db08b2 0x4341368125024e))))) (q (q (q (q (w 0x55c21281a1068e 0x2940c7803506c6 0xbc24180410282 0x29206dc257001a) (w 0xbc01a83630256 0x4fa01ac80b001a 0xbc139803907ea 0xb6c3b940ff801a)) (q (w 0x13bc29e820313b6 0x80466684550e66 0x1f7430c819f054a 0x39c07f86f51026) (w 0xbc2418257006a 0x36c052818f001a 0x32a4153828c805f 0x28dc0ef40358be2))) (q (q (w 0x13f422383350b4a 0xa7c4618712814b 0x15c61382dd0be2 0x153c12b8a69098e) (w 0x26c453484c7021e 0x36e006802f04ae 0x36c12b80351719 0xbc0068397014a)) (q (w 0x14a429e895e806b 0xbc2e586a5043e 0x7144a2852881ff 0xd4086c4ff043e) (w 0x11e42e580ff0d4a 0x341cb80a501b6 0x12a40794035805e 0x95c61387d90be2)))) (q (q (q (w 0x3401789b1043e 0x217a052c25700e2 0x139c1ac84c701da 0x13fc2a7820714d2) (w 0x29605281cb038e 0xd4017800d04ae 0x3b61b78afc81b7 0x3403881e50fb1)) (q (w 0x1a9412b803501b6 0x3401782e50b96 0x311c2f88c26806b 0x29a4263810f0a9e) (w 0xbc12b80a51362 0x592052c035001a 0x2ba41a340db8be2 0xd4006802f0342))) (q (q (w 0x3cc0868b8c81e7 0x1a9423c8c0701b6 0x3401a80a50b96 0x79439340f3805e) (w 0x2cca07fc039001a 0x2e42086c5cb0d4a 0x14f42648b8d09fe 0x36c0d08347021a)) (q (w 0x172c35280f301fe 0x3401780a508f2 0x3401782e5006a 0x2962868250806b) (w 0x1ec2bb40db806a 0x3401a802f01b6 0xcd453a816e81b7 0x36e01a80db147a)))))) (q (q (q (q (q (w 0x20342a3854d16d1 0x14a42d586110232 0x1a9410f852d074e 0x36c03884790b96) (w 0x122079c257006a 0x2e6c079404989c2 0x3cc024800d005e 0x36c0068035005e)) (q (w 0x1f64102880c8093 0x9bc0ad80ee81b7 0xe7c1f780dd07e6 0x37621782a5043e) (w 0x25c01a80db005d 0x19c2077c04901b7 0xa2426a40f3885e 0x37207fcadd15d2))) (q (q (w 0x3a4384870b0dfa 0x1c410f80ff032a 0x126c26b825706ca 0xbc0778049006a) (w 0x7942bb40dd801a 0x1f7c2e586a500e2 0xd4017800d04ae 0x12606e80ef0092)) (q (w 0x37641a862102bd 0x3bc017800d0092 0x1f40384049812e 0x95c06d86eb08f2) (w 0x24403081c280fb 0x36c011807d0e9a 0x340178c8d0092 0x5c413140618092)))) (q (q (q (w 0x19bc308820f03f2 0x16ac5b487710fd2 0x203403887b7106a 0x18401a8257043e) (w 0x124006802f191a 0x31c4064035812e 0x32467a80568093 0xb6c0524061801e)) (q (w 0x2a7c11683b90396 0x50c53b806108b2 0x5ba03ec483167a 0x292064c33f02a6) (w 0x15c26385a1038e 0x30c0648b51066a 0x2bb2052c483167a 0xee411682db0396))) (q (q (w 0x30e2418459153e 0x30c005800f03f9 0x29415d400f8906 0xbc59e807d001e) (w 0x3e01a8257001a 0x155c02b830d12f1 0x130448488270062 0xbc01a8483001e)) (q (w 0x1fe2006c257001a 0xc477400f82ba 0x188424980d8805f 0x342d585c3106a) (w 0x344004031843e 0x24a40eb83ce806b 0xd43fc807d843e 0x16201ac5ab0c22))))) (q (q (q (q (w 0x16610f81fb00fa 0xb7a052ca150b25 0x202a061c10f109a 0x42064c49b026e) (w 0x19dc0d18bf100d6 0x8345a589b10e26 0x4ec5cf8adf0706 0x29dc061832f0fb2)) (q (w 0x4604a81290902 0x1ae16e83bb0d55 0x1f64190813b08a1 0x443db807100d6) (w 0xa7c151872f012a 0x7ec5f689290252 0x199412b80c91002 0x3401a821f105a))) (q (q (w 0x7ec1244011872e 0x340088801043e 0xf5406b83ba8023 0xd622586ab02d6) (w 0x2b2008c0970021 0x95c4558193048a 0x202a035c011001a 0xb0411e40ad844a)) (q (w 0x1d343f487f91016 0xc056818f0072 0xb6c1ad86568187 0xb6419789e70b3e) (w 0xb8c1f340c9811a 0x864602889b073a 0xe4160861b042e 0x3662d585c3106e)))) (q (q (q (w 0x197429e80c90f6e 0x2c9c378882d1086 0x30dc4058bdb0e9a 0x34056809b0ee2) (w 0x95c061849b0006 0x9bc44940ad8022 0xd3452e829f119e 0x31045d484df09de)) (q (w 0x1b2c34787711002 0x1ac23c80110b16 0x224a061c00d015a 0xa7c30d81b30432) (w 0x2ea4277834d14ba 0x1b2c65f85c30d1e 0x30c04d81fb0b56 0x162c056806b08f2))) (q (q (w 0x42c035c011001a 0x203411f880a815b 0x2b401c818f0e9a 0x4ca061c00300d6) (w 0x226c0288185060a 0x33940df821d08be 0x1d745b48c1d0afa 0x20344058b27054a)) (q (w 0x19740fd80390fd2 0x2f6c2e186b1105a 0x30c24d877104ae 0x16ac056809b106a) (w 0x3382056c00d00d6 0x20c00e8071040a 0x131402585c90c6e 0x8540df85b50486)))))))) (q (q (q (q (q (q (q (w 0x86410e825904b6 0x3394467865d0c06 0x95c41685ab16d2 0x310415287e90ee2) (w 0x1ac008880d1002 0x2032008c00d015a 0x754130401d80d6 0x15d426980e100d7)) (q (w 0x2546778677008e 0x1bc461b8bf70252 0xa94672809d0586 0x63c0d08347003a) (w 0x20d435d809b03f6 0x342d585c30c22 0x3dc03540118022 0xe4c0138cc6803b))) (q (q (w 0xfd41f24027979e 0x9cc12b8071008f 0x9e046802680d7 0x134a041c4c511e1) (w 0x33b403f85b50542 0x9c5ea87bb098a 0x1de43f881a500e2 0x1bd43fe8257179a)) (q (w 0x13140138c20812b 0x24a43e381a7043a 0x1ccc151876f143e 0x2f3447886f5012a) (w 0x20143f8839704ae 0x20d43108bf30ef2 0x16ac2e186110c06 0x2b6008800d00d6)))) (q (q (q (w 0xb60c6808d0059 0x1bd467581d301c2 0x16ac308891b176e 0x6fc25987dc8187) (w 0x30c47c81a3006a 0xa8409480710232 0xc410f8bed053e 0x1fc41cb82570902)) (q (w 0x16ac3088779100a 0x564056800d00d6 0xa7c0fa813c806b 0x19ca061c8cf0dea) (w 0x27cc14f892500be 0x10b454d87f30c5e 0x20a02fc8350c42 0x24a42da821d04b2))) (q (q (w 0x20e13785ab0c06 0x30c02f87bb057a 0x1fc408b8257006a 0x340358779100a) (w 0x37a01ac0ad0022 0x33943ee81f50252 0xa8c667803113e6 0x188405680350e66)) (q (w 0x1ac4028bf3106a 0xd6008800d04ae 0x9c37686e90479 0x17e1608039031e) (w 0x19b411e80d90f65 0x20d43588039031e 0xfd449481b304e6 0x17c160809b0072))))) (q (q (q (q (w 0x44416865d012e 0x17e0068035072e 0x24a45d482170461 0x168c2cf829f09de) (w 0xe7418283e680d7 0xfd460e8c051136 0x86413988350d62 0xe449481b3042e)) (q (w 0x25c24d82c10136 0xd4416865d00be 0x254478405f801a 0x18443018257179a) (w 0x2fcc00885ab0b86 0x156c0354095801a 0x7d458a832f00ae 0x109404a8097015b))) (q (q (w 0x1b2c347805f0dea 0x4400680350136 0x32e45e04035872e 0x17c24088ae80bf) (w 0xb541a1405f8982 0x15d405f8b4f004e 0x12cc06887d5034a 0x84c0df8cdd04ee)) (q (w 0x1bb439582a1041e 0x6bc0eb81d501c2 0x246c5db876f119e 0x180c41a8621022e) (w 0x2e42d586110bda 0x442e586a5043e 0xd7204ac00d006a 0x3dc5ea8355057a)))) (q (q (q (w 0x98c3b687c700e2 0x184412b81d700fa 0x87c05c85ab0b86 0x24a203ec5cb0d4a) (w 0x25403e87f7057a 0x1214381800d043e 0x17c01a800d04ae 0xd4008800d04ae)) (q (w 0x1214381805f812e 0x25601a800d04ae 0x254260805f115d 0x3c201ac011006a) (w 0x16440387f700fa 0x3401a85ab0c22 0x4e41708cde80b3 0xc31d405f882a))) (q (q (w 0x29203ec03504ae 0x7841c5851709de 0x75c1398020812b 0xd43ff8813062a) (w 0x8602c800d090a 0x20c0d380270645 0x29fc4f987790e2e 0xa9404e8c570652)) (q (w 0xe5c35d80110042 0xd441a862100b6 0x972010c257001a 0x1fc26284630f8e) (w 0x17c5ea87bd19da 0x121412b84f500e2 0x172c340861100b2 0x75c3fa877d0022)))))) (q (q (q (q (q (w 0x1ffc52b80730b56 0x17e006803518c6 0x1d6426286951621 0x1c43de8bd50a12) (w 0x333c39a81a5004e 0x295c37b805f0fbe 0x1df463187ff03ae 0x16ac3088257100e)) (q (w 0x3401a86cb0d1e 0x17e0088021072e 0x47203fc4150ee9 0x4bc6768171028e) (w 0x1fdc3da85bb03ae 0x16ac308866f0eda 0xa9404e882d0cba 0x188453f826f0d76))) (q (q (w 0x51c2ca40a5906a 0x96c2dd85370a7a 0x29449481b3042e 0x95c27a807100fe) (w 0x20b432e866f090a 0x27402c80210022 0x29fc13786bb054a 0xd441a862100be)) (q (w 0xa9404a40a5801a 0x188453f826d0d76 0x8143eb4095906a 0x20c10287ac8173) (w 0x25405c89290366 0xa9404e8a7f014a 0x164008802100be 0x3441a86bb0c42)))) (q (q (q (w 0x63c0eb82108043 0x131400c405f8072 0x16d407a804b04c2 0x339416181b3043a) (w 0x2da43ae81d714ae 0x21c36382a5013a 0x170c30888350d76 0x8a200cc1fb0b56)) (q (w 0x1fd43ff81d70582 0x512025c039031e 0x9c0288cbf0eca 0x175437681d1033e) (w 0x8742da805f0bea 0x1d7467282c30366 0x12c152809d16d2 0x26c0fd801902e6))) (q (q (w 0x20d435d80590022 0x3401a85ab0b86 0x1fa00cc021031e 0x694016402189ea) (w 0x2edc37b81d301c2 0x4a4409827310b2 0x2fb410f82a51172 0x184400c84810062)) (q (w 0x20d4310805b0b56 0x1f412b800d006a 0x15444b08938805b 0xa842dd86ad00e2) (w 0x315c249877d0fea 0x6424d825704e6 0x20d4358866f0c42 0xc6c65f4031806a))))) (q (q (q (q (w 0xe4c04681d106fa 0x20c2da83230bea 0xa9453f875d13e6 0xc43f888130ef2) (w 0x6424d81fb005a 0x188402d85ab0b86 0x3401a8011106a 0x99a016c07d04ae)) (q (w 0xc644d85bb05a2 0xc2025c9290432 0x30742be804b0542 0x1ac43be87f5062a) (w 0x134a018c273106a 0x760e88051003a 0x2740d985bb0cfe 0xa945b4875d19ca))) (q (q (w 0x9cc0fd80970062 0x20d435d80190936 0xd42d585c30c22 0xb4006809b0072) (w 0x33942fa801c8063 0x1d7404b85b50586 0x204c3bc8bf3054a 0x126c04d80310fe2)) (q (w 0x16ac2e186110032 0xb401c800d006a 0x29fc3fd86f6803b 0x20d431085010902) (w 0x6401a80110262 0xb6006801d04ae 0x1a3c5d484ef1735 0x11e4016809b0d96)))) (q (q (q (w 0xd400882570a02 0x3600e8019001a 0x460de81b7030d 0x2f200cc3b10841) (w 0x343c8401d8146 0x8c04781bc805b 0xae411040318dd6 0x743a84035805a)) (q (w 0x267c539401d8006 0x2e1c480803b0706 0x20b443b87510072 0x222201dc003006a) (w 0xe0c025c9a10636 0x1b2c3478039170e 0x1cec3a88035017a 0xec3a581fb001a))) (q (q (w 0x69436f40518006 0x1660068115031a 0x4d447080d508e5 0x177c151876f0862) (w 0x20d4310882d10ee 0xe0c4cf879680b7 0xd444f883d1332 0x3402880310f0e)) (q (w 0x27cc0ce87008063 0x1c7c151819b19ca 0x1884006879500b2 0xfac0384059906a) (w 0x20f41c1837f05c2 0x384416865d113e 0x144018878f00b2 0x23436f4031801a))))))) (q (q (q (q (q (q (w 0xc600680510062 0xca02cc1a5004d 0x1b7c1178059113e 0x1e545c380708067) (w 0x2f143c7804b0706 0x1b2c018868f0066 0xae40288035001a 0x7401e403180a2)) (q (w 0x4b200ec00d0062 0xc400e8033801a 0xc6152886c803b 0xb8417980cf07cd) (w 0x120417883690e86 0x19743a2849b06ca 0x1a3c2d58603105a 0x15e201ac74b0d96))) (q (q (w 0x11c29e827912c2 0x1cdc24d803500d6 0x1b2c34788350d62 0xd63a5883d0706) (w 0x17640a380010289 0x6fc05b85bb0ba6 0x21d44ca8b0b19ca 0x1d4c152845b16d2)) (q (w 0x18842148039006a 0x20d408d865d10ee 0x7ec3a28737105a 0x3204006803b0e96) (w 0x60018751003a 0xd628f80a9044d 0xbc152845d166d 0x1d0c01a875314e6)))) (q (q (q (w 0xe4c52282531902 0x1cec624851f0b22 0x401c8751001a 0xc3a6801d06c6) (w 0x280c1708368805f 0x1d0c05680358902 0x197401c80a900da 0x1a3c2d58603105a)) (q (w 0xe4c28f874b0d96 0xd43a1403b8b22 0x20b432e80390036 0xbc3a585ab0c06) (w 0x16441c9800d0e76 0x7464082210002 0x8e200dc0030ea2 0xd60118667020a))) (q (q (w 0x1d0c22a823b0c09 0x4a405b801b006a 0xa945b48ce5042e 0x28c640803b0ea6) (w 0x1d4400e8c490a3e 0xbc3a581fb0e8a 0xc006873b0002 0x6e15c80018442)) (q (w 0x10a4018402f805a 0xce407180430f2e 0x1e5464080010122 0x1b244f94031801a) (w 0x14f4317829f0a4e 0x2454113864908f2 0x1e5c214871f0082 0x26641cf83a30862))))) (q (q (q (q (w 0xd9401c80310f0e 0x32043aa84d70936 0xc60068795003a 0x78c0208bb50f0d) (w 0x7464080310906 0x6c017800d0f2a 0x2c7c5e589f8805f 0x1e5c01187570ef6)) (q (w 0xbc45a583570f0e 0x1e44214868f0706 0x46c365883d0072 0x43c4849b06ca) (w 0x343ca801d1902 0xedc0a884208063 0x82201ac0230eae 0x10ac3cb806b0a7a))) (q (q (w 0x2d2c01a87871332 0x1ac43478383069e 0x20d4365883d0852 0x43c4849b0236) (w 0xc400687951902 0x345e2878f003a 0x4096801b005e 0x158c2804001801a)) (q (w 0x33cc3ec401b8902 0x2d44331831b0e9a 0x1bac01c8c5b0d96 0x2d5432c401d890e) (w 0xaec625801d053a 0x8c2fb401d8002 0xc60008123005f 0xaec01880490e99)))) (q (q (q (w 0x97c049401d803a 0xce4021810f0c7e 0x4443ec40358046 0x1dc43f4874d0077) (w 0x415d8123006a 0x12ac4204035803a 0x10a45cf838312ba 0x48c37583390086)) (q (w 0xd400e80010576 0x10c01a80488087 0x6ec54f40358e9a 0x26dc0308207067a) (w 0x120c0f189b514ee 0xaec091801d006a 0x2b3c02b401d8002 0x160c01f83110b3a))) (q (q (w 0x207c0808c1701ae 0x147c0c78123190a 0xd662482870b22 0x763a681990039) (w 0xaec00081230bed 0x13c14d403f8046 0x3104400800f19b6 0x1b2c43f87710fd2)) (q (w 0xfc00e80010ae2 0x3e01f874d018e 0x85c6208cdb1339 0x401884851156) (w 0x31740598800807f 0xc43b880c7007e 0x3c00e82bb001a 0x1fa401d400f8e9a)))))) (q (q (q (q (q (w 0x336a018c7710062 0xc440080b3005e 0x4091800d0ee2 0x1d3415d801d001e) (w 0x7662e80b2801f 0x3e3a68199001d 0x1e4c33181db0071 0x31743ef88310d96)) (q (w 0x1bac26b83650efa 0x4243800f00ba 0x13ec1258056805f 0x2f3c24484cb09f2) (w 0x2ad4467826d0dce 0xbc1528001001e 0x3a017c4870dd6 0xc61b280010dba))) (q (q (w 0xab413580cd0841 0x1cb40f48077029a 0x27c1368393112e 0x201c34e8a7f0dde) (w 0x8c00782bb0246 0xee00088350c42 0x48c1c980930b5d 0xc6c05d86ec807f)) (q (w 0xfe0fd8393007e 0x19ac00a88870d89 0x27dc362401583f6 0x7c232404383f6) (w 0x90c2da8ce507f2 0x1f8408482a5037e 0x2ac02187ff0ed2 0x48c01d803f002a)))) (q (q (q (w 0xbc000800f0576 0x201a00ac0230062 0x4843ff401f8172 0x15c43be87f518ba) (w 0x221c373403b8002 0xec3618ab50d8a 0x54007801f03f6 0x560008031005e)) (q (w 0x130406e8bcf0ded 0x3c00a85330002 0xb2400040158002 0x1a32017c00f0576) (w 0xdfc01c88fd1006 0x310c03986f70726 0xc400782bb0246 0xee000882d0b82))) (q (q (w 0xec53f826d03c1 0x400788350c42 0x5400781ab005e 0x8624280208077) (w 0x76006877d0039 0x74152809d0f31 0x16ac00f88a303f6 0xec010800d0d96)) (q (w 0x400780150062 0x105455289e0803b 0xedc29c85570306 0x48c01180110456) (w 0x317405988068023 0x14cc06e800d0efa 0x7413482bb0022 0x4600a8001001e))))) (q (q (q (q (w 0x10437580fb0ea5 0x44000800f090e 0x1d4c01780fa802b 0x4400080150062) (w 0x8c01f8516802b 0xc41028752803b 0x1b14277801d0e86 0x1d24000800f0576)) (q (w 0x4400a874b03f6 0x1d4c01080fa803b 0x3c00a801d0062 0x1d4a00ac0110002) (w 0x54299801d81ba 0x4600780010022 0x269200ac2a50c99 0x2ec277831b110a))) (q (q (w 0x4c40f401f8d8a 0x18c5d580650a0e 0x2b140fd801f03c2 0xa1c09186c7006a) (w 0x164444b83931892 0xaec624828715ba 0x3e0088001001e 0x3c008c2b90059)) (q (w 0x7e02e80008027 0x13bc0d2817f0e3d 0x1aec36f8489004e 0x1ec3c34021906a) (w 0x843cb826901e6 0x4007801f0f2e 0x52c00c4023801a 0x10fc3c381830e3e)))) (q (q (q (w 0x19c4079835f0852 0x7c3cb80210036 0x3c1b2800d0046 0x3c15c80010026) (w 0x6006800f025a 0x4006804d0e75 0x4014874c801f 0x14ea007c011001e)) (q (w 0x15ac1ce8589059e 0x1a0c174826b01c2 0x2fdc00740118d9e 0x1872007c00f0066) (w 0x4e58582a50466 0x6440bb8a9716d9 0x2f401b8107032e 0x34001873b0ea2))) (q (q (w 0x73c13f8be68033 0x1cec522856916da 0x6e001800f001a 0x1d4c00d82b3014d) (w 0x188435d89910026 0x1d44416883510ee 0x439f87450e6e 0xc39d8019148a)) (q (w 0x1d4a00dc00f001a 0xc3a2800d002a 0x1b2c34780ac803f 0x7ec00f8055001e) (w 0xc00c801b00aa 0x1d441f881f08033 0x3c00c801b990e 0x6a400d40198006))))))))) (q (q (q (q (q (q (q (w 0x66001800f0032 0x6600c80030db1 0x2e7c56f83850825 0x9e42dd89910872) (w 0x1d4441688cf10ee 0x1cfc15187450e6e 0x6438d80010006 0x16ec21c40198006)) (q (w 0xb0402989968037 0x1c0fc80790182 0x31b405a80f90ba2 0x344168cd10cba) (w 0x2f41fa80170072 0x1cdc006873b0ea2 0x6401c80010e7e 0x312408980030e92))) (q (q (w 0x120446640078032 0x441b80cb0972 0xc3a883f5001e 0x2c1a00bc0390586) (w 0xb044948ce50476 0x5c02a82c31086 0x1d143a8800d07ea 0x1c00c80030072)) (q (w 0x1e000804c8007 0xc7c49482371125 0x7ec07584df018a 0x1043a588bd177a) (w 0x1cdc2b8800f0b16 0x1a3c3a4873f0e8a 0x5e24380010d96 0x15c5c781050b05)))) (q (q (q (w 0x218c53e893f0852 0x93a00cca7f04da 0x424494824705ee 0x643a5801f917a) (w 0x62437d871b0352 0x29fc3a1826d0302 0x5c3a98205054a 0x1d1439b800f090e)) (q (w 0x19bc310800d0e76 0x1b2c34788350d76 0x1cfc0018a5b0db2 0x1c01c87490002) (w 0x2bec08780d2802f 0x2bc18784290416 0x3440e58b770a0a 0x66001800f0002))) (q (q (w 0x83c1f7830b094d 0x5f453f8021825e 0x5c00c8753002a 0x1cfc3a2800d0db2) (w 0x188401c8a5b0e92 0x1b2c33188350cde 0x400386cf0d06 0x3440578978802f)) (q (w 0x5c007801d001e 0x128a003c0070006 0x2b1423d8ba914a2 0x24fc0ff4017801e) (w 0x3c020800316a2 0x646748aae8033 0xe0c00b8041010e 0x11841748b590636))))) (q (q (q (q (w 0x191c243851f0d8e 0x1a0c365868f105a 0x52404080390d9e 0x5e000800f000e) (w 0x15a00ec30f01a1 0xcfc49f81050b06 0x121c0c78a3d0032 0x3401e8c49050e)) (q (w 0x1c28f8591003a 0x660078003002e 0x1aec5578a150ecd 0xf46248287106a) (w 0x2b12011c2a5001a 0xa940118019003e 0x147c2c8801d0ea6 0x1d2439f8745001e))) (q (q (w 0x5c365868f14b6 0xc00380390002 0xf457b8c48802f 0x3c00b800d000e) (w 0x2a444740178006 0x163c52284d48033 0xb3c128401d8ab2 0x78427c850714da)) (q (w 0x1a0c174828700c6 0x1b1c000864b0d9e 0x3401e8c49003a 0x3c0018591002e) (w 0x58a00fc0070072 0x2f6440f80250056 0x53c2248a2d0022 0xf462482870072)))) (q (q (q (w 0x147c03782d5001a 0x192c2c8800f072a 0x10cc30440118002 0x2dc0088aaf0ece) (w 0x33944948129042e 0x1aec00f8ac5090a 0x743638835054a 0x18c16a8019010e)) (q (w 0x192c624828703c2 0xe401e8591002e 0x340018571000e 0x224a001c00f0002) (w 0x2d3c38f876f04f2 0x3f41a6831b0f0e 0x1e3c5e28ba909be 0x4c3cb849f0d9a))) (q (q (w 0x19bc35d86911322 0x1e5441a86cf0c42 0x1d543c487830f1a 0x4243800f001a) (w 0x11da003c0030572 0x14f4294889f0436 0x11e4523810f0b3e 0x1c24d804109ee)) (q (w 0x1e5c2e586a50d62 0x20b443b89910026 0x1e0c41a86bb0c42 0x1e543aa87890002) (w 0x1772003c00f001a 0x10a413c8a29077e 0x2e1c4808047069e 0x4c3cb89c10072)))))) (q (q (q (q (q (w 0x188441688771322 0x43c188350d76 0x343ca87550f12 0xc15c8007001e) (w 0xae400686de800f 0x3e2003c003000e 0x25fc2e68ca50162 0xe0c2d682eb06ce)) (q (w 0x2e1c4808a03000a 0x1e240078039113e 0x264441686650cba 0x43c188350cde) (w 0x343c3800d0f2a 0xae4003800302e6 0xae400140058006 0x340968004800f))) (q (q (w 0xc5c2dc40058006 0x171408f82ed0132 0x68c3ab883901ae 0x161c49f83168023) (w 0x15d4033850f02d2 0x140078011010a 0x3400181150346 0x1e5c03a80448023)) (q (w 0x1b7c0088787040a 0x3c019803905d2 0x19143c684870006 0x1e0c00286cf0d22) (w 0x2982008c00d0002 0x104366878f178a 0x1c0458982b70f2e 0x188433786910022)))) (q (q (q (w 0xcc24388350d9e 0x3c00187890eaa 0x4600680010f06 0x25e425a897105f5) (w 0x13040008ae903ce 0xbec25a4013801e 0xa3465c81eb127e 0x442608add0026)) (q (w 0x4600780050002 0xdc64b8bc719dd 0xc08181a30112 0x4e008800d0dbe) (w 0xf8c62c814b1439 0x1e5c072830f090e 0x188433782b70dbe 0x1c0401c83f7106a))) (q (q (w 0x44004800b0026 0x343aa87890f06 0xc00780330002 0x2600182b9000a) (w 0x1b343c780cf0a4d 0x14f426587970082 0x1e1c2c285890312 0x1d54243800f00b6)) (q (w 0x1a9436786910f12 0xa8c467826d0b96 0xf400280090e3e 0x2e00182b9001a) (w 0x1c7c151864115b9 0x2c15c800f001a 0xcc00180050012 0x2a5404540058006))))) (q (q (q (q (w 0x3400087830296 0x13141ba40098006 0xf9c2d683a50812 0xe444f82e91202) (w 0x19bc322865d1322 0x1e1c41a86cf105a 0x43c187890eaa 0x902005c00d0f2a)) (q (w 0xe444f879705d2 0x1400584070012 0x343ca80010f06 0x2b7c13c801a8013) (w 0x2e1c382a3119e 0x1e243aa889f107a 0x1c7c3ca80010f06 0x1e1a004c00d0012))) (q (q (w 0x343c4875500b6 0x34004878c8023 0xdac5c34007800e 0x112c54d8a8f162e) (w 0x1401c8795001e 0x5e2004c007001a 0x39c3cb878f178a 0x43c18789001e)) (q (w 0x3401c84070f2a 0x1c7c0058b868027 0xe444f80130012 0x1e243aa8007000a) (w 0x343ca80010f06 0x55403481d08013 0xc8443b8cbf1322 0x11ac3c78bc5105a)))) (q (q (q (w 0x3c003849b000a 0x1e5400087830f12 0x1e00680090f0e 0x1e1c003889f1769) (w 0xc15c800d0012 0x1e001800d025a 0x21dc34180210481 0x20b436782e9002a)) (q (w 0x10443c687970142 0x1e0c01e878904d2 0x3401c84070002 0x260078005000e) (w 0x1e5c2aa844b00d5 0x1e2436780150d22 0x243c78bc5007a 0x2e0068005000e))) (q (q (w 0x3b45aa869716f5 0xf4102879709ee 0x1c002800f001a 0x64a007c00d0f0e) (w 0x11e44558a5d048a 0x140c65f879709de 0xf40028007040a 0x43c1878f0642)) (q (w 0x1e1c0078bc5001a 0x1932000c00d0016 0x140048bc50546 0x438f803d0f12) (w 0xf40084005801a 0x34000871f000a 0x30572 0x0))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h107 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4158 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1070 u87 87) u93 93),(R u48 Z2240 48),Z3540⟩,⟨(R u23 Z320 23),Z1424,Z2513,Z3787⟩,⟨Z541,(R u34 Z1800 34),Z2789,Z3923⟩,⟨(R Z750 u31 31),(R (R Z2010 u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4036⟩⟩,⟨⟨(R u1 Z103 1),(R u29 Z1254 29),(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z401,(R u32 (R u29 Z1501 29) 32),Z2610,Z3833⟩,⟨(R Z614 u108 108),Z1866,Z2921,Z3947⟩,⟨(R u48 (R u32 Z796 32) 48),Z2067,(R (R Z3225 u125 125) u128 128),Z4093⟩⟩,⟨⟨Z187,(R u18 Z1306 18),Z2354,Z3670⟩,⟨(R u65 Z441 65),(R u32 (R u24 Z1620 24) 32),Z2678,Z3876⟩,⟨(R u29 Z637 29),(R Z1900 u97 97),Z2968,(R Z3970 u107 107)⟩,⟨(R u82 Z901 82),(R u34 Z2119 34),Z3337,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2398 63),Z3733⟩,⟨Z512,Z1746,Z2732,(R Z3904 u8 8)⟩,⟨Z704,(R u98 Z1948 98),Z3003,(R Z3996 u107 107)⟩,⟨Z952,Z2174,Z3458,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4162 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),Z2281,Z3561⟩,⟨Z331,Z1436,(R Z2539 u97 97),Z3799⟩,⟨Z550,(R u34 Z1811 34),Z2802,Z3930⟩,⟨(R u95 Z762 95),(R (R Z2034 u8 8) u56 56),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z125 65),Z1271,Z2329,Z3619⟩,⟨(R Z405 u88 88),(R u29 Z1507 29),(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨Z618,Z1874,(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨Z814,Z2083,(R Z3229 u128 128),Z4101⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1323 82),Z2364,Z3688⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),Z2682,Z3881⟩,⟨Z646,(R u34 Z1906 34),Z2977,Z3975⟩,⟨(R u82 Z907 82),(R u34 Z2131 34),Z3388,(R (R Z4120 u56 56) u107 107)⟩⟩,⟨⟨Z277,(R u95 Z1372 95),(R u48 Z2446 48),Z3745⟩,⟨Z522,Z1763,(R (R Z2750 u119 119) u125 125),(R Z3910 u8 8)⟩,⟨Z719,Z1962,Z3013,Z4005⟩,⟨(R Z966 u87 87),(R Z2193 u59 59),Z3464,(R Z4145 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4166,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u24 (R u23 Z1132 23) 24),(R Z2299 u61 61),Z3579⟩,⟨Z344,(R u29 Z1452 29),(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨(R Z564 u107 107),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z3935⟩,⟨(R u32 Z780 32),Z2044,(R (R Z3198 u61 61) u64 64),(R Z4046 u56 56)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1286 u93 93),(R u48 Z2333 48),Z3635⟩,⟨(R u1 Z417 1),Z1545,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z625,Z1881,Z2947,Z3958⟩,⟨(R u18 (R u1 Z836 1) 18),Z2096,Z3319,Z4107⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R Z2377 u112 112),Z3697⟩,⟨Z460,(R u34 Z1720 34),Z2696,Z3885⟩,⟨Z657,(R u34 Z1917 34),Z2990,Z3979⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2148 98),Z3427,Z4125⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1400 32),(R (R u48 Z2456 48) u64 64),Z3759⟩,⟨Z529,Z1769,Z2761,(R (R Z3914 u8 8) u56 56)⟩,⟨Z723,(R Z1982 u55 55),Z3071,(R Z4009 u56 56)⟩,⟨(R u82 Z1011 82),Z2226,Z3489,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u29 Z1236 29),Z2309,Z3594⟩,⟨Z380,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨Z594,(R Z1850 u108 108),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3939⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2059 u112 112),Z3220,Z4079⟩⟩,⟨⟨Z173,(R u18 Z1293 18),(R u48 Z2342 48),Z3651⟩,⟨(R u1 Z424 1),(R u127 (R u95 Z1598 95) 127),Z2647,Z3868⟩,⟨Z631,Z1892,(R (R Z2961 u123 123) u125 125),Z3962⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2112 u97 97) u107 107),Z3327,Z4111⟩⟩,⟨⟨(R u65 Z231 65),Z1343,(R u63 (R u48 Z2390 48) 63),Z3718⟩,⟨Z497,(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),(R Z3897 u8 8)⟩,⟨Z671,(R u98 Z1936 98),Z2995,Z3991⟩,⟨(R u23 Z936 23),(R u98 Z2161 98),Z3447,(R Z4129 u56 56)⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1407 32),Z2488,Z3764⟩,⟨Z533,Z1791,Z2782,Z3918⟩,⟨Z735,Z1997,(R (R Z3092 u59 59) u64 64),Z4013⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2231,Z3496,(R Z4154 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4159,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1107 82),(R u48 Z2241 48),Z3543⟩,⟨(R Z322 u8 8),Z1428,Z2525,Z3789⟩,⟨Z543,(R u34 Z1801 34),Z2793,Z3926⟩,⟨(R u95 Z753 95),Z2011,(R (R Z3119 u123 123) u128 128),Z4038⟩⟩,⟨⟨(R u1 Z104 1),Z1259,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨(R Z402 u88 88),(R u32 (R u29 Z1503 29) 32),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R Z615 u108 108),Z1867,Z2922,Z3949⟩,⟨Z804,Z2076,(R (R Z3226 u125 125) u128 128),(R Z4095 u56 56)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),Z2361,Z3680⟩,⟨(R u65 Z443 65),(R u32 (R u24 Z1623 24) 32),Z2679,Z3878⟩,⟨(R u29 Z638 29),(R Z1901 u97 97),Z2969,Z3971⟩,⟨(R u82 Z902 82),(R u34 Z2122 34),Z3339,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1367 u31 31) u59 59),(R u63 Z2399 63),Z3735⟩,⟨Z513,Z1751,Z2736,(R Z3906 u8 8)⟩,⟨Z711,(R u98 Z1950 98),Z3004,Z3997⟩,⟨Z953,Z2179,Z3460,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4163 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),Z2283,Z3572⟩,⟨Z333,Z1440,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z555,(R u34 Z1813 34),Z2804,Z3932⟩,⟨(R u95 Z767 95),Z2040,Z3177,Z4043⟩⟩,⟨⟨(R u65 Z126 65),Z1277,(R u48 Z2330 48),Z3620⟩,⟨Z406,(R u29 Z1510 29),Z2623,Z3848⟩,⟨(R u29 Z621 29),Z1875,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨(R (R Z827 u96 96) u112 112),Z2086,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4103 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1325 82),Z2365,Z3689⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),Z2690,Z3882⟩,⟨Z648,(R u34 Z1910 34),Z2978,Z3976⟩,⟨(R u82 Z910 82),(R u34 Z2132 34),Z3417,(R Z4121 u107 107)⟩⟩,⟨⟨Z281,(R Z1391 u123 123),(R u48 Z2448 48),Z3747⟩,⟨Z524,Z1764,(R Z2751 u125 125),(R Z3911 u8 8)⟩,⟨Z720,Z1965,Z3015,Z4006⟩,⟨(R u82 Z998 82),(R Z2195 u59 59),Z3465,(R Z4146 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u24 (R u23 Z1135 23) 24),(R Z2300 u61 61),Z3582⟩,⟨(R Z347 u87 87),(R u29 Z1453 29),(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨Z565,(R u98 Z1837 98),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3936 u56 56)⟩,⟨(R u48 Z781 48),Z2047,(R (R Z3199 u61 61) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z130 65),(R Z1287 u93 93),Z2335,Z3639⟩,⟨(R u1 Z420 1),Z1546,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨(R u29 Z626 29),Z1882,Z2948,Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),Z2097,Z3321,Z4108⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1334 82),(R Z2381 u112 112),Z3704⟩,⟨Z472,(R u34 (R Z1729 u2 2) 34),Z2697,Z3886⟩,⟨Z659,(R u34 Z1918 34),Z2991,Z3980⟩,⟨Z917,(R u98 Z2151 98),Z3428,Z4126⟩⟩,⟨⟨Z300,(R u32 Z1401 32),(R (R u48 Z2458 48) u64 64),Z3760⟩,⟨Z530,Z1778,(R (R Z2776 u22 22) u56 56),(R Z3915 u8 8)⟩,⟨Z724,(R Z1983 u55 55),Z3085,(R Z4010 u56 56)⟩,⟨(R u82 Z1012 82),(R u48 Z2228 48),Z3491,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u29 Z1242 29),Z2320,Z3595⟩,⟨Z383,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2594,Z3817⟩,⟨Z599,Z1852,(R (R Z2911 u88 88) u128 128),Z3940⟩,⟨(R u32 Z789 32),(R Z2063 u112 112),Z3222,(R Z4081 u107 107)⟩⟩,⟨⟨Z175,(R u18 Z1297 18),(R u48 Z2343 48),Z3661⟩,⟨(R u1 Z426 1),(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2655,Z3873⟩,⟨(R u29 Z632 29),Z1893,(R (R Z2964 u123 123) u125 125),Z3964⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2114 u97 97) u107 107),Z3328,Z4112⟩⟩,⟨⟨(R u65 Z232 65),Z1344,(R u63 (R u48 Z2392 48) 63),Z3719⟩,⟨Z498,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),(R Z3898 u8 8)⟩,⟨Z694,(R u98 Z1937 98),Z2997,Z3993⟩,⟨Z937,(R u98 Z2163 98),Z3451,Z4130⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1413 32),Z2499,Z3765⟩,⟨Z534,(R (R Z1794 u97 97) u107 107),Z2783,Z3919⟩,⟨(R Z747 u31 31),(R (R Z2005 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4014⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2233,Z3498,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4160,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1108 82),(R u48 Z2242 48),Z3553⟩,⟨Z328,Z1429,(R Z2537 u97 97),Z3793⟩,⟨Z544,(R u34 Z1802 34),Z2794,Z3928⟩,⟨(R u95 Z756 95),(R u48 Z2013 48),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4039 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),Z1264,(R Z2327 u125 125),Z3616⟩,⟨(R Z403 u88 88),(R u32 (R u29 Z1504 29) 32),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R Z616 u108 108),Z1868,Z2932,(R Z3950 u107 107)⟩,⟨Z805,Z2077,(R (R Z3227 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),Z2362,Z3684⟩,⟨(R u65 Z446 65),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2680,Z3879⟩,⟨Z640,(R Z1903 u97 97),Z2971,Z3973⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3341,(R Z4118 u107 107)⟩⟩,⟨⟨Z244,(R u95 Z1368 95),(R u63 Z2401 63),Z3739⟩,⟨Z517,Z1752,(R (R Z2747 u119 119) u125 125),(R (R Z3907 u8 8) u107 107)⟩,⟨Z715,Z1958,Z3007,Z3998⟩,⟨Z963,Z2185,Z3462,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4164 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1121 82),Z2285,Z3575⟩,⟨Z335,(R Z1441 u96 96),(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R Z560 u107 107),(R u98 Z1826 98),Z2805,Z3933⟩,⟨(R Z772 u111 111),Z2041,Z3195,Z4044⟩⟩,⟨⟨(R u65 Z127 65),(R Z1282 u93 93),(R u48 Z2331 48),Z3632⟩,⟨(R u1 Z408 1),(R u32 Z1513 32),Z2624,Z3849⟩,⟨Z622,Z1877,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨Z830,Z2088,Z3317,Z4104⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1328 82),Z2374,Z3690⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),Z2691,Z3883⟩,⟨Z651,(R u34 Z1911 34),Z2981,(R Z3977 u56 56)⟩,⟨(R u82 Z912 82),(R u34 Z2134 34),Z3422,(R Z4122 u107 107)⟩⟩,⟨⟨Z287,Z1394,(R u48 Z2450 48),Z3756⟩,⟨Z525,Z1765,(R (R Z2752 u119 119) u125 125),(R Z3912 u8 8)⟩,⟨Z721,Z1971,Z3016,Z4007⟩,⟨(R u82 Z999 82),(R Z2196 u59 59),Z3467,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2302 u61 61),Z3589⟩,⟨(R Z349 u87 87),(R u29 Z1464 29),(R u98 (R u82 Z2583 82) 98),Z3810⟩,⟨Z581,(R u98 Z1838 98),(R (R Z2908 u88 88) u119 119),Z3937⟩,⟨(R u32 Z783 32),Z2053,(R (R Z3200 u61 61) u64 64),Z4048⟩⟩,⟨⟨Z139,Z1288,Z2339,Z3641⟩,⟨(R u1 Z421 1),(R (R Z1547 u93 93) u96 96),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u29 Z628 29),Z1886,(R (R Z2959 u123 123) u125 125),Z3960⟩,⟨(R u18 (R u1 Z840 1) 18),Z2100,Z3323,Z4109⟩⟩,⟨⟨(R u65 Z226 65),Z1337,(R u63 (R u48 Z2385 48) 63),Z3706⟩,⟨(R Z483 u2 2),(R u98 Z1735 98),Z2699,(R Z3895 u8 8)⟩,⟨(R Z665 u93 93),(R u34 Z1924 34),Z2992,Z3983⟩,⟨(R u23 Z934 23),(R u98 Z2152 98),Z3441,Z4127⟩⟩,⟨⟨(R u23 Z314 23),Z1404,(R (R u48 Z2459 48) u64 64),Z3762⟩,⟨Z531,Z1779,(R (R Z2779 u22 22) u56 56),(R Z3916 u8 8)⟩,⟨Z726,(R Z1984 u55 55),Z3087,Z4011⟩,⟨(R Z1021 u88 88),(R u48 Z2229 48),Z3493,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u29 Z1247 29),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z386,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2598,Z3823⟩,⟨Z612,Z1854,Z2912,Z3941⟩,⟨(R u48 Z790 48),Z2064,Z3223,Z4083⟩⟩,⟨⟨Z184,(R u18 Z1302 18),(R u48 Z2344 48),Z3665⟩,⟨(R u65 Z437 65),(R u32 (R u24 Z1617 24) 32),(R (R Z2670 u20 20) u56 56),Z3874⟩,⟨Z633,Z1894,Z2965,Z3967⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2116 u97 97) u107 107),Z3333,Z4113⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2394 63),Z3722⟩,⟨(R Z509 u66 66),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),(R Z3899 u8 8)⟩,⟨Z695,(R u98 Z1942 98),Z2998,Z3994⟩,⟨(R Z941 u20 20),(R Z2166 u108 108),Z3452,Z4131⟩⟩,⟨⟨Z318,(R Z1418 u20 20),Z2511,Z3773⟩,⟨Z536,(R (R Z1796 u97 97) u107 107),Z2787,Z3920⟩,⟨(R Z748 u31 31),(R (R Z2008 u111 111) u119 119),(R (R Z3094 u59 59) u64 64),Z4015⟩,⟨(R u29 Z1043 29),(R u48 Z2235 48),Z3500,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4161,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),Z2276,Z3560⟩,⟨Z330,Z1430,(R Z2538 u97 97),Z3794⟩,⟨Z546,(R u34 Z1810 34),Z2795,(R Z3929 u107 107)⟩,⟨(R u95 Z758 95),(R u48 Z2016 48),(R (R Z3121 u108 108) u123 123),Z4040⟩⟩,⟨⟨(R u65 Z118 65),Z1265,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R Z404 u88 88),(R u29 Z1506 29),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R Z617 u108 108),Z1872,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨Z808,Z2080,(R Z3228 u125 125),Z4099⟩⟩,⟨⟨Z194,(R u82 Z1322 82),Z2363,Z3686⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),Z2681,Z3880⟩,⟨Z645,Z1905,Z2972,Z3974⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3384,(R Z4119 u107 107)⟩⟩,⟨⟨Z275,Z1369,(R u63 Z2402 63),Z3743⟩,⟨Z519,Z1754,(R (R Z2748 u119 119) u125 125),(R Z3908 u8 8)⟩,⟨Z718,Z1959,Z3010,Z4003⟩,⟨(R Z964 u87 87),(R Z2191 u59 59),Z3463,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4165,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u24 (R u23 Z1130 23) 24),(R Z2297 u61 61),Z3578⟩,⟨Z341,(R Z1442 u96 96),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R Z562 u107 107),(R u98 Z1828 98),Z2897,Z3934⟩,⟨Z777,Z2043,Z3196,Z4045⟩⟩,⟨⟨(R u65 Z128 65),(R Z1283 u93 93),(R u48 Z2332 48),Z3633⟩,⟨(R u1 Z415 1),(R u32 Z1516 32),Z2636,Z3854⟩,⟨(R u29 Z624 29),Z1880,Z2946,(R Z3957 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2089,Z3318,Z4106⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1329 82),Z2375,Z3696⟩,⟨Z455,(R u34 Z1719 34),Z2692,Z3884⟩,⟨Z653,(R u34 Z1916 34),Z2989,Z3978⟩,⟨(R u82 Z914 82),(R u34 Z2137 34),Z3424,(R Z4123 u107 107)⟩⟩,⟨⟨Z288,(R u32 Z1395 32),(R u48 Z2453 48),Z3758⟩,⟨Z528,Z1766,Z2753,(R Z3913 u8 8)⟩,⟨Z722,(R Z1979 u55 55),Z3017,Z4008⟩,⟨(R u82 Z1000 82),(R u48 Z2224 48),Z3488,Z4148⟩⟩⟩,⟨⟨⟨Z88,Z1235,Z2307,Z3591⟩,⟨(R Z352 u87 87),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨Z593,(R u98 Z1841 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3938⟩,⟨(R u48 Z784 48),Z2056,(R (R Z3201 u61 61) u64 64),Z4049⟩⟩,⟨⟨Z172,(R u18 Z1290 18),(R u48 Z2341 48),Z3642⟩,⟨(R u1 Z423 1),(R (R Z1548 u93 93) u96 96),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u29 Z630 29),Z1887,(R (R Z2960 u123 123) u125 125),Z3961⟩,⟨(R u82 (R u65 Z859 65) 82),Z2109,Z3325,(R Z4110 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z1341,(R u63 (R u48 Z2388 48) 63),Z3716⟩,⟨Z486,(R u98 Z1736 98),Z2700,(R Z3896 u8 8)⟩,⟨(R Z670 u93 93),(R u98 Z1932 98),Z2994,Z3984⟩,⟨(R u23 Z935 23),(R u98 Z2160 98),Z3446,Z4128⟩⟩,⟨⟨Z315,(R u32 Z1406 32),(R (R u48 Z2460 48) u64 64),Z3763⟩,⟨Z532,Z1782,Z2781,(R Z3917 u8 8)⟩,⟨Z729,Z1985,Z3091,Z4012⟩,⟨Z1023,(R u48 Z2230 48),Z3495,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u29 Z1248 29),(R Z2324 u111 111),Z3613⟩,⟨(R Z400 u88 88),Z1500,Z2604,Z3830⟩,⟨(R Z613 u108 108),Z1855,Z2920,Z3944⟩,⟨(R u48 (R u32 Z793 32) 48),Z2065,(R (R Z3224 u125 125) u128 128),Z4091⟩⟩,⟨⟨Z185,(R u18 Z1303 18),(R u48 Z2345 48),Z3668⟩,⟨(R u65 Z440 65),(R u32 Z1618 32),(R (R Z2673 u20 20) u56 56),Z3875⟩,⟨(R u29 Z634 29),Z1898,Z2966,Z3969⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2117,Z3335,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2396 63),Z3724⟩,⟨(R Z510 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),(R Z3901 u8 8)⟩,⟨Z702,(R u98 Z1943 98),Z3001,(R Z3995 u107 107)⟩,⟨Z951,Z2172,Z3456,Z4132⟩⟩,⟨⟨(R u23 Z319 23),Z1423,Z2512,Z3774⟩,⟨Z539,Z1799,Z2788,Z3921⟩,⟨(R Z749 u31 31),(R (R Z2009 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4016⟩,⟨Z1059,(R u48 Z2236 48),Z3505,Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

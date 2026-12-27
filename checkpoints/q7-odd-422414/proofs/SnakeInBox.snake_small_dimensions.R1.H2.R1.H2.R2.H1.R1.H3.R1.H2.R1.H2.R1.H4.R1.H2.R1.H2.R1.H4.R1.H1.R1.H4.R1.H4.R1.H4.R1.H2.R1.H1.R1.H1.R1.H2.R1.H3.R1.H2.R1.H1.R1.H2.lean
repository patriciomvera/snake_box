import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 1466531) (lf 1745101) (lf 132507057627309)) (node (node (lf 112710479126669) (lf 16644333688) (lf 112710479126669) (lf 112710479126669)) (lf 1392806) (lf 102158438002440724053245970) (lf 1693419987324829752)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 122610379350227) (lf 3359007)) (node (lf 85837127663781805736230924) (lf 1126003273486450842) (lf 123709958095008) (lf 3293529))) (node (node (node (lf 1543626759) (lf 15369175064) (lf 1543626759) (lf 1543626759)) (lf 12282306727) (lf 7047028745) (lf 16175169768)) (node (node (lf 1140973581) (lf 136351656640566) (lf 1140973581) (lf 1140973581)) (lf 92484965266054652776169490) (lf 6241820693) (lf 16846119099)) (node (node (lf 84628054252200188107194376) (lf 131956025983066) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136297) (lf 68725987057755) (lf 3211569)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 1892455) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 15369207836) (lf 22541666230281) (lf 22541666230281)) (lf 7046897705) (lf 630859) (lf 1126033512673722546)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 1777753) (lf 1139548161054572732)) (node (node (lf 7969822190145161576584) (lf 16107044965) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 139103322218715) (lf 3473723)) (node (lf 6509830161) (lf 139100905971869) (lf 108807456308923179341512744) (lf 3539315))) (node (node (node (lf 5033287691) (lf 1335382) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 14899822734) (lf 134706483601589)) (node (node (lf 46731190542357) (lf 14631329882) (lf 46731190542357) (lf 46731190542357)) (lf 16443154611) (lf 136903762026649) (lf 3547567)) (node (node (lf 102814874558611) (lf 16912449642) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 9298167940976811344028) (lf 3342661)) (node (lf 123708011454621) (lf 581699) (lf 59930565173323) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 1630279) (lf 1080994217999302828)) (node (node (lf 1140973579) (lf 105565330604086) (lf 1140973579) (lf 1140973579)) (lf 11409866894) (lf 133604958691475) (lf 136905641107641)) (node (node (lf 5838659591) (lf 1876054) (lf 5838659591) (lf 5838659591)) (lf 828762948696850582) (lf 122610245066907) (lf 3522847)) (node (lf 121506572230805) (lf 35738222026805) (lf 63229100089443) (lf 3490139))) (node (node (node (lf 4765048839) (lf 133051108442136) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 15638143177) (lf 64329148424243)) (node (node (lf 720655664502898824) (lf 13087752250) (lf 720655664502898824) (lf 720655664502898824)) (lf 100617462112403) (lf 16443416787) (lf 1711436585663037532)) (node (node (lf 119307817394327) (lf 15033213024) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 51133398229021) (lf 3309875)) (node (lf 157232310468622) (lf 106115557187741) (lf 6913024071) (lf 3391851))) (node (node (node (lf 92919001325703) (lf 133051376877596) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 893005) (lf 66528306159669)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 66526963769431) (lf 2048222)) (node (node (lf 1946378251) (lf 16643981413) (lf 1946378251) (lf 1946378251)) (lf 136901614280857) (lf 139103053766861) (lf 3350935)) (node (lf 53328528777241) (lf 1581121) (lf 136904835915977) (lf 3375481))) (node (node (node (lf 10403029131) (lf 15033720928) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 6510190609) (lf 139104664330421)) (node (node (lf 99516071190675) (lf 1876163) (lf 99516071190675) (lf 99516071190675)) (lf 12685058197) (lf 136903761928345) (lf 3244303)) (node (node (lf 120409073885339) (lf 136355683172466) (lf 120409073885339) (lf 120409073885339)) (lf 1414162721943142426) (lf 15101321435) (lf 3162443)) (node (lf 123708011454609) (lf 1630403) (lf 7181262891) (lf 85771570872336)))) (node (node (node (node (lf 1597579) (lf 102264782405656) (lf 1597579) (lf 1597579)) (lf 1482921) (lf 1035937878814244998) (lf 876647)) (node (node (lf 9731956875) (lf 119858981978166) (lf 9731956875) (lf 9731956875)) (lf 62126769446953) (lf 1089987672217763986) (lf 136905573990584)) (node (node (lf 83573018345606) (lf 16241279062) (lf 83573018345606) (lf 83573018345606)) (lf 101167352037526) (lf 8191345281055680184474) (lf 3260709)) (node (lf 121508719763613) (lf 33539064504349) (lf 827491) (lf 3318163))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 1663051) (lf 1666395090623021106)) (node (node (lf 87970662170760) (lf 12483076154) (lf 87970662170760) (lf 87970662170760)) (lf 133602810945683) (lf 14564368533) (lf 139105067245805)) (node (node (lf 119309428007061) (lf 131956428636256) (lf 119309428007061) (lf 119309428007061)) (lf 94300641436780481642561560) (lf 68725987057741) (lf 3424567)) (node (lf 2214830105) (lf 103916399599773) (lf 128108608413863) (lf 3342701))) (node (node (node (lf 900812294115631238) (lf 12215148598) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 15906611405) (lf 112434528969722038816768052)) (node (node (lf 12013723795) (lf 12885770304) (lf 12013723795) (lf 12013723795)) (lf 3825639445) (lf 66526963769429) (lf 3227907)) (node (node (lf 50031738724379) (lf 15435907174) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 123709890928797) (lf 3506497)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 132506789159081) (lf 3506553))) (node (node (node (lf 13624270987) (lf 15436374118) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 1728595) (lf 9298262528114529304756)) (node (node (lf 99516339658901) (lf 1597546) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 1794139) (lf 3375385)) (node (lf 981870491076804746) (lf 103916399583387) (lf 6510321753) (lf 3162451)) (node (lf 1008911880453062800) (lf 630857) (lf 68726792478797) (lf 105562780467216)))) (node (node (node (node (lf 1105927) (lf 10201251864) (lf 1105927) (lf 1105927)) (lf 1876149) (lf 729161) (lf 925805)) (node (node (lf 1171595) (lf 126456051843126) (lf 1171595) (lf 1171595)) (lf 63225878454323) (lf 7852433491) (lf 16980599003)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 9224371956382669815962) (lf 3260711)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 1876195) (lf 3490145))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 14698520779) (lf 1126034063570518226)) (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (lf 133603213598867) (lf 1540279456911474758) (lf 139104664395965)) (node (node (lf 6789122479188201341064) (lf 15435874405) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719529) (lf 105181121517887267174711324) (lf 3277113)) (node (lf 2214797329) (lf 139101174472885) (lf 127558852591782) (lf 3359091))) (node (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (lf 11611234443) (lf 14966939791) (lf 136905641320661)) (node (node (lf 14161436819) (lf 138551351017536) (lf 14161436819) (lf 14161436819)) (lf 7852171285) (lf 66526963769369) (lf 3326211)) (node (node (lf 6107127819) (lf 138553901154406) (lf 6107127819) (lf 6107127819)) (lf 9150418326558640242840) (lf 139103053717661) (lf 3195205)) (node (lf 106113677893785) (lf 106115490054304) (lf 9150666052578913616040) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 63228026216531) (lf 1693419988130267224)) (node (node (lf 1677910035) (lf 16241942642) (lf 1677910035) (lf 1677910035)) (lf 1396146674501828646) (lf 1558296054712647754) (lf 3244315)) (node (lf 1286173) (lf 138001260109995) (lf 123710025212065) (lf 3408215)) (node (lf 417827) (lf 1745091) (lf 68726792233005) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133050571571216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 1876173) (lf 139104127393965)) (node (node (lf 918828891648401546) (lf 16912449571) (lf 918828891648401546) (lf 918828891648401546)) (lf 11409866894) (lf 102158438020455122562727954) (lf 13872496542763149099064)) (node (node (lf 3691175955) (lf 14630469718) (lf 3691175955) (lf 3691175955)) (lf 101717107957911) (lf 121510733439179) (lf 3408159)) (node (lf 121506840682651) (lf 1126003273486385306) (lf 123709958062240) (lf 3359067))) (node (node (node (lf 2617368583) (lf 126454038577176) (lf 2617368583) (lf 2617368583)) (lf 11342766215) (lf 14564270279) (lf 1974508)) (node (node (lf 3288473615) (lf 138550679928886) (lf 3288473615) (lf 3288473615)) (lf 92487031301390908245950482) (lf 7852433429) (lf 1135045111048782010)) (node (node (lf 101715094462613) (lf 133055537627226) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136281) (lf 53332555816989) (lf 3244337)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 7047274595) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 12416524455) (lf 6241755211) (lf 2007157)) (node (node (lf 3422773267) (lf 13087801408) (lf 3422773267) (lf 3422773267)) (lf 8929061901273685835922) (lf 53332287348821) (lf 1139548160517701820)) (node (node (lf 7969822190145161560200) (lf 16108003440) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 123709890977949) (lf 3506491)) (node (lf 6510092321) (lf 139100905906333) (lf 136905372803303) (lf 3309941))) (node (node (node (lf 2885902347) (lf 14630469667) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 14899789966) (lf 139104933028053)) (node (node (lf 10182981059645284720658) (lf 15033172035) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685090997) (lf 136904298930377) (lf 3383707)) (node (node (lf 120407060603027) (lf 133057014022256) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001642) (lf 9298167940976811278492) (lf 3162439)) (node (lf 106113677861009) (lf 614467) (lf 59930564976683) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 12027736542807803314182) (lf 1135037413527748780)) (node (node (lf 1140973575) (lf 12214362166) (lf 1140973575) (lf 1140973575)) (lf 35737416605713) (lf 133605361344659) (lf 136904835801273)) (node (node (lf 5838921751) (lf 15435874390) (lf 5838921751) (lf 5838921751)) (lf 101167352135846) (lf 138003407855819) (lf 3178789)) (node (lf 103914386186381) (lf 35738222026797) (lf 106993846205060452603936802) (lf 3539291))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (lf 12282290311) (lf 14564270217) (lf 1666395641519816786)) (node (node (lf 720655664502898824) (lf 12482953274) (lf 720655664502898824) (lf 720655664502898824)) (lf 133602945179827) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 101715094462601) (lf 15369764960) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023593) (lf 68725718605853) (lf 3326259)) (node (lf 157232310435854) (lf 139101174472891) (lf 6912794663) (lf 3457387))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 630797) (lf 68727329415253)) (node (node (lf 12013707411) (lf 12885729344) (lf 12013707411) (lf 12013707411)) (lf 3557187605) (lf 53332287348761) (lf 3162371)) (node (node (lf 3959660571) (lf 16644874360) (lf 3959660571) (lf 3959660571)) (lf 106115288604825) (lf 121510733389981) (lf 3375425)) (node (lf 35736342732817) (lf 35738222010417) (lf 136904835915945) (lf 3408249))) (node (node (node (lf 11476770955) (lf 1335397) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 6510157841) (lf 9298276040563618513108)) (node (node (lf 117108257235091) (lf 15435874371) (lf 117108257235091) (lf 117108257235091)) (lf 16443220149) (lf 1117015867454554312) (lf 3178773)) (node (node (lf 120409073868947) (lf 138554706460786) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 1843423) (lf 3342667)) (node (lf 864779649611399312) (lf 1663171) (lf 13355929156955920744490) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 1646665) (lf 201218144944230)) (node (node (lf 9731956871) (lf 123157516910646) (lf 9731956871) (lf 9731956871)) (lf 62126769446929) (lf 1089990970752647314) (lf 136904768684216)) (node (node (lf 100065759912082) (lf 16643981398) (lf 100065759912082) (lf 100065759912082)) (lf 100617260679318) (lf 9224371956933029675162) (lf 3309861)) (node (lf 103914386137229) (lf 68723570860085) (lf 860261) (lf 3375457))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 8486322021408760414342) (lf 58829979623499) (lf 134706483716275)) (node (node (lf 87970662154376) (lf 15369453626) (lf 87970662154376) (lf 87970662154376)) (lf 102816619585683) (lf 16443482325) (lf 139105067180221)) (node (node (lf 101715631349897) (lf 133055940280416) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719541) (lf 53332555702301) (lf 3506487)) (node (lf 2214830097) (lf 139100906021037) (lf 127558852821190) (lf 3285391))) (node (node (node (lf 900812294652502150) (lf 12482723875) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 14832738445) (lf 112434676543674628493180980)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 53332287332377) (lf 3260675)) (node (node (lf 3959644179) (lf 131956831289446) (lf 3959644179) (lf 3959644179)) (lf 7084382990303170461848) (lf 139103322218701) (lf 3522881)) (node (lf 53330676293657) (lf 106115557171361) (lf 136904835670185) (lf 3539321))) (node (node (node (lf 11476885643) (lf 868387) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 50033618231379) (lf 9298276040562678857908)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796951) (lf 51133398278219) (lf 3424537)) (node (lf 981886983818403986) (lf 138001394393259) (lf 53332555800609) (lf 3277139)) (node (lf 1008911880453030032) (lf 11953940565911115726914) (lf 68726792478765) (lf 13087408144)))) (node (node (node (node (lf 1006706695) (lf 119856968712216) (lf 1006706695) (lf 1006706695)) (lf 1026919682631073954) (lf 860233) (lf 925801)) (node (node (lf 1171591) (lf 12214681654) (lf 1171591) (lf 1171591)) (lf 32439284424723) (lf 5704933397) (lf 16980598971)) (node (node (lf 48932092846103) (lf 15369715802) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558569) (lf 1810525) (lf 3309863)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 1908965) (lf 3514795))) (node (node (node (lf 13356032135) (lf 10469687324) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 14698504331) (lf 1126034063570518194)) (node (node (lf 3422724115) (lf 133053390143546) (lf 3422724115) (lf 3422724115)) (lf 6863008549520194945170) (lf 1540279456911474710) (lf 139104127525053)) (node (node (lf 7969714099905612644488) (lf 15436914790) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 105181121531399715324264476) (lf 3359035)) (node (lf 4362346521) (lf 106115557073053) (lf 127008761233574) (lf 3391859))) (node (node (node (lf 5033271307) (lf 1335363) (lf 5033271307) (lf 5033271307)) (lf 102815948431499) (lf 14966907023) (lf 136905641320629)) (node (node (lf 7748434236364146507923) (lf 704579) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3350935)) (node (node (lf 6107389979) (lf 16107044970) (lf 6107389979) (lf 6107389979)) (lf 9150449853405433495704) (lf 139103053652125) (lf 3227973)) (node (lf 123705863938201) (lf 12953551008) (lf 7315742819) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 16241279011) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 50033618214931) (lf 1693419988130267192)) (node (node (lf 1677910023) (lf 16643981379) (lf 1677910023) (lf 1677910023)) (lf 1396146674501828630) (lf 1558296054712647706) (lf 3391773)) (node (lf 51129237069845) (lf 138001260044443) (lf 123710025179297) (lf 3424599)) (node (lf 811043) (lf 1679561) (lf 110016382146554406048989228) (lf 15369109520))))) (node (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 434221) (lf 1876181) (lf 1135039063399366860)) (node (node (lf 918828892453707914) (lf 16912769148) (lf 918828892453707914) (lf 918828892453707914)) (lf 1392782) (lf 133605361361107) (lf 136905641238745)) (node (node (lf 5838659603) (lf 15033172054) (lf 5838659603) (lf 5838659603)) (lf 101717107859607) (lf 138003542139091) (lf 3440927)) (node (lf 86322065875085) (lf 1126002723126591642) (lf 123709823844512) (lf 3391835))) (node (node (node (lf 4764852231) (lf 10201415704) (lf 4764852231) (lf 4764852231)) (lf 15503532199) (lf 15638012103) (lf 1974504)) (node (node (lf 79724190736521) (lf 105565599039546) (lf 79724190736521) (lf 79724190736521)) (lf 92487031319405306755432466) (lf 14564368595) (lf 2072701)) (node (node (lf 88520954929289) (lf 136354072559706) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542169) (lf 68725718605909) (lf 3162419)) (node (lf 1288047087359016974) (lf 106115557187765) (lf 7047274567) (lf 3211625))) (node (node (node (lf 9740205152083120300038) (lf 10469851164) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11342766217) (lf 5167996941) (lf 68727597867123)) (node (node (lf 5570256915) (lf 12885606464) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 48934106603545) (lf 1139544861982818492)) (node (node (lf 1269787) (lf 16241279077) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 139103053766869) (lf 3522875)) (node (lf 18143888220177) (lf 9298023808194401697964) (lf 132506789404873) (lf 3342709))) (node (node (node (lf 5033385995) (lf 14631067738) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 122059348295822) (lf 139104933028021)) (node (node (lf 10182981059645553156114) (lf 15033983072) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622741) (lf 123709622395033) (lf 3260681)) (node (node (lf 102814874558603) (lf 136355548954736) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3211591)) (node (lf 123705863905425) (lf 680003) (lf 7181459531) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 15503794375) (lf 925803)) (node (node (lf 1215980696489771014) (lf 13087719478) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 62126769446957) (lf 1089990970819895490) (lf 136905574121688)) (node (node (lf 100615582834835) (lf 868438) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135830) (lf 138003407790235) (lf 3195173)) (node (lf 121506572230797) (lf 35738222026781) (lf 1035953273856082082) (lf 3244381))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 15503646887) (lf 15638012041) (lf 1666395641519816754)) (node (node (lf 79724123619464) (lf 119859250413626) (lf 79724123619464) (lf 79724123619464)) (lf 102816485367955) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 119307280507017) (lf 126458870415456) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023577) (lf 68725987057749) (lf 3359031)) (node (lf 157231907782670) (lf 103916399665309) (lf 128108608643271) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 1044936279962468488) (lf 14832738507) (lf 68727597867093)) (node (node (lf 14161191059) (lf 15369502784) (lf 14161191059) (lf 14161191059)) (lf 7852171315) (lf 48934106505241) (lf 3187075)) (node (node (lf 6107144219) (lf 16912449637) (lf 6107144219) (lf 6107144219)) (lf 136902151184553) (lf 139103053766813) (lf 3408193)) (node (lf 53328528777233) (lf 1441187618913452064) (lf 136905372803273) (lf 3424633))) (node (node (node (lf 10403045515) (lf 1876131) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 7584096273) (lf 9298276040563618513076)) (node (node (lf 99516339626131) (lf 15436636262) (lf 99516339626131) (lf 99516339626131)) (lf 16443154581) (lf 1008925627771322520) (lf 3277077)) (node (node (lf 120409073868939) (lf 138555109113976) (lf 120409073868939) (lf 120409073868939)) (lf 103916399648923) (lf 1827035) (lf 3211601)) (node (lf 1008894837687255184) (lf 1728707) (lf 1941613) (lf 100065222246416)))) (node (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (lf 1482925) (lf 598087) (lf 1974385)) (node (node (lf 9731956871) (lf 12214640694) (lf 9731956871) (lf 9731956871)) (lf 11216124826914660876304) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 100065759912070) (lf 16912449622) (lf 100065759912070) (lf 100065759912070)) (lf 1515577) (lf 9224371956933029609626) (lf 3326245)) (node (lf 121506572181645) (lf 33539064438813) (lf 893029) (lf 3408225))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 58829979607051) (lf 134706483585203)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 14832803989) (lf 139104664527069)) (node (node (lf 119309428072601) (lf 136354475212896) (lf 119309428072601) (lf 119309428072601)) (lf 101717107974297) (lf 68725987057693) (lf 3522871)) (node (lf 4362346525) (lf 139100906021021) (lf 127558852821158) (lf 3309935))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (lf 10994736873683535806474) (lf 15906480269) (lf 112434676557187076642734132)) (node (node (lf 12013756563) (lf 133053792796736) (lf 12013756563) (lf 12013756563)) (lf 4094074901) (lf 66526963769417) (lf 3285391)) (node (node (lf 6107127827) (lf 133056342933606) (lf 6107127827) (lf 6107127827)) (lf 9150449853405433594024) (lf 123709890863261) (lf 3547567)) (node (lf 53330676293649) (lf 106115490054304) (lf 8855486620552901755048) (lf 3187075))) (node (node (node (lf 13624369291) (lf 1335402) (lf 13624369291) (lf 13624369291)) (lf 11611234445) (lf 63227757764691) (lf 2039929)) (node (node (lf 954862087519248530) (lf 16107724912) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772698647) (lf 51133398278171) (lf 3490073)) (node (lf 981886983818403978) (lf 138001394393243) (lf 1585320401323098144) (lf 3342675)) (node (lf 319523) (lf 1646787) (lf 68727060930637) (lf 9664380944)))) (node (node (node (node (lf 2617319431) (lf 123155503644696) (lf 2617319431) (lf 2617319431)) (lf 1368103) (lf 598025) (lf 925745)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 63225878470707) (lf 7852466261) (lf 16846315739)) (node (node (lf 84628054252200188107210772) (lf 126458467762266) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558553) (lf 53332555817045) (lf 3244331)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 1941733) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 119857237147676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670217) (lf 981896882577490058) (lf 1126034063570387122)) (node (node (lf 5570207763) (lf 136351925076026) (lf 5570207763) (lf 5570207763)) (lf 8929061901273753084066) (lf 1540279456911376406) (lf 1139548161054703836)) (node (node (lf 7969822190145161576596) (lf 868453) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184567) (lf 123709890978005) (lf 3391803)) (node (lf 6509830169) (lf 139101174472877) (lf 1908841) (lf 3424627))) (node (node (node (lf 1812062219) (lf 1597603) (lf 1812062219) (lf 1812062219)) (lf 12550758539) (lf 14899822790) (lf 139104664576213)) (node (node (lf 1220629) (lf 1597526) (lf 1220629) (lf 1220629)) (lf 12685058227) (lf 136904298930389) (lf 3449251)) (node (node (lf 50031738707979) (lf 16241279082) (lf 50031738707979) (lf 50031738707979)) (lf 9150449853405299277976) (lf 9298167940976811344076) (lf 3260741)) (node (lf 106113677893777) (lf 12953518240) (lf 7315742795) (lf 3416479))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 63227757748243) (lf 1693419988130136120)) (node (node (lf 3691192343) (lf 16644595832) (lf 3691192343) (lf 3691192343)) (lf 1396146674501730326) (lf 1558296054712582170) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 123709958095064) (lf 3490135)) (node (lf 1368227) (lf 1745097) (lf 139104396091597) (lf 126453501706256))))) (node (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 1026937276964864194) (lf 1135039063399366828)) (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 1360014) (lf 120410819158163) (lf 136905641238713)) (node (node (lf 3691175943) (lf 827478) (lf 3691175943) (lf 3691175943)) (lf 100617327796375) (lf 121510733439131) (lf 3490079)) (node (lf 103914386186389) (lf 1548349) (lf 1859683) (lf 3440987))) (node (node (node (lf 4764917767) (lf 131951596797976) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 13490512009) (lf 1990771)) (node (node (lf 88520417992841) (lf 12482797626) (lf 88520417992841) (lf 88520417992841)) (lf 102816619602099) (lf 14832804051) (lf 68727329235005)) (node (node (lf 101715631349911) (lf 138553095848026) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023605) (lf 68725718605901) (lf 3277107)) (node (lf 157232310468630) (lf 106115557187757) (lf 57731273252903) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 761933) (lf 66528306159701)) (node (node (lf 5570453523) (lf 119859653066816) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 53332287348809) (lf 2056415)) (node (node (lf 1946378259) (lf 16242221170) (lf 1946378259) (lf 1946378259)) (lf 136902151184565) (lf 121510733455517) (lf 3277117)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 132506789404841) (lf 3252619))) (node (node (node (lf 5033517067) (lf 15033172003) (lf 5033517067) (lf 5033517067)) (lf 3020251149) (lf 7584096333) (lf 136905641074869)) (node (node (lf 86321931657363) (lf 1597541) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 136904298930329) (lf 3211535)) (node (node (lf 120407060603019) (lf 138554572243056) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3342663)) (node (lf 123708011454617) (lf 811075) (lf 7181459499) (lf 83572547584016)))) (node (node (node (node (lf 1335435) (lf 100065759117336) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 15503777927) (lf 925799)) (node (node (lf 9731956875) (lf 12214517814) (lf 9731956875) (lf 9731956875)) (lf 35737416572945) (lf 981901281160872082) (lf 136905574121656)) (node (node (lf 100615582834823) (lf 16107044950) (lf 100615582834823) (lf 100615582834823)) (lf 828762948696850582) (lf 9224371956933029675210) (lf 3227941)) (node (lf 103914654638229) (lf 68723839311931) (lf 1089996469384528034) (lf 3342685))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 15503515783) (lf 1044953874296258696) (lf 1666395641519685682)) (node (node (lf 87970662170764) (lf 123157785346106) (lf 87970662170764) (lf 87970662170764)) (lf 133603213615283) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 101715094446217) (lf 15033253984) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 53332555767837) (lf 3408183)) (node (lf 1318945) (lf 139100906021045) (lf 128108608643239) (lf 3309933))) (node (node (node (lf 756688309946753158) (lf 12214255651) (lf 756688309946753158) (lf 756688309946753158)) (lf 1400875) (lf 15906480331) (lf 68727597867061)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 4094107701) (lf 66526426882073) (lf 3195139)) (node (node (lf 50029725442067) (lf 16913309820) (lf 50029725442067) (lf 50029725442067)) (lf 136902151184537) (lf 139103322218709) (lf 3440961)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 136905372803241) (lf 3449251))) (node (node (node (lf 11476787339) (lf 15435874339) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 1513271052548505616) (lf 9150688575524852891828)) (node (node (lf 117108525670547) (lf 868419) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424759956) (lf 1117012018828214424) (lf 3293461)) (node (lf 837755303000948874) (lf 138001394393267) (lf 1843297) (lf 3244369)) (node (lf 1008911880453062808) (lf 1859779) (lf 68727060930667) (lf 102264245534736)))) (node (node (node (node (lf 873787397950750854) (lf 13087473688) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876141) (lf 7047028807) (lf 7584194665)) (node (node (lf 1187983) (lf 15369420854) (lf 1187983) (lf 1187983)) (lf 1466419) (lf 6241820755) (lf 16980599027)) (node (node (lf 100065692762246) (lf 123159932829786) (lf 100065692762246) (lf 100065692762246)) (lf 35737953558581) (lf 9224362949183415074970) (lf 3162407)) (node (lf 121508719730829) (lf 68723570860077) (lf 958565) (lf 3440993))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 12175328511995280900106) (lf 138005018599603)) (node (node (lf 1543675923) (lf 12483117114) (lf 1543675923) (lf 1543675923)) (lf 133602945163411) (lf 9003002018649834406036) (lf 139104664527037)) (node (node (lf 119309428007049) (lf 138553498501216) (lf 119309428007049) (lf 119309428007049)) (lf 136901614297269) (lf 68725718491165) (lf 3211577)) (node (lf 6509830173) (lf 106115557138589) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 1006739467) (lf 12885426211) (lf 1006739467) (lf 1006739467)) (lf 12550774955) (lf 13624729743) (lf 139104933028083)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 53332287234073) (lf 3293443)) (node (node (lf 3959644171) (lf 136354877866086) (lf 3959644171) (lf 3959644171)) (lf 9150449853405433594008) (lf 139103322218653) (lf 3178821)) (node (lf 88521223381137) (lf 12953551032) (lf 9150634525732254580904) (lf 3219847))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 63228026200147) (lf 66528305946681)) (node (node (lf 1237015) (lf 16241279043) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 51133398212635) (lf 3522841)) (node (lf 981886983751221386) (lf 102816351084699) (lf 123710025212121) (lf 3359063)) (node (lf 352291) (lf 1679555) (lf 68727060930605) (lf 119856431841296)))) (node (node (node (node (lf 4764803079) (lf 10201374744) (lf 4764803079) (lf 4764803079)) (lf 10847144904496058220550) (lf 7047159881) (lf 16175169768)) (node (node (lf 26939175854093) (lf 133053121708086) (lf 26939175854093) (lf 26939175854093)) (lf 63225610002451) (lf 5973385237) (lf 16846315707)) (node (node (lf 84628054252200188107210760) (lf 14630600794) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023607) (lf 53332555817037) (lf 3326251)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 2007269) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 123155772080156) (lf 13745036271623) (lf 13745036271623)) (lf 7046832169) (lf 1679437) (lf 1099011914909499570)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 8929043885775664726162) (lf 1540278906820018198) (lf 1139548161054703804)) (node (node (lf 7969822186296669536392) (lf 1876074) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 123709890977997) (lf 3440955)) (node (lf 4362346513) (lf 139101174472861) (lf 66528037642313) (lf 3506547))) (node (node (node (lf 2885804043) (lf 704547) (lf 2885804043) (lf 2885804043)) (lf 837764100167843978) (lf 13557612686) (lf 139104664576181)) (node (node (lf 15944596496403) (lf 14630469699) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 123709622493337) (lf 3514795)) (node (node (lf 85232590957988797898440714) (lf 16643981418) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1531963) (lf 8265136760400524181660) (lf 3293509)) (node (lf 123705863938193) (lf 1597507) (lf 7315742763) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 11476983951) (lf 102157552558725185994768402) (lf 13872496542763149099064)) (node (node (lf 5838675991) (lf 16912449603) (lf 5838675991) (lf 5838675991)) (lf 1396146124410372118) (lf 1558295504352788506) (lf 3522845)) (node (lf 85837127663781805736280076) (lf 1126003273486450858) (lf 1013431976714764448) (lf 3539287)) (node (lf 1400995) (lf 1876169) (lf 139104396091565) (lf 9664544784))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2c4b7c7e50e01 0x11824b9c1a712e3 0x56c0d3497580de 0x249445e81c312ef) (w 0x25ee04b846092f3 0x1d423a9c6e10ea5 0x25f638383d10dbe 0x1f324bfc1450701)) (q (w 0x260e3a789818f9e 0x56c45749858cf6 0x6ac4b787c8930f 0x262e3e787969313) (w 0x56c45a498d8f9a 0x25bc3c9498f923a 0x264e3f287c89323 0x1f3636e87cd0cf9))) (q (q (w 0x1c4a39dc7e50e75 0x2656103875f0f22 0x264c396499787e6 0x2666204845c9327) (w 0x17624cdc3150619 0x11b43ff499d848e 0x268636f87d0933f 0x1c224d1c06d08c1)) (q (w 0x11b440247098dc2 0x269e4b28935134b 0x26a6087822b0621 0x26ae4908523108d) (w 0x70c4d6c10b12ed 0x26c61c68846935f 0x20f24d9c40908c5 0x26ca4dac3cd071a)))) (q (q (q (w 0x43418649b7810e 0x183430889529373 0x26f60ad81a89377 0x6fc3fc49bf8386) (w 0xae400b49c18386 0x1f5439249c38402 0x81c151870b0e4b 0x10942d885d6938b)) (q (w 0x27261738672938f 0x6aa4bfc38712fd 0x1afa4e5c1bd01fa 0x1d2a4e6c27304ee) (w 0x27461b189cf8e76 0x23624e9c7050355 0x275646388c90a82 0x1d6a4ebc5690b01))) (q (q (w 0x27661f9878d0f8e 0x170c4edc22d0b69 0x235c4698889119e 0x277e32b863c93bb) (w 0x27861e789710355 0x1e524f1c3450435 0xe024f2c7db0fba 0x5a4f3c3b50d36)) (q (w 0x1f624f4c8dd10c2 0x1e6c3cc49eb8dc6 0x1cc24f6c7510f33 0x27ac38046dd8dba) (w 0x1f6c3ee874c8e03 0x5a4f8c3cf13df 0x1e0a4f9c16302ce 0x27d63c987838fca))))) (q (q (q (q (w 0x1cf24fbc6df0e85 0x27e6381873d8fba 0x22b24fbc9f70f11 0x27ce454885513e6) (w 0x21964708865002d 0x27cc0b4816102ca 0x27ee3c187d893e7 0x27f64428901002d)) (q (w 0x21664618859002d 0x21a643488e5002d 0x21564548855002d 0x137c20385530b01) (w 0x27fe2b5858309ca 0x28062a9854f080d 0x278a501c3bd07b5 0x8b414049e38696))) (q (q (w 0x281e2a089d6940b 0x5ce0ba800d02e5 0x5be008801502dd 0x5d6203886d002d) (w 0x21b61f583ed0a1d 0x19f2504c7e50e59 0x260c33e49a19342 0x2836504874a9417)) (q (w 0xa5c1b24a0f85fa 0x284e36f87329423 0x1af250ac70705fa 0x160250bc59d0b3e) (w 0x1f3c3bd4a198a82 0x12f450ec7051437 0x1dde3f28776943f 0x1b743824a218f92)))) (q (q (q (w 0x1c1c50982fe9447 0x22344288016944b 0x26864d0877c90a3 0x2314447831f1225) (w 0x28a61168312944f 0x2282515c549080d 0x28b6449888f0992 0x1c1a3edc7dd0fb5)) (q (w 0xc7c49a46df8dbe 0x1c32383c8931192 0x1cde10387370fae 0xeac4a7888513c5) (w 0x1b543934a2f874e 0x86a36ac711054a 0xfca430c90910c2 0x8041bf4a318eae))) (q (q (w 0x167c35f4a3383fe 0x28cc4f18a358b3a 0x221410d49e38d36 0xd2c4f18885929e) (w 0x1b6c38a49e3868a 0xb444ca46db840e 0x264144471587e6 0x1b4144499584ba)) (q (w 0xdfc06a8301002e 0x1a42519c2570706 0x1a6c3644a378cae 0x28ee1d383d69473) (w 0xe0251ec59f0c75 0x1cc1bf4a3f8756 0x27b41e74a418702 0x291612e88689487)))))) (q (q (q (q (q (w 0x18ea523c73d0e5d 0x1a643644a498cae 0x29362b586c89497 0x1de4527c7dd0f09) (w 0x259a529c4fb14a3 0x13ea52ac9590b86 0x195c3464a5788f2 0x243c2e1890a94b3)) (q (w 0x29762fe862294b7 0x297e11285c70b71 0x1cc639887cf13a5 0xcec4e9c1e707b9) (w 0x298e1f4841094c3 0x11741f5844d080d 0x287c0d54a658b02 0x29a611685b894cf))) (q (q (w 0x1dc535c22d0511 0x26423184610822 0x29be23c891c94db 0x29c61c7838d1099) (w 0x29ce45a838d1085 0x29d6424838d1175 0x1a7c463847911a9 0xfbc2dd4a778d42)) (q (w 0x9dc1404a7987d2 0x6aa53ec62314f7 0x62407a4a7f92fa 0x3d2540c0c9096a) (w 0x53448b4a8385be 0x167c31c4a85907e 0x9741424a878b32 0x183c4ad4a898132)))) (q (q (q (w 0x8841434a8b8c22 0x22d40a58842951b 0x166c2cf868e951f 0x434159830c9523) (w 0x2a5621486249527 0x20fc49b852b122d 0x2a662e2842e952f 0x189254dc40f08c5)) (q (w 0x2a7e3408a9d8b7a 0xd5e1ad821106ad 0xd6e107821506b1 0x1cfc3dec7cf0f79) (w 0x1f963f287b89543 0x1892551c5ed0c41 0x11b43fb4aa58492 0xfac22e4aa79242))) (q (q (w 0x27bc1e64aa987d2 0x1cba556c6ad1557 0x1ee2557c7bb0fba 0xb8c1e347b993d6) (w 0x2ac6236890e93d7 0x182a559c623121d 0xe42314ab58b3a 0xb6c1718380956f)) (q (w 0x2aee3ed87ca9573 0xf3455ec9cf06c9 0x2b063ea86ca957f 0x2b0e10380030e16) (w 0x19f2562c5bd0cf5 0x136433e4ac78c8e 0x1eee3ee87ba9593 0x142565c4b101e9))))) (q (q (q (q (w 0xc7c4684acd8856 0x173c3124acf92be 0x1b34365800295a3 0x1b8c39682fa8d97) (w 0x1b8e01d84628d9b 0x1a02396c6450c5d 0xa22569c2fd1326 0xc7c4154ad58dc6)) (q (w 0x273c1b34ad7863a 0x8441e383d695b3 0x1b843a24adb841e 0x1d162f686ae8dc3) (w 0x2b2256ec6450d59 0x1cec3ec4ac98646 0x2b8618f83d095bf 0xa22571c98d0d01))) (q (q (w 0x1b02572c21d049e 0xbe2573c643070e 0xc7c47e4a47948e 0x11b43fa4ae99186) (w 0x28ae2a28a2a95d7 0xbea576c4af0cdd 0x2bc61e68aef941a 0x2bce28d86430d81)) (q (w 0xa123d5c7b70f55 0xa741b247b784e6 0x1ea63ee87a895eb 0xf5a57bc4a90921) (w 0x10342314af98672 0x2bf62e2861e95f7 0x146257fc4b30d85 0x1dc2580c3eb07da)))) (q (q (q (w 0x2c0e3ab87718faa 0x1a023b4c7d50ed1 0xeac3604b058b7a 0x109c212824c960f) (w 0x2c2610e82fc849b 0x16ca585c32311ad 0x14fc2034b0d881a 0x2c461cc8834961f)) (q (w 0x101a589c4ad080d 0x138c2034b158872 0x2c662f68622962f 0x19c258dc20f06b9) (w 0x2c76346869305ce 0x1b2229ec53d161d 0x133c33e4b1f8d42 0x5a591c6451643))) (q (q (w 0xf6a406c817101a 0x2c9e1ee8b2585c6 0xfcc0018ac10ead 0x37c021803f0eaf) (w 0x71408e811f01c2 0x7161048016807f 0x160a104cadf06c5 0x2b061fd840109de)) (q (w 0xe0a594c2b50709 0x12bc35e4b2b874e 0x2cbe3708364965b 0x2cc648181511075) (w 0x1632126c24d0821 0x290c2ba458d8b32 0x158420085629487 0x158e15a83128ac3))))))) (q (q (q (q (q (q (w 0x1b02599c4b30c71 0x9243484b358a82 0x1b541034b378d1a 0x2ce64c885748dab) (w 0x3fc0d34b3b834e 0x1a7c15a8640967b 0x2d06154830c967f 0x6a25a1c7dd0e05)) (q (w 0xe3c0df836513f2 0x2d1e0f48580968b 0x2d26020832f023d 0x2cf45a5c9f906cd) (w 0x1cc417d4b4d8296 0x2d3e1d083cc8e63 0x182a505ca0b0799 0x15ac22e460b88a2))) (q (q (w 0x2d4e2e1862496a3 0x1e125aac1d907b1 0x13f44bb87859686 0x137c2034b4382b6) (w 0xcb454f44df89ca 0x137626e8b1696af 0x287a58bc14b034d 0x2d6659e80ff0996)) (q (w 0x20225adc69f0d91 0x1af25aec7e70366 0x148427e4b5f8d2e 0x1d603a89a296c3) (w 0x268e27d89f50ae9 0x1e24315879b0f7d 0x1b643a4876a93eb 0x18ea5b1c003086e)))) (q (q (q (w 0x284c3be4b65856a 0x2d9e14b82fa9427 0x69c5b4ca2305f5 0x1dec4c5857496d7) (w 0x262e50e81aa8ef7 0x104422f4b6d8976 0x2dc650f81a696df 0x171c2da4b738216)) (q (w 0x13642ba4b758452 0x89c19f831096ef 0x2dee1d48b5496f3 0x2d523b0c76107e5) (w 0x27bc3574b7d877e 0x2dfe048846093df 0x27fa5c0c0870355 0x1e6c3be4b8383ce))) (q (q (w 0x2e160f285828efb 0x2e1e3ce8753169d 0x117239ac7550e69 0x1a425c4c461006a) (w 0xe641b24b8b8686 0x2e3e12483dc971b 0x15f25c8c1e707b1 0x1cd417f4b938982)) (q (w 0x11745c48410972b 0x2e5e26085748823 0x15f25ccc10b034d 0x1e443e14b9b88a2) (w 0x2e761f986530ebe 0x1e5c5cfca1b0975 0x2e8e069830c9743 0x172c2da82430d25))))) (q (q (q (q (w 0x2e9e11485b4974b 0x16ea3adc75b07e5 0x26742dd4ba9881e 0xbac1c0499d8b66) (w 0x2eb62e1868c9757 0x17525afc65716bd 0xaac31e4baf848e 0x56c27e4bb18cb6)) (q (w 0x1d7e3af83f29767 0x18e432082e10ce5 0x2ede2b686c8976b 0x1a42581cb0307e5) (w 0x1e6c3c44bb989c2 0x2eee0b685188f13 0x12da5dec10b05f5 0x2e1c2ba4bbf81e6))) (q (q (w 0x2f064c183cc970f 0x160a5e1c38707ad 0xe025e2c581095a 0x15ac2be4bc78752) (w 0x2f2e2e1861e9793 0x2f3618680370615 0x2a0a5e7c33d0d21 0x80c2c64a838196)) (q (w 0xb0610082c08b1b 0x123a335c59f0cd5 0x167c337448f87da 0x19c62cf86708cdf) (w 0xafa2c7c2030b1d 0x7fc12f42bf8402 0x12361f6848c84bf 0x124a248c3ed0921)))) (q (q (q (w 0x7f4119449387da 0xb0e10082c28467 0x19b24e3c59b138d 0x80415e466d8b3e) (w 0xaee10082ba857b 0x19ca4e4c59f1391 0xfac21e46738b3e 0x18262ce8608887b)) (q (w 0x17622eac59b0ba9 0x167430245d98b36 0x181e2ce86068c0b 0x2bda2ebc59b0bad) (w 0x167c5764af787da 0x9560fb825495db 0x194a2e0c5930b81 0xf8c21b46538b2e))) (q (q (w 0x19562cb8654886f 0xa92328c5970ca1 0x7e415142a583f2 0xa860fc82a08547) (w 0x120a2fdc5950bf5 0xf9423f448387ca 0x12061f2848088ff 0x102a10fc1f5043d)) (q (w 0x7ec2c5440b87c2 0x162e2068a9883f7 0x2de254cc6991669 0x28bc4f14b35821e) (w 0x28be2b5858293c7 0x9324e2c1f91389 0xf8c5b1424d87d2 0x29b60088a6c96c7)))))) (q (q (q (q (q (w 0x2992519c20b1465 0x6e44bb4a6587f6 0x1b5e36b800296f3 0xa36cc6d90005) (w 0x1b4400146cf8d9e 0xe36980028da3 0x81a369c70b040d 0x1c3c103470b8e1a)) (q (w 0x1c3e38882068e1b 0xfca103c713040d 0x1d741f947118eb2 0x184e3da861287e7) (w 0x1bca37dc7dd0df5 0x1e6c37a46f38f9e 0x1bf63cd86fc8deb 0x1bfa37bc7550ded))) (q (q (w 0x1f543cf46ff8eaa 0x1d563ea87628e27 0x1b3a38bc7d50e2d 0x1f5c38546cf8fae) (w 0x1c463eb87108e17 0x1c32368c7c70da1 0x1f1c3ad470d8f8e 0x1b963d986e48eb3)) (q (w 0xa38cc7b30e31 0x1ecc38740038f66 0xfce3d983f28e1f 0x1e02377c7910ddd) (w 0x1e4436b475b8f22 0x1d763c8875e8daf 0x1caa38fc7490e3d 0x1d2436c472b8e92)))) (q (q (q (w 0x7f60fe80168db3 0x5a106c20d002d 0x7fc00b42038406 0x806100801683ff) (w 0x5a105c20b002d 0x21ac00b474990b6 0x1d8e43880168ebf 0x5a3c0c87d002d)) (q (w 0x20bc00b479190f2 0x1e7e44080168f37 0x5a3d9c875002d 0x2410d40178fd6) (w 0x3e007821a8013 0x86a009c0130435 0xf9c0fd421b90ba 0xfbc2c641fb8b22))) (q (q (w 0x163e2cc858e8b1b 0x80a3dac247138d 0xf7c3a4420387de 0x1d7e473875e8e93) (w 0x1d8a10dc8e90435 0x23e43c0476391da 0x1e4647a87908f03 0x1e7a3cdc8390f35)) (q (w 0x23c43d9479f91fa 0x5e3f980168f67 0x2d323e3c00514d9 0x6f45ac47cf8362) (w 0x1f5e2018a648fab 0x18923eec73d06c9 0x1fae55a820f0bae 0x5445c6482f8c46))))) (q (q (q (q (w 0x216e34b86c89073 0x217600780090401 0x1602435c15b1679 0xe341e648718aaa) (w 0x21e6228862290eb 0x1ca243ec7850351 0x288425d47298dae 0x10e420848818cfa)) (q (w 0x1f763ee870291cf 0x2e62474c9810d01 0x129c59949c7829a 0x18ec254864094cb) (w 0x1174038843c94db 0x9ec3044b3388c6 0xe7c36d4b4d8d82 0x2e36218846096b3))) (q (q (w 0x54435789fb09f9 0xf6a5e8c3990a56 0x1c043574bd38776 0xe3c19683cc97ab) (w 0x2f662678b5697af 0x123a5edc0d3091d 0x77c2c04bdd81b2 0x1c040d44bdf8aaa)) (q (w 0x260c34047018d5e 0x11c431e498387a2 0x2f8e0a68b3c97c3 0x17a43578adf06cd) (w 0xa5c4cd4be58bba 0x2f9e19489c49337 0x2e7e38284cf173d 0x1b225f4c3151785)))) (q (q (q (w 0x27ec27d4beb8d3a 0x2206080888097db 0x1ab25f7c78509f5 0xe640a88bed97da) (w 0x18ac2f086a897e3 0x118a2f0c7db09f2 0x2fce038800514c6 0x1ab25fac9710799)) (q (w 0xa745b54bf78c52 0xe844f886ac97f3 0x1b024f8c6450a56 0x3fc5cf4bfb876a) (w 0x2ff608084ba973f 0x22025ffc03303f9 0x6e45b648818646 0x1602600c4cf01fe))) (q (q (w 0x3fc25d4c038ad6 0xf34573867c980b 0x1dfc3bb87530f92 0x17ec3ae87ae95cf) (w 0x1c2c3d285c0980f 0x30262d4862a8f4b 0x302e17d86290cf9 0x2d5a606c1b91679)) (q (w 0x2fc2607c7051302 0x17d44cb4bf18a56 0xe9c1ed45f58bee 0x30460a281a68bef) (w 0x2d363318b4d0d79 0xc54609c6430d21 0x53429584fa982b 0x3066175866e982f)))))))) (q (q (q (q (q (q (q (w 0x1b0a4fac9f509f1 0x120260cc6bd1832 0x8742da4c1b9606 0x9042e04c1d8b7a) (w 0x15642ad84068483 0x2cb62568b2c983f 0x9c42fd4c219832 0x17ea611c6a90d5a)) (q (w 0x16f455147ad8f5a 0xe02551c6790d52 0x11c427d4c2585c2 0x30a61df83da984f) (w 0x194a615c1fb0c59 0x194e33c868105a6 0x90633c82410cf9 0x14e2616c1dd07b5))) (q (q (w 0x11fa617c7590f1a 0x30c6316862b018e 0x1ab4619c9e50ae9 0xf344f68574986b) (w 0x1d743d78c22986f 0x2c0e5818c309847 0x16d2618c71b043d 0x15d261cc5bb084a)) (q (w 0xb7415f4c3b9742 0x30fe1c28383187b 0x1242620c1650705 0x12f2621c51501ae) (w 0x17143124c4581fe 0x1f6c4c08aa2988f 0x312615a830a9547 0x312e2a58547080d)))) (q (q (q (w 0x1c76386871d04a9 0x1af2626c33d07ad 0xb6c1604c4f8bfa 0x1a42628c3130622) (w 0x17342034c538982 0x315e2e485b298ab 0x316627484e1080d 0x2c761fe85cd1639)) (q (w 0xf32621cc430a1d 0x58c2894c5b871e 0x317e1c783ce98bb 0x318633283370d1d) (w 0x318e33283af0d81 0xdfc1c180d5057d 0x319e159831298cb 0xe02634c3370d21))) (q (q (w 0x19c2635c3ad054e 0xd043494c6d85d6 0x31c61c78a4298df 0x1b02634c65b18d1) (w 0x3f40d34c7384f6 0x31de15a838098eb 0x31e632d82af0c79 0x18ea63dc5ff0d7d)) (q (w 0x10425eec63917ba 0x310a63ec45d0846 0xfc42054c7f8872 0x2fc36c8b630ece) (w 0x13e427d802700ca 0x265a032c4bb0972 0x1c2c39040bf846e 0x1da421b43f1852a))))) (q (q (q (q (w 0x10ec22e470b9462 0x1da62658bfc8e43 0x31fa5a6cb4d080d 0x3441c04bfd8802) (w 0x2eae1708baa9903 0x102a641cc4b0a29 0x9e25d84b9004e 0x1e5a032c47900c9)) (q (w 0x2a8e2ba87951546 0x308e35484491845 0x157a4c6c98d0ae9 0xa4436d4c8587fa) (w 0x2aec33c428d851a 0x191430c861b0d52 0x322631482fa990f 0x2712645c10b0355))) (q (q (w 0x1f0c3284c8d858e 0x26dc0d54c8f8eba 0x11345894c91897a 0x18f406a85129927) (w 0x325e3848976992b 0x326616b849d191d 0x1aa264dc6590c71 0x189264cc6af1932)) (q (w 0x327e2038c9d8b9a 0x32861fd840109d5 0x188a3f5c44f0fd5 0x9ec1ed4ca38c02) (w 0x1fac3114ca58c46 0x329e2e386208fd7 0xe12586c5c51619 0x10943124ca98572)))) (q (q (q (w 0x1ddc3c180649957 0x13ea032c5750f26 0x1c9c150487d90fa 0x32b62208b628543) (w 0x1f0a657c2970c61 0x1c245c04cb18eba 0x32d622b85109967 0x324638487771921)) (q (w 0x32de1c7829d15e1 0x317265cc2311751 0x16e262ec69d0916 0x1efa118c231081e) (w 0x17f460c4cbb8efa 0xd443494cbd8802 0x103462b4cbf8b96 0x330634c8bb698af))) (q (q (w 0x19ea661c4010c11 0x12ea662c3cd05ae 0x11e425c4cc788f2 0x332e2118b329993) (w 0xe02666c6451415 0x11e45b64ccf9386 0xfec6654cd181fe 0x13e452884be99a7)) (q (w 0x335e4fb836699ab 0x310a66cc0ff0355 0x19943484c438a7e 0x337633286c099b7) (w 0x1b0266fc0fd0e61 0x114430f4ce18cbe 0xd343494ce3880e 0x339e2a08bc899cb)))))) (q (q (q (q (q (w 0x1a441ec84b318d9 0x33a6257867098db 0x14d461a4ceb8d1e 0x14d40e68c3499db) (w 0x33c60a884fa99df 0x33ce01b80d303f9 0x1fb267ac46d1125 0x14846384cf788da)) (q (w 0x33e612e838298e3 0x9b4225849f0e29 0x127e0bf817d0476 0x228238ac535170d) (w 0xe844514b87865a 0x33f61cc86ae99f7 0x317a67fc24f0509 0x33dc44e49ef93de))) (q (q (w 0x340604c846099ef 0x340e26c832d186d 0x34160a981570db1 0x341e193839b0799) (w 0xf34169c2d30d59 0x2b6462f4d098736 0x25c1424ad9871e 0x5540ac86d69a17)) (q (w 0x15542a884069a1b 0xf32687c57d0aa3 0xe12688c389064a 0x2142689c38305ba) (w 0x345644b8013001e 0x18aa67dccfb1061 0x189444e4d178c8a 0x226a68cc89b0c1a)))) (q (q (q (w 0x226a68dc89d0c1a 0x311c44c4d1d8c22 0x226c3068611113a 0x20c41cc8cee9a3f) (w 0x191413e827b0342 0x14344518ab5110e 0x12b425886990d42 0x1b2422784071666)) (q (w 0x347c26088970c46 0x118c04b87ed08ba 0x227468c85c31142 0x226c30888990c1a) (w 0x3486449888d113e 0x2ad406d82150579 0x1a64350850d022a 0x2ccc26f84b1094a))) (q (q (w 0x188c364844f080e 0x347c44b888d1a42 0x26c428860d113a 0x226c231845d00e2) (w 0x2ccc34e8c948a1b 0x100425684af094a 0x34862278622992b 0x21442868c95080e)) (q (w 0x117423180710136 0x227468f8897111a 0x117a038c89b0c1a 0x170c68c450d889e) (w 0x2264306889d1942 0x226c038856b0c22 0x348e03b8284992b 0x15b422c8d25887a))))) (q (q (q (q (w 0xac453e8d1488b3 0x346442885c70b5e 0x116422f809b0132 0x183444e863d0c72) (w 0x1b1c44d86111132 0x19142908aa288b3 0x56c29189a29547 0xf0444388311a33)) (q (w 0x17fc3608d15075e 0x188c0e08aa31146 0x117a693c0970fda 0x8bc4508d271a4a) (w 0x16cc2dd85c30b8e 0x116444f858f08f2 0x101c25684af094a 0x224c4478891192a))) (q (q (w 0x1c4363856b0ada 0x1834308889d1132 0x130444b888d1136 0x2468a40719a3e) (w 0xf7413d834b08b3 0x20c41ed83b70c46 0x70c0db880f1112 0x32560d78897037a)) (q (w 0x129431c4aa39546 0x24c1434d15895e 0x349e2b684609a4b 0x12942474d298132) (w 0x34b65a984ea9a57 0x345444f4d2f9a3e 0x228c3128aa30b5a 0x16b636380710982)))) (q (q (q (w 0x13cc68a85870bd5 0x12e46648575113e 0x1d0c3d5877d0f32 0x17b41c383670e82) (w 0x22842d68b2d0d82 0x34bc25684af09c2 0x221c0ad87d5101e 0xa14127825d1136)) (q (w 0x224420484c1192a 0x347c5b786c71a52 0x223c04c888d000a 0x34042b5889300e2) (w 0xb7436044f39a36 0x26469184f28b5b 0x1d062c0889289e7 0x22844078bd71111))) (q (q (w 0x223c622880e8f57 0x130444b888d09be 0x101a551c0710812 0x287459e4b2d9886) (w 0x144c0d781451546 0x12b4252880f0b02 0x225c446840709be 0x2a8e2b6888f1a3e)) (q (w 0x14fc596848b0a1d 0x223455184010872 0x103c4288d1f112e 0x1c444d86111132) (w 0x203a551c56d09e6 0x52c07f883103b6 0x2cb60d781a90356 0xd9c5b7c5df0d55))))))) (q (q (q (q (q (q (w 0x22841cc864517af 0x5140b184e71062 0x11c407f8511101e 0x1f6c50d84b9097a) (w 0x2cb438187050e7a 0x223c20484c10b02 0x184444c840f10a2 0x1a7444f84f300e2)) (q (w 0x1a8444386991146 0x226c23080871546 0x12b45874aa38ada 0x18942d88286961f) (w 0x2c3c5518457165b 0x1c468f8897111a 0x184444c860d113a 0x2cb444e4aa39136))) (q (q (w 0x226c30888990c1a 0x143a587c07108ae 0x2272287c51501ae 0x2264551860d1a5e) (w 0x2b72596c89b0c22 0x31643ca88a10fb6 0x14d41cc880f0aea 0x58c41887d5036e)) (q (w 0x10042528511028a 0x227c4518887165a 0x143c34e86990d42 0x130444b888d161e) (w 0x103c428888f0812 0x1c444d86111132 0x2a8c449856d09e6 0x2c3c2568d2c961f)))) (q (q (q (w 0x183444e8d1f1546 0x2a8e44d86111132 0x22342568879080d 0x183444e8d1f112e) (w 0x1a6c3614b0f9136 0xe842958700965b 0x17f423088a3010e 0x53431185ed089e)) (q (w 0x79c0ed88891062 0x13bc2b58581035e 0x227468f84011942 0x2a8c448889b0c1a) (w 0x1f245ec4701961e 0x2c3e12f82809547 0x1b2455a869b04bd 0xa1c140845b04ee))) (q (q (w 0x226431286230b62 0x226c306889d0c22 0x1c6380807109e6 0x1c2279c0ff14cd) (w 0x184444e889916a6 0x16d2038c89b0c1a 0x12945ed4701844a 0x13fc52884b894cf)) (q (w 0x2f6e157837e97b3 0x1162329ccb10ca5 0xd2c1ee4459912e 0x31161a283d89887) (w 0xae41c04c95876e 0x347e5ef84de9963 0xf62697c1610339 0x25c1434d31876e))))) (q (q (q (q (w 0xeec1db84589a67 0x34be0768d2e9a6b 0x34de0cf80c90345 0x18ea69cc2470465) (w 0xa0269dc2af0cb6 0x3541bf4d3d844a 0x9e40414d3f8706 0x11626a0c19b033a)) (q (w 0x6a26a1c3450696 0x10342034d45829a 0x352634e86409a8f 0x16ec2de821d15a5) (w 0x1a845dd4d4b8b66 0x283e50783d09777 0xaea6a6c0d10401 0x353e320863905c2))) (q (q (w 0x30fa6a8c9810cf5 0x8b41884d5384ba 0x7fc0fe82889aab 0x348e69184609aaf) (w 0xf3a507c31d141d 0xd920e5c38d0396 0x10a42dc4a47948e 0x356e2a6883a9ab3)) (q (w 0x1b0435f84510abd 0x357e14e862e9abb 0xbe26b0ca911295 0x187c4a14d63853a) (w 0x305660a86ac9acb 0x359e01980350b75 0x35a64c086450cf5 0x35ae3ed86450d51)))) (q (q (q (w 0x2eec24884a70a29 0x2aee55d86aa9777 0x118a6b6c63d1265 0x16d26b7c625084a) (w 0x21c426f4d718b86 0x35662068d589ae7 0x1b0a6bac4c11791 0x103450046038c06)) (q (w 0x35e62128a629aef 0x5f26bdc42314c5 0x187a06fc14f01be 0x42c25d414f8b9a) (w 0x35fe1d0883e9afb 0x1fc26c0c0810165 0x211a6c1c8c90382 0x15d26c2c8b90296))) (q (q (w 0x27046c14d878a6a 0x360e0d780b31383 0x1e026c4c10b0e61 0x362e4a3800f0012) (w 0x3636140827304bd 0x22cc007800910a9 0x7fc0fe82809b1f 0x86c6c8c00f0012)) (q (w 0xa040368bfe9b27 0x4c6c74bff850a 0xdf434f82be9b1f 0x34fc5ff4d958706) (w 0x364e0098d929b2f 0x95c6cbcd970705 0x2aee55d867a9b33 0x246cdc01310b1)))))) (q (q (q (q (q (w 0x3676466825704ba 0x2334004800f1b35 0x18ec53689c89b37 0x368613b86229b3f) (w 0x19f25f8c64517e1 0x9cc1c04da3931a 0xc041aa4da5870a 0x14626d3c24305b6)) (q (w 0xb8c1bf4da981b2 0x36b612182809b57 0x31926d7c4090b75 0x129c2474db18766) (w 0x2bfe57f866e9b67 0xe0a6dac5ff0c45 0x36aa6dbc2570f6e 0x2bfc3364dab85b6))) (q (q (w 0x1484291884c95ff 0x36ee23687ee9b73 0x36f645785231065 0xd626dfc5231061) (w 0xe02592c249164a 0x32c26e0cab9057e 0x14d44934cb18d3e 0x1afa6dccdb9107a)) (q (w 0x1dec6634dc38cae 0x1d163ed87448ef7 0x2b2e0a08acb0271 0xa226e2c3a507b1) (w 0x18226e3c6c906f6 0x1b0435f8dc988a2 0x373602580b09b97 0x2f826e7c4530105)))) (q (q (q (w 0x36e454b4be18c86 0x37461a683dc952f 0x32c434f80d70c79 0x37266e486c09ba7) (w 0xa1a6eac5071b65 0x88c6924dd7845e 0x1a7c2c785b49bb3 0xc401b82869bb7)) (q (w 0xc2c6efcd4d1bbb 0x10a45d74de18622 0x1a4a6f1c68f0d22 0x19c425783fd175e) (w 0x1bc12f4de59bc6 0x83c6d68de7850e 0x13409d4de98486 0x37b60f485829bd7))) (q (q (w 0xd346f7c3ab07ad 0x5a435085129be3 0x37d61e086c09be7 0x1a2c12484290bb1) (w 0x37e62e585b49bef 0x34e2440c4cf1101 0x37ee00380d3061a 0x25ea6fec1e70b01)) (q (w 0x79c2c14dff8ad6 0x307c1e186c49c03 0x292634b8a489c07 0x3352702c33d0615) (w 0x133c4074e0788f2 0x133c3cf4e099142 0x9ec3114e0b901a 0x383e19e86929c1b))))) (q (q (q (q (w 0x384626484cf1039 0x384441584cb1269 0x241426c88189c27 0x385e19c83dc9c2b) (w 0xb8431a80d90581 0x384c70a89128c6b 0x386e170830a9c33 0x20923dcc7b90d55)) (q (w 0x24ca70ec92f0996 0xf5a70fc8290996 0x9ec6c94e21877a 0xa02712c6231c47) (w 0x3441604e2780de 0x348a160c3110616 0x389c1434d238132 0x38a622a80829c4f))) (q (q (w 0xc2a715c4df0b05 0x18c2716c2c106de 0x32ee23c8cc71976 0x118a717c247050d) (w 0x10f42304e319af2 0x6c463a4e3387f6 0x38d61a78b9098eb 0x1a326e1c6971b85)) (q (w 0x167c202859b09da 0x9746a64e3787fe 0x2a5a71cc3810706 0x1daa71dc51b0a26) (w 0xea41ec476b8e3e 0x150c4eb4e3d869e 0x39062aa8e2a9c7f 0x101a721c0f10285)))) (q (q (q (w 0xd247214e458cd2 0x10042764e4798b2 0xfbc2c74e4987f6 0x33ce1f68cf28b1f) (w 0x2eba305c59d0c15 0x1a6c6314baf8b36 0x350e19d8d4298c7 0x385264ac1d91929)) (q (w 0xfac6494e119c22 0x38560ec8e3c9927 0x34ba654c69f1951 0x4c42e4d2f875a) (w 0x34ee34f8d3a90bb 0x2f8a1ffc3ff1639 0x10043eb4b1d8362 0x2a1e5438bb48faf))) (q (q (w 0x323a5dac3e51835 0xf8c3854be38b2e 0x306e5488de28e17 0x391a647c2171c05) (w 0xfec4734de38432 0x17d62ca85f491cf 0x44e08980070229 0x374a08ac21b10b9)) (q (w 0x15ac3eb485d8572 0x354e0068d528faf 0x340a473c56d11cd 0x15b43904d0383a6) (w 0x374e13b86088e43 0x1ba636886e90119 0x18ea459c8b31b1d 0x26826c7ca6d0ce6))))))))) (q (q (q (q (q (q (q (q (w 0x144a4d0ccc90c8a 0x16c469c4e038a36 0x166c7114e3d8076 0xf5a711c6250c46) (w 0x364c723c3330772 0x389c13b825e9c97 0xccc1eb4e4d8502 0x364a728cd931c9f)) (q (w 0x2ad2729c3390666 0x8741434e5587f6 0x166c2ce86209caf 0x190c238863e9cb3) (w 0x397672686229cb7 0x306a72ace550bad 0x1cc5ff4e5f845a 0x16d461c85d89cc3))) (q (q (w 0x16f42048a689cc7 0x3996649858094d3 0x118a677c64519dd 0xbac3474e678ada) (w 0x2ade04d8ab69cd3 0x1e7a735c0131aad 0x252c004800f0026 0x245c66389049cdb)) (q (w 0x398a738c9331cdf 0x191448a4e738b1e 0x20ba73bc9111ceb 0x1a0273cc3fd0802) (w 0x2a941ac498d931a 0x39f606781709cf7 0x27ee60b89fb0d59 0x145273fc42d00a5)))) (q (q (q (w 0x11540424e818ad2 0x3a1604b80ac9d07 0x3a1e14387b508c5 0x364a711c3a51c45) (w 0xdfa744c3a7074a 0xad46cf4e8b8d3e 0x3a3e2ff86c29d1b 0x31ea748c5d10c49)) (q (w 0x394a749c5ff15fe 0x19144a74e538b32 0x362a4a7c94b128e 0x4c3cf89fd0c8a) (w 0x253e4a78009001e 0x2400780130405 0x8b47314e958b32 0x3a6615381149d2f))) (q (q (w 0x3c74dc01303f9 0x19144b14e9d8436 0x14ac4924e9f92ce 0x14ac4914ea19096) (w 0x1c3c3a34ea39092 0x3a9632288a08e8f 0x331a753c34d07ad 0xfa422e4ea981fe)) (q (w 0x36a41c04c7d98fa 0x26c56a4da982d6 0x5240a386d895ab 0xeb4153837c828f) (w 0x3a2e15a8e8a8293 0xea4755c16106f9 0x3abe01c83109d5b 0xad462480370619))))) (q (q (q (q (w 0x89c74c830c9d63 0x95c1404eb3806e 0x3ade34d86be9d6b 0x133c6634aff95fe) (w 0x1a6c6e48eb69d73 0x2bfc661866e9b93 0xb9c661cdc90d36 0xe1403687b69d77)) (q (w 0x3afe11582889d7b 0xc3275ecebd06fd 0x3b06159837d019e 0xc2a72ace550c49) (w 0x11c47014ec3845a 0xc441148e989d8b 0x2f843564ec7861a 0x279456e4be189f6))) (q (q (w 0x171c31249e58aea 0x3b2e0b58bfe9d93 0x33a63478ce90d25 0x274a766c34d0b96) (w 0x40456949d38696 0xbea569c323099e 0x1ee43164ecf853a 0xcdc1a08e948f73)) (q (w 0x1a6c1d783809da3 0x3c009880c9da7 0x208641080091042 0x1eca76ac6990d81) (w 0x24fc009800f0012 0xcfc11083109daf 0x3b6e12b8d3e9db3 0x3b76009800903fd)))) (q (q (q (w 0x20f2154c2a90615 0x6a44de8edf8296 0x22dc30888b49dc3 0x3b9634d837e9dc7) (w 0x19d46b080131b21 0xf5c1dc83bd0436 0x195c3474d9195a2 0x3b7e0ad8ede9dcf)) (q (w 0xd1c2ce85ff1b25 0x1d8a6c8cd91069a 0x3ba600a88f10c22 0x3b92775c00b0022) (w 0xeac75b4ee58756 0x3bbe72c8d929ddb 0xa02778c2331c4d 0x223a779c21d049e))) (q (q (w 0x206277ac81919be 0x188a77bc10b01fa 0x244344d919b22 0xa1277cc00f0026) (w 0x3bee002803304be 0x8ca77ec14d1065 0x22aa77fc2431df6 0x223a780c81101fe)) (q (w 0x3c0e77b880f01fe 0x3c160dc81bd0ff1 0x3be2783c00f002d 0x243b14ef99256) (w 0x3c2649d800f0026 0xbf26c5c0131b15 0x52c63a4f0b8216 0xc740dd83cc9e1b)))))) (q (q (q (q (q (w 0x3c462e58ce49e1f 0x24bc789c60d1261 0x3c5e3c28c169e2b 0x1572335c4af0cd5) (w 0x15760ce81990102 0x1f126afc4791abd 0xb3415186510e56 0x3c662a68ed48e57)) (q (w 0x1ab42ba864318a5 0x167c2cd868c98a7 0x155446e84de9e37 0xa0278ec9091076) (w 0x2a1a78fc37f0602 0x3c861f783ed07f2 0x27ee1d0852b13f5 0x13ba791c2b50c79))) (q (q (w 0x85458d4f25895e 0x335e66b84fc9637 0x1a0411f801f1585 0x26041e8811f097a) (w 0x1e5c3a986f70eee 0x15d41c5879d0f26 0x111c29c4f279a06 0x52c0ad8d050f1e)) (q (w 0x6ac4b786f08a73 0x14e400f8025023e 0x2b9c25d84bd092e 0x3c9c28d86c7124e) (w 0x246446f886301fe 0x6ec0a9815702b6 0x120c68287748a73 0x6ac25d84bd004a)))) (q (q (q (w 0xf343a5896f0eee 0x14e4296838f199a 0x55c0a981bb1e4e 0x56c43188df1232) (w 0x1bcc08e453981fe 0x3444505874f05b2 0x245c07f85390712 0x38440dd815b1206)) (q (w 0x284418942d98232 0x25bc39d81a701ee 0x34441ae874b0486 0xd5c0dd82c50712) (w 0x48229cc3c90232 0x1d84375841d01ca 0xd9c02f86d90d96 0x25bc39d86f30352))) (q (q (w 0x1d3c291851f0a3a 0x6ec1e68d030e96 0x265a090c0fb01f2 0x1a0c1ae841b046a) (w 0x1474360864305ce 0x1e642ba851b0a3e 0x1b1c3a787511302 0x1e3e1e48675062a)) (q (w 0x1d7431285bf121d 0x1a0c2de823f040e 0x147c28e86c10c86 0x236c18a86c70a36) (w 0x2322dfc85f120e 0x1b3c36986e7051e 0x3e407d80610d96 0x1e0c0d381a91766))))) (q (q (q (q (w 0x15d43ce87930e12 0x21c143408d8376 0xd740d4824301f7 0x1b043e982e70e12) (w 0xf44046851b0b7e 0xe3c1c589150f1e 0x19d418a86c7070e 0x236c0dd81190792)) (q (w 0x69a046c85f120e 0x4844b945bf92de 0x2414481808d079a 0x6ec46d890710be) (w 0xb6429c81191c22 0x219a046c675062a 0x1c3c1f9804508d2 0xe2c07286ed0dca))) (q (q (w 0x7c05e83e5071a 0x164c11f84a30842 0x12ec25e83cd07a2 0x1a0433e811f023a) (w 0x26043798a1b0e96 0x3fc59e870512de 0x384416c8539011a 0x6ec08c8675062a)) (q (w 0x223c7818bf8808b 0x2434306890e811b 0x29ea090c5ff017b 0x88c14342d9845a) (w 0x14e6234875c8447 0x2d62341c52d0eb9 0x14b43b046cf8736 0x14c434146e58a62)))) (q (q (q (w 0x1b9e22486a88d07 0x2ea2387c6270581 0xab41c0478f845e 0x16d47178e6294f7) (w 0xc8418c86da96b3 0x3af612e8ebc9753 0x2eca793c16113d1 0x25c3fa4f298862)) (q (w 0x2dfe21d8b7e9e57 0x2e32796c0951535 0x56c4814f2f810e 0x240c62e883a9e63) (w 0x317628d85210a6a 0x27a2799c0990509 0x3cd628a81671712 0xa1a79bc09b050d))) (q (q (w 0x11ba79cc09b0456 0x1b6c3b7846f851e 0x17c426a87610eb2 0x15d4327864d04de) (w 0x1d343ed8aad0d5e 0x17c61e687510f32 0x148429887e51605 0x2ab43a584d109aa)) (q (w 0x1b2a3b7c3cd199a 0x15b44814b0382ae 0xd9c79ec15b1e77 0x170c3474f3f8e76) (w 0x3d0e52689049e83 0x6aa7a2c4e70d21 0x341408382fd0046 0x25bc504873b06ce))))))) (q (q (q (q (q (q (w 0x2ab426a874b0dca 0x244c5138a0b079a 0x223c42f890711b6 0x3d1e46281c3071e) (w 0x1eb26fcc2251bf1 0x296c31247ad8e1a 0x16847a5c90f1e93 0x3d3e308890a9e9b)) (q (w 0x3cd27a8c4410ec1 0x1484481851b18ba 0x177c79f86c898bb 0x2c5462e4f35871e) (w 0x20ec2b68485188e 0x1abc29085351206 0x2424321863d1e6a 0x1834487838f11ba))) (q (q (w 0x3d1a58ac6111216 0x23141c786ab0bbe 0xf343a687db162a 0x3d0c462838f0386) (w 0x28bc7328dfe98bb 0x24143fa8c470ad6 0x24240d781c3037e 0x3cd62f68bca9ccb)) (q (w 0xe3c79a8b150d55 0x183448786111216 0x1d3462e87db1e86 0x39941c783cd0e96) (w 0x183448786111216 0x3d245134b15918a 0x18444878b1518bb 0x347c5174b158c1a)))) (q (q (q (w 0x20ea79ac56b1a3f 0x243279fc7f51a3e 0x192c23f4b15962a 0x341431686310eea) (w 0x40c08385e702b6 0x1f94767836306ca 0xf343a58a090e76 0x240a325c29d071e)) (q (w 0x2d4c5134f47976e 0x18344878e650c96 0x2444462885f11b6 0x146c5e44f49911e) (w 0x3d247a74f538982 0x2c56455890d162a 0x13fc3ba85250901 0x17c2f486d909fa))) (q (q (w 0x26f41b38103020e 0x25bc39d878312ee 0x31741e6452582b6 0x242c73285250e96) (w 0x236c3068611121e 0x23141c7888f10be 0x241262ec90d0c4e 0x70c0df81b51e7e)) (q (w 0x399646e8909035e 0x317634e8c5d1205 0x39960dd8e651031 0x217c46d864b1219) (w 0x1b1c732888f1222 0x18447a5464b918a 0x289c486860d1e7f 0x192e4558c5d0c96))))) (q (q (q (q (w 0x29b42474b15962a 0x87417f4c5d8c82 0x3d2e7a7890c9e93 0x178e35785e309f9) (w 0x1c0a7a7c6111219 0x26f43a2c6230e8a 0x1846564f55810e 0x25dc4de8103020e)) (q (w 0xd9c66b87430dbe 0x14847aa8285049e 0x183c2b5890f120a 0x56c42f890b0c22) (w 0x3d5620c8bb4995b 0x11a427d86ad093a 0x24143fa85210aea 0xa6c483856b012e))) (q (q (w 0x293c3ed879306ca 0x26f4381896f0e7a 0x240c0ad8627010e 0x11c43218bec893b) (w 0x18925f6c6410c76 0x243c1438f578b5e 0x2fb47acc90d0c1a 0x12747a1815b0a42)) (q (w 0x1b242b68903195a 0x2de224ec88f1156 0x32625f6c5211672 0x134c23487db180e) (w 0x2fb43818e1109ae 0x1fd440c8f0316f2 0x14841ed81dd03b2 0x1844307856b120a)))) (q (q (q (w 0x135e48388db1216 0x15d422084951ea9 0x293c3c98b6109f6 0x27a4381896f016a) (w 0x21c04c809b137a 0x2de6290815b120e 0x3c0c5aa834f1b3d 0x13ec3c5870912ee)) (q (w 0x56c352864108e2 0x24142908b791eb2 0x135c36486270ad6 0x15b436486271206) (w 0xe641cb883b0d92 0x2c54455849d070e 0x3c0c0ec83da893b 0x1f6c5278be0995b))) (q (q (w 0x367e1dd886097c3 0x33fa656ccad12ed 0x6a41b38cff810e 0x3d661a588609eab) (w 0x32541ed83dd0776 0x7844eb4f5b83b2 0x275e0a5883b0a86 0xbf27aec21d0501)) (q (w 0x1cf436e83671de6 0x18927afc7030e0a 0x242c5bc8f4d1d0e 0x2434306890f0c22) (w 0x1abc7a986809d0f 0x16f42e185ed1226 0x3a1c48286250c46 0x236c29287c90fb2)))))) (q (q (q (q (q (w 0x243c308890b10be 0x2412292c90d0c1a 0xf6c41d81e11d0e 0x244a7b0c3870732) (w 0x189440c85c30646 0x3a1c1ee890503ce 0x242c7b08525062a 0x223c3068611121e)) (q (w 0x1b847aa4525921a 0x37446cf4e878e12 0x3d860f083db164e 0x149634e85251205) (w 0x3d963138f638d8e 0x22ac3138f630939 0x17745b1449d962a 0x40c08380610882))) (q (q (w 0x25dc4de8b610d5e 0x1cec36f87890fb2 0x14840ad83650e86 0xf743db89ea9ec7) (w 0x24327b3c3db1eb6 0x14fc63f4f698c1a 0x367a29fc5690802 0x179c1044c7f876e)) (q (w 0x17b473b87b90d56 0x242c5a986231226 0x24343068611121e 0x223c488829d0d4a) (w 0x38645a442099156 0x1b2c7a686d31226 0x17404581530dea 0x3bd404687f50e66)))) (q (q (q (w 0xc540f081dd1d9e 0x184448583d707b6 0x2064781890d0c1a 0xe5c1c9883b1eb6) (w 0x236c10483870732 0x244414e885f120e 0x1274104c8ab111e 0x3d6c40c449d962a)) (q (w 0x367e0db81bd1076 0x3d9c41d81b31e55 0x34ca77ac1af1eb6 0x1fd441d8c7f0486) (w 0x3bd440c81b90362 0x3cae0d783db07ba 0x3caa592cb250c49 0x127658a849d0d4a))) (q (q (w 0x275e0ad89d71205 0x196c58ac3470d21 0x3d363088a5a9e57 0x24127b3c31d05f5) (w 0x3dae0e18e650ad6 0x217c7a3cf631e8d 0xe3c24e8297111e 0x3d0e7a188ab118a)) (q (w 0x3c0c18e8aef1e1d 0x2312577c88f1032 0x192e3258f431ed6 0x1d5a7a1c1070d95) (w 0x128c05b80210832 0x15d4356844b00ae 0x5fc0be81a9034e 0x1bf436f87990fb2))))) (q (q (q (q (w 0x14d41b287430e76 0x3d1a05bc3990296 0x217c6cf888f1eca 0x189c29286c89e8f) (w 0x1d742ee86128a4b 0x16843ed846d1932 0x110420c84d31c22 0x2d0c5f684d70e06)) (q (w 0x236c4818cad0a42 0x20646cf856f120e 0x1fd226bcf5b1e06 0x14942b684d7185a) (w 0x20ec7a38387072e 0x241c42f8d9f016e 0x127414b862711b6 0x367c104864b1156))) (q (q (w 0x1f740d342098c96 0xf6c1c384d793ae 0x22ac7ad81e11e06 0x2414325849d052e) (w 0x1edc1e345258412 0x21c0f383db05ba 0x1a9426b81a91e06 0x1b7c10489050c96)) (q (w 0xe640a583650e86 0xa5c45585251076 0x3c0c17d44d7893a 0x2062292c88f1eb6) (w 0x149441d81b11dea 0x275c1b2873f0dba 0xf6c1ee8387062a 0x82448284d7035e)))) (q (q (q (w 0x127414b88ab0d4a 0xb6c1eb42098c96 0x218226bc2dd093b 0x3d52292c3c10786) (w 0x3bfa309c96f0e76 0x2f2325ce4d0b16 0x89448549d79b6a 0x2fb64868e4d0c22)) (q (w 0x116c2dd4cad8c46 0x32b405e4ef5850e 0x275c7a3c8611dff 0x192c21686249eab) (w 0x307c2ad8609152a 0x3c436086bf05de 0x14944eb88610cbe 0x1a5c46e89091dfe))) (q (q (w 0x188a325c209122a 0x137c2c24f638d76 0x3db60198d389ecb 0x3b9c52485c30b19) (w 0x1d2a7b7c315144e 0x24547b783cd0c26 0x20ec0a5838d0412 0x192c05e88c51156)) (q (w 0x245477f85248c97 0x134c5da4f6f8412 0x13ec17d85750536 0x110452786dd0f26) (w 0x2d0c381870512de 0x240c209815b12ee 0x1b0428d854d183e 0x3bfc4eb88610cbe)))))))) (q (q (q (q (q (q (q (w 0x22ac46e8909120e 0x24147b786970c4e 0xc747818209122a 0xa6e44788c51032) (w 0x3dbc360865f1ea9 0x245434b829b0aae 0x3c3a14dc2090c96 0x52c63a896f0e96)) (q (w 0x206414d883b071a 0x231444788ab0c96 0x134e1128f4a8537 0x192e2fe8e91080d) (w 0x1fd40eb804d0161 0x155c0ed85809eab 0x149467088609edf 0x3845da45258d2e))) (q (q (w 0x5f406f8cf1088a 0x37e37d8a4f02fe 0x240a070c5e70c59 0x19525dac15b1982) (w 0x2ed430946558932 0x18347a64613922a 0x2182670c68f121a 0x243c3328db5195a)) (q (w 0xc545138ce10c3a 0x184c3a583cd079e 0x231410489151156 0xc5407882ee8c27) (w 0x8742698d6310c2 0x22ac36281211c9a 0x26f467f8368995b 0x240c36f873d02b6)))) (q (q (q (w 0x32b434c87330e5e 0x32b6455829d0d82 0x18442038c471215 0x17f4430890d0cd2) (w 0x2fb646e890917da 0x82448a8121017a 0x2ace3068ab299c3 0x24546568ce1121a)) (q (w 0xe1c44789110412 0x243a656c29b0c26 0x1a4462c85fd0c3a 0x245446e89090d7a) (w 0x9dc3614ce18412 0x3384332886104e6 0x245414384d3050a 0x1ac47a04ce18412))) (q (q (w 0x1844487890b1796 0x2182358c90d0c1a 0x1ac46704cf18bfe 0x6a418a8a27010e) (w 0x82448a83cd079e 0x1d0c36f873b0e96 0x223c488829d06ca 0x231441d838d0296)) (q (w 0x1ac614d8cad1156 0x1492656cef306c5 0x38a2670c9d71dfe 0x6740d086c503ae) (w 0x354065821505c2 0xb0e16182bd001a 0x6840eb827d1c51 0x3406a80cb033a))))) (q (q (q (q (w 0x1b0c31986351a9e 0x20ec16186970d82 0x1ac43098387071a 0x231410489151156) (w 0xa7414d89108587 0xa6e44788ab052e 0xe3441d8ce11229 0xa6c16188c515de)) (q (w 0x1822309c8ab0412 0x51428b844f17da 0x240c34c8121011a 0x245439986df12ee) (w 0x190c31784710412 0x3c0c767872f0f76 0x144a090c8ab111e 0x48436145178ad2))) (q (q (w 0x25dc48186990d82 0x244476787330dbe 0xc7457783870c26 0x22ac16188191e06) (w 0x23141048915111e 0x11043ab41218536 0x41c03082c3892a 0x2ecc27d85750206)) (q (w 0x1e243cc8977137a 0x56c1b287430dbe 0x155c4818413120a 0x241c46d854d183e) (w 0x146c46e885f1212 0x18d60a58abc8c27 0x40c08380570d95 0x1b4c0a58b170352)))) (q (q (q (w 0x1bf436f817f04da 0xc6c18b83650e86 0x241c46d83cf079a 0x146c462888f10be) (w 0x184c41d86350296 0x17c1614057911e 0x13ec2ba8103020e 0x69c0d483691766)) (q (w 0x25bc39d87830f32 0xb0e0ad874b0ea2 0x1841b489f71765 0x40c08386cb00be) (w 0x184e0ad81a70352 0x13ec2ba847709b5 0x1c0c4b78a4f0f26 0x1d6c51b89110c26))) (q (q (w 0xc6c27486d3040e 0x236c18a8a27063e 0x464447885f120e 0x11de462815b0826) (w 0x21c369828f1ea9 0x241c46d81a90c26 0x11ba26dc15b10be 0x1c44103828d0eda)) (q (w 0x1254220875d0ec2 0x1e4c5d984fb0aea 0x136c381896f149e 0x56c161847707a2) (w 0x155c4818413120a 0xe2441d854d183e 0x236c02b838b071a 0x237442f8909120e)))))) (q (q (q (q (q (w 0x15e28d88c5111e 0x15d41c58495017d 0xf4422084fb05ee 0x1b743c98f0f1a22) (w 0x1c144b782c3149e 0x56c4bb8b430e06 0x155c4818413120a 0x241c46d854d183e)) (q (w 0x146c46e885f1212 0x1f7478640bf863a 0x2fc41d838d0296 0x48402b88191e06) (w 0x245444788ab0536 0x23147b588c50412 0x2fe42d891080af 0x1b02090ccad1ac5))) (q (q (w 0x2fa146c6970cae 0x1cec57a429b95ea 0x1ad434642c38e96 0xf640f3881885ef) (w 0x2e42237c3150646 0x3cc40464477868a 0x149436089110d32 0x136e18a821105ce)) (q (w 0xd6c26d8de910c1 0x22ac1df8f5b07ae 0x24146cf8209122a 0x1a5c48844db80ae) (w 0xd14173808d0d82 0x14961dc83d7062a 0x134e2698d3315d5 0xef47a34613920a)))) (q (q (q (w 0x136c41d814b0a4a 0x245402b89051b3e 0x33c231ac8ab0412 0x36d448746b19bd2) (w 0x24346f488610c1a 0x52c292863507ae 0x22ac6cf84db1076 0x241402b8209122a)) (q (w 0x18d66f4835889b7 0x87435acde70501 0x31d438286dd05fa 0x20ec78188ab0296) (w 0x274c40c8323077e 0x24541dc83bd10c2 0x244c02b84db0412 0x234488475b911e))) (q (q (w 0x245429286348edb 0x79c0d783d70412 0xf6c0f0883b0296 0x22ac26d80570eb6) (w 0x188c309890e89b7 0xee41de86bb10c2 0x15c26d8209122a 0x3c346ad89028a4b)) (q (w 0x15d43ce870912ee 0x223c40c8f031c32 0x2ac2309c9050a36 0x78c43087f51b6a) (w 0xf5c30983450696 0x22ac6cf852507b6 0x136c02b8209122a 0x23406f4525920a))))) (q (q (q (q (w 0x3c0c0d887031686 0x146c447890718ea 0x274c40c83231032 0xe1c1dc83bd10c2) (w 0x20ec4898057111e 0x242446e8a010826 0x22ac2a08b311206 0x82448a85250aae)) (q (w 0x23405f40df89b6 0xf6c23781af03ce 0x155c2a08b3101be 0x223c45584db0a4a) (w 0x244c02b8209122a 0x11be10e8e4c81bf 0x3c0c1918f5f1e19 0x218441d89d31032))) (q (q (w 0xe1c1dc83bd077e 0x15e459883db111e 0x136c29285690aae 0x2454455891301be) (w 0x243a06fc0570412 0x21844828d9109a6 0x245406f83b9077a 0x232269c0570412)) (q (w 0xc541a78911176a 0x367c26983d7051a 0x245406f89051156 0x22aa26dc0570412) (w 0x24541c3888f0536 0x1b7c786429b8412 0x52c447829b0e86 0x274c40c8f611076)))) (q (q (q (w 0xee41de886109b6 0x22ac104891501be 0x1cf457a429b80ae 0x3c3451b87031222) (w 0xd3440c829b0af6 0xef443089d31ba2 0x52c44783870772 0x37c26d8f611076)) (q (w 0x22ac02b8209122a 0x6bc18a876c8537 0xf6c1eb828d1c6a 0x3d8441d814b0536) (w 0x82448a80df09b6 0x2baa14dc0571156 0x273468544db83ba 0x23448886970cae))) (q (q (w 0x136c41d81ed0296 0xc541a3834f10c2 0x134c1ed83d71d4e 0x243c45589051b3e) (w 0x245402b80df1b22 0x174c34a44d38412 0xef435c8861069a 0x237450084e30772)) (q (w 0x199458a44db9212 0x242446e8a0109c6 0x2342bc80be8a4b 0x2184710831507b6) (w 0x38d440c81b10a4a 0x20ec59884db1d4e 0x22ac26985570a82 0x37c02b8209122a))))))) (q (q (q (q (q (q (w 0x114420340578536 0x2b12046c623152a 0x54c58140bf9302 0x8260818f4281bf) (w 0x1ab214dc34707b1 0x13742c144d38a42 0x14962c084db8aaa 0x18c22bcc71303f5)) (q (w 0x1f140fd862d0caa 0x15ee36986db0e26 0x1b0215dc0d90575 0x12b404645d38cba) (w 0x17c42f18ad8811b 0x240c306852102b6 0x236c364869d121a 0x1d2c3c1885f120e))) (q (q (w 0x70c1e6874d0fb6 0x17c648288ab071e 0x184e290815b17c1 0x18d636388ab1e76) (w 0x18d414b8f3d06c9 0x17c43a5873b0e9a 0x24141c781c3079a 0x17c648a89131156)) (q (w 0x1e842ed85a303f5 0x260434186ab0cf6 0x1d343a784d50fb6 0xf345568ccd0ede) (w 0x24141c789110386 0x39dc46d89071156 0x7ee48989150be2 0x2de42d1c22d050d)))) (q (q (q (w 0x1a7430889031216 0x189c45586c9121a 0x176e48280570386 0x243430885a31215) (w 0x189c455890316f2 0x15b402b89050386 0x1f8a2edc9150bb6 0x14840ad8add1d0e)) (q (w 0x1f1a2f8c1c3071e 0x43c6a6858f1872 0x3d2c1168d550616 0x3cea31ac05711ba) (w 0x22ac48286350be2 0x20642ed89131222 0x244c0fd8315065a 0x284430941fb922a))) (q (q (w 0x178c1b345db82b6 0x18943008c548bc7 0x30c64645f18c46 0x2432309c36706c6) (w 0x7ee30a81fb1e7e 0x2f231ac07f015d 0x389c6ef40bd83f6 0x7ee1168d550616)) (q (w 0x379205ec0bd1189 0x218232acc1b05c2 0x11440c83351b6a 0x1a5c3648de90ada) (w 0x11648980571156 0x1f4c341ccb3050d 0xc4c70c80f70d02 0x36d443082db066a))))) (q (q (q (q (w 0x242c11689db0b7a 0x24342c78de90c22 0x244c02b8315008a 0x18440fd890a808b) (w 0x23740228695921a 0xb8c35f404580ae 0x1ac431146b985ce 0x1aee7138de08d63)) (q (w 0x11448747138442 0x1ac2022c0bd118a 0x1a52358c057066e 0x243c358805711ba) (w 0x1167b480bd008a 0x3b9c1468429183d 0x9245d340bd946e 0x1ac60eb8dcc8d2b))) (q (q (w 0x24123adc43108bd 0x2314022876d8386 0xb74171830a808b 0x29f43e38b0e8edf) (w 0x18344878c470ad6 0x243402b822d008a 0x11648686111216 0xb023d0c31503f5)) (q (w 0x7942c047c58442 0x27de19a8e428fbb 0xf6a508c07f0345 0x15c022833918fe) (w 0x254255ec04507ba 0xf32562c9bb1516 0xc7c4184aeb863e 0x1cb623c872c95df)))) (q (q (q (w 0x2492394c7290549 0x19f2581c96d0a42 0x2c3e3e483cd0d4e 0x249258ac61112ad) (w 0x148459c4b318ada 0x18be23c862e96f3 0x1d8c5c8c6110f65 0x2c11586ba974f)) (q (w 0x2fb612e8c40976b 0x1a9c2ba4c418d8e 0x31fe5118f0a98ab 0x2400781fd0625) (w 0x323674c821b0026 0x342a656c09b0511 0x18344234cb384ae 0x15b44934ce1908a))) (q (q (w 0x1b4437c815e99e3 0x210c307884682bf 0x9ec13b83828da3 0x33fe308895e8df3) (w 0x25c40d44d5b92ae 0x1c0c3ed8c529b3f 0x12fa629c96f0f26 0x395a6e6c3e107ca)) (q (w 0x30c3944ddf810e 0x26c6eb40c383f2 0x375e23586e48e53 0xf42373c6e70ec1) (w 0x379e18d8de1851e 0x2da60858b691731 0x1b363a5810b0d99 0x20c21d1c7470745)))))) (q (q (q (q (q (w 0x18344b047478216 0x38d63bb8d7c9c53 0x234a721c27b1795 0x1b747a44e878c1a) (w 0x3bfe306892e9de7 0x1c12798cb531261 0x18344904f3d9de6 0x3d0e0438c8a9e7f)) (q (w 0x1427a3c4c90ae9 0x53459d4f49885a 0x29063638a409677 0x2b127a6c5cb0b71) (w 0x10a42764f558b6a 0x3d7e348868f095a 0xa127b0c5210ef5 0x2042034f6b84ae))) (q (q (w 0x2b5c5c3880e9ee3 0x2b5c5858812970f 0x2636290898c95af 0x2c2e10d800f1db9) (w 0x3b762cf859d1d6d 0x3dce33283490d21 0x2ce27bac65717b9 0x5c27bbc9c70a46)) (q (w 0x24827bcc013001e 0x17f43614f7b8c46 0x3be27becc1f080e 0x33227bfc3b3075e) (w 0xcd46464f818812 0x2cea7c1c30d067e 0x251c6c54b3b8a46 0x201418f87ec9b17)))) (q (q (q (w 0x3e1e0fe830a9f0b 0x285a7c4c009001e 0x1b1c20184050abe 0x201c29087f68807) (w 0x157e2e18930880b 0x259a37cc6c70df1 0x5c27c5c8470742 0x5344904f8d80da)) (q (w 0xeb46124f8f908e 0x2c2c1c24c258d8e 0x3de41c24f91822a 0x1d827c9c6c71616) (w 0x3e0a297c5330a5e 0xc7c61b45339d32 0xf0c7474c378992 0x3e0e11482c09d1f))) (q (q (w 0x3e562cb85930cf1 0x1a4a5cbc521172d 0x42c4484f978b86 0xfa42d94f999206) (w 0x28347854f9b87de 0x2e565ca877e941b 0xe0a7cecc250d21 0x1b1c635425b84b6)) (q (w 0x3c9e0b28f2698d7 0x24603e80910155 0x3e7e002800702e1 0x96a7c9c1151f25) (w 0x1b9212dc6c70762 0x4bc0594fa18d9e 0x240098f069f47 0x3e9617081149e0f))))) (q (q (q (q (w 0x66a7d3c15b110d 0x173c349419b8102 0x26e606a89b89f53 0xf0c363855b0c05) (w 0x3e2608a8f888c07 0x3eae07883c10339 0x2a7a7c3c2011f0d 0x5844344fad9302)) (q (w 0x43462e4faf82ca 0x188a7d8c6c7061a 0x1b1c6324fb384fa 0x3ea61a88fa89f6b) (w 0x3ede1a4865b0d21 0x3ee618f84c90d01 0x12d625684b50275 0x1d8e00880150ec5))) (q (q (w 0x212a7ddc3ad10c1 0xc7c7364aef95de 0x4c3c84fbd88b2 0x18c27dfc00f0012) (w 0x265a7e0c29d08f2 0x265e43b894111e6 0x3f0e4b08521123d 0x2f2a7e2c65b1e81)) (q (w 0x1cdc1984fc78bfa 0x3f2632d868e8e6f 0x1d5a6d7c21d1b5d 0x6dc41a4fcb88ea) (w 0x3f3e13d86209f9b 0x10d60ac843509fd 0x21627e8c2b70401 0x6dc4194fd382ca)))) (q (q (q (w 0x3f5e1de8e929fab 0xe041c283a71615 0x52c0d44fd98d8e 0x256c6c8895e9fb7) (w 0x7043f44fdd92c2 0xee47364fdf836e 0xee46e54fe1877a 0xdc09d4fe3842a)) (q (w 0x3f9e0f183da9fcb 0x18ea7f4c11518b9 0x3fae36382dd05d6 0x31127f6c9bd117d) (w 0xee46224fef874a 0x86c0098f88988b 0x3fc60db8b169f13 0x7f27f9c1b3107d))) (q (q (w 0xc341858bcd021a 0x3dde0db8f76979b 0x1b1c10a865f1b95 0xe0452081709feb) (w 0x3fe67af86c09fef 0x6f44094ffb8cca 0x3a547f44ffd8386 0x244324fe98026)) (q (w 0xb027ffc013001e 0xb0611485cb1dce 0x40060de81b71011 0x22f27dfc9431f7d) (w 0x3ffa801c92502b6 0xcdc66d491b9236 0x3b965858ee499b7 0x3ffe40c81d10fe9)))))))))) (q (q (q (q (q (q (w 0x25b2317c6430c5d 0x2452802c82d09b2 0x3742803c82d0996 0x6f43f3500983ba) (w 0x132c411500b8382 0x403e6b08114a01b 0xf72808c3b71b15 0x26cc25e501383ba)) (q (w 0xeec1db891aa02b 0x2a6e0188a9aa02f 0x1e4a80cc1151491 0x3f5a648c79d1922) (w 0x28744bb4fd7842a 0x77455e501b998e 0x3fb67f68926957b 0x2f4a80ec5b10c49))) (q (q (w 0x18344af501f83ba 0x25b405b884aa043 0x22f447d887f1292 0x40963068964a047) (w 0x8447c1502792be 0x40a671686c89f07 0xce41eb82110452 0x86c0048e9aa057)) (q (w 0x195c60d4e9b801e 0x36f66de88aca05b 0x188c817c44f1665 0x1fec64a8f06a063) (w 0x22b2783c1c11fbe 0x3b84819c833029a 0x4345a050358352 0x212c0db90229683)))) (q (q (q (w 0x2c5c4bb883ca06f 0x40ee0b0880ca073 0x40f61f5843b1f0d 0x40fe41384cb121d) (w 0x22aa820ce1d1219 0x20ea821c8110996 0x13b2822c8090996 0x3f3c1ed50478b92)) (q (w 0x39fe1258e7e9f9f 0x3c8a741c27d1d05 0x59412d4f238d3e 0x2af655e804484b7) (w 0x31e25b2c69f16c9 0x15ac5a34c798d3e 0x3f5e6c88fd6968f 0x36a2473c3f711cd))) (q (q (w 0x8447664da98d42 0x3a3634f8e8c9d9b 0x2bfa749c2151d25 0x16546034aff8d36) (w 0x1eb62ca87ac980f 0x347a79ac1d71e69 0xd041604d1f83ae 0x320e5808c828583)) (q (w 0x136a05bc1b7016d 0x85c2f844db8ad6 0x37965488de48be3 0x194a32aca910ca9) (w 0x3646fd46539f2a 0xb0610882c09bf7 0x2cea046ce590119 0x73c38a4b3b836e))))) (q (q (q (q (w 0x1e7c67789fc839f 0x1c563c0879b002e 0x236a677c46d002d 0x41261f088f71992) (w 0x25944878e9f1641 0x183c490504b904e 0x9dc585504d923a 0x3b9608a8ee4a09f)) (q (w 0x24b2828c5ef125d 0x1eec2f050538c1e 0x5a45e345e1949e 0x415e07f8b16a0ab) (w 0x18e282cc3990f9d 0x2f14277505b87da 0xacc7564bc58b06 0x1fdc0dc881a9d5b))) (q (q (w 0x417e0dc87e8a0bb 0x39b2830c1b1108d 0x362a831c3a7074a 0x417a832c3a7074a) (w 0x2f125aecb5d0362 0x2b0656085831996 0x2092665cdcd11b5 0x40a282fc90d099e)) (q (w 0xce41eb82110442 0x1e7c2648714a053 0x255a38ac86913d2 0xacc10050678c1e) (w 0x414e8298930a0d3 0x40a42c78e971589 0x22ac26488aea053 0x41b63848ee0a0d7)))) (q (q (q (w 0x208a150c0030541 0x442837c90b099e 0x1dbc716507181a2 0x211a839c22d0d92) (w 0x7ea82bc82720ae 0x364a83ac22d14f2 0xf5c1998e591966 0x41de8148af903da)) (q (w 0x205a83cc33b07ad 0x27cc79388f919a2 0x21c756837d17fe 0xa1483b822b0602) (w 0x39646c982770502 0xd7c1eb83330c46 0x41e470c8af9035e 0x18444ac49f3a052))) (q (q (w 0x25c0f64ead92c2 0x20546828dd6a0ef 0x20743f3881f1016 0x1aa478080ff0212) (w 0x1c243ed81ab0352 0x202e33e87d30f96 0x25564ae861112a9 0x3ab47a586451015)) (q (w 0x41dc0ee8d5b12aa 0x17b413b8285010e 0xccc3118e591b26 0x6bc4f983d7062a) (w 0x40a483c8e1915f2 0x39646d08d9283bb 0x8b419982811017 0x40a457c81dd07ae)))))) (q (q (q (w 0x38ec5ea8eac83bb 0x3dc08880d30356 0xdc431183090bda 0xa04043809306d6) (w 0x3a241108a8d1c5a 0x40a40d78e5903da 0xe941d483d3070e 0x43438a49f383ba)) (q (w 0x389c1b583091bba 0x396474482210502 0xea41e9838703c6 0x1b241168e2c8e2b) (w 0x40a41d2871513e6 0x188a38ac1dd07a6 0x188c13d89f39caa 0xf4c38a8a8d95b6))) (w 0x5ead02903ba 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,103375185313602399407587400),(31,3122240455364105195389349438561857214248787978),(34,12886425686),(43,12483739734),(50,156547503123621811077211596800598703620128),(56,14564114486),(58,14899437707),(70,132505983983810),(72,720662261773983880),(91,309515236545801054768156917789),(94,626472924476817976968210743453),(95,1896143544348737592),(97,282270278373146871828672757766),(111,14351864159359312551942),(112,13651113095330942828587),(125,1359887),(137,12215058583),(138,1026919683100868776),(144,777520040665260331767880409138),(163,15089733908563463725062),(164,6899906541816393212058),(167,136905372827849),(175,1825580289944514897476308764278790),(183,107214867234971),(185,119859250954395),(186,64080595611984007657504902),(205,66498483964537087903039633),(226,873791246241448070),(229,11806208973588706598929),(231,4612122915974116999197),(238,5111781311527983723386377004834977),(253,127006613635255),(254,873790146729820294),(255,873792345753075846),(256,873796743799586950),(257,124804368777350),(259,14905419600110310195234),(260,14351864157160289263626),(261,873793445264703622),(262,873797843311214726),(269,107214464712872),(271,1324114368224616454),(273,11342561415),(280,127558852468871),(281,1035927981128999046),(288,931039717331005828323848421448),(294,8486398591398652985478),(298,1342130966025822218),(301,1004405532851937419),(303,102266125508746),(326,1139547611231649980),(333,1121502422705283232),(336,1338782651207984607975840436797446),(337,11289920813158069854226),(338,11289920815357093109778),(340,828762948898177171),(349,950361788171845811),(350,1089973376620331187),(351,1089971177462849682),(352,9335174024610325127337),(353,11843327642267988451354),(361,14020088496554242416693),(364,130307631538349),(379,9335174027911947329752),(427,1116998273120780440),(429,1116994424628682904),(465,2515266397298923014271456770277404),(504,277328793864097631546246447120),(505,14794739153262386675778),(511,9298280542513911234761),(513,9335083948771970334876),(514,9298140877039728304144),(517,1468229558448218118),(520,1035949973643526338),(538,1558304301049856011),(539,1486246156249423882),(542,119860459298954),(556,819754099772031030),(567,15906324519),(571,1013416031648391321),(575,12470404365078758055954),(576,12470512451469814947858),(577,12470512453668838203410),(582,133055538430163),(583,119860996235410),(584,133055135768722),(585,133055538421906),(590,106115490029747),(591,25942769225122153478127861994331950864809295323162),(602,8154420235271450837128),(617,14020088509750865256508),(619,12953493683),(621,75264044999739702894657693),(622,9187505493132019597506),(623,8412728726838417309849),(633,3247018808625516978190),(646,130305886830734),(647,9224371956933029609619),(651,9224385467731911786650),(658,75264044999740252650471581),(663,123314123386407213708361757),(665,68915671624570731414888598),(668,122407429021691294025007121),(670,8412728729038447247554),(671,1126032962850873549),(680,8412728729037172129949),(686,41875225666782005104206695762565955729),(687,9187528014429160341600),(688,1135030266232520860),(689,1094477526070509718),(700,213862125977699),(701,4125806661722910743014263376384913609589063714),(709,1085494518286459016),(710,1884387),(711,1982691),(721,15503646862),(726,9335178535359059763379),(735,227051298832406),(736,13282160193960348811304),(745,9335178534809304211644),(746,1080992019110232232),(747,1117020816129196200),(748,1117024664621220008),(749,8458542306634247192136072540160059),(752,1032479775976032704315389599826),(753,63145348290970494991996903881989120026),(760,1121528812595069101),(762,2535581007851665260734022372622370),(763,106115422855328),(765,13429734148749316948012),(769,1139533315029967005),(770,138554573168844),(771,138554573168812),(772,131957301805228),(773,138554371711148),(777,52174511276858908223245567086349860904),(791,13651694059681800183858),(794,779210707002597518),(805,76473450488747293545087145),(808,13724918087124272185396),(809,62476231120297846563851675032787419202),(810,623997044361407791257462661287),(821,1135043461982863577),(822,1135043461982863540),(823,1117027414004367540),(824,1135041812513849524),(825,1135043461982617780),(833,238055407747094),(842,1040455771153162409),(856,761194658957238414),(858,12483657894),(860,1139548160517415093),(861,106664977424550),(869,14351864145614343323654),(870,1445703312900284466),(871,123617277192009961460531234),(872,131956831649820),(873,14315123789751604543522),(874,2312442300355490579888528234397714),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,3449143),(879,3514655),(880,3547451),(881,122056999026823),(882,123315045737123898500644930),(883,8276163990502950379972210094309442),(884,19948530483311984024567814),(887,3318037),(889,3449113),(890,3514649),(891,3547417),(892,1067475719784079514),(893,3416349),(894,3514653),(895,3547421),(896,127558852821161),(899,9150593972441799458873),(900,3547423),(901,32040223946946570214768650),(902,14647165183078376472610),(903,6863017558368784269427),(904,14499591248083033849922),(905,106664977424553),(906,5111781311527983723386376937726113),(907,3186983),(908,3285287),(910,262473513392650549699564290058),(911,3350827),(912,14698463371),(914,3186995),(916,1892487),(917,36272091640008663909163026),(918,111830250545370408986271794),(920,2066283061724913516558),(922,3547447),(923,2434136759790973803798492227059736),(925,3383611),(926,3416379),(928,8191345260711358758966),(930,1292665592595841084),(931,819740899927097367),(932,80273610948675),(937,3547457),(938,3187015),(939,2028448957264014187361744988487686),(940,14647165200672710262850),(941,13288718411),(942,14942313105852063088706),(943,80273610948709),(944,15052993570294320398402),(945,126456924520550),(948,12618009843415447429145),(949,2711851),(950,123151074205729),(951,103916131229862),(952,3187027),(955,3383639),(957,284755528881373903497283764246),(958,3514711),(960,1089951383434608754),(961,3383643),(962,2842911),(964,3514715),(967,15503999111),(968,1080944184179867760),(972,3514721),(973,702641815480746012),(975,1116972981198831736),(976,127006613626937),(978,2271889873848535090615370251567138),(980,3416427),(981,6490985149463174725240367836741664),(982,277331515939561726010775109666),(985,80273610948714),(986,136355079839911),(987,12684992654),(988,37783212025555599678210098),(989,3416435),(990,3449203),(994,8929061902373466046633),(995,122059213955211),(998,1896081971361808440),(999,3210003717241516040217),(1002,436896997308579865),(1003,123708817064096),(1005,3416445),(1006,1013431976714248337),(1010,3383667),(1013,9298276038363789746376),(1029,132503232143528),(1030,684627416971264024),(1040,810742502202212376),(1047,9298276038363789754568),(1052,11585118278274758623261),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1069,16980533470),(1070,1099011912359174291),(1072,98967590600790),(1074,981864992377716826),(1076,1008886590141939808),(1077,10551947485560669732889),(1078,1126021967399051459),(1080,1013431975707672733),(1082,11806208973589243494429),(1084,16175046861),(1086,3394610782210772647950),(1088,4464634531228745654297),(1090,1135006073687965820),(1113,837768498281513018),(1139,15436832973),(1140,1896081970556502072),(1165,981883686357368922),(1191,76171477310752275358351477),(1194,16242229362),(1207,3383583),(1208,2629919),(1209,176473763954710),(1210,122059348074635),(1211,1288079525166710806),(1212,708176663915671775896394014742),(1213,14899822737),(1214,1292568830941724704),(1215,1126002723125698587),(1216,3449209),(1217,36573843362462369216593952),(1218,1445722008624889912),(1219,1008908577555570715),(1220,207260089499662),(1221,188568391827470),(1222,309521583664748077786442694688),(1223,1035947773545725979),(1224,2892063),(1225,3088695),(1226,12550717579),(1227,594245071879327059109264850984),(1228,14899822663),(1229,100615380738099),(1230,74962256293719262832951494),(1231,79172421369953),(1232,309521584070549424160954171448),(1233,29319845736440270149648410),(1234,1116971880479072353),(1235,1117024664016781432),(1236,101167351931015),(1237,8855419025868775497821),(1238,10551947485560669921312),(1239,86441775180671684853588023),(1240,8855139778499468304443),(1241,14899331143),(1242,792347517355601883927392223264),(1243,14898749455),(1244,828762947153240211),(1245,16108011627),(1246,1288079525166710798),(1247,10551974509357860085774),(1248,123158188392481),(1249,8965991420966902775942),(1250,282280554095039643588122443794),(1251,10551947485560401297437),(1252,1135043461982617785),(1253,1288082823433101326),(1254,1139548161054187691),(1255,2629947),(1256,1445688469694595114),(1257,123708011520153),(1258,8154325639884241059904),(1259,16979959894),(1260,12876277769596593307714),(1261,127558852821175),(1262,68311392898444387619962934),(1263,9335178538109382574258),(1264,2398346971950310670350),(1265,7121285487298574753916),(1266,309521584070576447957808676896),(1267,1139513522008596634),(1268,80273610948694),(1269,9298010295746184970396),(1270,2892097),(1271,309517654212968340240143351840),(1272,309521584070549411513952895005),(1273,9298276038363789492392),(1274,35063091961364546388115530),(1275,65288746582760457151651976),(1276,2580767),(1277,4612208486017445404701),(1278,1134987379708313724),(1279,9335079445720152146073),(1280,9335079445721964413122),(1281,139101174341792),(1282,15503646890),(1283,139103322202272),(1284,3383607),(1285,36574286084320138514333728),(1286,1445703312900284454),(1287,19647073926779507122053142),(1288,66497856833787026402869393),(1289,2810167),(1290,1292563883072208918),(1291,139105000005852),(1292,1139534415682822304),(1293,3449175),(1294,2810143),(1295,1292581477405999126),(1296,3088727),(1297,2547999),(1298,1292563332980850710),(1299,1116998272918667321),(1300,127005875388566),(1301,9335079443522806939842),(1302,1117015865104736310),(1303,15101264032),(1304,14315123807345938333762),(1305,619028659481759493526752960646),(1306,139105000005820),(1307,1139547611231617208),(1308,16980361403),(1309,106115422945453),(1310,1126033512875180210),(1311,9335178507319298637978),(1312,1004406083547447435),(1313,29319845722916825407553568),(1314,8264983612170240573536),(1315,18136064262251954405949466),(1316,1139547611231699122),(1317,16980361435),(1318,2048225),(1319,3416411),(1320,2842967),(1321,1544785255830536218),(1322,9298280537558256320614),(1323,12765664863547799822362),(1324,1139547611231748312),(1325,1121524407836917846),(1326,16980517069),(1327,132506654916777),(1328,123708011634841),(1329,126457260597382),(1330,1126033512673812693),(1331,119861331779735),(1332,127005874790471),(1333,127005875323022),(1334,1126033512673747122),(1335,8486484121853924925523),(1336,1134992872366907451),(1337,8486340029205837258813),(1338,8929061886975671803965),(1339,9261130318940826394688),(1340,15503745190),(1341,9224218816401206624403),(1342,16174653606),(1343,2398328957551801188366),(1344,121508115734677),(1345,116560246309013),(1346,1008926173768187931),(1347,76171551124784806201295058),(1348,1532043),(1349,1966183),(1350,5111781311225973498805015874568348),(1351,1035930179346415643),(1352,16711983288),(1353,842274297670213779),(1354,16175014089),(1355,1135030266030686301),(1356,1139544861244612796),(1357,127008492413063),(1358,1974377),(1359,1693485959163347000),(1360,3039547),(1361,15201202550773159305241),(1362,16174751913),(1363,1080983767000817754),(1364,1818819),(1365,1715907196183052320),(1366,37783211921949166198521888),(1367,3039543),(1368,131947905597457),(1369,15838568534),(1370,138554371571884),(1371,14899404935),(1372,1126002723596443802),(1373,37783396497499936803749944),(1374,102265118662742),(1375,19647258443769736931311642),(1376,9150598492536517689496),(1377,2028404384168011861222355525255174),(1378,1966310),(1379,13872496542212319518776),(1380,13872496542762679066649),(1381,455616342022563348727372857480),(1382,977373487780929670),(1383,1116998267818156087),(1384,16712081577),(1385,4464580488031405129753),(1386,14899560583),(1387,1116998270905163831),(1388,37781330205425513064038426),(1389,9298028310144627318940),(1390,14020088512500852293692),(1391,3121467),(1392,11806461178466844147744),(1393,1589837195895308344),(1394,9529810983),(1395,6957492967278382196123699555794976),(1396,1116999922856960055),(1397,11806461178467179749408),(1398,1117027414004408500),(1399,9150404801458388541468),(1400,19647258430258388293386262),(1401,1139548157295632477),(1402,11585073225236054728730),(1403,134706416476306),(1404,106115490046121),(1405,127008492822670),(1406,132506990731465),(1407,76473708765686720051503284),(1408,1126021967331745946),(1409,9298276025712023183453),(1410,1693481561116835896),(1411,9335178535359059861691),(1412,1396207697464320022),(1413,1026919682631098536),(1414,132506655146185),(1415,8357145076113027251948350610014240),(1416,7084252354570109820987),(1417,8412710712439907877058),(1418,136354877866091),(1419,1288061931168702486),(1420,1974381),(1421,1116998273120706712),(1422,1288079527045734425),(1423,14899962043),(1424,13872496542762007986201),(1425,113643639274792352479641625),(1426,74962293016046981958860952),(1427,12953493664),(1428,9224466514380846350490),(1429,9224241334398806737050),(1430,1139540462862303419),(1431,1950091627960090650),(1432,136354408104026),(1433,122060422086854),(1434,100616656593031),(1435,136905573990569),(1436,1292586425544015904),(1437,436899197539819542),(1438,1288077324331466777),(1439,1094498968359362743),(1440,828762948898070675),(1441,3394610777814538125334),(1442,37781330205426611501801486),(1443,123709823656081),(1444,693282995252667918627511648273),(1445,1292566082363932698),(1446,5132068675008003042503825859084482),(1447,11806479192865420607517),(1448,15101149382),(1449,16712081639),(1450,869298094524833945),(1451,13873036977466138697753),(1452,9150666051479267491982),(1453,16309272763),(1454,85772108693537),(1455,1139547611231781084),(1456,12765709902292852490266),(1457,32039338462675541940060166),(1458,1099011914909311159),(1459,1396214294534086678),(1460,3209985700644520198170),(1461,2066283061724913549334),(1462,3247018815222586720270),(1463,14020088509751536091179),(1464,3247018808625516986390),(1465,3247018808627060539418),(1466,1085494518957400233),(1467,12987052816778924392473),(1468,10588994101595125514272),(1469,869297544769020057),(1470,1139516820946133145),(1471,122060488712331),(1472,157239759601686),(1473,9335079445720152416409),(1474,1013431976445812881),(1475,1116992773347090489),(1476,14899822727),(1477,1121530462130856089),(1478,14899331147),(1479,128106058031264),(1480,80273610948711),(1481,123709958094937),(1482,1544764912113598486),(1483,12987485177736650776608),(1484,1288077325875019802),(1485,1067476821644869837),(1486,2515308503280075497729613917339700),(1487,1292599619347955737),(1488,1589819052812550166),(1489,950360688727310483),(1490,1121523315976634537),(1491,126453636219014),(1492,123617129618052973334986786),(1493,1126034609567867034),(1494,1121530463808970968),(1495,1080992019110232231),(1496,9224493566766748197045),(1497,1558296054712582203),(1498,12349530247),(1499,2048219),(1500,1121530461929537689),(1501,5071201630995395302386007379427467),(1502,1396163716999209010),(1503,73752592536779443454320793),(1504,1697892797673570336),(1505,12953518141),(1506,9150598492535309729944),(1507,9224241334399142174874),(1508,15101296856),(1509,136905372827879),(1510,7158165463548002771082),(1511,1121530462130938039),(1512,4612172457219889520669),(1513,106114483224733),(1514,41875712504039056124628205800181211292),(1515,940929335145937252125610827802),(1516,27506309415048039130251290),(1517,9224466514930870689962),(1518,9224471048769685373140),(1519,1013431975707648145),(1520,8458383848191200402402953375744026),(1521,297140974714950986839901093940),(1522,37782879880561336984756250),(1523,18943527341844850648433164718503567378),(1524,12952510521),(1525,16309272795),(1526,1126003273486278795),(1527,1292583676697788442),(1528,37783396492986989851140125),(1529,1035949973710635147),(1530,1292568831210225696),(1531,114852565067372739238002739),(1532,34758794281953104350101526),(1533,9335178535359059812509),(1534,9224462030025155895501),(1535,106664037671058),(1536,4464503924086947323918),(1537,15101296800),(1538,1540279456911474713),(1539,277331515939597768003812868140),(1540,13651113095330674655303),(1541,7626953570371634206016490371997718),(1542,1288077323928805393),(1543,10589516532345838510105),(1544,157240564908054),(1545,136903694680181),(1546,114857140314784724117061689),(1547,1558314196654506013),(1548,76473782579687914410311892),(1549,9187577558973266985127),(1550,127008760471591),(1551,9335079443521531822237),(1552,76473782579687914410311897),(1553,63140865388219903370051416335550316610),(1554,9039909001651069100186),(1555,1558361475721682970),(1556,139101174235293),(1557,111838699131638170830815282),(1558,106115489833105),(1559,2515266406971510306941989988876316),(1560,1819510327235371014),(1561,1715924790516842528),(1562,37783211944482009621430304),(1563,299610809352780439751368302624),(1564,127008761258150),(1565,29319845722928921511723030),(1566,1089975025887764626),(1567,75566792792319196128297106),(1568,1004406083547275403),(1569,106114214789273),(1570,1139516820744831129),(1571,16175128777),(1572,1094477526137757862),(1573,8412710713539151020189),(1574,136902151209143),(1575,9335178535360469369037),(1576,8929061901822569136274),(1577,710652844971044110869247524896),(1578,106390084339080283384422432),(1579,136904701657289),(1580,9187505488733100589209),(1581,11806479192865622130720),(1582,9224466535823671967890),(1583,11806479192865622065184),(1584,1139547610493149365),(1585,1139547609687875765),(1586,75566792796825545340256426),(1587,842273746773524627),(1588,1121529912375042229),(1589,8228090130622240235674),(1590,623997044361322215168565248160),(1591,1121523865061089449),(1592,309514329630174497402702397472),(1593,9335178535360200933549),(1594,1288059731944095769),(1595,9224466514930870706330),(1596,1121529911972421813),(1597,9335178535360469106861),(1598,126458737139914),(1599,1292580925569687590),(1600,9224218816399394660499),(1601,619038936605748939422052884634),(1602,8265136760399987286172),(1603,4612231017211802386520),(1604,93696068076206599713513494),(1605,1288077325875019790),(1606,68915671624575129729958038),(1607,76473561164692741804105885),(1608,13024401163540570046486),(1609,1026942225639629000),(1610,106115020071065),(1611,1950108670390173718),(1612,517249969341432039186687935647780430217282),(1613,9224493566767822184658),(1614,16712081609),(1615,9187564041576107311298),(1616,136354476007629),(1617,16174915757),(1618,132504104575136),(1619,132506990731433),(1620,1094477525197996179),(1621,16174883015),(1622,11409866887),(1623,1666430276136091730),(1624,1094478076094660755),(1625,12550774929),(1626,67103500542408131869884559),(1627,309519768837001462063827255318),(1628,127008761110663),(1629,34760233285634986286137366),(1630,76473782579687914745856205),(1631,1121523315305160857),(1632,2072795),(1633,626472622208523625060424384684),(1634,931027628072755612994962366496),(1635,12618090910408166268950),(1636,12618090910408166268998),(1637,22951780374),(1638,309521584070535900715876286496),(1639,619043469044415206315850285190),(1640,34759975017706602023297038),(1641,122060422193353),(1642,27808651550416138681237526),(1643,27808651491857247890653210),(1644,1288077324331458574),(1645,1139547609419407541),(1646,9335178538107838890165),(1647,2066283061724913541134),(1648,16107405340),(1649,72846340947973834312057026),(1650,1121523865061171369),(1651,139103322202328),(1652,9298280542513306992820),(1653,76171514204269013099806900),(1654,37783211944479808718897181),(1655,5387097863744826253409),(1656,138553431392346),(1657,116009685147786),(1658,1008906379672862737),(1659,1080963975791517750),(1660,1126003273486254219),(1661,9297978754048064987190),(1662,14020088505352482938909),(1663,16643981415),(1664,14899822731),(1665,4464548965583463874585),(1666,15089733922307694616582),(1667,11806479223652350337056),(1668,114859759342597481028821024),(1669,1392785),(1670,14942272563556993163270),(1671,68917073752784910211891357),(1672,11806208973589042167833),(1673,1126002723327918234),(1674,1126033512673779925),(1675,13651153631026661310546),(1676,29319808829438023770046493),(1677,16107618358),(1678,12214657078),(1679,68917073752772812697968785),(1680,16174915787),(1681,1818763),(1682,11141259399),(1683,14698496142),(1684,14698496139),(1685,119861331779730),(1686,8892371098201793134792),(1687,8117409665079062012051),(1688,869295895300276381),(1689,1360017),(1690,7121294492848293650486),(1691,8117414157133615882380),(1692,1049465169229701254),(1693,1121529913046163637),(1694,15503540393),(1695,1126003273486385299),(1696,544755278406032920444406988938),(1697,869296444452053046),(1698,1288079523354746894),(1699,8523422699330777702594),(1700,1094498968963530930),(1701,571996609764109550677930729494),(1702,873796744135131270),(1703,75566829861463123251609746),(1704,1896081971361939512),(1705,9224462010781151740043),(1706,127005942538390),(1707,873778601589293190),(1708,127008157278374),(1709,16644882552),(1710,626473226745148367570164220060),(1711,111829918476942290041921591),(1712,15369437304),(1713,11437499272096421175334),(1714,129757943210096),(1715,127008760782983),(1716,15532721526545035624504),(1717,15385147573955359244380),(1718,75566866745944070878543968),(1719,132506050961550),(1720,1121528813870399654),(1721,564568668182818484754624782489),(1722,15101296729),(1723,76473081513331774044299458),(1724,128108541304966),(1725,126458401448070),(1726,1540279456911474743),(1727,8264843975289668640829),(1728,923325895078453384),(1729,1008911879043612705),(1730,1080966175620202523),(1731,12987070831177165439005),(1732,3209985700644520198158),(1733,1089970077414260850),(1734,103916332433546),(1735,76171551124784806201032882),(1736,139104932995265),(1737,125356406571176),(1738,56826413423925238221193362),(1739,1126006572088516778),(1740,1126006572088516781),(1741,864790096045736000),(1742,7084391996402309595200),(1743,176473763954702),(1744,16174653611),(1745,36574286124867380446691360),(1746,1126002723126616218),(1747,1116998273120755879),(1748,8191340768108727459987),(1749,1126002723596443818),(1750,12416532649),(1751,127008760193063),(1752,626473226671194738295756398762),(1753,121510666330258),(1754,16980517037),(1755,1126002722790916238),(1756,1135026963334570077),(1757,837748703112208442),(1758,8265123232005697019962),(1759,6715317457704702402614),(1760,619043166591594869076782170258),(1761,1139547611231781052),(1762,869297544769216672),(1763,999901932754788494),(1764,9335151511560124850348),(1765,9335178535360401997996),(1766,188022327369750),(1767,995390085313699978),(1768,136902151053472),(1769,131957301805227),(1770,121510196109458),(1772,11342585991),(1773,9261310487122358526118),(1774,1237127),(1775,319503),(1776,11806208971938969419793),(1777,616555801939071663091001532552),(1778,623997044361407791257462669479),(1779,11806208971389213605905),(1780,12483764393),(1781,65289410570967669760229521),(1782,1013431976446140561),(1783,139101174456504),(1784,1139547607875936425),(1785,8191345281055680061597),(1786,9335178535359059763357),(1787,131957033476281),(1788,136904701657257),(1789,8597218682273772396691),(1790,1013431976714576025),(1791,15101149329),(1792,1013431976446140569),(1793,9224371956382669422685),(1794,1121502422369714342),(1795,34760011924705551143452694),(1796,9150404799260976144438),(1797,74959009283906837427200087),(1798,16174784685),(1799,1121523865061171383),(1800,123155503849561),(1801,1117015863091470423),(1802,1121502422637977753),(1803,106115154387104),(1804,136354475475033),(1805,1103483076057931942),(1806,1008889886528970839),(1807,8929233021562488823895),(1808,139101174431917),(1809,1085473625753477288),(1810,1085492867206906024),(1811,1360011),(1812,16912449649),(1813,68917073752778312739192985),(1815,15637749902),(1816,1049465171913851014),(1817,999918977533722762),(1818,1860035030454779959),(1819,136904567423128),(1820,75565021909394467344015494),(1822,128106460790951),(1823,123709756276893),(1824,564568668182836499153134264473),(1825,1121528813870096557),(1826,76473598022154291630325941),(1827,139101174423733),(1828,123159866613912),(1829,9335079428127228002472),(1830,15906324646),(1831,106115490046133),(1832,8412584595706013384872),(1833,1022423230701822124),(1835,1163303),(1836,1974501),(1837,1094498966211305555),(1838,16174760102),(1839,9187577558970179969191),(1840,106663030964363),(1841,9150666051479267508390),(1842,122051562577953),(1843,14698463374),(1844,1121523863249158325),(1845,564559297457987292908827525254),(1846,1116991675178483832),(1847,103371422700243763445039126),(1848,103372086810108639601950742),(1849,9150675063626660118694),(1850,1134973634403524694),(1851,1135040155125456982),(1852,1135043461714329813),(1853,9150670529787174748312),(1854,981870491076845706),(1855,128103306305670),(1856,9224385467731911721114),(1857,130302598029450),(1858,9731932296),(1859,131954281111616),(1860,1026926830597660840),(1861,1094478076094898346),(1862,76171477315281164759933111),(1863,9335178533709792256157),(1864,16174882985),(1865,76473782579687914745594029),(1866,124806650757288),(1867,9150666051479267631272),(1868,8412557571359201657000),(1869,1026919682631073959),(1870,8412526040113757872262),(1871,9298249016208954138736),(1872,9150566931049000927325),(1873,8929206002164486258781),(1874,9150404784419448447030),(1875,136902151209129),(1876,12618090910408166268953),(1877,6936818042713054355603),(1878,16913318012),(1879,896317493198766215),(1880,1094477526137757831),(1881,68915671629080378624761991),(1882,12550774950),(1883,1139544861982556347),(1884,103367622207080622914215958),(1885,5132063722038993922369994127515820),(1886,1126002723126616203),(1887,100616723611783),(1888,6936818046012461760659),(1889,127005942538418),(1890,9224371956378910826579),(1891,69823878640316744065187990),(1892,16175128745),(1893,986394983572783259),(1894,9298280542513239957673),(1895,11437499272096421175318),(1896,1121521114201645228),(1897,1139513522210095258),(1898,1139544860909068476),(1899,98967590600810),(1900,100616656593046),(1901,1126003273486409875),(1902,139103590383803),(1903,119857236893723),(1904,10552519480646496944142),(1905,15436562490),(1906,76472970675220451356410024),(1907,1139547611231748280),(1908,126456924553350),(1909,1884355),(1910,1139544861982597307),(1911,132503232151720),(1912,1035927981128769670),(1913,1896107256035295254),(1914,127008761438374),(1915,10200997911),(1916,1008905284121591904),(1917,102266125475975),(1918,837755298705260571),(1919,15033311328),(1920,102264782405655),(1921,12215058455),(1922,123154966257689),(1923,58337017233056073467568161),(1924,1035926881885814886),(1925,1396163716999208998),(1926,1288061932712206361),(1927,1441187618913443865),(1928,1121523315305357481),(1929,131956428595296),(1930,16107962464),(1931,1292601818639646749),(1932,1139544860841705629),(1933,16711983320),(1934,8302030247994227081244),(1935,9224218816401475297450),(1936,1135044561695826115),(1937,1099011913835569335),(1938,1117027412326547608),(1939,842259452384034902),(1940,1558357077675171899),(1941,1121529912375124149),(1942,127008492363911),(1943,14898782223),(1944,1121523315841564768),(1945,1392779),(1946,8412728714190879137937),(1947,1360007),(1948,1499271),(1949,14966014038),(1950,1292624905967648790),(1951,131956025942106),(1952,1121530463808970936),(1953,1288108114348269600),(1954,1121530462734844057),(1955,12987052816778924843040),(1956,1049431081818857606),(1957,1884246),(1958,1121523314097201318),(1959,843862),(1960,15052993570294253289538),(1961,15100256345),(1962,131956966441126),(1963,132506655154343),(1964,7121276477350540943446),(1965,106113409425494),(1966,1392679),(1967,9187577550176569983128),(1968,309519770017737215563647942678),(1969,139104395960509),(1970,68917073743771113484451993),(1971,11437274089915626496022),(1972,925782),(1973,12550774926),(1974,1049465169229701263),(1975,1139534415682314393),(1976,68916594038347704447410317),(1977,1139547609419391129),(1978,76473782584192063122391252),(1979,3579078226250094272541),(1980,68916815309192502525001883),(1981,129757002727514),(1982,5132068672589708609348208655040669),(1983,9335061411529963667552),(1984,12618469225971206258775),(1985,8929264565456276480169),(1986,9150404794861318774800),(1987,7158165463545855164550),(1988,8412544060560386654376),(1989,9298239962829606625341),(1990,981870491076804751),(1991,1080983767806246939),(1992,75566276283484032883556506),(1993,564568063572199609165763903644),(1994,206716307021912),(1995,1121528813870317752),(1996,119858981978135),(1997,15571148995),(1998,616561545148398606616316059802),(1999,119857237680263),(2000,20771215915288153484462613428554760226),(2001,6826015967335553310860),(2002,1103507265045233832),(2003,837769592356388891),(2004,1121528812863299737),(2005,76472675473257231524511897),(2006,1896147942395019320),(2007,8264983604474263158880),(2008,601707171629732782909924196505),(2009,16174653581),(2010,73148240181321486027882666),(2011,1121529912375025817),(2012,113643491624268673533354039),(2013,6973711527561804357718),(2014,74960116241692341310070841),(2015,1080962878159519856),(2016,111829881506892948957519927),(2017,1135026959979126877),(2018,9187573055923462537397),(2019,1139547611097522381),(2020,1121529913448792245),(2021,156546505898354161178027518096747805097990),(2022,864776896872185889),(2023,1085495066498539680),(2024,8965991418767879520390),(2025,58035339130936131205513280),(2026,837755299107913761),(2027,9335178534260957520045),(2028,564568062649862405480688976026),(2029,1288061931168702478),(2030,869262905857409130),(2031,85771571437601),(2032,9335169500120178032760),(2033,9335178535360402038965),(2034,65288156192370657376403591),(2035,106115489800337),(2036,75566829870474720150126760),(2037,1094498969231794357),(2038,86447494243346117275418638),(2039,869297544567718041),(2040,1288082823701569558),(2041,1008892084880678929),(2042,9335147007962846298293),(2043,619037425300760848709645992082),(2044,626473226929705883596731383960),(2045,626473226929615791812706214040),(2046,105563317608481),(2047,684626314707779617),(2048,85772108308513),(2049,1117012566838542363),(2050,9298275989428407902297),(2051,1134990677303369817),(2052,1121502421430018193),(2053,83572548182049),(2054,8486186877131357364311),(2055,6789212565475876470904),(2056,73147133381172415805235314),(2057,106115221397649),(2058,12618572823605841420310),(2059,8043649714780571410522),(2060,626472924476817994559859818664),(2061,34759975017706603835293718),(2062,132506654924967),(2063,106114483200145),(2064,16643981425),(2065,623996740063539188497021026336),(2066,136355548954731),(2067,16644964472),(2068,9150675063626056343735),(2069,8929264585248089759913),(2070,76473745663680668939780263),(2071,1067475172108886214),(2072,1085489570618368198),(2073,981886983817609243),(2074,10552519497145680920590),(2075,76171477058537498595827762),(2076,10552519480646496944150),(2077,56523075042764573104979992),(2078,8080588236176491692166),(2079,1080947480969617497),(2080,123155503726681),(2081,837753100084912186),(2082,702645111263797276),(2083,75264229494203688565768344),(2084,1540364119575298115),(2085,931007081019916751983505965112),(2086,131956832157786),(2087,1067478468093370536),(2088,1008875043591921760),(2089,131956832206944),(2090,9224358431288592842909),(2091,708174243776483154712011956256),(2092,4612077864033380966425),(2093,1126034063570518211),(2094,981868291314892833),(2095,83571004751961),(2096,1080949679992348697),(2097,9150454359204419666040),(2098,8929093430319905046642),(2099,136354877866097),(2100,7158178974346951868550),(2101,1008908579233275962),(2102,15975862238317105119246),(2103,1035911485299933273),(2104,98416492470406),(2105,8929264585247821332663),(2106,15503655095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x364c6ebc2210d69 0x2f541db83bb1c5b 0xf4c38a90731cb2 0x18920eed02903ba) (w 0x10f45a887158f6a 0x1a84300837d00da 0xa1436486230602 0x393c6c982570502)) (q (w 0x2f5672c8af907ae 0x377412687eb16a1 0xa042e8836b0612 0x3a2483982210c4a) (w 0x93672c8bd507a6 0x25543e5851b1ad5 0x16f454a86810afa 0x41ba417c625105e))) (q (q (w 0x356c417905f0c22 0x8b42f686011d5a 0xc546c98a7d0c46 0x79c57c83d71c9e) (w 0x180681481dd1cb2 0x18041e990731519 0x40a40ee81e1049a 0x376c5c78e6283bb)) (q (w 0x8b453c86c90b1e 0x1fe2126c1dd158a 0x2b12300cfdf1fe6 0xf6c1e38273140a) (w 0x183c784482f964e 0x2f567df8e97171f 0xf741dd83391ca6 0x9344178b2707b6)))) (q (q (q (w 0x2c9c777424d83ba 0x934652882f9c2e 0x415c45c41dd83ba 0x132448a424d921e) (w 0x25c4cf4ca5926e 0x15d24cfc60d125e 0x24c44908d6b8a42 0x267e70c899f12ce)) (q (w 0x22dc41290591089 0x376e7b4860d12c2 0x22e44139059108d 0x7846ed8967121e) (w 0x6ac4b78793133e 0xc4c07b8087035e 0xcec19c8e970c6e 0x29e414081fb049e))) (q (q (w 0x1b24116869d050e 0x7ee0ee8b5b158a 0xf6c31bce271b19 0x2d6c0fd8ac5045a) (w 0x2a341eb41fb83ba 0x2a3612386b4933f 0x21126c6c62513e6 0x1f8a6edc8430c22)) (q (w 0x247a71dccfd20da 0x38ea727c91d0c22 0x3ab40438ddb0a56 0x24d271dce4f035e) (w 0x26043c98a9f1ad6 0x38644de870512de 0x3b8c7278e3b03c2 0xf6c1eb81af062a))))) (q (q (q (q (w 0xa14043827b1d5a 0x363431185ed04ee 0x7740fd8b5b17d6 0x394e1168e5c9c77) (w 0x7740fd8e3b16b6 0x267c1dd8d8c9c77 0xcec83a8b5b07ae 0x7760ee81fb1c76)) (q (w 0x20fa0fdd061104d 0x16243dc499f8362 0x7842c147b98c8a 0xa1412783669b1b) (w 0x395681189349c77 0x1f12777c46d126d 0xeec1eb47c58422 0x321e2908c869fe7))) (q (q (w 0xe64811c14b06c9 0x20a40d88848a053 0x41661998d30a0af 0x1f1282fc33b07b9) (w 0x28e40ee50618672 0x39b42648ef8a0db 0x1324498506f90c2 0x22f2839c965121e)) (q (w 0x148c4925077a0d6 0x39647238e2ca0f3 0x7748368ac51b6a 0x163c8308e96a0db) (w 0x774836885b1472 0x391c6da8d92a0c3 0x216c312902b0b36 0x7760ee906d20c2)))) (q (q (q (w 0x44400a80cf1c71 0x40aa830c30d2057 0x95c585506d9bba 0x41f61108e26a0f7) (w 0x23a638285a511d1 0x41fe467860f11a5 0x17d2840c5211a05 0x134a2fac87311de)) (q (w 0x3142619c5211866 0x256a628c31301b2 0x320a841c9530c22 0x148c3bd4c8382ce) (w 0x20d40b08fd2a10b 0xacc0ff4fd3836e 0x30ea843c3830702 0x146428a84710a36))) (q (q (w 0x39c0eb81389877 0x10c44d98bd8a113 0x186c4c149b388c2 0x70c7e649838c3a) (w 0x422e2a685129f9b 0x421a846c1c3119d 0x4e2847c69b076a 0x3f4a566c13d159a)) (q (w 0x70c42c4fd38386 0x38ee3708e3aa123 0x2d0a594c69f1651 0x122c6a44b8d971a) (w 0x148c6ed448b856e 0x233c30888d09a93 0x42560f8813aa127 0xa124bac07712e9)))))) (q (q (q (q (q (w 0x1324488408f811e 0x18ac2d48950a12f 0x1ddc3f285e11992 0x11e42ba87930f2a) (w 0x3ab44aa85210c8a 0x13247a550999e96 0x268a84cd0992137 0x25546ed8479029a)) (q (w 0x423a6a4cd491e96 0x2a2484c8d491dd2 0x23bc6114d49a136 0x393c5ad8d489dd3) (w 0x37861958de09a93 0x2aa84ecc0f12ed 0x177c38e509f810e 0xcac137861303ee))) (q (q (w 0xf343578d071f2a 0x1d4c37087db1302 0x1e543cb8c71071e 0x14842ba90930f3a) (w 0x184e17884c91d5a 0x1172638c6111049 0x1024683cb331a42 0x1c1450d8cc91a43)) (q (w 0x56c4d98087137a 0x2b14771895508f2 0x35240ee80450992 0x26f47978bb2a143) (w 0x1e743c987090f06 0x3cbe46c85210aea 0x5746198e5b1345 0x3ab43098fc3071e)))) (q (q (q (w 0x184472dc6270b1a 0x2e9c15b8f2f008a 0x216c6a48d231dc6 0xd9a851c1dd2142) (w 0x396c370815d04a6 0xe3c2ba879d0c26 0x3cbc85189590a42 0x7740228ba7056e)) (q (w 0x4284771885b0c4e 0x1142648d491a46 0xa020aecd4903ba 0x57472746138442) (w 0x33e667c908682bb 0x2eea691c1dd2125 0x3526350800d0876 0x95c184822113e5))) (q (q (w 0x34c6668385062a 0x144c5d389550566 0x33e41c38ac51a46 0x396e0ae86a11602) (w 0x146c61a864512a9 0x2c0467c83871cb6 0x3524756815d0d42 0x27947564cf982ba)) (q (w 0x33e272dc9551a93 0x33e60ae8a4b2136 0x3e1a5d1c0d91745 0x14441f68ba31a02) (w 0x9f413d81a09a03 0x2d0476b8f2f8c46 0x1844412903d01ce 0x2d047978012a10f))))) (q (q (q (q (w 0x24ec411903d01ce 0x376c3e28d01210e 0x146c29a8315065a 0x25541c78e5b199a) (w 0x57467c90931dc6 0x340675681dd158a 0x340472dc4c90089 0x16b267cccf903ba)) (q (w 0x109c09f42e185c2 0x292c67c45ad8846 0x5760ae8beb02ba 0x398267cd0991c9d) (w 0x2e9a680c011001a 0x33b2730c16b02da 0x424c6ed864514e2 0x58c4aa8ead1dc6))) (q (q (w 0x396c7308d01174e 0x5740ee8cf91cc2 0x33e60438d4499db 0x189272dc2631389) (w 0x2b146838d799af2 0x39845258cec9cc3 0x398603a8ba699db 0x18fc1868e791391)) (q (w 0x398406a80cf01ae 0x33b40ae8ac510b6 0x35c320415d8b1a 0x1a648454ced81aa) (w 0x39e625284069cc3 0x5760ae81c31a45 0x2332691c04d14c5 0x25c2314f2f8386)))) (q (q (q (w 0x421e0ae8d5aa07b 0xd9223ec47d1f95 0x1d443a183cd1336 0x3f2e21c84dc9337) (w 0x2eea65ec6991979 0x2a620b6c00d02da 0x308410a827b15da 0x3f2a54cc5410d32)) (q (w 0x1a547c14aed87d6 0x2aae55586aa9777 0x5b2550caa115e9 0x3c0c17e416d8876) (w 0x17d62f785f49843 0x398a7c1c0050879 0x327a7e5c1fd038a 0x12cc31f508b9cb2))) (q (q (w 0x546a75099894e 0x3d26a7c3ef07da 0x3d609d814105ca 0x212a79fcf3f123d) (w 0x2b5c44450a18732 0x428e191882495af 0x1fa60df81b50fd1 0x1e14852c15b09f5)) (q (w 0x3c1440e50a792ee 0x70c4684f05a016 0x231a854c92f2017 0xedc14d50ab8386) (w 0x42b60da883c8537 0x42be41a81b11025 0x335a858c1bb1011 0x2ca66bc1510732))))))) (q (q (q (q (q (q (w 0xc8c6a550b38096 0x42de0dd88c2a16b 0x42e678780fd12e5 0x245a85dc65b1759) (w 0x2c9c77c50aba156 0x42fe2e78c6ea17b 0x1c0c2edc73d0bb5 0x430e0f08524a183)) (q (w 0x24c2858c1b52161 0x6d441f5051a0a2 0x69a7e6cfcd1192 0xfec6424a15942a) (w 0x431619386d2990b 0x2c5a597cb2f0f39 0xf6a5fac38d17ea 0x26c446950c7835e))) (q (q (w 0x43265c383d09363 0x432e45b860d1171 0x18ea857d0b1215d 0x53463a50cd86d6) (w 0xabc12b8114a19f 0x333e5f68ccea1a3 0x43461c190d10701 0x2ffa692c22f1a49)) (q (w 0x434e0b2816103fe 0x31dc039816103fd 0x58410150d59d16 0x3d361128f4ca1af) (w 0x270c0b081ff06fd 0x435a667cbed199e 0x414449b50d782ca 0x96e12d800ea0a3)))) (q (q (q (w 0x365a86cc25d03fd 0x66286dc3cd070e 0x354438241238246 0x43760e189349aa3) (w 0x406286fc1c31125 0x299c18650199d2a 0xd9456f8adca1c3 0x21c10e828295bf)) (q (w 0x1cd40d582fd0507 0xa5c55f50e38e12 0x8b46aa8313062a 0x43960188288957f) (w 0x339275fc0311d7d 0x173c1a68ceb0b9e 0x416a672cd910422 0x39645764ceb87de))) (q (q (w 0x18fa82dc56918fa 0x14ac66b50e1a1c2 0x3abe01d8eae99af 0x280250eca1d097d) (w 0x15045ee8599193a 0x1a5c32b8ceb0a9e 0x242c6c48898a1cf 0x5be0b78b00a1d3)) (q (w 0x8ca580c53d0af9 0x14f45e450eb8066 0x15a45a98aa920b6 0xa7487450ed993a) (w 0x364a874c899116a 0xa12877c34d068e 0x3bf27b6c2811eda 0x3e4277ec1a712ee))))) (q (q (q (q (w 0xd1c6324f799ef2 0x3e466f7869b0756 0x41ea878c25710c1 0x37c47c88347146a) (w 0x21226f8cdef0756 0x1a6c6d84f919a3e 0x41ee17383529b63 0x43ce4de897118b5)) (q (w 0x15f23d0c7a10799 0x15442c250f59bee 0x43e619486daa1ef 0x43ee19b8e1b0d21) (w 0x72a87ec58f0b75 0x160a87fc14b1b3e 0x1fc0f75101811a 0xacc75540ad815a))) (q (q (w 0xcdc70d8f4083df 0x1400681109c37 0x115422881a29d57 0x440e27684070252) (w 0x31624b80c50ead 0x128625080b90ead 0x248a056c0ad0161 0x2e40d347578ada)) (q (w 0x2aa05cc0f9023a 0x62c0545105831a 0x2a409583dc8317 0x1f4036880311aa) (w 0x362a036c8031052 0xf54095c34b068a 0xb40c580ab00fe 0x33c03687810062)))) (q (q (q (w 0x2124401882911aa 0x1b609583dc805b 0x1fc1dd81232025 0x200c424802d00da) (w 0x6f40e081b71052 0xb60e188d5035e 0xeec8098fa30331 0x42cc6c5406d80fe)) (q (w 0x4042091c06d01e2 0x48c09c81990096 0xf52091c06d0256 0x362a0c5c12b0326) (w 0x34c609c804b1a62 0x1b409581230316 0x7040db88031092 0xb40e188d5035e))) (q (q (w 0x48e0958d3080db 0x4ac091818707a9 0x6dc4018849203e 0x70c46a81af0382) (w 0x20a2016c06d005a 0x1602016c02d037a 0x65c1ed406d811a 0x2f142c0842b0166)) (q (w 0x2f7c0d78ded09ba 0x251c47c802d1266 0x48c0dc88028247 0x4ea091d0571052) (w 0x25720c5c57f1502 0x6bc1ee41978c1a 0x6cc05988029503 0xf6c13c83bb1092)))))) (q (q (q (q (q (w 0x2a0409581af026e 0x24cc0d785830246 0x39042c04123805a 0x48c0df88d484f3) (w 0x6d47c84bc59006 0xb449988f9128e 0x2f165e2812311aa 0x20a2698c31f113d)) (q (w 0x48c46a8bc50376 0x2f1621580528247 0xa1a6f6cb8108c1 0x8dc3674e4188b6) (w 0x3e8e0b58ed29f23 0x231a808c52109f1 0x11c47915057998e 0x32b404c8200a167))) (q (q (w 0xacc0678384a20f 0x442e0dc8812a213 0x2c820f7c3b103dd 0x3ae675c86451442) (w 0x16ea859c6432165 0x1b8c6e3510d845a 0x371e19a830c8dc7 0x12fa887ca1d0359)) (q (w 0x1b7450d82ff1b5e 0x11c423c8d6c9b5f 0x18444964d6d8d8e 0xa740a58b68a223) (w 0x445614e8b68a227 0x332288bca130979 0x11e427f51198efa 0x447617186c0a237)))) (q (q (q (w 0x2182550caa11abd 0x13fa88fc04518c6 0x2473547858f0a 0x25d412f4e6b801e) (w 0x2aa46bb8b32a243 0xd441a48b0a9aef 0x44966d58c64a247 0x276626689d90a75)) (q (w 0x28ac0a785cd05ed 0x26403c414f9e36 0x1d621d807512ea 0x31f203cc6970c71) (w 0xbde5998d7b1f06 0xd9a63ec5c31f35 0x2b5a134c27104d2 0x1a5c7ba4271970e))) (q (q (w 0x291e14e8a4695af 0x2e926bdc29d05fd 0x2e962e78a590b1e 0x3dd60ad87851379) (w 0x4c0078009174d 0x17fc56886651f07 0x187e72c861f0d1a 0x173c72c85ff1f05)) (q (w 0x37027c1c6230c3e 0x370634d80071f3e 0x393c7a58a4f14ad 0x21c0d5870312aa) (w 0xa1c78190af028a 0x3704119869b0702 0x28046ae858d2132 0x318c28d814f183e))))) (q (q (q (q (w 0x173c2e68e590d36 0xb8c16d8f730c3e 0x3e0c3328691066e 0x173c1198e5d029f) (w 0x3e0c3328691066e 0x3db430f4dc18c3e 0x97c3328691066e 0x53e7c18215029e)) (q (w 0x53a30fca2b1da9 0x12da0a7cdc1000a 0x28ae174820d090e 0x2d4c7758b53029d) (w 0x22bc43a883e829f 0x3bf44564dc19192 0x2a1485c4ed5a072 0x3bae4648893103a))) (q (q (w 0x42e27c1c611125d 0x4dc87b50b98376 0x4de03f80b3009a 0x2da2602c4cf1809) (w 0xc8c58250f7852e 0x10dc3b58254960b 0x9940338443086f 0xda41b290a509fe)) (q (w 0x1f043df86e10f12 0x2f823b5c15b0c62 0x6ec59e51278a56 0x1c241e6897f2253) (w 0x25fe0dd86c70ea6 0x18f26d2c6c71b49 0x44ae36382eb05ba 0x30b2896c3a507ad)))) (q (q (q (w 0x1a7c63b512f8752 0x24c02380b098ef 0x27a47938a7a8127 0x44ce5f680932263) (w 0x2c2c02582492111 0x44cc6cc8e3913d2 0x242446e8bed1b2e 0x42260498f270c4a)) (q (w 0x2062899cc431d11 0x6dc0d8890514c2 0x298655e883b00ae 0x206255ec1af164d) (w 0xea41a5883b0362 0x2af443083db07ba 0x29860d78a610bee 0x39920cdc5550335))) (q (q (w 0x2af653088c50ad6 0x1db2732c0310155 0x1db653088c5157a 0x3ffc4628f5b1075) (w 0x1fd448281d5039a 0x3c742c041d58eda 0x160c0bc81d5035e 0x7542b581d5035e)) (q (w 0x7540d9883a83ab 0x20620eac76d0fea 0x1db43fa81d50372 0x1db67ad804483ab) (w 0x282c48886430c79 0x13046958913199a 0x4e409d831506a2 0x4392530c91503aa)))))))) (q (q (q (q (q (q (q (w 0x21840248a61006e 0xdc41ba836d118a 0xec41da83ad030e 0x5a40b083870752) (w 0xc411140379e4e 0x243a0c3c76d1e4e 0x9e4482436d8c4a 0x242446e84c11ad6)) (q (w 0x3d421b8c79303aa 0x244c26884d50d9e 0xd446b58b61079a 0x62c0a08905062a) (w 0x293c3a5879306e2 0x217c483870312de 0x240c0a281d511b6 0x12411a821102d2))) (q (q (w 0x23140c3876d1e4e 0x6a404382228317 0x62c530c1d5028a 0x2dea0c5c76d1e4e) (w 0x29847934abd8696 0xa4c1b64a618eda 0x3c7646281d507a2 0x61478e80b30fe9)) (q (w 0xb5c33e84c10276 0xf341e8826b0746 0x1c144b789810e96 0x9241a8891314c2) (w 0x75442f8907062a 0x12411a835f02f2 0x62c46281871e4e 0x2ac216bc76d157a)))) (q (q (q (w 0x139c62c89050bfa 0x19f2530c90911ba 0x1fd45308913144e 0x6a43828981012a) (w 0x13040a281d5010e 0x1a6c36086430282 0xb5c09c8189165a 0x24547938049030e)) (q (w 0x1db401b8abd0316 0x1db43718f268093 0x61405440498092 0x1a241738354830f) (w 0xb5e0c280b28317 0x1c144898a270f99 0x3dc88181a709d2 0x12bc0c582d70272))) (q (q (w 0x75448488dd0c86 0x2ca274c4c1028a 0x1a6c27486c1031a 0xbe2274cf27008e) (w 0xf4424082370c52 0xe7c18a87730da6 0x4e400182090932 0x1aa468486af030e)) (q (w 0x21c07b810300c2 0x69c27e87530fb6 0x1e0c3ce87950352 0x35ac4d1896f1412) (w 0x13a448a852106e2 0x236c42f89070982 0x5a4481814503aa 0x12444780370032))))) (q (q (q (q (w 0x24143b68f27008e 0x231448488dd1a3e 0xc409d40038bda 0x11c05980b1030a) (w 0x1db479380030207 0x25bc84f81a88007 0x50418a83d10e96 0x5140ea81851cca)) (q (w 0xf420c2cf27008e 0x4ec18a80f712e6 0x5140ea81850286 0x35aa0c2cf27008e) (w 0x3adc3a889150f32 0x75418a818b07a2 0x2cb20c3c4c1118a 0xdc40558915031a))) (q (q (w 0x3dc01881a712de 0x5a4481814503aa 0x1db47938047006e 0xc6c36940ab8006) (w 0x1d4c03083d10412 0xe6c0d481a716c2 0x290c4b787830f3a 0x245429083711ad6)) (q (w 0x6244308b2d04c2 0x61c055813901e2 0x217c48381850982 0x240c0a281d511b6) (w 0x124447803702d2 0x24143b68f27008e 0x231448488dd1a3e 0x11c16b41858006)))) (q (q (q (w 0x1a0448941879e4e 0x2043698c59047e 0x34240548209073e 0x26040438061079a) (w 0x69c5b087530fb6 0x1e743ca87970352 0xdc46b5896f0f06 0x62c75b89150a42)) (q (w 0x13040558139062a 0x75446d885f120e 0x223c0b48903028a 0x347c4828f27008e) (w 0x6140c3890911ba 0xdc02488c50006 0x1db479381030eda 0x407c64a88608007))) (q (q (w 0x2c2001c0490006 0x237479a40378062 0x25f40d440499212 0x2ae1d88fba8153) (w 0x40e02b8dd91e4d 0x135426886450dcd 0x146c3928575054a 0x6741d186d30db6)) (q (w 0xf341c382c904d6 0x2d43ed874b0f26 0x29fc08b870312de 0xc448981ab0e62) (w 0x4ec18a835101ee 0x236c42f89070286 0x5e41af888f03aa 0x15c55e88c5046a)))))) (q (q (q (q (q (w 0x2440e24185810e 0x40c0c280e711ba 0x75c02489050096 0x2cc2178f70830f) (w 0xc401a81410492 0x23740c280f3030e 0x12448281d71212 0x13aa01ac1030096)) (q (w 0x924214813901e6 0x1a0407b89888207 0x289c31285bd0206 0x23746c08c591226) (w 0x1240eb81d51212 0x21c02b8abd0096 0x260a081c0350982 0x31644898a2703aa))) (q (q (w 0x231448488dd0102 0xd42608057157a 0x75c0598103121e 0x38e201ac6b10096) (w 0x2ac46e8ddd1e4e 0x40e3638057006a 0x18f42908e771b45 0x244c4818d2b122a)) (q (w 0xd240b491050d82 0xc5455c818b05b6 0x11c09d81390982 0x3c40819131000e) (w 0x1b1c6208f6b10c2 0xf6c024890503aa 0x15c01a80ab03ae 0x1834844890e8207)))) (q (q (q (w 0xd405581d7121a 0x377409d414180ae 0x3c40ce855d095a 0x1a8434d8f6b10c2) (w 0x2ac02480470282 0x40c0018057006a 0x182c559414183ae 0x243443080f1033a)) (q (w 0xd4055869b1ed6 0x75c081800300ae 0xe0c89890f0830b 0xc0a0818517da) (w 0xd405581d70206 0x119c14a400380ae 0x81c386875d0e46 0xf3417e826b046e))) (q (q (w 0x15d426a84d107a2 0x378c4628913144e 0x29443083db058a 0x66428d845300fe) (w 0x1b743a58793033a 0x45c382896f01ce 0x3dc01881ab1e4e 0x236c42f890711ba)) (q (w 0x75c447809d03aa 0xd40558049120a 0x40e001808700ae 0x1c3439189830529) (w 0xf34340826b047e 0x1e5c3a9898107a2 0x244c46285750f3a 0x378c1a284c1062a))))) (q (q (q (q (w 0x218409d8139058a 0x146c229807f014a 0x241c46e819d0332 0x75c04e81d510be) (w 0xd40558049120a 0x126081800300ae 0xc02b80951e4d 0x27a40378d94813b)) (q (w 0x12407380f1012a 0xd40558003013a 0xb8c734400380ae 0x95c1d38d96806b) (w 0x1be1a38fc88093 0x2761d283a710c1 0x296346907b0d25 0xf5a078ce431b31))) (q (q (w 0x377c17e4103868e 0x35c284848e8283 0x3fac1c0864114da 0xa020c2c69f055e) (w 0x351a0c3c28521d6 0x62623084630872 0x28040c5c4e51709 0x51455c418d8fba)) (q (w 0xb5e1a28f58852b 0x32b21a8c56d17f9 0x19946e54371845e 0x7540a281a88737) (w 0x114e76488608747 0x120634d86b915fd 0xebc274c27f1b2d 0x17fc21e845308be)))) (q (q (q (w 0x3bd438a86230bfa 0x1a6c46e86c9176e 0x15c7b4890f1512 0x8fc3d244538cea) (w 0x114e2298f4a8a13 0x15dc21184ad09d9 0x19943478bad0692 0x1b242d9911f10c2)) (q (w 0x3d2c6fc85c301e2 0x1a6c22989131b22 0x3da4487805711ba 0x243c5a9891288a7) (w 0x2fb489846419ed2 0x3c9c1be46b18156 0xbe441d8387052e 0x1d4c39a8b4f079a))) (q (q (w 0x2314513867b0fa6 0x19d444781d500ae 0xa5c1d1837c8dc7 0x874142808705f2) (w 0x1f4c38487350502 0x2741eb83150cf6 0xcc48a888f0dc6 0x15c140821d050a)) (q (w 0x3da44878d3d153a 0x289c4c28b4e8dc7 0x1b9e33a81d5118a 0xe0418a8d510745) (w 0x21c373809d07ae 0x28521d1c91500ae 0xf5c18a83451e06 0x240c0a686e7013a))))))) (q (q (q (q (q (q (w 0xe8c143821d176e 0x223c0ea86b11076 0xab42de8ec9122a 0x3da4487872913d2) (w 0x1c2486743a380ae 0xd1433d88190fa6 0x223c37383d7062a 0x1c362908da28d63)) (q (w 0x78418a89051c32 0x7545938c9507ae 0x134429c47238cea 0x13462908da309aa) (w 0x241413cc1db04f1 0x1fd46f3820709a2 0x237442f89070006 0x242444781d511b6))) (q (q (w 0x3c0c0a081aa8007 0x1cd41e6839f0006 0x19ec3e987530e12 0x20ec39188c5144e) (w 0x1a841b989030d62 0x223c0ea83a30d8e 0x16f412e89150cea 0x3b2443082c50c4a)) (q (w 0x15c12b8f69121e 0x114c3208e770dc6 0x1d3a001c58f1e96 0x2a941eb40bf817e) (w 0x243c02b88610756 0x21746ea41419ed2 0x197c7698b070c7a 0xeac4eb8141055e)))) (q (q (q (w 0x50602b80030d3e 0xabc8688dd50c79 0xe8e42e869f0422 0x27a4111c09b0445) (w 0xe8c4308d9704ba 0x242446e86c110ba 0x242432544538d3e 0x218431188dd0cba)) (q (w 0x15c00184530cbe 0x51a229cf69121e 0x13460d481ab020e 0x1634203836b14d9) (w 0x189476485d11eda 0xc48488dd0d3e 0x313c7b4890f00ae 0x3da448780030d3e))) (q (q (w 0x3da44878f6300ae 0x188405f83cc8a73 0x195c35b8913144e 0xebc43085390c86) (w 0x75402b8453070e 0x23140018f69121e 0x3da44878db50282 0x141c06b848e817f)) (q (w 0x171c7a54141894e 0x3da4487809d08a7 0x114c487450780ae 0x177427e44539ed2) (w 0x2a5c0a685398d5e 0x1f6c5268bb71206 0x24543a5874d0f06 0x163486645d19076))))) (q (q (q (q (w 0xc545138f41030e 0x114c05585d1079a 0x2fc001869f03aa 0x15c1c38f69121e) (w 0x141e4868507118a 0x27405586e71075 0x242c52d85c71226 0x24547b4890f00ae)) (q (w 0x141c32185bd017e 0x2b8c6c3409d9e9e 0x23746cc82d68157 0x15c04e80030d3e) (w 0x15a40f0817085af 0x1a0470c885d0d92 0x1cc0d387051302 0x36ac55c82e7028a))) (q (q (w 0xc5416b8f0306b2 0x1a7c0ea83db07ae 0x2742de80570006 0x1ca466740739226) (w 0x25bc3a58b4f1076 0x16bc14380870352 0x5144f986c9030a 0x289c6cc90d110c2)) (q (w 0x75446e8073118a 0x2454001869f1212 0x15c7b4890f017e 0x34ea039c453013a) (w 0x170c6cc88610b1a 0x243c46e80730b9e 0x15c001869f1ed2 0x3da41b64003813a)))) (q (q (q (w 0xd141eb40038006 0xec41d68d9280af 0x3b3c33b8d5e80e7 0x1e2c39a810b1afa) (w 0x11e43c387bd1436 0x2fe4da88c6813b 0xb5e26184c70ec1 0x22621b6c7c916ad)) (q (w 0x160a229c89b0c22 0xb54561406d80da 0x47411e801b04d6 0x6ac08f83d10172) (w 0xa2c14790c48a0f 0x28c22e8c3cf079a 0x324a320c46908d6 0x192e23084630846))) (q (q (w 0x29c0158133009d 0x10bc2dc84630486 0x172420685830d26 0x347a015c56b09c6) (w 0x8b4562404f8d8e 0xebc1d98fbe814f 0x5840b28790885f 0x1976053899489c7)) (q (w 0x19741598f370f21 0xcfc7df465d814e 0x28a456246b1866a 0xf3232ec65d0dc7) (w 0x133c27945078a0e 0x16e40438409121e 0x234c0dd8ac5050e 0xc147df83390492)))))) (q (q (q (q (q (w 0x259435888270cba 0x1a7c7398ac48dcf 0x1ac432e830520da 0x1ac637382e30422) (w 0x1ac419b83411f7d 0x1b9e4b983cc8d63 0x95c32e83050501 0x23d45ff43058d62)) (q (w 0x1ac632e9109070a 0x197435883070501 0x2645358ac48d63 0x3afc1828ec10f22) (w 0x29c18547238cba 0x1ac4391836f0edb 0x353418546b1860a 0x974182827f0062))) (q (q (w 0x1ac4143865d11ea 0x42b44634305814e 0x1ac63258a2e8cbb 0x15ac2c0856b012e) (w 0x33247cc84bc8e47 0x22f418f88a48ee7 0x1e960a688448f0f 0x2fe456865d017d)) (q (w 0x1ef644f81231915 0x1f36490815b1171 0x24ba447cffd1191 0x2dbc1b14909a222) (w 0x433a4b9c73d0fb6 0x27e4814497d9e2e 0x262614e8f0d130b 0x44b24dace891ca1)))) (q (q (q (w 0xe9c78f49d78666 0x289e3638a3b04ae 0x12f452dca131d9d 0x120a558c10114c3) (w 0x120e25e84bf092a 0x2442559ca1d034d 0x2d4c4b44ae38216 0x32025b7c31f15ff)) (q (w 0x75c6f54b85819e 0x313e06a8f8c97fb 0x4e409e842b1625 0x10ae3bb87688273) (w 0x322a3b4c1e30165 0x259a589c10b143a 0x79c40386231dde 0x9ec19d83dd03c6))) (q (q (w 0x2e4453c87629903 0x2ed41598201060e 0x6ec44742018606 0x117a181cffd103a) (w 0x2e462008763887a 0x802656d0571189 0x24c2100c307132a 0x35fc4644995a07e)) (q (w 0x3546797892a9a8f 0x35fe1a085cf19d1 0x35fc1888ec70ca9 0xa9c15a81150682) (w 0xd0c71b46558402 0xce46f74d7f9522 0xa9c1d58edd022a 0x184c7114d81944e))))) (q (q (q (q (w 0x17bc3dc4d9586d6 0x403c74b893b1dae 0x4544428d8b1d2a 0xad41828613052e) (w 0xe1c1b58d95054e 0x17be6c08a2707ae 0x1f943168589127d 0x136449d867d0f92)) (q (w 0x253c410859b0b6a 0x362c74a8ef91cda 0xc0419d8339022a 0xad414b85ef062a) (w 0xc066c08a27054e 0x19d419e8d610ca9 0xc065138d810602 0x28ec4eb82211f11))) (q (q (w 0xcf47028d610b13 0xc2a2f7c3010cea 0x2b122c4c3010b12 0x3bb451d821313e6) (w 0x1624761859f0b3a 0x250a109c5ef0602 0x276c49d8e590c1e 0x26d2180c5990b36)) (q (w 0x84c1808339144e 0x1b1c35c83d68427 0x16267108f888603 0x162418a86431b45) (w 0x162419d8e19218e 0x1afc361851b0602 0xc063638a3515f2 0x299431c850117b9)))) (q (q (q (w 0x15b420145018d8e 0xefc1dc8dd71b26 0xc061098301077a 0xce43e28ceb0d75) (w 0x1adc1dc8d930442 0x100e2ce86c7077a 0x100c2ce8af91c95 0x2b12201c3010426)) (q (w 0xc0420182d90bfe 0xa1404b89a48603 0xc042ff827712ca 0x15b443589248807) (w 0x16262ba879d0e12 0x280c0d78213117a 0xc04489851b1056 0x1b1c20186c31c32))) (q (q (w 0xef6710833b077a 0xc0457c8e471cd9 0x375c7f04403877a 0xc0410983bd0806) (w 0x385c5e98e6c8603 0x38642c443bda0b2 0x6bc0ec882b1226 0x22f45988521077a)) (q (w 0xef6180896d0426 0x106423484730e15 0x2d0c8538b3b0c22 0x15448980f712ae) (w 0xcec5e6830d1d86 0x252481b81ed052e 0xef4425852111fa 0x22f4180896d1662))))))))) (q (q (q (q (q (q (q (q (w 0x100e40281af0426 0x31c24c86290e55 0xe642908d19186a 0x78c72a8e1908d3) (w 0x212c17881af0806 0xc044b68b31077a 0x3862201c213117a 0x11a45974589a0be)) (q (w 0xe6417885891b0e 0x22f4425815112da 0x212c20181b70426 0xef61808b31077a) (w 0x100e80081af20bd 0x2f4c4178e9517a9 0x385c2018469a0b2 0x385c2344589835e))) (q (q (w 0x1f1479086ba88d3 0xce636382210672 0x1c240ad8b3d10c1 0x208426c85750f3a) (w 0x250c4ed8b8e8b33 0xcec7c4859b1cb2 0x221474a85210b32 0x1c2a2ccc3391166)) (q (w 0x184420c8441092a 0x242c5a190a71676 0xa5c1868ec301ee 0x217c41d8055016e) (w 0xccc4f4890711b6 0xaac41c884880ab 0x3dc0d34495852e 0x1c243708495061a)))) (q (q (q (w 0x15d44d1879d08f2 0x56c19980550992 0x25ac1558dc680ab 0x268c59d847901ee) (w 0x154652884d122a 0x32544d48b4102b6 0x1561998301077a 0x3dc24ac4d70619)) (q (w 0x1e74384833312ee 0x1541de8e110aea 0x17be1db83d680ab 0xef42c480550b31) (w 0x2a5a02ac2130602 0xccc27880550bde 0xc041de85890b32 0xccc2f740558426))) (q (q (w 0xc041de85890b32 0x3dc76a45ef8426 0xccc10982ab061a 0x22ec23c88aa8cab) (w 0x17bc4198c170caa 0x1e74384859909e2 0x14842ba87930f06 0xef42c48055117e)) (q (w 0x15483b82130602 0x132445540558426 0x3922ccc213077a 0x193c23d82070dde) (w 0x30145a4811d0c9a 0x1fbc4088f011642 0x3fcc80f81d9062a 0x22c4130817908d2))))) (q (q (q (q (w 0x1ddc3ce86f710a6 0x1e4c45587971302 0x162445f85210aea 0x11a658e8810840f) (w 0x1edc5f080991fa1 0xcec4d483d7070e 0x305c23c88bb08d2 0x1b1c1038833029a)) (q (w 0x1e7438487951152 0x15d43c987831156 0x15445f85210b32 0x84c18083bd0b12) (w 0x9dc3118ac4840f 0x11a61438285045a 0xcec4de8e111671 0x29c140827307ae))) (q (q (w 0xb647a540a7810e 0x1e4c2ba84c90c46 0x29c04389bd12de 0x188a053c469077a) (w 0x2a7c4b3433b85b2 0x1014802898108da 0x407c0ec8705062a 0x148454b8fed1fe6)) (q (w 0xef41808213014e 0x1016234808709e2 0x10145e98db9014d 0x13c42c48055040e) (w 0x18347bd40558602 0x29e72782d9123e 0x81e0d78bd30805 0x29e02a856d014d)))) (q (q (q (w 0x2a5c0f68c531901 0xf747f9856d012e 0x388410387b7070e 0x100e0538c4d067a) (w 0x101645f8fdb1099 0x130409f8f491c1d 0x3ec461a8a83060e 0x37942c686430cb2)) (q (w 0x2a5c0f686231cbe 0x8b4202856d012e 0x1edc1038281010e 0x2ed41c3827304f6) (w 0x31347108ff307ba 0x83c10a8213067a 0x336440d42078806 0x29a201c56d1206))) (q (q (w 0x188c78a80a7840e 0x81c16c8908840f 0x3b0c48440a7814e 0x375c77c833305ba) (w 0xccc1eb80a70426 0x84c0538dd71df2 0xb661998494840f 0x11a623c8521214d)) (q (w 0x40e224ac4c91b0d 0x15b441e45898ada 0x16244b787931b0e 0x162679d8cf10992) (w 0x6bc2c4856d1159 0x81c10983bd00aa 0x3dc72383d7076e 0x3a121dec33305b2)))))) (q (q (q (q (q (w 0x7b47558401010a 0x17340948bc509da 0xef401a8c1b179e 0x2ed416c8211014e) (w 0xf5c175876f076e 0xf7419990750666 0x35fc7c442d98666 0xcce16c80a7067a)) (q (w 0x15419c856d1235 0x81c05382130602 0x375c199405585b2 0x15610980a700aa) (w 0x2c2a053c56b0a49 0x29a103c2431572 0xcdc7e240a783be 0x196c8708c6885b3))) (q (q (w 0x4382180c3370556 0x31f447a43338d0a 0xef64ca8c3a8673 0x132c292c1010979) (w 0x166671e86248b13 0xc3451d82211d31 0x41d456245ef8622 0x1192326c1dd067a)) (q (w 0x2c5a32ac3e907d6 0xfec21e46b9930a 0x16046698a008d7f 0x1bbe72c8a2f1432) (w 0xd94852862909a5 0x1c0c39e8a4f0fb6 0x134e29089bd02b6 0x392a395c33d03b9)))) (q (q (q (w 0x40f40f647b99c42 0x17345e7812914c6 0xbac1db822b061a 0xf5c3b784d7006a) (w 0x774395907507ba 0x1cac1eb8e591c4a 0x8441078e2c905f 0x38b2417ce59105e)) (q (w 0x1a8a41cce590422 0x43b45e786c90666 0x135c175858d13e6 0x9ec41c87b91b26) (w 0x41d441786250c46 0x193472c872b07ae 0xccc2b580548667 0x8ac4eb8e9c80ab))) (q (q (w 0x17bc100830b0442 0x77419e8a911476 0x80418841dd80aa 0x7742b582128403) (w 0x9cc5c2405580aa 0x3a5451e41dda212 0x1a7c5948273040e 0x84e1718243056a)) (q (w 0x23640d491270e05 0x367c1e68835118e 0x80c1f68b3e8457 0x84c63b433383fe) (w 0x84e15a830d0626 0x36c219ec54906a1 0x374c3048351842a 0x806100830a8bdf))))) (q (q (q (q (w 0x413a113c2270682 0x11c471a464d8b3a 0x20d40d987f08e57 0x15b45bf47b98fd2) (w 0x20e634d8b06905f 0x53a03cc65700f1 0xcd45a0485f9b22 0x15262a48cbc90d7)) (q (w 0xcf20cdc1df0335 0x15b40b6433d8d32 0x221634f8cce82db 0x4342455c69f21a9) (w 0x79439149078d3e 0x3c663e80f083cb 0x1042377c56b0ddd 0x932208cbf31552))) (q (q (w 0x86c735424d83f6 0x7de0fb871c8e47 0x142238ec1b521fd 0x17bc30245098b26) (w 0x18161758a2a8bdf 0x11f2062c3e50189 0x85c09b447d87ca 0x57633a815c826f)) (q (w 0x1d20b6c6a102d9 0xfe430240758ada 0xfe634d8df0842f 0xa09bc1d7026d) (w 0x2b9c25d46059732 0x20e40a0863c9287 0x368a41cc3ab0702 0xebc74a494f8992)))) (q (q (q (w 0x11446e149858766 0x17244c284070d82 0x1b024d2c6570b96 0x1edc1ed49a9930a) (w 0xeac76e8ee4936b 0x286670683d693af 0x267e800899f1039 0x3662513c2e10229)) (q (w 0x43044df4a2b9c1a 0x1a40d149bf871e 0x142034c17702e6 0x5ce09f813d03c6) (w 0x22120bbc1d917a5 0x31cc35e41a3876a 0x3b7c5a58ee08d7b 0x28f686e88d6946b))) (q (q (w 0x25923c3c787110d 0x2a0e44e88d3063e 0x19ca548c6c71fed 0x6bc5e94af9895e) (w 0xa3413d8b5e960f 0x2cc618f8c5a965f 0x2b2a5a0c38f2171 0x2d044644acb83e2)) (q (w 0x196c32f896c9693 0x2dfe0a28c2696bf 0xe945c7c85d1521 0xb8c5c74bb5855e) (w 0x22fa5c7c2af05ce 0x29c653888330742 0x6725e2c65f1be9 0xdb44b3406980d2))))))) (q (q (q (q (q (q (w 0x441c1444bcd905a 0x3c1464a8600979f 0x27be1c789ee97ab 0x10242308087221d) (w 0x10ec6414bf396a2 0xbfc50984be9837 0x30ee14b8a28984f 0x2262626cea312d5)) (q (w 0x12b46714c738216 0x11402a80029903 0x33ac73c863c808b 0x5d2641c65f05c2) (w 0x3a54009821b14da 0x320c00781150012 0x342413786d282eb 0xf3c1e6823b0d5e))) (q (q (w 0x18c13181f68437 0x127a031c36506c6 0x9b40c0449f8832 0x1d8437686db01c6) (w 0x62c64940e387e6 0x15ac6ff8a2f0fba 0x9b61cc85e28303 0x41d22f1d05b1601)) (q (w 0x266425f4a6d862a 0x320e23c88809603 0x28ba592cb2507b9 0xd0c7a24c93835e) (w 0x31c66388822997b 0xfa472c8cab1401 0x15ac5994cab958a 0x32ae65585410aa6)))) (q (q (q (w 0x234444d8ae112bd 0x333e5c28a9095c3 0x313e1c18c4f06fd 0x333a669c1b507a1) (w 0x11e443e4ccf8d8e 0x338e76f903299b3 0x33c63ff81b31089 0x11e45f7cbef034d)) (q (w 0x36062e48a009aff 0x3e5a6c3c657166d 0x6d43a34d9589ce 0x2bd23a3d035035a) (w 0x1c0c39e8ecf17d2 0x231a5f4c7050dba 0x1fb26cfc81b063a 0x1fda6d8c889037e))) (q (q (w 0x22426dcc8c7037e 0x8a41004dcb9f4e 0x351464588308453 0x375e0da88469bab) (w 0x1baa6ecc69b1499 0x10c072840b0eaa 0x47408f849b0596 0x300438280c70de6)) (q (w 0x47a021c4cf0356 0x10c382801f0de6 0x133c07e8cdf0356 0xb9c88e401f8646) (w 0x127c2ba40438d8e 0x1d2c3c983cf079a 0xe34381896f0df6 0x30401086e88597))))) (q (q (q (q (w 0x13ec5d9805b0142 0x266c37e878902fe 0xb2c76a8d4501ee 0x16e1c6815109e2) (w 0x16a050c6c71499 0x249405089350a46 0x235c4a4887f11f6 0x15b442588bd00aa)) (q (w 0x22845cc804480b7 0x212c45e814b00b6 0x28676c853280b7 0x3712060c62707fd) (w 0x322425d43ff868e 0x406224dc7771412 0x28dc6c38f1b05c6 0x33c5144533851a))) (q (q (w 0x15642e946fd856e 0x9ec77c45d38d2e 0x2da44494c0185c6 0x371620e84a09913) (w 0x14ca0c5c18b0a79 0xe945ed4533965e 0x92e1258f4897b7 0x378e46981bf1001)) (q (w 0x230c3f882792215 0x1fec13c4de5919a 0x6ec0df87e70fe6 0x1fee3dc89c11bca) (w 0x379623c809d2149 0x23426f5c0471fc9 0x37d64698df18c1a 0x381623c815b09fd)))) (q (q (q (w 0x383e02a8f3910b1 0x209270bc4a50275 0x1182711c90d2252 0x285c51347eb8fd6) (w 0x289e26484b8942f 0x1fdc402872d100d 0xc4c1248e988e5b 0x20aa189c59b0622)) (q (w 0x244c4b489251d52 0x38d60dd882a9c4b 0x209a71bc43d1711 0x2a6a723c7cd2252) (w 0x15b45f54a9b8ada 0x316c4b8897697d7 0x3946260901a9c97 0x84a70bc4ab1c2d))) (q (q (w 0x2cfc62e80d701a6 0x34e47134b3f856a 0x9cc12f8625000a 0x34e61eb8ad1030e) (w 0x233646681b51081 0x42bc7e681e50f71 0x395602a88cd919a 0x6020c6c56b0319)) (q (w 0x42c442087e9035e 0x2d623f4c3c91f9a 0x398a6b3cd67045e 0x8ca72fc5b50492) (w 0xbe017824502ba 0x2c3a122c42d0b71 0x10b63bf87770ea6 0x23424f6c9ed18b5)))))) (q (q (q (q (q (w 0x35c2587c7ff0526 0x25da732ce9b1d2a 0xeec0094e6981fa 0x40344964e6b876e) (w 0x39de1558c5c9ce7 0x39e61398e431ed9 0x396474480571b25 0x3a8e89983da9d3b)) (q (w 0x2b441a78a3b1d39 0x28b405588a09d53 0x1b7478588931062 0x21c0018dd50e0a) (w 0xa041428315043a 0x16f402a82571476 0x3a8c0ec81af0c4a 0x1d12055cea91cb2))) (q (q (w 0x1d1627886a5152e 0xe1c3a28d451bb5 0x92471783d7010e 0x7640558e9d1d92) (w 0x189472c8ea3035e 0x1d1678181a68157 0x3f417e4ea9828a 0x874117880d10a2)) (q (w 0x20345bb879e9d57 0xa1c04d81611f5e 0x25bc36e87931d56 0xc540b08ea90e0a) (w 0x2036124835b13e6 0x203429087291489 0x2f1c1bf8bed02c2 0xd6426b835b13e6)))) (q (q (q (w 0xf5c12480550156 0x203635286250752 0xa4c6c4d91319 0x24d449980fd1d72) (w 0xa5bbc893103a 0x26344148645129e 0x38643bd4ea98a42 0x22844b480fd0006)) (q (w 0x2ddc2908ea91056 0xf5c18a880d0d3e 0x16f402a81ed0752 0x2ae0d780ab0c4a) (w 0x61c1eb825721dd 0x2ac56885c31d12 0x2ae3128e5900aa 0x2c9c2fb82491b25))) (q (q (w 0x24ca2fbce5907ba 0x31d442e87051ad2 0x207449a8a85148a 0xa406c83f1126) (w 0x212c4b4897d08f2 0x2916754882b1142 0x28525bbcbb516b5 0x203407e8281043a)) (q (w 0x2914449881d150a 0x27cc1738d2516ee 0x396402a90ef1b26 0x78c89781af0b7a) (w 0x17dc1e983150156 0x1a9427886250492 0xd6c2e18f6c901b 0x78c02a880d04ae))))) (q (q (q (q (w 0x203631285f70156 0xf5c74480971c5d 0x18942fb80ab101a 0x91c71340ab9cb2) (w 0x3db4139825f13e6 0x20745698934901b 0x3dc0b94a459126 0x35ac77e88110982)) (q (w 0x221c4578833219e 0x21c4de417380aa 0x56c1b3824f050a 0x1c24370879902e6) (w 0x17b435787e30fc2 0xe1c72e86231df6 0xba42e283dd035e 0x28646c983b7152e))) (q (q (w 0x18944068ec91cb2 0x1a941eb80550156 0x14778417389e2 0x170c73c818704be) (w 0xf5c312817315a2 0x3db20b9c0ab00aa 0x170c87782e99b42 0x5ce0b98e5900aa)) (q (w 0x1844140822d12ad 0x69c04580de8fc3 0xed4745480d8356 0x38d468f88049433) (w 0x155c6014b77947a 0x35a63068962976b 0x415251fc69b147d 0x6540a14da18d42)))) (q (q (q (w 0xc7c871879c9cf3 0x434488889f1e8e 0x2d4c4b48d031052 0x25ac49188d50a42) (w 0x1a6c350838720ca 0x34f4067838506fa 0xdc44b187811a9a 0x3dc47c89550c1a)) (q (w 0x425c0e74d0392ba 0x21244b4889f063e 0xbac7a08ec312d6 0x353455c8ed3075a) (w 0x2a243c080cf11f2 0x362c1b9906511aa 0x32447a34ea984ae 0x244457f8c918992))) (q (q (w 0x38e435089230a42 0x362c7698ea912d6 0x255430689631d92 0x340c12b895d01ee) (w 0x33c47c8d4d0246 0x2bfe55b8a890f02 0xa24681d01d08c5 0x17b462686ae9d53)) (q (w 0x1c0c3ed862300e6 0x258c75480870356 0x25ac4aa860d1a7a 0xdf434d86a1070e) (w 0x3dc0918947070a 0x33c47c8d4d12ba 0x13ba626ca890f02 0x16042008ea98252)))))))) (q (q (q (q (q (q (w 0x188c3058ab51792 0x3aae623827f1ae2 0x170c2c08ea90af9 0x10f43128401089a) (w 0x258c6238eab08c2 0x2bfc49989550c1a 0x95c544895d0b1e 0x1b24350869b189a)) (q (w 0xc8c17e4aff956e 0x18347648962989b 0x3aa612b895d1b16 0x3aae81489f91fb5) (w 0x1d0c36f8ae3162d 0x93c1168367113e 0xe640d78285050e 0x25ac42489550296))) (q (q (w 0x1c7c3d84ebf9176 0x1ec2ef82550bf6 0x5fc357826700b2 0xc8c07e803e84ab) (w 0x94c4b488290982 0x25545a981e71792 0x14dc29a893312ba 0x65c4b182550a36)) (q (w 0x23dc43d80971006 0x1bcc3ed86fb128a 0x1c0c39e83670e0a 0x227c7ed83990296) (w 0x25ac424808700aa 0x170c4b4403f835e 0x27143128955063e 0x1e0414980b512c6)))) (q (q (q (w 0x8ec04b80991006 0xf3c1e68263058e 0xa04019803f11aa 0x1cf43a58367049e) (w 0x3f6c755870312de 0x25140a58ebf010e 0x22ec4248399035e 0x1664231403392d6)) (q (w 0x1ec21b403f850e 0xd9c27e826700b2 0x1bec39e8a4f02fe 0x1ee267852480b3) (w 0xca129c34905dd 0x251c6c58e891c42 0x136462a425587a6 0x20a40f089331592))) (q (q (w 0x43bc09583db12d2 0x212402a83d7113e 0xe1c1c7839911aa 0x1cf44c0879306ce) (w 0x251c381870512de 0xb1e2b58dfc84cf 0x6a221bc1e10065 0x15ac3584525810e)) (q (w 0x251c60185250a6f 0x1a941af84370b33 0x1ac61b387430dbe 0x10dc358838707b5) (w 0x2b0a21bc6a506be 0xa2c010808901f2 0x200c0d481a71a22 0xcc0ed81df1052))))) (q (q (q (q (w 0xd7c4a288f710f6 0x41d45b7889e8043 0x8ec010859881f3 0x1cec36f874b079a) (w 0x2b641c783670e86 0x86352843711aa 0x285221bcae3034d 0xd6407e8bcb08de)) (q (w 0x3fcc0bb83151052 0x14941338215041e 0x258c02a889f06be 0x2f2c1ac446f832e) (w 0x8547f9817704ee 0x99c21b459980aa 0xa1c14282250b32 0x258c02a889f08de))) (q (q (w 0x1b7c2924267832e 0xd9c1e387430f6e 0xcc1cc83db164e 0x1a941af82671092) (w 0x18744b1426792aa 0x8b46988968878f 0x11be13b89551796 0x1ae12f806b00e9)) (q (w 0x110413785dd0f59 0x2d842908d090d5e 0x248a03ac3cd0476 0x1854237807500d6) (w 0xf341438285078e 0x1e243a587d90a4a 0xd9c3a1873b0dbe 0x99c46a8ad9071e)))) (q (q (q (w 0xd7c43d80211266 0xc5407c89548043 0x1b7c21b406b879a 0x1ac46a8055113e) (w 0xd9c3a1873b0e96 0x8b421b889e80d7 0x1b0203ace5d12aa 0x2ccc60f86690d8e)) (q (w 0x16c42e28d8b080e 0x25542ff85fd048e 0x188c3128e5d1982 0xe1c47c894714ea) (w 0x4ac36e8c2081f3 0x1d46da821d0e0a 0xc5402a889f1cba 0xe1c07c88d507ae))) (q (q (w 0x25ac1af806b00eb 0x83c54640218042 0x3e63638cdc80d7 0x56c42480731175) (w 0x1e02133c947029a 0x25547548729055a 0x9be54483830702 0x25521e3cea912a9)) (q (w 0x99c1d683c71a7a 0x21240a286c704de 0x1d5c0ad88bb029a 0x147c20a865284cf) (w 0x3d1c5b88d6b0a3a 0x18944b485bd0992 0x1e4c01688f716a6 0x2e64382896f1302)))))) (q (q (q (q (q (w 0x8b44b1889f0216 0x163c4ae8ef50c1a 0x24cc4918911005a 0x2554133856b0ada) (w 0x25a41a48f96805b 0x15bc2608e1f0992 0x11be16d8a2884cf 0xa14292c0870f79)) (q (w 0x7646214599805a 0x1ac61168c668cd3 0x1c7e1438e3d08c5 0x362a292c02d0a49) (w 0x8b408b4757964e 0x1eb6394800d1c4e 0x312c09481250b15 0x9cc13a81a10332))) (q (q (w 0x1eb43c0825f01ce 0x52c0ad88491246 0x251c57f88bb0042 0x1ca4016812311f2) (w 0x2574306896312aa 0x2bf46254125849e 0x9d40ad81a11246 0x97c010827304ee)) (q (w 0x48c47c89471176 0x32423d6c24f005a 0x25a429089110216 0x25ac5a9889f1246) (w 0x9bc7698a290d42 0x1eb41e38073055a 0xb4091894701ce 0x257430689631d92)))) (q (q (q (w 0x25543948781024a 0x99c5d0849484df 0x11c44b489110216 0x36c4b58b53113e) (w 0xab40748ed31452 0x258c0168123078e 0x1e04092895d0c1a 0x9bc42489550e52)) (q (w 0x22ec0a58020824b 0x48c1378849024a 0x25743068963005a 0x4960168975049e) (w 0xb4137cd03050d 0x25544ae860d12c6 0x16dc582889e8f5b 0x1c142048981221a))) (q (q (w 0x21c13f81ab09e6 0x3fc5a989690f5a 0x15bc01681231c3e 0x257430689630b1e) (w 0x49448889551052 0x1acc7358032824b 0x1b241ee86231d12 0x3c2c46a831507ae)) (q (w 0x260401689471f72 0x87438289110dba 0x8b444f87290f02 0x1ef448846b38b7a) (w 0x25a4764802d0d66 0x3ccc142808716a6 0x258c4aa8281045a 0x287a359c95d0c1a))))) (q (q (q (q (w 0x10242cc84c90216 0x227c35985b31222 0x2d4c4b48281045a 0x25544ae860d12c6) (w 0x49609285998b1e 0x248c4b582671ad5 0x22ec0b58a39078e 0x24442cc824f0042)) (q (w 0x227c21b896f0f26 0x1e0406780d51452 0xb40918d010e52 0x258c4aa8125028a) (w 0x4052092c95d0c1a 0x1902133c7051436 0x10de1c78a430a5a 0xf343a5896f1359))) (q (q (w 0x24440168123063e 0xee40198b268a5b 0x1894292871e8b33 0x1d2c306896f12c6) (w 0x2574488802d1e1e 0x9e44244641913e 0x23e44a3896f162e 0x494499802d0246)) (q (w 0x25a46ca8d688d67 0x1d2c62d8315063e 0x42c32088290d66 0x24cc0168123113e) (w 0xe3c4ae8911024a 0x97c53e8d688c83 0x190411682811c4e 0x14b2320c35f12ba)))) (q (q (q (w 0xb4091815b00ea 0x25a4320896b06be 0x1d60cb896316a6 0x25ac03a8cc11245) (w 0x394c44f40758c82 0xd7c0cb896300ea 0x1d2c66286d480eb 0x25bc147828b1302)) (q (w 0x1cc453f88030e0a 0xc7c04380970a4a 0x1ac444f871f0216 0x2a242de8781016a) (w 0x251443d86250e52 0x1d445d8aff0246 0x24445a98969005a 0x276c75a831280eb))) (q (q (w 0x1d46b44197845a 0x166412a407592ba 0xf741eb8e8903c2 0x9560928933128e) (w 0x248c12b86a1040d 0x251c0a5814d1176 0x2f4c3ab4525828a 0xa14292884903c2)) (q (w 0x1ccc36f87bd010e 0x95418a8f0b142a 0xb4091821d044a 0x244408581251266) (w 0x1d446a8055113e 0xa4b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491030),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,20106642457449452346293630597637218318),(16,73148903930771389005692954),(19,103375185313602399407587400),(21,136904701649097),(22,16242172018),(23,8486502164842085818465),(25,9298248986524824862834),(26,136904768463029),(27,720658963239075975),(31,132506050805902),(33,1139533316036698293),(34,1523798),(36,1126006572424061101),(39,75868507909532171591950481),(42,1581239),(43,106115490029721),(44,69288159443515199456957103638206169105),(45,86447346691911527884062752),(49,6368939089060312379133258705018920),(50,156547503123621811077211596800598703620128),(52,544759510679549847462585991314),(53,15637889193),(54,1085491220154171552),(55,1121529913448865973),(56,14564114486),(57,1026924631440031901),(58,133056410042433),(60,1139547611231699154),(61,12618117929805699014681),(70,132505983983810),(71,11409694859),(72,720662261773983880),(73,87971199066247),(78,104878779481598909382877239),(80,8412557571358731739286),(82,75264192533143952200892568),(83,9187505493130475708561),(84,2398328957551801221134),(85,8892339555959957332059),(86,67706930227349846402121864),(91,309515236545801054768156917789),(92,86448526675474819022266387),(94,626472924476817976968210743453),(95,96722109214379864847237176),(96,9298280541962477576307),(97,282270278373146871828672757766),(98,2028471242300489109506482273075206),(111,14351864159359312551942),(112,13651113095330942828587),(113,14262188209865131906935425040910566144882255701114243992715282),(120,9224493565668645888173),(122,534854175943384603354314457224),(124,9335174020214560358581),(125,1359887),(129,136902151209141),(137,12215058583),(138,1026919683100868776),(144,777520040665260331767880409138),(145,133055806062625),(146,16241279073),(149,8929093428119875035250),(155,68009235523284539739938961),(156,4624936620792319960538468557439124),(160,14832787611),(163,15089733908563463725062),(164,6899906541816393212058),(167,1139547611097399488),(174,8486502173637977514081),(175,1825580289944514897476308764278790),(182,133055605334155),(183,9224371956381663051932),(185,75264524651116065562009691),(186,42041906570806653380146518273071349928),(187,106114483200153),(192,1026944420837269649),(194,1094498969231777973),(195,126456052400296),(196,69823878797961974422978702),(197,564568668182836512899311280273),(198,9335079445720152088721),(203,1040455771287380118),(205,8301958157414907936913),(209,9335146982671662686342),(226,873791246241448070),(229,11806208973588706598929),(231,4612122915974116999197),(234,704545),(238,9224214310602019102867),(242,125359426314385),(247,6899906537418346700947),(251,32040223802813787805122570),(253,1080949682677350433),(254,873790146729820294),(255,873792345753075846),(256,102816686727334),(257,124804368777350),(259,619038935314323715380433182874),(260,14351864157160289263626),(261,873793445264703622),(262,873797843311214726),(265,1094477526070411414),(267,544759813944144032382082695302),(269,64475265903537215234865257122017591328),(271,1324114368224616454),(273,1384583),(275,1121499123834757255),(276,1040434330609311913),(277,2810234217761501866980157620779959597794541582),(280,127558852468871),(281,1035927981128999046),(288,931039717331005828323848421448),(290,1040442028130091145),(293,128102769434758),(294,10552618576337484054640),(297,75264635128894884081246356),(298,1089977225045147762),(301,68916999808162835058630795),(303,102266125508746),(307,10589430975497790742550),(308,1414190210337841178),(310,63145348290970494991996903881921765402),(311,132506655113358),(312,1116998272919207993),(316,8412728729586524987545),(321,11408826383),(326,1139547611231649980),(330,1126002723596443675),(333,1121502422235349149),(336,1338782651207984607975840436797446),(337,11289920813158069854226),(338,11289920815357093109778),(340,828762948898177171),(349,950361788171845811),(350,1089973376620331187),(351,1089971177462849682),(352,9335174024610325127337),(353,11843327642267988451354),(355,123709823656089),(357,390660774542806199975480254115423709274138),(361,14020088496554242416693),(363,123314123386405015691821122),(364,9187573055923462529205),(368,1139548159443640499),(372,1085495618737455277),(379,1035949974717407436),(384,9187573047676252905653),(385,123158188458017),(386,131953946189936),(393,8597025012095827361942),(409,73449143448125039587704966),(412,136904701403248),(413,132506654793901),(414,139104463053005),(424,9335142475223409205418),(427,1116998273120780440),(429,1116994424628682904),(438,15201202550773226414105),(440,15503540359),(461,76473782584190411304509612),(465,73753441141054426192502965),(478,22838639477649073052101332000880855183920386539542),(483,1089973926241853554),(504,277328793864097631546246447120),(505,14794739153262386675778),(508,9335174030658108874934),(511,1121502422638174368),(513,10552541996447690915854),(514,86447494099214436525146126),(517,1468229558448218118),(520,126458737000587),(533,15237447501882203758617),(534,849264650346164774728439889952),(535,9335133469124001595504),(538,1558304301049856011),(539,528139004677211781937263213393462801203217),(542,119860459298954),(553,15436529718),(556,819754099772031030),(564,309519770017737215012013080598),(567,1040433231030558870),(571,1013416031648391321),(574,2332724718724998253256490438705158),(575,12470404365078758055954),(576,76473708765686720051503289),(577,846853145309220564801958363154),(581,1094498968963309715),(582,133055538430163),(583,119860996235410),(584,133055135768722),(585,133055538421906),(586,106390084357094681826557981),(589,1022573837773095336522956595222),(590,106115490029747),(591,3166841946426044110890936057734487742502641690),(592,16617236399593237087901235419493253126),(602,8154420235271450837128),(616,1012721392766761445256486690830),(617,309519770017737200168606105614),(619,12953493683),(621,75264044999739702894657693),(622,9187505493132019597506),(623,8412728726838417309849),(625,8855279414832968810608),(628,9224245838549129420943),(633,3247018808625516978190),(640,1099011914909606109),(643,29233222134314316329596799643072931738253458063370),(644,277330306866150144393750085666),(646,130305886830734),(647,9224371956933029609619),(651,9224385467731911786650),(658,133056410476658),(663,123314123386407213708361757),(665,1139547611231650008),(667,1026944424930967694),(668,940939006552453628518105317402),(670,8412728729038447247554),(671,1126032962850873549),(676,9335169527061702992077),(680,8412728729037172129949),(686,41875225666782005104206695762565955729),(687,9187528014429160341600),(688,1135030266232520860),(689,1094477526070509718),(700,213862125977699),(701,4125806661722910743014263376384913609589063714),(708,12618009843414642122777),(709,1085494518286459016),(710,1884387),(711,1982691),(721,15503646862),(726,7416487435122425118868),(735,227051298832406),(736,13282160193960348811304),(744,7870367244415686452791706793541649),(745,1139544310683238557),(746,1080992019110232232),(747,1117020816129196200),(748,1117024664621220008),(749,1032517559593413686697973481531),(752,1032479775976032704315389599826),(753,5050916747929848845426132696760514),(759,8929305125891811532982),(760,1121528812595069101),(762,37783101318056363772248104),(763,1085495616254468256),(765,13429734148749316948012),(768,123155772473377),(769,1139533315029967005),(770,1288129552677339162),(771,138554573168812),(772,131957301805228),(773,138554371711148),(777,12282314921),(783,76473561128674390548431036),(791,13651694059681800183858),(794,779210707002597518),(795,12685099174),(805,1026942775663992974),(806,130304208887976),(808,13724918087124272185396),(809,62476231120297846563851675032787419202),(810,14899765390),(814,981890282352754721),(820,106114214764697),(821,1135043461982863577),(822,1135043461982863540),(823,1117027414004367540),(824,1135041812513849524),(825,1135043461982617780),(833,238055407747094),(842,1040455771153162409),(856,1040434330541932691),(858,12483657894),(860,4611951758295341178902),(861,106664977424550),(862,1139548161054572717),(863,119860392173706),(869,14351864145614343323654),(870,1445703312900284466),(871,123617277192009961460531234),(872,131956831649820),(873,14315123789751604543522),(874,2312442300355490579888528234397714),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,3449143),(879,3514655),(880,3547451),(881,131953677713558),(882,123315045737123898500644930),(883,2398346976348357214230),(884,19948530483311984024567814),(887,1139543211976966304),(889,3449113),(890,3514649),(891,3547417),(892,1067475719784079514),(893,3416349),(894,1094501715326230675),(895,3547421),(896,127558852821161),(899,9150593972441799458873),(900,3547423),(901,32040223946946570214768650),(902,309521584107469935555471933472),(903,6863017558368784269427),(904,14499591248083033849922),(905,106664977424553),(906,136355616710823),(907,3186983),(908,3285287),(910,2398342468350481932302),(911,128108004294798),(912,14698463371),(913,1026919682631073934),(914,3186995),(916,1892487),(917,1860102650487038007),(918,7505115550092362133623752429551632),(920,2066283061724913516558),(922,3547447),(923,2434136759790973803798492227059736),(925,3383611),(926,3416379),(928,8191345260711358758966),(930,1288129559186898970),(931,5801308944723272096581231774482446),(932,80273610948675),(937,3547457),(938,3187015),(940,14647165200672710262850),(941,13288718411),(942,14942313105852063088706),(943,80273610948709),(944,15052993570294320398402),(945,981896882241519754),(948,869278850453962888),(949,34760528465067011962527794),(950,131953744863410),(951,103916131229862),(952,3187027),(953,103371201177185291808202822),(955,3383639),(957,284755528881373903497283764246),(958,3514711),(961,3383643),(962,1292583126337929242),(963,9150449853955188408377),(964,3514715),(967,15503999111),(968,1080944184179867760),(972,3514721),(973,702641815480746012),(975,1116972981198831736),(976,96722588838731325175726112),(978,85769021251611),(980,3416427),(981,6490985149463174725240367836741664),(985,80273610948714),(986,136355079839911),(987,12684992654),(988,105563586428961),(989,3416435),(990,86447125326476841899974670),(994,1089973376754573481),(995,122059213955211),(998,1080983769819512859),(999,3210003717241516040217),(1002,436896997308579865),(1003,123708817064096),(1005,3416445),(1006,1013431976714248337),(1008,1116993324311314539),(1010,3383667),(1012,85766269313052),(1013,76171477306276166877380750),(1021,122058676764705),(1029,132503232143528),(1030,963203791195364248659031146513),(1040,810742502202212376),(1047,14698029195),(1052,76473782561674062770692274),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1069,16980533470),(1070,1099011912359174291),(1071,139104932995288),(1072,98967590600790),(1074,981864992377716826),(1076,1008886590141939808),(1077,100617461899411),(1078,1126021967399051459),(1080,1013431975707672733),(1082,11806208973589243494429),(1084,16175046861),(1086,3394610782210772647950),(1088,4464634531228745654297),(1090,8965991421517195616390),(1095,1008911879848329249),(1109,73449401725068868234485894),(1113,837768498281513018),(1126,12886179873),(1139,15436832973),(1140,10588976090494949449784),(1155,8966144543904526303386),(1156,15436873824),(1165,981883686357368922),(1185,344407298161287724538416036308078697906198),(1191,36574286124867380379582496),(1194,16242229362),(1207,3383583),(1208,2629919),(1209,126035128903319903525101618),(1210,14899568779),(1211,1288079525166710806),(1212,708176663915671775896394014742),(1213,14899822737),(1214,4612095891077146583065),(1215,1072123478535466805773294043161),(1216,3449209),(1217,4464621020978478514208),(1218,1139535512979595432),(1219,1008908577555570715),(1220,4612203964823819755545),(1221,188568391827470),(1222,309521583664748077784295014425),(1223,1035947773545725979),(1224,2892063),(1225,3088695),(1226,1080987066072694873),(1227,594245071879327059109264850984),(1228,14899822663),(1229,1059731987518848873676346228762),(1230,74962256293719262832951494),(1231,123155772538913),(1232,309521584070549424160954171448),(1233,29319845736440270149648410),(1234,344407298749779704242774392327776813727931),(1235,1117024664016781432),(1236,76473782561665268489609384),(1237,8855419025868775497821),(1238,10551947485560669921312),(1239,86441775180671684853588023),(1240,8855301932278463569979),(1241,67100622273804803150331930),(1242,106114483224718),(1243,14898749455),(1244,828762947153240211),(1245,16108011627),(1246,1288079525166710798),(1247,619043466498354643795309977614),(1248,123158188392481),(1249,8965991420966902775942),(1250,282280554095039643588122443794),(1251,10551947485560401297437),(1252,1135043461982617785),(1253,1288082823433101326),(1254,1139548161054187691),(1255,2629947),(1256,1445688469694595114),(1257,123708011520153),(1258,8154325639884241059904),(1259,9334921798841533825192),(1260,168796671290074395025922142542957067337753),(1261,127558852821175),(1262,68311392898444387619962934),(1263,9335178538109382574258),(1264,2398346971950310670350),(1265,7121285487298574753916),(1266,309521584070576447957808676896),(1267,1139513522008596634),(1268,80273610948694),(1269,9298010295746184970396),(1270,13023964301730452537376),(1271,37782916774043986778521632),(1272,309521584070549411513952895005),(1273,9298276038363789492392),(1274,35063091961364546388115530),(1275,65288746582760457151651976),(1276,2580767),(1277,4612208486017445404701),(1278,1134987379708313724),(1279,9335079445720152146073),(1280,9335079445721964413122),(1281,139101174341792),(1282,15503646890),(1283,139103322202272),(1284,3383607),(1285,36574286084320138514333728),(1286,1445703312900284454),(1287,19647073926779507122053142),(1288,66497856833787026402869393),(1289,2810167),(1290,2066283055127843782678),(1291,9335178522162168692904),(1292,9335146978823103660189),(1293,3449175),(1294,1292580927314640918),(1296,3088727),(1297,2547999),(1298,1292563332980850710),(1299,12618117935304398225478),(1300,127005875388566),(1301,1126032411014422701),(1302,1117015865104736310),(1303,15101264032),(1304,14315123807345938333762),(1305,619028659481759493526752960646),(1306,65892212823396703455674382),(1307,1139547611231617208),(1308,16980361403),(1309,106115422945453),(1310,1117015865776078881),(1311,1139516821147631770),(1312,1004406083547447435),(1313,29319845722916825407553568),(1314,614085966046746482738434072614),(1315,34758831188952601950732314),(1316,1139547611231699122),(1317,16980361435),(1318,2048225),(1319,3416411),(1320,2842967),(1321,1544785255830536218),(1322,9298280537558256320614),(1323,12765664863547799822362),(1324,1139547611231748312),(1325,12654984380961251581974),(1326,16980517069),(1327,132506654916777),(1328,284752808613717738307371589654),(1329,126457260597382),(1330,1126033512673812693),(1331,119861331779735),(1332,127005874790471),(1333,127005875323022),(1334,15503646777),(1335,8486484121853924925523),(1336,1135009371148263485),(1337,8486340029205837258813),(1339,9261130318940826394688),(1340,15503745190),(1341,9224218816401206624403),(1343,2398328957551801188366),(1344,12953518113),(1345,9150666030035837517881),(1346,1008926173768187931),(1347,76171551124784806201295058),(1348,1532043),(1349,1966183),(1351,1035930179346415643),(1352,67405658070711260083880082),(1353,842274297670213779),(1354,16175014089),(1355,1135030266030686301),(1356,76473708765680674818171053),(1357,127008291086471),(1358,1974377),(1359,1693485959163347000),(1360,287236849089221411937397956634),(1361,15201202550773159305241),(1362,16174751913),(1363,1080983767000817754),(1364,1818819),(1365,37783211994006760236449824),(1366,37783211921949166198521888),(1367,3039543),(1368,284752808613717738307371589657),(1369,3210102802479961030678),(1370,138554371571884),(1371,14899404935),(1372,1126002723596443802),(1373,37783396497499936803749944),(1374,869297543762387097),(1375,571983612040409045366091284506),(1376,9150598492536517689496),(1378,1966310),(1379,13872496542212319518776),(1380,13872496542762679066649),(1381,37222278560237887437003879249375002760),(1382,455612715245090992391564951686),(1383,1116998267818156087),(1384,16712081577),(1385,4464580488031405129753),(1386,14899560583),(1387,9335174031210079535316),(1389,9298028310144627318940),(1390,14020088512500852293692),(1391,309521584070553912365539541018),(1392,96723216019022085041291296),(1394,9529810983),(1395,6957492967278382196123699555794976),(1396,1116999922856960055),(1397,11806461178467179749408),(1398,9187505493132153921739),(1399,9150404801458388541468),(1400,19647258430258388293386262),(1401,1139548157295632477),(1402,11585073225236054728730),(1403,134706416476306),(1404,1135043461982658740),(1405,127008492822670),(1408,12618572856591123103766),(1409,9298276025712023183453),(1411,106114483200033),(1412,1396207697464320022),(1413,1026919682631098536),(1414,132506655146185),(1415,864770300876505137),(1416,7084252354570109820987),(1417,3210102802481504583694),(1418,136354877866091),(1419,1288061931168702486),(1420,1974381),(1421,1116998273120706712),(1422,1288079527045734425),(1423,14899962043),(1424,13872496542762007986201),(1425,113643639274792352479641625),(1426,9150670534185221095576),(1427,12953493664),(1428,1094477526070542490),(1429,9224241334398806737050),(1430,1139540462862303419),(1431,1139547611231649965),(1432,96718677800160054364004384),(1433,122060422086854),(1434,100616656593031),(1435,136905573990569),(1436,1292586425544015904),(1437,436899197539819542),(1438,1288077324331466777),(1439,9224466535823672041655),(1440,4611978784842451206169),(1441,3394610777814538125334),(1442,37781330205426611501801486),(1443,123709823656081),(1444,554655170651310261786093240345),(1445,1292566082363932698),(1446,5132068675008003042503825859084482),(1447,11806479192865420607517),(1448,15101149382),(1449,16712081639),(1450,869298094524833945),(1451,13873036977466138697753),(1452,9150666051479267491982),(1453,16309272763),(1454,85772108693537),(1455,1103515511516266616),(1456,12765709902292852490266),(1457,32039338462675541940060166),(1458,1099011914909311159),(1459,1396214294534086678),(1460,3209985700644520198170),(1461,2066283061724913549334),(1462,3247018815222586720270),(1464,3247018808625516986390),(1465,3247018808627060539418),(1466,1085494518957400233),(1467,41210692808426042070091685833193299984),(1468,10588994101595125514272),(1469,869297544769020057),(1470,1139516820946133145),(1471,1558361479949549659),(1472,157239759601686),(1473,9335079445720152416409),(1474,1126003273486229651),(1475,1116992773347090489),(1476,14899822727),(1477,1121530462130856089),(1478,67100622278310050165686294),(1479,73450471771333132344008860),(1480,981901830043844746),(1481,123709958094937),(1482,1544764912113598486),(1483,12987485177736650776608),(1484,1288077325875019802),(1485,1067476821644869837),(1486,2515308503280075497729613917339700),(1487,1292599619347955737),(1489,116010826260627),(1490,9335174030110903435433),(1491,126453636219014),(1492,123617129618052973334986786),(1493,1126034609567867034),(1494,1121530463808970968),(1495,1080992019110232231),(1496,9224493566766748197045),(1497,1558296054712582203),(1498,139103321718941),(1499,2048219),(1500,1121530461929537689),(1501,8929264587446643253417),(1502,1396163716999209010),(1503,73752592536779443454320793),(1504,1697892797673570336),(1505,12953518141),(1506,9335178534809303949469),(1507,9224241334399142174874),(1508,15101296856),(1510,1020138760306157779444352876609),(1511,873796745410429074),(1512,4612172457219889520669),(1513,106114483224733),(1514,1008912431550955553),(1515,940929335145937252125610827802),(1516,27506309415048039130251290),(1517,9224466517679649759402),(1518,9224471048769685373140),(1519,1013431975707648145),(1520,8458383848191200402402953375744026),(1521,297140974714950986839901093940),(1522,37782879880561336984756250),(1523,18943527341844850648433164718503567378),(1524,86747548518508491603918870),(1525,1990875),(1526,1126003273486278795),(1527,3394610782210772647958),(1528,37783396492986989851140125),(1529,68010268617466577105928214),(1530,2398342472748729868310),(1531,114852565067372739238002739),(1532,34758794281953104350101526),(1533,9335178535359059812509),(1534,65289410557456870878118033),(1535,106664037671058),(1536,8744765601171123798112),(1537,15101296800),(1538,1540297598853333017),(1539,277331515939597768003812868140),(1540,13651113095330674655303),(1541,7626953570371634206016490371997718),(1542,1288077323928805393),(1543,10589516532345838510105),(1544,157240564908054),(1545,136903694680181),(1546,114857140314784724117061689),(1547,1558314196654506013),(1548,76473782579687914410311892),(1549,75566276441131462197223563),(1550,127008760471591),(1551,9335079443521531822237),(1553,63140865388219903370051416335550316610),(1554,9039909001651069100186),(1555,26297162157928486757777430),(1556,139101174235293),(1557,111838699131638170830815282),(1558,106115489833105),(1559,2515266406971510306941989988876316),(1560,1819510327235371014),(1561,37783211944481459865616416),(1562,37783211944482009621430304),(1563,299610809352780439751368302624),(1564,127008761258150),(1565,127005875159091),(1566,1089975025887764626),(1567,75566792792319196128297106),(1568,1004406083547275403),(1569,106114214789273),(1570,1139516820744831129),(1571,16175128777),(1572,1094477526137757862),(1573,8412710713539151020189),(1574,11437526291493953937430),(1575,75565907353110006476275855),(1576,8929174493463661822102),(1577,710652844971044110869247524896),(1579,136904701657289),(1580,9187505488733100589209),(1581,11806479192865622130720),(1582,9224466535823671967890),(1583,11806479192865622065184),(1584,1139547610493149365),(1585,1139547609687875765),(1586,75566792796825545340256426),(1587,842273746773524627),(1588,1121529912375042229),(1589,8228090130622240235674),(1590,623997044361322215168565248160),(1591,1121523865061089449),(1592,15436283928),(1593,1035927976699158551),(1594,1288059731944095769),(1595,1094478076094898330),(1596,1121529911972421813),(1597,9335178535360469106861),(1598,136905372786883),(1599,1292580925569687590),(1600,72846340947973834647601346),(1601,36574286205931623916429337),(1602,1008927827197239452),(1603,37783396492999085485940824),(1604,554652147266809534891753209882),(1605,1288077325875019790),(1606,68915671624575129729958038),(1607,76473561164692741804105885),(1609,15101263905),(1610,106115020071065),(1611,1950108670390173718),(1612,517249969341432039186687935647780430217282),(1613,9224493566767822184658),(1614,16712081609),(1615,9187564041576107311298),(1616,136354476007629),(1617,16174915757),(1618,1135030259722166361),(1619,132506990731433),(1620,1094477525197996179),(1621,139103657795805),(1622,103371201222221288081719318),(1623,1666430276136091730),(1624,1094478076094660755),(1625,12550774929),(1626,67103500542408131869884559),(1627,309519768837001462063827255318),(1628,127008761110663),(1629,34760233285634986286137366),(1630,1121530462734835865),(1631,1121523315305160857),(1632,2072795),(1633,626472622208523625060424384684),(1635,12618090910408166268950),(1636,12618090910408166268998),(1637,22951780374),(1638,309521584070535900715876286496),(1639,67405658070711260083880087),(1640,34759975017706602023297038),(1641,1441187618644951069),(1642,27808651550416138681237526),(1643,4612095886679368613917),(1644,34760011924705548324519950),(1645,1139547609419407541),(1647,2066283061724913541134),(1648,16107405340),(1649,119859250954267),(1650,1121529364297031849),(1651,139103322202328),(1652,9298280542513306992820),(1653,137455330025667),(1654,1126033512673271955),(1655,5387097863744826253409),(1656,85771571511329),(1657,116009685147786),(1658,1008906379672862737),(1659,1080963975791517750),(1660,1288108114616516637),(1661,9297978754048064987190),(1662,14020088505352482938909),(1663,16643981415),(1664,1269899),(1666,15089733922307694616582),(1667,132506051100870),(1668,114859759342597481028821024),(1669,1392785),(1670,14942272563556993163270),(1671,68917073752784910211891357),(1672,11806208973589042167833),(1673,1126002723327918234),(1674,1126033512673779925),(1675,13651153631026661310546),(1676,29319808829438023770046493),(1677,16107618358),(1678,12214657078),(1679,68917073752772812697968785),(1680,132506051100743),(1681,8486398574354611904646),(1682,15503335559),(1683,14698496142),(1684,14698496139),(1685,119861331779730),(1686,8892371098201793134792),(1687,8117409665079062012051),(1689,1360017),(1690,7121294492848293650486),(1691,8117414157133615882380),(1692,75264524637588223780389046),(1693,1121529913046163637),(1694,15503540393),(1695,1126003273486385299),(1696,544755278406032920444406988938),(1697,869296444452053046),(1698,1288079523354746894),(1699,8265006121920630620221),(1700,5111736709112541453140393948839968),(1701,571996609764109550677930729494),(1702,873796744135131270),(1703,1126033510593151158),(1704,125909115338785),(1705,9224462010781151740043),(1706,127005942538390),(1707,873778601589293190),(1708,127008157278374),(1709,16644882552),(1710,626473226745148367570164220060),(1711,111829918476942290041921591),(1712,15369437304),(1713,11437499272096421175334),(1714,129757943210096),(1715,1117024664487215239),(1716,133057014022251),(1717,12987070831177367224352),(1718,604182447245213543775353888851),(1719,132506050961550),(1720,1121528813870399654),(1721,564568668182818484754624782489),(1722,15101296729),(1723,626467483757213893522133565644),(1724,132506587816070),(1725,11437499272096353927190),(1726,1540279456911474743),(1727,34760011924705548324519958),(1728,626472924107896624987082825922),(1729,1008911879043612705),(1730,1080966175620202523),(1731,1139547611231617193),(1732,3209985700644520198158),(1733,1089970077414260850),(1734,1013431976446140573),(1735,76171551124784806201032882),(1736,139104932995265),(1737,125356406571176),(1738,9187564043226247004313),(1739,1126006572088516778),(1740,1126006572088516781),(1741,864790096045736000),(1742,7084391996402309595200),(1743,8043645190834743615543),(1744,986394433817034909),(1745,36574286124867380446691360),(1746,1004405533187612826),(1747,1116998273120755879),(1748,8191340768108727459987),(1749,1126002723596443818),(1750,12416532649),(1751,1042415336882693115867868577814),(1752,864791193677381665),(1753,121510666330258),(1754,16980517037),(1755,1126002722790916238),(1756,981890281547448353),(1757,837748703112208442),(1758,8265123232005697019962),(1759,6715317457704702402614),(1760,792349332072929274772731658272),(1761,1139547611231781052),(1762,16617236399591422518548664261655207942),(1763,824258249557745814),(1764,9335151511560124850348),(1765,981886985562406939),(1766,188022327369750),(1767,995390085313699978),(1768,136902151053472),(1769,131957301805227),(1770,86444911419900391755874318),(1771,1080949679992610849),(1772,16980385979),(1773,15436316700),(1774,1237127),(1775,319503),(1776,11806461178465904492561),(1777,1080969473349779489),(1778,36574249208860685067837495),(1779,11806208971389213605905),(1780,12483764393),(1781,65288156192370657376477319),(1782,1288151552774897686),(1783,139101174456504),(1784,12885827648),(1785,8191345281055680061597),(1786,16107700288),(1787,131957033476281),(1788,136904701657257),(1789,8597218682273772396691),(1790,1013431976714576025),(1791,15101149329),(1792,1013431976446140569),(1793,9224371956382669422685),(1794,12765664862997775466555),(1795,34760011924705551143452694),(1796,9150404799260976144438),(1797,74959009283906837427200087),(1798,16174784685),(1799,100615112966208),(1800,123155503849561),(1801,1117015863091470423),(1802,1121502422637977753),(1803,7859263322892843270280),(1804,136354475475033),(1805,9187564043223428407462),(1806,1008889886528970839),(1808,139101174431917),(1809,1288113063425744922),(1810,103372308252102321167597656),(1811,1360011),(1812,16912449649),(1813,68917073752778312739192985),(1814,1026922981904253100),(1815,15637749902),(1816,1049465171913851014),(1817,999918977533722762),(1818,1116976278525190177),(1819,999918977735016583),(1820,75565021909394467344015494),(1821,1950136708004012058),(1822,128106460790951),(1823,123709756276893),(1824,14966907046),(1825,1121528813870096557),(1826,76473598022154291630325941),(1827,708174246064032564231237460033),(1828,123159866613912),(1829,37782289463144991978422294),(1830,15906324646),(1831,15436824666),(1832,65588468875105984730890262),(1833,132506654818487),(1834,12282200097),(1835,1163303),(1836,1974501),(1837,2312442299146564760276648040136722),(1838,16174760102),(1839,9150666051479267647654),(1840,9335052420824926757018),(1841,9150666051479267508390),(1842,75264524642111064458494120),(1843,14698463374),(1844,10551947470167238508569),(1845,8412584596254762442899),(1846,1116991675178483832),(1847,103371422700243763445039126),(1848,103372086810108639601950742),(1849,8486511163792654278743),(1850,1134973634403524694),(1851,75566829861467521096786066),(1852,547234786147519752868272906376),(1853,9150670529787174748312),(1854,981870491076845706),(1855,128103306305670),(1856,9224385467731911721114),(1857,130302598029450),(1858,9731932296),(1859,131954281111616),(1860,1026926830597660840),(1861,1094478076094898346),(1862,76171477315281164759933111),(1863,9335178533709792256157),(1864,16174882985),(1865,76473782579687914745594029),(1866,124806650757288),(1867,9150666051479267631272),(1868,8412557571359201657000),(1869,1026919682631073959),(1870,8892199941071967682713),(1871,9298249016208954138736),(1872,9150566931049000927325),(1873,1026926830463221913),(1874,9150404784419448447030),(1875,136902151209129),(1877,4611951758295341178894),(1878,16913318012),(1879,109413756493959),(1880,1094477526137757831),(1881,68915671629080378624761991),(1882,12550774950),(1883,1139544861982556347),(1884,309521584070549423609117614102),(1885,5132063722038993922369994127515820),(1886,1126002723126616203),(1888,6936818046012461760659),(1889,127005942538418),(1890,9224371956378910826579),(1892,16175128745),(1893,986394983572783259),(1894,9298280542513239957673),(1895,11437499272096421175318),(1896,1121521114201645228),(1897,1139513522210095258),(1898,10552519497145680920598),(1899,98967590600810),(1900,100616656593046),(1901,1126003273486409875),(1902,139103590383803),(1903,119857236893723),(1905,15436562490),(1907,1139547611231748280),(1908,7707625169460437423101979533148232),(1909,4543799551110257259754182165364768),(1913,1896107256035295254),(1914,127008761438374),(1915,10200997911),(1916,1008905284121591904),(1917,102266125475975),(1918,10552375365460568571926),(1919,15033311328),(1920,102264782405655),(1921,12215058455),(1922,123155504037921),(1923,58337017233056073467568161),(1924,1035926881885814886),(1925,1396163716999208998),(1927,1441187618913443865),(1928,1121523315305357481),(1929,131956428595296),(1930,16107962464),(1932,1139544860841705629),(1936,1135044561695826115),(1937,1099011913835569335),(1938,1117027412326547608),(1939,842259452384034902),(1940,1558357077675171899),(1941,1121529912375124149),(1942,127008492363911),(1944,1121523315841564768),(1945,1392779),(1947,1360007),(1948,1499271),(1950,1292624905967648790),(1951,16107913306),(1952,1121530463808970936),(1953,1288108114348269600),(1955,12987052816778924843040),(1957,1884246),(1958,136904701427881),(1961,15100256345),(1962,131956966441126),(1963,132506655154343),(1966,1392679),(1967,9187577550176569983128),(1968,309519770017737215563647942678),(1970,68917073743771113484451993),(1971,11437274089915626496022),(1973,12550774926),(1974,128108541165738),(1975,1139534415682314393),(1977,1139547609419391129),(1978,3357676757270472687630),(1979,3579078226250094272541),(1980,619038936458030859547793752220),(1982,5132068672589708609348208655040669),(1983,9335061411529963667552),(1984,12618469225971206258775),(1985,15033229408),(1986,9150404794861318774800),(1987,7158165463545855164550),(1988,8412544060560386654376),(1989,9298239962829606625341),(1991,1080983767806246939),(1992,1012672734756945604285275889698),(1993,564568063572199609165763903644),(1994,206716307021912),(1995,1121528813870317752),(1996,119858981978135),(1997,15571148995),(1998,616561545148398606616316059802),(1999,119857237680263),(2000,20771215915288153484462613428554760226),(2001,9335038892431912616083),(2002,1103507265045233832),(2004,1121528812863299737),(2005,76472675473257231524511897),(2006,1896147942395019320),(2007,8264983604474263158880),(2008,601707171629732782909924196505),(2009,16174653581),(2010,73148240181321486027882666),(2011,1121529912375025817),(2012,113643491624268673533354039),(2014,74960116241692341310070841),(2015,1080962878159519856),(2016,111829881506892948957519927),(2017,1135026959979126877),(2019,1139547611097522381),(2021,614090803558139176332473483398),(2022,123158188490785),(2023,1085495066498539680),(2025,7084391982655930638369),(2026,837755299107913761),(2027,9335178534260957520045),(2028,564568062649862405480688976026),(2029,1288061931168702478),(2030,869262905857409130),(2031,85771571437601),(2033,9335178535360402038965),(2035,106115489800337),(2036,75566829870474720150126760),(2037,1094498969231794357),(2039,869297544567718041),(2040,1288082823701569558),(2041,106115221528733),(2042,9335147007962846298293),(2044,626473226929705883596731383960),(2045,626473226929615791812706214040),(2048,85772108308513),(2049,1117012566838542363),(2051,1134990677303369817),(2052,1121502421430018193),(2053,105560230600737),(2056,12765709902292852555850),(2057,106115221397649),(2058,12618572823605841420310),(2059,8043649714780571410522),(2061,34759975017706603835293718),(2062,132506654924967),(2063,106114483200145),(2064,16643981425),(2065,1414163272303001629),(2066,136355548954731),(2067,16644964472),(2068,1414199006430904349),(2069,9224218816399260442758),(2070,76473745663680668939780263),(2071,1067475172108886214),(2072,1085489570618368198),(2075,76171477058537498595827762),(2077,56523075042764573104979992),(2078,14899789969),(2080,123155503726681),(2081,837753100084912186),(2082,702645111263797276),(2083,75264229494203688565768344),(2084,1540364119575298115),(2085,931007081019916751983505965112),(2086,131956832157786),(2088,1135039062525976672),(2089,131956832206944),(2093,9187564042676491477209),(2094,981868291314892833),(2096,619026846056123071536842342534),(2097,9150454359204419666040),(2098,8929093430319905046642),(2099,136354877866097),(2100,7158178974346951868550),(2101,1008908579233275962),(2103,9150593965844059193433),(2104,98416492470406),(2105,1117024664016519257),(2106,15503655095),(2107,1117015865373171770),(2108,9150566911255912357917),(2110,12282306699),(2111,131956831944768),(2112,37783396411922195417628697),(2113,16108011632),(2114,284755528844466903997535723542),(2115,9150621010532305518689),(2117,1121528812595151042),(2118,1035933474257379361),(2119,626456299680560257235109888134),(2120,7084207325725359611937),(2121,15436611648),(2122,4543794599349140874029354768793736),(2124,1094498969097773234),(2125,126451958161497),(2126,4888360323475868950154013273432086),(2128,9150287690829337698363),(2129,684613670927802423),(2130,1558296054712647739),(2131,3394610782212584636438),(2132,123158188081185),(2133,1008926176184057889),(2135,105563586494497),(2137,1094477526070108243),(2138,571996609764109550677863374870),(2139,107215268880409),(2140,292766964819116057),(2141,9187573055923462799541),(2142,8265010634319237218400),(2143,1121528812863414441),(2145,75264044999740252650741917),(2147,12953550881),(2148,96723215973969593341706272),(2149,16107651130),(2151,1288079524898250777),(2153,873801142584434822),(2155,1022419930287661190),(2156,873801143523885190),(2157,792357190164548257451333845024),(2159,1008906376451637281),(2161,15975646010559141511190),(2163,9335174031211086225629),(2164,569508639837019819576496750606),(2167,1121521664494346412),(2169,37782289463144991978422286),(2170,8855486617803720196281),(2171,6604326222345617539098),(2172,1012665177679264893948108488729),(2173,1121515066753458342),(2174,133056410730662),(2176,8892344075504785572000),(2182,127008761233591),(2183,3210102802479558344718),(2184,126458870456416),(2185,34759827313132582266470429),(2186,34759827313132582266470426),(2187,1400667868462891030),(2188,15827824379233628250182),(2189,12765664862997775466522),(2192,122058274341035),(2193,9187505471138766872729),(2194,75566792796825545541599402),(2195,8458383848191200402402401539301402),(2196,1288077326546059289),(2197,1094497319091937461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c12f8ec920c9 0x25740f08bd31ad2 0x494499807511aa 0x14b62928e270502) (w 0x1043938719043d 0x47c40182a50052 0x133c0f480c7097a 0x20a41628b27180a)) (q (w 0x4ac6c5835f12d2 0x48c4a3825f21de 0xa0409289330b42 0x3c2c50d86f31c4e) (w 0x1b7444f810b05f6 0xa1c04387bd0e0a 0xb448880550a4a 0x10603a88d504aa))) (q (q (w 0x30e42da8a0121e9 0x22ec019814b0042 0x104139825707b6 0x48c47c894704aa) (w 0x1d446a858f005a 0xa0412781251266 0x8629688490a4a 0x84410783c704bd)) (q (w 0xb62928e270502 0xb412a83150041 0x38aa010c07511aa 0x844aa402d83ce) (w 0xce4d088c68043 0x163c11686231cbd 0x18344ee4041a0ea 0xbc402080758cea)))) (q (q (q (w 0x1542c788d10b42 0x1d2020c22d1c9a 0x163c46885a105e2 0x377471c407580aa) (w 0xde41b583770626 0x8b4461804104ae 0x10602a858f13b6 0x1a84267803311b1)) (q (w 0x38e446b88131da6 0xcdc19a88c5019e 0x9746ce820d0ede 0xce18a80551186) (w 0x97c105810d1635 0xcc4618e2700aa 0x28a476180390d2a 0x163c88684090082))) (q (q (w 0x1d402a822d0042 0x37c2019c22d0502 0x29a425e404180aa 0x2d4c46b84cf0d02) (w 0x260450d804111a6 0x204c0dc81ab0e0a 0x231407b810d062a 0x216415b8a291d86)) (q (w 0xcc02a809b0132 0x8b414380550fe2 0x8b4699822d01f6 0x1d658c8bd08083) (w 0x4262063c06b0c49 0xa5c76141238b1a 0x209c3068824824b 0x14cc6c08a588257))))) (q (q (q (q (w 0x9562ab857e83d3 0xb161c78c1518b5 0x8021e3cf2908c1 0x1b840904525845a) (w 0x2e12090c29d0e6a 0x28c2296c6c7075a 0x20722ccc51d0a3e 0xa6c41046418386)) (q (w 0x8214dd009203e 0x3aec6e445db8bb6 0x14e0298e848d2b 0x15441c82e71cf5) (w 0xf5c76e804921de 0xeac34d8d9706ee 0x260459089a68d67 0x190c18a8a4d0e0a))) (q (q (w 0x43bc00186b31b92 0xf5c76e869b0092 0xeac1ed81af034a 0x1547818087028a) (w 0x1ace359812b012e 0x1acc51f8f371385 0x1a6c6cb825d04fe 0x197c41c46b38756)) (q (w 0x81c121837713ae 0x81e1d58edd0d36 0x365c10386b3050d 0xeac1eb869b0092) (w 0x1a6c352804913c6 0x19fa121c3ab07ae 0x285438285a71302 0x23b432181a516e6)))) (q (q (q (w 0xa1c2dd8839010e 0xc5434d820706ee 0x23f41f483db035e 0x1e400580111c16) (w 0x40400a83ef07da 0xf5c35289e3102e 0x90c44680030756 0x4520d2c14500aa)) (q (w 0xdde1bf8dad17b6 0x28fc043829719bd 0xddc10381a5050e 0x1a6c35289e3102e) (w 0x6bc1eb83151dba 0x15444683ab07b6 0x51487b41a58486 0x83c12b890706fe))) (q (q (w 0x15444681af062a 0xf5c1ed8243034a 0x3b7434d80550006 0x3e7c02941a58756) (w 0x60c6428e8303da 0x2a944eb8ab90086 0x278c1ed869b0ada 0x1b2435283ab07ae)) (q (w 0x449434a825d0902 0xf5c02a83f90d36 0x1a6c52683ab034a 0x10c12b83508087) (w 0x24d2021c055034a 0x2ef2029c8050382 0x22720c1c67d1326 0x35da0d2c8270202)))))) (q (q (q (q (q (w 0x2492103c5410ad6 0x12fc23c881b099e 0x4047384243897a 0x28243784377903a) (w 0x120634f802087f3 0x3e922d3cb5b0041 0x150428b459f8b3e 0x19fe2b5806c8a2f)) (q (w 0x1a561f483eb16a1 0x341a34fcbe9034d 0x82212c5d7084a 0x150443645d790b6) (w 0x3e6c47646b38ad6 0x1a5c32f8fe28e33 0xe4414c83648e4f 0xe464ef80208533))) (q (q (w 0x18923abca251915 0x3d7417e45f78bee 0x15445087050dba 0x34f483183d68f03) (w 0x2aa3c0c781062a 0x5ac4b28925149a 0xdec4af81ff0c1a 0x10c3c0896d04ba)) (q (w 0x201212ec72911fa 0x6cc41589350302 0x252c0d781b1036e 0x8ec07147819096) (w 0xf3c1e6844505a2 0x235c0bf817d09fa 0x97437d8a4f0e96 0x131c261870312de)))) (q (q (q (w 0x3ddc0858b990996 0x33fc4ab8a291142 0x51443f894911f6 0x1e0406a80cf016a) (w 0x1b1c69f83871226 0x212c2b589350a46 0x38e0b5892502c2 0x10c42918bf31269)) (q (w 0x169c23c911b17de 0x42c5cc8703149e 0x255c51489131142 0x24943c080e319fe) (w 0x3540b0816b1096 0x1e7a071c145019e 0x2fdc60b417d95aa 0x1a844b689251d42))) (q (q (w 0xbfc14b83850d36 0x1cc140884b043a 0x1f6c36e8ca90042 0x1c0c38280e3149e) (w 0x26404d8b810f3e 0xe1c4a588a1050a 0xb463f0895e84bb 0x972222ca6b1ab5)) (q (w 0xacc1be425d85a2 0x26404d879f01c6 0xbfa168c25d088a 0x2e0438286dd1eba) (w 0xa5c16888a1050a 0x2ffa12ec25d06fa 0x97647e825d01c6 0xb4614082251ab5))))) (q (q (q (q (w 0x244c3c0810b04b9 0x1edc73683ad088b 0x42c48944fd85a2 0x25c40281bf04ba) (w 0x235c76188a109fa 0x255c168906306de 0x2ddc3c044fd99fe 0x42c46b825d037e)) (q (w 0xab473689131476 0x13f4760837d1142 0x38c16888fd1296 0x3624489425d8d8e) (w 0x3a8c14281af010e 0xab4450835506b2 0xc544a582970566 0xb8c3f0835489fb))) (q (q (w 0x97427e837d20c6 0x9764af80e305a2 0x39b445083b10889 0x34fc1c28d130566) (w 0x38e16880e304ba 0x1edc799809b0415 0x23f468983831cda 0x38c5ff80e305a2)) (q (w 0x1894812425d91fa 0x2c5411684631c7a 0x257c0be80990512 0x38e071825d0d8e) (w 0x2d6a0becca90041 0xebc42e425d88b6 0x3262168c96d16be 0xb442908d6b098e)))) (q (q (q (w 0x2c2c2f685eb0866 0x16ec52f86230b0e 0x25943d487db0f26 0x1834381896f12ae) (w 0x252447d8b810c22 0x9fc12b824f1296 0x24d4489862701c6 0x15b4492856b00a6)) (q (w 0x26c3cf825d16b6 0x9764af80970132 0x3dc0858c671141 0x38c13f891304ba) (w 0x97604c809b0f3e 0xc2419f83351615 0x3fc450882b0566 0x244c07b894b0216))) (q (q (w 0x1e7c071827f04ae 0x2592159c0990136 0x184430689571d92 0x1a8423c892485a3) (w 0x2d4420486c9097e 0x137c6738ab486ab 0xd5422b844f1666 0xd5647e894b0c46)) (q (w 0x113c5998fa31569 0x111615684570c46 0x1cc24388790acd 0x36a428c850f1da6) (w 0x13f615686a102d6 0x244c49284791601 0x841aa84fd0a1f 0x259477a84451226))))))) (q (q (q (q (q (q (w 0x2c2c30889570c1a 0x163c4a5895f05a2 0x26404d879f04ba 0x286c071825704fe) (w 0xd561598b810e0a 0x212c46b8271169d 0x418c069896d0612 0x14647698ab900e6)) (q (w 0x252c350816b1b52 0x1d2c1aa850f055a 0x2e04382896f1436 0x259477a84450042) (w 0x2c2c30889570c1a 0x252c4af82b305a2 0x26c3cf825d0b1e 0x38c12b827f0132))) (q (q (w 0x14c8808d2e8567 0x3bd415981af0f02 0x1844306895712ca 0x163c1688b0b04fe) (w 0x26404d879f04ba 0x95c4af809711fa 0x34ba029c94b01c6 0xeb407681991b9e)) (q (w 0x2d7212ec21502c2 0x6bc12e87b91d46 0x154c10342b38432 0x4d433582ee85a3) (w 0x13245a988d685df 0x10446388891eee 0x1834849856d11a6 0x2324462883511a2)))) (q (q (q (w 0x1f6c29c43098ad6 0x26146cc4355949e 0x11161f786c71d2a 0x6bc4478bd3133d) (w 0x143e320881289fb 0x400478281bd0535 0x8ca14dc56f035e 0x391c46945399bd6)) (q (w 0x6fc0dd87e68acf 0x19ae04390f28bd7 0x1f4c60290b31641 0x8415a897f0efe) (w 0x1ea623c89fa8f03 0x1eb60228b3f0005 0x1ec60ad838f06c9 0x8ec14e831700c5))) (q (q (w 0x8ee34e802080c7 0x82155c2ab0041 0xac401042af855e 0x196e32d80208563) (w 0x82330c6610041 0x18ec010465f8cbe 0x18e631c80208c77 0x8231ec63d0041)) (q (w 0x189c337463f8c7e 0x19c631386708cdf 0x163a34ec9c30041 0x18cc010458f8c4e) (w 0xafe31382be8c67 0x8234bc6970041 0x121401046578cae 0x12262448020890b))))) (q (q (q (q (w 0x1242246c6270919 0x189c24944918c4e 0x1a8e31386a28927 0x19b215ac2b50041) (w 0x189c15e466d8c4e 0x196632c8020857b 0x8215cc2b90041 0x189c57b42b7856e)) (q (w 0x1ef654380208f73 0x822b1c5630041 0x189c60c47e19762 0x20a653280209007) (w 0x8241ccbdd0041 0x3454010484998d2 0x21e63138c6c90b7 0x354a43dcd3b0041))) (q (q (w 0x32c4010488f8c4e 0x217642e8020913f 0x8245dca490041 0x363c01048d59d1a) (w 0x23e63138e9291ef 0x82488c6271d3d 0x2d9401049239d62 0x251674580209267)) (q (w 0x824a3cc490041 0x3c84010494b9b86 0x25763138cc292ab 0x824b1c6271d99) (w 0x3b9c01049699e46 0x261663c802092d7 0x82146c28d0041 0x2f40104993946e)))) (q (q (q (w 0x268662e8020817b 0x14fa4d3cbe10041 0x189c7da453f8c4e 0x275e7d880209387) (w 0x824eecfeb0041 0x189c82549df9fea 0x287e3138fd693c7 0x8251bc6272091)) (q (w 0x189c3e24a3fa05a 0x122e24580208f8b 0x31422a4c6270a91 0x189c54c4a498c4e) (w 0x29a63138bba94cb 0x820b6c62702d9 0x22140104a7599da 0x22ae4558020910b))) (q (q (w 0x30f2483c9070041 0x42ec0104a7d8c4e 0x2a366a78020950f 0x8254cc62719c9) (w 0x3fa40104ac39652 0x2b66313912495ab 0x82571c62718c9 0x1e40104ad795ae)) (q (w 0x2bde675802080f3 0x8252cca590041 0x3cac0104afda1ce 0x6160c2802095ff) (w 0x82037c06f0041 0x31dc01043a38746 0x2c1689580209603 0x822f7c6270bdd)))))) (q (q (q (q (q (w 0x140401042d985b2 0x2c563138ce88a03 0x824d2c9a50041 0xccc0104b19a24e) (w 0x84e10980208667 0x30fa19ec6270679 0x8ac0104b1b8c4e 0xc0618080208457)) (q (w 0x821a8c62706a1 0x2cbc0104b299936 0x68e0d18020965f 0x825adcbc50041) (w 0x361c0104b5f971e 0x5d60ba802096cb 0x824dfc9bf0041 0x286401045d38ba6))) (q (q (w 0x2dbe73b80209433 0x825bbc6271c49 0x1bf401045338a66 0x2cfe59f80208dfb) (w 0x82019c6270065 0x48c0104b8197d6 0x7a60f480208247 0xdda5c7c62721f9)) (q (w 0x1c9c01043778c4e 0xbbe31382ee8e4f 0x82313cfb70041 0x3e143f840218f5a) (w 0x62e0c587dc8f5b 0x16d2131c263079d 0x2e8608a8e950b36 0x24d25d8c9b11171)))) (q (q (q (w 0x43641c14bbba0f2 0x19ea5e2c481113e 0x18344134bcb953a 0x283c86488251e82) (w 0x544295826c941f 0x15d471d879c82a3 0x1a6c170838084db 0x39125e8c21504be)) (q (w 0x86436186c10bfa 0x245c26489248433 0x2f7607681a097b7 0x1b1c2be82ef0b01) (w 0xb642c6830085df 0x11741fd8a6285b3 0x1b1c55a844f1712 0x28a46ea430184ee))) (q (q (w 0x35140d5883b01ee 0x28a42be889287f7 0x2c4c07b84c10992 0x1b1c23c84bf1992) (w 0x39d429586a897c3 0x286c5f0883b122a 0xfec38187050fb6 0x28a47cc43fb8902)) (q (w 0x3a41774be181ee 0x286c3548243152e 0x6ac38187050fb6 0x249c481864517c2) (w 0x19345ee82b307f6 0xc045a98ec900a6 0x1a84240837306f2 0x21c04b81ff06f6))))) (q (q (q (q (w 0x11845c4825f0812 0x113c22a897508ba 0x1b1c3058ab507ee 0x4482159c2770bda) (w 0x1b1c15982ef8d36 0xbbc30342b384ee 0xace36382770566 0xbbe260857d1329)) (q (w 0x6b2180c6991e7d 0x42c0224379944a 0x56c68d829d06f2 0xa14116821d010e) (w 0xc0456290cb0502 0xde634b869b0566 0xc2c75787c71a99 0x30e453c86c70622))) (q (q (w 0xc4634b858f0b76 0x146c60f8edf09f5 0xc040ad8af487ef 0xfee34d90cb0d2e) (w 0xfec1c383790d89 0x1a6c865807107ee 0x293c18883010d32 0x33243bf87790dc2)) (q (w 0x16ec61c86850812 0x13042c78a790b6a 0xc0434d804508f2 0x2b1433a8d610d2e) (w 0xc446fb8f548623 0x1902188c6970b1e 0x6dc422437983a6 0xfee0d78c2887ef)))) (q (q (q (w 0x113e1df8a111a85 0x181e59e8479173d 0xd42305c5531941 0x1fb2326c45904ae) (w 0x79c7814685831a 0x284602188a28d8b 0x7244448c291061 0x20c20e4c1af03a6)) (q (w 0x72444985570362 0x1a1444941c9901e 0x223444b81b70366 0x224a342c1c903a7) (w 0x20c42ab8b898382 0x1fc3b44b9f8d0a 0xefc1ec8d4317bb 0x1fb402690df1112))) (q (q (w 0x20c460f8557173e 0x223444b81c90d0a 0x4bc5ee41c9835e 0xefc1ec844f1a86) (w 0x7240d790df1112 0x4be4468897031a 0x4be09781d31061 0x6f40e9cc031125)) (q (w 0x7240d7812f101e 0x16142b58d72825f 0x6e40e0880f1126 0x7240d7888d112e) (w 0x74a227c12f0fda 0x1fb42278831039a 0x4be0d781c9025e 0x28bc41881b71125)))))))) (q (q (q (q (q (q (q (w 0x16120e4c071035e 0x22220e6c4df1cf2 0x6bc0c983d521be 0x66c26f41938392) (w 0x6bc03881428337 0x74e68f90de8287 0x2cc04081cd0325 0x7240d7888d112e)) (q (w 0x6542c241438286 0x350c0e988888327 0x724446889700fe 0x6bc059407f8286) (w 0x407c6a1407f80fe 0x437c4448d3507aa 0x1fc02581c9035e 0x72444688971a3e))) (q (q (w 0x15440408f648097 0x7043a0407f809a 0x2ce02587ed035e 0xb20a1c04b1b61) (w 0x22340598b890aaa 0x72402587ed112e 0x310c22c402d8286 0x2224025cc9517a6)) (q (w 0x7240d7856b21be 0x6bc025402d805a 0x64c09d404b8392 0x189a040c08109be) (w 0x1c464940b389ce 0x50c0de88928287 0x1eac0a1c02d101e 0x2fb471b88848327)))) (q (q (q (w 0xc7818eb90902 0x726448880f111a 0x1d2c0438783078d 0x724443819321e6) (w 0x228c44885830322 0x146c2ab85550a86 0x1c42b588a10286 0x2f220c8c2711112)) (q (w 0x36340c8419380e2 0x6462b580710326 0x64e44c860f1139 0x343c0ed802b0321) (w 0x1c444688970b06 0x430a0e4c56b08a6 0x9e40c841cd8ad6 0x6462b5888d112e))) (q (q (w 0x2ad20e9c3a907b5 0x18943118e3d0a1a 0x3dda1e3c097050e 0x20cc45688af20d6) (w 0x212a1eac2f10006 0x964799444f9776 0x1a1612b81868a1b 0x2f0433d4741841e)) (q (w 0x17e435747ab863e 0x225e846892c8bf3 0x2ad647681af0dde 0x208c42f8a5d18b1) (w 0x24ec18f831d12ae 0xf2455a4b8991da 0x2e7e52582f6956b 0x421474d83c11085))))) (q (q (q (q (w 0x1aec36086bd123a 0x13045cf86c70ada 0x16342528079011a 0x327c331868f0b9e) (w 0x23b452e890b01fe 0x137449645cf9276 0x255c0a78a5d0b9e 0xf24476893b065a)) (q (w 0x2e2444c8315156a 0x3c242ff86208d77 0x173c1a083370d16 0x13744968c591046) (w 0x173e49d88ed14ba 0x102423183c101f1 0x444c53080871086 0x3c2463188b521d2))) (q (q (w 0x22646da810115a2 0x129435d80790b9e 0x316464f88231216 0x23b449d8a5d011a) (w 0x217c2608ab50b1a 0x2365628d91119e 0x17f4726901d1665 0x3e634c869b0d8e)) (q (w 0x188a2e7cbd51381 0x424447240f981f2 0x117a2fec00b0022 0x34ca35dc423012e) (w 0x1aec2c589f70a72 0x342ff843d0026 0x156c02680e70a9a 0x188c00a8c1f1d22)))) (q (q (q (w 0xc0c4e08d51035e 0xd141a58012887b 0x10f209cc0150272 0x210221ec1af1852) (w 0x1da229cc92b036e 0x18f235dc407009a 0x20cc3b4cde50d2e 0x3534069883b0086)) (q (w 0x212c0068015000e 0x3ac09c48419b22 0x12cc2a2883d1082 0x5428d80850d76) (w 0x1da41ea4841801a 0x4e46a681d50086 0x12cc2a28917126a 0x1aec0db80eb094e))) (q (q (w 0x1c28d899f1082 0x29740428539002a 0x36d400681af0c02 0x3f3402a812f1b22) (w 0xd2c007412f887a 0x1e6a09cc3dd068a 0x12d221ec869036e 0x2c02386bb006e)) (q (w 0x267c09c8085087a 0x180429c8a5d1b6a 0xde09781af1f9a 0x11e43481c1002d) (w 0x4242042c3fb006d 0x360c058807d012a 0x13401b812f035e 0x21a204ac9c10606)))))) (q (q (q (q (q (w 0x65403e813b0062 0x1340d78d830162 0x101c4e080950606 0x15642ad812f0bfa) (w 0x101c54a8085006e 0x156409780850bfa 0xde72c80370ab6 0x331a026c5c914b1)) (q (w 0x7f2042c47914a6 0xa1c04980af00fa 0x256717872280fb 0xaf2057c4a50919) (w 0xee47fc412f85ba 0x191444041398cca 0x22bc0808ece8277 0x176438c41959126))) (q (q (w 0x163c2d941fd87ea 0x10f676488b287f7 0x2e52246cc131abd 0x13040388cc7053a) (w 0x1dec28d89428967 0x65639a8194896b 0x1df43cc857506ed 0x15165d280a48a73)) (q (w 0x26522accb031269 0x1aee820855b8c1a 0x1e3a38cc31d0255 0x2c4446c47698b1e) (w 0x14ac52b479b94e2 0x3594306893e9083 0x2cca2cdc59d0b36 0x150c6f9459d8812)))) (q (q (q (w 0x130433c48818ad2 0x24ee79c815c9257 0x24fe18f84c91305 0x124a4fbd09110d1) (w 0x4420b6c5a702da 0x1a02529c0d31e72 0x1e12510c4bb1442 0x2e9a3c2c97702b6)) (q (w 0x43e0698a53021e 0x2ada529cb91091d 0x2a6c5294a598ada 0x43c2dd82030062) (w 0x2682087ccf301a6 0x117a183c3070b1a 0xa22529c10f0132 0x294c03b8a6b060e))) (q (q (w 0x124c08786c70132 0xff43e3407781a6 0x43c0698077091e 0x2db203bc10f0e42) (w 0x21c4c5410f8992 0x10242388d27097e 0x2702144c0450876 0x306c2a184270122)) (q (w 0x15414481af1caa 0x2462cd823b0ada 0x5140b388cd1565 0x11c411d80910a2a) (w 0x10ec2b6840900aa 0x3dc6f64091808a 0x27020b3c43b0ada 0x1540b381af0afe))))) (q (q (q (q (w 0x1dfc384882f0ada 0x124425284a7097e 0x15b40b680450122 0x34c204847101ee) (w 0x70c469409180ee 0x1f1c22d85a282cf 0x123c1fe8a6307fa 0x1dc06980390122)) (q (w 0x23341338ed48123 0x443c034906f010e 0x3e1c1e281271792 0x1b1c34b815b1716) (w 0x12a44998ad510aa 0x123c24988650956 0x11c407b8d2b1b66 0x714088840900aa))) (q (q (w 0x83410589e90406 0x1dc01c83ed0122 0x29aa034c59b01a6 0x41bc0ae8b6d010e) (w 0x27a40e281ff0f3e 0x70c2b6820d0416 0x3e1a093ce0f10d2 0x11c41f681270686)) (q (w 0x2f240948580824f 0x166c2b6840d0a7a 0x2440348127174e 0x3dc03b80390222) (w 0x45a034c0d307da 0x1de03480d314b2 0x2292048cca512d9 0x235a093c79b14e2)))) (q (q (q (w 0x143b1415d92f2 0x1a408b80310072 0x34c03b848f0802 0xc618e8cb6800b) (w 0x221a034c1bd1021 0x18fa03bc8910f0a 0x166c687416d8b1a 0xa260ec83dc838b)) (q (w 0xc1e2cd81771b25 0x19ec34086450121 0x21cc7e1806487db 0x101a213c91f11de) (w 0x166c4ff44078b36 0x12462cd8a00891f 0x1372249c59b1339 0x166c26f44a98b36))) (q (q (w 0x4e2cd80128957 0x22007c59b001d 0x166c5a640098b36 0x137e2cd8c4a89bb) (w 0x307a2bfc59b18b1 0x166c08a463f8b36 0x1c862cd8b82822b 0x3a623b1c59b1b25)) (q (w 0x166c759479b8b36 0x24ce2cd8e88905f 0x136a05ec59b0179 0x166c68f44db8b36) (w 0x262e2cd8c8c92f3 0x2c2a4cec59b1f25 0x166c7c449e98b36 0x28062cd8fd893ff))))))) (q (q (q (q (q (q (w 0x241a529c59b15d9 0x166c12d49078b36 0x14f62cd853c84b7 0x448a2a8c59b0aa1) (w 0x166c30f4a598b36 0x1c8e2cd87228c3f 0x3de2535c59b15a9 0x166c8774a718b36)) (q (w 0x1ce2cd8072952b 0x13a13cc59b04f1 0x166c325404f8b36 0x7962cd81e48c97) (w 0xe8a0c6c59b0319 0x166c05343a38b36 0x2a6e2cd8e2c814f 0x2692559c59b1d35))) (q (q (w 0x166c05049a58b36 0x178e2cd85e28143 0x320255ac59b1ef9 0x166c0c44ab78b36) (w 0x6062cd81808313 0x14da0bac59b02e9 0x166c75145378b36 0x2bb62cd8e6495ab)) (q (w 0x7a2585c59b1cd5 0x166c0c541e98b36 0xb462cd82d08317 0x66a103c59b040d) (w 0x166c03f419b8b36 0x2062cd808080ff 0x2520e6c59b0399 0x40462640958b36)))) (q (q (q (w 0xf746f487628b37 0x188a588cbd3164e 0x54448b4b339802 0x18445a9892c969b) (w 0x2b445a982329707 0x37a4599423380aa 0x3c541ed83dd0bee 0x2e0e5c1892e9667)) (q (w 0x1f6c5a6c23b1699 0x1c0c47b873d149e 0x16bc7ed8297053a 0x20fc14080871d56) (w 0x1edc49b8625115e 0x36d451d8ff304e6 0x154449892f042a 0xf5c5c18b33035e))) (q (q (w 0x2d3431d4b899212 0xa7439e8a4f0fb6 0x21c7ed8eab0e06 0x2d3614082850b5e) (w 0xd9c3a186df0c09 0x20fc0a58b4d049e 0x22bc16e83b705d6 0x189476489331df2)) (q (w 0x6bc449892f126e 0xf5c1c380551666 0x393216ecb891212 0x37bc77c8ca7044a) (w 0x24245c482dd0772 0x3c6448b42dd87ae 0x28540a5815b107e 0x207407e86b5043a))))) (q (q (q (q (w 0x37a477c805705ce 0xf4c18a81af115e 0x224c6da8b3305ba 0x4362302c04300aa) (w 0x36840b581ed1a4a 0x3be474e82db1572 0x245c3508d991b2e 0x2ccc1e988e50156)) (q (w 0xb743028aa5126e 0x874522800283db 0x3be435a85bd00ae 0xf4c5c180550c4a) (w 0x7b416e8aa51666 0xc8898b8087a7 0x1c0c4d64a459126 0x245c54b83550006))) (q (q (w 0x20fc1cc814b148a 0x22bc1e9835b02ee 0x24bc302893703da 0x2e0c59981af1126) (w 0x444416e831500aa 0x7b64978f13125e 0x1d2c4b78f43050d 0x8741c0838715d6)) (q (w 0xb765de8f0b052e 0xe1c1e9c7291109 0xb74504874b079a 0x1a5c4d2858c85bb) (w 0x18342af808c8c0b 0xc54383896b0c22 0x42c5fa455f925e 0x285444949a5836a)))) (q (q (q (w 0x2074768821d01fe 0xc544828c571ab2 0xdc55b857f02b6 0x217c7a085c318f6) (w 0x252c228860d1262 0x195c34b88e5051a 0x252e457892f122e 0x111c08e8dc5023d)) (q (w 0x3b7c1cc8058948b 0x802552c52b02a2 0x20be10a8337105e 0x2ade1f283e71a2d) (w 0xc5408084cf1441 0x18941eb88150b7a 0x3b2402489331d3a 0xf941ef848111b6))) (q (q (w 0xc5452683ec9667 0x1f2431283d70b7a 0x2adc76487e51266 0x2ccc36386750d4a) (w 0x2d3402188fe969b 0x1f2418a8bca969b 0x2adc3f2893307ae 0x28e447f8ec90c8a)) (q (w 0x23ea599cb33169a 0x2f62599cb3316a6 0x56c3c28cd50ae6 0x238c46f88db0216) (w 0xf843638a4d176e 0x2ccc45383e507c6 0x2d36043803e8ae7 0x2c440d782f11916)))))) (q (q (q (q (q (w 0x1dfc3848ff1106e 0x2e0e453810b1b9a 0x19fc01f81af1e85 0x1dfc3848b8303da) (w 0xbc41ef810b1b9a 0x15ce599857311b6 0x9e43538f0f1029 0x1eec41b88e30c56)) (q (w 0x1de429585210ea6 0x42c6e68cd50efe 0xf9c1ef83e307c2 0x169c2b988c107ca) (w 0x1a8446f869b11fe 0x2ef2353c8db0d92 0xc74787912906c2 0x2e641b083cc9667))) (q (q (w 0x20dc13c88e30386 0x20541ef89a5177a 0x34b21b0c8c11666 0x3d047cb84af188e) (w 0xc5418f88fb1b2a 0x1cd4599881506c2 0x37343bf87530e12 0x229c2b988c10216)) (q (w 0x68a1b0c8db0d4e 0x51431589070446 0xed45fd8b990c86 0x23fc41b87090f76) (w 0x148c3bf8779114e 0x37343c2851b0a42 0x236c0858cd50386 0x15b42b588df11c6)))) (q (q (q (w 0x15cc46083610d8e 0xf9c1ef83e307c2 0x3254183436187ca 0x58c0ce45738cd2) (w 0x130451b46a789be 0xf941f19010946f 0x2a7e3e48a9e9707 0xf8426484b90eee)) (q (w 0x1ddc5514b8987ca 0x1a425cac07b1723 0x18444774b9f8cb2 0xd861b088eb91d6) (w 0x289e1f283e1144d 0x29325d2c60d11dd 0x2e944794bbb8d2e 0x1b221b0c361174b))) (q (q (w 0x1bf43a44bc18476 0x1d2630688f28dfb 0x311c2a88075106d 0x23fc1ef83e30afa) (w 0x2e0c5288a2687bf 0xf7c2d388a694a3 0x23fc52888e30ad6 0x2d4c47d8b8111be)) (q (w 0xb442be43df91b6 0xc545c442d18ad6 0xf7c16888e320ea 0x23ec46d83611116) (w 0x19cc41c43df96a6 0x19ce1ef885b1702 0x19cc528c2ab1451 0x222c42d87bd14ce))))) (q (q (q (q (w 0x19ce1ef8b8106c2 0x18f425789c920e9 0x1ef61558a5114ce 0x4d409886fd0331) (w 0x20dc13a827304b2 0x37a466b8e9506ba 0x1541f188a71e72 0x222c1278b8111be)) (q (w 0x299c4b4413186c2 0x8b483a81310ac6 0x222c33987bd15f2 0x23fc1ef8b8106c2) (w 0xd84502888a8263 0x120472941318262 0xd844458b530262 0x12b435e81748263))) (q (q (w 0x2eec2758ca1095e 0x2d4c31285c50b8e 0x4c61ef81310d2e 0x23aa0bac85b1071) (w 0x2e5c16241318262 0x4c60988ba48333 0x23ec40a83431aa9 0x12e451380f70996)) (q (w 0xf941f088db1996 0x408a12cc3611116 0x32bc7614275871a 0x2e243bc83150f76) (w 0x170c47d88db04b2 0x163c4ed860d11e6 0x238c09883e507ce 0x23bc1b0888b11d6)))) (q (q (q (w 0xb1629e8bc884b3 0x146c3be8a371791 0x191455b89f50f7e 0x2c7c51c88df11fe) (w 0x9641f283e707c6 0x9642b5813111f6 0xf862b5825887bf 0x276c2de892b1791)) (q (w 0x1f64356851b0b1e 0x2adc1c787e50f92 0x96402a88c10c8a 0x9661b0888b0262) (w 0x163c53480f91d2d 0xf84364825911fe 0x23ec47583df114e 0x3e61b0888b0262))) (q (q (w 0x23bc2c78d710e91 0xd84445822d0262 0x96607b8c3a8263 0x3e6475813101f1) (w 0x4c649b80431191 0x29ea1b0ca7502e1 0x163c24043df875a 0xf8e112828687c3)) (q (w 0xf962e583411629 0x2682113c2270011 0x12040b4816121ae 0x8c42c64169856a) (w 0x89c00488d50492 0xeb41d881691246 0x22e20b4c9451432 0x19242844227860a))))))))) (q (q (q (q (q (q (q (q (w 0x3ea118c6810cfa 0x2c1451a8d2b1bf6 0x93c57f806f076e 0x1b1c02a818714d6) (w 0x92654a83d7070e 0xd7c76f8b4b1da9 0x12be5a581a687cf 0x17346958489080d)) (q (w 0xb8c01a8b050d22 0x6e43f842e38cb6 0x205a25cc5eb1026 0x542fe45c7a16e) (w 0x8947208f4c8bd7 0x12ba2fecad1158a 0x216c56b464982b6 0x1b1c0ba46738d8e))) (q (q (w 0x1af66b588a282eb 0x259a37ecf4d1589 0x1f6c35447499c52 0x2444c188d88f7b) (w 0x16e23dfc31f12ce 0x12f404384091c5e 0x1e4c38487771916 0x1fc608582250f3a)) (q (w 0x1fc46b587bf11b1 0x17f400184c91a36 0x147c28e8b9c8f7f 0x71c43a47f181f2) (w 0x130c3288c22838f 0x1f6c3c98d6b0832 0x3e4290870312de 0x205605e89668ca3)))) (q (q (q (w 0x20de1c388f507a5 0x36dc86c83df0229 0x140241cc3810706 0x195c597885b8b1a) (w 0x222e524851090eb 0x229e28d85331f85 0x22ac1d683b114d5 0x177471148c18d8e)) (q (w 0x1e74384814516c2 0x1a0a46ac7930f06 0x25a246dcf01045a 0x190c46d8b0116fe) (w 0x1abc3548387071e 0x1f6c3c987830f3a 0x144b446a98f2a 0xe1c35688df8c86))) (q (q (w 0x1f6c46a8b010426 0x1041bc86a90f2a 0x316a354c5210ade 0xde435488db14da) (w 0x1e743a9856f0082 0x38645a9855a8d53 0xde435485752082 0xde6290856f0082)) (q (w 0x410401086111ce5 0x862b786c70b1a 0x822adce731215 0x91c100402189e2) (w 0x1c3a354c34118de 0x6941de42a98552 0x13c49841a59262 0x234c47a8de30386))))) (q (q (q (q (w 0xef65449068809f 0x23564698bb12171 0x262446dccc112cd 0x243a471c8b9108e) (w 0x62c40081b31732 0x24c43a185690dbe 0x33044b380b72052 0x211c4a08877002a)) (q (w 0x238c41388b9053a 0x3e40a2816b02c6 0x15a40c548e3913a 0x6cc49888010317) (w 0x15a642381fb036e 0x292c4b3839917ad 0x2e64381873d0fb6 0x28a44878643113a))) (q (q (w 0x51411d895b0c7a 0x22e406b80d5019e 0x2b140b1884702d6 0x33c51488e281af) (w 0x35a067cac501aa 0x58c2b480cf0ada 0x26447a340cf802a 0x211c2b486b881ab)) (q (w 0x2b1455f889c81af 0x36142b480d70216 0x1c00680151a9a 0xa5c45c88d3071e) (w 0xa1c26f8cb481af 0x443474b85c902d7 0x5453489db045a 0x15b4471cac50b1e)))) (q (q (q (w 0xc044b380d71702 0x33c48784f1176e 0x3cf435a40d781b2 0x21c04b8de31916) (w 0x97c14282150216 0x35c44e82bd042a 0x243c00682971702 0x23ae2048b8e81af)) (q (w 0x154097849d0579 0x2eda06bcb8101ae 0x15f4839412f8d42 0x35f420384c118ae) (w 0x5423884870a06 0xaf621c890f0ada 0x44341168457050d 0x15b428c8ac508af))) (q (q (w 0x14665c080cf0b1e 0x69418a85ad08b9 0x25c40081c11b12 0x137c2a18d271262) (w 0xbc42b685050a06 0x8742db8952834b 0xbfc12585870b52 0x1eec36e813f0c62)) (q (w 0x1c0c38284090982 0x42c6458b1316da 0x70416389308a0b 0x1c282857d9bc6) (w 0x243c06684711702 0x2db2282c80101a6 0x243c41381b905de 0xc542be8d8885df)))))) (q (q (q (q (q (w 0x15b440082ef0a0a 0xbbe487810b08e2 0x15b404b81891589 0x15a44cc8b128a0b) (w 0x15b41778503034a 0x34c48780cd08e2 0x5406784870a0a 0xa1c10e8c26834b)) (q (w 0xbbe2b684650812 0xbbc21c8afb080d 0x540d28087158a 0x42c24384710ada) (w 0x142c5db41a5921e 0x184457d895285df 0x121c2b68439080e 0x118400a808712b6))) (q (q (w 0x1182232c56d010e 0x420a177c56d05de 0x140e06980d91452 0x2e0445c829d0349) (w 0x15a20d2c503113a 0x1172285cde31b42 0x1c142048a1b057a 0x163c2858c8b1626)) (q (w 0x140c44e81a5158a 0x5423282ef012e 0x364238856d1702 0x5ac2dd41a5921e) (w 0x2b1410e8a8318ae 0x1b740b5c2ff1d9e 0x163c2b680150e7e 0xa7417880cf034a)))) (q (q (q (w 0xaf607b8b811172 0x15b400a872f02d5 0xbc406781a50b1e 0x3dc5c088b9053a) (w 0x10e42bf869082d7 0x315c32184df0a22 0x2a0c2b68ac512e6 0xe3c178895b062a)) (q (w 0x15b4730896711a6 0x380c35742ef9172 0xbbc65b85df009e 0x234c1c7829d0b1e) (w 0x256c2b68e6112ce 0xc2027c7db1172 0x5ac02788270376 0x5407b82bd06c6))) (q (q (w 0x234c1c78b81053a 0x33c0d28e6112ce 0x32da018c8b90ada 0x209c18e80fd0376) (w 0x234c01880db01ce 0x259c06b88b91702 0x15b406781a51cc2 0x7344ca811c8063)) (q (w 0x1f2440089e30372 0x1ccc50485050dea 0x22e45c080151d9e 0x374018856d1cc2) (w 0x39c41380fd01de 0x33c0d280d701b6 0x3a9c0c78dd0809f 0xc8c4b28ff31f7e))))) (q (q (q (q (w 0x39c413804f062a 0x69406780db01da 0x44a027c03101ae 0x2c2a06bc04f05e2) (w 0x3760ec8b551886 0x35e018831501ae 0x19f20b5c543058d 0x63e4b290731222)) (q (w 0x5ac0c7834f01b9 0x33c0d28e611702 0x28243e481130ada 0x13c07b80d71d9e) (w 0xbc445c8b810062 0x42c35c88da8063 0x211c45c829d121e 0x2e0400a80310ad2))) (q (q (w 0xc2c18a86e68063 0x2afc11680f701a2 0x542b48d85158a 0x14641808967071e) (w 0x15446984f1034a 0x238c45c8031113a 0x6942b68031113a 0xc60978b81019e)) (q (w 0x9d2027c07f0101 0x154203fcff113f2 0x2062c0858309ca 0x33e2ba87991335) (w 0x175c4b3815112b5 0x37643884aa81af 0x5ae57589711915 0x7a0c7c5370b01)))) (q (q (q (w 0x243c03d859b0b56 0x6e40bc84db12ca 0x1c1436e8a1b0b02 0x209c77b81b90356) (w 0x25c400858301ba 0x7e00a818f010e 0xe3c19680ff0dcd 0x136c4b38965121e)) (q (w 0x6ec00a85810aae 0x1f3445c805511a6 0xc400f889d0b4e 0x54040401f904e) (w 0x3fc487401f803e 0x2cba040c38f0dce 0x1f3404089670aae 0xd042d38fbf1172))) (q (q (w 0x209c0d78031066e 0x7c0f088d303b6 0xe1c85c40dd862a 0x195c5fd86c10f9a) (w 0x76c41386970aae 0x2d020c7c1e111a6 0x29320d2c8b90f9a 0x259c0d282bd8902)) (q (w 0xc406e889d031e 0x78446981db104e 0x2eec4b340dd803e 0xc1445c87cd0102) (w 0xc418a80dd06ae 0x234c0ed8827035e 0x2052040c01f03c2 0x1db206ec387071e))))))) (q (q (q (q (q (q (w 0x87a0c7c2b70102 0x343438d82fd1516 0x25bc50481ab0116 0x3c3c7df874b046a) (w 0xf7c1c383b12172 0x1c0b08481178a 0xc44908877002a 0x234c413831d035e)) (q (w 0x3bdc0ef880103c2 0x7c0ed818f113a 0x2e4c33e42ef81f2 0x26044b286c10c86) (w 0xe1c06e86970aae 0x39a485c89670e0a 0xbbc45c87cd034a 0x2040c7889d063a))) (q (q (w 0x76c0f0882711a6 0x248400a801f035e 0x293200fc56b0062 0x1a94018801f0d46) (w 0x5848474081860a 0x3760068015000e 0x110c25d84c513b1 0x1c1485387851436)) (q (w 0x250423c856701fe 0x3e441388b91242 0x5e42b78031121e 0x259c06e8055003e) (w 0x259c2b58f6f0102 0x544bc40818102 0x2040dd88271bc6 0x15420c7c05511a6)))) (q (q (q (w 0xf12177c58517fa 0x34dc27189b9026e 0x21ac17785770336 0x4340c6804f031e) (w 0x378c0dd882701ce 0x1544698081035e 0x357a027c015000e 0x15ac4bc40818f76)) (q (w 0x17945b14137802a 0x6b488d808b0112 0x21dc45c87cd1f82 0x19f20c7c10b1242) (w 0x67448883a91506 0x1f240c78161176a 0x1ddc3848a4f0f76 0x11e46be877f0ef2))) (q (q (w 0x243c4b2843f0aaa 0x5426084e70956 0x22740188921016a 0x76c073801f009e) (w 0x76c51781371002 0x4ec26d8964826f 0x227400a855712ce 0x11e409b8827009e)) (q (w 0xc4490801f121e 0x3be0778d40831f 0x17ba0c7c18f1805 0x155c1da8b2d1736) (w 0x22e43e68bf88337 0x1c2437b850683b7 0x33443bf80890ea6 0x381a177c0f9198e))))) (q (q (q (q (w 0x102451885270866 0x21c04584630d96 0x3034645815912b6 0x24844a08877016a) (w 0x23aa1abc0f90062 0x3c2c25f8ac5043a 0xf1638286dd1436 0x11e41e2856b06ad)) (q (w 0xc7417784cd098a 0x78446981df1002 0x227477b818f035e 0xc4490801f009e) (w 0x4dc41388771282 0x15ac0cd4357921e 0xbbc1ab84c112ce 0x200418e81db121e))) (q (q (w 0x6bc0f081df11a6 0x4dc4138ef7031e 0x21dc00f804f113a 0x7e01889211282) (w 0x248452b8f53198d 0x1c1450d8703149e 0xc400f8f8f034e 0x214487404f921e)) (q (w 0x259c2958a2f0982 0x7ec0d98801031a 0x248400a804f035e 0xc400f8f8f108e) (w 0x13c085890e809f 0x21635186c8809f 0x24444138cbd12c9 0x2fbc4fd80ff0c86)))) (q (q (q (w 0x259c295890f08f2 0xc47c788471242 0x227402a88d31bae 0x5fa09bc01f009e) (w 0x89c5d881cb013e 0x209c0c68801060a 0x1e2c07f87530dfe 0x211c52b8bef10fa)) (q (w 0x11e402a88d31bae 0x2ec455f8ac4813f 0x1544698dd71172 0x7c7c7804f113a) (w 0x4dc6ec80f70062 0x286c5c98cc6831f 0x146c0c781a70e0a 0x3e3c4908015013e))) (q (q (w 0x1544698dd70062 0x15ac00f804f113a 0x1b5204fc90f026e 0xb241ce874b1bce) (w 0x26945b586e712de 0x2274541810b138e 0x234c0d9894110ee 0xadc08686e2826f)) (q (w 0x20046fe8137031f 0x139c487856b0fba 0x211c49080b51792 0x27c018801f1f1e) (w 0x66e1aa8702826f 0x192c043895b1a8a 0x12ac30589671f16 0x3e3c423892109ce)))))) (q (q (q (q (q (w 0x41d454141cb8a36 0xd543a68b4f062a 0x259c423895b158a 0x3e3c49088d31f16) (w 0x81c65541db919a 0xc428d81db0aa6 0x1b9a0edc01f026e 0x227418a82078216)) (q (w 0x1182177ccbd0d22 0x1f8c226870919f2 0x190c32c86ad0aca 0x24844b38f8b05de) (w 0x72c28d8f8f108e 0x7a42c68ad685df 0x72c0ed82ef0a9e 0x4dc48788d3119a))) (q (q (w 0x54018801f013e 0x1f5a0e5ce01026f 0x20020edcb730812 0x12ac0ed81b30302) (w 0x79c44e81cb0982 0x54487813700aa 0xc400f8f8f108e 0x120445c41378ad6)) (q (w 0x1cf42b58a4d01ae 0x433c38187db149e 0x209c4908055113a 0x227415e88d481af) (w 0x271413a41819f1e 0x94439e8329064a 0x3fc3e787030dce 0x22e45d8890f049a)))) (q (q (q (w 0x256c0c082f10b4e 0x7ec06b88d30ad6 0x250405a8137104e 0xc400f8f8f108e) (w 0x2a0c103401f813e 0x25aa04fc8d3113a 0x35e51f88bb0b5e 0x243c4ca80ff1675)) (q (w 0x248442388271262 0x4de0c7801f0062 0x1fc20c0c6970721 0x2c843ea8681082e) (w 0x26044a08965065a 0x1e4c6b585750e0a 0x70c487912912de 0x3b4406b830e8397))) (q (q (w 0x60459788bb01a6 0x37445c8d110396 0x15d46b5851b12ce 0x44a44b7874b0f26) (w 0x209c09b890f132a 0xadc46981c3031e 0x24c4018892100aa 0x11c40c040d3803e)) (q (w 0x22e41b28d7d052e 0x14cc5fd83870982 0x259c34b8657051a 0x248428d89ab0a42) (w 0x1c1450d87030e7a 0x11c485386d481af 0xf440c082c9046e 0x234c1308297079a))))) (q (q (q (q (w 0xd3c7df8f0b16d2 0x2d944c98f73062a 0x1b74085894110ee 0x2e644b7874b0e0a) (w 0x17ec102865081bb 0x1d742ee87af0f86 0x259c5b084411932 0x265426384c301ba)) (q (w 0x1e4c06b85750982 0x1c0c4b78a4f0fb6 0x24c449089411732 0x35e07c8675121e) (w 0x2004423834f2025 0x7040db88d3104e 0x2d406b81c3037a 0x227400f89310062))) (q (q (w 0xa2442340dd81a6 0x24c406e90731eee 0x22740188921003e 0x1fc209bc90f01a6) (w 0x19f42ba8d6b059a 0x25bc20a89810f26 0x2e645b98b690e0a 0x7047f388008303)) (q (w 0xc541a58b0b0302 0x211c4b28941026e 0x24c406e90731eee 0x22740188921003e) (w 0x60209bc90f01a6 0x25044698a830386 0x6020c7c965113a 0x4dc41381bd0646)))) (q (q (q (w 0x3744b29073031e 0xc44908941121e 0x34c44e801f1262 0xb3420d87f081a7) (w 0x19f434085751ad6 0x1c144b789810f26 0x234a06ec1a716d6 0xa341c383bf2172)) (q (w 0x15d46b5851b12ce 0x2cec4b788470f26 0x4de0de80fd034e 0x1b620e0c0f90dad) (w 0x3e461741cb81f2 0x7a607c875883b7 0x1d720fdc0f907e5 0x3e4518420581f2))) (q (q (w 0x8de07c8760840f 0x1b2a126c0f90e21 0x3e464c428981f2 0xb2607c8be2857b) (w 0x3412032c0f900c9 0x3e432942ef81f2 0x51e07c8146861f 0x1b92192c0f9180d)) (q (w 0x3e405b435781f2 0x82607c8208816f 0x14ba06fc0f901bd 0x3e40af439181f2) (w 0x30e07c80c282bf 0x13421cec0f90941 0x3e428343c581f2 0xb5e07c82d687e7)))))))) (q (q (q (q (q (q (w 0x127a20bc0f90dd1 0x3e4165443381f2 0xa8607c82a08597 0x10da21fc0f91019) (w 0x3e47d0443781f2 0x119607c8598889b 0x2b5a07cc0f91489 0xc7441384e10c0a)) (q (w 0x1a3c1238947113a 0x1e743a983cd062a 0x26ac59b88d30aea 0xe1c1da842f0756) (w 0x175a123c65711ea 0x20a45b28985088a 0x12046ae84ad094e 0x91c14686570ade))) (q (q (w 0x234c6e990da8757 0x114447a84810086 0x1d4c1d580bd062a 0xa3428d85750f3a) (w 0x259c32b82471d6e 0x86a05ec4f111ea 0x55441b80250512 0x322c42384bd02b2)) (q (w 0x25047bb810b1732 0x1c243a9852110ee 0x1f6c3c987770f3a 0x86e4878d6b0f2a) (w 0x234c123c3a9120d 0x2e6410d8847028a 0x243c2d385fd1eee 0x2f46b5879d0e12)))) (q (q (q (w 0x2f65628305113a 0x1e420b4c1691585 0xd7c022421b8132 0x10be34c86b28757) (w 0x145a228cf270089 0x1a5c5ad449f8d32 0x129e34d8bfa8943 0x2e82240c481167d)) (q (w 0x3412e44ad9566 0x134602a86c484bb 0xc1a272c69b1351 0x3bec35a43078cd2) (w 0x14164cf8eea8a07 0x1d1a283c56d0bc5 0xddc482450b99c6 0x145e02a8d3886ef))) (q (q (w 0x34a228cc2f1141d 0x28745cc443b8876 0x42c68d452f8216 0x20fc67e88ae8a9f) (w 0x2c4a2a9d051126e 0xc8c07c455588e2 0xa7c14482068acb 0x161214fc2fb158e)) (q (w 0x2e8c69545678aa2 0x15a642487e1066e 0x8aa2bbc22d1c35 0x35fa115c7b7010e) (w 0x21344938a97029a 0x18345a989668afb 0x302a2c1c9611d5a 0x8b46994585863e))))) (q (q (q (q (w 0x16a64e88c5e8b33 0x6ec4988979104d 0x23d46eb8de30386 0xb0c1e745ab91a6) (w 0x1cf42f483688587 0x11e42d6c7030f0a 0x256c001810b1732 0x1122dbc29d05e2)) (q (w 0xa743e685e396d2 0x22410445fb9172 0xe5c13486ae8c0b 0x12ec762857484d3) (w 0x1d2c3a887770f32 0x2e400d815e8c17 0xe7205cc05d023e 0x15d420e801b0a3e))) (q (q (w 0x1bd43cc811f023a 0xbec5b5805d0e66 0x57e07e81bd19be 0x15d400d815901f1) (w 0x1e6408f81a71396 0x3f40de86f50dbe 0x147c31489a28037 0xa240fd82a502b2)) (q (w 0x39437586ed0e4a 0x108400e80bb0946 0xb340de811f023a 0x106c14f80c28177) (w 0x15d40ac80230a3e 0x25bc3ce81a71396 0xb3405d86f10dee 0x1ccc564868105fa)))) (q (q (q (w 0x3f40af801b0fa2 0x89a05dc4d9037a 0x6f4378896f12ee 0x13c418287cc8187) (w 0x147c28e899681f3 0xf442ba826b047a 0x25bc16a874b0f26 0x3e40d386e7083a)) (q (w 0x6f4061811f023a 0x30e02a88d309b2 0x6bc5e98c431e0d 0x3e67ef856f1e0a) (w 0x36a07ec56f1382 0x70c4524227815e 0x9ae0e188d8847b 0x80c2dd827f08bd))) (q (q (w 0x7fe0ff83eb07d2 0x2e9a14fc2df0279 0x148466c41ff83fe 0x21b42a6816e854b) (w 0x166c60e868082df 0x1dfc3bb87350f92 0x163c85a8409097a 0x15400183230202)) (q (w 0xb562378d54859b 0xb7e57a89cf15d5 0xa0418a821d05f1 0xda41c3824f07ae) (w 0xa74399874315ea 0xf0431f821885f3 0xb041a08228860b 0x56c452422987ca)))))) (q (q (q (q (q (w 0x13a441c42c1918e 0x1b1c112822f00e6 0x3f5476f8a46873b 0xeec1398281043a) (w 0x2c9c1ee8763062a 0x6bc621838715aa 0x18f2025c0550096 0x18f2158c2b10cb6)) (q (w 0x2b7a173c2e705b6 0x20b40ad829d0a42 0xe1c1d483bf1022 0xf9680f90bc87bb) (w 0x11a20ec60d0f65 0x22ba004c009001e 0x1834854400f847a 0x8f61358936808f))) (q (q (w 0x2162027c04f0f21 0x1ffa00bc017037e 0x8e439b426b837e 0x5b632c816c8843) (w 0x235a237c6112151 0x11bc44b44a39c6a 0x13660df87ac88df 0xedc1dd8c431dad)) (q (w 0x3f9c80581af09d3 0x6f4412451da016 0x2d54412451d8a3a 0x402c28e87ff03a2) (w 0x402c0e8882509d2 0x13a628e87ff035e 0xd2c1a28bd31dad 0x1ffc0e8882509d2)))) (q (q (q (w 0xfdc80581af0a3a 0xace159862283a3 0x7640e943f7830e 0x42c48f8b3b108a) (w 0x74e02a889b121a 0x190c187861b0481 0x1e9c14686c112be 0x147c1028697077e)) (q (w 0x35ac24b851b1f86 0x1e4c20a84bb0aea 0x25bc5b989811436 0x22dc4d6815b0e0a) (w 0x24f459d884503a6 0x226c486810b03a2 0x1ef2120c91f00aa 0xa364d687030c32))) (q (q (w 0x25841468a3b116d 0x264c3218ed712b6 0x229c7888f970c4e 0x13244af834f0d22) (w 0x7442d082410982 0x247c48680551136 0x1f6c3078ee88483 0x190c42289c70e06)) (q (w 0x257c1a786911c2a 0x130426184c9098e 0x10c0e989611f86 0x226c48681d1127a) (w 0x9044a8891f00aa 0x257c1a7851683a7 0x15cc4228f770992 0x243412081d3158a))))) (q (q (q (w 0x74e48f80551136 0x5344af8e151089 0x3f0c3bd8bef0992 0x226c08581d10086) (w 0x247c0e9847900aa 0x2df44224241921a 0x2da47e18523062a 0x22dc14e815b214e)) (q (w 0x247c0e984790482 0x226c486810b03a2 0x2f0c57a41d380aa 0x2da438183150e7a) (w 0xa7448681d11732 0x90602a889b116e 0x11543378d910c11 0x1b0c36080f304fa))) (q (q (w 0xefc7d5819d033e 0x5140a5884503b2 0x74c34c88b70482 0x3d1c1ca842081e7) (w 0x1e4c57a829905fe 0x1c144b7873d0dba 0x52c7f891130e06 0x3cc28d854d108a)) (w 0xf240e8893d10e6 0x74c486810b0232 0x15444d88b7053a 0x1e7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491030),(2,1728663),(4,67706487500997273905659937),(7,1008911882129981473),(9,98967590600851),(11,7084207329024163233825),(13,8701401337294232517352080477011993),(15,131956496031856),(16,69521462560307874039029849),(19,103375185313602399407587400),(21,136904701649097),(22,100065826226209),(23,8486502164842085818465),(24,131956093378672),(25,127005874872384),(26,136904768463029),(27,1139543211910078497),(31,132506050805902),(32,15503646784),(33,16980123835),(34,1523798),(35,123158188138529),(36,1126006572424061101),(37,65893578463474191839272993),(38,9335174024612338540658),(39,72543850833281343355224119),(41,136351992373368),(42,1581239),(43,106115490029721),(44,69288159443515199456957103638206169105),(45,86447346691911527884062752),(49,52174531574135881825911143057186021425),(50,19109802627395240610011181250072821792),(52,837753100084658209),(53,15637889193),(54,1085491220154171552),(55,1121523863517569138),(56,14564114486),(57,103916399558813),(58,8891893643514170794013),(59,539798078894022058797917536278),(60,1139547610090717298),(61,12618117929805699014681),(62,58638805916562365965541518),(63,3578961116714380795926),(64,126034796857414182844719159),(66,1135029166519304307),(70,139104932905062),(71,11409694859),(72,1135043460572610649),(73,87971199066247),(74,128105185640590),(78,104878779481598909382877239),(79,5030631850959625708466891609341978),(80,842273747176202390),(82,75264192533143952200892568),(83,1121520015293784209),(84,2398328957551801221134),(85,8892339555959957332059),(86,67706930227349846402121864),(87,119861331779699),(89,1121520014421336178),(91,37782621648653506423570461),(92,26127463994133958726140578880025561940489595437071),(93,20106601917395090568547027024315908121),(94,5050914259049611347184027532197920),(95,96722109214379864847237176),(96,9298280541962477576307),(97,4868231427504917901842192254836758),(98,2028471242300489109506482273075206),(99,16174760105),(103,30409133005208674505372812331022811162),(105,1080944732324888602),(106,10588976087196683132960),(107,41377089701773411208414184739124232210),(110,164715609117155299606559870837244823814166),(111,1751932692922064902),(112,13651113095330942828587),(113,136351992594552),(119,4462657536921223530864991035064458),(120,9224493565668645888173),(121,76471679371591398235914337),(122,534854175943384603354314457224),(124,106112536551457),(125,1359887),(126,9664471073),(129,136902151209141),(135,36573585103551081893511182),(137,12215058583),(138,98968060395688),(144,15975398314778928021559),(145,1035949424625729650),(146,127005942538291),(147,1135012671697158205),(149,16107372568),(151,1794235),(152,1008909129190473792),(155,41377089429394565404126880633373016089),(156,626473226929615794561485283480),(157,37783396492984790827851801),(160,14832787611),(161,12214255649),(163,1841990941238583302),(164,6899906541816393212058),(167,1139547611097399488),(168,940939013525403961419945697309),(174,708176663915698833779585720342),(175,2028481148239097681589661222584345),(179,1080969471202172961),(180,842273747042017394),(181,36573216069578322816008206),(182,9187514493733734596722),(183,9335178523264364863674),(185,75264524651116065562009691),(186,9003029044096224927858),(187,106114483200153),(190,842266599142613106),(192,164715609117155299606560010449384571666458),(193,36574286084332232873795634),(194,1017936123883069554),(195,126456052400296),(196,8523395681581841006734),(197,1013430325701976209),(198,1139534413803233425),(199,337599988720117791765793691190697963216922),(200,1117016414861107254),(201,131956831862838),(202,8782838011740538888822141059792921),(203,1040455771287380118),(204,517287690242628605853346771535619414253600),(205,86745039725303814443991066),(209,9334926302439617380466),(210,594277112176903336191989309465),(224,1823976541990764550),(226,8302034751047253639325),(227,11806208973589243469849),(228,123707273224246),(229,1841990940500246534),(230,1121520015294079133),(231,4612122915974116999197),(232,7114334241),(233,981890831907373153),(234,704545),(237,307039356319764441765379637276),(238,9224214310602019102867),(242,15100747921),(244,1787984033285242952),(246,15033966688),(247,6899906537418346700947),(251,32040223802813787805122570),(253,1805998431794724936),(254,1117024662070820966),(255,94018043199622),(256,102816686727334),(257,124804368777350),(258,1824012830304206920),(259,1747451636638908488),(260,1751930493898776586),(261,873793445264703622),(262,873797843311214726),(265,842273745968218226),(267,544759813944144032382082695302),(268,626473226634449878832584818869),(269,1080944184515412080),(271,1324114368224616454),(273,1384583),(275,539807447921874420545266802803),(276,9187518980838674210931),(277,23021438677869666550374080237026789085668188618778),(280,511804786755282129721090455014657052999714),(281,1121528811319779462),(283,1837523629186318408),(285,16846119026),(286,1135030264285593633),(289,846825948315481241548315213846),(290,1040442028130091145),(291,7121285477951719293042),(292,41376886875201497527995026468474675232),(293,128102769434758),(294,1769969634775760968),(297,75264635128894884081246356),(298,9335065933273478987933),(300,127005874348055),(301,8228090128972100378763),(302,6899897523071393882256),(303,102266125508746),(305,11806208974138261200928),(307,10589430975497790742550),(308,114859537981668596111482906),(309,79171951271969),(310,351604291002770912147912523802),(311,132506655113358),(312,1116998272919207993),(314,1414166021082071069),(316,1013431974969450649),(321,11408826383),(324,1751918947952836614),(326,2535588436701122026115418556915744),(330,1126002723596443675),(333,1121502420288675873),(335,65288783476259050132545686),(336,143617366974359995321851920390),(337,11289920813158069854226),(338,309519770017737215010201092110),(340,6863017558367844589683),(341,100617462112370),(343,102816485367922),(344,9224493548622859886706),(345,16846299307),(346,102816619585650),(347,100617327632498),(348,102816350888050),(349,950361788171845811),(350,63140865398124028221031242144504447048),(351,819754100241612915),(352,981890284365807643),(353,284745856294081232413839851546),(354,1013430327178756290),(355,123709823656089),(356,36272091640008665385730100),(357,47688082829932397421023843468236267546),(358,69822587070956069462663193),(360,139103724904664),(361,14020088496554242416693),(362,127005875413142),(363,15052993577442018517068),(364,9187564036076602826866),(366,22838539083455979003674772822384681449595234344992),(367,299616248522722925113529073690),(368,1139548159443640499),(369,5050916745813859631628070099001458),(371,1126015367980163186),(372,1085495618737455277),(375,1842004685469474822),(379,1035949974717407436),(380,15791282185049337159706),(384,139105067204698),(385,123158188458017),(386,76473782548139624455643293),(387,106114952962201),(388,122608432676928),(391,7626493056676983223126425174900808),(392,9335183041708808675494),(393,8597025012095827361942),(402,33853944816845430664527916),(409,56524034345510701504708722),(412,136904701403248),(413,132506654793901),(414,139102919434355),(424,9334894774494520754291),(426,126035128862779262621941786),(427,15053106169082507141192),(429,1116994424628682904),(432,75566202636106131213205618),(438,15201202550773226414105),(440,15503540359),(443,846818694760563553773871104055),(444,69822218275691683023429723),(456,15052993577442286829597),(461,76473782584190411304509612),(462,69823694204402852554842266),(465,9003006506854553919602),(469,704571),(478,873801144329461894),(482,123623216840922668328001550),(483,1135039609463734417),(489,8523269563748166377586),(490,67707889516590671866576951),(494,32071459162485301580899266714000613400),(495,9224214309501433757843),(496,16846184635),(497,15503532174),(498,67706967098324394536214624),(499,65892212823396703455674390),(502,931007081019835621766788350008),(504,277328793864097631546246447120),(505,3568508561317665567577431767834423961730596874),(507,1130536013057671336),(508,2547993),(509,127558852591731),(511,1121502422638174368),(513,10552541996447690915854),(514,86447494099214436525146126),(515,116561924391106),(517,1468229558448218118),(520,126458737000587),(523,1254459670602641915910),(526,80273610948721),(528,2434136759790973803798492159950872),(530,74962293196215708750135464),(531,5111706996737877855719272752013344),(533,15237447501882203758617),(534,849264650346164774728439889952),(535,139103322202307),(537,386577386038335460941741772061737450971162),(538,1558304301049856011),(539,64470093344386203849759068954793607185),(541,1794187),(542,8892371077308588851258),(543,117578587760863920963895313),(546,9335074941020543549608),(550,2535548817784198423395765091368994),(551,9150593986733705986141),(552,86322065752150),(553,15436529718),(555,127008761274551),(556,819754099772031030),(562,14315123814493904920648),(564,309519770017737215012013080598),(567,126458871152673),(571,1013416031648391321),(574,2332724718724998253256490438705158),(575,12470404365078758055954),(576,1017933375104016498),(577,846853145309220564801958363154),(578,120410819158130),(580,117112149532786),(581,1017933924591100018),(582,7505108112779465355210474054443063),(583,1139534413803290777),(584,1139534415615557826),(585,9150666051479267770566),(586,106390084357094681826557981),(589,1022573837773095336522956595222),(590,106115490029747),(591,1139534415481421978),(592,1139531664151781490),(593,1116998270905679905),(595,1139544860908806301),(596,1121520016837673154),(597,1013429226861772953),(598,1040430481982980264),(599,2213875024315052933142),(601,537320987417808517285672173590),(602,23112782398160493931781146104996713171454676697110),(604,105563317993505),(616,123708011454487),(617,309519770017737200168606105614),(619,12953493683),(620,74960485185565614680776737),(621,9187491980132570366109),(622,626473226929687867000272519362),(623,995415927595483293),(625,8855279414832968810608),(626,9335151504415446753448),(633,3247018808625516978190),(638,1008901434487865377),(640,1099002568859426930),(641,12483657863),(642,554663031141388825653586690108),(643,75264524637605818181157058),(644,277330306866150144393750085666),(645,708167595791415050852201144334),(646,1417355),(647,1008911879848075288),(652,435601975798364899486815421310841001345046),(658,127006143873207),(662,8228090129521117946003),(663,3210102802481504583706),(665,1139547609688113266),(667,123709890494606),(668,71284395073505132211378290059744043040),(670,1013431426891710658),(671,1126023616599269491),(674,5132066196709777698117437411999896),(676,9335169526510470668403),(679,131953609859095),(680,1013431425616593053),(681,940910601038970794523507818588),(682,7784917850759610236942),(684,9298276029017134923869),(685,1035951069798907993),(686,41875225666782005104206695762565955729),(687,76472823096761508843749433),(688,1135030266232520860),(689,842273746773524594),(690,25577627984503713000079161318581366893230698872838),(691,8302007720652993462429),(692,9224493553021040894066),(697,12953297049),(699,1121528813870047413),(700,213862125977699),(701,4125806661722910743014263376384913609589063714),(702,5111721883150033908855731084591126),(703,1121515617918664857),(705,16913473660),(706,7626953570371634206016490975977494),(708,12618009843414642122777),(709,1085494518286459016),(710,1884387),(711,1859699),(716,15503646865),(718,122060422086727),(719,134702188298408),(721,15503646862),(723,14899699826),(724,309504657079788835163043348512),(725,1080985969245421601),(726,5821316502922524411052459575951382),(731,594245979606776985056666976282),(735,227051298832406),(736,13282160193960348811304),(739,107215269855265),(743,123157450194977),(744,7870367244415686452791706793541649),(745,1139527816330846322),(746,1080992019110232232),(747,16980361330),(748,1117024664621220008),(749,1032517555239932545706618224699),(752,1032479775976032704315389599826),(753,6862441027239011418138),(757,123158390112289),(759,8855504620655008465011),(760,1121528812595069101),(762,37783101318056363772248104),(763,132504104689824),(764,14020088496555383291949),(765,594277112176858300195111624736),(766,16711934121),(768,123155772473377),(769,1139533315029967005),(770,14351814606018777849871),(771,36574249204354882725953561),(773,53340344482982234131238060359843840022),(777,12282314921),(783,9335151500016058122428),(787,1121515066619011186),(791,13651694059681800183858),(793,134705409581170),(794,779210707002597518),(795,12685099174),(796,1126034062429536370),(797,1126034062429274226),(798,1126034061355532402),(799,1139532215182966941),(800,1008889883777048600),(804,3357577669831192477718),(806,76471457992662962175631414),(810,14899765390),(811,139104933027954),(812,136905641074802),(813,136905640812658),(814,981890282352754721),(815,139104664068210),(816,134704470073458),(821,43223710147104724562149408),(822,1135043461982355571),(824,1135041810500321395),(825,76473745587110128620609650),(831,132506252230816),(833,238055407747094),(834,1035930730847641768),(842,1843395),(843,16980598898),(846,7158178972145177116786),(847,58334913813285427608764438),(849,1135045109437907059),(851,542278190656160757165270925459),(852,1121515067021910185),(856,1040434330541932691),(858,12483657894),(860,4611951758295341178902),(861,131956428963929),(862,871585956698595177194806755360),(863,119860392173706),(870,1445703312900284466),(871,123617277192009961460531234),(872,131956831649820),(873,14315123789751604543522),(874,2312442300355490579888528234397714),(877,15089887040847405711394),(878,3449143),(879,3514655),(880,3547451),(883,2398346976348357214230),(887,1139543211976966304),(889,3449113),(890,3514649),(891,3547417),(892,1067475719784079514),(893,3416349),(894,136905305407657),(896,127558852821161),(899,9150593972441799458873),(900,3547423),(901,32040223946946570214768650),(902,309521584107469935555471933472),(903,6863017558368784269427),(905,106664977424553),(906,136355616710823),(907,3186983),(908,1080947477815173175),(910,2398342468350481932302),(911,128108004294798),(912,1139534413803561113),(913,98967590600846),(914,3186995),(915,1139542660073562226),(916,1892487),(917,1860102650487038007),(918,7505115550092362133623752429551632),(920,2066283061724913516558),(922,3547447),(923,2434136759790973803798492227059736),(925,3383611),(926,3416379),(928,126456388042925),(930,1288129559186898970),(932,16913399932),(937,3547457),(938,3187015),(939,26296165943667166837653518),(941,13288718411),(943,80273610948709),(945,12081004712),(948,15503253619),(949,34760528465067011962527794),(951,103916131229862),(952,3187027),(953,103371201177185291808202822),(955,3383639),(957,284755528881373903497283764246),(958,3514711),(960,4523440386501836109656362402119705),(961,3383643),(962,3357676757270472687638),(963,9150449853955188408377),(964,3514715),(967,15503999111),(968,1080944184179867760),(972,3514721),(973,842273747646120104),(975,1116972981198831736),(976,96722588838731325175726112),(978,85769021251611),(980,37783212025546253091217437),(981,36574286156377732552253472),(982,9150449851753615007760),(984,11585118278275161350194),(985,80273610948714),(986,136355079839911),(987,12684992654),(988,134704335569011),(989,3416435),(991,2810220604473104806978381822246343596781035552),(994,837770698042974323),(995,122059213955211),(998,1080983769819512859),(1002,436896997308579865),(1005,3416445),(1010,3383667),(1012,85766269313052),(1013,76171477306276166877380750),(1021,122058676764705),(1025,76473782579684614801621107),(1029,132503232143528),(1040,810742502202212376),(1047,1121499123834855559),(1052,5071082778474573694395671662149766),(1056,104576695600647841765367834),(1060,1121515066753458290),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1069,1099004767882682482),(1070,1098981675721973874),(1071,139104932995288),(1072,98967590600790),(1074,981864992377716826),(1076,1008886590141939808),(1077,100617461899411),(1082,9335174024063052259442),(1084,623997043586536433429639331955),(1085,1121520564580032626),(1086,3394610782210772647950),(1088,1013430326775996573),(1090,7158183480144126066802),(1093,36890539555423013664474058918764658803),(1095,9224214310050988122227),(1103,846779544618819698),(1109,58639839069354975934070898),(1113,837768498281513018),(1117,1139547610090455154),(1120,4523517142111253088184276723220594),(1126,12886179873),(1135,842273745766621298),(1139,15436832973),(1140,10588976090494949449784),(1147,76171551124775457265172594),(1148,76473782579687361432887411),(1155,846779545558401138),(1156,15436873824),(1165,981883686357368922),(1177,106115557187752),(1181,1035949972367810657),(1183,36574175444400187866800160),(1185,344407298161287724538416036308078697906198),(1189,5132066193687167942613496400592992),(1191,36574286124867380379582496),(1194,1135044561695432818),(1198,626472622134502461034737270899),(1201,9298280536463375671411),(1204,1098993770350174322),(1207,3383583),(1209,126035128903319903525101618),(1210,14899568779),(1211,1288079525166710806),(1212,8302034738949739716753),(1213,14899822737),(1214,4612095891077146583065),(1215,1072123478535466805773294043161),(1216,3449209),(1217,4464621020978478514208),(1218,1121511768487010418),(1219,1008908577555570715),(1221,6899906541266771706006),(1222,309521583664748077784295014425),(1223,1035947773545725979),(1224,2892063),(1225,1139547609419415666),(1226,1080987066072694873),(1227,594245071879327059109264850984),(1229,1059731987518848873676346228762),(1230,67405658066203811763257500),(1231,123155772538913),(1233,29319845736440270149648410),(1234,3210026235240592629789),(1235,8458383828544200429253820173221914),(1237,8855419025868775497821),(1238,10551947485560669921312),(1239,86441775180671684853588023),(1240,8855301932278463569979),(1241,67100622273804803150331930),(1242,106114483224718),(1243,14898749455),(1245,16108011627),(1246,1288079525166710798),(1247,619007802780847642613046009870),(1248,123158188392481),(1249,67404551261560489238675571),(1251,10551947485560401297437),(1253,1288082823433101326),(1254,1139548161054187691),(1257,123708011520153),(1258,8154325639884241059904),(1259,559616303415044578916955267186),(1261,127558852821175),(1262,1017936124017287282),(1263,9335133487815766483058),(1264,2398346971950310670350),(1266,309521584070576447957808676896),(1267,1139513522008596634),(1268,98967590625448),(1269,9298010295746184970396),(1270,13023964301730452537376),(1271,37782916774043986778521632),(1272,309521584070549411513952895005),(1273,9298276038363789492392),(1275,8265006116423945207841),(1276,2580767),(1277,4612208486017445404701),(1278,1134987379708313724),(1279,828762948831117480),(1280,67404735729000126688329882),(1281,139101174341792),(1282,15503646890),(1283,139103322202272),(1284,3383607),(1285,36574286084320138514333728),(1286,1445703312900284454),(1288,869297544634531894),(1289,2810167),(1290,2066283055127843782678),(1291,9335178522162168692904),(1293,3449175),(1295,9335178533707980316787),(1296,36573843362474465589395478),(1297,2547999),(1298,1292563332980850710),(1300,127005875388566),(1301,1126032411014422701),(1302,1117015865104736310),(1303,15101264032),(1305,619028659481759493526752960646),(1308,16980361403),(1309,106115422945453),(1310,1117015865776078881),(1312,1004406083547447435),(1313,29319845722916825407553568),(1317,16980361435),(1318,2048225),(1319,3416411),(1321,1121520016971997387),(1322,9298280537558256320614),(1323,12765664863547799822362),(1324,1121498023584948377),(1325,12654984380961251581974),(1326,16980517069),(1327,132506654916777),(1328,284752808613717738307371589654),(1329,126457260597382),(1330,76473708689116182483411059),(1332,8523413677836462268531),(1333,9224353920541133176946),(1335,8486484121853924925523),(1336,75565907348602558692524188),(1337,8486340029205837258813),(1338,1126024162059640946),(1339,9261130318940826394688),(1340,15503745190),(1342,851280397144834163),(1343,2398328957551801188366),(1344,12953518113),(1345,9150666030035837517881),(1346,1008926173768187931),(1347,9187564043225642999922),(1348,1532043),(1349,1966183),(1350,1126007121710071922),(1351,1035930179346415643),(1352,67405658070711260083880082),(1353,842274297670213779),(1355,1135030266030686301),(1356,1121528811319795827),(1357,102266863780012),(1358,1974377),(1359,1855615545748684856),(1360,287236849089221411937397956634),(1361,15201202550773159305241),(1362,4650222660586834785576829564339903280758104081),(1363,1080983767000817754),(1364,1818819),(1365,37783211994006760236449824),(1366,37783211921949166198521888),(1367,3039543),(1368,284752808613717738307371589657),(1369,98967590600871),(1370,626473226634413850035565854877),(1372,1126002723596443802),(1373,37783396497499936803749944),(1374,869297543762387097),(1375,571983612040409045366091284506),(1376,9150598492536517689496),(1377,842273747041992818),(1378,1966310),(1381,37222278560237887437003879249375002760),(1382,455612715245090992391564951686),(1383,1116998267818156087),(1384,16712081577),(1385,4464580488031405129753),(1388,75564800543960885569601651),(1389,9298028310144627318940),(1390,14020088512500852293692),(1392,96723216019022085041291296),(1393,75564800543959236167942259),(1394,9529810983),(1395,6957492967278382196123699555794976),(1396,1116999922856960055),(1397,11806461178467179749408),(1398,9187564043223227007144),(1399,9150404801458388541468),(1400,19647258430258388293386262),(1401,1139548157295632477),(1402,11585073225236054728730),(1403,137455329632370),(1406,9335174030110500823154),(1407,1121515067424546930),(1409,9298276025712023183453),(1410,1004418178309595250),(1411,106114483200033),(1412,1396207697464320022),(1414,132506655146185),(1415,864770300876505137),(1416,106115355639965),(1417,3210102802481504583694),(1418,9298280537012527595635),(1419,1288061931168702486),(1420,8458383828544200429253268336779290),(1421,75564763627946491797192819),(1422,1288079527045734425),(1425,113643639274792352479641625),(1426,9150670534185221095576),(1427,12953493664),(1428,9224493557421100908658),(1429,9224241334398806737050),(1431,1139547609687761010),(1432,96718677800160054364004384),(1433,792375327445592968764011765785),(1434,100616656593031),(1435,136905573990569),(1436,1292586425544015904),(1437,436899197539819542),(1438,1288077324331466777),(1441,3394610777814538125334),(1442,37781330205426611501801486),(1443,123709823656081),(1444,554655170651310261786093240345),(1446,132506050805775),(1448,15101149382),(1449,16712081639),(1451,13873036977466138697753),(1452,9150666051479267491982),(1453,9335178522162302787698),(1454,85772108693537),(1455,67405658066206561146208370),(1456,12765709902292852490266),(1457,32039338462675541940060166),(1459,1396214294534086678),(1460,3209985700644520198170),(1461,2066283061724913549334),(1462,3247018815222586720270),(1463,75566202636120976365076594),(1464,3247018808625516986390),(1465,3247018808627060539418),(1466,1085494518957400233),(1467,103372308143979644079464536),(1468,10588994101595125514272),(1469,869297544769020057),(1472,1794162),(1474,1126003273486229651),(1475,1116992773347090489),(1477,1121530462130856089),(1478,67100622278310050165686294),(1479,127006881923187),(1480,12655551868601241182233),(1481,123709958094937),(1482,72842245135698900338270233),(1484,1288077325875019802),(1487,1121515068766748786),(1491,126453636219014),(1492,123617129618052973334986786),(1493,1126034609567867034),(1494,1121530463808970968),(1495,1080992019110232231),(1497,1558296054712582203),(1498,139103321718941),(1499,2048219),(1500,1121530461929537689),(1501,16980385906),(1502,1396163716999209010),(1503,73752592536779443454320793),(1504,14899961970),(1507,9224241334399142174874),(1508,15101296856),(1510,1020138760306157779444352876609),(1511,873796745410429074),(1512,76472675504793974727721098),(1513,106114483224733),(1517,9150593986729276547159),(1519,1013431975707648145),(1520,1040451372636127255),(1522,37782879880561336984756250),(1523,18943527341844850648433164718503567378),(1527,3394610782210772647958),(1528,37783396492986989851140125),(1535,106664037671058),(1537,15101296800),(1540,13651113095330674655303),(1543,10589516532345838510105),(1544,157240564908054),(1547,1558314196654506013),(1554,9039909001651069100186),(1557,111838699131638170830815282),(1558,106115489833105),(1560,1819510327235371014),(1561,37783211944481459865616416),(1562,37783211944482009621430304),(1563,299610809352780439751368302624),(1568,1004406083547275403),(1569,106114214789273),(1570,1139516820744831129),(1571,16175128777),(1575,75565907353110006476275855),(1577,710652844971044110869247524896),(1579,136904701657289),(1581,11806479192865622130720),(1583,11806479192865622065184),(1584,1139547610493149365),(1585,1139547609687875765),(1589,8228090130622240235674),(1591,1121523865061089449),(1592,15436283928),(1593,1035927976699158551),(1594,1288059731944095769),(1598,136905372786883),(1599,1292580925569687590),(1601,36574286205931623916429337),(1603,37783396492999085485940824),(1604,554652147266809534891753209882),(1605,1288077325875019790),(1607,76473561164692741804105885),(1609,15101263905),(1610,106115020071065),(1611,1950108670390173718),(1614,16712081609),(1617,16174915757),(1618,1135030259722166361),(1621,139103657795805),(1622,103371201222221288081719318),(1625,12550774929),(1627,309519768837001462063827255318),(1628,127008761110663),(1629,34760233285634986286137366),(1631,1121523315305160857),(1632,2072795),(1635,12618090910408166268950),(1636,12618090910408166268998),(1638,309521584070535900715876286496),(1639,67405658070711260083880087),(1640,34759975017706602023297038),(1641,1441187618644951069),(1645,1139547609419407541),(1648,16107405340),(1649,119859250954267),(1651,139103322202328),(1655,5387097863744826253409),(1656,85771571511329),(1658,1008906379672862737),(1659,1080963975791517750),(1661,9297978754048064987190),(1664,1269899),(1667,132506051100870),(1668,114859759342597481028821024),(1669,1392785),(1672,11806208973589042167833),(1673,1126002723327918234),(1676,29319808829438023770046493),(1677,16107618358),(1678,12214657078),(1680,132506051100743),(1681,8486398574354611904646),(1685,119861331779730),(1689,1360017),(1694,15503540393),(1696,544755278406032920444406988938),(1698,1288079523354746894),(1699,8265006121920630620221),(1700,5111736709112541453140393948839968),(1701,571996609764109550677930729494),(1706,127005942538390),(1707,873778601589293190),(1708,127008157278374),(1709,16644882552),(1713,11437499272096421175334),(1715,1117024664487215239),(1717,12987070831177367224352),(1718,604182447245213543775353888851),(1719,132506050961550),(1720,1121528813870399654),(1722,15101296729),(1724,132506587816070),(1725,11437499272096353927190),(1726,1540279456911474743),(1732,3209985700644520198158),(1736,139104932995265),(1739,1126006572088516778),(1740,1126006572088516781),(1741,864790096045736000),(1743,8043645190834743615543),(1745,36574286124867380446691360),(1746,1004405533187612826),(1747,1116998273120755879),(1749,1126002723596443818),(1751,1042415336882693115867868577814),(1754,16980517037),(1755,1126002722790916238),(1756,981890281547448353),(1757,837748703112208442),(1758,8265123232005697019962),(1759,6715317457704702402614),(1760,792349332072929274772731658272),(1763,824258249557745814),(1765,981886985562406939),(1768,136902151053472),(1772,16980385979),(1773,15436316700),(1775,319503),(1776,11806461178465904492561),(1778,36574249208860685067837495),(1780,12483764393),(1786,16107700288),(1788,136904701657257),(1791,15101149329),(1794,12765664862997775466555),(1796,9150404799260976144438),(1798,16174784685),(1800,123155503849561),(1801,1117015863091470423),(1803,7859263322892843270280),(1804,136354475475033),(1806,1008889886528970839),(1808,139101174431917),(1816,1049465171913851014),(1817,999918977533722762),(1823,123709756276893),(1825,1121528813870096557),(1828,123159866613912),(1829,37782289463144991978422294),(1830,15906324646),(1831,15436824666),(1832,65588468875105984730890262),(1833,132506654818487),(1835,1163303),(1837,2312442299146564760276648040136722),(1838,16174760102),(1839,9150666051479267647654),(1840,9335052420824926757018),(1841,9150666051479267508390),(1843,14698463374),(1844,10551947470167238508569),(1846,1116991675178483832),(1847,103371422700243763445039126),(1850,1134973634403524694),(1854,981870491076845706),(1855,128103306305670),(1856,9224385467731911721114),(1859,131954281111616),(1863,9335178533709792256157),(1867,9150666051479267631272),(1870,8892199941071967682713),(1872,9150566931049000927325),(1874,9150404784419448447030),(1877,4611951758295341178894),(1878,16913318012),(1882,12550774950),(1884,309521584070549423609117614102),(1886,1126002723126616203),(1889,127005942538418),(1892,16175128745),(1893,986394983572783259),(1895,11437499272096421175318),(1897,1139513522210095258),(1898,10552519497145680920598),(1899,98967590600810),(1900,100616656593046),(1901,1126003273486409875),(1903,119857236893723),(1905,15436562490),(1913,1896107256035295254),(1914,127008761438374),(1915,10200997911),(1916,1008905284121591904),(1918,10552375365460568571926),(1919,15033311328),(1921,12215058455),(1922,123155504037921),(1924,1035926881885814886),(1925,1396163716999208998),(1927,1441187618913443865),(1928,1121523315305357481),(1929,131956428595296),(1930,16107962464),(1938,1117027412326547608),(1942,127008492363911),(1944,1121523315841564768),(1948,1499271),(1951,16107913306),(1952,1121530463808970936),(1955,12987052816778924843040),(1957,1884246),(1963,132506655154343),(1967,9187577550176569983128),(1968,309519770017737215563647942678),(1971,11437274089915626496022),(1973,12550774926),(1974,128108541165738),(1977,1139547609419391129),(1978,3357676757270472687630),(1979,3579078226250094272541),(1983,9335061411529963667552),(1984,12618469225971206258775),(1985,15033229408),(1987,7158165463545855164550),(1992,1012672734756945604285275889698),(1994,206716307021912),(1995,1121528813870317752),(1996,119858981978135),(1998,616561545148398606616316059802),(2004,1121528812863299737),(2006,1896147942395019320),(2007,8264983604474263158880),(2009,16174653581),(2012,113643491624268673533354039),(2014,74960116241692341310070841),(2015,1080962878159519856),(2017,1135026959979126877),(2019,1139547611097522381),(2021,614090803558139176332473483398),(2022,123158188490785),(2023,1085495066498539680),(2025,7084391982655930638369),(2026,837755299107913761),(2029,1288061931168702478),(2030,869262905857409130),(2039,869297544567718041),(2040,1288082823701569558),(2044,626473226929705883596731383960),(2045,626473226929615791812706214040),(2049,1117012566838542363),(2051,1134990677303369817),(2058,12618572823605841420310),(2059,8043649714780571410522),(2061,34759975017706603835293718),(2063,106114483200145),(2064,16643981425),(2067,16644964472),(2069,9224218816399260442758),(2071,1067475172108886214),(2072,1085489570618368198),(2075,76171477058537498595827762),(2077,56523075042764573104979992),(2078,14899789969),(2080,123155503726681),(2081,837753100084912186),(2082,702645111263797276),(2083,75264229494203688565768344),(2086,131956832157786),(2089,131956832206944),(2093,9187564042676491477209),(2094,981868291314892833),(2096,619026846056123071536842342534),(2099,136354877866097),(2104,98416492470406),(2105,1117024664016519257),(2106,15503655095),(2107,1117015865373171770),(2110,12282306699),(2111,131956831944768),(2112,37783396411922195417628697),(2114,284755528844466903997535723542),(2115,9150621010532305518689),(2117,1121528812595151042),(2118,1035933474257379361),(2119,626456299680560257235109888134),(2120,7084207325725359611937),(2121,15436611648),(2122,4543794599349140874029354768793736),(2125,126451958161497),(2126,4888360323475868950154013273432086),(2128,9150287690829337698363),(2129,684613670927802423),(2130,1558296054712647739),(2131,3394610782212584636438),(2132,123158188081185),(2133,1008926176184057889),(2135,105563586494497),(2138,571996609764109550677863374870),(2140,292766964819116057),(2143,1121528812863414441),(2147,12953550881),(2149,16107651130),(2153,873801142584434822),(2155,1022419930287661190),(2156,873801143523885190),(2157,792357190164548257451333845024),(2161,15975646010559141511190),(2169,37782289463144991978422286),(2171,6604326222345617539098),(2172,1012665177679264893948108488729),(2173,1121515066753458342),(2182,127008761233591),(2183,3210102802479558344718),(2185,34759827313132582266470429),(2186,34759827313132582266470426),(2187,1400667868462891030),(2188,15827824379233628250182),(2189,12765664862997775466522),(2192,122058274341035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc7a383930841 0x1b743c98af504d2 0x1c144b7873d0fb6 0x42c5cc8b690e06) (w 0x17e40fd419f853a 0xcc439b8739072e 0x90416782d28483 0x15d411c84c3098e)) (q (w 0x1e4c76782ff1e8e 0x1c144b787db0dba 0x2982120c29d0e06 0x9f62b884630812) (w 0x35f420a80250189 0x362402e810b14c2 0x2ef4399877d16d2 0x10247334299853a))) (q (q (w 0x21c3828a1b097a 0x2dc2b9884485a7 0x22dc14e893d10e6 0x3cc4b080551136) (w 0xb5c20a84bc816f 0xbfa079c53106ae 0x25bc5048c8b0046 0x4bc0e943318216)) (q (w 0x2de0e98b81016e 0x74e05b856f2081 0x1545628a9907ed 0x87451289ca8843) (w 0x4041428281010e 0x226c05b8825121a 0x9fc38f445580aa 0x29842048b8f0b66)))) (q (q (q (w 0x97c13983d7062a 0x40421d81d308aa 0x163c05b8825121a 0x1b2435088b7053a) (w 0x1b2421080551136 0x2d9c31e44219782 0x253c3ce86430e6a 0xb345e044558aea)) (q (w 0x20940e9842112be 0x74e02a889b016e 0x1b2431282b31ed9 0xba489042cd80aa) (w 0xb344ad42e99eda 0x74e0e989510c1e 0x74a166cc2d0ffd 0x1c2473441d38ada))) (q (q (w 0x35ac055879d116e 0x7442b786151fba 0x2dc41281d3123e 0x91a210c0551136) (w 0x2e6445b8845028a 0x102437e8e69163a 0x1e4c38487770b12 0x1a946b584270f3a)) (q (w 0x209402a889b03a2 0x257c0e9891f016e 0x91e48684211516 0x21141df846d0599) (w 0x226c0e9891f1eee 0x256c123896100aa 0x602123c90d0842 0x2ec3998ecf02b6))))) (q (q (q (q (w 0x91c1918f770036 0x247c0e8893d10e6 0x2094486810103a6 0x410402a889b016e) (w 0x2baa0e9c0b70ade 0xb363608247870e 0x256c7678a09153d 0x74c46881d11306)) (q (w 0x16846558bc88843 0x245407f857c884f 0xb5478144e9905a 0x1834820451781ee) (w 0x130442f8e188a3b 0x2074803851d132a 0x2ae40a089848ae3 0x50628086c7088a))) (q (q (w 0x429c3c480f71335 0x15f60ad90a5071e 0xf4405180ad0fcd 0x13ec043878b0ea6) (w 0x20846d2814510fa 0x2cdc73f8315066e 0x143c40d868d0d22 0x3ce41de80551026)) (q (w 0xcdc83040a3902e 0x3692056c6c705d6 0x13ee410825b2076 0x31bc1a08baf0401) (w 0xff427d8229217e 0x27ec40480ad0ce2 0x410c1de80a30c86 0x3ce428788130afa)))) (q (q (q (w 0x205c70c84c100aa 0x15c440e85210d4a 0x28e40d881908f2 0x2ae4410804906a5) (w 0x13043638691166e 0x265227dc8171c32 0x208428e86f90c46 0x410c0a284fb184a)) (q (w 0x2fbc0a68809214e 0x2074290881908f2 0x206c0518f030ae2 0x1aec5688e188147) (w 0xa6c28740a38146 0x207470c80a309f7 0x1b1c55c8f9c8147 0x861bc80208b37))) (q (q (w 0x28c2b8881d1036 0x177430c83248bf3 0x1cf43ed82bd04d2 0x26b45a187030882) (w 0x130c40f8f0302b6 0x203c2908819098e 0x206c40e8e110bf2 0x2fba134c0a30ae2)) (q (w 0x196c2388691052a 0x386214ac6c7130a 0x196435d82bd8be2 0x29ac40b83530d22) (w 0x410c0108f03052a 0x15c440e852104d2 0x17f436384c11036 0x29ac02480a31c32)))))) (q (q (q (q (q (w 0x13043638f03052a 0x38642fe8521102e 0x28c13490430042 0x13ec40e85711036) (w 0x1a42010c81d1c32 0xcdc41782a7015a 0x862b680208147 0x28e02280a30005)) (q (w 0xc3638a330a49 0x423a056c8dd008a 0x114001845104b6 0x37441f2426991ba) (w 0x502192c99f1e0a 0x2cbc0a0c9930cae 0x114354884910c2 0x46c0d343e58006))) (q (q (w 0x2c643a68703079a 0x3ce446090450742 0x231446e81d50d8e 0x21846d2814500aa) (w 0xc15a86a91092 0x38641f29007008a 0x8426589030982 0xf964a5858c8237)) (q (w 0x25fa0a0c1410a65 0x2bfc15788c9063a 0x13ee44989050982 0x195c1e183e50a01) (w 0x2c1c77c43c38a66 0x2b47a543e59ba2 0xc79c80450766 0x39f43588f4a815b)))) (q (q (q (w 0xc3638ebd02e2 0x114402288611b4a 0x218479c83bd1b4a 0x11446e80a30d52) (w 0x386426084cb0006 0x8b448440a38042 0x132e70c84c121f6 0xca462d81c70a75)) (q (w 0x7a468886db0f1a 0x25bc221874b046e 0x3fc3c28977214e 0x1d2c1318648838f) (w 0x25dc0e3896f0716 0x24a443388c90606 0x1eec24641c781fe 0x25dc6448703062a))) (q (q (w 0x224c14e815b120a 0x7a40d7832483d3 0x386426081c700aa 0x245c23c84c5099a) (w 0x28c482802101fe 0x28cc8158d5483d3 0x217c498860f0ab6 0x1aa447286c71efe)) (q (w 0x2fba131c4c11c32 0x36940a28faf152e 0xc0c77c8263077a 0x15435484cb1e72) (w 0x11e44728e190982 0x241401080ff122e 0x98e05181e9115e 0x1b1c7bf885f0735))))) (q (q (q (q (w 0x102a194c2150422 0x149c10387551f06 0x3ebc5f7852f0032 0x25f441f859b028a) (w 0x38642608329126e 0x11e426284cd1252 0x241401080ff122e 0x98c44981e9115e)) (q (w 0xe9c28243298146 0x95c57183870762 0x1474498439b8d8e 0xe6c77c8e1915a2) (w 0x28c0f488af04c6 0xffc1f242638652 0x98c0d78303133e 0x386405181e9115e))) (q (q (w 0x1a4416d8d6c8147 0x241457f865b038e 0xf0c18a8dc083d3 0x2f9c3d842639326) (w 0x11ec131893718b6 0x15446481c71a22 0x29ac130892905e2 0x1cf42fe86c703d2)) (q (w 0x25dc4b7874b0e06 0x22bc48b890501fe 0x98c5a48936838f 0x25dc4b7874b02b6) (w 0x22bc48b890501fe 0x29ac0e3889303da 0x133426288af03d2 0x8408d8917120a)))) (q (q (q (w 0x38642fe86c70982 0x267a0e3c56d0146 0x29ac0e38303160e 0x130436388af03d2) (w 0x133448b8e190bfa 0x28c08d8905098a 0x102a0e3c0210ada 0x1d5470e80190c22)) (q (w 0x12fc55c82071f5e 0x1a443bf8a970a4e 0x196c27d829508e2 0x24a436389851092) (w 0x3fc26284cd122e 0x50449b89050042 0x130470c85fd038e 0x662b680a30236))) (q (q (w 0x351c59e89a70e05 0x2b0c0b48145152e 0x24143638055056a 0xaf20b4c937122e) (w 0x5a44728353173e 0x71c260814104ae 0x14744ca80210236 0x17f4363801914d6)) (q (w 0x7a62b680a31c32 0xdfc0a2831521ed 0x7a41d38b2b1476 0x29ac12b81691126) (w 0x241401086c70032 0x17f40e381410236 0x130470c856d0146 0x2bfc5838a6a8033))))))) (q (q (q (q (q (q (w 0x17f400c8303133e 0x1b1c70c856d0146 0x2eac34840198982 0x62010c6c71572) (w 0x51401040198ad6 0x46e22381da8147 0x3d2a0b4ccc71249 0x31ac134858f16ea)) (q (w 0x1c320e3c04508a2 0x20ea0f4c9151cea 0x241479c8b3b038e 0x163c0cb41c79206) (w 0x7a40e380f71e96 0x260c48780451206 0x241402a88c5065a 0x18ba0cbc9130ada))) (q (q (w 0x212c4f384a7052e 0x5740a2851b0ab2 0x2cf43dd877b210a 0x1dfc3bc80ff0e12) (w 0x15449a892516ee 0x12d20e3c019032e 0xfca0f4c6c708f2 0x81e3a987090dee)) (q (w 0x12f42c784092219 0x7a44908aa30eee 0x98e020832d1306 0x424c19681e91c9d) (w 0x2f32131c05504c6 0x646638eb90eee 0xe3c6664269865a 0x9a44568927052b)))) (q (q (q (w 0xaf600c832d1306 0xaf4194c0412125 0x3fc02a801904c6 0x98e00c8197038e) (w 0x1a0c204877f0485 0x393c2c7822d221a 0xca400c832d03d2 0x71c00c819700aa)) (q (w 0x100c05c8b3c8787 0x73c3e987090dee 0x9a443189271646 0x9a600c832d1306) (w 0x9a44638f6111b1 0x640cb80550786 0x3fc131835f038e 0x1dfa131c019032e))) (q (q (w 0xcb425d8159040e 0x232423c80ff0c0e 0x98c4338929122e 0x640cb8055038e) (w 0x9c40af41978ada 0x22f44f38043052e 0x15645cc8977028a 0x3ddc3bd87091096)) (q (w 0x22845bb81010efe 0x64492894910fe 0x1dca0afc1970006 0x393c6a584091722) (w 0x7a444889210b1e 0x9a20e3c9830006 0x2e1c0e382bd06be 0x71e78180030032))))) (q (q (q (q (w 0x56c2908a11110d 0x9c444886070ef6 0x81e78180030646 0x98e46382c10c0d) (w 0x164c03b88530175 0x181c51084f702b6 0x1de23c877b210a 0x1ccc29c84470531)) (q (w 0x246444888ad1d9e 0x331a03bc07710c6 0x421405d426994b6 0x231c42b88891196) (w 0x220c4a680ba857b 0x421475c88a30787 0x2e6405c8c8a87cb 0x1c2437b85350807))) (q (q (w 0x2c8c32287d31b46 0xf944318891124e 0x1dc1af82bd0086 0x6478181c7040e) (w 0x57e0af81970006 0x1bc438483f30261 0x126c3bf88af0e96 0xddc09d815b02b2)) (q (w 0x181c6418f030646 0x245c49a889308f2 0x640af88671252 0x57e2b681970006) (w 0x3ae43bf81310329 0xc8c2b689171cde 0x6ec07f80550286 0x7540de89350606)))) (q (q (q (w 0x22aa098c01902be 0x27b46b5415f876a 0xe2c87c811c832b 0xa8c376836501ca) (w 0x111c39281fb046e 0x15d4232847308f6 0x1e4c20a84bb1a22 0x1cf43798a1b0e96)) (q (w 0x1c0c382896f0faa 0xbc445e815d02b6 0x15446b887f1292 0x39649280ff1676) (w 0x84c1c388df1869 0x435c455896d1606 0x3942408f3902be 0x244c07f8b3b1096))) (q (q (w 0xca2072c92511fa 0x14173415d80aa 0x41d46f4835d05aa 0x30a0cbc0550d8e) (w 0x3fc84e40c381fe 0x260c02280c31dc6 0x640cb8e4f065a 0x6409880e502ba)) (q (w 0x190c23889688187 0x148c0a68da31346 0x24541c3908082bb 0x57441d815f1156) (w 0x1544628903065a 0x1e020aec48107de 0x3ce40ae81c7865a 0x39402a80c30652)))))) (q (q (q (q (q (w 0xd72061c0190262 0xaac02a90751bd2 0x15b406140e5856a 0x25dc4748b708187) (w 0x241449680ff02b6 0x4c400c88af032e 0x1544648935065a 0x4c40e380c3122e)) (q (w 0x30c4648935120a 0xc0a061c56d00aa 0x2ea061c0c300aa 0x22c41ea80bb82f2) (w 0x63a0aec88710a6 0x11c421541c78f9a 0x1b1c2ba84550f26 0x186c2d285c083f7))) (q (q (w 0x147c102830f0f4e 0x12ec2ba8d6b08e6 0x260450d8793082a 0x56c382896f0faa) (w 0x2254448888712ee 0x3e52103c323065e 0x56c38280dd1302 0x742b2421392ee)) (q (w 0x1e4c08f82fd0aea 0x1ddc0ab86f70e6a 0x762c48b730efe 0x15642ff84a11565) (w 0x297c3118e5d0a36 0x2dcc3c984090aea 0x25944ab896f1096 0x18444bb8b3b02b6)))) (q (q (q (w 0x228445e895f0c1a 0x1c1208fc003124a 0x221c68d89771f5a 0x84c0ae42379122) (w 0xa8e0018207046e 0x352c31285af1cb9 0x3cfc727801d0812 0xa8c4318919115a)) (q (w 0x3c0c08f8207046e 0x30c00181310032 0x1ccc72b82fc823f 0x21fc450801b00a6) (w 0x2e1c00c89251292 0x91455a401b9e06 0x26c117840f007a 0x1b1c1da81a30ba6))) (q (q (w 0x228c54e898c807b 0x18444188899007a 0x224444d8d1b1676 0x4c45c38019111a) (w 0x47c00d81131e06 0x303c5cc42378186 0x250c27a818f048b 0x146c4c183c90d8e)) (q (w 0x148429183c30006 0xa8e00181fb06be 0xe441e28025028d 0x20f4607841518ea) (w 0x1b1c573803d0b12 0x238448c88630a36 0xb740a28244828f 0x393c0a38a97048b))))) (q (q (q (q (w 0x7ec15188e11e7e 0x3c0c089801b046e 0xc09880190d8e 0x6e0618b87023e) (w 0xc220a3ca111111 0xc8c42b88cb0176 0x346c05581468177 0x2ac4b241479112)) (q (w 0x257c021860d12da 0x10c1e1423791ae 0x7ec29085230176 0x51c08082370646) (w 0x30c00181310032 0x2ee00d811f06be 0x24cc483872921a5 0x393c0fd8ec9152e))) (q (q (w 0xc8c08080431e7e 0x23844928891118e 0x6408f801b0176 0x6e06180030262) (w 0x7b4498909d1191 0x245c457892f0c1a 0x2ee00188930202 0x245c41f8c0f138d)) (q (w 0x7b449888c9048a 0x2ec49789090c1a 0x239449a88930646 0x4c400c86c70036) (w 0x15d200dc0c30006 0x1e4c08e80b902f6 0x1dfc3bb87090dee 0x16245b984f3003a)))) (q (q (q (w 0xec4483401d8646 0x6e2b6801a8173 0x7b418140bb837a 0x181a00dc01b0176) (w 0x72444888871dbe 0x249a05dc26300aa 0x1dfc3e98cc71646 0x6e2b5801a8187)) (q (w 0x33a08ecf3902bd 0x3322067c523071a 0x11e432280651812 0x1e4c3f287770a42) (w 0x161425d40659ad6 0x47e4c086dd1436 0x1c4c7618e8f142d 0x183430888271046))) (q (q (w 0xc545c388090a36 0x1b1c0f48b3b0ef6 0x206441588170032 0x15ac320881d104a) (w 0x4c600d856d1036 0x3b2428b835d1aa9 0x183430888271046 0x209409880f71e06)) (q (w 0x1e52098c01b1026 0x51e2908d6b0bc2 0x642b6881b08f2 0x20ac32288251032) (w 0x15ac40e86410036 0x6c4098131105a 0x205c08e81968263 0xf4408411d8036)))))))) (q (q (q (q (q (q (q (w 0x203c13881130426 0x6459d8809023a 0x2074098882b102e 0x206c409856b0c82) (w 0x208c30688270ada 0xf600d88250c22 0x3dc78180e51451 0x20943088823007a)) (q (w 0x3c2a01ec1310036 0x203c1388c8b1bbe 0x1c2439a882306f2 0x206c6b5879d0c22) (w 0x209440c80190ada 0x6c01e882d0262 0xf42b5881c807b 0x15ac287403d8036))) (q (q (w 0xf5a01ec01b007a 0x352c404831507ba 0x206c40e87151eee 0x208c5db856b1dea) (w 0x1b1c3068611104e 0x209441588190032 0x6c781858f101e 0x84a072c03d00aa)) (q (w 0xefc40883d7062a 0x3c0c072882b0086 0x15ac40e8f771012 0x2edc40d88190032) (w 0xf402a880f0d8e 0x325c40840e58036 0x20b46b580ab0f3a 0x206c40e8f0301ca)))) (q (q (q (w 0x18344138bb70ad6 0x6c41280190d8e 0x209a072c03d00aa 0x6c412860d164a) (w 0x3940d7803d00aa 0xf61c386e68037 0x114418a81cf1075 0x24141de8da5061a)) (q (w 0xc00c856b1e72 0x39648a88dd008a 0x6ac08ec0870509 0x4c636389cd0e12) (w 0x22bc4a5815b0079 0x1e742ba8917125a 0x146c7af83150262 0x6c00c8657165e))) (q (q (w 0x4c65a9801a807b 0x15a20afc4851651 0xecc7fc417b8d8e 0x65e00d86c70cae) (w 0x7ee4568f61117d 0x8de16a90711d85 0x3b8a122c3410f89 0x41d4131ce4f2036)) (q (w 0xa8e02280ff0032 0x29fc5a9861d1241 0xa1c3bf8087198e 0x6c00c822d0d06) (w 0x3fc15ec041062a 0x641518263008a 0x18f2151c04501fe 0x16e423882b70d0e))))) (q (q (q (q (w 0x26422d8b6d0416 0x8b453c8287010e 0x3ce400c86c720ea 0x5ec53580450036) (w 0xb5600d85fd0d8e 0x15d428d8b2f1d59 0x264400d80191ad6 0x242472780ff12ee)) (q (w 0x1b1c0bd8a6b1dc6 0x3fc16a801b0bfa 0xa8e151856b008a 0xc7459e815907e5) (w 0x22c43a987090dee 0x1dfc44388a510a6 0x56607f8cc72036 0x1bd436f874b07e5))) (q (q (w 0x2dac3998a0902ae 0x22b418e829d1d9e 0x218c48c88c71122 0x422a0acc0ff02b2) (w 0x3d0472482e7094a 0x1b1c54690cb150e 0x2f3a16ac01b0cb6 0xa5c2d78369049e)) (q (w 0xac431c863d0d1e 0x286c25d847105ce 0x25dc38187050e7a 0x3fc00c82d502b6) (w 0x196c3638a8d008a 0x2d4c79f42b18036 0xa8c0ac82b105ab 0xac600d8019008a)))) (q (q (q (w 0x1c216ecb090d05 0x18f434882971ece 0x286c25d847105ce 0x196c00c86c70dba) (w 0x25dc77142e78036 0xfca187c04501fe 0x22b46cf8b3307f2 0x17443189191122)) (q (w 0xc3c07f81ab167a 0x424c173874f0e0a 0xa8c0ac80ff0562 0xac62b58019008a) (w 0x24bc01e8d6b12c1 0x11ec06b860d11a2 0x25bc50d87930976 0x346c4bb815b0e0a))) (q (q (w 0x11400d80191e7e 0x29ac2d08b532196 0xf600d85fd0d8e 0x1e4c4848d6b1d59) (w 0x64727897712de 0x3fc01e88751dc6 0x17f415886c714d6 0x6402282a302b2)) (q (w 0x8da01ec56b0036 0x8de00d8f39066e 0xa8e00981111315 0x6c79c82370452) (w 0x7760ee81108453 0x2b407242378d8e 0x3fc15e9074815b 0x1041148237015a)))))) (q (q (q (q (q (w 0x421448440e59e72 0x4442968ddb1c9e 0x6419b82a7061a 0x27fa088c01b1e72) (w 0xa8a114c2010442 0x3ce408882290682 0x3d2c07f801b1e96 0x2b4462411181ca)) (q (w 0x393c08e8cd0815b 0x44411b80ad04ae 0xf400c8f3901ca 0xab406d40ad8ad6) (w 0x7fc05784ed0962 0x1b1c6898021111e 0x331c79f40e58036 0x1c141fd8a1b0b86))) (q (q (w 0x5145b88b3d0812 0x642c78c5701ca 0x44c78180030036 0x44601e8769015a) (w 0x246c391808719a1 0x64088858f1bf2 0x44605680030036 0x146c2908c631d59)) (q (w 0x6472789090ef6 0x3c0c001803d0036 0x2b443914229815a 0x393c5628cd1010e) (w 0xc00d80190452 0x6aa088c111015a 0x2a5c274808718a6 0x2b8c1c383b10f6e)))) (q (q (q (w 0x6c363825706a2 0xe6c1a982151e06 0xf40888215041e 0x29aa056c56b015a) (w 0x5ec79c8a2903ba 0x6c2fe86c7056a 0x1294823868e8223 0x2cf40a280211572)) (q (w 0x11c425d877f0e12 0x64363865b130a 0x77678180030036 0x435c1c390b90611) (w 0x18cc6d2837f028a 0x1b1c75a85af0d1e 0x3bcc2dd420f84ae 0x2dc459e84090e0a))) (q (q (w 0x241c1bf8145052e 0x187452142298d8e 0x14141848a97017a 0x83c11483870762) (w 0x65c68d8f3f06e2 0x29ac1a980f104ae 0x4440018f0303ba 0x17f401e80190d8e)) (q (w 0x1202088c01b015a 0x163443d41978b1a 0x83c3428a6a841f 0x17f401e86c7032e) (w 0x15ac088801b015a 0xf62b583030ada 0x22cc1df83471ff5 0x6c363901b1daa))))) (q (q (q (q (w 0x331c3bf87090086 0x3c0c02a80030032 0x161c62b40ad80aa 0x190c331862b09da) (w 0x3c441a685cb0d1e 0x331c3bc87bb015a 0xc00d801908f2 0x4e2056c0551e06)) (q (w 0x44600d86c7068e 0x22bc45c901f1b75 0x1dfc384901b1daa 0x2b402a8003198e) (w 0x364402a8f030032 0x364479f80430036 0x8444340ad8036 0x7ec457413980e2))) (q (q (w 0x16ec20780e483f7 0x1a3c2c3821d0b92 0xa5c2cf8cbb05fe 0xd1c09c83a50702) (w 0x1cd4089801b0d8e 0x3c0c00c8cc70efe 0x2802072c0550006 0x5140fd80e5095a)) (q (w 0x2b44b1901b167a 0x331c3bf87090036 0x1540018f030032 0x5146db40e5807a) (w 0x2cf4072808703f6 0x1dfc3848cd12036 0xc00c86c7198e 0xf405680551e06)))) (q (q (q (w 0x3960988f3e815b 0x1f3409b40ad815a 0x7b40e981dd0c1a 0x2bfc03780710b86) (w 0xf402a801b0032 0x183406b4137815a 0x11ec68d81ed03a6 0x25dc3828a1b0976)) (q (w 0x6409890cb02b6 0x15478180030036 0x4e60e9892e81af 0x7b40e9860d0179) (w 0x6c00c86c701e2 0x1b1c09b8a6b01ae 0x6c05685fd007a 0xbe2056c56d01ca))) (q (q (w 0x1a4476f80710a72 0xe941758a9703f6 0xc00c83d7076e 0x3c0c088801b068e) (w 0x98a05ec03d00aa 0x2b440c3876304ae 0x3c0c001801b0032 0xf405e8ac500aa)) (q (w 0xf5a00cc56d015a 0x2bdc21485d505c6 0x196c03783471c92 0x6c2fe86c715fe) (w 0x3ab40b9862080df 0x154727818704ee 0x1bc53580bd9b22 0x17f4363803d015a))))))) (q (q (q (q (q (q (w 0x2b456280190036 0xc9200cc56b0ada 0x6bc01e801b0536 0x4aa00cc56b0032) (w 0x6463880190262 0x87c0e0871a8033 0xf66db87228037 0x245a037c6c70042)) (q (w 0xf2c03140ad930e 0x8b42c78ef480c7 0x42c0f481fa81af 0x22f44528787110e) (w 0x39600188ad20ee 0x5140b0844f17dd 0x4460a68bee81e3 0xf7c769884b1606))) (q (q (w 0x436473682ad01e2 0x11e447e80e304ae 0x28b45ed84c90216 0x3c6001856d0d8e) (w 0x21c3848c111071 0x2cec5b6877f15de 0x11e43638cc703d2 0x36fc4d1412b8006)) (q (w 0xab4769814502c2 0x36ac0f8829e8263 0x43640478a411882 0x4ac07b813110a2) (w 0x3b2407886c7075e 0x642c7878f01ca 0x223403888891142 0xc2b6889108f2)))) (q (q (q (w 0x3a940a3408f81ae 0x228c047864c8257 0x224444d84790256 0x39476480f10006) (w 0x35c2c7878f0ada 0x286c08f8168811f 0x223c5e88d128263 0x69c2ba81450a36)) (q (w 0xebc36387050f2e 0x286c0988cac826f 0x344c1ef81fe8263 0x1e5c2ba8137152e) (w 0x1c140d38145111e 0xf601e81478d8e 0x69c6458145010e 0x23c08581310e0a))) (q (q (w 0xc3638ec901e2 0x35c072858f0f1e 0x1324810408f8ada 0x36dc5594169a0e6) (w 0x69c5ac8145044a 0x2db43828147010e 0x153c23c81690262 0x3940478f3f1a36)) (q (w 0x35c001858f0f1e 0x3a5a047c56d0d8e 0x51e2c780e594d2 0x56c4a4846517dd) (w 0x1324263810b08f2 0x5ce1d58a2d17b6 0x11e44d68daf0e09 0x2f6c08581dd853a))))) (q (q (q (q (w 0x228a0f4c3ab145a 0x34640958831060a 0x2244446889b08f2 0x2fc182892683f7) (w 0x23843a7831f1662 0x406c0988925118e 0xd7c36381fb0216 0x36d445140bf8756)) (q (w 0x226c22c84790256 0x3bd2095c3ab1122 0x231c18f8d4b0e2a 0x4ac085901b124a) (w 0x3b240f48b0d017e 0x35c1d5856d0b1e 0x24fc49040bf811e 0x153c80d8f3e8257))) (q (q (w 0xeac06b80bf02d2 0x2fba047c56d011e 0xc1410c8a850a36 0x2fe47289171efe) (w 0x3ebc44783df0419 0x24dc32289fb107e 0x11e447286c7017e 0x2414449810b122e)) (q (w 0xe1c043816a817f 0x3be412b8d99050a 0x239448286c7017e 0x7a480d40bf9126) (w 0x3b2458680bf115e 0x24bc3c7860d1262 0x35c449810b0b1e 0x241449a89171192)))) (q (q (q (w 0x432a047c56d011e 0x15dc87d8f3f1ca2 0x80438780f7008a 0x641a1822d1aaa) (w 0x2d4c68d40bf8ada 0x5147e18bee81af 0x7a600c80211ee6 0x3f0c1d887a517dd)) (q (w 0x3b5c12b835115c6 0xc23c86c703d2 0x138c4d58bee83d3 0x32c84a41fb828a) (w 0x369402883b101a2 0x1e447df80971db6 0x7ec447802100de 0x2d4c86581e90c1a))) (q (q (w 0x1e3c62b856d0d8e 0x35c085858f1bf2 0x23c05f800308f2 0xf4865406f8032) (w 0x1c240d3814516a6 0x2db43bf8a1b010e 0x11e403784c1198e 0x37e43c7856d0d8e)) (q (w 0xc06b810b0b1e 0x15b416a808f017e 0x1834798403d811e 0x23c01e806f925e) (w 0x153c0ee8f3e807b 0x3462c780031a36 0x23c05f803d16a6 0x5841ef403d8ada)))))) (q (q (q (q (q (w 0x2fe1a18524811f 0xe7206bc73f06d1 0x35a0d3cd3321a6 0xa7488d8daf0bd2) (w 0x69c007815b013a 0x42ac01684790216 0x163c2b685990f1e 0x75400c8a3d2152)) (q (w 0xf42f589c11f9a 0x3cc45a98166805b 0xf401690a90c1a 0xf60858d7a805b) (w 0x215a06bc0310f21 0x19140328c33071e 0x42c23440658992 0x1f120d3ca2d0122))) (q (q (w 0x41ca0eec019067e 0x105a0fdc4c920ce 0x42c80d420f88da 0x8de50b8dc68453) (w 0x14846e38a1712b1 0x406c4d180f70a36 0x56c78480190d8e 0x9de290857c84c7)) (q (w 0x255c3498cdb14aa 0xcd413184c10992 0x247453788b51e12 0x98e0228019119e) (w 0x3ab428d80f7046d 0x132403289a32036 0x11e476b80190d8e 0x3f0c2be406582b6)))) (q (q (q (w 0x211211bce4f1d5a 0x173426083051a32 0x257c11b8c61029e 0x23c476b847900ca) (w 0x18448498ee31c9e 0x185401686c704c6 0x1962b681dd008a 0x22d413b8db512b1)) (q (w 0xb4467891d14de 0x776032856d008a 0x424c23c8db5046d 0x7743088ee31c9e) (w 0x15b4022802d00ca 0x2e9a032c02d1212 0x3ce4050810d1512 0xa9447040a18032))) (q (q (w 0x5146cc8edb13fa 0x188c37c827b0bfe 0x95c5448285010e 0x15b479c8f4b0142) (w 0xb403289090d8e 0x31cc0858d1c80cb 0x3ab40a78d5a8143 0x406c23484c10992)) (q (w 0x3b8c2b68e4f0142 0x2424032802d0006 0x28c5f741dd805a 0x3ab430885211e12) (w 0x356c7d4814f03d2 0x643a084c10992 0x11e4050890903ba 0xc016856d1c9e))))) (q (q (q (q (w 0x25431240a380ca 0x286c0438ead026e 0x1dec6638b6d0a42 0x393c05084790146) (w 0x7743a089090ada 0x19601680650006 0x226c46889af116d 0x19456240a3923e)) (q (w 0x3412f4065805a 0x64142863500fa 0x423430881d0801b 0xb44848065005a) (w 0x228c4d688be805b 0x7244184065924e 0x1f61c78bf105be 0xb209bc6451541))) (q (q (w 0x4c004402d8ad6 0x310c2e7860102ee 0x41da004c019035e 0xc23c89a3034e) (w 0x249c1208b98834f 0x24644488f99115a 0x69e54b81a710c6 0x46402b8b530772)) (q (w 0x7b402a80030792 0xb400c857319c6 0x2d4c50f81a683bb 0x1b1c67181dd0ec6) (w 0x15400183c90232 0xb400c857303da 0x95c4e141199d92 0x4644998e9d00ae)))) (q (q (q (w 0xb402a80191d92 0x15406890ca8233 0x346a068c119005a 0xc67080f11eee) (w 0x33da078c02d00aa 0x130401041a780aa 0x42c5f7877b028a 0xc23c80f1034e)) (q (w 0x647f781e300aa 0x3fbc0f18aa7005a 0xb40218a970032 0xe9c12b8ad88043) (w 0xb402a86c71476 0x86010899c81e3 0x2dec1d489e915b1 0x643638021192a))) (q (q (w 0x3bd2010c02d00aa 0x3440788021044a 0x7b42c7878f0232 0x12a010c56d005a) (w 0x7b401090c70ada 0x862b5802d0032 0x140c35a823313e5 0x84410a80570772)) (q (w 0x202c0c3404b8032 0x31c08cc05501a3 0x69e01680210096 0x69e0d380211589) (w 0x2c9c0c382730ec5 0x1540d78c4307b6 0x13246a441dd8032 0x18941c3809500a6))))))))) (q (q (q (q (q (q (q (q (w 0x2a641a583d703da 0x15cc54b8e9d0422 0xb402180550006 0x69c562801901e2) (w 0x15b4016802103ba 0xaac18540218ad6 0x8400c822d066a 0x3ddc2608626805b)) (q (w 0x221c1ea8833117a 0x8400c88af115a 0x21c2854053808a 0xe34291826d0596) (w 0x22544278831145a 0x84a04acce3008a 0x42c577884b0992 0x7e44a4843281e3))) (q (q (w 0x3ddc03f831f079e 0x3c44d2838d0a46 0x1c0c4b786fb0e96 0x8404a810b1732) (w 0x3d0204acce3008a 0x8400c83490cb6 0x249418f89a481e3 0x20fa0d3c891107a)) (q (w 0x2544498707134a 0x1ad204ac045034e 0x196c0ba868f0b5e 0x2540eec3490c4e) (w 0x6410a802d00a6 0x35120f4c0210612 0x3d1c3ce870901f6 0x22bc1168045117a)))) (q (q (q (w 0x84e1a1907481f7 0x22b46de883301f6 0xcec53540fb8032 0x643639075067e) (w 0x252438542338042 0x19c2f48467046f 0x132426184c720e6 0x3dc59d84af1686)) (q (w 0x33841c68523157e 0x3ec6718309008a 0x16fa120c1e90466 0x1e8455f874b01ee) (w 0x3cfa131c83f071a 0x3ec11982630482 0x338c1168a7903d2 0x3ee00c82130612))) (q (q (w 0x84e44383d51179 0x3ec1848095812a 0x9065a990ca8467 0x131c225861d132d) (w 0x148c7bb817f0986 0x5fe5cc87030df6 0x5fc2af8a970aa5 0xe3418b831b079e)) (q (w 0x1f6c3a58ce1134a 0x3cfc5cc870312de 0x9841208b531a36 0x3ec11985fd14d6) (w 0xc2402286c703d2 0x2dba07dcce30042 0x64363886b0b1a 0x4340ff417f8042))))) (q (q (q (q (w 0x3b6459a907d0c26 0xadc10541e98032 0x3ce44aa850d11ee 0x7a45358db50b1a) (w 0x8da0f4c0210d8e 0x110423984c900ce 0x2cec5a184af0832 0x16a033c52317de)) (q (w 0x266c06786df0992 0xe34022806701ee 0x338c36889bb209a 0x16e77181e920a6) (w 0x14344eb82b7174d 0x29ac00c80210b1a 0xd0c79c85fd00cf 0x84363817f00b6))) (q (q (w 0x16340ba405b8032 0x252067c6270cb6 0x25618480fb00b6 0x2846ed838d07cd) (w 0x17f47718187049e 0x11407d805b012a 0x434514405b8612 0xa1c04c820b056e)) (q (w 0x843638a6b1e72 0x641168a79005a 0xb419f9074805b 0x7a4562402d8032) (w 0x19a04ac02d02fe 0xd0c79c85fd02f6 0x64363802d012a 0x311c182402d8042)))) (q (q (q (w 0x1cac3c940678d8e 0x22fc2908d6b08aa 0x22f401086c700ce 0xb7204ac0450216) (w 0x35ac3ce80fb8e6a 0x25421e8db5117e 0x41dc085893f038e 0x221c45288bd0f0e)) (q (w 0x1143638a8d115e 0x256010805b005a 0x2440bdc38f0bb5 0x28b44d7870300ce) (w 0x9b20bfc0210d8e 0x15644df838f010e 0x56c01086c712da 0x1c240bd8064838f))) (q (q (w 0x84363879d0f2a 0xc7c06e417b808a 0x228c4a680dd8216 0x71c0bd81e99ad6) (w 0x84546817f00ce 0x5fe0ad80450d8e 0x19c3c98d6b11b1 0x235c4d684c912de)) (q (w 0x2a34022817f1112 0x277a0bfc6c70042 0x1af20ffc0210782 0x63c0e3817b127e) (w 0x56c010804502d2 0x148406a89ac8417 0x236444488d701ab 0x5fc0ff820b0467)))))) (q (q (q (q (q (w 0x19c0ff417f808a 0x1c1c0858e4b126e 0x1140bf88c91126 0x5fe3638021151a) (w 0x7fe1f1845b14bd 0x26bc1c785db0e05 0x843638a2d0122 0x82c0f481c68417)) (q (w 0x56c022802102f6 0x29aa0bdc0450466 0x8436381ff1b6a 0x257c49f88d0838f) (w 0x346c0b4818f0c1a 0x84022817b038e 0x3c520f4c17f02b6 0x42c7258937038e))) (q (q (w 0x7a446488930e0e 0xb4022809502fe 0xa4062409580b6 0x12f46be82fd082a) (w 0x10b429881571412 0x2cc461b86e70e96 0x71a062c31f071e 0x2484062892700ce)) (q (w 0x22b44928bdb127e 0x246448b88911f32 0x16c04a88c710c6 0x1143638021151a) (w 0x197c42d4067805a 0x3d1a04ac0210942 0x1dfc3ce8d7d09ea 0x41dc085818101f6)))) (q (q (q (w 0x221c45888bd0f0e 0x5fe0228021115e 0x846da80c714d5 0x24fc4ab40c78d8e) (w 0x63c0c9907f0c1e 0x5ec04a80c703f6 0x19c022802100b6 0x2424016817f02b6)) (q (w 0x125c08d406780ce 0x12f46be8f47082a 0x31407d877f0f3a 0x22b44928bdb063e) (w 0x246448b88911f32 0x11403388c710c6 0x19e016805b02f2 0x25601080cf0031))) (q (q (w 0x772067c2411dc5 0x3ee00c8021042a 0x180c31f857f0099 0x1360108019165e) (w 0xe4c164828d11a5 0x10642618441071e 0x14846b58b610bb6 0x25bc52787930e92)) (q (w 0x1b1c68d89ad0e06 0x46e0ad86750042 0x29ac0268f151e7e 0x2a340228b5301f6) (w 0x19c06785fd0d8e 0x136010805b005a 0x393a02dc02110e9 0x34402d90530236))))) (q (q (q (q (w 0x33c026809514d6 0x1b1c01680670bfa 0x32016c021008a 0x25c2f588cd035e) (w 0x2772006c02d1382 0x6402b86b51eae 0x1c9a016c2150042 0x5a47bb404d8042)) (q (w 0x338468d8f3f03da 0x11400c8c95005a 0x3dda016c00d00aa 0x228c426896d194a) (w 0xe6414b8b1880b7 0x26b442590370e06 0x843638a2d0992 0x20c2033c04500b6))) (q (q (w 0x1e0c3ed8b9902a2 0x1e4c3ca87090dc2 0x16c0338d6b0f3a 0x264424a4067808a) (w 0x20f449289271732 0x6405b80671122 0x7b46718055008a 0x7fc3b18db50426)) (q (w 0x3402a80190ae6 0x3ddc79f4067805a 0x25668d8ce102d2 0x19c0f68055008a) (w 0x310c5354067801a 0x19c05bc17703b2 0x6401086c7005a 0x26d43b1402d801a)))) (q (q (q (w 0x246218097164e 0x15d2004c019035e 0x25bc3c9905303f6 0x13454b81931732) (w 0x6464a8ce30096 0x240168055008a 0xd2c56d404b801a 0x642b98119018e)) (q (w 0x12c0068009005a 0x1b447bb819280cf 0xb4022904d03f6 0x3402a80670012) (w 0x34004802d20a6 0x1b1c02580b700ce 0xb600680190042 0x1b1c0268e2114d5))) (q (q (w 0xe1c629404b8042 0x7b41eb85831732 0x1146718a971a36 0x2d4c025800900aa) (w 0x34016834f0bfa 0x5dc535404b8032 0x8400c86c7192a 0x2f41248052809b)) (q (w 0x13402a804b0232 0x3400480210bfa 0x1340258ac5005a 0x26006802d0bfa) (w 0x281408680990665 0x8b479c8563050e 0x1392006c0210032 0x6141d7865f0746))))))) (q (q (q (q (q (q (w 0x313c142402d8042 0xb44ce82570766 0x271a016c1ff0d8e 0x257c1d0814d0336) (w 0x28b426480911096 0x12e54b800317b6 0x11c402d8c1715dd 0xc1c38b05079a)) (q (w 0x14e0108309119a 0x13ac09e83c703e1 0x32442e8661188e 0x344838a91199e) (w 0x2d7c157821503fe 0x640108009005a 0x11c46be889080b7 0x1e0c02d8b0500a6))) (q (q (w 0x1e743c987530eee 0x34001804b0aea 0xb454b8309119a 0x2672025c0090042) (w 0xb44aa804b1456 0x8400486c703fe 0x3404a8002805b 0x7c4566404b8012)) (q (w 0xb6016804a80a7 0x6141d683ef07a5 0x19e010802d0012 0x13240a28ae90301) (w 0x42443af886510a2 0x38c4838d991db6 0x29ac12b83b106e2 0x1b1c0ff806704b6)))) (q (q (q (w 0x24010800d0006 0x1afc22f4067805a 0x26c11785b90bb2 0x7f46208885081e) (w 0x842d08211075a 0xec41b88884812b 0x1b1c0fe8a6b04ae 0x25604a85a10042)) (q (w 0x1efc463812b1121 0x270411181a3204e 0x2541128a791a66 0x34001802d00ce) (w 0x14a016c0090042 0x16bc1438053812e 0x34ac347800701d2 0x189c32d8349000a))) (q (q (w 0x17f40048985030a 0x19e00c802d0042 0x17f40a084450ce5 0xe1c11540958042) (w 0x18cc6d2837f028a 0x1b1c349868d062a 0x2de12b8021119a 0x5c406480530f6d)) (q (w 0x369475e837f1cfa 0x436c18a868f0c66 0x13042ba879d0ea6 0xfbc75a85af016e) (w 0x95c1b88309119a 0x842fe86c714d6 0x640338095152e 0x2ca2029c009005a))))) (q (q (q (q (w 0x1b1c08b80f51c2e 0x5f204ac0210032 0x2de01086c714ea 0x254565868902e9) (w 0x2dc08b81f100a2 0x17f43638a6b04ae 0x32cc00480190042 0x95c1b8805318ae)) (q (w 0x2fc363806714d6 0xb42fe80190012 0x34ac31340518042 0x643638985011e) (w 0x107427140538042 0x95c12d8b5306e2 0x29ac1d88edb120e 0x1b1c004805100a6))) (q (q (w 0xb6010802d0bfa 0x146010858d0309 0x95c0c38021032d 0x84029c6c714d6) (w 0x1adc47b406780a2 0xae444f863b0c46 0x2a243638223174e 0x16341b08ac50042)) (q (w 0x1b1c02880671512 0x23e01680090042 0x17f4033c0670011 0x14a047c02d011e) (w 0x84004802d00a2 0x25623687ac80a7 0x14c5448223174d 0x23da05bc009005a)))) (q (q (q (w 0x1c00a82b90346 0x14c2fe858d016e 0x23c02880210d8e 0x29aa003c009005a) (w 0xb601086c70172 0x3c402d82471269 0x2324497860d1262 0x20fc4e3896f0e96)) (q (w 0x245c004800d1126 0x14e0038905119a 0x95c86d806f0e0d 0x3447288c90d8e) (w 0x1fe202dc0070012 0x34cc49883d10526 0x17f411281ff0e0e 0x1d2c029805b14e2))) (q (q (w 0x20fc46689c712de 0x245c46489050d8e 0x1c004800d1126 0x23941d683d2801b) (w 0x3400380090042 0x3ebc12b837080a7 0x24029802d1df2 0x3c52006c00d000e)) (q (w 0x2424003800d03fe 0xe9402b4007800e 0x3600380090032 0x28ec024834f12a9) (w 0x10c01080190d8e 0x17f40ff804a805b 0xb4363800d14d6 0x3600480070042)))))) (q (q (q (q (q (w 0x6600c8abd0099 0x1c00c800d03d9 0x163447b400d8012 0x17f44aa82230d3a) (w 0x34544806700a2 0x1c02180210d8e 0x132406240078012 0x362048d4a8013)) (q (w 0x1a00ccc7f1915 0xa242e840078ada 0x1e2b580068043 0x175a016cf951291) (w 0xe3c57a4043800e 0x12e46b88a112da 0x206a026c0f7157d 0x238432e81bb04f2))) (q (q (w 0x492028c007118e 0x1cf472587b1062a 0xb7a029c9770e06 0x1340294057871e) (w 0x42aa026c15b071e 0x3e0422e405180a2 0x3dd438284311436 0x14e0038479137a)) (q (w 0x288202dc2791df9 0x42c45e9077153a 0x16c4084067808a 0x130408f81590e0a) (w 0x11e4085806705a2 0x22f44438787008a 0x1c72988a9114a 0xa7408585ac80b7)))) (q (q (q (w 0x235c450895f135e 0x19e23c815b126a 0x132414e831f1911 0x1c4d9406f945a) (w 0x14e0298087011f 0x2de23c815b00de 0x232405cc4c90451 0x19e03380b71112)) (q (w 0xb44260822900e1 0x394c02d804500ce 0x11202dc007010a 0x12c3a186df135a) (w 0x2aa2025c15b1142 0x13245b94067800e 0x2164af889b125e 0x2de003805b0bad))) (q (q (w 0x2f645790771ad5 0x2ef47dc823f0da9 0x1cd44c0839f07a2 0x30dc0aa864f0ea6) (w 0x6044a7879d0f2e 0x22bc83b80bd0a42 0x22f442988b1008a 0x1c8188b50817b)) (q (w 0x338c09386e6817f 0x9e45ca8810818b 0x2f405f8409018a 0x22fc44387870216) (w 0x2dc02d88a5117a 0x2f60038e53008a 0x24449b80dd1145 0x2d8438340c7929a))))) (q (q (q (q (w 0x2ecc2ac80c721e6 0x10c44de8703149e 0x56c231845d010e 0x31c4b640c9800e) (w 0x15640cd89ac818f 0x1e52067c15b1142 0x224c2908d6b06aa 0x392a068c15b145a)) (q (w 0x33c068831f0216 0x102404280c7071e 0x2322042c15b0192 0x222446c88d701aa) (w 0x9e44164085810a 0xc7c0858aa3018a 0x25b403288a312de 0x2f9403a4065800e))) (q (q (w 0x226c0e488310a56 0x9e47504075871e 0x2b3c18f8b8706aa 0x26b408587031c96) (w 0x56c032838f00ea 0x10042ce4065800e 0x71440984ef00f6 0x286c0a8883504f2)) (q (w 0x1c1439e8a4f0fb6 0x235c46889ad0e06 0x311c032888911b2 0x394c02280b7010a) (w 0x16e003805b017a 0x22344808ae90cd5 0x16c46188a90caa 0x16e00380b71ca6)))) (q (q (q (w 0x1f7c4c08a9d0cf1 0xe3c31185ed0d56 0x106c11840658c8a 0x218c48b8bdb1f72) (w 0x206a03ac925063e 0xe2c03a82791546 0x1d2c3e48aeb07a2 0x1140d38bbd1412)) (q (w 0xc7c47086150b42 0x224414e88c7124a 0x1c02d88ad1ca6 0x1ee00385d700eb) (w 0x2fc3ba84090905 0x54c011891705de 0x5ac5cc8f0b0012 0x28243bb80451f32))) (q (q (w 0xe3c598874b12de 0xc7c03a807b124e 0x231c4928e531122 0x16c4318919115a) (w 0x2d6c7478ef88013 0x1a5c3778ec9006e 0x16e0038aa9035e 0xdc5ad8e8f1b35)) (q (w 0x6bc34b86ef1d92 0x1fea01bc0071552 0x1d600380090b32 0x27488d843112f5) (w 0x1bbc0078a3d015a 0x1fec5548051035e 0x70c0ea80750286 0x4da03dc0070012)))))))) (q (q (q (w 0x28f411e80ad071e 0x3e0e181d5001e 0x128c408851b1bc9 0x1ec00781e50b02) (w 0x1440ea81af0376 0x2403a81430ff6 0x1024887400f800e 0x10c4230845d010e)) (q (w 0x229446b809d2236 0x14423c800f0582 0x75403a81430216 0xf1a007c0070012) (w 0x6bc028c0970c6a 0x1d40e188cd00b6 0x1c00487fb001e 0x16c01b805080b7))) (q (w 0x1fec03a800f119a 0x260038009035e 0x432a007c1df1769 0x21c2d140378012) (w 0x11202dc15b0152 0x1ee4c180758992 0x42c009028d 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1491030),(2,1728663),(3,223),(4,9150670555078358204602),(6,571996606923162335193107718166),(7,139103321694353),(9,98967590600851),(11,7084207329024163233825),(12,3209985700643714891790),(13,30829084315358019092299782),(14,1349331213576586159108473548230447996395003926),(15,131956496031856),(16,435581536260639390791113126366446757167110),(19,103375185313602399407587400),(21,136904701649097),(22,206724829847640),(23,8486502164842085818465),(24,131956093378672),(25,127005874872384),(26,136904768463029),(27,9150625511933514039354),(30,11437499287489785290790),(31,132506050805902),(32,15503646784),(33,2072690),(34,1523798),(35,123158188138529),(36,1126006572424061101),(37,41875712380231752462088505148624560160),(38,69822218154075798098108448),(39,72543850833281343355224119),(40,9298244480726107136145),(41,284753715345052511264921878554),(42,1581239),(43,309521584070432314625576140826),(44,69288159443515199456957103638206169105),(45,571983609863693244118407184416),(49,6368961373795884011951493940174897),(50,72842392862798617900490811),(51,195),(52,837753100084658209),(53,15637889193),(54,1085491220154171552),(55,337597330061151097514121222569541979340826),(56,14564114486),(57,103916399558813),(58,102262702350425),(59,167636614816232281719457502895606133460501026836783126),(60,1139547610090717298),(61,56219515233106182904676384),(62,306284372701349540659086563992056210128922),(63,3578961116714380795926),(64,126034796857414182844719159),(66,74961924193759347011412083),(70,139104932905062),(71,5239285192883954139162),(72,1135043460572610649),(73,87971199066247),(74,74960485185565617902329913),(78,104878779481598909382877239),(79,5030631850959625708466891609341978),(80,126456051720215),(81,708167596012794008430151737431),(82,75264192533143952200892568),(83,1121520015293784209),(85,8892339555959957332059),(86,1008926175781453851),(87,119861331779699),(89,1121520014421336178),(92,299616249703454172812820275232),(93,37388959407294623852919784174948450329),(96,9298280541962477576307),(97,71783423479384008735369059903935291414),(103,23021416385295564674731657911215506730837109858336),(104,41210611579731567213947452607212994592),(105,1080944732324888602),(107,1080984316354281584),(111,1751932692922064902),(112,13651113095330942828587),(113,136351992594552),(114,74962256293718160636829811),(119,4462657536921223530864991035064458),(121,1010262439826583786834803482646),(124,106112536551457),(126,9664471073),(129,136902151209141),(135,36573585103551081893511182),(136,3394610782210772672534),(137,12215058583),(138,98968060395688),(142,1392655),(143,1042382087327481035551121268758),(144,15975398314778928021559),(145,1035949424625729650),(147,1135012671697158205),(151,1794235),(152,8539508527290380033782078744485910),(156,15033966698),(157,37783396492984790827851801),(161,12214255649),(164,6899906541816393212058),(167,1139547611097399488),(168,940939013525403961419945697309),(174,37222805907839945708961911111791607833),(175,9224493557421503586418),(179,1080969471202172961),(180,9150666047622319120471),(181,36573216069578322816008206),(182,9187514493733734596722),(183,9335178523264364863674),(185,64472588387813156222251951906456297504),(193,36574286084332232873795634),(195,126456052400296),(196,8523395681581841006734),(197,1013430325701976209),(198,1139534413803233425),(199,337599988720117791765793691190697963216922),(200,1117016414861107254),(202,309514329630174497402702463008),(204,517287690242628605853346771535619414253600),(205,86745039725303814443991066),(207,11419263970625660083318307997484852527579189690392),(210,594277112176903336191989309465),(224,1823976541990764550),(226,8302034751047253639325),(228,123707273224246),(229,1841990940500246534),(230,1121520015294079133),(231,4612122915974116999197),(232,7114334241),(233,12952879201),(234,704545),(237,307039356319764441765379637276),(242,15100747921),(246,15033966688),(247,6899906537418346700947),(251,32040223802813787805122570),(256,102816686727334),(257,124804368777350),(258,1824012830304206920),(259,2431034426963218458592736658320667791662981142),(260,1751930493898776586),(262,873797843311214726),(263,34155733225595857780424710),(265,74961665939339016274149434),(267,544759813944144032382082695302),(268,626473226634449878832584818869),(269,1080944184515412080),(271,1324114368224616454),(275,539807447921874420545266802803),(276,34759975017706603835482144),(285,16846119026),(289,846825948315481241548315213846),(290,1121498574078943347),(293,128102769434758),(294,1769969634775760968),(297,75264635128894884081246356),(298,9335065933273478987933),(300,127005874348055),(302,6899897523071393882256),(303,102266125508746),(305,38386002118416713159063841295181283354),(307,10589430975497790742550),(308,284753715345052498620337020950),(309,79171951271969),(311,132506655113358),(312,1116998272919207993),(314,1414166021082071069),(316,1013431974969450649),(318,36888957269950662928530207733656772630),(321,11408826383),(330,309521584070535900715809177632),(332,156546506020061001525023940822899930447904),(336,143617366974359995321851920390),(340,6863017558367844589683),(345,16846299307),(347,100617327632498),(349,950361788171845811),(351,819754100241612915),(353,284745856294081232413839851546),(354,1013430327178756290),(355,123709823656089),(357,47688082829932397421023843468236267546),(358,6490997546395279665962955886223392),(360,139103724904664),(361,10589417435012027039759),(363,15052993577442018517068),(364,9187564036076602826866),(367,299616248522722925113529073690),(368,1139548159443640499),(372,8892380108699918090422),(375,1842004685469474822),(379,1035949974717407436),(384,139105067204698),(385,123158188458017),(387,106114952962201),(392,9335183041708808675494),(393,8597025012095827361942),(408,15237402448291596337159),(412,136904701403248),(414,139102919434355),(424,9334894774494520754291),(426,126035128862779262621941786),(427,15053106169082507141192),(429,1116994424628682904),(438,15201202550773226414105),(440,15503540359),(456,15052993577442286829597),(483,1135039609463734417),(496,16846184635),(502,931007081019835621766788350008),(504,277328793864097631546246447120),(507,1130536013057671336),(511,1121502422638174368),(513,26127463994133959314335415796021730888257324130326),(514,86447494099214436525146126),(515,116561924391106),(517,1468229558448218118),(520,126458737000587),(523,1254459670602641915910),(526,80273610948721),(528,2454456320291001043248023547076630),(530,74962293196215708750135464),(531,139103322177639),(534,849264650346164774728439889952),(535,139103322202307),(538,1558304301049856011),(539,64470093344386203849759068954793607185),(541,1794187),(543,117578587760863920963895313),(550,2535548817784198423395765091368994),(553,15436529718),(555,127008761274551),(567,126458871152673),(571,1013416031648391321),(574,2332724718724998253256490438705158),(575,12470404365078758055954),(577,846853145309220564801958363154),(578,120410819158130),(580,117112149532786),(581,1017933924591100018),(583,1139534413803290777),(584,1139534415615557826),(585,9150666051479267770566),(590,106115490029747),(591,1139534415481421978),(596,1121520016837673154),(597,1013429226861772953),(601,537320987417808517285672173590),(604,105563317993505),(616,123708011454487),(617,309519770017737200168606105614),(619,12953493683),(620,74960485185565614680776737),(621,9187491980132570366109),(622,626473226929687867000272519362),(623,995415927595483293),(625,8855279414832968810608),(638,1008901434487865377),(643,75264524637605818181157058),(644,277330306866150144393750085666),(646,1417355),(652,435601975798364899486815421310841001345046),(663,3210102802481504583706),(667,123709890494606),(670,1013431426891710658),(671,1126023616599269491),(674,5132066196709777698117437411999896),(676,9335169526510470668403),(679,131953609859095),(680,1013431425616593053),(682,7784917850759610236942),(685,1035951069798907993),(686,41875225666782005104206695762565955729),(688,1135030266232520860),(691,8302007720652993462429),(697,12953297049),(700,213862125977699),(701,4125806661722910743014263376384913609589063714),(703,1121515617918664857),(708,12618009843414642122777),(709,1085494518286459016),(710,1884387),(711,1859699),(716,15503646865),(721,15503646862),(723,14899699826),(724,309504657079788835163043348512),(725,1080985969245421601),(731,594245979606776985056666976282),(739,107215269855265),(747,16980361330),(753,6862441027239011418138),(759,8855504620655008465011),(760,1121528812595069101),(762,37783101318056363772248104),(763,132504104689824),(765,594277112176858300195111624736),(768,123155772473377),(770,14351814606018777849871),(771,36574249204354882725953561),(773,53340344482982234131238060359843840022),(783,9335151500016058122428),(795,12685099174),(799,1139532215182966941),(810,14899765390),(812,136905641074802),(814,981890282352754721),(822,1135043461982355571),(824,1135041810500321395),(831,132506252230816),(833,238055407747094),(842,1843395),(843,16980598898),(847,58334913813285427608764438),(849,1135045109437907059),(851,542278190656160757165270925459),(858,12483657894),(860,4611951758295341178902),(870,1445703312900284466),(871,123617277192009961460531234),(873,14315123789751604543522),(877,15089887040847405711394),(878,3449143),(879,3514655),(880,3547451),(883,2398346976348357214230),(887,1139543211976966304),(891,3547417),(896,127558852821161),(899,9150593972441799458873),(900,3547423),(903,6863017558368784269427),(907,3186983),(908,1080947477815173175),(910,2398342468350481932302),(912,1139534413803561113),(913,98967590600846),(916,1892487),(918,7505115550092362133623752429551632),(920,2066283061724913516558),(922,3547447),(925,3383611),(926,3416379),(930,1288129559186898970),(932,16913399932),(937,3547457),(939,26296165943667166837653518),(941,13288718411),(945,12081004712),(949,34760528465067011962527794),(951,103916131229862),(952,3187027),(953,103371201177185291808202822),(955,3383639),(957,284755528881373903497283764246),(958,3514711),(961,3383643),(962,3357676757270472687638),(963,9150449853955188408377),(967,15503999111),(968,1080944184179867760),(972,3514721),(973,842273747646120104),(975,1116972981198831736),(980,37783212025546253091217437),(981,36574286156377732552253472),(984,11585118278275161350194),(985,80273610948714),(986,136355079839911),(987,12684992654),(988,134704335569011),(989,3416435),(995,122059213955211),(998,1080983769819512859),(1005,3416445),(1010,3383667),(1012,85766269313052),(1013,76171477306276166877380750),(1021,122058676764705),(1025,76473782579684614801621107),(1040,810742502202212376),(1056,104576695600647841765367834),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1071,139104932995288),(1074,981864992377716826),(1076,1008886590141939808),(1077,100617461899411),(1084,623997043586536433429639331955),(1086,3394610782210772647950),(1088,1013430326775996573),(1090,7158183480144126066802),(1093,36890539555423013664474058918764658803),(1117,1139547610090455154),(1126,12886179873),(1139,15436832973),(1148,76473782579687361432887411),(1156,15436873824),(1177,106115557187752),(1181,1035949972367810657),(1183,36574175444400187866800160),(1185,344407298161287724538416036308078697906198),(1191,36574286124867380379582496),(1198,626472622134502461034737270899),(1207,3383583),(1209,126035128903319903525101618),(1210,14899568779),(1211,1288079525166710806),(1212,8302034738949739716753),(1213,14899822737),(1216,3449209),(1217,4464621020978478514208),(1223,1035947773545725979),(1234,3210026235240592629789),(1238,10551947485560669921312),(1240,8855301932278463569979),(1243,14898749455),(1246,1288079525166710798),(1248,123158188392481),(1251,10551947485560401297437),(1257,123708011520153),(1258,8154325639884241059904),(1261,127558852821175),(1264,2398346971950310670350),(1266,309521584070576447957808676896),(1267,1139513522008596634),(1268,98967590625448),(1269,9298010295746184970396),(1271,37782916774043986778521632),(1272,309521584070549411513952895005),(1275,8265006116423945207841),(1276,2580767),(1277,4612208486017445404701),(1278,1134987379708313724),(1281,139101174341792),(1283,139103322202272),(1284,3383607),(1285,36574286084320138514333728),(1286,1445703312900284454),(1289,2810167),(1290,2066283055127843782678),(1293,3449175),(1297,2547999),(1300,127005875388566),(1302,1117015865104736310),(1303,15101264032),(1308,16980361403),(1309,106115422945453),(1317,16980361435),(1318,2048225),(1319,3416411),(1321,1121520016971997387),(1323,12765664863547799822362),(1324,1121498023584948377),(1326,16980517069),(1328,284752808613717738307371589654),(1329,126457260597382),(1330,76473708689116182483411059),(1337,8486340029205837258813),(1339,9261130318940826394688),(1340,15503745190),(1342,851280397144834163),(1344,12953518113),(1345,9150666030035837517881),(1348,1532043),(1349,1966183),(1351,1035930179346415643),(1353,842274297670213779),(1355,1135030266030686301),(1357,102266863780012),(1362,4650222660586834785576829564339903280758104081),(1364,1818819),(1365,37783211994006760236449824),(1366,37783211921949166198521888),(1367,3039543),(1368,284752808613717738307371589657),(1369,98967590600871),(1373,37783396497499936803749944),(1375,571983612040409045366091284506),(1376,9150598492536517689496),(1378,1966310),(1384,16712081577),(1385,4464580488031405129753),(1390,14020088512500852293692),(1392,96723216019022085041291296),(1394,9529810983),(1397,11806461178467179749408),(1398,9187564043223227007144),(1399,9150404801458388541468),(1400,19647258430258388293386262),(1401,1139548157295632477),(1402,11585073225236054728730),(1406,9335174030110500823154),(1415,864770300876505137),(1416,106115355639965),(1417,3210102802481504583694),(1418,9298280537012527595635),(1419,1288061931168702486),(1421,75564763627946491797192819),(1427,12953493664),(1432,96718677800160054364004384),(1436,1292586425544015904),(1438,1288077324331466777),(1441,3394610777814538125334),(1442,37781330205426611501801486),(1443,123709823656081),(1446,132506050805775),(1448,15101149382),(1449,16712081639),(1451,13873036977466138697753),(1454,85772108693537),(1457,32039338462675541940060166),(1460,3209985700644520198170),(1461,2066283061724913549334),(1462,3247018815222586720270),(1465,3247018808627060539418),(1466,1085494518957400233),(1468,10588994101595125514272),(1472,1794162),(1474,1126003273486229651),(1477,1121530462130856089),(1478,67100622278310050165686294),(1479,127006881923187),(1481,123709958094937),(1484,1288077325875019802),(1491,126453636219014),(1492,123617129618052973334986786),(1494,1121530463808970968),(1500,1121530461929537689),(1501,16980385906),(1502,1396163716999209010),(1503,73752592536779443454320793),(1504,14899961970),(1507,9224241334399142174874),(1508,15101296856),(1513,106114483224733),(1517,9150593986729276547159),(1519,1013431975707648145),(1520,1040451372636127255),(1528,37783396492986989851140125),(1535,106664037671058),(1537,15101296800),(1543,10589516532345838510105),(1557,111838699131638170830815282),(1560,1819510327235371014),(1569,106114214789273),(1570,1139516820744831129),(1571,16175128777),(1579,136904701657289),(1581,11806479192865622130720),(1583,11806479192865622065184),(1592,15436283928),(1598,136905372786883),(1603,37783396492999085485940824),(1604,554652147266809534891753209882),(1605,1288077325875019790),(1607,76473561164692741804105885),(1609,15101263905),(1610,106115020071065),(1614,16712081609),(1617,16174915757),(1621,139103657795805),(1627,309519768837001462063827255318),(1628,127008761110663),(1629,34760233285634986286137366),(1631,1121523315305160857),(1632,2072795),(1635,12618090910408166268950),(1638,309521584070535900715876286496),(1641,1441187618644951069),(1645,1139547609419407541),(1648,16107405340),(1649,119859250954267),(1651,139103322202328),(1655,5387097863744826253409),(1656,85771571511329),(1658,1008906379672862737),(1661,9297978754048064987190),(1664,1269899),(1667,132506051100870),(1668,114859759342597481028821024),(1669,1392785),(1673,1126002723327918234),(1677,16107618358),(1680,132506051100743),(1681,8486398574354611904646),(1689,1360017),(1694,15503540393),(1696,544755278406032920444406988938),(1707,873778601589293190),(1708,127008157278374),(1709,16644882552),(1713,11437499272096421175334),(1715,1117024664487215239),(1717,12987070831177367224352),(1719,132506050961550),(1720,1121528813870399654),(1722,15101296729),(1724,132506587816070),(1726,1540279456911474743),(1732,3209985700644520198158),(1739,1126006572088516778),(1745,36574286124867380446691360),(1747,1116998273120755879),(1754,16980517037),(1756,981890281547448353),(1765,981886985562406939),(1768,136902151053472),(1772,16980385979),(1773,15436316700),(1776,11806461178465904492561),(1786,16107700288),(1788,136904701657257),(1791,15101149329),(1794,12765664862997775466555),(1796,9150404799260976144438),(1798,16174784685),(1801,1117015863091470423),(1816,1049465171913851014),(1817,999918977533722762),(1823,123709756276893),(1825,1121528813870096557),(1829,37782289463144991978422294),(1830,15906324646),(1831,15436824666),(1833,132506654818487),(1837,2312442299146564760276648040136722),(1838,16174760102),(1839,9150666051479267647654),(1840,9335052420824926757018),(1841,9150666051479267508390),(1856,9224385467731911721114),(1859,131954281111616),(1874,9150404784419448447030),(1877,4611951758295341178894),(1878,16913318012),(1884,309521584070549423609117614102),(1889,127005942538418),(1892,16175128745),(1893,986394983572783259),(1895,11437499272096421175318),(1898,10552519497145680920598),(1899,98967590600810),(1905,15436562490),(1915,10200997911),(1916,1008905284121591904),(1919,15033311328),(1921,12215058455),(1924,1035926881885814886),(1925,1396163716999208998),(1927,1441187618913443865),(1929,131956428595296),(1930,16107962464),(1938,1117027412326547608),(1942,127008492363911),(1948,1499271),(1951,16107913306),(1952,1121530463808970936),(1955,12987052816778924843040),(1957,1884246),(1968,309519770017737215563647942678),(1973,12550774926),(1979,3579078226250094272541),(1987,7158165463545855164550),(1992,1012672734756945604285275889698),(1995,1121528813870317752),(2007,8264983604474263158880),(2009,16174653581),(2014,74960116241692341310070841),(2017,1135026959979126877),(2019,1139547611097522381),(2021,614090803558139176332473483398),(2022,123158188490785),(2023,1085495066498539680),(2025,7084391982655930638369),(2026,837755299107913761),(2029,1288061931168702478),(2040,1288082823701569558),(2049,1117012566838542363),(2058,12618572823605841420310),(2059,8043649714780571410522),(2064,16643981425),(2067,16644964472),(2071,1067475172108886214),(2078,14899789969),(2080,123155503726681),(2093,9187564042676491477209),(2094,981868291314892833),(2105,1117024664016519257),(2106,15503655095),(2107,1117015865373171770),(2111,131956831944768),(2115,9150621010532305518689),(2117,1121528812595151042),(2120,7084207325725359611937),(2121,15436611648),(2125,126451958161497),(2128,9150287690829337698363),(2129,684613670927802423),(2132,123158188081185),(2135,105563586494497),(2138,571996609764109550677863374870),(2140,292766964819116057),(2147,12953550881),(2149,16107651130),(2153,873801142584434822),(2156,873801143523885190),(2161,15975646010559141511190),(2169,37782289463144991978422286),(2182,127008761233591),(2185,34759827313132582266470429),(2186,34759827313132582266470426),(2187,1400667868462891030),(2188,15827824379233628250182),(2189,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea054c0070d91 0x214004889d1506 0x22f43c38982816f 0x18144bb40bda0ee) (w 0x15ec3e08709137a 0x178a05fc29d0da6 0xe2c1c480bf0636 0x56c2d082930586)) (q (w 0x15e40b940bf853a 0x11423c82290ed6 0x316450829d126a 0x2dc05e860d0b42) (w 0x25438340c7810a 0x32649f8044812b 0x33d206ac7ed0ff2 0x25bc4bb80450216))) (q (q (w 0x35414983d10e96 0x23a04ac0bd012a 0xc7c0228a2d08f2 0x1bc4c140d582b6) (w 0x25404b80d5008a 0x2dc05e815b018e 0x324448406f810a 0x1bc4928921122e)) (q (w 0x2fa037c0850012 0x22f443f89490c1a 0x3bdc5b540959142 0x254402818d04e2) (w 0x12c0ad829d0d4a 0x12e47e88bd1142 0x12c04ac31f1a35 0x446c2948b62817b)))) (q (q (q (w 0x1d34082878300b2 0x1b9c04580890e96 0xa4c1c6871d19a6 0x213c0e487ed1062) (w 0x2f4022911502b6 0x228a02cc15b0c1a 0x14bc03e8e09031a 0x1142048479011e)) (q (w 0x164554809708c6 0x2dc025803702b6 0x1c03780850012 0x206a025c0091e7e) (w 0x238432e8db912f2 0x70c023893080b3 0x1be0258009008f 0x22a43f789791021))) (q (q (w 0x2abc396407d800e 0x13643f9848f1d9e 0xa740ea81af0972 0x10342b340b78286) (w 0x2aa404784630982 0x1f40ad80b7012e 0x2140a1810b0fd2 0x6fc0ea81af08f2)) (q (w 0x1bc02581bb036a 0x6ec0378059000e 0x202025c0070096 0x26b45b487030cee) (w 0x37d202cc0450452 0x1d22025c0090096 0x432c02680070bae 0x2479f804b0012))))) (q (q (q (q (w 0x1f636d82d680df 0x63a040ca2d1305 0x24498804520e6 0xdc0ad806f0096) (w 0x23e49f8efe810b 0x408402280950102 0x2060378009010a 0x3c92042c09b0435)) (q (w 0xb4413c86c11ab2 0x259c10e86970aae 0xe1c4d8838f142a 0x2a0c022809f0216) (w 0x12c00488f5113a 0x20401b815b00de 0x2c3c1e8404b800e 0x33844b0874b001e))) (q (q (w 0x26943068e4b12de 0x25468d810b135a 0x2040259021008a 0x3cfc0378009006e) (w 0x3e0048df50012 0x209201bc0070b55 0xdc306826b03ca 0x3c00481bb008e)) (q (w 0xd8a004c0091bea 0x25bc39d81ab04b2 0x10fa007c3cd0e96 0x1d0c36986df0412) (w 0xa3c1458063062e 0x11e0e58356806f 0x24dc025c10b196d 0x206085811e80df)))) (q (q (q (w 0x20c4577804b1099 0x275435c88348097 0x2562b784f10a86 0x27e45e8f47115d) (w 0x2afc16580f7162d 0x2de1c7814b0a6a 0x11e49e8873008d 0x11ac3a98de10899)) (q (w 0x19e4666894f0fa6 0x22fc1548645062a 0x8b452587ef0b7a 0x41dc42a859913b6) (w 0x22c442988bd115e 0x1c2c78cb90876 0x1444002888a817b 0x2dc425816309be))) (q (q (w 0x292c22b840d12da 0x24d43cf910d045a 0x32e421d894910fe 0x163c0338045017a) (w 0xaa47c34005800e 0x10ec18a80b7845a 0x31e2c780671972 0x3dc0b184df1115)) (q (w 0x21c3848683080a 0x27f41f682870fa6 0x292c22b840d0b7a 0x10ec88689db045a) (w 0x1c2c780671972 0x132405e80c7052a 0x3a063c005008a 0x19140438abb0bbe)))))) (q (q (q (q (q (w 0x24dc1438315071e 0x8b452580b70b7a 0x14063892f13b6 0x10ec0338045017a) (w 0x16003858f1972 0x39842438c47080d 0x1e7a007c00702c6 0x36d412f800f06e2)) (q (w 0x2f647e843b0a92 0xcc40e08c310079 0xb0c3a581571412 0x1f2063c29d079e) (w 0x1f8c35784490be6 0xa2c1e3880480fb 0x1f42ba40c984c2 0x1c2450d879301e6))) (q (q (w 0xfc421f870512de 0x185406486db0da6 0x42c4af887f1292 0xc5c18d896d071e) (w 0x54c06340c99142 0x21fc18d80c90586 0x32dc4b6838f1142 0x1fc42580bd12da)) (q (w 0x228414e80450216 0x142d088bd126a 0xe1c57940bd8012 0x1f4c575809f0cfa) (w 0x204871874f0f2e 0x36d412f80450216 0x27e83b843b0d32 0x42c7858f9101e5)))) (q (q (q (w 0x1d4c39a83d1008a 0x19f46d187d3085a 0x27c45f8645199a 0x22bc83b88870f0e) (w 0x2400288b110a6 0xdc4428409f817a 0x23e4418825f001e 0x1a6421d8387071a)) (q (w 0x85c10c40c98a92 0x17fc2e28fbd080e 0x146c76486230c4a 0x35634c843b1e8e) (w 0x42402f8021082d 0x1b847f88fdb06ce 0x3543ce87530e12 0x2d400788310296))) (q (q (w 0x213c44a843b10a2 0x1c40648729063e 0x27c0228707063e 0x1a640b780bd000a) (w 0x8600380090a92 0x226c264810b0841 0x18a4013405f925e 0x76c12682750eca)) (q (w 0x1a047a3841b088e 0x1cec3bb89810f32 0x1d2c3a787510c8e 0x225406483cd1416) (w 0x5bc35284f10b42 0x1c02284c90d32 0x21c13e8f468193 0x42c0408d890f2e))))) (q (q (q (q (w 0x132406480d5853a 0xb32064c007008a 0x3c730874b0f72 0x20fc0a28a090a9a) (w 0xa748898c89177a 0x32400386991126 0x1a640b785490042 0x24002809f008a)) (q (w 0x192010c007017a 0x1c1c18f88a30992 0x24002809f008a 0x228a064c021017a) (w 0x1c264829501aa 0x354037889281ab 0x27c02280210192 0x860048005017a))) (q (q (w 0x17c037c60d01ad 0x1143949027063e 0x140108d1b2196 0x2702002c0090876) (w 0x25c01f40218b32 0x144e08021013f 0x42a40e18f13000e 0x2ea41c84005800a)) (q (w 0x1e4c57a8f47072a 0x1c0c4b784150e7a 0x52c8898ff116e6 0x3a05ec10b0992) (w 0xcc406f400f8a92 0xa742ba819f0f26 0x75c7d980828193 0x32428d81a1033a)))) (q (q (q (w 0x10ec1c383970da6 0xc6419081630992 0x2f441a80e70646 0x11f2041c8571196) (w 0x12f40ab80250836 0x19e45cc8c8b1afa 0x1f2c38187790a62 0x132414e897313ca)) (q (w 0x1552064c6450216 0x11842888409010e 0x1c21c854b08ba 0x354041827081ab) (w 0x235c05e883502c6 0x60c44488571196 0x3c46c86450192 0x11426480bd106a))) (q (q (w 0x222414e872910b2 0x230c004843b0066 0x235c45288cb10ae 0x20e00288c911a2) (w 0x4244019800f00a1 0x6bc7e689c11e5a 0x230c004843b0106 0x3a1c00380051192)) (q (w 0x120a002c00511a2 0x2e04004400f8816 0x38fc4664005800a 0x6bc00280090067) (w 0x163c72980e48107 0x2f600380091782 0x204487187d316ad 0x26dc6c440c9917a))))))) (q (q (q (q (q (q (w 0x32414e80d594c2 0x11412f82711dee 0x1c42608a650956 0x10bc21d854919ce) (w 0x1c05e80050012 0xb4206bd0cb0193 0x2c3c57040dd80e2 0x282430681df0e96)) (q (w 0x444c767804f19c2 0x42c813831f0e52 0x32402280d701ba 0x2f4004843b140e) (w 0x25c0c440c9800a 0x3242eb40d7800e 0x1bdc20140c9800e 0x9e43e987051022))) (q (q (w 0xe8433e80810216 0x33343228045024e 0x214c45e8787117e 0x2f2403884c109e2) (w 0x240648c470a7a 0x1c05e80050d2a 0x9c477b8af08103 0x10240a58b7281bb)) (q (w 0x10e4022845d0096 0x130409380dd0956 0x2f240388081053a 0x240648c470a7a) (w 0x1c05e80050d2a 0x25b41b6882c8097 0x3bdc17d8cb71412 0xa74025827904e2)))) (q (q (q (w 0x2f2426080710102 0x2434a8c470a7a 0x1c05e80c9000a 0x12c05e8d1a8097) (w 0x37602590ca8103 0x396541831f2041 0x3740728cb70e91 0x12c02280810216)) (q (w 0x245c080c9017a 0x432c0a58ce08097 0x352040c1270dce 0x12ac02282711dee) (w 0x230c2a48ce70982 0x12c44488a5053a 0x1c0048005017a 0x32602588d11d0e))) (q (q (w 0x1304138800d14c1 0x42c2c78bc904f2 0x25435c8835000e 0x32446c80450216) (w 0x230c0048005053a 0x12c44488d7114a 0x20c0048b81017a 0x260d78c02800b)) (q (w 0x356a006c0051dc5 0x1449d804b800a 0x144848453000e 0x393c05c80448107) (w 0x3404180050096 0x24ea041c0051212 0x17c0224095800e 0xda202fc453063e))))) (q (q (q (q (w 0x2f639e87bb01c2 0x19f433d84d50a11 0x2f43a687cb07a2 0x29cc2a686c10c86) (w 0xb7c1c383890716 0x21bc18f829d0d32 0x13244a140bd8c22 0x1142a684710216)) (q (w 0x2f40a28a8f1cc2 0x114c18f805f0c22 0x1a6430a8005012a 0x1c00680830096) (w 0x118a02fc0051212 0x1c81e4083800e 0x1402f8ac4817b 0x11a02fc0051d5a))) (q (q (w 0x54c20f810712e6 0x32dc556874d02ae 0x2cc402b87ab052a 0x254229829d063e) (w 0x17c1c7804b0c8a 0x1448480051dc6 0x210c13c8822808f 0x127a02bc8ed000e)) (q (w 0x56c25d8e4f08e2 0x2cf407f8777028a 0x2f24260836d181e 0x12ac0228c711956) (w 0x32ac5e4869514ba 0x12c02380051dc6 0x1456280051d5a 0x1c5c9806480bf)))) (q (q (q (w 0x21c7ed8dda80cb 0x1ed421284630a86 0x1f8c3848e5d00d6 0x19428d862515ba) (w 0x140258ee3071e 0x2b14003805f008e 0x148494047800a 0x1b7c0d44047808e)) (q (w 0x17e00387ea8097 0x20ca032c4311bfd 0x35bc02f406b84f2 0x1654355405f800e) (w 0x5ac02240958b2e 0x3ab402380428193 0xb2c0d440d5800a 0x25472d8c5e81bb))) (q (q (w 0x1f6c3a587b106ce 0xc7c19380b50e7a 0x2e9c381896f0656 0x26404d89bd21e6) (w 0x393c02f815b010e 0xe3c35280471ab6 0x2b14002800d01aa 0x3242294095800a)) (q (w 0x21c04d8ba70916 0x16346ad805f0876 0xe3c3528047000a 0x2b1404a800d01aa) (w 0x14845c6400d800a 0x348494047800e 0x348c05e400d800a 0x270404b80b10126)))))) (q (q (q (q (q (w 0x340d780050606 0x6ec0da80568127 0x6bc036882680af 0x1fea04ac0070d2a) (w 0x183c04a800703ca 0x6ec002809300ae 0xbc4644057801a 0x25c143806d0162)) (q (w 0x230c46b907f0ff6 0x1400681af00ae 0x198c203400d800e 0x15e2c789da805f) (w 0x1c3c7268687191d 0x22bc2e4822d04c6 0xf42036c5cb1df2 0x372049c31b0522))) (q (q (w 0x24e44378843151e 0x25429a8842812b 0x2f63068872812b 0x17602e8153041d) (w 0x6e11c81f50035 0x310c5018c450ec5 0x6c17f40c983c6 0x6e14e8ecf02a6)) (q (w 0x101a06ac1e7145d 0x11c424280270826 0x145428987670872 0x1c11d814505de) (w 0x37632c8bb8804f 0x3f6c78185731061 0x228a070c0550356 0x16f433c8a4b1d4a)))) (q (q (q (w 0x38438289810c4a 0x15451688a11a36 0x346a070c0070ade 0x21c0038055007e) (w 0x81461840e181c2 0x11d420a8029088e 0x2db401684bd0aea 0x87431b83d6805b)) (q (w 0x1c1418a86dd007a 0xa740228c8b1b12 0xfc01840e181c2 0x74c30687291aae) (w 0x1c32a843b00aa 0xb1201fc0e1010e 0x22340388d1b188e 0x257a070c0551126))) (q (q (w 0x14f46ba40e7a146 0x10241f4840d097a 0x286c01e821d171e 0x42c64587050dba) (w 0xfc0f6804501c2 0x1ccc3be901481d3 0x42c143821d007a 0x114003808701c2)) (q (w 0x2022078c0e9007e 0x1b7c58b884b099e 0xa1c10e803d0e66 0x130406a8a2f03c2) (w 0x7b4074808701e2 0x11401f80e10216 0x18a433c403f9702 0x189410e85bd05fe))))) (q (q (q (q (w 0x1c144c086dd1cba 0x13240858c8b16da 0x354043826e81ab 0x1c8658055110e) (w 0x874569881081ab 0x189472e81e70b7a 0x432c06a88af0cfe 0x11402a88871152)) (q (w 0xfe01f88bd1702 0x1e4c01e82390059 0x25bc4c086dd1436 0x42c64587310e0a) (w 0x445c17f402d853a 0x346a012c023004a 0x2e44b240d580aa 0x1745cc40b99242))) (q (q (w 0x21c012886304ce 0xa74085802d0452 0x13240624025800e 0x2e4306802517b6) (w 0x15bc02a804501aa 0x22fa012c03f0b42 0x94865402d990e 0x5a45bc89ac804b)) (q (w 0x1762b78f3f0e92 0x15bc76a8a971671 0x7420490b48173 0x56c43189191036) (w 0x17200ec10b2006 0xfc02280d50bae 0x212012c007004a 0x94865405d81a6)))) (q (q (q (w 0x372c23c8052804b 0x1544438a2d1122 0x1da029c0450ade 0x13242b9881b0646) (w 0x1a7c8018ce302b6 0x14c085856f00aa 0x2db203bc045007e 0x22b483b8479169a)) (q (w 0x114029810b00ee 0x942b7803f00aa 0x7643a24053800e 0x1e741ed88310e12) (w 0x3446b583870732 0x372c2eb81d31146 0xfc02a8a2d1122 0x1de00380530ade))) (q (q (w 0x3160038d2116e5 0x16bc1eb835b0d69 0x3140ad801d202e 0x15405c85730c4a) (w 0x175c764810b007e 0x76003802500a6 0x24406785732141 0x745ed84c91c26)) (q (w 0x15403b85d703a6 0x114029856f007e 0x81c0ae401d800e 0x84c08585731022) (w 0x22f4456888720ee 0xfc02a8045003a 0x2b0200ec0530ade 0x228a012c27903c2)))))))) (q (q (q (q (q (q (q (w 0x11e44078bf10e42 0x64402280bb1062 0x221c45088931122 0x14e02a83c9111a) (w 0x409c0ad829d00b1 0x30a02ccf3f2196 0x133c1918ecf0e6a 0x1ae441e82791036)) (q (w 0x2384085829d124e 0x1640294077800e 0x1da02cc03f003a 0x56c0f086950dde) (w 0x1a7c8018ce3015a 0x7402980450216 0x112029c059007e 0x7844088ce30c0e))) (q (q (w 0x22b4457867f03ce 0x16402988a9117a 0x7b2029c01d007e 0xfc0124059803a) (w 0x1943ff4025800e 0x2a9429581511686 0x293c39e8f3f19c2 0xfa424940658fb6)) (q (w 0x1c0a03bc3ef07ea 0x1d244d6802500ca 0x11402c810b1e7e 0x15401f8d1b0bae) (w 0x432c003805300ee 0x16c48178b50804b 0x7b43128e5d0c46 0x1c00e803f004a)))) (q (q (q (w 0x960f08b10803b 0x10ec09c872900dd 0xb1c77b86b8807f 0x23c40e6853d19c2) (w 0x1ca414e804f0c1a 0x292c8658d1b0e92 0x15421d803f0056 0x1a7a01fc007003a)) (q (w 0x3cfc68d815b0216 0x432c022803f00aa 0x11a01fc01d16a6 0x4e40f6860d00ba) (w 0x94032404782b6 0x153c4d68703008e 0x346c8658b811e7e 0xfc2eb874900aa))) (q (q (w 0x745a98045000e 0x19540188d56803b 0x3e40e880970c1a 0x1c21d81ed0e52) (w 0x62c412403f803a 0x38fc6708cf10362 0x1ca4027860d11e2 0x10ec02a8143035e)) (q (w 0x32ea01fc01d007e 0x5a404e84ff0bca 0x409c0ad847903a2 0x7540858f3f03da) (w 0x11e02a8143053a 0x2f4c64a8c430ec5 0x3240164053835e 0x22e4457806901f2))))) (q (q (q (q (w 0x11c45e88ad20ee 0x1d8a016c03f003a 0xd3c1a6834709fa 0x741e4802d1502) (w 0x25c29b8b46805b 0x9e40d98ce0808f 0x1c470905d0fee 0x9942f381f680b3)) (q (w 0x38140308239059e 0x6b47678af506d2 0x1c2439a86e1149e 0x32ec3bf87790b22) (w 0x42c26084b3198e 0x56c0a1829d03aa 0x204202ec0551926 0x1fbc0dc81b300d6))) (q (q (w 0x162030c0071152 0x11c030803f00ba 0xb600e802d035e 0xeec2de83ed1095) (w 0x1d8c6da8fcf1c86 0xd8c0a5824f1a7a 0x1cbc3e9873d15ea 0xc541c38ecf0242)) (q (w 0xa7454083db164e 0x1540a1810b035e 0xfe016801d03aa 0x22bc7ea805300d1) (w 0x19fa01fc01d007e 0x7434a8053835e 0xb601f802d00b3 0x1eda01fc1d1125d)))) (q (q (q (w 0x2c444f58601012e 0x6bc54085d707b6 0xb6003802d003a 0x6cc02ec60d1001) (w 0x11c0128ce119e2 0x76016801d035e 0x7600e80590059 0x18c4316849908fd)) (q (w 0xd1c27e8820804b 0x2a041e4834f069a 0x1541748624805b 0x1c04f4059803a) (w 0x7600e8ac480c3 0x7600e800700b1 0x1e202cc7290f21 0x1172034c8bb0576))) (q (q (w 0x1c3e3406b800e 0x1de003897a80df 0x2f7a03cc0070b4d 0x1c51c4091800e) (w 0x27e0038410813b 0x35ba056c0070389 0x1c71940b9800e 0x30e0038e308177)) (q (w 0x341a062c0071581 0x1c84340c9800e 0x3460038974819f 0x9e2069c00705ed) (w 0x1c0c440d5800e 0x3a600387fa81c3 0x952078c0070c15 0x32742834007800e)))))) (q (q (q (q (q (w 0x3e61018fca81eb 0x1a4207dc7d30cf9 0x20a017c5c9005e 0xec04141178b62) (w 0x1c466403b850e 0x2448574007835e 0x1c27384a90972 0x1c27385c68123)) (q (w 0x136c00440078122 0x187462f4009835e 0x2332048c96f0e96 0x10243ad40098012) (w 0x6ac25f84f9010e 0x1e4c38487770f06 0x27e43d841198f3a 0x1f640cc411b935a))) (q (q (w 0x1d0c39d87990e96 0x48636683cc823f 0xbf2078c14501e1 0x24c2bd41259426) (w 0x15fc01786928127 0x31e30e80c6805f 0x2bb2093c4791625 0x15fc7cb8cbf0692)) (q (w 0x37fc00b412b98fa 0x2c008801507d6 0x8c00d40098012 0x42c6458b9902ae) (w 0x746fa400b807a 0x5e21880768023 0x1200dc33d09b9 0x24a002cac5003a)))) (q (q (q (w 0xe241c587bb0e96 0x2ef4090872f1412 0x5c3ff4077853a 0x3cfc23c80bf0f0a) (w 0x153c33a86a5067a 0x4486580050006 0x21cc49e82f1158a 0xbc41240178c1a)) (q (w 0x1dc18a8017063a 0x183449e887311e2 0xc33a86a50b42 0x2b1400890cb000a) (w 0x1a6400d401785e2 0x3cfc3e685b68037 0x1fc670863f0036 0x153c00b83391262))) (q (q (w 0x14001858f18ae 0x2b1400890cb053a 0x404134401b85e2 0x35d4114402f863a) (w 0x13c248843b1e7e 0x1e3c62b80170672 0x432c00280030b1e 0x1600d82f1158a)) (q (w 0x340e180071e29 0x160088005003a 0x18343d980b5018d 0xe3c090831b017a) (w 0xc402c4007853a 0x10ec00380178876 0x1e3c001811b1e7e 0x2b142d0858f05e2))))) (q (q (q (q (w 0x432c14e80050e92 0x24c2002c01d1bea 0x1e01f860d02ce 0x7400380090019) (w 0x10c002c0050037 0x166306803e809f 0x1de810807b1dfd 0x1d411d81951e7d)) (q (w 0x259c49889650152 0xbc400880e500ee 0x7402790cb000a 0x1de00e800680eb) (w 0x12145df407580ea 0x35c32c854709c2 0x1fe027874880f7 0x1ffc645808b041d))) (q (q (w 0x54c0ab807b12de 0x316c37380810e96 0x13c05e838f003a 0x1834001810b11e2) (w 0x1d40088ac500fe 0x1ee17880052196 0x24e04b80dd01c1 0xd5c4b782ef1731)) (q (w 0x27844f7874b0116 0x24c58787ff18be 0x1ec18a831b0bea 0xe3c00e84c70986) (w 0x42c478893d017a 0x2b1403f860d0006 0x1486580750022 0x3c437340b585e2)))) (q (q (q (w 0x10fa05fc38f18b6 0x1ffc4f0843705a6 0x2fc18a8093161e 0x8ec478893d071e) (w 0x2d418b807a8127 0x42c05e801d0126 0x2b1403f860d0006 0x1486580750022)) (q (w 0x244051407585e2 0x1ee30682f1003a 0x4104412831d017d 0x42c03d823b00ea) (w 0x4403f860d0006 0x1d617880052196 0x1f344d685210335 0xbc400180171e7e))) (q (q (w 0x432c03f838f158a 0x3c5403a895b0022 0x2f2203ac01d000e 0x74006407b94a6) (w 0x1c0c162806480ff 0x139c06a8ce1162e 0x1a54562802b0e92 0x1dd4266800e80cb)) (q (w 0x1ddc17780270ece 0x1d2c0a9808b1e7e 0x3c3c85c89e11c96 0x209458787ff063a) (w 0xe3c545860d017a 0x1ec740400f8e92 0x69485c823b028a 0x29c2a8800f104e))))))) (q (q (q (q (q (q (w 0x1d241c7802b003a 0xc2a780650d2a 0x13c03f82f1158a 0x1486580750022) (w 0x1438c8080800b 0x74001854f00ca 0x4403a90cb05e2 0x1600d807f009e)) (q (w 0x19946b183151e81 0x37e42da8aed043a 0x3e2e18db50b1e 0xa741788bbd0005) (w 0x111c14c80028023 0x4439987990aea 0x1304439893d1dc6 0x234308804310be))) (q (q (w 0x46178800500fe 0xc744128a5d0afd 0x184442f88f10022 0x74849808d1212) (w 0x1622008c07f000a 0x22bc4088101024a 0x1ccc88c881a804f 0xc013800f1562)) (q (w 0x108c18a83490c3e 0xd45d68f410982 0x8742048aed0cca 0x163c2da85b30e02) (w 0x185419c8db505e2 0x3e002807f0b86 0x2092008c0110086 0x139c7278003005e)))) (q (q (q (w 0x184421384c120b6 0x74849808d1dc6 0x4403f800505e2 0x22ec1708068804f) (w 0x1634013869715fa 0x4403f800505e2 0x12a40958544804f 0x9c19c85c31f8e)) (q (w 0x1854178801d0022 0x4603f80051b6a 0x1fc01f86110119 0x32ac60140278022) (w 0x9e00881af004e 0x440d786ef001d 0x1fc01386150672 0x61a007c043000a))) (q (q (w 0x284001401195a2 0x3c75682f1196e 0x9e771801d2126 0x1d2c504803d0005) (w 0x12a017c2f118be 0xdc3a181570112 0x21c572403780c6 0x25bc39d81ab06c6)) (q (w 0x317c017874b05ea 0x24f443987ff006e 0xa017c29d071e 0x1cfc36f86dd0016) (w 0xbc42f383630e86 0x12f2005c611053a 0x134c01280f300fa 0x8c01487bb1436))))) (q (q (q (q (w 0x1c0c38287090002 0x1c5c3b8843f043e 0x16a2000c6d30db6 0x8e1c782510516) (w 0x614e82f50001 0x82406f80891689 0x288c21f4025820e 0x1b4c000802505fe)) (q (w 0x24e43fe800b0046 0xe3c017861110de 0x9c18d8317053a 0x3b8c00282f100c2) (w 0x3c756801d2126 0x600e846f1212 0x2e178811b0005 0x3ab403f80f51c9e))) (q (q (w 0x748498695001e 0x140008ee3053a 0xbc400e806101d2 0x2b441fb4001800a) (w 0x9611d815e8047 0x94013c8e72115 0x1fc000858d000a 0xd9c1278010804b)) (q (w 0x393c7e1811f02b6 0x3ab41c788f1004a 0x748498ee3001e 0x4600282f100fe) (w 0x1ec462d82f312ed 0xd5408f874d0e06 0x94727898f0a42 0xe3c008861111da)))) (q (q (q (w 0x424c771800f1d5a 0x17c2008c07f003a 0x3b5c012cbc90246 0x2b4441280b309ce) (w 0x139c0128f088053 0xa430888230166 0x56c00590b9052e 0x1a5407a8ad11c9e)) (q (w 0x3ab41c780111212 0x748498ee3001e 0x6000807f000a 0x407e80091211) (w 0xbc400e807f00c2 0x1447e64001800a 0x2d4c03f400b9382 0x346c000c001000a))) (q (q (w 0x2a6a007c5a3000b 0x33bc43440118a1a 0x9604c8097010a 0x1d8c7268c8f19c1) (w 0x56c43e806d0a46 0x1a1c53c82450082 0x432c02b822d0e1e 0x11e466d85a3010e)) (q (w 0x315c1808311008a 0x8b403f858f0152 0x2782014cac5000a 0xe3c587882501fe) (w 0x1a8c00b87490c1a 0x432c05b83430152 0x168c04380970132 0x10453c8029008a)))))) (q (q (q (q (q (w 0x740028f39045a 0x2b1200bc07f158a 0x316c3a4400f801e 0x3dc0d5896f0e96) (w 0xadc7618a29062a 0x432c0078087004a 0x5c02180411e72 0x50a007cac5000a)) (q (w 0x5e00e80010042 0x298a007c077001d 0x28ba010c0830176 0xd0c34580ad03d6) (w 0x276c04b8099016e 0x29e400e858f0b46 0xac0028f39045a 0x96562800f00fe))) (q (q (w 0xadc02d83151d85 0x249c40389fd0526 0x2782014c04112ce 0x1fdc15b829317c2) (w 0x1341c7892110ca 0x25c04c80410052 0x2eec86585a3010e 0x2b1400780251702)) (q (w 0x1600d80051e72 0x12007c00108a5 0x74006800f16a6 0x92c075813e801b) (w 0x21ac0868b150ce2 0x3e1a1857f1716 0x740a78cc101a5 0x1452e807f000a)))) (q (q (q (w 0x2e453180828037 0x960068f39000a 0x1a8c21d8f39174d 0xa600680a90036) (w 0xff40b184df01dd 0x7e449e82ca8057 0x14d47ed8eab0c22 0x24246ed80950296)) (q (w 0x3b8c00e8ead2126 0x422c00781f30056 0x9a007c43b003a 0x25c014800f0802) (w 0x1a8c79c8025010e 0x1403f80a90036 0x3d2007c067001a 0x6c351800f0d2a))) (q (q (w 0x3e002807f0152 0x6e79c80cf1211 0x4a012c48902d9 0xadc01285f115a2) (w 0x2a411d82d9002a 0xb640088ba7002b 0x1fc79c80a90476 0x3e0068005001e)) (q (w 0x341168e5d0009 0x163c6b8400d801e 0x74004846e801f 0x3a012c00d00fe) (w 0x1403f8025045a 0x3e000800d0286 0x2400b801513ed 0x2a411d82d90022))))) (q (q (q (q (w 0x50c007807f1e72 0x400e8005001a 0x2002c35f0003 0x6f4016400d813a) (w 0x461568000801f 0x200ac3a50001 0xeb40004017875e 0x961ba8000803b)) (q (w 0x2013c1650001 0xea4000402986f6 0xb60b080008057 0x2017c3830001) (w 0x1a6c00040378702 0xfe1c28000807b 0x2020c37d0001 0xdcc00040438d42))) (q (q (w 0x12e12b8000808b 0x2026c3a70001 0xdbc000404f86d6 0x15e1d8800080a3) (w 0x202dca930001 0x29dc00040639512 0x19e03c800080cb 0x2034cd970001)) (q (w 0x1e6c000406d9476 0x1de0a4800080eb 0x203cc9330001 0x3b2c000407b92ba) (w 0x1fe7b5800080fb 0x2040cfaf0001 0x221400040859fa6 0x22e86980008113)))) (q (q (q (w 0x2046c12f0001 0x1cc000409183de 0x24e5e3800080e7 0x204ac4e30001) (w 0x124000409d970a 0x2862f780008093 0x2051c2010001 0xd4400040a79636)) (q (w 0x2ce6ec8000815b 0x2055c0ab0001 0x1415040b58626 0x2de12e8000800b) (w 0x205dc3ff0001 0x38c00040bd9a26 0x31e86c8000817f 0x2067c8810001))) (q (q (w 0xf8400040d38bee 0x64f3800081bb 0x28a007c00f03d9 0x270206fc3410442) (w 0x26c01d400f801e 0xd141a589e88077 0xc7c4a78f4a81c3 0x2ac32285212126)) (q (w 0x2b146ad8e4f1d5a 0x38e229808d001a 0x222072d09b1ab5 0x1d4c57583870076) (w 0x35ac0e7879d1bb6 0x424c072831f1c9e 0x356c7278ead0156 0x38c0068ac5011a))))))))) (q (q (q (q (q (q (q (w 0x8c054403b88a6 0x2424562803b0047 0x6bc06989c08077 0xee56280610076) (w 0x30c01a401b8036 0x1d40688d010082 0x25c03f87230042 0x1fa01acf3901be)) (q (w 0xd44e04061812e 0x2e404f403580aa 0xec5628f390042 0xcdc0514021811a) (w 0x37c025827f13d2 0x24403b8ed680eb 0x5140a68ddb00ea 0x21c04c887d0f66))) (q (q (w 0x3f0c48684790042 0x3479c80df123e 0x23401d801b006a 0x142f286308043) (w 0x424684843509f2 0x1e0c3f287db020a 0x1e4c3ca81190ea6 0x3e1a002c4790f3a)) (q (w 0x3041a1806f00b6 0x146b584c10ab6 0x18447a5852110de 0x847278ead2126) (w 0x3479c805505e2 0xec00d8035158a 0x6e0338909011a 0x1ea010c043149a)))) (q (q (q (w 0x2cc00d4035809e 0xc78182428037 0x32404d8d788077 0x6c0108ac500be) (w 0x29f424e82be8037 0x228c1d083ce8043 0x15644481c91062 0x2d72014c0290151)) (q (w 0x31202dc9e91886 0x27a202fc1af01aa 0x1be02580bb1ba2 0x6e56280230035) (w 0x150424f84871005 0x3ce46bc40238086 0x2b1404680c90036 0x1de39687f48037))) (q (q (w 0x23c30681391be9 0x1640018d1b204e 0x5a47b040598062 0x7b42a78f3f0e92) (w 0x1d2203dc003001a 0x1dec67085210002 0x23c49890731eee 0x409c2a78f3f1bea)) (q (w 0x1ee001807b1a36 0x6dc670802b218d 0x16403d800703da 0xac0218a4c8057) (w 0xf6400a89e880b3 0x20940f380e11886 0x18343a484790276 0x16468d90271e7e))))) (q (q (q (q (w 0x7c001804b001a 0x185c3d540598056 0x1d2418f86451556 0x8c68d8df5204e) (w 0xdc29f83870142 0x2492011c01f0086 0x346c6fa89c715d6 0x22244e388c680f7)) (q (w 0x228c4e3892680ff 0x338403d807f0742 0xe1c0a686e680f7 0xf4000803719c2) (w 0x338406a88248003 0x1d2432289fb1d72 0x183418f84790002 0x409c2a78f3f1bea))) (q (q (w 0xc02c80231a36 0x16a000c02b003e 0x12c01b8093002a 0x1141ed4023835e) (w 0x8e0d780470046 0x3502019c1af0065 0x33c24380cd01ae 0x1fa201bc01b0a86)) (q (w 0x14fc6fa8037036a 0x233201bc1af0086 0x8c01b805980be 0x6068802b0002) (w 0x4011c729018d 0x2aca000c0670036 0xa00ac015009a 0x2fc575831f141a)))) (q (q (q (w 0xae69e8e63043a 0xde02b801d1565 0xac01b81b519c1 0x346c73180151bea) (w 0x10406e83871a7a 0x600d8001007e 0x248200ac0230035 0x5a430680311ec2)) (q (w 0x1cc2011c1ed0272 0xa1c306808701ce 0x894011801f13a6 0x1d2400a801113d2) (w 0xa5c0018d1b0a9e 0x6c006804b0002 0x402790c700ce 0x3cfc0938d1a8047))) (q (q (w 0x5400880348057 0x3ea018c04b0002 0xc7c32290730d06 0x153c6fa8749011e) (w 0xd60018d1b204e 0x1b3c3e087a31855 0x21cc49e81210d06 0x1d24306831f0c8a)) (q (w 0x346c813854f1bea 0x8940188035003e 0xc00889e9046a 0xa5c00d85a1002a) (w 0xc601180010096 0x16201acd331381 0x89401a80338066 0x6c00a801113d2)))))) (q (q (q (q (q (w 0x8c00080310096 0x124009401580ce 0x6c69e80bd014e 0x1d247b08f3e8047) (w 0x346a018c4c90a9e 0xec3bf873505fe 0x11dc04184d10812 0xb6c1ec803103da)) (q (w 0xa5c07c82bf0132 0x359c00080510086 0x2fc0118e63043a 0x3469e858f0006) (w 0x7b201ac0150036 0xd6c01883db03ce 0xd4008801300da 0x3469e80bf0006))) (q (q (w 0x8c02880430036 0x1448638001002a 0xd600a80010046 0x22443f6829313e1) (w 0x37d201bc8891146 0xe1c0438d1b02d6 0xee05f802f050a 0x12600d806301f1)) (q (w 0x2324498808f1125 0x3541498518809b 0x1d2c03d80771bea 0x1cbc50486df0f76) (w 0x13408582ff0e66 0x20c2027c0030062 0x7c02781c9006e 0x4c0308031009a)))) (q (q (q (w 0x369c02480110cda 0x10c69e8e63043a 0x2fc001803b007a 0x414b801b06e2) (w 0x62c78035002a 0xf405680bd0229 0xd401980068027 0xf32000c0670002)) (q (w 0x45c1434007941a 0x415980a8802b 0xf4009803e803f 0x19429581108027) (w 0x10c46c8835118e 0x5ac14180068063 0x1e0858031063e 0x22444188ea50f51))) (q (q (w 0x10c00388891146 0xc03980bf000f 0xfc020838700f2 0x7c00d8d3d0026) (w 0x162c6518406806b 0xc1c09a8561096e 0x19b41ac813303ce 0x10c06c80cb022a)) (q (w 0x8403c84d707ae 0x34f400980d30046 0x8600f801b0002 0xbc05e8e0d0229) (w 0x43a011cd3d0086 0x222446480650216 0xde18f8018805f 0x224c6b585210009))))) (q (q (q (q (w 0x228c4488005945a 0xbc01b884f1136 0x9c400c402f8006 0x87401780d50392) (w 0xc1428281010e 0x14001402f817e 0x42c0184005909e 0x47439840319112)) (q (w 0xc467d810b063e 0xa5c05f802f000e 0x8401180a90006 0x469e8013006a) (w 0x2a010c01f0036 0x840d780d300a6 0x6c00f8d3d0026 0x2102000c0670002))) (q (q (w 0x1d2479f800b949e 0x346c009cb990e06 0x295c5ed401f99c2 0x1c0c3828131149e) (w 0x2222010cb990216 0x226c4518891000a 0x160018a970042 0x3e2010c0290001)) (q (w 0x8e00d802d004e 0xf403480170ec5 0x5e00d8d3d015a 0x228c448800b1061) (w 0x2e0d480190e06 0x15200cc3d7062a 0x25bc1e5831f0e96 0x2c00280070062)))) (q (q (q (w 0x6400180bf0352 0x21c00180a9004a 0xa04142808b043a 0x1f400d8371028a) (w 0x160008021002e 0x6cc023805d19e1 0x8c67081b703da 0x8400d8371035e)) (q (w 0x202003c001000a 0x1c46680850066 0x84000801b06e2 0xb45ff4007800a) (w 0x1c06980531f9a 0x840008005035e 0x397c83a400180ce 0x3740544005845a))) (q (q (w 0x1600d8001000a 0x1dbc10682b30139 0x44344f480b50072 0x3442c78b750b6a) (w 0x4002822d0096 0x411682810036 0x3382000c0670036 0x2c479f80b7138e)) (q (w 0x44c09681290e12 0x2bc3b980db0efe 0x1a4c17684c100e2 0x1600180110d1e) (w 0xb9408982270149 0x20c204800514b2 0x1140818011002a 0x10c0258df913d2))))))) (q (q (q (w 0x163c00d80010152 0x16ec204802a800b 0xc002808704fe 0x6c2c780a90086) (w 0x5340094005818e 0x1e68d8f3f19c2 0x2e2c7878f0035 0x1a9c2ae866704a5)) (q (w 0xc0c4e080ed003a 0x340048c571f9a 0x6bc008801b0002 0x31c00281af00de) (w 0x163c6fc89e90016 0xa4025801b0002 0x346c2a78756800b 0xa04142821d010e))) (q (q (w 0x34f40398041052e 0x2e002801b0006 0x2c00680070005 0x107404a4007811a) (w 0x2e003802d004e 0x234005801f0005 0xe0038145001a 0xd3c16384e710f1)) (q (w 0x3c00481cd16ba 0x6bc000800d1a16 0x6c00283710006 0x6c0008b5300ce) (w 0xa1c03a82808007 0x6c0008003045a 0x2001c3e90003 0x1806b07d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h40 h55 h59 h61 h87 h88 h95 h103 h107 h117 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2795⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2088,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,Z1369,Z2303,Z3460⟩,⟨Z697,(R Z1496 u95 95),(R (R Z2485 u104 104) u128 128),Z3730⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3933,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u87 Z948 87),(R u34 Z1815 34),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨(R u40 Z357 40),Z4048,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1256,(R u34 Z2135 34),(R u127 Z3166 127)⟩,⟨⟨Z591,Z4129,Z591,Z591⟩,Z1403,Z2332,Z3546⟩,⟨Z722,Z1516,Z2594,Z3773⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,(R u18 Z985 18),(R u40 (R u34 Z1906 34) 40),(R Z2964 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4065,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,Z2223,(R Z3226 u128 128)⟩,⟨⟨Z616,Z4145,Z616,Z616⟩,Z1429,Z2358,Z3594⟩,⟨(R u15 Z786 15),Z1545,Z2670,Z3841⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3996 u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,(R (R (R u103 Z2008 103) u104 104) u119 119),Z3001⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,(R u82 Z1323 82),Z2265,Z3339⟩,⟨⟨Z650,(R Z4161 u117 117),Z650,Z650⟩,Z1453,Z2378,Z3641⟩,⟨Z819,(R u34 (R u1 Z1663 1) 34),Z2706,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),Z1746,(R Z2802 u117 117)⟩,⟨⟨(R u15 Z302 15),Z4035,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2100,Z3113⟩,⟨⟨(R u15 Z530 15),(R Z4117 u107 107),(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1388 u95 95),Z2315,Z3467⟩,⟨Z704,Z1501,Z2499,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u98 Z1839 98),Z2922⟩,⟨⟨(R Z400 u88 88),Z4052,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1264,(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z598,Z4133,Z598,Z598⟩,Z1411,Z2338,Z3560⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1529,(R u55 Z2606 55),Z3803⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,(R u82 Z1011 82),(R u40 (R u34 Z1917 34) 40),Z2969⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),Z2229,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨(R u15 Z620 15),Z4149,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1436,Z2363,Z3613⟩,⟨Z790,Z1606,Z2681,Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),(R u40 Z2026 40),Z3010⟩,⟨⟨Z488,Z4090,Z488,Z488⟩,(R u82 Z1331 82),Z2269,Z3385⟩,⟨⟨Z654,Z4165,Z654,Z654⟩,(R (R Z1473 u31 31) u61 61),(R u127 Z2411 127),Z3661⟩,⟨Z823,(R u98 (R u65 Z1689 65) 98),(R u55 Z2716 55),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3924,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z907 82),(R Z1796 u107 107),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u103 Z330 103),Z4040,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1200,(R Z2114 u107 107),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4121 u107 107),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R Z1392 u95 95) u123 123),Z2324,Z3493⟩,⟨Z713,Z1506,(R u34 (R u18 Z2551 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,Z1852,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4057,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1271,(R u98 Z2158 98),Z3208⟩,⟨⟨Z607,Z4137,Z607,Z607⟩,Z1420,Z2343,Z3575⟩,⟨(R u15 Z778 15),Z1534,Z2630,Z3817⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3984,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,(R u98 Z1948 98),Z2989⟩,⟨⟨(R u65 Z446 65),(R Z4074 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1302 18),Z2235,Z3321⟩,⟨⟨Z628,(R Z4153 u117 117),Z628,Z628⟩,Z1440,Z2368,Z3618⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),Z2692,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4006,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),Z2064,Z3016⟩,⟨⟨Z497,(R Z4094 u117 117),Z497,Z497⟩,Z1341,Z2276,Z3432⟩,⟨(R Z666 u79 79),Z1481,(R u40 Z2446 40),Z3697⟩,⟨(R Z827 u79 79),(R u34 Z1719 34),Z2761,Z3903⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3929 u107 107),Z88,Z88⟩,(R u82 Z914 82),(R u40 (R u34 Z1810 34) 40),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4044,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,Z1242,(R u34 Z2125 34),(R u127 Z3153 127)⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,Z1398,Z2328,Z3503⟩,⟨Z718,Z1510,(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3948,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u103 Z1880 103),(R Z2959 u123 123)⟩,⟨⟨(R u1 Z411 1),Z4061,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1280,(R (R Z2191 u47 47) u59 59),Z3222⟩,⟨⟨Z612,Z4141,Z612,Z612⟩,Z1425,Z2354,Z3585⟩,⟨(R u15 Z782 15),Z1539,(R (R Z2645 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3988,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u87 Z1052 87),(R u103 Z1999 103),Z2994⟩,⟨⟨(R u65 Z452 65),Z4078,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1308 18),Z2242,Z3327⟩,⟨⟨(R u15 Z633 15),Z4157,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1444,Z2374,Z3633⟩,⟨Z815,(R (R Z1655 u95 95) u128 128),Z2699,Z3873⟩⟩,⟨⟨⟨Z244,Z4010,Z244,Z244⟩,(R u82 Z1119 82),Z2076,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u15 Z513 15),Z4098,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3445⟩,⟨Z671,Z1491,Z2465,Z3718⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),Z2773,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3915,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),Z2799⟩,⟨⟨(R Z296 u66 66),Z4015,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R u87 Z1178 87) u88 88) u119 119),Z2089,(R Z3097 u64 64)⟩,⟨⟨(R u15 Z524 15),(R Z4114 u107 107),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1370,Z2307,Z3462⟩,⟨Z701,(R Z1497 u95 95),(R (R Z2486 u104 104) u128 128),Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z949 87),(R u98 Z1827 98),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128)⟩,⟨⟨(R u40 Z363 40),Z4049,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1259,(R u34 Z2137 34),(R Z3175 u117 117)⟩,⟨⟨Z594,Z4130,Z594,Z594⟩,Z1404,Z2333,Z3547⟩,⟨Z723,Z1525,(R u55 Z2595 55),Z3774⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u82 Z998 82),(R u34 Z1910 34),Z2965⟩,⟨⟨(R u1 Z423 1),Z4066,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1287,Z2224,(R Z3227 u128 128)⟩,⟨⟨Z617,Z4146,Z617,Z617⟩,Z1430,Z2359,Z3595⟩,⟨(R u15 Z787 15),Z1546,Z2678,Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3997,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),(R (R (R u103 Z2009 103) u104 104) u119 119),Z3003⟩,⟨⟨(R Z483 u2 2),Z4085,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1325 82),Z2266,Z3341⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,(R (R Z1469 u31 31) u61 61),Z2379,Z3642⟩,⟨Z820,(R u34 (R u1 Z1666 1) 34),Z2710,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z902 82),(R Z1769 u39 39),(R Z2804 u117 117)⟩,⟨⟨(R u15 Z305 15),Z4036,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1196,Z2109,Z3117⟩,⟨⟨(R u15 Z531 15),(R Z4118 u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1389 u95 95) u123 123),Z2319,Z3488⟩,⟨Z705,Z1502,Z2511,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z960 87),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z401 u104 104),(R Z4054 u107 107),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1265,(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,Z1412,Z2339,Z3561⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1530,(R u55 Z2613 55),Z3806⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,(R u82 Z1012 82),(R u40 (R u34 Z1918 34) 40),Z2971⟩,⟨⟨(R u65 Z440 65),Z4071,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1296 18),Z2230,Z3317⟩,⟨⟨(R u15 Z621 15),Z4150,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1437,Z2364,Z3614⟩,⟨Z791,Z1617,Z2682,Z3859⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4003,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R u40 Z2029 40),Z3012⟩,⟨⟨Z489,Z4091,Z489,Z489⟩,(R u82 Z1332 82),(R Z2270 u107 107),Z3412⟩,⟨⟨Z663,Z4166,Z663,Z663⟩,Z1478,(R u127 (R u103 Z2416 103) 127),Z3670⟩,⟨(R Z824 u79 79),(R u98 (R u65 Z1692 65) 98),(R Z2725 u61 61),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),Z1799,(R u55 (R (R Z2829 u23 23) u39 39) 55)⟩,⟨⟨(R u87 Z332 87),Z4041,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1202,(R Z2116 u107 107),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4122 u107 107),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,(R (R Z1393 u95 95) u123 123),Z2325,Z3495⟩,⟨Z714,Z1507,(R u34 (R u18 Z2557 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,Z1860,Z2947⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4058,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1273,(R u98 Z2160 98),Z3212⟩,⟨⟨Z608,Z4138,Z608,Z608⟩,Z1421,Z2344,Z3578⟩,⟨(R u15 Z779 15),Z1535,(R (R Z2641 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3985,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R u98 Z1949 98),Z2990⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),Z2236,Z3323⟩,⟨⟨(R u15 Z630 15),Z4154,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1441,Z2369,Z3619⟩,⟨Z796,Z1644,Z2693,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4007 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),Z2065,Z3017⟩,⟨⟨Z498,Z4095,Z498,Z498⟩,Z1344,Z2281,Z3434⟩,⟨(R Z667 u79 79),Z1482,Z2448,Z3703⟩,⟨(R Z828 u79 79),(R u34 (R Z1729 u2 2) 34),Z2762,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3930,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1811 34) 40),(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R Z4045 u117 117),(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,Z1247,(R u34 Z2126 34),(R u127 Z3154 127)⟩,⟨⟨Z575,Z4126,Z575,Z575⟩,Z1399,Z2329,Z3505⟩,⟨Z719,Z1513,(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3950 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u103 Z1893 103),(R Z2960 u123 123)⟩,⟨⟨(R u1 Z414 1),Z4062,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1282,(R (R Z2193 u47 47) u59 59),Z3223⟩,⟨⟨Z613,Z4142,Z613,Z613⟩,Z1426,Z2355,Z3589⟩,⟨(R u15 Z783 15),Z1540,(R (R Z2646 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3991,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1057,(R u103 Z2002 103),Z2995⟩,⟨⟨Z455,(R Z4081 u107 107),Z455,Z455⟩,(R u82 Z1316 82),Z2247,Z3328⟩,⟨⟨(R u15 Z634 15),(R Z4158 u117 117),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1445,Z2375,Z3635⟩,⟨Z816,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u55 Z2701 55),Z3874⟩⟩,⟨⟨⟨Z262,Z4011,Z262,Z262⟩,(R u82 Z1120 82),Z2077,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u15 Z517 15),Z4099,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3452⟩,⟨Z678,Z1493,Z2468,Z3719⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2776,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z894 18),(R u98 Z1742 98),(R Z2800 u117 117)⟩,⟨⟨(R Z298 u66 66),Z4016,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2096,Z3111⟩,⟨⟨(R u15 Z525 15),(R Z4115 u107 107),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1375,Z2308,Z3463⟩,⟨Z702,(R Z1499 u95 95),(R (R Z2487 u104 104) u128 128),Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3935 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z950 87),(R u98 Z1828 98),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128)⟩,⟨⟨Z380,Z4050,Z380,Z380⟩,Z1260,(R u98 Z2145 98),Z3177⟩,⟨⟨Z596,Z4131,Z596,Z596⟩,Z1406,Z2335,Z3553⟩,⟨(R (R u15 Z746 15) u47 47),Z1527,(R u55 Z2600 55),Z3794⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3956 u117 117),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z999 82),(R u34 Z1912 34),Z2966⟩,⟨⟨(R u1 Z424 1),(R Z4068 u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2227,(R Z3229 u128 128)⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,Z1432,Z2361,Z3596⟩,⟨Z788,Z1548,Z2679,Z3849⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3998,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),(R (R u103 Z2010 103) u119 119),Z3004⟩,⟨⟨(R Z484 u2 2),Z4086,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1328 82),Z2267,Z3355⟩,⟨⟨Z652,Z4163,Z652,Z652⟩,(R (R Z1470 u31 31) u61 61),Z2380,Z3644⟩,⟨Z821,(R u34 (R u1 Z1668 1) 34),(R u55 Z2712 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3921,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),(R u103 Z1778 103),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4037,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1197,(R Z2111 u107 107),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z541,(R (R Z4119 u107 107) u117 117),Z541,Z541⟩,(R (R Z1390 u95 95) u123 123),Z2322,Z3489⟩,⟨Z706,Z1503,(R Z2537 u117 117),Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u87 Z961 87),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4055,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1267,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z600,Z4135,Z600,Z600⟩,Z1413,Z2341,Z3572⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1532,Z2623,Z3813⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,(R Z1021 u88 88),(R u98 Z1936 98),Z2977⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1297 18),Z2232,Z3318⟩,⟨⟨(R u15 Z622 15),Z4151,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1438,Z2365,Z3615⟩,⟨Z792,(R (R Z1629 u31 31) u64 64),Z2690,Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4004,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),(R u40 Z2031 40),Z3013⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,(R u82 Z1334 82),(R Z2271 u107 107),Z3417⟩,⟨⟨Z664,Z4167,Z664,Z664⟩,Z1479,(R u127 (R u103 Z2422 103) 127),Z3690⟩,⟨(R Z825 u79 79),(R u98 (R u65 Z1694 65) 98),Z2753,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z910 82),(R u40 (R u34 Z1800 34) 40),Z2859⟩,⟨⟨(R u103 Z333 103),Z4042,(R u103 Z333 103),(R u103 Z333 103)⟩,(R Z1205 u23 23),(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4123 u107 107),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1394,Z2326,Z3496⟩,⟨Z715,Z1508,(R u34 (R u18 Z2560 18) 34),Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,Z1872,Z2948⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,Z1274,(R u98 Z2161 98),Z3220⟩,⟨⟨Z610,Z4139,Z610,Z610⟩,Z1423,Z2345,Z3579⟩,⟨(R u15 Z780 15),Z1536,(R (R Z2642 u119 119) u123 123),Z3824⟩⟩,⟨⟨⟨Z194,Z3986,Z194,Z194⟩,(R Z1046 u23 23),(R u98 Z1950 98),Z2991⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1305 18),Z2240,Z3324⟩,⟨⟨(R u15 Z631 15),Z4155,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1442,Z2370,Z3620⟩,⟨Z797,(R (R Z1653 u88 88) u95 95),Z2696,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4008 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1108 82),Z2067,Z3071⟩,⟨⟨(R Z510 u66 66),Z4096,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1349,Z2283,Z3437⟩,⟨(R Z668 u79 79),Z1483,(R (R Z2458 u47 47) u64 64),Z3706⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),Z2767,(R Z3907 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3931,(R u1 Z91 1),(R u1 Z91 1)⟩,Z917,(R u40 (R u34 Z1812 34) 40),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,Z1248,(R u34 Z2131 34),(R u127 Z3162 127)⟩,⟨⟨Z588,Z4127,Z588,Z588⟩,Z1400,Z2330,Z3521⟩,⟨Z720,Z1514,(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,(R u18 Z982 18),(R Z1903 u117 117),(R Z2961 u123 123)⟩,⟨⟨(R u1 Z415 1),Z4063,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1283,(R (R Z2195 u47 47) u59 59),(R Z3224 u128 128)⟩,⟨⟨Z614,(R Z4143 u117 117),Z614,Z614⟩,Z1427,Z2356,Z3591⟩,⟨(R u15 Z784 15),Z1541,Z2647,Z3837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3992,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u87 Z1063 87),(R (R (R u103 Z2005 103) u104 104) u119 119),Z2997⟩,⟨⟨Z459,(R Z4082 u107 107),Z459,Z459⟩,(R u82 Z1319 82),Z2261,Z3333⟩,⟨⟨Z638,(R Z4159 u117 117),Z638,Z638⟩,Z1446,Z2376,Z3637⟩,⟨Z817,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u55 Z2703 55),Z3875⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,(R u82 Z1121 82),Z2080,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u15 Z518 15),Z4100,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3456⟩,⟨Z694,(R Z1494 u95 95),(R (R Z2482 u104 104) u128 128),Z3722⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2793,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),(R Z2801 u117 117)⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2097,Z3112⟩,⟨⟨(R u15 Z529 15),(R Z4116 u107 107),(R u15 Z529 15),(R u15 Z529 15)⟩,Z1381,Z2309,Z3465⟩,⟨Z703,Z1500,Z2488,Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3936,(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u98 Z1829 98),Z2912⟩,⟨⟨Z384,Z4051,Z384,Z384⟩,Z1262,(R u98 Z2148 98),Z3196⟩,⟨⟨Z597,Z4132,Z597,Z597⟩,Z1407,Z2337,Z3559⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1528,Z2604,Z3799⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,(R u82 Z1000 82),(R u40 (R u34 Z1916 34) 40),Z2968⟩,⟨⟨(R u1 Z426 1),Z4069,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2228,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z619 15),Z4148,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1433,Z2362,Z3602⟩,⟨Z789,Z1551,Z2680,Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3999,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1082 18),(R u40 Z2025 40),Z3007⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,(R u82 Z1329 82),Z2268,Z3384⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,(R (R Z1471 u31 31) u61 61),Z2381,Z3651⟩,⟨Z822,(R u34 (R u1 Z1669 1) 34),(R u55 Z2713 55),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3923,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),(R u103 Z1791 103),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u87 Z329 87),(R Z4039 u107 107),(R u87 Z329 87),(R u87 Z329 87)⟩,Z1199,(R Z2112 u107 107),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z546,(R Z4120 u107 107),Z546,Z546⟩,(R Z1391 u123 123),Z2323,Z3491⟩,⟨Z709,Z1504,(R Z2539 u117 117),Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z962 87),(R Z1850 u104 104),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4056,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1268,(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z605,(R Z4136 u117 117),Z605,Z605⟩,Z1414,Z2342,Z3574⟩,⟨Z777,Z1533,Z2624,Z3816⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3983,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1023,(R u98 Z1937 98),Z2978⟩,⟨⟨(R u65 Z443 65),Z4073,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1299 18),Z2233,Z3319⟩,⟨⟨Z625,Z4152,Z625,Z625⟩,Z1439,Z2367,Z3616⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),Z2691,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4005,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R u40 (R Z2034 u39 39) 40),Z3015⟩,⟨⟨Z492,(R Z4093 u117 117),Z492,Z492⟩,Z1337,(R Z2273 u107 107),Z3418⟩,⟨(R Z665 u79 79),Z1480,Z2435,Z3691⟩,⟨(R Z826 u79 79),(R u98 (R u65 Z1695 65) 98),Z2755,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3927,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z912 82),(R u34 Z1802 34),(R u55 Z2860 55)⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4043,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1235,(R u34 Z2122 34),(R u127 Z3151 127)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4124,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1395,Z2327,Z3498⟩,⟨Z717,Z1509,(R u34 (R u18 Z2561 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R Z1875 u39 39),Z2956⟩,⟨⟨(R u1 Z408 1),(R Z4060 u117 117),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1277,Z2166,Z3221⟩,⟨⟨Z611,Z4140,Z611,Z611⟩,Z1424,Z2349,Z3582⟩,⟨(R u15 Z781 15),Z1538,(R Z2643 u119 119),Z3830⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3987,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u87 Z1051 87),(R u103 Z1997 103),Z2992⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),Z2241,Z3325⟩,⟨⟨(R u15 Z632 15),Z4156,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1443,Z2371,Z3632⟩,⟨Z814,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2697,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),Z2070,Z3087⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,(R Z1362 u31 31),Z2285,Z3439⟩,⟨(R Z670 u79 79),Z1490,Z2462,Z3716⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),Z2768,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3932,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z940 u23 23),(R u34 Z1813 34),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z356,Z4047,Z356,Z356⟩,Z1251,(R u34 Z2132 34),(R u127 Z3163 127)⟩,⟨⟨Z590,(R Z4128 u117 117),Z590,Z590⟩,Z1401,Z2331,Z3525⟩,⟨Z721,Z1515,(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨Z146,Z3952,Z146,Z146⟩,(R u18 Z983 18),Z1905,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4064,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1285,(R (R Z2196 u47 47) u59 59),(R Z3225 u128 128)⟩,⟨⟨Z615,(R Z4144 u117 117),Z615,Z615⟩,Z1428,Z2357,Z3593⟩,⟨(R u15 Z785 15),Z1542,Z2664,Z3840⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3995 u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u117 117),(R (R (R u103 Z2007 103) u104 104) u119 119),Z2998⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,(R u82 Z1322 82),Z2262,Z3337⟩,⟨⟨Z643,(R Z4160 u117 117),Z643,Z643⟩,Z1447,Z2377,Z3639⟩,⟨Z818,Z1659,(R u55 Z2704 55),Z3876⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R u87 Z1167 87),Z2086,(R Z3095 u59 59)⟩,⟨⟨(R u15 Z519 15),Z4101,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3458⟩,⟨Z695,(R Z1495 u95 95),(R Z2484 u128 128),Z3724⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2794,(R Z3913 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

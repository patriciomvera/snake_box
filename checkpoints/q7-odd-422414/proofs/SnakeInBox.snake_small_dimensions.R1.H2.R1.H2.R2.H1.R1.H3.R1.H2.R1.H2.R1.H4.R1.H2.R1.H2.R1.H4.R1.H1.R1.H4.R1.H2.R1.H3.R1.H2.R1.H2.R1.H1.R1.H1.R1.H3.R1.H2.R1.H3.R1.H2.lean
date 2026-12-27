import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677769774) (lf 155655) (lf 155655)) (lf 12416589993) (lf 7315497035) (lf 206716307046456)) (node (node (lf 81605370651179753903570950) (lf 133056342933606) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7583703087) (lf 16443416787) (lf 3277107)) (node (lf 118209782145171) (lf 3825655849) (lf 1810593) (lf 3441003)) (node (lf 18144022470681) (lf 811075) (lf 129758144512170) (lf 15435874328))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 90068884532266470469812234) (lf 52232104501263) (lf 3285391)) (node (lf 7600842271574581174406) (lf 63225610018867) (lf 14430134471) (lf 3440961)) (node (lf 32437673615379) (lf 136351858475176) (lf 57731273482279) (lf 3309941)) (node (lf 319523) (lf 98530627489893313900199942) (lf 1974385) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 15704342595) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 62127843385361) (lf 3490073)) (node (lf 5570256915) (lf 8929043885775664726162) (lf 12765570287955625001034) (lf 3457359)) (node (lf 120409073901723) (lf 1548349) (lf 62129454243913) (lf 3383707)) (node (lf 1482925) (lf 7047028807) (lf 64329148555315) (lf 131951999451166))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 1360112928808026126) (lf 120410819158163) (lf 3326245)) (node (lf 30238247673875) (lf 31339772796967) (lf 6241755165) (lf 3342685)) (node (lf 52228882915351) (lf 1499311) (lf 136905372803241) (lf 126453501706256)) (node (lf 127004935774343) (lf 120410416455883) (lf 8121131123) (lf 15435874339)))) (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 7315496973) (lf 136905574121656)) (node (node (lf 87420906365063) (lf 136355146301546) (lf 87420906365063) (lf 87420906365063)) (lf 3288670225) (lf 16443482325) (lf 3424567)) (node (lf 819742003734659206) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 2214846489) (lf 1679561) (lf 7584194667) (lf 16643981336))) (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 12322848423588720590862) (lf 3416479)) (node (lf 97317584773263) (lf 63225610002451) (lf 118211594469526) (lf 3547567)) (node (lf 50031738740763) (lf 33539064487963) (lf 1612345848116068390) (lf 3408249)) (node (lf 1368227) (lf 127008023060679) (lf 1657386792527921232) (lf 10603487262))) (node (node (node (lf 2885902347) (lf 117661569302606) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 63227757764691) (lf 3359007)) (node (lf 10403111059) (lf 4094074931) (lf 121510733439179) (lf 3293523)) (node (lf 8043618171440365453450) (lf 499771) (lf 57731273269289) (lf 3506559)) (node (lf 56628003282983) (lf 13490512009) (lf 1666395641519816754) (lf 11678277678))) (node (node (node (lf 17043571204103) (lf 126458467762266) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 133605092909203) (lf 3326247)) (node (lf 47830433718279) (lf 1396146674501828646) (lf 14832853149) (lf 3309923)) (node (lf 10551960966121102950414) (lf 4094107697) (lf 1117024664621220008) (lf 136349106503696)) (node (lf 6715398561535624495238) (lf 120410282221707) (lf 8121131093) (lf 16107044899)))) (node (node (node (node (lf 1335435) (lf 113261912113206) (lf 1335435) (lf 1335435)) (lf 58827026571307) (lf 15906611405) (lf 208914994659388)) (node (lf 113810124955787) (lf 132503030849709) (lf 52232641470487) (lf 3359035)) (node (lf 10330428900450345598984) (lf 8120639529) (lf 128658297348258) (lf 3457393)) (node (lf 2214830097) (lf 1630279) (lf 7584194605) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 8633913990596238000266) (lf 113813011087502) (lf 3547567)) (node (lf 792721505079378056) (lf 92487031319405306755432466) (lf 2040023) (lf 3293509)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 127008828350631) (lf 3187075)) (node (lf 368681) (lf 118211393151111) (lf 132507057856689) (lf 102265185058846))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 63227757748243) (lf 3490079)) (node (lf 14161240211) (lf 4094074901) (lf 120960977617050) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 499765) (lf 108807751456828358694338600) (lf 86871082516496)) (node (lf 56628003266567) (lf 1663051) (lf 134706483585203) (lf 12483584058))) (node (node (node (lf 43433863553039) (lf 136354072559706) (lf 43433863553039) (lf 43433863553039)) (lf 11745452175) (lf 1089990970819895442) (lf 3326251)) (node (lf 47832446984211) (lf 12282388647) (lf 14832738461) (lf 3457383)) (node (lf 10805829787) (lf 175925887434800) (lf 1630362445917470794) (lf 11677319192)) (node (lf 3825541159) (lf 129206509461643) (lf 136905641320629) (lf 16643981347)))) (node (node (node (node (lf 1006706695) (lf 126456051843126) (lf 1006706695) (lf 1006706695)) (lf 58827026554891) (lf 1695823) (lf 3187075)) (node (lf 113811198828687) (lf 132503030800529) (lf 1540282755446358038) (lf 3522875)) (node (lf 32437673631771) (lf 136901614297269) (lf 860261) (lf 3391859)) (node (lf 10805829789) (lf 56630687948871) (lf 130307900154029) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 14362001475) (lf 13745036271623) (lf 13745036271623)) (lf 7315234859) (lf 62127843434573) (lf 3457297)) (node (lf 1812127763) (lf 133603213631667) (lf 136353804878024) (lf 3244363)) (node (lf 120407060603019) (lf 12550824091) (lf 127558852591782) (lf 3416479)) (node (lf 1417379) (lf 1035941177416278150) (lf 16175136944) (lf 119857371365406))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 120410953392339) (lf 3195173)) (node (lf 46731190542357) (lf 16443187381) (lf 6241869909) (lf 3391835)) (node (lf 1302559) (lf 103916332482716) (lf 132506789404841) (lf 9664225296)) (node (lf 88859811120682653817520134) (lf 58829174300683) (lf 134156727763122) (lf 14362001443))) (node (node (node (lf 25840603750407) (lf 16241279077) (lf 25840603750407) (lf 25840603750407)) (lf 3288719405) (lf 7852499029) (lf 3457327)) (node (lf 47832446984199) (lf 1515577) (lf 6376087583) (lf 3309929)) (node (lf 10671579279) (lf 1441184869865881632) (lf 130307900334283) (lf 13825064984)) (node (lf 7046832169) (lf 1053962173263995018) (lf 66528306077753) (lf 11677491246))))) (node (node (node (node (node (lf 155659) (lf 126455514972206) (lf 155659) (lf 155659)) (lf 11879653513) (lf 6241787981) (lf 1693419988130267192)) (node (node (lf 81605370723237347941498886) (lf 136354877866086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688721) (lf 14295916693) (lf 3309875)) (node (lf 118208171532423) (lf 3825655833) (lf 1802400) (lf 3457387)) (node (lf 18144022470673) (lf 598083) (lf 129758144315562) (lf 15704342552))) (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 12322848423588720623686) (lf 3293443)) (node (lf 1187857) (lf 63225878454323) (lf 14430134423) (lf 3473729)) (node (lf 50029859659795) (lf 136351858458792) (lf 56631493189671) (lf 3342709)) (node (lf 352291) (lf 118211393167559) (lf 62129722695761) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 16107044931) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 12396716465226540220488) (lf 3522841)) (node (lf 5570453523) (lf 8929061900174174208146) (lf 12765570287955625000986) (lf 3490127)) (node (lf 120409073868947) (lf 4094124085) (lf 62129454243881) (lf 3408255)) (node (lf 98967590600866) (lf 7047094345) (lf 64329148424243) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 133604958691475) (lf 3162407)) (node (lf 17044108140551) (lf 31339772796951) (lf 12839352759550854397980) (lf 3318163)) (node (lf 52228882915343) (lf 1499295) (lf 132506789159081) (lf 128652524994576)) (node (lf 127005875364007) (lf 129206509478091) (lf 66528306159669) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 14832738507) (lf 7852630077)) (node (node (lf 113809185431687) (lf 133057014022256) (lf 113809185431687) (lf 113809185431687)) (lf 7583703081) (lf 16443416725) (lf 3506487)) (node (lf 963857191810515078) (lf 3825639449) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 2214846481) (lf 1745097) (lf 7315742797) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 12322848423038629232654) (lf 3449251)) (node (lf 720655664502898824) (lf 63225878437907) (lf 1761493) (lf 3178821)) (node (lf 85232590957988797898440714) (lf 33539064422427) (lf 1612345298024710182) (lf 3424633)) (node (lf 1400995) (lf 118210990497927) (lf 1657386792527921200) (lf 10940039198))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 63228026200147) (lf 3408159)) (node (lf 12013723795) (lf 7852171315) (lf 121510733439131) (lf 3342675)) (node (lf 8043618172539877081226) (lf 4094124085) (lf 66528037642313) (lf 3539327)) (node (lf 56628540153895) (lf 1908937) (lf 1666395641519685682) (lf 12214255651))) (node (node (node (lf 25839664226311) (lf 128657491050586) (lf 25839664226311) (lf 25839664226311)) (lf 11879702671) (lf 133605361344659) (lf 3162411)) (node (lf 47832447000599) (lf 1396146674501828630) (lf 121510733455517) (lf 3342691)) (node (lf 10551960965571011592206) (lf 4094107681) (lf 1925227) (lf 10469212184)) (node (lf 8486322021408760414342) (lf 129206375243915) (lf 8121131061) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 14832738445) (lf 208914457788476)) (node (lf 113811198697611) (lf 132503030849705) (lf 47834326425623) (lf 3391803)) (node (lf 1269787) (lf 8120639513) (lf 133056343859362) (lf 3482023)) (node (lf 2214797329) (lf 47834058006599) (lf 110016382146554406048989228) (lf 102265050841116))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 13893189774) (lf 3383707)) (node (lf 792721505079361672) (lf 133602945179827) (lf 16711868617) (lf 3342661)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 127558852821190) (lf 3219847)) (node (lf 434217) (lf 127007486173319) (lf 16175169768) (lf 10603749406))) (node (node (node (lf 10403045515) (lf 131955220676686) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 102157552558725185994768402) (lf 3522847)) (node (lf 14161436819) (lf 7852236853) (lf 120960977551514) (lf 3490135)) (node (lf 85837127663781805736280076) (lf 499757) (lf 108807751488355205353373736) (lf 95667175669776)) (node (lf 56628540137479) (lf 50033081294923) (lf 133605898215603) (lf 548899))) (node (node (node (lf 25840603750411) (lf 15435874405) (lf 25840603750411) (lf 25840603750411)) (lf 11745419407) (lf 1744981) (lf 3359023)) (node (lf 30238650327047) (lf 12282388631) (lf 995415378645057692) (lf 3506535)) (node (lf 88521357582479) (lf 175925887434784) (lf 1630362445917470762) (lf 12214255640)) (node (lf 7046766631) (lf 129207314768011) (lf 134706483601589) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 44535523139655) (lf 3195139)) (node (lf 6420178585566483398790) (lf 797232803100295312) (lf 1540278906820018198) (lf 3350935)) (node (lf 50029859676187) (lf 136901614297257) (lf 893029) (lf 3424627)) (node (lf 10805829777) (lf 47834057990151) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 40133852274697) (lf 14630469699) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 62127843434569) (lf 3211543)) (node (lf 3422740499) (lf 133602945163411) (lf 1794139) (lf 3260747)) (node (lf 120409073885339) (lf 12550758555) (lf 127008761233574) (lf 3441021)) (node (lf 1482915) (lf 1035945575462789254) (lf 132506990739632) (lf 10604027934))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 133605092925651) (lf 3227941)) (node (lf 116560313360530) (lf 16443220149) (lf 6241869901) (lf 3440987)) (node (lf 18144022454295) (lf 1532087) (lf 136904835915977) (lf 113259361976336)) (node (lf 127005338443943) (lf 58829979607051) (lf 1099011914909499570) (lf 14362632278))) (node (node (node (lf 43432789794823) (lf 16643981413) (lf 43432789794823) (lf 43432789794823)) (lf 3288719401) (lf 7852433429) (lf 3522863)) (node (lf 84023517546404981246148614) (lf 3825655861) (lf 6376054863) (lf 3342697)) (node (lf 10671546511) (lf 581699) (lf 130307900137643) (lf 14362001432)) (node (lf 7046897705) (lf 1679437) (lf 206716307144808) (lf 113261375242286))))) (node (node (node (node (node (lf 548875) (lf 128654538260526) (lf 548875) (lf 548875)) (lf 15637815465) (lf 7315529805) (lf 16712114409)) (node (node (lf 87420906365067) (lf 131957099724906) (lf 87420906365067) (lf 87420906365067)) (lf 3288702993) (lf 1810645) (lf 3359031)) (node (lf 118209782210711) (lf 8120639543) (lf 1859683) (lf 3539307)) (node (lf 2214846493) (lf 630857) (lf 129207784521898) (lf 16107044888))) (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 100948774286038799349235726) (lf 3326211)) (node (lf 44533509398537) (lf 32439284424723) (lf 14430036119) (lf 3506497)) (node (lf 32437673615371) (lf 1531963) (lf 1612345848116297798) (lf 3252619)) (node (lf 417827) (lf 127007486189767) (lf 62129722695729) (lf 133051376877596))) (node (node (node (lf 2885804043) (lf 16241279043) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 1728595) (lf 3244315)) (node (lf 12013707411) (lf 1482805) (lf 12765570287955624935450) (lf 3211601)) (node (lf 120409073868939) (lf 4094124077) (lf 66527500755017) (lf 3441023)) (node (lf 1368103) (lf 1646791) (lf 63228563054643) (lf 136350046027806))) (node (node (node (lf 17043571204107) (lf 136353804124246) (lf 17043571204107) (lf 17043571204107)) (lf 11879702699) (lf 133605361377491) (lf 3211559)) (node (lf 30238650343447) (lf 31339772698647) (lf 14832853205) (lf 3514795)) (node (lf 10551960966121102983190) (lf 1433759) (lf 1080992019110232232) (lf 131951059927056)) (node (lf 127005338427527) (lf 113813212455051) (lf 7852679253) (lf 15704342563)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 15906480331) (lf 208914994790492)) (node (node (lf 113810124972175) (lf 136355548954736) (lf 113810124972175) (lf 113810124972175)) (lf 7583703057) (lf 1761367) (lf 3522871)) (node (lf 963870385950048390) (lf 8120639541) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 18143888220177) (lf 1745101) (lf 7315742765) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 113813078204559) (lf 3482023)) (node (lf 792713258540826760) (lf 92484965266054652776169490) (lf 16711868629) (lf 3195205)) (node (lf 87421711769747) (lf 32439015923739) (lf 128108608643271) (lf 3449251)) (node (lf 1466531) (lf 127007083520135) (lf 1657386792527724592) (lf 95668115193886))) (node (node (node (lf 5033517067) (lf 13825253454) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 63228026216531) (lf 3440927)) (node (lf 14161207443) (lf 4094107701) (lf 120960977617098) (lf 3359063)) (node (lf 1286173) (lf 4094124077) (lf 66528037642281) (lf 9663873040)) (node (lf 30239724199943) (lf 1646729) (lf 1666395090623021106) (lf 12215148598))) (node (node (node (lf 25840603766799) (lf 131956025983066) (lf 25840603766799) (lf 25840603766799)) (lf 11745452199) (lf 981902380739747986) (lf 3244331)) (node (lf 30238650327059) (lf 1396146674501730326) (lf 121510733389981) (lf 3359079)) (node (lf 88521357615255) (lf 4094042145) (lf 59930564976683) (lf 10603446296)) (node (lf 1384489) (lf 129207314800843) (lf 112434528969722038816768052) (lf 16241279011)))) (node (node (node (node (lf 89070240874630) (lf 119858981978166) (lf 89070240874630) (lf 89070240874630)) (lf 32438747488267) (lf 15906480269) (lf 3129438)) (node (lf 113810124955783) (lf 132503030849681) (lf 1540282755446358086) (lf 3473723)) (node (lf 17044376608787) (lf 66524279021593) (lf 133056612294818) (lf 3539313)) (node (lf 10625473221738958618640) (lf 56630151028807) (lf 132507057873101) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 13893157006) (lf 3211535)) (node (lf 1204243) (lf 133603213615283) (lf 2040021) (lf 3211591)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 127558852821158) (lf 3375485)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 132506990739632) (lf 113260301500446))) (node (node (node (lf 11476787339) (lf 133054732320846) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 102158438002440724053245970) (lf 3293473)) (node (lf 1220629) (lf 12416622771) (lf 120410617757850) (lf 3539287)) (node (lf 6936696433977169445004) (lf 499741) (lf 136905372803303) (lf 100065222246416)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 134156727894226) (lf 13825064995))) (node (node (node (lf 43432789794827) (lf 15704342629) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 6241820755) (lf 3408175)) (node (lf 47830836371463) (lf 100617327796375) (lf 6376087639) (lf 3178857)) (node (lf 10805829783) (lf 175925887369248) (lf 1630362445917274154) (lf 12482723864)) (node (lf 3825606697) (lf 981897982156300426) (lf 136355885252788) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 90067113590792198824411146) (lf 52232104534087) (lf 3227907)) (node (lf 7600842263877932630150) (lf 1466419) (lf 1540282755446259734) (lf 3375425)) (node (lf 50029725442059) (lf 101717040857256) (lf 958565) (lf 3506547)) (node (lf 10805813393) (lf 56630151012359) (lf 130307833036972) (lf 10469810204))) (node (node (node (lf 109962438189190) (lf 827459) (lf 109962438189190) (lf 109962438189190)) (lf 7315267629) (lf 62127843434513) (lf 3375385)) (node (lf 5570224147) (lf 133603213598867) (lf 51133398278219) (lf 3342667)) (node (lf 120407194820755) (lf 102816351084699) (lf 1908841) (lf 3539325)) (node (lf 1417385) (lf 1646665) (lf 1990771) (lf 126454441230366))) (node (node (node (lf 13624500363) (lf 126458199326806) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 118211795902611) (lf 3260709)) (node (lf 1237015) (lf 9002857885867424759956) (lf 6241869853) (lf 3490139)) (node (lf 18144022421519) (lf 1532079) (lf 136904835915945) (lf 117657408552976)) (node (lf 100616656707719) (lf 99739700883462732043010058) (lf 133605831098546) (lf 14630469667))) (node (node (node (lf 43433863536647) (lf 128658296356966) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688745) (lf 1745107) (lf 3211569)) (node (lf 100615985488019) (lf 31339772813337) (lf 6376054815) (lf 3359083)) (node (lf 720663361889681550) (lf 614467) (lf 129207851638955) (lf 14630469656)) (node (lf 11879653543) (lf 5436448843) (lf 1693419988130267192) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524425) (lf 7315628109) (lf 16712016057)) (node (node (lf 113809185431691) (lf 133056611369066) (lf 113809185431691) (lf 113809185431691)) (lf 7583703085) (lf 2007253) (lf 3408183)) (node (lf 118209782145159) (lf 66524279136297) (lf 63229100089443) (lf 3244397)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 1941613) (lf 16241279000))) (node (node (node (lf 9597689991) (lf 117660227125306) (lf 9597689991) (lf 9597689991)) (lf 129204227498123) (lf 12322848423588720623630) (lf 3350935)) (node (lf 82209907429036952849072140) (lf 63225878470707) (lf 118211661586583) (lf 3522881)) (node (lf 50029859659787) (lf 33539064487979) (lf 1612345848116297766) (lf 3375481)) (node (lf 811043) (lf 113812943986823) (lf 62129454063665) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 50033618231379) (lf 3391773)) (node (lf 14161191059) (lf 3825639475) (lf 12765570287405265141786) (lf 3277139)) (node (lf 6862900449933387776138) (lf 4094124061) (lf 66527500754985) (lf 3473791)) (node (lf 30239724216359) (lf 15638012103) (lf 1666395641519816786) (lf 11677319203))) (node (node (node (lf 25839664226315) (lf 14630559834) (lf 25839664226315) (lf 25839664226315)) (lf 97318524510351) (lf 120410953375891) (lf 3309863)) (node (lf 47830836387863) (lf 30239992635415) (lf 14832853197) (lf 3162467)) (node (lf 10551960966121102983182) (lf 102266796621982) (lf 1117020816129196200) (lf 133050571571216)) (node (lf 127005875298439) (lf 129207314784459) (lf 7852679221) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 13758980237) (lf 208914994790460)) (node (node (lf 113811198713999) (lf 136355683172466) (lf 113811198713999) (lf 113811198713999)) (lf 91882494582086001678942224) (lf 52232641470535) (lf 3211577)) (node (lf 10330428900450345598996) (lf 3825541145) (lf 133606435250403) (lf 3441009)) (node (lf 2214830105) (lf 14228750536) (lf 7584194637) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 128655343566906) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 13893189830) (lf 3514795)) (node (lf 792721505079378060) (lf 92487031301390908245950482) (lf 1761481) (lf 3227973)) (node (lf 87421711769739) (lf 1414163272303001642) (lf 128108608413863) (lf 3539321)) (node (lf 1859747) (lf 127008023109831) (lf 1657386792259289136) (lf 100066161770526))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 50033618214931) (lf 3473695)) (node (lf 12013756563) (lf 7852204085) (lf 990912328639266970) (lf 3408215)) (node (lf 51129237020685) (lf 4094124061) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 56628540203047) (lf 15638012041) (lf 134706483716275) (lf 12482723875))) (node (node (node (lf 43432789811215) (lf 133055537627226) (lf 43432789811215) (lf 43432789811215)) (lf 96218744414351) (lf 1089988771796639890) (lf 3309867)) (node (lf 47830836371475) (lf 1396146124410372118) (lf 14832803997) (lf 3424615)) (node (lf 88521357615247) (lf 3825606689) (lf 58830516477995) (lf 286744)) (node (lf 3288670247) (lf 120410416439435) (lf 136905641320661) (lf 16241680498)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 1062970472097464460) (lf 3162371)) (node (lf 113811198697607) (lf 132503030833297) (lf 12617996332616565440534) (lf 3506491)) (node (lf 17044376608779) (lf 94300641405253634983526424) (lf 827491) (lf 3359091)) (node (lf 88521357631633) (lf 56630687899719) (lf 132507057873069) (lf 113260167282716))) (node (node (node (lf 7305658333200028598407) (lf 13825065027) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 113813011087502) (lf 3244303)) (node (lf 1812111379) (lf 133602810945683) (lf 2040009) (lf 3342663)) (node (lf 102814874558603) (lf 12550824107) (lf 1044962122311188646) (lf 3391869)) (node (lf 1384611) (lf 963883583378350214) (lf 16175169712) (lf 117658348077086))) (node (node (node (lf 13624270987) (lf 136353267253326) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 102158438020455122562727954) (lf 3178789)) (node (lf 15944596496403) (lf 16443154611) (lf 1810525) (lf 3359067)) (node (lf 8117414155484147122316) (lf 103916332548252) (lf 132506789404873) (lf 102264245534736)) (node (lf 88859811084653856798556166) (lf 50033081278475) (lf 134156727894194) (lf 13825761358))) (node (node (node (lf 43433863536651) (lf 16107044965) (lf 43433863536651) (lf 43433863536651)) (lf 1450033) (lf 7852433491) (lf 3440943)) (node (lf 47832447049751) (lf 828762948696850582) (lf 6376087631) (lf 3211625)) (node (lf 10805829775) (lf 175925618933792) (lf 1630361895557480490) (lf 548888)) (node (lf 3288670217) (lf 1053955576194228362) (lf 2039929) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 90068884478223274941366282) (lf 43435743043599) (lf 3260675)) (node (lf 7600842271574581174410) (lf 32439284441139) (lf 12617996332616565440534) (lf 3408193)) (node (lf 50031738724379) (lf 136351858475188) (lf 1892455) (lf 3539315)) (node (lf 88521290514576) (lf 56630687883271) (lf 131957301805228) (lf 126454307012636))) (node (node (node (lf 109962438246537) (lf 15435874371) (lf 109962438246537) (lf 109962438246537)) (lf 7315365933) (lf 62127843418129) (lf 3424537)) (node (lf 3422773267) (lf 6863008549520194945170) (lf 51133398278171) (lf 3359055)) (node (lf 120407194820747) (lf 846779546229620890) (lf 66528037642343) (lf 3359103)) (node (lf 1482921) (lf 5436416071) (lf 64329148555347) (lf 128653464518686))) (node (node (node (lf 86321394720907) (lf 128657222615126) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 133605361361107) (lf 3309861)) (node (lf 17044108140563) (lf 1499191) (lf 6241820701) (lf 3539291)) (node (lf 17044242358287) (lf 1532063) (lf 136905372803273) (lf 119856431841296)) (node (lf 127005875314855) (lf 99740291179273090748661770) (lf 2007157) (lf 14631067738))) (node (node (node (lf 43433863667727) (lf 131956831289446) (lf 43433863667727) (lf 43433863667727)) (lf 3288719377) (lf 14832804051) (lf 3162419)) (node (lf 118208171532435) (lf 66524279136309) (lf 6375989279) (lf 3391851)) (node (lf 1318945) (lf 680003) (lf 129758144512202) (lf 827416)) (node (lf 15637749927) (lf 6241755211) (lf 206716307144760) (lf 119858445107246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224614682810ea5 0x224e1bd83810a49 0x22560d081a70a4d 0x192244bc7410dd9) (w 0x226e34e88998e82 0x1cb433b489d82ca 0x22863a0869c913f 0x592451c89b06e9)) (q (w 0x18c435348a58252 0xddc31786a48d4f 0x1cb439546a58ca2 0x17f4454c6a1114f) (w 0x1cb438748ab86ee 0xa341bb470f8e56 0x22be2878532915b 0x17ea458c7410ce5))) (q (q (w 0x1cfc30a48b38a7e 0x1d0439348b58c66 0x18ac39585fe916f 0x22e63a0873e8e57) (w 0x149445dc8970e4d 0x1a4245ec53f1166 0x18b437846918e82 0x1c9a460c52b117f)) (q (w 0x230e30a88b99172 0x1c9c2fe48c59166 0x19ce4508672918f 0x133245bc8b70d09) (w 0x7fc2b448c987da 0x23363a0870c9197 0x194a467c3e5071d 0x73c12d48d18c62)))) (q (q (q (w 0x2356458870c91a7 0x185246bc28106ed 0x18c43a548d98e92 0x193a46dc6530c2a) (w 0x1e8a46ec6790e26 0xe4421a48df868e 0x238e094816691c3 0x1ec4472c21704b9)) (q (w 0xaf400a48e78f5a 0x1cc433f48e9835a 0x6d415786570cff 0x23b618282e891d7) (w 0x17d2477c34906e1 0x19cc47742d985b2 0x23ce14088f184b6 0x23d62f5834b0c1d))) (q (q (w 0x9f613e854d0b55 0x23de300870f0b55 0xafa47cc5890a7e 0x1a4434e42d585aa) (w 0xdd444d816891f7 0x23fe3ed801491fb 0x1b02480c6330e69 0x24163a389038e26)) (q (w 0x1a22361c6e50d85 0x240432449078c56 0x1cdc39c869e8c93 0x242e27a87b89213) (w 0x243609a81390029 0x1a5a487c7410dad 0x1ce434949118c5e 0x1b7248ac64b1227))))) (q (q (q (q (w 0x1f7c00a49119222 0x245e48787348fbf 0x1aca3e8c7d10029 0x19841c389198c4e) (w 0x24761d7842e9237 0x134a48fc7450c29 0x13ec42c492187c2 0x18b433c492389ee)) (q (w 0x249e351825f124b 0x2122494c8b10e69 0x1eda495c7b509fa 0x24ae49584ff09f6) (w 0x17fa496c7410d09 0x24b434e492f9152 0xcc2499c2ed1263 0x18bc3454935853a))) (q (q (w 0x24e632882ed126f 0x193449dc72d0da1 0x1b3249fc49d127b 0x250e39389418e82) (w 0x524a2c9070c99 0x1c4c3a347cd8f9a 0x97c33cc6150cf2 0x19ee318867a928f)) (q (w 0xc14432494984be 0x1ce439b494b9026 0x18be3178650929b 0x6d434787330cb1) (w 0xac431086808ca3 0x1f6c0e146218cba 0x6d431386608d1f 0x19861f784d28c4f)))) (q (q (q (w 0x1602114c2290b05 0x1d0435f47db8a1e 0x253e39c86d88d7f 0x240c32749518d9e) (w 0x155442e49538852 0x227c344495590c2 0x1eb427e87fc8d13 0x10bc02b809a913f)) (q (w 0x102c1c74957886a 0x5a24acc503085e 0x24fe3d687fd127e 0x256e3fd84ff0f59) (w 0x2162485c90b0f6d 0x242e48584fd09f2 0x21a24aec3ef0999 0x228439f495f889a))) (q (q (w 0xd54450c61506ea 0x20b41a3879e92c3 0x25961aa878e92c7 0x21c24b3c3550f41) (w 0x14a24b4c7c509f2 0x13fc42b496b8a7e 0x13f4432496d8f8a 0x1a940b4496f8f8a)) (q (w 0x21ec328831692e3 0x19463e48014862f 0x1efa3ebc7d70029 0x25d63e189738a0e) (w 0x25de0fe81ff0b71 0x5a23a4c6e50e91 0xf2c2dc497991b6 0x25f6316871092f7)))))) (q (q (q (q (q (w 0x25fe02d85830a29 0x1c9c4c0c7410df9 0x26161d984349307 0x261e1a782170665) (w 0xc7e19081bf063d 0xdda190c27f06ed 0x16aa4c4c27f124e 0x1cb438d48d591aa)) (q (w 0x16ac46686fc8e37 0x23363a087168dfb 0x134426a840b07ed 0x2636100829a9317) (w 0x263e308890906e5 0x73c434499186aa 0x260439a4993902a 0x24064808716932b))) (q (q (w 0x18cc4cbc7270c01 0x266e4a687289333 0xcc24cec5fd0c1a 0xba24cfc37311f6) (w 0x9824d0c2610d12 0x85c4d046898d12 0x1cc430b49a1854e 0x6d400386571347)) (q (w 0x269e1088219134b 0x1c624d4c5e10f89 0x233439347198e72 0x26b639385fe9357) (w 0x17fa38bc7170c66 0x172c24882eb116e 0x9dc2db44918e2e 0x26c610b8260935f)))) (q (q (q (w 0xdd24d9c3051111 0xc0c3bd49b586aa 0x9743398374936f 0x26ee13f83491373) (w 0x185e30c8617000d 0xbaa30cc72b0e75 0x1c9c14e86330d0a 0x1cae2ef860e8d0b)) (q (w 0x18024dec5e10b95 0x19d245bc2ed116e 0x1a4e34989bf8e72 0x1e224e0c3130ef5) (w 0xcca4e1c303060a 0x27161b988fb91f6 0x271e41a82171015 0x13424e4c3050fe9))) (q (q (w 0xc243b649cb8282 0x18c63188698939b 0x14aa4e7c5870c25 0x6bc28949d1839e) (w 0x274e34887348a27 0x275602c805b0b09 0x16124ebc5870c1d 0x12424ecc05500ae)) (q (w 0xc141bb44918bc2 0x265e29f899693b7 0x1a8a4eec53f0c01 0xd1c4cf462d8c5a) (w 0x18b63168710933f 0x27862d689df86ee 0x17324f1c2a7133d 0x24c417549e5854e))))) (q (q (q (q (w 0x13424f4c37313cf 0x1c4c38149eb8286 0xcc24f6c6950e07 0x27b419949ef854e) (w 0x27c639c86fe93db 0x27041b946878d0e 0x27d6318832e93e7 0x1bfa4fbc5570b65)) (q (w 0x73c17449bf937e 0x27ee2c385b293f3 0x27f604a80990ca1 0x1d924ffc3ed09a9) (w 0xa04500c80704fe 0x22445004a0384a2 0x28162c486129403 0x12a41d184ab071d))) (q (q (w 0x12a41e283b8940f 0x282e23e838e9413 0x14aa506c4af140e 0x1bfc3778577083a) (w 0x19d433b86290c56 0x1076283821704c2 0x16b2314c46509a9 0x1cb4377462b8b12)) (q (w 0x235646a825e8dff 0x10ca507c4e709a5 0x139c1c74a1180a6 0x285627284cc9427) (w 0xe3a50bc4e70999 0x2642194a19890a 0x28761d1842e9437 0x159a50fc40b09a1)))) (q (q (q (w 0x28862d985b7040a 0x288e25584af071d 0x140a512c3b10951 0x12142684a278332) (w 0x12dc1c74a29871e 0x28b61e2838e9457 0xc8a517c587135d 0x5dc2814323837a)) (q (w 0x28ce23f838e9463 0x284a51ac08d1121 0x5dc2194a1389ca 0x28e63818574946f) (w 0x162412e89290c25 0x2342184929842e 0x18cc39a86129477 0x1c4d186aa8c67))) (q (q (w 0xec01c89a3870e 0x43c08880d901ae 0xa944d24039831a 0xb6c2fa40d7853e) (w 0x215c27b887081b3 0x6de0db8014947b 0x28fe40a84f71021 0x29063bc84f70ef9)) (q (w 0xe24521c38d0971 0x212c27a8848948b 0x246c0da4a479246 0x214427d885e9237) (w 0x1d7427d875a9493 0x1fec27d87fc9497 0x218427d8852949b 0x29463188330949f))))))) (q (q (q (q (q (q (w 0x294e41384f51051 0x295642c811f0f31 0x295e42e84f510d1 0x29663fe84f50ffd) (w 0x296e3bd84f50ef9 0x29763fa83030ee1 0x297e18181cf0f01 0x29862c484dd0c25)) (q (w 0x298e43084f510d9 0x2440be805b086d 0x299e24485d494cb 0x10ba534c45f09a2) (w 0xf142544a6b87da 0xbac498837694db 0x1fd440589c91263 0x188631081b494df))) (q (q (w 0x59250fca1f09a9 0x192a538c4fd01ce 0x24540b34a738e72 0x29d61a4818b0662) (w 0x29de30a88b90bfd 0x253c3a14a798bc2 0x29f630a84c114f7 0x29fe1e983d71345)) (q (w 0xcca540c50f0ba9 0x16c1fb4a83922a 0x5a21fbc4d1099a 0xdca542c2eb128a) (w 0x24bc1b94a8786aa 0x2a26208859c925f 0x130436bc6330dad 0x2a362c485709517)))) (q (q (q (w 0x2a3e01583c90079 0x1b62548c5550b71 0x111c4d146d994e6 0x150c0ea4a73889e) (w 0x1852549c52b0a4a 0x2a5e3898a958e8e 0x199c5498a998de2 0x3d400386230dc6)) (q (w 0x3bc1eb839909fe 0x742a08a73093e 0x1b0429585250852 0x1cb438986d10dde) (w 0xe6427f87450e8e 0x16e2549c3d307ae 0x2a7613b8a9b8a7a 0x2a7e18983770c02))) (q (q (w 0x1312515c4b51455 0x2a22550c3d50236 0x2a262dc85b30496 0x1daa551c11902c9) (w 0xf2552c74d0306 0x9e05980af004e 0x255a553c3af0951 0x2842554c435005e)) (q (w 0x1a6c35e4aab80b6 0x2ab600383df0c4a 0x2abe3b883130c01 0x175a558c08d0869) (w 0xa742ec4ab38572 0xbac49b86d2956b 0x126449e8168926f 0x2ae62ac8534956f))))) (q (q (q (q (w 0x55c3c74abb83be 0x183430784dd0682 0x18543a486d2957b 0x229255fc49d0e93) (w 0x1d0c30a4ac191b6 0x1cdc39c87429587 0x1834562c6150e87 0x1ace3598386958f)) (q (w 0x1d04564c7350c1d 0x167c0f08ab89597 0xd429a41e18386 0x2b3646d81649573) (w 0x14fc54cca990a49 0xbcc5034acf900e 0x2b461c684870bb2 0x14fc29288bb0c01))) (q (q (w 0x2b56401880715a7 0x10ca56bc9090c25 0x32c00a81090122 0x2b4424385d9140e) (w 0x1fda568c38d0f92 0x2a5c3884ad98692 0x10ba54bc5a90e23 0x288a568cad10776)) (q (w 0x1b943694adb871a 0x2b7e07b8abe95bb 0x1fdc39f83490c65 0x18ce3d6835f0c2a) (w 0x1d0e30a87430c25 0x1d2a116c22d11d1 0x18cc25f834914a2 0xd7c24a87f70c2a)))) (q (q (q (w 0x1eb446c86e50da6 0x121c2ec829d15be 0xe6427b85870fea 0x2b2a25fc8030ff6) (w 0x1fdc30a873f0692 0x13dc2c385df06b6 0x200a565c7ff0ff6 0xd245284acf959e)) (q (w 0x18543d6874b0252 0x2b863fb8a5186c6 0x176414e8ae38572 0x13dc25f8acb15cb) (w 0x2b443fd8adb0ffa 0x141454c4acb8ffe 0xafc007822e95a3 0x2ba6318874a95cf))) (q (q (w 0x184a575c615066a 0xd3c1988aed93a6 0x33c00a81450fee 0x24343c78113053a) (w 0x135c24485d90f92 0x161c56584d5099a 0x2b2e4628806921b 0x1752577c35f0f59)) (q (w 0x2bce2bc8af1890e 0x1a9c543490d921a 0x1a36354868c95eb 0x2bde30a82eb0e96) (w 0x1e3a57cc0eb0612 0xe442174afb869e 0x29642438ae495fb 0x10ba572c7ff15b6)))))) (q (q (q (q (q (w 0x12fc57fc4330062 0x1ffc56d87fd15ca 0xb421b44bf921a 0x2b6221bca250762) (w 0x12fa486c7ad06be 0xd3c19844bf95e6 0x2bcc50a84be95b7 0xcf619e822e897f)) (q (w 0x2bc250ac17f0a05 0x1eb225fc4bf0a1e 0x2bfc1dd4ae5811a 0x8b41174af3885e) (w 0x28d43d64b0180aa 0x1d1c2d5861509f2 0x1bc43a087130e1a 0x202c29f85250dda))) (q (q (w 0x2c042c285050962 0x1bb640188070f92 0x141425888bd1015 0x1bb42ec85dd0bbe) (w 0x10cc57f8af30722 0x1bb64018807085e 0x1fd4378c0eb157d 0x1dc41cc8ae3146b)) (q (w 0x13dc40184b10ffa 0x27243004b03853a 0x185439f87410e4e 0x2c0c4058ae30a7e) (w 0x13dc4018807053a 0x16542cc86ed0ff6 0x161c25f838f081a 0x194c07388a49607)))) (q (q (q (w 0xd8c35487f70f5a 0x185451a874b06b6 0x1ff40bf83990ee2 0x194e27b84b10a06) (w 0x177c32988c51015 0x1fec27b8b030bb2 0x104420685870dda 0x165440188070b32)) (q (w 0x2afa376c4bf071e 0xcf251ac77101ce 0x13343ff433d80b2 0xe3c208840d0dda) (w 0x8b457346ed897e 0x14cc29a803503be 0xb5c0e185f50aba 0x143c2ea85dd0b0a))) (q (q (w 0xe3c20685990dda 0x59225fc7c9097e 0x1d2424a46ed81ee 0x1fec5268399157f) (w 0x1114515840d15e6 0x200c25f84b10ffa 0x2c0e2ca8a2a95cf 0x2662582c4a1085d)) (q (w 0x1dc430a873f0626 0x2c1e18987709333 0x2c143fd84f71331 0x201c29f84650ffe) (w 0x1cc435549999006 0x17a428683870dce 0x16a445985250876 0x1b9438687270de6))))) (q (q (q (q (w 0x125436686d30e82 0x1fec52683990a7e 0x10344cc87fd15e6 0x20043e387f907f6) (w 0x11142c3856b0b7a 0x2b9c4058807097e 0x1aae25f8a0b1006 0x1aac366c5951415)) (q (w 0x14fc29246ab897e 0xe3c2cc81c28da7 0x1612379c4810be2 0x10342cc800f045e) (w 0x14d24ccc38f08da 0x175a573c55d03be 0x134a584c5f10566 0x10442cc8585067a))) (q (q (w 0x143c22f838f081a 0x3dc031893e867b 0x1eb41c8817f0866 0x14cc3fa8503076e) (w 0x1034208800b06be 0x11b44cc855d15ce 0x1f2424086f3071e 0x13d425d86ab0a1e)) (q (w 0x1bce25f84b10ffa 0x34c4ccc47d08d9 0x143c25d86f30bae 0x1bce25f84b10d56) (w 0x134c02c833b045d 0x103420885990b0a 0x1bcc3ff845f071e 0x1aac28784bf0f92)))) (q (q (q (w 0x1abe35783868de7 0xd400a83f1076d 0x15a42c285330a6a 0xeda585c1bd0492) (w 0x14cc586c535006a 0x2c461d9853a961f 0x232e29988cb0a75 0x31c2eb85df1579)) (q (w 0x104420a80d101a6 0x12fc2c3838f08da 0x2af625d86ab0a1e 0x1252589c4a1097d) (w 0x1cde39b87390d9e 0xe4425f8445157a 0x2c4c25d8a590ffa 0x1bcc355850f1196))) (q (q (w 0x118c585859e957b 0x12fc3e48abd071a 0x1aac28788cb1626 0x15a455c4abd8de6) (w 0x17d402c81bf002a 0x10442eb858509a6 0x11ac1c7833d081a 0x232c55e87ff08be)) (q (w 0x143c25f87c90de6 0xbc21a433d8d56 0xcf2355c3b30a76 0xdca19ec4bf0d9a) (w 0x4a448644bf92ca 0x2bca366c32f066a 0x2ae61c786f387c6 0x14942d18a350c65)))))))) (q (q (q (q (q (q (q (w 0x135c205857f0a0a 0x1cb437783990ca6 0x201c40186150e8a 0xd7c3fb4653867a) (w 0x3dc17387ad0d9a 0x15040e98a73093e 0x141410685250a56 0xf441eb857f0b06)) (q (w 0x1bbc36086530846 0x1cb438986990da2 0x1d2c3a287470d52 0x20043e387f90c2a) (w 0x29343fa838f07f6 0x1ff455c87fb0732 0x200c19e88070962 0x285e1f38a168da3))) (q (q (w 0xe3c3688abd8ffe 0x140c0ce87528da3 0x14145494b0b887a 0xa7436085dd0846) (w 0x1fdc3a38a510e26 0xd6c32986150f5a 0x20043e387f906c6 0x293436882df071e)) (q (w 0x1ff455c87fb0732 0x2af440188070962 0x1ac41c34653871e 0x1b065838ad48d63) (w 0x1b02368c4f90c29 0x15fc21785050722 0x22e430046c187c6 0x17523a3c3090da2)))) (q (q (q (w 0x22cc29285df0a0a 0x1d0439687270dde 0x22e629f873f0e8a 0x17542ee82d70be9) (w 0x202c45c861494a3 0x19a245cc803100e 0xc540ea83871232 0x22cc30085270bd2)) (q (w 0x1d0439687270dde 0x1d1c368873f0e8a 0x20043e387f90f5a 0x2944282880b0a7e) (w 0x19a64618600862b 0x4143fa86d18612 0xe541ce84a9062a 0x14fc27b88b90722))) (q (q (w 0x2af440188071016 0xcf436087fb0ee2 0x194c405838f07f6 0x1fec1cc8a98862b) (w 0x202c29f84f51572 0x29442828803100e 0x2af418a87fd0ca6 0x63c1b94315871e)) (q (w 0x18b41ba439d8626 0x2c042f885d88ca7 0x16dc2b082430386 0x160c2198aff0b66) (w 0x7cc2a946c187c6 0x8ba0f9c5250a56 0x160419b83eb0486 0xe6456885dd0afe))))) (q (q (q (q (w 0x16dc29e84b10ffa 0x1b043fd84f70b66 0xe3c401833d0f92 0xc5419e8a21062a) (w 0x8bc12185b68d83 0x1f2450f833b00b2 0x1b043ff83e70b06 0xc5619e838f062a)) (q (w 0x1fda360c35b0fe9 0xa7410683370d9a 0x1b7637286dc8d9b 0x1bbe18a838d1455) (w 0x185239fcaef0fed 0x14f4292474195d2 0x1d1e07b82ea8e8b 0xc5245ccacb1005))) (q (q (w 0x12ac18a4919890e 0x1fd41ad8ae09527 0x1ffc54cc77115f2 0x1ff42ec829d1192) (w 0x202c48c84851526 0x202a55ec3150dde 0x28845674a999532 0x1ff455e87fb0732)) (q (w 0x1bbc405833d1526 0x24642ea85051006 0x46c08f873e8ddf 0x1d063a083308e7f) (w 0x160c02ac0550865 0xd8c0e082be9527 0x1640678147045e 0x13ac2c184d5066e)))) (q (q (q (w 0x293255ec8c907da 0x63c4cf4acb8956 0x2af42558a5895a3 0x24642ec86ef1596) (w 0xc5618a833d0f92 0x16042bf805d07e9 0x185453d84c28ddf 0x246624285028f93)) (q (w 0x2c3a53dc06f14e9 0x294455ec4b10c0a 0x1754578838f07c6 0xcf418a850f0afe) (w 0x2b2e2aa85b2862b 0x185256ac06f12f1 0xc4c4974905920a 0x2ba6037816695c3))) (q (q (w 0x59a578c30306ed 0x1b324a9c06f12a6 0x18543a586a90d32 0x1a6619e85d30b02) (w 0x1442366ca0b0629 0x6b41614511835e 0x7a60d481e88587 0xb0228ac1af0a29)) (q (w 0x6ac11742c1835a 0x8c60d58230845f 0xafa0f5c1a903d5 0x6b416a42bf835a) (w 0x27f604889fc85ab 0x153a10fc1a3043d 0xdf41ef454f8a32 0xf761be83dc87bf)))))) (q (q (q (q (q (w 0x1542110c1a30441 0x14642a945518a32 0x17b628e85ec8aa7 0xaba158c1a50561) (w 0x69415642af834a 0x7560d081d4855b 0x115a2c9c51b0b25 0xdfc229445786fe)) (q (w 0x11561bf845488a7 0x76210ec1a30439 0x6840eb41d98342 0xe861bd83a083af) (w 0x1422285c1a70a15 0x69c2864509834e 0x229627c88a48a1b 0xc5a475c1a511d5))) (q (q (w 0xdf455643178fe2 0x25fe0d7897e955b 0x29fa4d3c1a3134d 0xdfc5394a7f86fa) (w 0x254e27f895294e7 0x24fa580c38912b1 0x340f0493f913e 0x188e311800683c3)) (q (w 0x1a312c625000d 0x1874003461b8c36 0x1e30f80068c3b 0x6d230fc6570369) (w 0x196c0da46578cb2 0x196e32e81b48cb3 0xe1a0dac65f0369 0x1d2c30a43878d5a)))) (q (q (q (w 0x191e39c86468c2b 0x18e231fc72d0c7d 0x1b9432046398e26 0x190e35486428c83) (w 0x198a32ec7310dcd 0x1cc4335465f8e62 0x186e399861a8cc7 0xe1a32bc7330cad)) (q (w 0x1c9430e43878e66 0x196639286588c3b 0x1aea335c7250d5d 0x1c2c00346a98e16) (w 0x196e385865a800f 0x1b2232ac6e30ca9 0x1b8c31146ad8dc6 0x1abe37186b08c47))) (q (q (w 0x1892338c69b0ce1 0x6a400a46258d36 0x6ee0dd80148353 0x520d7c1af0029) (w 0x6b400a41ab8356 0x6e60dc8014835b 0x5234dc7ab0029 0x1fbc00a46b18fc6)) (q (w 0x1b263f580148d77 0x52371c7f30029 0x340e140158fce 0x4600881c2801b) (w 0x142a009c0130385 0xe0428441c38702 0x142e1c0850c8a13 0x14220e1c5170385))))) (q (q (q (q (w 0x145c28545098a2e 0x143627e86ec8a17 0x2b7a372c05912fd 0x111455f46e789fa) (w 0x2ae43fd8399062a 0xe344018a590ffa 0x1a6418a46ed8d9a 0xc2417b87f48d33)) (q (w 0x149c30081c505f2 0x14fc51088068e17 0x247c37f88a70e16 0x12c4251880b0ee2) (w 0xcf42eb85051006 0x202a34cc699062a 0x177c2588a211172 0x10ca34cc699067a))) (q (q (w 0x1fec3d683e313fa 0x11a434c84f709f2 0x1ffc37686cd062a 0x127c0af842a8d33) (w 0x253c49d8903098e 0x1bb6561891f152a 0xcec1178247082d 0x160c27384d300b2)) (q (w 0x1b3419e869907ce 0x1a660f382be882f 0xed4117853b0382 0x34c0d6833708da) (w 0x272413b88aa8d9b 0x232c29e81e70b6e 0x12840d585330a76 0x2af440584b908d2)))) (q (q (q (w 0x5fc36685d70bbe 0xf8c1c6805d0a06 0x1f6c50583e70816 0xcf4287857f062a) (w 0xed42364417882e 0x16e2366c0d3035a 0x167412581bd0ace 0x2b6a389ca210e17)) (q (w 0x14442ea4725823e 0xe3c243872d882e 0x6b2398c38f08fa 0x29c2399c011001a) (w 0x6643b887ad0252 0x13c4281473982fe 0x244c392878f0e97 0x39457747ab9586))) (q (q (w 0x1fea3f1c30915ee 0x1ffc1c684f712b2 0xae43f187f48fcf 0x1eac3fb47e3853a) (w 0x12843b887e70fc6 0x34c236829d0ffe 0x66425f47ab871a 0x272457b80e50f5a)) (q (w 0x1854353817f0fea 0xf5421887fa897f 0x59c263806307a2 0xd1c1b947e38252) (w 0x6643c783130fd7 0xae43fb87e30f5a 0x18bc36e86a7097e 0x5fc14e88d90c2a))))))) (q (q (q (q (q (q (w 0x1eb44fe8434897f 0x13dc27c87fb0fdf 0x1eac2508771097e 0x14442eb80d308da) (w 0x1cc41c68417100a 0x202c39684450ffe 0x13c439c8502897f 0x18bc48987250f1e)) (q (w 0x175a3d5c8d91586 0x12c43f9c46d01a6 0xe3428884bf0e5a 0x16da25fc4170e62) (w 0xe34528472d8822 0x105c39885111157 0x282e2888a5092ff 0x2b6e2a285471235))) (q (q (w 0x6d41ed858d0ae1 0x148c1cb86af14e6 0x111c0f882fd03a6 0x126457b82ef093a) (w 0x1a3415c87f501d6 0x18543fb89f115ba 0x1dc43d58ac311b2 0xa7425887fd14b2)) (q (w 0x1f1c3fc88010bba 0x1cc41fd88030a22 0x25fc20b88050ffe 0x13c457d861085fb) (w 0x22d434e47ab89ae 0x1c4638885ac92ff 0x230a56fc32b0ae9 0x27243d685ff09f2)))) (q (q (q (w 0x177c405835b06be 0x1f9a461c7ff097e 0x1cd445a8a590942 0x1eb23d5c5010f56) (w 0x272425087e306c6 0x253c31785ff0972 0x22d456188d90e4e 0x1f8e0bf880b088a)) (q (w 0x1fec23484a10fdd 0x1f8c27b8a5909f2 0x230c3fb87ab0a06 0x20143ff8731071a) (w 0x12fc17e85df082e 0x1eb41b187f4897f 0x2b7424c80e701d6 0x29643d5c77111b2))) (q (q (w 0x111425f84b10ffa 0x188c34142fd85fa 0x1f8e1a48330897f 0x29c43d681410fee) (w 0x2b0c46c89130c5e 0x12c43fe8a4d0ee2 0xf84281817f14a2 0x17742668113053a)) (q (w 0x139c1c68511143e 0x17fc4a184988fcf 0x230e1f08af28fdf 0x1eb41f089fd0861) (w 0xe441cc80e70ff6 0x250e3a484950932 0x1dc44a188c31499 0x1114232846b0ffa))))) (q (q (q (q (w 0xbf420b88030fce 0x11fc53342fd8e62 0x175c24085dc8e63 0x1f9e0b387ac8903) (w 0x10bc4a1c05707f1 0x2b8c3fa4a67886a 0x1ff43b8880b15f2 0x176414e84ab1456)) (q (w 0x10641fb87ff090e 0x2b8e20b838f090a 0x16cc2dc824b0b39 0x28ac54c87fc95df) (w 0x176414e838f0956 0x2a343818a949533 0x1d4a57dc805100e 0x18c04587ad14ea))) (q (q (w 0x44c281843502e2 0x33c0d683b30fee 0x1ffc268895d0672 0x12142ec829d1532) (w 0xbf457187fb071e 0xe3c23e838f090e 0x2a660b884d094eb 0x2b8e22f845b14b1)) (q (w 0x1e3c3fb89c915a1 0xd7c1b1829d0226 0x202c2ec84d10262 0x121c52c889f0ee2) (w 0x29d457184ab1456 0x189a4e4c38f090a 0x25941ba4a7586a6 0x245c2624ad19122)))) (q (q (q (w 0xd3c26e811f0c26 0xe6c1c989a295c7 0x194e1a486529627 0x184a58ac4dd1541) (w 0x243c39a8b1786aa 0x137436b8aa09633 0x278236bc78f12ca 0x1d4c4488313087a)) (q (w 0x27860bf819d0ee2 0x1cf43538b07150d 0x1e3c4b284dd0c26 0x25fc1bb4b1b9016) (w 0x1dc44488313163b 0x5fc4058b1b033a 0x2c7e066846c9637 0x2722590c5051519))) (q (q (w 0x14142ee4b239486 0x2c9e0ce8502964b 0x1b5c3d64b2989e2 0x53457187f706be) (w 0x29741b846d787aa 0x22442d687150d4e 0x1bc3d6890d06c6 0x2ca43a98905084e)) (q (w 0x1b5c3c784f11616 0x201c2c489c907aa 0x59a36bc417100a 0xd3c0c286130c92) (w 0x1b9c3fa835b0fee 0x241626e873f0c66 0x23f4486c35b15b1 0x1dc437380e70fea)))))) (q (q (q (q (q (w 0x5fc0cc828d0f5a 0x13c459485030ea6 0x18c1c889050f1e 0x2474219842f0ffa) (w 0x1cfc58c84c48dcf 0x297458e490589ba 0x1ce41a488a294bb 0x1ff452e835b0fee)) (q (w 0x2ca44488b1b0962 0x140c0bf89050f1e 0x1fec37383d10816 0x16244e482fd0dae) (w 0x1b5e20b8805100e 0xf441ea891d0ff5 0xddc45486008dcf 0x16cc13b853d0e73))) (q (q (w 0x228c4524ad98b6e 0x29741ad87f70692 0x2972451c77101ce 0x5fc45187ad06c6) (w 0x16e454482770a06 0x105c3fe8b230aaa 0x2b543a948a385fa 0x24743c787fb1652)) (q (w 0x2b642c3840d120a 0x62418986e701ca 0x115431286ca920b 0x6c06f821b09b2) (w 0x59c19984c5098e 0x2264348890f02ca 0x4a41a483730d3a 0x24143fa835b0fee)))) (q (q (q (w 0x16f43e387f90312 0x1b9e18986e7091a 0x1c9c4778a9d155d 0x12c440583130d3a) (w 0xd7c3fb88b50ee2 0x202c3b886e70f5a 0x105c40288a30962 0x1b5e4e486d705fa)) (q (w 0xa74373c4450bb1 0x14f40e285389147 0x84c48d49058722 0x201c2c48742955f) (w 0x15545444743900a 0x1c462c4871095ab 0x2bea585ca011141 0x202c528850515b2))) (q (q (w 0xc4c1e8840d02fe 0x2c8c2328771099a 0x139c1c684170a06 0x202c4e486d70ffe) (w 0x15cc02683dc9633 0xd2409d87f69637 0x2c8e54383730f1e 0x6243c781310f59)) (q (w 0x2cae1898b23031e 0x66c0cc89651615 0x11142684b0b82fe 0x39c53884990226) (w 0x18bc56e8b0b0f5a 0x246a596c17f11b2 0x184c307821308f2 0x1fdc1c983490666))))) (q (q (q (q (w 0xc3c1ad842f0ff6 0x125c59183910616 0x244c4a6893b0d3a 0x29c4325864d1132) (w 0x1f1c3fc880101ce 0x133426984450226 0x139c5968502892f 0x1eb424b8a5c9647)) (q (w 0x161c20684d302e2 0x15542dc85b304ee 0x140c0bf87711646 0x125e40284e707f6) (w 0x1ff252ec8db14e1 0x1ffc58c84b1092e 0x272417e84170dae 0x125e23484a8882f))) (q (q (w 0xebc21a89fd01fe 0x13dc27c87fb0f5a 0x27f236bc7ff14b2 0xf8421984cd08d6) (w 0x12a258cc89f149a 0x19440818b23876a 0xfa41f0895b027a 0x2c642328a1f099a)) (q (w 0x272420b86d709ce 0x2b1430842fd85fa 0x130a328c965082f 0x1cfc26146d7922e) (w 0x245e58383728e7f 0x2a2a3f7c0eb0fdd 0xdca4e4c58907aa 0x161c2db4a8b92fe)))) (q (q (q (w 0x47c36b86109633 0x1a9c1bc46d7869e 0xeec21a43798e7a 0x2cb61fc80570012) (w 0x184439285c30985 0x2cc644d8372965f 0x167a583cb0706ed 0x2cd62c28b338492)) (q (w 0xa9c49b4b378afe 0x1dc41898a78926f 0x202c17e88091673 0x1fbe18487ee9677) (w 0x2cf60738187156d 0x1fbc497890d0fe9 0x24363b883130bc2 0x153e32b86f70a9d))) (q (q (w 0x2a3259fc3ed09a5 0x178428388b31306 0x2d0603188e09307 0x2cf2595c97f1655) (w 0x2cac2684b3d80de 0x2d0e0c38a709657 0x24ba5a2cb2b0ee1 0xc4c1a38b478bc2)) (q (w 0x2024405850302fe 0x4c43fb878f05fa 0x227c26887710282 0x2cec255847d14b2) (w 0x245a5a4ca19071e 0x22d434e89178692 0x137436b4b4b82fe 0x16442c7891a8daf))))))))) (q (q (q (q (q (q (q (q (w 0x2d3628a88ca9237 0x2d3e1898349125d 0xe3a570c35515c1 0x13425a4cb49096a) (w 0xfb459b4b518226 0x137408f8b2e96a7 0x46c26e84c2965f 0x5fc4488b0696ab)) (q (w 0x1d4c59e87709123 0x6744484b07833a 0x2cf601884a89123 0x229c2fd853d0b65) (w 0x1b6e1e884c10db6 0x5f253ec3d514f9 0x17325abc11300c6 0x11142604b598a0a))) (q (q (w 0x2d762c4860c96b7 0x14ca383c7070b25 0x14f44fd4b5f8aae 0x2d8e1e385b296c3) (w 0x15fa5b2c50f14a1 0xc440da4b678a1e 0x2dae1f984d296d3 0x14ca5b6c2e30559)) (q (w 0x15fa5b7c5c70a0a 0x2c8a5b8c59507ce 0xffc2b84b73820e 0x189c37d4b75880e) (w 0x2d941c5831496ef 0x2d762f08b5c862b 0xcf412483890b3d 0x2de62878b670b0a)))) (q (q (q (w 0x2dee26980590b09 0xf1c29a4b7d87e6 0x102c3774b7f8a76 0xdda5c0c50f16ce) (w 0x3442374b838d3a 0xf9c50b8b8589a6 0x202a5c3c38d09ce 0xd3c20b4b45968a)) (q (w 0x178426b84e90f1e 0x5fc48644179016 0x11143fe880b0a06 0x202420b890d968a) (w 0x66458387ac882f 0x1ff43ff844d0a06 0x11342f086d70f1e 0x1b5e40587fd0ffe))) (q (q (w 0x172c26183290c21 0x2b0c38d894f129a 0x113436b84d7123e 0x17843fe84170ffe) (w 0x140a20bc80b1012 0x2bba36bc80b1696 0x105c3fb4b078796 0x202c0bf8916882f)) (q (w 0x17640898934922f 0xc444774b4589a2 0xf2c2d94b4b8516 0x2b0c4a686130b0e) (w 0x1e3c26b82fd069e 0x1fdc20b86d709d2 0x200c1cc8ace9713 0x17a45a5891a959f))))) (q (q (q (q (w 0x253430986110bd6 0x201c30a8ac30d4e 0x13a43c7834f1712 0x1fe440086d709ae) (w 0xef43fb880b0f8e 0x228236bc41705fa 0x25ec13b8b898692 0x2e2e17e850302fe)) (q (w 0x155c5c6c3c5115d 0x161c3194b8f85fa 0x12743b885b301ce 0xe6448f893b0796) (w 0x2e2c26b8b8f1006 0x105c17e87f70ffa 0xbf41c48b068c67 0x18ce31984171717))) (q (q (w 0x2de418a83d116b5 0x8cc0f78626862b 0x161c2cf88f50b56 0x142c29486eb0dde) (w 0x2b3c1cc853f0a0a 0x20042b583151006 0x1ff440584190f8e 0xbf41c485bd0fee)) (q (w 0x1bfc36b87ff082e 0x2b0c4a6894f123e 0x18cc4038a9512fa 0x162456f84c4882f) (w 0x105c402874307aa 0x253c36b87ff0fee 0x18cc4038ac313e2 0xfd4007846c882f)))) (q (q (q (w 0x1b5e26b85028c67 0x18543538917082e 0x161c2dd44178fee 0x23d648688088e87) (w 0x1942486c9650c21 0x178447a84d709d2 0x1b02328c80b1012 0x1ffc22687710fde)) (q (w 0x20242f087fd0ca2 0x1bc2328c4171016 0xe6424a46c18732 0x1dc436088028de3) (w 0xd6c3fa87fd171e 0x25e220bc651082e 0x105c5c546c181ce 0x111459544178ca2))) (q (q (w 0xf2c45c877116de 0x178448f871b078a 0x135c274890c91eb 0x1784561894d11ea) (w 0x1e3c30589e0921b 0xc4c53b8a8706e6 0x5fc30a86a71016 0x105c40385030ee2)) (q (w 0x1e3c4b2839c922f 0x1854353880b0ee2 0x278648b84e9073b 0x1d4c3c7819115a1) (w 0x2bec32e81c2959f 0x20141a983d50c3e 0x200c48d83150c26 0x14fc2a685eb0bd2)))))) (q (q (q (q (q (w 0x1dc4189860114ee 0x202c3e387f91002 0x25344a7891f114e 0xef42de88071586) (w 0x245c26b841705fa 0xc564f087ff0ca2 0x246c188828b06e1 0x184c30885eb0bd2)) (q (w 0xc542578b3a882f 0xe242ab8aee862b 0x1f1e1e884d28ca3 0x1cfa400c5090b8d) (w 0x834197473f929e 0x13b4275838e922f 0x16142088b3289db 0x19b410f49e18afe))) (q (q (w 0x25dc0f44ad18cb2 0x14cc29a8363006a 0xd40f44adf8aaa 0xe3a57dc5350a66) (w 0x3bc24f4b2b87ce 0x16542bf4b3388a2 0x2d6e2af838e9677 0x12b625984ad071d)) (q (w 0x16142cc8059045d 0x156c2994b6f8afe 0x14cc1e28b0e96f3 0x11145a8850c9717) (w 0x2e3e2ca85b296a3 0xdca5c2cb850999 0x4d42684b918692 0x2e561a483749727)))) (q (q (q (w 0x87630f86630439 0x2e5e48f871b0b8d 0x1d125ccc06f12e1 0x200c2dd83990a0e) (w 0x2c2c4b08adf04ee 0x247c37f81990f1e 0xc54281817f100a 0x44c2228a1e8e8b)) (q (w 0x1eb407381650932 0x1034281817f0e8a 0x1dc427384b5170a 0x236456e862f0a2a) (w 0x1ff43ff8a2b170e 0x1d1640483150962 0x2d2256fc53d0a51 0x16ba585c38b071a))) (q (q (w 0x14142c046538ca6 0x1bc622686f09737 0x12c43fe844d0f55 0x1d163a28809062a) (w 0x1772378c7490de1 0x3940b247ab88d6 0x104420684cc973b 0x2e8645f8524973f)) (q (w 0xbf23f9c7f30ba9 0xc5618a8745096e 0x1d16285865d0c3d 0x2cba57ec3d115f9) (w 0x2bf42604b2f869e 0x2e8e4a0890f092a 0x2d4c4f0838d1709 0x232423e8b84974b))))) (q (q (q (q (w 0x2ea62ca838e974f 0x2bca5d5c3af0a65 0x23225d6c42f078a 0x27f43f34baf88fa) (w 0xf845c247e780c6 0x2ec61f1838e93fb 0x19f25d9c249045d 0x27f2147c28f0cae)) (q (w 0xfb45d2467d871a 0x2ed627684d2974b 0x2ede2f382a10b91 0xfc45dcc0550b09) (w 0x2ebe2428bae9777 0x2cea5dec3a5085d 0x17843084b3b87c6 0x2f061c386b4977f))) (q (q (w 0x2f0e143828b0c4d 0x151e2a381cb0a4d 0x5a25e2c5c305d5 0xb1c4754bc781ee) (w 0x2f2e1e884329793 0x14925e6c463071d 0xbc0f44bcf8722 0x1abc39085ec97a3)) (q (w 0x28662058a188e43 0x10ca5e9c53d0a71 0x2c6c5464bd580c6 0x2f5e2f785d49637) (w 0x50c26a4bd988b6 0xf8c2194bdb88d6 0x2f7e20685b297bb 0x10ba5f0c555123a)))) (q (q (q (w 0x157c5774be387c6 0xe243794be5871e 0x2f9e28887f28de7 0xebc48e89430869) (w 0x2fa607b88a49287 0x2fae1c483a314cd 0x2bba385c40d0e15 0x1c2c5104bdf97be)) (q (w 0x2fb62ef85d88e17 0xab2519c40b1465 0xa9c4f44bef8d02 0x2fce10d857697e3) (w 0x2e4a5fac1e71621 0xecc29c4b9388d6 0x11f42384bf783ce 0x14cc1e588ca97f3))) (q (q (w 0x2de61d28b7897f7 0x1eb25fec2f706cd 0x44c3f38167027a 0x7f40f447e780c6) (w 0x157418d860897ff 0x1f9e46d87e69803 0x12621d3c3a70869 0x4b40be4c03889a)) (q (w 0x301e2268494980b 0x30263fe86c10f59 0x3022605c5e11171 0x18c04687ad0312) (w 0x288c1e28771086a 0xc543fd8b291692 0xebc56c88b8981b 0x202c25c83130bc2))))))) (q (q (q (q (q (q (w 0x103417e88090ee2 0x10cc21a83c51692 0x303e18a87fb1616 0x303c2588a350ff9) (w 0xc543fd84350722 0x39c2268ab6946b 0x12c459c880a956f 0x1ff259ccab70ffa)) (q (w 0x202417e84af0d82 0x28d40318b390d83 0x24fa59cc7710ffe 0x1ff421780e70722) (w 0x1eb451584b107c2 0xf844bd8b48927f 0xddc269880704ee 0x1fdc353813b1122))) (q (q (w 0x2d1c2ff83490e5e 0x24fc40583130bc2 0x140c3b8819902fe 0x2ce451a80630d82) (w 0x5fc0cc87ad0ee2 0x1b0618a87fb0a06 0x1fde2f0844d0fdd 0x201c448c8b5132d)) (q (w 0x11145d149979016 0xddc2fa869d0bb6 0xa6c53781bf053a 0x16e42cb857904ee) (w 0x22bc40189970b66 0x3ac18487f71012 0x303460483630fea 0x202c1e587ff09ae)))) (q (q (q (w 0x28ac51187fd0ee2 0x10d403184e914ce 0x13c45a483c5085e 0xc543fd8b0b0d82) (w 0x30343a987710326 0x13044a8849e8bb7 0xe443a48c068d83 0xf8c28a4749886a)) (q (w 0x1d4e1c488cb085e 0xebc4058a211815 0x1fde18a87fb0962 0x1134603873f0d9d) (w 0x10441c887f70ffa 0x140c27983891602 0x137418a87fb1616 0x1b3e2ed878f0ffe))) (q (q (w 0x1fec45c83af0ea5 0x2a9a39fc80b062a 0x11140548aa902e6 0x145436d85b70a76) (w 0x10bc1f1840d0e16 0x161c5634173886a 0x178439f81730fee 0x12c42578a231016)) (q (w 0x13742de83150ff6 0x1b3c2ed878f0ffe 0x1d2459c8ae482e7 0x9dc2c385b71402) (w 0x1cd44b283750c26 0x1ff42268ba30d3a 0x137418a87fb02e6 0x5fc2ed878f0ffe))))) (q (q (q (q (w 0x244419941738d9e 0x12843f384ce8d9f 0x140c217843302fe 0x1fec51184e707c2) (w 0x243440546db862a 0x5cc2738b491456 0x1a9c0cd8ace8e7f 0x10cc0318615127e)) (q (w 0x1fec51583e10ee2 0x5fc40385db062a 0x2c2c1c484b88e93 0x1d4c47a8b488ea7) (w 0x1cfc28187491016 0x2bba39fc1730db6 0x2d241e583c514d6 0x1d4e27389fc8e93))) (q (q (w 0x2c2c36d873f0e92 0x5cc2de83150ff6 0x176c25b839c82e7 0x5ce0b9880905fa) (w 0x28ac25884e71709 0xe761e28a66862b 0xcca2edc0e51509 0x1a3417646db8c62)) (q (w 0xe3c20885b28e7f 0x1e3e23e83f68e93 0x130a30cc6190c21 0x143c46547e7823e) (w 0x17d40e0859e8fef 0x187c33182208ff7 0x22e618988209007 0x23ba47ac50f0b09)))) (q (q (q (w 0xd3c309490d92fe 0x25461d88434927f 0x265e2a5854d1235 0x27f609081250c49) (w 0x28d6186835106e5 0xd441b982cf0c21 0x9e413d861e94df 0xd2447d8b94950b)) (q (w 0x48c093862291f7 0x13c4277838e959f 0xd0c185837295cb 0x9e413d81b49617) (w 0x4c00887cc9673 0x13c41aa87909693 0xbc1348bfe9747 0x2ffe13585b684d3))) (q (q (w 0x17525a4c00d1691 0x1eba603c48708fa 0x39c3b94c0986ca 0x30362878c069817) (w 0x10ca607c2650b6d 0x304e2c28c1184e2 0x30563098a2f06e9 0x305e26980d10999)) (q (w 0x2d1a60ccb8f1455 0x30761898c1b8692 0x2c7a04cc0990869 0x121c25c4b1f88fa) (w 0x2bc1018a8e983f 0x14fc39c4c218156 0x14a2611c2810e73 0x9a45dc6011176)))))) (q (q (q (q (q (w 0x9e059820b079e 0x2cd2059c1ff03d5 0xe3a0f5cb670a1e 0x30345c58b358796) (w 0x17c42eb4c258a1e 0x3c0864c27856a 0x30a608f8986821b 0xfa615c3a5071d)) (q (w 0xd3c3c54207840e 0x261c4e98a04985b 0x22c21a4987869e 0x71412f49d38762) (w 0x30c61aa878a985f 0x1722619cb070e15 0x71445b4c35854e 0x22de299853b0a7a))) (q (q (w 0x27a261bc2530ae5 0x24c24f4c3470606 0x24cc1bb49318606 0x30ee06581ac9873) (w 0x17742ea82d7057d 0x30fe2c6860e987b 0xd1c181893306e5 0x310623285dc9267)) (q (w 0x11942ea82d70bb9 0x311611b89a49887 0x119462182bf0bb9 0x28a650f8a28988f) (w 0x7a2624c3031871 0x7a6299853b03fe 0x24ca349c6930665 0x6441ba4933831e)))) (q (q (q (w 0x11f45124c4b868e 0x313e0c988ac989b 0x2612628c28111dd 0x2a3c21a4c53812a) (w 0x16e404680b10416 0x29b65368a288163 0x2ecc2bf4c5588ce 0x26fc2ba4bb38b0a)) (q (w 0x315e1e58538937f 0x26ea62cc3af0a75 0x26dc4094c5b842e 0x317e1d781e898bb) (w 0x2bb2630c3ed0b09 0x2bb661484dd069e 0x7260e881c91349 0x1d5a631c5070b8d))) (q (q (w 0x161c2c14c658506 0x198c30f4c6787a2 0xdec5e083a098d3 0x172e38c85ca9783) (w 0xba2635c67b04b5 0xa045784c6d854e 0x31be1d7843495e3 0x2692638c4a10869)) (q (w 0x1f42639c3810a2e 0x24b41744c758692 0x94c1974c778d3a 0xbc018853a98f3) (w 0x31ee2f085fc8063 0x31f625483a91451 0x173263fc42d1765 0x9fc5ca4c818e32))))) (q (q (q (q (w 0x201c62d88849907 0x432403c8310eca 0xa9c248410d8012 0x266e4cd860e8923) (w 0x10d2237c47f08dd 0x14d2642caef078e 0xd2c1974c878aaa 0x3ac624434b853e)) (q (w 0x1d7c52d827f1893 0x13d4485817f0336 0x322e0c98c489913 0x28b2646c4f50efa) (w 0x140c594843509de 0x296c624818f0f36 0x242c646875f011a 0x312664484f5148e))) (q (q (w 0xa043af80b114c5 0x242c624827704fe 0x2c664484f5148e 0xe94624ca190a05) (w 0x21aa644c433086a 0x26ec494820d0b06 0x18c1af8a53069e 0x291c046875f0506)) (q (w 0x2b2c646ca631216 0x1e6c52d84b9031a 0xe3c21684f10822 0x3224046875f12b2) (w 0x291c05881cf14ae 0x121426b84f51216 0xe9462b49598a06 0x295c0e2895918af)))) (q (q (q (w 0x256652380b1039e 0x19c2c586a907b9 0x26e42b985770d8e 0x21ac24d89a708ae) (w 0x14d428783910a0a 0x17a429e886f0a72 0x17fc3008b470bd6 0x250427a883b10ce)) (q (w 0x1a84453869d1302 0x246a22bc27f06ee 0x444531847b0076 0xb2c3048555021e) (w 0x20ec3ee88670bbe 0xe1c362844288f7 0xec03380a71236 0x43c0888039029e))) (q (q (w 0x219c49184e109be 0xee27a883b0fba 0xa7c053c35f14a5 0xec308414f9216) (w 0x298a01dc4f508f6 0x182429e85550b56 0x53c01d860f0bbe 0x248c1aa845710e2)) (q (w 0x2534075893109ea 0x25f4350863f0d3e 0xc0c1bb86a30c72 0xa94053403b84fe) (w 0x9fc07589310076 0x66c3cd875f14b6 0x295c4ac817f0332 0x7140e781cd038e)))))))) (q (q (q (q (q (q (q (w 0xee27a890b0162 0xec053c3631029 0x21ba01dc4f51216 0x25ec5d440b18bc2) (w 0xea1c3c5b7029f 0x110e4858363063e 0x2eb4565818f1919 0x102c208879b0866)) (q (w 0x291c5158a5b09e2 0x13d4221850309ae 0x115e15389e88887 0x16f428a83e3146d) (w 0x97c0e285351456 0x5fc1bb869d1162 0x66c3af827f05f2 0x291c221890b09ea))) (q (q (w 0x205223dc03b0c0e 0xe452980eb06b6 0x143c4358219042e 0x219c29a847b10de) (w 0x6643cd883b0fba 0x181c350863f14b6 0x71412e8a2b07f6 0xddc34e88b104be)) (q (w 0x9fc01d82f902fe 0x110c27a819b0ebe 0x73c053447b9216 0x22c412f847b14ae) (w 0x1d7c13f83770d3a 0xec17c817f0336 0x11ee27a84431216 0x19c01c80eb014d)))) (q (q (q (w 0x20ec3ee886708f6 0x18fc52d81990f36 0x1d7c13f83770d42 0xec17c817f0336) (w 0x28ac1fd84431216 0xd8c18f406789ea 0xee485803b00ce 0x1ce2033c3c50775)) (q (w 0xd9452c40a78626 0x172218fc90b0076 0x157c2d943bb8a0e 0xb5459a86088887) (w 0x8042dc859e88f7 0xf2c304831d037a 0xcdc6138581071e 0x175c2ea80d308f6))) (q (q (w 0x10342c24201980e 0x29ec3e0431d8b02 0x11ee42987651062 0x126e21e828d0ca5) (w 0x1d443ae8a5d0e99 0xa3447d449b8936 0x126e495849b0eb6 0x1d5c3d8843d12a5)) (q (w 0x5fc23d849b104a 0x134c05685030226 0xed43668a8f1256 0x7941b2853b0722) (w 0x6ac1178aff0062 0x7040df820d053a 0x11ee0698337057e 0x2eec0f484a1076d))))) (q (q (q (q (w 0x11ea24dc0090456 0xafc0e0822f04ca 0x159424d80d3066e 0x104420684150b2a) (w 0xcdc15f81bf0712 0x11ee29e80d3063a 0x9b42db853b0ac9 0x1fcc11784a104ca)) (q (w 0x11ec2bf83e707d6 0xb540df81c10c12 0xe2418e8337057e 0x175c2ea80d30402) (w 0x1fc3a84201980e 0x1b43ad42d580e2 0x5ca16ac2d50f6a 0x1fc4bc43eb92b6))) (q (q (w 0x159607b849888f7 0x5ca2c5c3e7141d 0x4643cb463993f2 0x1e8a329c8250f6a) (w 0x1aa641887c10232 0x16aa362c5970b01 0xe343f946c78502 0x27842bf84d30b3e)) (q (w 0x185239cc05d00b2 0x24c61a4892393ea 0x254e008800d0d75 0x4c008800d0fa1) (w 0x132c23f847092b3 0x34008869a8997 0xde450249e98026 0xde61aa819109ba)))) (q (q (q (w 0x14ea4cdc99b0bf9 0x143c29a49f58a1e 0x283e23f846c93f3 0x70a2b3c3cb0acd) (w 0x2822529c6270dd6 0xf341034a5788d2 0xf3622e838e840f 0x1d9a22ec5e110a9)) (q (w 0x141c40c4a598bc2 0xf5c1e98a7294bb 0x1b9e2ef86e687a7 0x298e1c4838b09e5) (w 0x16243df4a738a06 0x2a3e63b837094f7 0x1b1259ac24913d1 0x14fc2d54c778446))) (q (q (w 0x14d2646c2811913 0x27a22b1c56312ee 0x2db24bbc2970532 0x16d25b6c2c70176) (w 0xc0c3b64c8f8aaa 0x51a649c7af1923 0x27c42b94c9580b6 0x326610b8c979586)) (q (w 0x134264dc3d50989 0x162454b4c9d8276 0x34c2568998952f 0x26662bc840d0bae) (w 0x181c10483cb0ad1 0x7640d982ae8413 0x2fc31186670d06 0x9741978333003a)))))) (q (q (q (q (q (w 0x1a74458869104b6 0xcca0d9c21706e2 0x22c4348825d0086 0xdc40d9869d0c0f) (w 0x85c30341b3842e 0x327e10b85728c0f 0x2eca5c6c3cb1719 0x77c0ed82bf001e)) (q (w 0x17c411689e91943 0x328e28785d50bba 0x34c2e887390d35 0x126e24d869a8ba3) (w 0x126c235803b157d 0x27a40ef81db0f5a 0x11142e885d70be2 0x1edc287831d1946))) (q (q (w 0xe3c1f18b670b32 0x17442eb403b981a 0xec29a449b8baa 0xe3c59d849b0c0a) (w 0xebc1c8850f181a 0x2f3201dc3a50766 0x89c5b3869b07c6 0xe941d9803b0492)) (q (w 0xe3c231869a8077 0xec2c2831d07e2 0xee1d283b30a1e 0x328c4f4855d0a69) (w 0xc741f18b670b32 0x17542f785f1071e 0xe941d9850f0076 0x126e4a084948077)))) (q (q (q (w 0x1e2c26e87370c19 0x3443dc890b02ae 0x166622287b708d6 0x16622e8cbbb0d35) (w 0x1fcc2ef85f505b6 0x29442e8846b018e 0x2d9c2c38411082a 0x31e287838d07c6)) (q (w 0xb6e3c5834102ad 0x27a42ac8ca10a69 0x16140f58249045a 0x1e2a2ccc50f16ce) (w 0x2b8c127824d02ae 0xe3a2e8c5870b3e 0xe9401d80c7180e 0xe4428783af0766))) (q (q (w 0x1c9c4e685fc8077 0xec3da84f7116a 0x1f1428785d50bbe 0x31c63e87b8818f) (w 0x14d45bf853d076e 0x143c4f4822f03b6 0xfd2063c05d0076 0xf1c1db8c7d1156)) (q (w 0x31c0de822315f6 0xaec06780cb0f5e 0x143c00580d3056e 0x8ba063c05d0076) (w 0x294239bc1bd06c2 0x1741fa838d0d9a 0x30b2366c50f0076 0x244c089832f02ae))))) (q (q (q (q (w 0x91c1228ac315d6 0x122c15f873713d2 0x1cc422f85d50be6 0x24ac36683e7071e) (w 0x31c34d83b5075a 0x83401d850f0f62 0x31e19b829d00ba 0xcde1db800b08d9)) (q (w 0x1b361da84690d35 0x1cde1c783e7066d 0xeb4377846b0d35 0x120436687370712) (w 0x15ec02e80c70bba 0x1a6a063c03b0a1e 0x18cc39cc46b07e6 0xea41d68a510c67))) (q (q (w 0x31c18e803b0716 0x31f41db48ab8a1e 0x2afe00580cf0196 0x2c3c0de86c50ad1) (w 0x2afc34d83b503c2 0xfcc22f85d50be6 0xe3c24085810076 0x143c063831d1156)) (q (w 0x183c26e82da957f 0x122c45a87350c1a 0xedc22d85d50bbe 0x13dc004805100b6) (w 0x1cc455f87b907ea 0xc742c388ab071e 0x1ed428780c70b02 0x17cc2cc40c78076)))) (q (q (q (w 0xe34240845b0baa 0x128452842db8a1e 0x241db82db0917 0x166628780c70076) (w 0xed436682db14a1 0x294216dc0c70a1e 0xb6c606850f066e 0x7822ccc03b0b32)) (q (w 0xe3422f85d50be6 0x16a424d870c83c3 0x11140568751087a 0x1f042b48a51040a) (w 0x7841c78b71082a 0xedc29e80310056 0xe443db892b161e 0x9242c3803b0f6a))) (q (q (w 0x143c063858516ce 0x16416d402b8b32 0x16142cc802b0c52 0x2b2015c50f018e) (w 0x98412d82d504ee 0x8ac02787ad0cf2 0x31c2c2820d13b2 0xea401d892b0792)) (q (w 0x143c0158b7f038a 0x7862358a50809f 0x2eca16dc7ef0ed9 0x1fbc3d781e306b6) (w 0x177c52884450eda 0x13c34d81e10fe6 0xeb45bf87b71256 0x31c015838b0752))))))) (q (q (q (q (q (q (w 0xae01d850f0f8a 0xc745b3855d1669 0xf141c78737161e 0x17bc01d850f0d9a) (w 0x8ba027c02b0be2 0x14d401a81db045a 0xac28789e90aba 0xd415d869a818f)) (q (w 0x88c302853515f6 0xe3c18e80c7037a 0x177401585f10bde 0x13e02783c50a1e) (w 0x31e2eb82b30401 0x303439b41db8a1e 0x34c15f83611766 0x78628785d50bae))) (q (q (w 0x76c0f082b90401 0x1b34069869b075a 0x143c02785d50bae 0x1752027c02b0076) (w 0x16042c283f31332 0x143c015804f044e 0x76c2f78a2c83b7 0x2b9c4f48227063a)) (q (w 0x143c015804f0566 0x8b418e8a2c83b7 0x143c2f785f1057e 0xac027800f0012) (w 0x143c0ed820103b6 0xea431941db8056 0xec2c2831d071e 0x12042ee804f0012)))) (q (q (q (w 0x2af20f0c50f03b6 0x17401d81eb0712 0x76c2eb804f03c2 0xe3a01dc50f0056) (w 0x53c01d422d92f6 0x27a42ae853503fa 0x78402e822716ce 0x76c2eb84810be2)) (q (w 0xae287802b009e 0xee2ca8557071d 0xec2b4838903d5 0x175c24085f1009f) (w 0x2d9c0f489e90566 0x2402e822b044e 0x22bc287853b03fe 0x79434d414f8056))) (q (q (w 0x17542eb822f01a6 0x8ba0edc5f1184e 0x34c15a869b03ca 0x13a0f0c5d50bae) (w 0x27a40ed81e10be6 0x14ec0ff82490af6 0x53c01588af0a1e 0x78c1ad822e809f)) (q (w 0x19fc542825a844f 0xbb417480bb0562 0x17f4397867b0d1a 0xc943dd87a9060a) (w 0x14f42de87ad045e 0xb1410681c5115e 0x89c3d787c50bbe 0x53c0e081db03c2))))) (q (q (q (q (w 0xeb6287802b0a76 0x11a43db890b05b5 0xeb40f2869b0e72 0x294422282270f5e) (w 0x7843e285df0be6 0x143c29d81c103b6 0x13c5b3814f0056 0x76e34c869a809f)) (q (w 0x18142fa41e181a6 0x53c0f085d70902 0x7fc02789e9044a 0xac457850f0a76) (w 0x2c15d81e883c3 0x17720edc53b03b6 0x88c11281db03c2 0x7fc0a7804f13d2))) (q (q (w 0xac457850f0a76 0x78c1ae82be809f 0xa0c46a414f8382 0xfc4056875105aa) (w 0x22bc29e81db13b2 0x1614015853b038a 0x143c02785810b0e 0xc1c63441e18f5a)) (q (w 0xba4022822105fe 0x19ec346825b04be 0x1d4414185ab0e2a 0x1ebc0f48031015a) (w 0x1eb40f083250572 0x17d42eb829d029e 0x1f142b4838b079e 0x14f42b587bb0f52)))) (q (q (q (w 0x22bc29d81ff038a 0x7043e085870056 0x167c127824b0466 0x143c0278581063a) (w 0xe3c2f7820083c3 0xc7401588af0ab6 0x1742111c50f009e 0xae43d881db00b6)) (q (w 0x120c18f87b90446 0x17540a787b708be 0x17bc398848117b2 0x7040f0855b071e) (w 0xac29d88af0b3e 0x16141e8831d0b02 0xea0a7c50f009e 0xac457814f181a))) (q (q (w 0x53e287804f0b02 0xec4f482b70901 0x22bc29d81ff0d8a 0x143c02785810056) (w 0x17bc3fb41db829e 0x156c1c741e18716 0x34c2ea81e114a2 0x13c18e802b115e)) (q (w 0x34e0ed814f0a1e 0x12041c7855b0ff5 0xc740ed80d30bae 0xac457804f0b02) (w 0xfb4219402b8a1e 0x34e0478432809f 0x53e1ab81c106b1 0x76e28388c11529)))))) (q (q (q (q (w 0x1f0a0f0c9010c1d 0x3ac3b642238056 0xade1c48c84844f 0xb6e1c483f90865) (w 0x2e721abc5610b71 0x19c435e43598302 0xd6c1b187b0875b 0xf262748502876f)) (q (w 0xb72241c07f1021 0x184406a829d0bbe 0x244c4a681510662 0x204a06ac34f0c8e) (w 0x12bc50941519816 0x13ec51f881305bb 0x66c281449b8832 0xc7e246831e8b33))) (q (q (w 0x132a2e8c4a3163d 0x4c39944cb81a2 0x159627e85648c67 0x2a82338c4f51805) (w 0x13e45aa469989ee 0x1cce27f8ae88d9b 0x238a39bc4f71629 0x13f4599473989f2)) (q (w 0x22ae27e8bc68ff7 0x2c02460c1a718e5 0x147439048d5871a 0x1bc627b86f08e43) (w 0x230a22bc18f08ad 0x146c48d48c38712 0x1b0627a86c091c7 0x2ada480c519132d)))) (q (q (q (w 0x6840e4491b89f2 0x265e28c8ada8393 0x1bb218ac4b50629 0x2405046ed89fe) (w 0x13dc53e409f813e 0xde614683788143 0x20a4ccc3471141 0x175a041c61d0c6e)) (q (w 0x2cf231bc4810bea 0x2c0a349d9805a 0x3943ba4a7d8012 0x16e255bc80d1543) (w 0xfb40694abd852a 0x22bc2878b0c957f 0x2b8e283852695b7 0x14be01a852f0165))) (w 0x142a574c3990a51 0xb018dd6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,1053922586415644778),(19,1049435480939176076),(21,1094503917570736158),(24,127008760782983),(28,381132867843024945416319464148066944294922),(29,8892398125847945208020),(39,129207314800782),(42,113813010866315),(51,126458200121478),(65,1582191371073917348503010435743750),(76,113812742463647),(79,927837191354318991),(80,481935743771099215),(83,4464621029223674675225),(88,1089990964712218714),(89,1049465169229701254),(99,9187577560622870315189),(105,113813010899089),(106,8458230325794783707760594209972250),(107,16616688732438838669006218255830958086),(108,136355885252797),(134,117659959222411),(167,12685099164),(168,963870379439546391),(185,11677712430),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(217,155186539809360768382819225098628385595426),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(228,2089335797133173826439968242941962),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912192706764806),(237,4243233078744483151910),(240,203967192465468),(244,8523413684433464967302),(245,8966198612941531087050),(249,7302553858654636807934968194465862),(256,9187577560622870315190),(259,12416319625),(260,16108036281),(270,2028384577127457100133599765872650),(271,10994736874783114616842),(272,10994736881380184383498),(273,1058472916629209118),(275,711616573571579927),(276,1062978718233223343),(278,132505379897520),(279,837765199746654346),(280,1053944578930204810),(308,100067437764751),(318,13577348635934796931113),(327,2271877479334687806636249575604240),(342,11289668611578937106450),(343,11289920813158069854226),(344,11289920815357093109778),(347,1085496166949920910),(351,837769598330101906),(352,1089971177462849682),(353,1089973376486105234),(362,927828394320977935),(364,136355885252793),(365,8634058125027780444298),(366,14832853207),(382,133604085973038),(394,136905439797450),(395,614054529363309102598229131288),(398,129207784546474),(399,14630510679),(400,1441182670238515217),(401,136351858458797),(411,65894353330339971014918343),(414,8966185102140568354862),(421,1414162722278776874),(427,136905372336297),(428,86441664338046867269173273),(444,4169446095850024706065),(451,132506923466928),(462,1053962173465329865),(464,12027664488512367419398),(467,113812943519879),(470,2711851),(475,12281397278),(477,13651113095330943262770),(484,14698152093),(486,968389932053233811),(489,2028466291749516073564784185065478),(494,12175256455500821782538),(495,12175328513094859710474),(501,113261375897646),(507,8634067138824709456076),(523,63144820470472317848695823777978089506),(526,2332742054721694262400277683683342),(539,968389382498762887),(545,136905372827849),(553,12470404365078758055954),(554,12470512451469814947858),(555,4243016879569727856662),(558,1089984367642452046),(567,1089992620221554834),(573,3468343696068628963350),(576,133605831123122),(577,7600878243190485016591),(581,9150679559528632713415),(584,36574249222369283047620663),(587,1094492920239800467),(589,995395579582996534),(598,16711868620),(607,11326598117525976858630),(613,133055739748507),(630,121510733349021),(644,194620672491619),(645,194621209395299),(646,10551929453568162258970),(648,15705358563),(649,16242229475),(650,16242262243),(663,128106460790951),(675,13208413748962376736809),(679,2271889873848535090615370251567138),(680,13282196222757367775272),(681,13282196226605859799080),(689,1085494518957547689),(690,1540278906819895327),(691,136355080093864),(709,129207314784410),(713,13429734148749316948012),(716,14765252753),(741,1878064824006098994),(744,14631461015),(749,232749654376493142173167067150),(758,13724918087124272185396),(771,124825538748690652589318155),(778,3539038),(779,14351864145614343323654),(780,544999332760748088),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,2312442300355490579888528234397714),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,1094495120404332698),(789,1657386792460615728),(790,3023169),(791,3514655),(792,3547451),(793,98968060395688),(795,1117026313418735794),(796,93698170950993854387904562),(799,3449113),(800,3514649),(801,3547417),(803,3416349),(804,3121439),(808,132506856513737),(809,7600896314770914394139),(810,3318049),(811,14499591230488700059682),(812,14647165183078376472610),(813,14794739135668052885538),(814,3187043),(815,3186983),(816,990912328437547147),(817,3186987),(820,66527433572408),(821,14647165200672710262850),(824,1540294300586926102),(825,2629935),(828,2482270),(829,3547439),(830,8929215044004330725581),(831,3186995),(834,1697955469567909910),(835,2974007),(836,1400645325454360590),(838,3547447),(839,963869287847886934),(840,3383611),(841,1364623676401860634),(844,104576031414278396255133725),(845,711649014735487006),(850,157783677075488),(851,3547457),(852,8855274911783164182555),(853,127008761307271),(854,3318099),(855,14942313105852063088706),(856,1035908187906162790),(857,15052993570294320398402),(861,1089951383434608754),(863,3383631),(864,27808651550416138681237526),(865,3514703),(866,1085496717980573866),(867,1657386792527921199),(868,1080944184179867760),(870,1558295504352436253),(871,1562782060006162458),(872,544992735825158169),(873,13208413754460270772294),(875,1310813),(876,2842911),(877,1950091627960025114),(878,3514715),(881,1116972981198831736),(882,1090000867430719627),(883,133602609111123),(886,27506272499040244306853919),(887,8707921672962785788108),(888,517970588104056911),(889,1058472370632253645),(894,1634868794391068720),(895,3449191),(897,3481963),(899,14610325769466728251436),(901,9150670556728431042760),(903,3088753),(904,508965588073840688),(905,9150670556728431050952),(907,203967528075320),(908,3416435),(909,3449203),(912,297140974714950986839901093940),(914,1414180314733232157),(917,208923651833916),(918,132505983885488),(920,133605831188693),(921,10551893412126692425745),(923,12765628834200219279389),(924,10551947470165694996494),(927,1950089428668301334),(928,423371354281492506),(929,132506721845357),(930,282282369181081190045405478946),(931,11437373169657520209951),(932,1085495068377907400),(933,13758627997),(937,8929210537655790067917),(967,8634067138824910782668),(981,1094498968963268755),(995,120960977158219),(996,423388948615282714),(998,819735405792378934),(1000,837749804301860922),(1003,927821796849270862),(1005,1094504467595583658),(1007,981864992377716826),(1009,172627285393434),(1011,104575551798932480008347677),(1013,1441184320109936669),(1015,36574286111353832382849049),(1017,9003105606939157643476),(1019,74962367014719950362837190),(1021,12618090908207934595091),(1024,111838699131638170830815314),(1025,2150183023526277184971203076702218),(1027,594281947880402488685769261070),(1096,544997684231782456),(1097,196819561537603),(1098,196819561537571),(1099,3383655),(1100,3383583),(1101,2629919),(1102,11843233051280771596310),(1103,963865988372881454),(1104,51681073430560),(1105,134156726722611),(1106,10551947470165694996502),(1107,3449209),(1108,3088705),(1109,10551929453568162258958),(1110,1441214006923886609),(1111,1094503917638443206),(1112,3383599),(1113,1693419988130340967),(1114,3383390),(1115,69823804902845401987997718),(1116,1116992766971658265),(1117,4464580496828504932390),(1118,4464634545523806453830),(1119,3481959),(1120,29922832695026112912244742),(1121,1035948325181448397),(1122,544999334170386526),(1123,1855549574715605048),(1124,1058466873409683663),(1125,9150666051479267770566),(1126,3383667),(1127,954876934080757899),(1128,3547423),(1129,11142297321521979711530),(1130,113813212414112),(1131,1441214006924009504),(1132,3506270),(1133,2351198),(1134,2482463),(1135,1080949679992578107),(1136,13892698183),(1137,279807395206457740615961870370),(1138,11142315338119512449038),(1139,747772005199160331514836926478),(1140,1094477525801844870),(1141,282280554095039643588122443794),(1142,1396182408629731366),(1143,175925820325936),(1144,2176968028668293365798),(1145,4169229903825853562918),(1146,1094503917571096746),(1147,4464621031976212037680),(1148,4464621031426389114928),(1149,265738769112760346),(1150,28411970586423007132172302),(1151,963850593868234838),(1152,299615645683329272013247643682),(1153,3481935),(1154,127000640020519),(1155,3449143),(1156,3121473),(1157,119861130018911),(1158,51681006387248),(1159,3383643),(1160,2842939),(1161,3416379),(1162,2580767),(1163,1414224295265525810),(1164,1745056),(1165,34759975013172765759053838),(1166,127008023109834),(1167,3440734),(1168,990912328437964954),(1169,423371354281492522),(1170,3481903),(1171,1445681871819423758),(1172,279806791038641791436639821838),(1173,117661569892447),(1174,3383607),(1175,544999330613231648),(1176,51681006338090),(1177,2176963519569899757590),(1178,1414228693312036890),(1179,12654984380961251581974),(1180,1292563883072208918),(1181,3449175),(1182,2810143),(1183,1711427238203187229),(1184,3383639),(1185,8634116677871190270156),(1186,2547999),(1187,423364756406321166),(1188,1950085030084919310),(1189,1117010367546572857),(1190,3416445),(1191,3416411),(1192,118211392684167),(1193,8929034874177625145458),(1194,9187528005075795230806),(1195,7637843854910089724038),(1196,837768498281513018),(1197,927837191353917486),(1198,990912328639307915),(1199,8486484121853924925523),(1200,51680267993117),(1201,1035930179346415677),(1202,95667981099054),(1203,128653330300989),(1204,1117012564959494239),(1205,13208413754460270542886),(1206,1117005967889727583),(1207,1117010365936238687),(1208,28411823012470417455759374),(1209,8633787858466026315806),(1210,8929278060856559296542),(1211,8892141388778314014750),(1212,423355959239426062),(1213,16174882992),(1214,3481969),(1215,2629726),(1216,3383659),(1217,4464630041924447559754),(1218,127007485706375),(1219,34156102421708652494954522),(1220,2066247026330824744974),(1221,8634062630277010899082),(1222,833263249520951440),(1223,522468138336845856),(1224,522468138068213789),(1225,8486484158686758821927),(1226,3121515),(1227,2454431560583041301546289728946210),(1228,423370803787333661),(1229,4464634542775094181944),(1230,4464634542775094444088),(1231,2176968029766798254106),(1232,284758549978280187073805991950),(1233,2028448957264014187361744988487686),(1234,2028404384168011861222355525255174),(1235,2170465435547780508135207559380998),(1236,1116979576859156510),(1237,3088755),(1238,226507516444728),(1239,16175169585),(1240,11142315338119445266446),(1241,1117021357562339383),(1242,175925081931805),(1243,117653516001335),(1244,2213825487468602064910),(1245,2176927492972105310222),(1246,1666398390298755122),(1247,1364650067902414890),(1248,117655865049145),(1249,16643465271),(1250,2213875032012305465370),(1251,9150422825756194070571),(1252,279806791112572900514021892156),(1253,990912328639144095),(1254,711635265403674654),(1255,208923114831932),(1256,13208332681418425950255),(1257,118211392708743),(1258,129207784136843),(1259,208923115028540),(1260,118211594018951),(1261,1441218404903419936),(1262,1693419987928932408),(1263,202863653814304),(1264,1080993118353596618),(1265,34758794281953104350126106),(1266,13651108582383788974135),(1267,1445686270402904086),(1268,810742502202261534),(1269,990912328639144083),(1270,1634839654044090394),(1271,11585073225236054728730),(1272,3416427),(1273,11806880044020595654688),(1274,1094503917571063974),(1275,132506990731465),(1276,1094503917638443174),(1277,16175136877),(1278,123615100291544634567647238),(1279,1058466323049865370),(1280,131953073455153),(1281,131951059410991),(1282,1711429987989159996),(1283,968389382498779286),(1284,8486470663288824971398),(1285,9150679563927685857490),(1286,118211393192086),(1287,995415378779332754),(1288,113813010735243),(1289,14832853192),(1290,1802273),(1291,129207314825421),(1292,14832722120),(1293,113813010899103),(1294,118211393175753),(1295,120410617782426),(1296,1117025214578606280),(1297,1761484),(1298,968389382498336903),(1299,14765252765),(1300,120410617741466),(1301,2040012),(1302,14228750535),(1303,16174129201),(1304,14765252751),(1305,121510196502728),(1306,175929981050912),(1307,113813010784415),(1308,1914089222441615402),(1309,932356186828955793),(1310,1117012568180719711),(1311,981897980679020598),(1312,119860592631832),(1313,136353804820680),(1314,16644751565),(1315,119861130412127),(1316,1053959974374162527),(1317,963883579619401744),(1318,963883581632667694),(1319,1080981572138434655),(1320,1117026313418997970),(1321,282281160255261575416230772770),(1322,8043744272225300602907),(1323,73450730012249808406995078),(1324,1089950282781990928),(1325,119861129502744),(1326,8486321992267675230262),(1327,1035859254067978279),(1328,14020034461607131578397),(1329,121510666248348),(1330,7637843847213575487627),(1331,1053962173465329862),(1332,1094498968963555482),(1333,129207314800838),(1334,986406529988247702),(1335,1711543786435682336),(1336,10551929440923711389721),(1337,119860257620124),(1338,15089887045795744907298),(1339,66528238878776),(1340,66528171769912),(1341,1053929181807484958),(1342,837756402579759239),(1343,2028466290842674116885172300431366),(1344,1099011915513651410),(1345,1292566082363932698),(1346,14315123789751940145186),(1347,175925618802717),(1348,132506856521949),(1349,51681073496096),(1350,1630365194696540234),(1351,2213861520664204541990),(1352,136905372786864),(1353,1062978718568890507),(1354,3473502),(1355,508965588745044048),(1356,990912328638931103),(1357,16174678121),(1358,16174096433),(1359,13873392827809612955673),(1360,837701420219359255),(1361,86441664356061815668711446),(1362,702640708921843736),(1363,1040449725517127830),(1364,7637843854910693818512),(1365,13892804747),(1366,262466865186225991416331452422),(1367,145657470096019569166547312004427082432546),(1368,113812742332561),(1369,1099011914909311159),(1370,134156727762995),(1371,837769590141607959),(1372,8671005660219757420744),(1373,1085494518957400233),(1374,132506721837201),(1375,1058466322848276625),(1376,3468397745861227175958),(1377,3407966),(1378,3121246),(1379,63778922938460),(1380,226507180834876),(1381,136905372827879),(1382,423355959239458838),(1383,122407096840658888262115334),(1384,2150183021712667094620374800023562),(1385,4464621029227030429752),(1386,1121528814071767261),(1387,176478864769084),(1388,1085497260688998432),(1389,73450914556265487358607560),(1390,3514711),(1391,1612416766616059942),(1392,544999328733962265),(1393,13208386729564038815782),(1394,14832697501),(1395,1121523315976364201),(1396,13208337187767973437478),(1397,423370803921633306),(1398,3984978655113130663965),(1399,132506856521932),(1400,11806425144171730042905),(1401,1035945575932575944),(1402,238048025772061),(1403,423369154989801494),(1404,4464535452035131523097),(1405,8560329705972183711912),(1406,13892149319),(1407,13893189767),(1408,224308023345251),(1409,136905372836075),(1410,118211661652170),(1411,132506856292553),(1412,1121529913046130869),(1413,1441184319908610073),(1415,8560329705974331457736),(1416,1040455772629418119),(1417,16617114724944771795730637837180223498),(1419,208914457788445),(1420,16174678125),(1421,7343049351103972427222576074965068),(1422,51680804995104),(1424,1630427867262050378),(1425,1040449725516660871),(1426,133604757094499),(1427,14765236369),(1428,13758603409),(1429,1058466323184050376),(1430,579425459663930110101102878920),(1431,940939013525358918276846411805),(1432,157783945576480),(1435,1080993118353457354),(1436,14905419600110645796898),(1437,1085496717980852429),(1439,1058466873409659034),(1440,13892116495),(1441,10551929440373620023313),(1442,777500098112323837167787278395),(1443,544998780857417760),(1444,819754099772031030),(1445,1441218408795824169),(1446,74962330121231253187920070),(1447,544999330545926169),(1448,708168201471382084932696539167),(1449,8855495625552529318092),(1451,720663361620238351),(1452,1666456664415027250),(1453,1121528814004502732),(1454,14020070494803673833564),(1455,1085494518957547718),(1456,16174129257),(1457,132506990485703),(1458,9150679564477508780242),(1459,1094504467595583690),(1460,122105972343534686665277474),(1461,1058466873409224843),(1462,1378133375638200343),(1463,71032730754029767500349595),(1464,1085496717980950733),(1465,1040449725516931207),(1466,1630361895557636173),(1467,13318999609771288756258),(1468,1121523315976560841),(1469,8670987649120252543115),(1470,1058470172011749515),(1471,127008761258150),(1472,73450951463264434129682638),(1473,226503153811488),(1474,8929215044004330766538),(1475,1090000317138518221),(1476,51681006321696),(1477,1044962122311319758),(1478,133606435250377),(1479,132506923630797),(1480,175925820325920),(1481,1094495670428213395),(1482,175925820260384),(1483,522480785271013458),(1484,232756605736840407239085965329),(1485,129758144053347),(1487,130306826453197),(1488,1914087023150121030),(1489,995408229805039670),(1490,73148867582310617599099087),(1491,73148683047312037466726602),(1492,1085497818096500936),(1493,1044962122311327951),(1494,126458200187082),(1495,129207314849999),(1496,1058462474557808840),(1497,8670987639222433071242),(1498,986399382491603098),(1499,1666395090622799925),(1500,1058470171139195019),(1501,129207784562827),(1502,127007486197961),(1503,1711434386572542012),(1504,247614002861602096447494873094),(1505,15089945614031377539106),(1506,93696068076206599713513494),(1508,282280554205729115229634494482),(1509,13892698187),(1511,1612398074985767010),(1512,819750800968704143),(1513,127006881923177),(1514,13893189647),(1515,1121529913046376658),(1517,1094495119531794579),(1518,129206509478030),(1519,132506856521931),(1520,9187564043225576104141),(1521,129206509478086),(1522,1121528814071611596),(1523,73753441168080973772538068),(1524,86441553801713007995387935),(1525,1053962174002225353),(1526,133604757094517),(1527,14757656497436332810258),(1528,34758831188952601950683158),(1529,13355924648406880313355),(1530,1040455772629557383),(1531,1044962121035997319),(1532,133055538421906),(1533,1117024664487215302),(1534,56221839815635784063762582),(1535,132506990272655),(1536,1121530463137489065),(1538,5903674262249538740366),(1539,16309305557),(1540,100067302621214),(1542,133606435250389),(1543,132506990272683),(1544,113813010899115),(1545,1058470171139195055),(1546,14020966780397343440928),(1547,120960977551507),(1548,136905372819688),(1549,544998780790308896),(1550,544998780790112281),(1551,136355885269192),(1552,896304296508899468),(1553,4464621029224211669024),(1554,8966176092743230144716),(1556,11585037213481465929757),(1557,1040448076048335047),(1559,1360178899908419598),(1560,86871888076830),(1561,9150670556728431050955),(1562,13651113095330338922551),(1563,109411771653782901061181479),(1564,2066283060625804623894),(1565,98416425255046),(1566,8966135548799832473746),(1567,1711431637256339501),(1568,1094498968963571890),(1569,1094498968963571893),(1570,16616688737389691836617105506075492358),(1571,73450582456316567458594962),(1572,13624737952),(1573,1441184319573041169),(1574,968391031765778567),(1575,1441214006923829265),(1576,1441214007125409839),(1577,127007485845639),(1578,986406526230118547),(1579,127007486189734),(1580,1040455773166624934),(1581,3947868969992529780750),(1582,117659958689849),(1583,69823804979453883109982342),(1584,1058470171944542378),(1585,13651113095330943262802),(1586,6862837375892594237487),(1587,129204025663563),(1588,11031603344631304355874),(1589,1950085030084952102),(1590,11437499272096421175334),(1591,127008023109774),(1592,118211661652110),(1594,837749804301860925),(1595,1085496717980590253),(1596,94902890714777104454901799),(1597,1693419988063158328),(1599,581900130410785320858819879050),(1600,1878064273109434418),(1601,1441184319505956881),(1603,1121528813870399654),(1604,13577348635934797389872),(1605,3209981193195796766737),(1606,13577348635934797389871),(1607,1121528814205984944),(1608,86865244250142),(1609,100066161795102),(1610,7490215850328657715346),(1611,486447590205538346),(1612,3984978658963770269743),(1613,104576031423286146071388186),(1614,990912328639144093),(1615,13355929156955920621615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a2586c94d1409 0x8ba58ac53516fe 0x2c7e2c0857f00ba 0x167a599cb770aa1) (w 0x223a59ac581063a 0x222259ec8810a7e 0x1b8a5aac87d0a7e 0x2e7600680110026)) (q (w 0x15da5e3c5e110c5 0xf3c01e4bcd87aa 0x2f6622685c6879f 0x6ba601c4f11445) (w 0x302e00680110026 0x222a613c0130351 0x13744384c2d8bc2 0x8dc10e4c738f4e))) (q (q (w 0x32161f08a2a98fb 0x17f2650c5e11041 0x11942ea4ca38a7e 0x329e09d84d2994b) (w 0x32a6515859b0b6d 0x2efa655c2830ea1 0x1b9c3084cad958a 0x1b7439a86e78986)) (q (w 0x183a657c8d9116a 0xe643da4cb19632 0x32d601587be9967 0xa9c1754cb78f86) (w 0xa9c0f085c89973 0x17431441e18692 0x1a4c12e4cbb80b2 0x24a43c18583041a)))) (q (q (q (w 0xa0c3ba834f023e 0x2343c2874d06be 0x24742198a2100c6 0x13e43b68a1b0ee2) (w 0x286420884f10ed6 0x290452d84af1446 0x2522349c4d70efa 0x16ac3b98715039e)) (q (w 0x14fc2c483630506 0x2343b887850e9a 0x10d404c8a8900c6 0x1e0c27e876d0f02) (w 0x1dec27d877914d6 0xd3c1af87748e2b 0x32f62c486131293 0xdc44e183630ee5))) (q (q (w 0x1a9c14085f71292 0x252626b8cbd0e7a 0x13e43bd82dd0ef9 0xd943b84cbd89fa) (w 0x252665e876d1292 0x13a4278894314b5 0x25263c189490ed6 0x247465ec40b1445)) (q (w 0x252425b8788997f 0xe9453586510f0a 0x296c27284e7071e 0x1c543c44949997e) (w 0x252451583c50796 0x288c27384e5071e 0x12c452d471589ce 0x1a4e38a86930e2a))))) (q (q (q (q (w 0x1de427d82dd0ef5 0x2efa349c6931482 0xdc238ac3751212 0x19cc1b84909924e) (w 0x340d5467384ba 0x73c40849278026 0x4643cd4949909e 0x32fe0b3873914b7)) (q (w 0x26fe10b89bf11c9 0x296a660c55515f5 0x1c442a4a5b8252 0x3dc072877a9987) (w 0x47c094878a998b 0x13dc27c87b4998f 0x332e08d87929993 0x1dd43d880e7104d))) (q (q (w 0x5466628150999b 0x73c667c0e50f01 0x97446e873899a3 0x4c00686b099a7) (w 0x4c4a94cd58022 0x334e0368cd292a7 0x220a635cc6b0c29 0x29b266bc821039e)) (q (w 0xf2c50c4cd988ca 0x336e23284d10c52 0x311266ec0f705d9 0x337e12f825b008a) (w 0x3232670c11906b1 0xdd24efc28113be 0x6241b94ce38502 0xa941774ce58606)))) (q (q (q (w 0xcc4024821e99cf 0x10542cf4ce9865e 0x1b6636c86cc99d7 0x33b613f806d12e1) (w 0x327a56bcad711dd 0x6243de4cef8b12 0xc1458e4cf18f02 0xae615c85d8963b)) (q (w 0xc8a679c3990851 0x1b3c26243238382 0x4a403681668d9f 0x28b6516842e99eb) (w 0x164a669c21719a5 0xd4453a45938e12 0x29d65e187228e13 0x17b267bc0450441))) (q (q (w 0x97a53ac2cf14ea 0x294a67bc25b19ee 0x183c529c5e10bd6 0x2c460f28b1099f3) (w 0x96c12e801d03b1 0x33a40d881d699f7 0x32e41538c6d0042 0x75a674c691125a)) (q (w 0x5443db4cfd8042 0xc1c17f862699ff 0x16ac2fc860e85ff 0x2cfe09d8b3e8bf3) (w 0x33ea680c1890ef5 0x30d267dc61f0cbe 0x10d2681c863178e 0x11ac4f54d0580c6)))))) (q (q (q (q (q (w 0x342604589849a0f 0x305a685c7030ae5 0x70431b4d0d87da 0x25c04988fe9a1f) (w 0x344e1f68afe9a23 0x10ca68ac68d05d1 0x34660438d1787de 0x1a7468dcce50ef5)) (q (w 0x185a68fc6911a3b 0x15543044d21824a 0x348e219892a8c13 0x218c1538d1f065d) (w 0x34961a48a8a9a3f 0x339232cc6590e0d 0x204c383c77b12fe 0x34a6138804e9a4f))) (q (q (w 0x242a693c3491a4d 0x1edc693892b1a52 0x15ec2194d2790be 0x34ae08c87989a53) (w 0x34b643089550b71 0x162464b4d2f8a3e 0x34c62968434992f 0x2c642b94d338b72)) (q (w 0x8341328a950e06 0x1b6c30a4b198a0a 0x325c58c88608db7 0x23fa58cc505041a) (w 0x9c4219898500ba 0x34d6495890b08d6 0x34de2b585111632 0x346a697c2651a5d)))) (q (q (q (w 0x34dc2ec4d398d4e 0x34de4138d270bae 0x13a44c781850f31 0x16423684d309ae) (w 0x704118800f00ba 0xd2424085dd0c6e 0x26543074059904e 0x34cc43085890ae6)) (q (w 0x2c64495826504e2 0x252c02c85050a22 0x177c2b5820d0692 0x209c3db8d271a6e) (w 0x1cd41328cb080b3 0x2f924cac349116a 0x24ac4858b199186 0xf446084995932a))) (q (q (w 0x260445a85751256 0x21842c4860f0e6a 0x15ac1068349132a 0x15cc69a8b24932b) (w 0x183c39a8981116a 0x17bc4ca8d2f0b12 0x349c106834900b2 0x347c69b85df104e)) (q (w 0x209c1a48813041a 0x2d8c21a40598f6e 0x28b24cacbff1442 0x23ba516caf30716) (w 0x1cf435385b904ee 0x12042ef803b0c1e 0x1f6c28785870bae 0x15e45164b258692))))) (q (q (q (q (w 0x1c1a5f2c6f3132a 0x1edc5f28c119256 0x32c659285d70692 0xfb4307890b1589) (w 0x2f944ca85850b0e 0xd243db8c110692 0x26565928cb10bbe 0x23fa562cd0f1669)) (q (w 0x34446914b25812e 0x24ac48583ed08d6 0x161c4cd8bed17cb 0x24ac48583ed0b06) (w 0x143c42e853f1122 0x252c4ca8861158a 0x26561a4881310ca 0x2b162ca83e30b05))) (q (q (w 0x1edc2ec8be50e0d 0x12dc55c4be58692 0xd245f285ef1822 0x22d25f2c85f0f6e) (w 0x183c5bc87351256 0xc7424085df071e 0x1f6c28785870402 0xd24409899517ca)) (q (w 0x1a34636499590be 0x199c3378ce896f3 0x8407680490c46 0xba465c832f0662) (w 0x3474153892d0d22 0x2f961a487d91072 0x2fb62ca83e70b05 0x7842908b790e79)))) (q (q (q (w 0x252c5e3899b0c1e 0x204c431834910ca 0x32e40b0833083c3 0xd244968691116a) (w 0x242a0b0c863054e 0x7824cdc92b07da 0xc742c085871456 0x1eda0f0c85d0a26)) (q (w 0x26dc409886317ca 0x204c42f81e10a3e 0x34c20f0c251132a 0x34a4cac5b317fe) (w 0x62c3ae86511892 0xfbc5924b7982fe 0xe3c1e28bad086a 0x1774240846b1186))) (q (q (w 0x15ac288892b1216 0x204c3db83490e0e 0x1c1e1a48706964b 0x2bfc2698aab11fd) (w 0xe3c27383e117cb 0x26525ffc45f08d6 0x17642ee85df13ae 0xdcc34f894d17fe)) (q (w 0x2f924cac65116f2 0x2a3450283d109ae 0x1a7434f8981129a 0x1764282846b1a36) (w 0x34e439e49d78bae 0x16244eb85df0c1e 0x24ac485899510c2 0x15ac3db83490e0e))))))) (q (q (q (q (q (q (w 0x204c59289b71026 0x58468e41e183c2 0x204c3db89b70692 0x1c1e5a3886282c3) (w 0x209c02c81e102c1 0x1774240846c80b3 0x184c2b684c482c3 0x1661b2805883c3)) (q (w 0x11b64a6894f0dcd 0x33922b6c38d0ea5 0x1dec0a8830313ce 0xd2402c829d1026) (w 0x185a02cc7b7104e 0x83413a46e781e6 0x49403d86168ea7 0xd9402c49958242))) (q (q (w 0x275e32f861e80b3 0x16e24f3c6eb0a11 0x236c3994b258abe 0x8042c3872a91b7) (w 0x1641b3472b8fb6 0x2f961c88ade96f3 0x149c29583c10aa5 0x9dc1408d2c97ff)) (q (w 0x7a46038c2a9823 0x1862658c50f1676 0x1c1c0bf850309ae 0x1866432894b178e) (w 0x187c374850b0a8d 0x83c00d86170c46 0x225c12d82ed042a 0xa7c15288b1125a)))) (q (q (q (w 0x2a3c484869d054e 0x33a60e7834911de 0x1d740cd8919070d 0x9dc140827f10c2) (w 0x18646298cb0870f 0x143c5b88c248c33 0x1bac10a86249963 0x142419781cd0172)) (q (w 0xa9c6368cb913de 0x1f6441c88631a06 0x18646588a469a07 0x2334681885d121a) (w 0x23bc34e892d0d22 0x1f645bc838719d2 0x252c2b5883910b6 0x1643fe834910ca))) (q (q (w 0x18da30cc8271026 0x71414e8b15037e 0x2bea687c25b065e 0x161c0de85ab0a7a) (w 0x343c10687db166a 0x340c287861910c2 0x24b434888cd12fa 0x1a74351885d1162)) (q (w 0x15ac1c388ef19d2 0x204c3ec885b1072 0x1641a48b790ffa 0x18664a58865104e) (w 0x25ec674c411071d 0x24642818d038b6e 0x1d74688c19b1a1f 0x2184478827704fe))))) (q (q (q (q (w 0x217c10b81cf11e6 0x16340e18c9e91e7 0x185c311861f0dd2 0xcbc1a582a7054a) (w 0x71c34889810c0e 0x23bc478869d039a 0x140a68dc2170692 0x66c2db891919d2)) (q (w 0x9fc430875d0ca2 0x217468d82770502 0x252c30c885f11e6 0x204c3ec885b1072) (w 0x209c02c8b790ffa 0x152421083a08c33 0x1adc28585270a56 0x188c312861f0dd2))) (q (q (w 0x225c176801b0c2e 0xa9c14f82a5125a 0x242434e8215041e 0x243447788f1151e) (w 0x20e44db81cf0692 0xe1c2b587d910b6 0x17c42ae868e8843 0x6d410085350466)) (q (w 0xa9443186230a1e 0x7140e681c7054e 0xcbc1a583330086 0x216c41c867311e2) (w 0x1a441a488130fb2 0x1caa2a4c8ef0d3a 0x179c2e446738a1e 0x188c37581b50a12)))) (q (q (q (w 0x7340e380b90c4a 0x27bc1538c6d1972 0x854107867310c6 0x23344a68549041a) (w 0x1a7434f892d0d22 0x1f6442d883911de 0x21742b583491026 0x204c1c38421136e)) (q (w 0x10864db88f0870f 0x104420980270b75 0x1d740cd85031456 0x9dc140827f10c2) (w 0x73c4db8d1a804f 0x217c10b80270842 0x20e45bc8619070e 0x1ff440987d910b6))) (q (q (w 0xba202cc82700b2 0x34821c3c307038e 0x152630f84218242 0x248a30cc0ed0dcd) (w 0x13c45154673842e 0x1722395c5030dcf 0x1ba40da85090bc6 0x1e4039862291e3)) (q (w 0x2426107825a91e7 0x16b42d583c30aa1 0x1d722a8c23b047e 0x340a491c27f164e) (w 0xd8402c4a8f890a 0x1edc1b1805896f3 0x2ee65dc8bb299d3 0x92c2c14d0387da)))))) (q (q (q (q (q (w 0xa045c44d1b8486 0x2d6a68fc8611a3b 0x166e2db85b90b36 0x2f225adc217065d) (w 0x3486199832f017e 0x348e02c83610ff9 0x1732693c08d0865 0x34841b94d2f8a0e)) (q (w 0xc443488d209a63 0x85c1ba81b30d3a 0x34ce2ab85b88367 0x10c269ac2811141) (w 0xd8c3db4d3787a2 0x2b0c4f885769a73 0x1bec5ff4d3b8a0e 0x1c1a69fc6271a7b))) (q (q (w 0x2ea42db47079382 0x16344d781b29383 0x1f6442d88390b0e 0x209c1a4805905be) (w 0x1cd467c8c9e8367 0x1a4413d82790e06 0xd2419988fb0d2a 0x25fc4f94695842e)) (q (w 0x26be43288270692 0x2ee24f9c8c31459 0x24ac48589f30a1e 0x94402c83631336) (w 0x1c4a4f9c9af1a46 0x24ac48588c3160e 0x3232516c05906c6 0xa042c48b950c5a)))) (q (q (q (w 0x209c42e8a2d10c2 0x217c4d78d2310ca 0x13a4593462d93e6 0x26ec3cc875d145b) (w 0x1edc48581630232 0x216c0d9869506c6 0x85c2de80590fb2 0x58c69c41b3904e)) (q (w 0x218414089b911f6 0x85c316851f0366 0xd2402c89f310be 0x26bc6918865104e) (w 0x18b61b1890a8367 0x21940d983490e0d 0x1fc39c41b3904e 0x1c1e0ce872a8d2b))) (q (q (w 0x209a4d7ccf50eba 0x2c0c2db49bb9712 0x26ee0d989bb04ee 0x347a4f9c5551831) (w 0x2de43fe88271376 0x2c0e0cc872a9377 0x1a3a5d4c8c31455 0x2d9c5738b090492)) (q (w 0x2ea418a850f11ea 0xd8c4cd892b1216 0xc5602c81b31376 0x1e642db84dd139d) (w 0x18bc39a8861135e 0x1a5c34882770502 0xd24094833311f6 0x2de43fe82171a72))))) (q (q (q (q (w 0x6cc02c882710b2 0x239234bc31510be 0x6743ae892300da 0x4643cc84e90a06) (w 0x85c45886910666 0x301c2cd868e91eb 0x147c1ab85111612 0x9dc1408d2d10c2)) (q (w 0x16447a869d172a 0x217c0d988270692 0x161c64c48f5862a 0x218469685b70a0e) (w 0x25fc5ca82770502 0x217c0d9882710c6 0x23d469c4923862a 0x16434b8d231246))) (q (q (w 0x2c0c52a88fa8d2f 0x2392013c90b004e 0x2ea40b1851f1822 0x1a7445886910666) (w 0x217c10b80270692 0x16720b1c92b0f6e 0x16dc654851f1186 0x9dc14088611a5a)) (q (w 0x9c4958163172a 0x1ff41b1885f042e 0x6cc18a869716f2 0x2ce2013c059104e) (w 0xaec3d5416391e6 0xc561b1892a8367 0x9e0138d0119d1 0x1e422cec5e10f49)))) (q (q (q (w 0x12fc1584697860a 0x1eae13f89da897f 0x16e247ac3910a71 0x191409549238ab2) (w 0x2374130412b8c3a 0xdfc24f464582d2 0x2fc25f48dd86f6 0xe4421844bf834a)) (q (w 0xc041448376935f 0x23f603688fc9377 0x27424e7c3550f2d 0xbec30f49db8732) (w 0x1d403d812a94ab 0x23f613f88fc95cf 0x20725bcc0631155 0x1b325dcc8190aaa))) (q (q (w 0xa642dc4c11889a 0x120c3d74c998ac2 0x270c45c87728907 0x327e3ee812a9173) (w 0x89e2468151044d 0x5a2654c2250d89 0x33d60738ce980fe 0x15fa493c011124d)) (q (w 0xffc5564cf99762 0x251e0e78946955b 0x26e613f80711371 0x21b268fc3550f45) (w 0x882691c7a30236 0x2844204d2d8092 0x1d0269cc37f1076 0x47c3cb4d41853a)))))))) (q (q (q (q (q (q (q (w 0x95439c4d439096 0x23645c486db0c5e 0x17ea6a2c1290692 0x9726a3c51d0a32) (w 0xc145454d498656 0x20526a5c7c50f5e 0x268a6a6c85901ee 0xb5c3194d4f8246)) (q (w 0x35461aa87a685af 0x52e004800b0295 0x334a6a9c1291019 0x271c4444cd384fe) (w 0x355605f88f2938f 0x1c8207dc63b01f5 0xa0458e463b8786 0xa6614c89228e43))) (q (q (w 0x355e542865f03b1 0x1d02344c68905dd 0x73c5744d59854e 0x356e1cc852a95d3) (w 0x214a6aec0450c45 0x1e9a6afc8510b12 0xc1442b46978d2e 0x18c0574d619022)) (q (w 0x359603184309ac7 0x1134338815b0985 0x49c1ed84c69acf 0x814121892687b7) (w 0x35ae0e78ae29ad3 0x35b6319801302c1 0x582655ccab0f81 0x30a44384d6f8c66)))) (q (q (q (w 0x30a641a88890f4e 0x35c641882171109 0x35ce412807f0f61 0x209a632cc651061) (w 0x302c6b74d2b9a56 0x39c3c440138026 0x1de43298a709adf 0x212c038875e8ca7)) (q (w 0x35de6af86129aeb 0x12a26bcc3ed1765 0x10342db45318a62 0x1d7c09487569af7) (w 0x35f60b4816500da 0x35fe0808107035d 0x2fea6c0ca791115 0x36044464d83875e))) (q (q (w 0x440068c269b03 0x16dc2068a66801b 0x3162008c3af123a 0x46c4144c279552) (w 0x22943cd4d858f26 0x81429a4d879546 0x6ac2c2420583be 0xf9c4f08b849b13)) (q (w 0x28144364d8b871a 0x1da403888569b1b 0x330e66187669b1f 0x33aa105c20b079d) (w 0xb7c11343cf849e 0x33ae27d8cf2844f 0x2cca1edc4f907b5 0x68c10e4b338a32))))) (q (q (q (q (w 0x31f60d18c7c843b 0x1962529c1a714a5 0x13ec67a46598a36 0x327e41d8c9e99e7) (w 0x33b247ec18b11f9 0x6c42a84ced8316 0x35e0d280d68363 0x236a23dc4ff08f5)) (q (w 0x13d46b3455189fe 0x236e27b8c9a89eb 0x2b5a529c51d14a5 0xa5c2cd4ad78692) (w 0x326e5b88d8a8b37 0x214c427845d1165 0x359e5fc89d899eb 0x1e826c5c249124d))) (q (q (w 0x32cc3de4d91823e 0x364e0738aa29967 0x1e4a6cac9190971 0x1d3a6cbc82909ba) (w 0x2a943b64d99830e 0x1f040c087a2954b 0x2a940c08d989b37 0x29141ce8d948303)) (q (w 0x291646e8838873b 0x21a26ccc24d1669 0x22ca6cec79f023e 0x2fba387cc890e1e) (w 0x29e459e4bef800e 0x364c3d14b3d8cd2 0x36026c9c7850f82 0x364c4184b3d967a)))) (q (q (q (w 0x11043574d8190c2 0x364e6cd87848883 0x10ca220c43f0881 0x1f9a133c58304ce) (w 0x1a4448783311146 0x366e50b8a229147 0x11942664d9f88ca 0xd3c08c83309b43)) (q (w 0x369626e884a9b47 0x1efa613c3af184d 0x6343a848e791ce 0x6060c08aa50f16) (w 0x1ee2329c6530f69 0x2cd2552ccc714b6 0xc4c6114da78356 0x36ae140825a9b53))) (q (q (w 0x36b63f2884111c5 0x1f026d7c3491065 0x6c6ae4db186c6 0x25fc1904d5d836a) (w 0x6940d385cc92ff 0x15602e80549b67 0x34ba6dac3130ef9 0x6b431b4d2f889a)) (q (w 0x36e60d78db78376 0x10bc1c4840d1441 0xc4c38b4dbb94ce 0x36f613b8b948e2f) (w 0x36226dfc23511d5 0x3442ee4dc187da 0xf8426740d1819e 0xfbc04984329b87)))))) (q (q (q (q (q (w 0x371e0808cd89b8b 0x37263df84fd10bd 0x1e626e5cc8509a5 0x34ac4138861130e) (w 0x2ea4495498789fa 0x162437e4d2b86c6 0x29ac6e486fd99de 0x13f43e083b70502)) (q (w 0x9c29e85550a0a 0x79c1d985390a76 0x24ac1b0889f1a56 0x18b4258835b06c6) (w 0x1ee427f884a99df 0x34ae1b18cc99992 0x267a677c4b119dd 0x13ec3cb88250322))) (q (q (w 0x29c3b6499f804e 0x1db26e6c4fd02fe 0x2a7c3b64dcf831e 0x374e1d3838e9ba3) (w 0x13946e6cdcd0a05 0x24ac46187bd1ba6 0x13f43e0828112de 0x141429e86fc9ba7)) (q (w 0x79c1d9853b0a72 0x33bc3e082811ba6 0xedc1b0889f1256 0xd8c6e4802709fa) (w 0xf844c287129ba7 0x24ac6e98aff074e 0x2bfa6e9c36319de 0xc4282857707a2)))) (q (q (q (w 0x373627e8dcd0f7a 0x1f04281817f1ba1 0x312c3c584e91b9a 0x22c44f888a70d3a) (w 0x9fc47386750cee 0x374c031808b0ea2 0x25bc4958dc9042e 0xd8c1b0889f19de)) (q (w 0x344c01384fd076e 0x19d61ad83631256 0x329433bc4ab0be9 0x239e33a8cef1886) (w 0xe3c621c3e115fd 0x19d408384af189a 0x1f046d4876c9b9b 0x1624140870e9ba3))) (q (q (w 0x13fc428885308ba 0x13fc427470f9ba2 0x28543874dd38f7a 0x256c6e98cef12da) (w 0x37560c487788e1f 0x288c27383610e1d 0x144447386751b9a 0x1eb465588f88e1f)) (q (w 0x214a655c7c10f7e 0x1c3a6ebc7c109fe 0x85c443470f86c6 0x97c2ff8d730bc2) (w 0x1a8445888a704b6 0x16ec13b83770d3a 0x10743ad45bb881a 0x26243b387630eae))))) (q (q (q (q (w 0x134c53e819d05aa 0x140c0bf8dd30b76 0x13fc3bc441d89ce 0xd545a345bb8eda) (w 0x376e3e1878b1bb3 0xfc17b81bf0585 0x41c0058037040e 0x7742b3841c806f)) (q (w 0x67404f8037038a 0x134c18984a114fa 0xd6c510870b173e 0x140c1c4896d12b6) (w 0x16ec677851111ce 0x373433a8a2309ce 0x316c3b340378e1e 0xfe41988871986))) (q (q (w 0x27e4048965168d 0xde1b08363006d 0xed423285150a75 0x19d401b81e716e6) (w 0x162c1f38b6e806f 0xdc6cf85131446 0x7761b0835b0cea 0x17fc12f807114b1)) (q (w 0x1a74458809f19ea 0x28041bb86a1114e 0xbdc1ad82c2840f 0xb0e2b48209037e) (w 0x16dc2c18d1b045d 0xb0c01d835b06c2 0x11642578a2307ce 0x79c5b983b50a72)))) (q (q (q (w 0x41c01b8d9f03ba 0x33bc00580090cea 0x1ef20eec62d006f 0x1df2161c86909f2) (w 0x374427c886d1b52 0xd8446a82fd02fe 0xb0c6778969071e 0x2c5128471095e)) (q (w 0xdc66483b1189a 0x213a20ec1dd020e 0x359a2b3c86909ee 0xd8c20e46758016) (w 0x21b427b8852883b 0x239e1d88dba8e1f 0x34aa4b2c4f70ebd 0x77401b8cef11ce))) (q (q (w 0x13dc058441d883a 0x2f8c51140b188ba 0xdc1b18cc90762 0xbda20ec41d03ba) (w 0x31642e985390412 0xed40f381071a56 0x2c01b84ab08e2 0x11760ee841d16e6)) (q (w 0x143c684898d0021 0xbdc1b183231992 0x117429d85d306c2 0x2dcc1da84ab08e2) (w 0x774083841d03ce 0xde0058cef006e 0x2d6a0eec3491251 0x19c21843238692))))))) (q (q (q (q (q (q (w 0x14e1f784d300a6 0x10cc26b806303b9 0x1a6c14083ef00a6 0x227c27e83b70f82) (w 0x37241ad8361004e 0xd8c28881b3006e 0xfb45d64053862a 0x1772029c31500a6)) (q (w 0x107623281dd85e6 0x281c0d684e712b9 0x17740d98037083a 0x13fc3eb41ad88ca) (w 0xbcc504441d8d36 0x119401b85dd035a 0x6b46cd8510835b 0x1f7a029c05308ca))) (q (q (w 0x1f02179c69b09f2 0x1eb222ec86d09f2 0x10ba238c7ff09f2 0x15c21a45d3894a) (w 0x12ac2e88a508f5b 0x12c452845d18962 0x1df427c876c8faf 0x1eb4253842e8fbf)) (q (w 0x4041798cc9094e 0x14c3168105006e 0xfc42e941dd83ba 0xbcc66481dd0a22) (w 0x18b408280370202 0x22f44b4410580a6 0x12c42ef85050722 0x11a42ec85dd0952)))) (q (q (q (w 0xf9458241dd8576 0xbcc257845b071e 0x414161845d03ba 0x174e01b80530c5a) (w 0x19da3ffc4f91051 0x17742ea82b30962 0x174e029862d0ba6 0x1f7c281817f1b51)) (q (w 0x12c420889690cef 0x24c19e84a1140e 0x15421784330b06 0xbcc2e9851107e2) (w 0xb0c257803703ba 0x14c316810508ba 0x14e0298d2b06c6 0x1ef43e189830f81))) (q (q (w 0x4164c188628127 0x77647f84fd0d35 0xcf642e84fd0f79 0x174e43084fd0f81) (w 0x1c9c24788cd18c5 0x25d44d488b3117a 0x123e4b784fd0f86 0xa044b7853f0df9)) (q (w 0xedc4ba8a2b113e 0xd6c1b0802709fa 0x242c029892b0ada 0x2e946e485d3067a) (w 0x24ac48580530a26 0x123e2478dc88c5b 0xf3625783cd140d 0x1cec34dc8a70bf5))))) (q (q (q (q (w 0xd6c63a46fd8a7e 0x16242f086fd0c1e 0x239e01b80150d92 0x1ac447384b10dc5) (w 0x18b402980370d76 0x23fe1f083cc91cf 0x23fc494c2dd182d 0x239c08084671412)) (q (w 0x21ba473c62d006e 0xb0c4c1809309f2 0x13e43df48ff88ba 0xa0447c498d90d6) (w 0x1f7c1b084710626 0x239c4c6845d0586 0x281c2588968940f 0x1072473c62d11ce))) (q (q (w 0x2d4c5044a079b82 0x281c0808467142e 0x18b40298513006e 0xd845d94a0791ce) (w 0x13e43af4a7d86b6 0xf341f18a7c960b 0x281c66482f30202 0x14c289803711ce)) (q (w 0x2aac26948e78c5a 0x29f64738a0787de 0x2aae3168a1d071d 0x2aaa37ec6fd16b9) (w 0x139427388e707de 0xfa42664a7d94fa 0x2d4e2518a231557 0x141c5b7c4ff10a9)))) (q (q (q (w 0x1c344c08a8d12ea 0x21424bac5890b52 0x1f0a5d2c7bf09fe 0x11146314b6f96de) (w 0xf4438684cd119a 0x14fc2f089750b52 0x25d65b78ba50b12 0x2d4e4738b530c59)) (q (w 0x178463189ab1165 0x11144d5c4b112da 0x18b401b8b531412 0x2e940298b6f1bae) (w 0x1bf2504ca7d1ba6 0xb7450446fd8bc2 0x144c5bd4a098c5a 0x239c504805307e6))) (q (q (w 0x144c50483f313c2 0xb0a504c8e700a6 0xd84238845d0cee 0x2c1233bca0912d2) (w 0x117447c8cab0506 0x1f0a141c471131a 0x1bf247cc86f09f2 0xb0c4b4867709ae)) (q (w 0x263402988f908ba 0x2eec31684b11412 0x144c4738a091992 0x2bf445e405380a6) (w 0xe342068b848c5b 0x219427d88568cef 0x22044b18b46917b 0x14e1b1805291cf)))))) (q (q (q (q (q (w 0x28ac5d6899b1865 0x14c504c90b1186 0x284c4cd8b0694fb 0x242c4618503175a) (w 0x10bc25084cc9187 0x12bc280870b15fb 0x140457e4b058962 0x2c160298b0507da)) (q (w 0x2c14583c2dd0a05 0x1ffc1db4b0594fa 0x2d1c47c47ff86b6 0x140c250817f0fae) (w 0x165420885111b76 0x25a43ef8a210626 0x12c425584af1446 0x2884208871296a7))) (q (q (w 0x2d4a389cdbb0746 0x14c58287ff0692 0xf2c5ef47ff94fa 0x29f65d683ed0e16) (w 0x24ba3ffc3630ffd 0x17845704b0586aa 0x215442b87790f2e 0x5fc0cc802709f6)) (q (w 0x1ffc18a4ae19256 0xfa40a284d2862b 0x111438b8c62828b 0x13fc4124717973e) (w 0xc4c5a38ddb0692 0x178438b4b5396de 0x14445d281ad16de 0x288c2dd8a210b2a)))) (q (q (q (w 0x14c258896d095e 0x1ffc18a8cc91ba6 0x30743b6405386c6 0x9c27e87b10f86) (w 0x44c1a389ec835b 0x1414268878b0aee 0x85c0d9846b1726 0xf44029802b1b92)) (q (w 0x7740d6890b182e 0x227c27e83b7140e 0xdc4b78361004e 0x5fc485892b06b6) (w 0x305c0ee402b8a06 0xac51583e1140e 0xae495890b006e 0xa044c389bf076d))) (q (q (w 0x16241ad8361113e 0x37241e880630ba6 0xe94535842f086a 0x139c27284e9071e) (w 0x24ac485802b09ae 0x266c21741ad80a6 0x13941c78651074a 0x242c0d6802b09ce)) (q (w 0x2c6a015c0531256 0x19ac37486b90386 0x35dc31584e10882 0x17a44c0894d12fa) (w 0x1a7434f86a30a96 0x22b45a388f7125e 0x292c1898355051a 0x6640cd87790f2e))))) (q (q (q (q (w 0x293c52384bb02fe 0x357c5248837109a 0xd8c01541ad89f6 0x6bc6bf84968057) (w 0xd8c61343158a2a 0x31640f180110152 0x2f8c18a88cb0a06 0x12bc5118a1907c2)) (q (w 0xebc21a80570962 0xac0298037123a 0x107423389ea80af 0x12845a64441828a) (w 0x2c84528449788ca 0x4d434e8b531302 0xfa44ad841d11ae 0x1344266836107a2))) (q (q (w 0x288c281817f0882 0x25b418984ab006e 0x138602b802b0b76 0x19ae41284ff0f61) (w 0x14c5d2849709c1 0x15c01584af1bae 0x107409c8b5289c3 0x162c50b8c1708ca)) (q (w 0x16ec270835b07ce 0xac2818a2302fe 0x4e601b805712da 0x4e2270caab07ed) (w 0x12c41b1802b05ba 0x10f43af41398056 0x25943ad46b989ee 0x15c09c8d2a8e2f)))) (q (q (q (w 0x1e5c27b879a8273 0xd6c5a7866a89ef 0x12c44b68b6f0bc2 0xac2dd850302fe) (w 0xc523ffc05706c6 0x13845288bdf0a5a 0x1ffc2328a17099a 0xac25884ab1446)) (q (w 0xd8c664813900a6 0x332416e803700ae 0xae015805706c6 0xde3ad84ff0ea1) (w 0x14e41384fd0f61 0xac3d784ff1021 0x140c0bf8b4e80af 0x12c44b685bb0bc2))) (q (q (w 0xa405641399256 0x14ec01b84150b62 0xc41908ad90a66 0xd74220895b076a) (w 0x1cbc35381390cd6 0x288c5b785e10bfe 0x16ec184850302fe 0x15c49584b112da)) (q (w 0x3943c540298a2a 0x19ac09a8cb9069e 0x287c2708441083a 0x12bc4658497076a) (w 0x183c397868d1446 0xc242ff8729129a 0x162402b892b0b76 0x25b42f08dd7174a))))))))) (q (q (q (q (q (q (q (q (w 0x12c45b785150052 0x2dc45fd40299256 0x1c9c46685c70a0a 0x111425085e10bfe) (w 0x288c5b78029142e 0x12c44b685bb0612 0x1332014c0571256 0x233463184450e16)) (q (w 0x12bc2f085ff0e4e 0x12c44b685bb0612 0x2dbc5d280571256 0x21345e040379ba6) (w 0x260c1df841b08ea 0x12344ba86fd1356 0x1b4c0128a2307f6 0x277439388970a4e))) (q (q (w 0x15c49585bb0612 0x2dbc5d285070a7e 0x12c44b680371bae 0x960148dd31256) (w 0xa9c335833b0639 0x277439388cd137a 0x162c5b884451bae 0x374c2898025142e)) (q (w 0x288c2dd83090052 0x12c44b6805716de 0xf8451140259256 0x1ebc4e684908053) (w 0x30e201bc02b09fa 0x2bf209cc305039e 0x204a18ac0250052 0x105601587af09fa)))) (q (q (q (w 0x2822220c4fd0f85 0x13fe0ee85150d56 0x4122d8c5150d55 0x174c2d8833d091e) (w 0x28ac4b781dd09fe 0x257418a8dc90ada 0x123e26683d1004a 0x14c27e80370f85)) (q (w 0x123a01bc02b00b2 0x28ac4b7803713d6 0xde18a80250ada 0x123e1e2865117f5) (w 0x24c2e984fd0209 0xf44247833d14fa 0xdc23e8b850972 0x942b68a2b12de))) (q (q (w 0xde18a8dc90a2a 0xdc012899b174d 0x17842204025862a 0x9a42db4037978e) (w 0x31646378943081a 0x13e440a4093923a 0x31f2082c02b0f5e 0x15c40268519039e)) (q (w 0xa84292852b0c1e 0x161c2a38573054e 0x288428383bb0722 0x253404982c31b76) (w 0x1ca444b8981119a 0x1f7c18485ff0e4e 0x3324485802b095e 0x23e44b485e1020a))))) (q (q (q (q (w 0xc5628a8025131a 0x1784664862d11fd 0x23e4161850708ba 0x332448583151b06) (w 0x1454012898d12d2 0xeee1f18a22862b 0x2884220c5951445 0x123e25783bb123a)) (q (w 0x161227cc3bb1239 0x304c238427184e2 0xe4444b896b039e 0xeec459842f0e4e) (w 0x144c66481051216 0x123c22e84f90586 0x25a42f08cc91216 0xc56012831511f2))) (q (q (w 0xc5227fca231215 0x96012890b0962 0x24e28a80931b05 0x2c8a18ac17f15b1) (w 0x33c175841d01ba 0x17fc2ef85d9053a 0x1c14380868d114e 0x107602b85bb0612)) (q (w 0x2a346eb83150a05 0xf442dd8309083a 0x119426884cd00b6 0x14142888057004a) (w 0xfdc1c68b9f14a2 0x942328ba512da 0x9423284cd0052 0x1db427e877a80af)))) (q (q (q (w 0x15c220ec4150612 0x180428287271302 0x2f7c1c7853d180e 0x161c2668b9f07a2) (w 0xe3c62181dc89fb 0xc5427e845f08d6 0x140c20e8dc90ca2 0x13f6012892b140e)) (q (w 0xbc0ee8d0706cd 0xf1462b843504e6 0x24ac503802b0972 0x89c17545b1804a) (w 0xce438280590d1a 0x14142ec8571053a 0xf442d88c07090e 0x9401584d1099a))) (q (q (w 0x16ee4b7841d082a 0x16242dd845f0b61 0x372401284fd0ba6 0x277a27ec05712de) (w 0x16c62e9841d02fe 0x227c1ae8b9100a5 0x277439786a70b62 0xcf453e85d30b12)) (q (w 0x140c0bf841d09fa 0x15c4b78dc91256 0x305c57f81dc80a7 0x15c202bc92b140e) (w 0x71428282ed0d0e 0xf2c1e28c570a66 0x13f61138cfe83bb 0x321402b45b185da)))))) (q (q (q (q (q (w 0x14e02984b11256 0x16ee0298d9f0049 0x14c2dd899b00ad 0x2474206831480a7) (w 0x36ec25087d680af 0x12ac25880570a22 0x2a9a02bc5031446 0x6a4176846901ba)) (q (w 0x14f429c81c5005e 0x1c0434688a70c02 0x141454683af0e0a 0x31bc5fd83d107ca) (w 0x94664891d075e 0x25a43ef83091446 0x1174082890b0962 0x22b43a8431580a6))) (q (q (w 0xbf417580d301ca 0x25ac2ee81cf053a 0x332421783910942 0x1a3435384af004a) (w 0x277439388970e5e 0x12c44b487df0612 0x16ee02981051216 0xbcc4e980970505)) (q (w 0x12ac528846918e2 0xb0c28885bb07ca 0x15c22e898d062a 0x25a408287df0612) (w 0x140c0bf80250962 0x14c664890b1446 0x11c42828270804b 0x22ec44b81cf0da6)))) (q (q (q (w 0xe444ee853f0e4e 0x10cc21783090586 0x4141dd87df123a 0x94247845d12d2) (w 0x14c4858cc90962 0x174a029c2dd004b 0x7142c48c571186 0x1a344a682ed0c1a)) (q (w 0x37242ff872f0e52 0x1a4c27e8a6b0612 0x135c0158501078a 0x139c1c7892b082a) (w 0x9c6029802509ca 0x107201bc053006e 0x28ac4b7428380a6 0x9402984e7006e))) (q (q (w 0x29ac3288a7c806f 0xf440ee42f3878a 0x175a0eec3c5085e 0xcf428889dd0d0a) (w 0xbcc2e9858903ba 0x13f453585df1b92 0x105401583c504e2 0x1394273838f1256)) (q (w 0x25bc1418037004a 0x1324217403780a6 0x2bbc28883c714a2 0x14e27284e70ca2) (w 0x942738a2b006d 0x24742058942806f 0x94138c71303bb 0xa0e01b8cc91216))))) (q (q (q (q (w 0x11746c186fd0585 0x135c4c685150506 0x242c66488f912d2 0x2882141c037004a) (w 0x288c2058411123a 0xcf62088cf8862b 0xdc6648025071a 0xa0c27c85131446)) (q (w 0xdc4858cc9095e 0x24742508a0a8507 0x14045118a1911aa 0x242c1418cc9090a) (w 0x242c5f58037004a 0x27821f2c0371992 0x10563988a511466 0x2b4a20ec5010049))) (q (q (w 0x235434983910612 0x25a4082802509fe 0x143c16180371992 0xc5422e84150a0a) (w 0xa0c4858025083a 0x12bc01b8cc907ca 0x242c25880371216 0x4f45364025806e)) (q (w 0x16dc2ac829b0372 0x133420683e917be 0xac0f484a50942 0x145401285030336) (w 0x5c401240379446 0x1dcc1898ad8820b 0x2682141c02b1042 0x66c0bf803f1b1e)))) (q (q (q (w 0xfe41a8889004a 0xa0c4e18ad91016 0x414269835f081a 0xdc1da853b038a) (w 0x1454012850302fe 0x316c40640379446 0xb0e47388828507 0x1fd21f2c10509a5)) (q (w 0xac40d87550506 0xa0e012819b02fe 0x140c01b870b07c9 0xa0a01bc02506ca) (w 0x20443aa87f500e2 0xa0e012819b0056 0xf964408dd90f3d 0x107624b810514d9))) (q (q (w 0x5435d89830d61 0xf441f486c90dc6 0x81c0e7809e802b 0x940cd819902fe) (w 0x202c66b803e840f 0xa0c4e182c3040e 0x940cc817f0056 0xfe012841d06be)) (q (w 0x5fc6168d1f125d 0xfa103c0250332 0x5201fc02506ca 0x5b425284cf17f6) (w 0xfc07f81030946 0xdc5118515004a 0x41451440158a06 0x56281801508ca))))))) (q (q (q (q (q (q (w 0x209201bc0b11609 0xdc27b403f93c6 0x270c51e817f0332 0x140c0158015147e) (w 0xd7c6cb40b1804a 0x22c40128d7511ca 0x13dc26e8a870d3a 0x4141b282fc820b)) (q (w 0x9dc30984dd10d6 0x9456c85b90b0e 0x14f434f894d06aa 0x2a1c35088a70c02) (w 0x73c476410589ee 0x6640bf810482db 0x41601285030336 0x16b430986b91b49))) (q (q (w 0xb0c2c48dac8587 0xa341aa85e90bd6 0x17fc2a6854b0e2e 0x2534453897d0c02) (w 0x22b434f86a10d46 0x270c05881050e1e 0x28fc51e84f70e2e 0x5fc0cc819b002a)) (q (w 0x56012802b0a06 0x2b62058c1910e99 0x162c51141058882 0x54281802502e2) (w 0x2d9425088ae8587 0x290418484ab006e 0x159c51e802b147e 0x229c30089dd0a7a)))) (q (q (q (w 0x1c3c62780378d42 0x66c27b8717020a 0x94281817f0332 0x28fc5208309002a) (w 0x561618a3d0056 0xc240c78037150d 0x28f40158a3f1482 0xac24d8810806f)) (q (w 0xfa669c88368587 0x10764808a050fc9 0xfa420e8ad90e1d 0x24bc2f585e90822) (w 0x135c34f894d0c26 0x1a84453860106aa 0x13c427b818f150e 0xb7451e83091446))) (q (q (w 0xfa600a82c30d26 0xfa401b81050e1d 0x1a4c51e8309031e 0xb7451184f109ee) (w 0x23b200ac0150586 0x117c1fb40378542 0x5425c4105871a 0x292c14680a687d3)) (q (w 0x5fc0cd81ad0ef2 0x29e27d8a4f004a 0x44c0a08ab5133d 0x121c52584d11172) (w 0xfa40cc819b08be 0x284c012802b0a06 0x1e3a0d6c015148e 0x291c50983e9071a))))) (q (q (q (q (w 0xfc3cb43e9802a 0x16427d88551022 0x134408981411172 0x140c23e817f0332) (w 0xe3c52380250056 0x284c0d683e9170e 0x1d3a00ac015148e 0x36da01fc18f0326)) (q (w 0x12845328431012a 0x14442e88a5108d2 0x246465e8025123a 0x2a1a0a0c0150a02) (w 0x6b6015817f1172 0x50401588b900ad 0x5dc6374057802a 0x5b443f43e9804a))) (q (q (w 0xd54530416d903a 0x308c434887d0f3e 0x177c2eb829d02da 0x24b44a688a70bfe) (w 0xddc34e869f0d42 0x128404c82fd1402 0x15c1f4851114a2 0x6640bf84ab002a)) (q (w 0x9428188b90336 0x202a02bc02b0282 0xebc1af80991852 0x253430985871442) (w 0x1a7434f888d0d22 0x13741aa81ad06f2 0x21c444487a70ed2 0x66c0cc801500ae)))) (q (q (q (w 0x50401285031172 0xd9401240578056 0x221c1bc886e8283 0x16742f08a59185a) (w 0x162429f899c82db 0xd5468f87a10f3e 0x28da0b6c16d131e 0xfa601280150e16)) (q (w 0xf443b189830ecd 0x27c3538a1b115a 0x81c4ee8c230e5e 0x22e404983e507d2) (w 0xac0bf81990336 0x81e02b8015004a 0x9451d808d1841 0xfa401f816c87d3))) (q (q (w 0x1a4c26b84f30826 0x2864572802b1172 0x2464281809304e2 0x15c00a802b040e) (w 0x161c0498a2082db 0x1a7c446894d0c26 0x270c1aa81ad06f2 0x66c3d38c730ed2)) (q (w 0x15c00a80250332 0x2224015882110e2 0xd7c41a405782da 0x16244058aed0127) (w 0x2b944468a1b0f4e 0x15c28182711432 0x940b688711112 0x2c43b54057802a)))))) (q (q (q (q (q (w 0x1a7401f83768163 0x160c106825d1162 0x1a4c18a84111402 0x2340bb85030e96) (w 0xeec511843300c6 0x5445c814105fa 0x1d3a0a0c02b004a 0x520b6ca591322)) (q (w 0x28c40a08513067a 0x10cc48e84ab1446 0x15c00a83bb004a 0x5060dc8da680af) (w 0x134c250816f0861 0x284c2818025099a 0x5602b80150052 0xc7c02bc35f00b1))) (q (q (w 0x5be012802b002a 0x140c25c847d1532 0x5bc5098015004a 0x144462981ae802b) (w 0x6b60bb843482df 0x15c0dcc4af0029 0x81e18f80250056 0x9c668f8c2d0c21)) (q (w 0x2daa0a0c1af0281 0x1944427413f827e 0x29c075827f0272 0x1641418a4d09f6) (w 0x5fc015835f06ca 0x29e012819b1496 0x4e63cc84fb0f2d 0x29c141cc251291)))) (q (q (q (w 0x9fc40887791916 0x1645708a4d09f6 0xe24015835f06ca 0x66c52588bd002a) (w 0x1a7a053c0250372 0x2a245438a4f161a 0x22e434983cb031e 0x135c52480150056)) (q (w 0x6e410384e90272 0xc541418854862b 0x20941aa84911266 0x13a427d80eb0272) (w 0x293445c86930586 0xd7c1b2850300b2 0x541c480250056 0x29c0dc88bd040e))) (q (q (w 0xa0e1aa8a04814f 0x29c00a83c50359 0x2640f441ad804a 0x9401583a518a6) (w 0xf92161c0a7002a 0x2a34402431593ba 0xd7c0e2880704be 0x18c1e8850518ae)) (q (w 0xddc34e89811162 0x28042748693007e 0x4f423584d100a6 0xb0c21783ef02de) (w 0x10d4046809914d6 0x22e40538015074a 0x14e01282070056 0x29c10382f30029))))) (q (q (q (q (w 0x1324505416f8372 0xe2c1e28bad14d6 0x14c0dc80a7002a 0x6b42814053840e) (w 0xc54138405380a6 0x7144a688a70a6e 0xddc4c4869f0d42 0xfc500816d013e)) (q (w 0x264031808d0a2a 0xf2c1e2843514d6 0x29c1038015004a 0x13a426b805302de) (w 0x115c0494015840e 0x208444787a701d6 0xac45c801510ca 0x13a402981b9004a))) (q (q (w 0x6b42818693040e 0x542588a46802b 0x181c31f803880a7 0x1a7435080eb0606) (w 0x20443bc88251492 0xdd442688370faa 0x13ec13f83fb07ce 0x1645268a2b06aa)) (q (w 0x12c426981391496 0xd7c1b281710a02 0x6640bf80150056 0xe602980250336) (w 0xac18f84b100ad 0x372a015c015004a 0xe4015850102e2 0x20c2012c015004a)))) (q (q (q (w 0xe63c9882f0506 0x155429a81fd06ad 0x284c28140539982 0x540128057896e) (w 0xd245f840158056 0xae1af8830804b 0x2c2049ca130209 0x63c3c9403f807e)) (q (w 0x363443540998eea 0x29e00a8d4a813f 0x2264435869510a1 0xdd447d869d042e) (w 0x25341a48c148163 0x4e644c869d0c96 0x5b600a81290985 0xa3407283031731))) (q (q (w 0x5fc0ce87750eae 0xd24502416f802a 0x6b61a480a682e3 0x1a7c487894d03c1) (w 0x350c4e28b910d3a 0x215c3bc8ae50626 0x212c25884af0692 0x6e600a84d710a2)) (q (w 0x236c36f86a71b79 0xa543af4207998e 0x4e4058873302e6 0x9dc3dc8a5b0692) (w 0xa543b14271802a 0x4e4058873302e6 0x331c10387bf0692 0x2a3c572827704e2)))))))) (q (q (q (q (q (q (q (w 0x2c600a84d7095e 0x2b943bc818f0f2d 0x331c3674139895e 0x1e6a103c01507aa) (w 0xd2410387b9030a 0x6143d04207842e 0xfac10387bf04e3 0x2a3c5728181052a)) (q (w 0x81e09c84d7095e 0x1b3a161c1890ed5 0xbce00a811f069e 0x1e9c3b586d10f21) (w 0xf541794315802a 0x236c1958a04863f 0x1c0c36e87350aea 0x162454a88d9116a))) (q (q (w 0xd2404f432b802a 0x546a08cae813f 0x104439884f2867b 0xcf21bccb810a1e) (w 0x177c45143bb823e 0xd3c5c8898f0d3a 0x331c19e43e5802a 0x2e421f4c349067b)) (q (w 0x205430a83050d4e 0x22721f5c01510e2 0x107600a8ce501ca 0x2e22220c93508d9) (w 0x117613b8457802a 0x540e7867904c1 0x1a7c348844088db 0x165c4f444418d3a)))) (q (q (q (w 0x11c62dc85b70ac2 0xcaa248c4111441 0x544e4432b87aa 0x126e0c4874c892f) (w 0xd3c1dd44a58316 0x110600a84408777 0xc1e18381cb05d9 0xc7a261c17f0e55)) (q (w 0xc9444287a31ae2 0x13de53d87c0899f 0x110209cc1390371 0xd2418a88ef023e) (w 0x2a3c45c853d04ee 0xde426b83631512 0x11042c48d908373 0xa0445c88ef15ae))) (q (q (w 0x6e41b184cf0692 0x12c426b836502e6 0x6e600a83790272 0x2c609c82070161) (w 0x4e626b81b907d1 0x253404f83630161 0x63c54383eb0d3e 0x21c43be879b0626)) (q (w 0x12c426b83790272 0x12c4510409f9806 0x47c1f240b1895e 0x1e143d18313031e) (w 0xa044864139911a 0xd8c1b281731172 0x4e62588139002a 0xcf20dcc1850585))))) (q (q (q (q (w 0x2c605883490272 0x1e6c189818f1a49 0x104405888710efa 0x12c424284d709e6) (w 0x27e6018015013e 0x22d2058c3d51519 0xa546994139802a 0xb0e1408370840f)) (q (w 0xdda19eccc70661 0x5445043e59172 0x243c34c83b687d3 0x2a1c58e869d101a) (w 0x5426b872d04ee 0x1a643e243eb8626 0x243c42b87a71112 0xddc5d1869d163a))) (q (q (w 0x110600a84d71172 0xfa45d18b1d1aa1 0x541ad872d04ee 0x1dd404c83ea899f) (w 0x20944178793106a 0x6e46e7831487d7 0x2a241ad84cf0a7a 0x121427983eb06be)) (q (w 0x14140584315813e 0x1cd4222898114a2 0x20c41aa8039092e 0xe6412882f0f26) (w 0x1102058c0151515 0x22e40588d1f0502 0x35421f5c35b06be 0x5468f8ba30e42)))) (q (q (q (w 0xbf41f584f28883 0x135c04f803906ba 0x1e2a1f5c31514c6 0xd7c24bc76d031e) (w 0x6e424b44cf8372 0xe426783ea8373 0x12ac26b809f062a 0xc562488a228073)) (q (w 0xfae30a830515e9 0x59a248c015101a 0x234413b87571ac6 0x46c30a88a10aa2) (w 0x209424883630f62 0x26400a879306aa 0x140404f84f30826 0x104e255809f106a))) (q (q (w 0x124630a86a707c9 0x1a9c22088b906e5 0xc541ad80150c2a 0x102c209822905fa) (w 0xde425584f30822 0x104c2678a630072 0xd6c1f588148073 0x27c414801510e2)) (q (w 0x1df204fc0390f36 0xe43cd809f031e 0x27e00a8ac28073 0x1fc23642fd929e) (w 0x1d840e78754862b 0xe6258803886f3 0x13bc2788651071d 0xe6601803887d7)))))) (q (q (q (q (q (w 0x104e208840b0451 0x1242220c0e50f09 0x1ef2248c0150502 0x2bdc17481cf19a2) (w 0x125e00a891f120e 0xae623f84890571 0x11fe43f81cf1039 0x21fc40e83150f81)) (q (w 0x5449c8ce8862b 0x1bc1468970899f 0x5458e44ef802a 0x13ee00a87c889e7) (w 0x5a20b2c01502c9 0x5424a4169802a 0x59e00a8166892b 0x13120b5c01502d5))) (q (q (w 0x5426044c5802a 0x127600a849c8983 0x126224fc015093d 0x542634499802a) (w 0x109e00a8426898f 0x1092214c0150851 0x542114425802a 0x10ae00a842a8847)) (q (w 0x25c227fc01512f1 0x544b04537802a 0x159e00a8a788aa3 0x2bda2c5c0151545) (w 0x5457c459d802a 0x174600a8a768b77 0x247a2e9c0150c29 0x5446c4607802a)))) (q (q (q (w 0x185600a8a948c1b 0x2baa316c0150fdd 0x54566466b802a 0x1a1600a8b2e8cf3) (w 0x18e20b9c01502e5 0x544984639802a 0x1a4e00a87e68d0f 0x76a34cc015152d)) (q (w 0x545cb41db802a 0x1aae00a89988d47 0xd6235cc0151189 0x545634359802a) (w 0x1b4600a8cbe8d9f 0x1d0236fc0151959 0x5467046fd802a 0x1c1600a8c968e03))) (q (q (w 0x19ca0f0c01503c1 0x543884673802a 0x1c4600a8d1c8e1f 0x31aa389c0151a75) (w 0x544a34717802a 0x1b6e00a86da8e53 0x23f23a0c01511b9 0x54676477b802a)) (q (w 0x1e6600a8d448f1f 0x176a390c0150e41 0x5469a45db802a 0x1f5e00a8d588f93) (w 0x22423efc0151679 0x5432247e7802a 0x1fbe00a8d868c8b 0x35f23ffc0151b01))))) (q (q (q (q (w 0x543344805802a 0x201e00a8a448cd3 0x2b02405c01512fd 0x546744827802a) (w 0x1cde17e8736802b 0x5ca448c0e70f0d 0x227603f889786c2 0x16dc579840d1659)) (q (w 0x228656e849c913f 0x13f60a884fd0f5d 0xbca451c4b11751 0x17c46b642f389ba) (w 0x346c2db48ad8fe6 0xd940b948b18b2e 0x22ee49e849e916b 0x332a349c9110d25))) (q (q (w 0x5a245ec165114a 0x1b40b448c380de 0x232e1b287c2918b 0x10a2466cce3112d) (w 0x226c0b348d991ea 0x21e043843491bb 0x59a473c3ef0d75 0x3c08548f58232)) (q (w 0x3044d1410b8012 0x7c412d48f788ea 0x840f88c4491f3 0x97c12e80b90092) (w 0x234433d816902ce 0x119c55348fb859a 0x2b2c1258a9091fb 0x23fe0fd8b328497)))) (q (q (q (w 0xdd247cc8f919f5 0x23ee353837711f6 0x37c08780b702c9 0xbec1a18370816f) (w 0x83c10a8623036a 0x97c12e81c7039a 0x174a485c6a70cf6 0x19540da490d91a2)) (q (w 0x1a9c39a84168cab 0x24461a485d30272 0x232a48cc94d013d 0x222a465c7870312) (w 0x232c40482811a22 0x1d9c0c487c304ee 0x20ca465c7870326 0x4e434e88ef06be))) (q (q (w 0xc4c3c381890f86 0x1e940bf872b111e 0x232e4658787031e 0x29aa48fc2170cd5) (w 0x3943c3492b878a 0x24c64a784c6925f 0x131a499c44d09f5 0x141c4444935889a)) (q (w 0x250e50d819e9273 0x110c1c78acb0de5 0x1bce0318d368887 0x12624a3c3d11269) (w 0x8e4199495b927a 0xd8440e4961847e 0x25a60c48cf292cb 0x2e0a4b6c2a705dd))))))) (q (q (q (q (w 0x1b40b3496f8272 0x25d62058afe92e3 0x1a724bcc44d093d 0x22f4414497f8272) (w 0x64c40547ef8fde 0x10760c4841c9307 0x14924c3c97d0c29 0x39c3bc4397872e)) (q (w 0x263607384989313 0x87a1ddc4dd0775 0x1341ff83df075a 0xcc40b684c7046e) (w 0x1c7431886dd066a 0x5b609485cd0e3e 0x127a19ac18914e1 0x124c21543ad95ba))) (q (q (w 0x27a1ffc6c302d6 0xf6c6a745cb8b96 0x253c26d84d9098e 0x27c050839b0726) (w 0x1a8a1cdc3d50dda 0x15da1edc51d0a2e 0xe6a4c7c1a3034e 0x113437683db06f6)) (q (w 0xf5404f89f1131e 0xf6e08d83588737 0x5ca376c27f07d1 0xd7c3db498f86ba) (w 0x18524c8c0271a02 0x1c0c30a49999472 0x162409c8ac89337 0x267e4db896e933b)))) (q (q (w 0x267a4d0c25705d9 0xa044d1c8131322 0xa044b749ab8ffa 0x10d41f08c2a937b) (w 0x2ec31049bf8866 0xba417682c9138b 0xa1c353868d06e6 0x27264b785d30516)) (q (w 0x26aa310c2c90c41 0x153a4d5c05906ba 0x4e4463454f83f2 0x1832463c5f71296) (w 0xd7402c49dd8d86 0x13bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600871),(8,72846414748459278966317232),(9,8966099522201434030248),(10,10551893420373096783894),(18,4243016880121228558358),(19,14362820694),(20,120410953343179),(21,131952066560058),(24,127008760782983),(27,11437526324480443850790),(28,1094496220117393614),(29,8892398125847945208020),(31,10470162465),(39,129207314800782),(41,9187564043226314096814),(42,13892935819),(43,16711901344),(44,117660227911766),(51,126458200121478),(65,1582191371073917348503010435743750),(67,113812742217867),(73,8966171582546465898696),(76,102265050841121),(79,416),(80,481935743771099215),(83,9150404802557564420126),(88,4026990624),(89,1049465169229701254),(91,86448526531346436739768339),(99,9187577560622870315189),(104,133605830647955),(105,113813010899089),(106,8458230325794783707760594209972250),(107,2028404386284037923462673126735878),(108,136355885252797),(125,118477903405421912725274630),(130,8966171583096624423118),(133,117658348609675),(134,117659959222411),(149,1825580289944514897476308764278790),(156,413),(159,1058466873409265803),(160,1080993112984207494),(162,990912328303599755),(165,981886983952621703),(167,12685099164),(168,117659958239255),(176,8966135553199758000274),(177,2028404384168196360188290884845583),(178,1288047087694594070),(179,1288047087694594062),(180,1288047087694561294),(181,1288046537603203086),(182,19109802617489906538005272892369387551),(183,460562359671187540424050270239),(184,1711429987989159995),(185,1425454),(192,86871888756769),(212,91819019944070),(213,94018043199622),(214,9150404802557497311262),(215,124804368777350),(216,111234457600773039487164461),(217,1094498968963309715),(218,14905419600110310195234),(219,92918531571846),(220,10604478497),(221,99515601338502),(225,194621209362531),(228,2089335797133173826439968242941962),(234,10846928735012546469894),(235,10847144907794660253702),(236,10847144912192706764806),(237,517972787932479526),(238,8634116679520659103951),(240,940939005888303287318314573850),(244,8523413684433464967302),(245,8966198612941531087050),(249,7302553858654636807934968194465862),(256,9187577560622870315190),(258,1040455771018895529),(259,1085494517279613073),(260,16108036281),(261,15637487750),(270,247605539200129040543652315146),(271,10994736874783114616842),(272,10994736881380184383498),(273,1058472916629209118),(275,86867257516055),(276,1062978718233223343),(278,132505379897520),(279,837765199746654346),(280,1053944578930204810),(293,136905372786861),(307,8707921662516351344815),(308,100067437764751),(312,1053928081825472543),(318,13577348635934796931113),(321,1711429987989159965),(327,2271877479334687806636249575604240),(332,132506654679185),(342,11289668611578937106450),(343,11289920813158069854226),(344,11289920815357093109778),(347,1085496166949920910),(348,1094496219781619895),(351,837769598330101906),(352,1089971177462849682),(353,1441214007192518703),(362,927828394320977935),(363,134702188298408),(364,136355885252793),(365,8634058125027780444298),(366,14832853207),(377,409868251980709917),(382,347),(383,123617129618052973334986786),(387,11437526317883373985814),(394,594280738806936846278479700010),(395,614054529363309102598229131288),(398,129207784546474),(399,32342160285471893740666909),(400,1441182670238515217),(401,1414189110826254383),(405,4169446096402129739835),(410,1288077324264357913),(411,65894353330339971014918343),(414,94906506713487256108621874),(421,1414162722278776874),(427,136905372336297),(428,10551785325185745502233),(444,8486322008206566809616),(451,11437526291494759424041),(459,13208337187768711700553),(461,4243233072146943696927),(462,9150639022733872717984),(464,12027664488512367419398),(467,113812943519879),(470,1932092074401251350),(475,12281397278),(477,133596770164765),(484,14698152093),(486,968387733029568659),(487,16108069005),(489,2028466291749516073564784185065478),(493,10551947467966604615705),(494,12175256455500821782538),(495,12175328513094859710474),(498,1441288232414609440),(500,4026925088),(501,1085496168560697501),(507,8634067138824709456076),(511,8701861847966236941350088009269262),(521,1058467422225785007),(522,74962367014719950027464904),(523,63144820470472317848695823777978089506),(526,270246216292581401),(528,117570471193471488694116358),(529,1504246261309063238),(530,12322785372643846045710),(531,1504246261309063182),(532,1504246261309030414),(533,1504245711217672206),(539,968389382498762887),(544,1080925486911315991),(545,75264524664632913168072911),(553,12470404365078758055954),(554,12470512451469814947858),(555,3959816224),(558,11878752288),(566,463901001343385614),(567,1089992620221554834),(568,75264524660099074420359198),(573,355810211233259542),(575,8855473083357954695207),(576,133605831123122),(577,7600878300365559554063),(581,9150679559528632713415),(583,1117025214511374543),(584,1116992770729697312),(586,188022327492678),(587,8486213873437535256623),(588,188022327492630),(589,79167052046352),(590,188022327394326),(591,1540278906820018198),(594,9663946783),(598,16711868620),(607,282270278373146871828672757766),(608,1558296054712647754),(609,16711393313),(610,1558296054712582170),(611,1558295504352788506),(613,133055739748507),(615,195611453197918226425913270294),(624,8634067138824709456011),(630,121510733349021),(631,34155069241896093693952017),(633,66524144861216),(634,856757874586225719177164103711),(635,1080992564033462302),(636,129208120172751),(637,50583642456090),(638,117659959279639),(639,17594266599438),(644,194620672491619),(645,194621209395299),(646,10551929453568162258970),(648,15705358563),(649,16242229475),(650,16242262243),(663,128106460790951),(664,8523418197380820164758),(667,2066251526631850164238),(675,13208413748962376736809),(676,16616688732437931716369072554770653190),(679,2271889873848535090615370587144226),(680,3221487645),(681,13282196226605859799080),(689,1085494518957547689),(690,1540278906819895327),(691,8121114680),(694,1089991520709894349),(709,10551803340134145040406),(713,14905473674646081077292),(716,14765252753),(717,1121528812594897041),(718,30790016974870),(728,93699647046339306086391846),(733,544983387359035417),(741,63779392602162),(744,8121122872),(745,432),(749,16926990841650492131713038),(758,13724918087124272185396),(764,940945655496914586780666634288),(771,420),(772,1121530463808970936),(774,428),(778,424),(779,14351864145614343323654),(780,117570471175457090184601610),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,2312442301262406305528384630046738),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,1094495120404332698),(789,1657386792460615728),(790,4464634531228745654297),(791,3514655),(792,3547451),(793,98968060395688),(795,1117026313418735794),(796,11437765008663691845682),(797,2434178864865653283477311055216692),(799,3449113),(800,3514649),(801,3547417),(802,14206428078128464511811598),(803,3416349),(804,3121439),(808,132506856513737),(809,708163969013848120573620240416),(810,10662668463157113323554),(811,14499591230488700059682),(812,277331515939561726010775109666),(813,14794739135668052885538),(814,3187043),(815,3186983),(816,990912328437547147),(817,3186987),(820,8121024568),(821,32438948806682),(824,1540294300586926102),(825,481918149437308975),(826,1089990971020664967),(827,8929291605748087439565),(828,17594266632214),(829,3547439),(830,8929215044004330725581),(831,3186995),(834,114860719424482289627127837),(835,3959832618),(836,16624574905800796888285198),(838,3547447),(839,963869287847886934),(840,3383611),(841,11621863147636018077725),(842,86441553765684210439553055),(843,1116992773615460380),(844,62129588469840),(845,231455318769768),(849,63779392733266),(850,157783677075488),(851,3547457),(852,8855274911783164182555),(853,32438814507037),(854,3318099),(855,14942313105852063088706),(856,1035908187906162790),(857,15052993570294320398402),(860,66528239034471),(861,1089951383434608754),(863,3383631),(864,27808651550416138681237526),(865,3514703),(866,1085496717980573866),(867,1657386792527921199),(868,1080944184179867760),(870,1558295504352436253),(871,7785513052),(872,86446239585456102966550542),(873,13208413754460270772294),(875,1310813),(876,1292583126337576989),(877,32989308600346),(878,3514715),(879,66528171753532),(881,1116972981198831736),(882,1090000867430719627),(883,16711917725),(886,32988503212049),(887,8707921672962785788108),(888,517970588104056911),(889,113812741644303),(894,32989308665882),(895,3449191),(896,10551803352778528759833),(897,3481963),(898,62129588420650),(899,16711393425),(900,1842027227269890082),(901,9150670556728431042760),(903,62129588273200),(904,62126366777376),(905,517972787932512298),(906,4464630030376420900896),(907,26391433527334),(908,3416435),(909,3449203),(912,544997681010171936),(914,1414180314733232157),(916,463901001410535438),(917,16711418013),(918,132505983885488),(920,133605831188693),(921,10551893412126692425745),(923,481935193209561117),(924,10551947470165694996494),(927,1950089428668301334),(928,188022327369750),(929,132506721845357),(930,282282369181081190045405478946),(931,11437373169657520209951),(932,1085495068377907400),(933,13758627997),(937,792729752825872427),(957,270241818246037521),(967,252227419736555537),(972,409860004838113311),(981,11806461172968749006865),(982,113813078196363),(995,120960977158219),(996,62126433886240),(998,819735405792378934),(1000,837749804301860922),(1003,517946946456313882),(1005,1094504467595583658),(1007,9150675063626592624696),(1009,172627285393434),(1011,66528037625912),(1013,1441184320109936669),(1015,86446239720617418101612566),(1017,9003105606939157643476),(1019,74962367014719950362837190),(1021,12618090908207934595091),(1023,708174245916458614943048925216),(1024,111838699131638170830815314),(1025,2150183023526277184971203076702218),(1026,708167595791243854139286085654),(1027,188030850195478),(1029,30789479956497),(1043,409860003831472150),(1096,1089933787825168407),(1097,196819561537603),(1098,196819561537571),(1099,1499182),(1100,3383583),(1101,2629919),(1102,100610615795727),(1103,596757829582484924594896044208),(1104,235851083202582),(1105,136904634491087),(1106,10551947470165694996502),(1107,3449209),(1108,3088705),(1109,10551929453568162258958),(1110,616567590146571189319584022696),(1111,1094503917638443206),(1112,132506923385005),(1113,1693419988130340967),(1114,1302574),(1115,69823804902845401987997718),(1116,16644489273),(1117,1292580927314640918),(1118,86445058993852977741291542),(1119,3481959),(1120,29922832695026112912244742),(1121,10551893412126692392977),(1122,10551749296938616537105),(1123,7896026185208108482646),(1124,1058466873409683663),(1125,16241279009),(1126,1441252493656293408),(1127,954876934080757899),(1128,3547423),(1129,11142297321521979711530),(1130,113813212414112),(1131,1441214006924009504),(1132,100953866267494516076961806),(1133,12765628834750780792858),(1134,1445673074652561422),(1135,1080949679992578107),(1136,13892698183),(1137,279807395206457740615961870370),(1138,11142315338119512449038),(1139,73148092692946082948235378),(1140,1094477525801844870),(1141,282280554095039643588122443794),(1142,1396182408629731366),(1143,175925820325936),(1144,549957784193497929607120731413282958934050),(1145,122406174417886809864421391),(1146,10551803340134145040398),(1147,16617236416925606785221221818539524102),(1148,411078048925822023393198867443441444667426),(1149,8782530966338077492384473463119886),(1150,8523382168583599734931),(1151,297137347494716231541116469282),(1152,299615645683329272013247643682),(1153,3481935),(1154,127000640020519),(1155,3449143),(1156,11142099159290017587238),(1157,71946493676244855658828510660783128590),(1158,287),(1159,3383643),(1160,299615645351229325294250188834),(1161,3416379),(1162,2580767),(1163,1414224295265525810),(1164,381),(1165,34759975013172765759053838),(1166,127008023109834),(1167,481917599077490714),(1168,990912328437964954),(1169,132506654736553),(1170,3481903),(1171,98967590625448),(1172,120410953302163),(1173,129207314800841),(1174,3383607),(1175,1089933785677684759),(1176,1878051077896093722),(1177,517964540790104090),(1178,12765664862997775466522),(1179,12654984380961251581974),(1180,9150638968851158327395),(1181,3449175),(1182,2810143),(1183,1711427238203187229),(1184,3383639),(1185,7637861869858556444816),(1186,2547999),(1187,12766061192959392145434),(1188,8486430115490425069607),(1189,1117010367546572857),(1190,3416445),(1191,3416411),(1192,118211392684167),(1193,1089970077414260850),(1194,9187528005075795230806),(1195,7637843854910089724038),(1196,837768498281513018),(1197,157785757728790),(1198,990912328639307915),(1199,8486484121853924925523),(1200,1414190210337841178),(1201,1035930179346415677),(1202,131953140301878),(1203,128653330300989),(1204,10551929466763308425241),(1205,13208413754460270542886),(1206,11437499272096353927190),(1207,3758489632),(1208,10551749296938616569873),(1209,8633787858466026315806),(1210,121509928083591),(1211,8892141388778314014750),(1212,12618090910408099020822),(1213,16174882992),(1214,3481969),(1215,321),(1216,3383659),(1217,30789479899153),(1218,127007485706375),(1219,369),(1220,927789357228875799),(1221,8634062630277010899082),(1222,1540278906819698713),(1223,1531950),(1224,14362001441),(1225,8486484158686758821927),(1226,963141229284199191599173033999),(1227,2454431560583041301546289728946210),(1228,59380809154602),(1229,363),(1230,63779258589244),(1231,963817602948661280),(1232,93693817303194937204064271),(1233,117659958689840),(1234,2028404384168011861222355525255174),(1235,2170465435547780508135207559380998),(1236,1116979576859156510),(1237,117659958911062),(1238,226507516444728),(1239,113813010628679),(1240,11142315338119445266446),(1241,1117021357562339383),(1242,175925081931805),(1243,117653516001335),(1244,2914855805465093472273),(1245,1441182120080048145),(1246,62126165450784),(1247,1040451924674601102),(1248,1085496717041270960),(1249,16643465271),(1250,2312442300355490579888528234397719),(1251,9150639005139001606187),(1252,2312474499490454489182211777249312),(1253,990912328639144095),(1254,711635265403674654),(1255,113260167282749),(1256,13208332681418425950255),(1257,118211392708743),(1258,129207784136843),(1259,10884029392041627942946),(1260,118211594018951),(1261,108202661326189092844003375),(1262,335),(1263,117659959418966),(1264,1080993118353596618),(1266,13651108582383788974135),(1267,224307486441571),(1268,810742502202261534),(1269,990912328639144083),(1271,11585073225236054728730),(1272,3416427),(1273,136905372819687),(1274,1094503917571063974),(1275,132506990731465),(1276,1094503917638443174),(1277,16175136877),(1278,123615100291544634567647238),(1279,1058466323049865370),(1280,131953073455153),(1281,131951059410991),(1282,1711429987989159996),(1286,118211393192086),(1287,995415378779332754),(1288,113813010735243),(1289,14832853192),(1290,1802273),(1291,129207314825421),(1292,14832722120),(1294,118211393175753),(1295,120410617782426),(1296,1117025214578606280),(1297,1761484),(1298,968389382498336903),(1299,14765252765),(1301,2040012),(1302,14698127505),(1303,16174129201),(1306,175929981050912),(1313,136353804820680),(1320,1117026313418997970),(1321,4464639043075850993704),(1322,117269494108169190139822114),(1323,73450730012249808406995078),(1325,981870484633411611),(1326,8486321992267675230262),(1327,1035859254067978279),(1331,1053962173465329862),(1332,1094498968963555482),(1333,129207314800838),(1334,986406529988247702),(1335,1711543786435682336),(1336,10551929440923711389721),(1337,119860257620124),(1338,2434178864865948503441732438204450),(1343,2028466290842674116885172300431366),(1344,1099011915513651410),(1345,1292566082363932698),(1346,14315123789751940145186),(1347,175925618802717),(1348,132506856521949),(1350,1630365194696540234),(1352,136905372786864),(1353,1062978718568890507),(1357,16174678121),(1358,16174096433),(1359,13873392827809612955673),(1360,837701420219359255),(1362,981871590654828571),(1363,1040449725517127830),(1364,7637843854910693818512),(1366,262471398731836522570574807046),(1367,145657470096019569166547312004427082432546),(1368,113812742332561),(1369,1099011914909311159),(1371,837769590141607959),(1372,8671005660219757420744),(1373,1085494518957400233),(1374,132506721837201),(1375,1058466322848276625),(1378,1085496716705767594),(1381,136905372827879),(1383,122407096840658888262115334),(1384,2150183021712667094620374800023562),(1386,1121528814071767261),(1387,486439341250773040),(1388,1085497260688998432),(1389,73450914556265487358607560),(1390,3514711),(1391,1612416766616059942),(1393,13208386729564038815782),(1394,14832697501),(1395,14955417426364607916704153666395979791),(1396,108202698242195238399959087),(1399,132506856521932),(1400,11806425144171730042905),(1401,1035945575932575944),(1405,8560329705972183711912),(1407,13893189767),(1408,224308023345251),(1409,16711409821),(1411,14698602656),(1412,1121529913046130869),(1413,1441184319908610073),(1415,8560329705974331457736),(1416,1040455772629491847),(1417,16617114724944771795730637837180223498),(1418,9150666051479267508390),(1419,208914457788445),(1420,616566985978863333128791556303),(1423,8707921672960638042284),(1424,1630427867262050378),(1426,136905372541104),(1427,14765236369),(1428,13758603409),(1429,1058466323184050376),(1432,157783945576480),(1433,297137347494716228791800496162),(1434,1080993118353195178),(1435,1080993118353457354),(1436,14905419600110645796898),(1437,1085496717980852429),(1439,8670960626971927077021),(1440,13892116495),(1441,10551929440373620023313),(1442,777500098112323837167787278395),(1443,544998780857417760),(1444,819754099772031030),(1445,1441218408795824169),(1448,708168201471382084932696539167),(1450,9150639029324163661929),(1451,720663361620238351),(1452,1666456664415027250),(1453,11585037196439035723823),(1454,14020070494803673833564),(1455,1085494518957547718),(1456,16174129257),(1457,132506990485703),(1458,9150679564477508780242),(1459,1094504467595583690),(1460,122105972343534686665277474),(1462,1378133375638200343),(1464,1085496717980950733),(1465,1040449725516931207),(1466,1630361895557636173),(1467,13318999609771288756258),(1468,10552181672741024563231),(1470,1058470172011749515),(1471,127008761258150),(1475,1090000317138518221),(1477,1044962122311319758),(1478,133606435250377),(1479,132506923630797),(1480,175925820325920),(1481,1094495670428213395),(1482,175925820260384),(1485,129758144053347),(1486,1116991675178483832),(1487,130306826453197),(1488,1914087023150121030),(1492,1121522765751042255),(1493,1044962122311327951),(1494,126458200187082),(1495,129207314849999),(1496,1058462474557808840),(1497,8670987639222433071242),(1498,986399382491603098),(1499,1666395090622799925),(1500,9187527987483609186358),(1501,129207784562827),(1502,127007486197961),(1503,1711434386572542012),(1505,15089945614031377539106),(1506,93696068076206599713513494),(1507,1089988765688963158),(1508,282280554205729115229634494482),(1509,13892698187),(1510,13355924648408021327914),(1511,1612398074985767010),(1512,819750800968704143),(1513,127006881923177),(1514,13893189647),(1515,1121529913046376658),(1516,13651113095330339184727),(1517,1094495119531794579),(1518,129206509478030),(1519,132506856521931),(1520,9187564043225576104141),(1521,129206509478086),(1522,1612416773058781222),(1523,73753441168080973772538068),(1524,86441553801713007995387935),(1526,1085496717511073962),(1527,1338782651207984607975840436797446),(1529,13355924648406880313355),(1530,1040455772629557383),(1531,1044962121035997319),(1532,133055538421906),(1533,1117024664487215302),(1534,56221839815635784063762582),(1535,891425031574052344718489354278),(1536,1121530463137489065),(1537,14832820381),(1538,5903674262249538740366),(1539,16309305557),(1540,100067302621214),(1541,124806650757288),(1542,133606435250389),(1543,132506990272683),(1544,12765664862997775114269),(1547,120960977551507),(1548,136905372819688),(1549,544998780790308896),(1550,544998780790112281),(1551,136355885269192),(1552,896304296508899468),(1553,4464621029224211669024),(1554,8966176092743230144716),(1559,1360178899908419598),(1560,86871888076830),(1562,13651113095330338922551),(1563,109411771653782901061181479),(1565,98416425255046),(1566,8966135548799832473746),(1567,1711431637256339501),(1568,1094498968963571890),(1569,120410416455815),(1571,73450582456316567458594962),(1572,13624737952),(1573,1441184319573041169),(1576,1441214007125409839),(1578,986406526230118547),(1580,1040455773166624934),(1582,117659958689849),(1583,69823804979453883109982342),(1584,1058470171944542378),(1586,8855274904080005603375),(1587,129204025663563),(1588,11031603344631304355874),(1590,11437499272096421175334),(1591,127008023109774),(1595,1085496717980590253),(1596,94902890714777104454901799),(1597,1693419988063158328),(1598,247606446115881703097323814922),(1599,581900130410785320858819879050),(1600,1878064273109434418),(1601,1441184319505956881),(1603,1121528813870399654),(1604,13577348635934797389872),(1606,13577348635934797389871),(1607,1121528814205984944),(1608,86865244250142),(1609,100066161795102),(1610,7490215850328657715346),(1612,136905372278929),(1613,8929282601847367581901),(1614,990912328639144093),(1615,539769060099315557196938428422),(1616,1116992770998689846),(1617,13872496542763753201720),(1618,1099011914909573335),(1619,990912328102273181),(1620,1085496717980688557),(1624,73451135930705171090948302),(1625,8486430102296889712670),(1626,1094501713648107550),(1627,1040418382992457758),(1628,11437499272096421175318),(1629,1094495120404078731),(1632,75264524642109965081100456),(1634,117651435413527),(1635,711654509138894875),(1638,963872585442344983),(1639,1035883993079472151),(1641,32342123247850964247633937),(1642,1035926881885814886),(1643,9150620988537844391975),(1644,1094495120403939478),(1645,1094502817254269082),(1646,11437373169657520111647),(1647,3367548648892260790728930442054176270729756678),(1649,1441214007192444960),(1650,1441184869798633497),(1651,11437247068317056942099),(1653,12322888959833724805134),(1656,126454441230369),(1657,86441406191725022686732313),(1659,747805852612901954708832616486),(1662,10847144907794660253719),(1665,8670987648569691291822),(1666,13893156879),(1667,1094495670428459155),(1668,127007485730951),(1669,1914089222441812010),(1670,1058466873409659027),(1671,16174678176),(1672,132502963609745),(1673,129207314800775),(1674,1950089428668399654),(1675,120410415939723),(1676,120410415964299),(1679,131951865233469),(1680,52174511276858908223245567086349860904),(1681,8855419025868774957083),(1683,113813010768017),(1684,1067482318196007054),(1686,10994736881380184383515),(1687,111829881547431942942285874),(1688,435613604170078092141342729563453086040096),(1691,113812742193227),(1694,1010267275345448851108805279782),(1695,487304290122605574901487157182466651111458),(1697,8043708243427744768027),(1699,25233924197),(1700,91276150149420264703877134),(1702,8043744286519219970071),(1705,6863008500583537827867),(1706,1002751380978961247444312219663),(1707,16949685320931284633034605010952142854),(1709,13208332681419566997542),(1710,16616688715104353277841031299877453839),(1711,1080992567254687822),(1712,1117005969499996217),(1714,113813011087375),(1716,128105185681579),(1717,108203104088588605979025455),(1719,1116958684124274711),(1720,8855491099955487432747),(1721,7600896314764337471503),(1724,71032730817082911062605962),(1725,132504910127280),(1727,1022435325195247754),(1729,9150666051479267893455),(1730,8043618171433854951451),(1732,8670987639219748421766),(1733,130304208887976),(1737,1080950782457413665),(1738,136353804779680),(1739,981886983817895994),(1740,8855504637700055998634),(1742,8486484144393913065499),(1743,133606435152087),(1744,1094495670428688586),(1745,1414162721943052317),(1749,1360149213027319846),(1751,133053390143549),(1752,131953677172766),(1753,203417369329699),(1754,119854888337465),(1756,1117026308049682566),(1759,2312442299146564760276648040136722),(1761,8117553796213210980506),(1762,120410416210059),(1763,8966104026351018393747),(1770,113254932422687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a4f1c3050161 0x9dc4d149ed8a7a 0x27b4504c5b9140f 0x26ac4308865178e) (w 0x282e13b85b893db 0x27b64f685551411 0x286e4d588610a26 0x231a514c4ed167d)) (q (w 0x26dc17448c7978e 0x9ec13c88c10552 0x96c293807700fa 0x1a3c0e7846d058a) (w 0x231c432856112aa 0x26ac43088130a7a 0x174c346867b10c6 0x1ff44248615117e))) (q (q (w 0x8944dbca0913be 0x26ac4308059041a 0x218436289b69463 0x26de50d8a311356) (w 0x184c2e0836905d1 0x109c35784030d9e 0x4e439a82551672 0x183436185d30d1a)) (q (w 0x149c23983951346 0x73c1c782c50a52 0x15844aa855f0d1e 0x216c29e88c710ca) (w 0x218440988390fb2 0x185445f88631356 0x267a1cac9df0ffa 0x26dc1ca85b904ee)))) (q (q (q (w 0x1b1442488131322 0xf4418e89ab10c2 0x28c42c085870b0a 0x255443243959436) (w 0x204c29e88c71ad6 0x22fc3fe88631356 0x217c50489df0c2a 0xe564d58861072a)) (q (w 0x11ce4d58a0910c1 0x157e176835f09f9 0x1b164d589ed10c1 0x35ac4cfc6ff0c0d) (w 0x59a42fc86310be 0x5924dbc46d1a5a 0x1e44798acf01da 0x198c55887b7136e))) (q (q (w 0x1a3c1628b39150a 0x9e42db875d0b2e 0x15844d1827704fe 0x1f6442d88c710ca) (w 0x16419289911072 0x29ac42c88d10ad6 0x185445f85290722 0x14f442f85d3072a)) (q (w 0x217440981cf08e6 0x21844ef87fd0d8a 0xf544cc43959356 0x13fc6aa859c88e7) (w 0x28d41f28b390cf2 0x742f584be87cb 0xbac17685fd0086 0x24b4453816502d2))))) (q (q (q (q (w 0xf9434e86a11132 0xd743db87fd09fa 0x20e43ec885b06be 0x16f419288131322) (w 0x219429e8059072a 0x31742af43959296 0x204c0e785d30d1a 0x26ac1ca895500b2)) (q (w 0x174a02cc059131e 0x16e443043959a2a 0x16650380591356 0x184a1f2c3d5098d) (w 0xce42ec455f9232 0x165e49286148673 0x11400d82131349 0x18bc33c81670666))) (q (q (w 0x1a3e04f89130c1a 0x1b1634e8727153d 0x1d7621d84390d65 0xe643ecc8a10c19) (w 0x8ec16889a48ffb 0x2dc08781f70032 0x43e0b4811106ee 0x1b3a0fbc3490abd)) (q (w 0xf1450c42d18bc2 0x21fa2afc433086a 0x325426848138a0e 0x6143f544cd899a) (w 0x43e087837290b3 0x1b2242ec1890f09 0x15da42fc101020e 0xc1441a48659336)))) (q (q (q (w 0x21b40948830918f 0x19ae153866a9297 0x12721edc6d907b5 0x210236cc0eb126e) (w 0x24de1be83810ae2 0xd8440f83050cd1 0x22024aac88f0a7e 0x2206047895518de)) (q (w 0x21ba4aac08f18dd 0x1e1c1f080e5104e 0x232c4408433095a 0x20cc1b0881f011e) (w 0x22061b287c306ba 0x154124857b0461 0xebc059805584ea 0x10cc21a85b90b6e))) (q (q (w 0x2204445829513a6 0x2ce047836106ba 0x221c26884d702e1 0x21bc24f804f088a) (w 0x14345f480f70226 0xd841b2881f0f86 0x5c621a83911196 0xd24118cce50f0d)) (q (w 0x2206181878684eb 0x207c2e986a71722 0x218a4ccc8cb06c6 0x232c23d88910962) (w 0x8c2448c9990f86 0x207c1a481390d3a 0x1f0c448880906c2 0x165422142319332)))))) (q (q (q (q (q (w 0x183c23c85ec8887 0x4e439a834903ee 0xd7c4cc88328bdb 0x232c6d783e89123) (w 0x23c0b888629333 0x18642ce40b38166 0xdcc1a183290c3e 0x21e442281251102)) (q (w 0x22443e188cb0fda 0x6d20b8c1390d3a 0x35c31183310686 0x59c07680f300ea) (w 0x174c31888d10cf2 0x2cc42a81711337 0x183439a88d115ba 0x21e442281390ba6))) (q (q (w 0x22443e188cb0fda 0x21ba059c361103e 0x22443e18129009e 0x2024059876682e3) (w 0xa2c140828d050e 0x152059c8331332 0x16dc21984350a5e 0xd8414a808f0b72)) (q (w 0x1543cc817280ab 0x1f0c41980b31116 0x1ce2297c8cb1122 0x46406a4999921a) (w 0x1e940a7869f05f2 0x135c2768b9515ae 0x254c60b82770b0e 0xa6435d85b90b66)))) (q (q (q (w 0x22c1d2852d1162 0x13c53583ed0a26 0x22443e188cb1af2 0x35668c80551066) (w 0x108454283431a61 0x59c13c827b0042 0x85c47284ff04c2 0x234433d81390d3a)) (q (w 0x16da0a7c5d30c62 0xf442ba858708ba 0x27c40a780630866 0x3544438217013e) (w 0xd9c16f852f10de 0x21e4422805502e6 0x22443e188cb0fda 0x356059888b1066))) (q (q (w 0x1b40a7c2df029d 0x59a14cc17306ce 0xbec18083450a92 0x25bc1f488d101e6) (w 0x239a22ec5d309fe 0x29b44a8843308ce 0x59c431886f0226 0x234406e80f70e72)) (q (w 0x1f0c46585d309fe 0xd0c30f452f9122 0x1aee0af86190662 0x19e42ce842114a9) (w 0x174c31880d70d76 0xa141a283e88d77 0x4e434e89bb0d76 0x2114297806500d2))))) (q (q (q (q (w 0x1f0c46587ed10f2 0x10840b3452f9122 0x174c27f88d101e6 0xdcc14283430c3e) (w 0x1fb443c884506ee 0x232c4dd88910f86 0x25fc1b0881f1102 0xd8440f852f00c6)) (q (w 0x21e442288870532 0x22443e188cb0fda 0xa6606a87671066 0x2d8c2c383490c25) (w 0x134c5da84d7085e 0x44c08c83ed0f4a 0x232c39c816710de 0x1a7444c88910f86))) (q (q (w 0x207a297c69f129a 0x20240b28361125e 0x14bc031806d02e2 0x1f0c465869d1132) (w 0x8ac2c241719122 0x24340b3422b87e2 0x232c64181728a5f 0x9d440f47399066)) (q (w 0xa640b8873906c2 0x22443e180d50ece 0x356059888b1066 0x2e441828231111d) (w 0x207c09c88cb0d3a 0x13420b8c85506c2 0x25ec4e084ed08fa 0x21bc08981190f4a)))) (q (q (q (w 0x23ec34a816704ee 0x5cc03f85d311a2 0x1fb443c884502e2 0x222c44887c31196) (w 0x53c1b3417190aa 0x21ba0a7c25100fe 0x11cc2ba81130f8e 0x8ec11a823d0666)) (q (w 0x27c4f885d30c62 0x9d60fa8b908463 0xc0403a807b0d75 0xdd41bb845d068a) (w 0x266a14cc1390d3a 0xa6409c869d04ea 0x1fb446588910f86 0x134a13ac84510f2))) (q (q (w 0x44c094886f1af6 0x9dc396823104ea 0x232c44887c30532 0x8c642288790fda) (w 0xfdc437892f1149 0x174c468848508fa 0x232c44887c3103e 0x9dc4458231045a)) (q (w 0x20241b0881f0532 0x232c44887c3029e 0x221c42288790fda 0x35442a80b302e2) (w 0x23741ba40b39066 0x53e072882681ab 0x5c618180e50a6d 0x8b618181890bb5))))))) (q (q (q (q (q (q (w 0xbb2118c07f0855 0x62c46242758606 0xa46148863287ef 0x25e222ec2810c55) (w 0x347c1ba44738732 0x176e140885288fb 0x23fa315c07f0f79 0x17c4304472d8786)) (q (w 0x23cc27f43198632 0x2a4443b81b50e73 0x69413b81730502 0x1f1e07382c703ea) (w 0x1fb627f89950cf1 0x23c21a83910939 0xa343aa87ed1022 0x2a44340881d055a))) (q (q (w 0xd8440b865b0c3e 0x7d40d282770f8e 0x39c1818741058e 0x6d439c81728cb7) (w 0x196c410887b06c2 0x1d0416381f5034a 0x196e181831301ce 0xd844108a911039)) (q (w 0x196c143827902e6 0x196e13b83130606 0x16a61df83c10b51 0x6aa39cc0eb0939) (w 0x37543da41ab819e 0x1fb618187828f8f 0x1442419c1890f05 0x14c662084650a62)))) (q (q (q (w 0x35c2043c08712ad 0x24f424e48458502 0x19de208867690ab 0xc7a270c95d09c1) (w 0x6240b8431f89ba 0x1ffe6c987fe82e3 0x153a431c1a315a1 0xc2436c454f8a32)) (q (w 0x21e00480868db3 0x13ba437c37f11ed 0x17dc3ef44ef8316 0x1b413f80d48fbf) (w 0x4ac02188aa81ab 0x221e4e687ae9103 0x31ba447c2790a9d 0x30fa448cc5f0062))) (q (q (w 0x18bc3ff434d869a 0x231648c86108fff 0x16542db8d690b65 0x39440a48dd863a) (w 0xc4c41a48e78efa 0xc242e848f78eea 0x212c094882491ff 0x4a41f2492f8f6a)) (q (w 0x1b446c2816687cb 0x11a415e85dc8da3 0x24f616384be857b 0x1f124a9c2ef05da) (w 0x231c4064957910e 0x2074182888c918f 0x1ef465187c492bb 0x25ee66386da92f3))))) (q (q (q (q (w 0x1e043b981cf0729 0x26561828b90872b 0x2044412814f0ef1 0x1d424cdc7b51096) (w 0x214a4d1c7c1051a 0x1e4a4d2c7c100fe 0xa424d5c34906aa 0xe6424a42918526)) (q (w 0x134c23784d48527 0x181c37f852a88df 0x2706031846c936f 0x27362bf8d8b0b09) (w 0x277e5398c491a4d 0x1e024f6c4af1441 0x3dc3de4a0781d6 0x12143a44a099032))) (q (q (w 0x12645038818890b 0x111424c42938526 0x31e2f880c68e93 0x28041f445f1939a) (w 0x29bc11e861e940f 0xdd41b981f50c26 0x28c611a88629437 0x28ce198832f0092)) (q (w 0xe475800310c5 0x28de3b683130f89 0xe8e1d187ad1439 0x343a3d6cb291445) (w 0x5cc047826b033e 0x28e44d183e89473 0x5cc04783550302 0x2a1a0c0cae50f16)))) (q (q (q (w 0xa0a51cc78b0372 0x135c3e082839232 0x121251dcae50f16 0x32d451d8a3d8aaa) (w 0x253434283b6947f 0x1a7434f8691121e 0x28f43e081b9119a 0x284c3dc8a3f0f86)) (q (w 0x1a46572878b06aa 0x1a9c3b683131471 0x28fe1aa8bbf0e7a 0xdc2348c691146d) (w 0x253434e8613145e 0x28e2517c09f0272 0x1a46572869112fe 0x255c30885df0c11))) (q (q (w 0x27c517894d05f2 0x1e2c26b83551476 0xbe665a869115ca 0x25ec39a894f03c1) (w 0x18266638139013e 0x1efa517c3bb0f61 0x2b943c584d70506 0xd5436f42838f82)) (q (w 0xbe43e184d70f8a 0x30c251ccae50f16 0xb841b84a3b95ca 0x8342e68dab0502) (w 0x8a42c1850502e6 0x1ebc26083d113c2 0x1ec438c867b0d3a 0x1ee404f894f0d0a)))))) (q (q (q (q (q (w 0x1e2c2e986311426 0x184c2c387c315ca 0xa0c09c87351476 0x135c3e0869105f2) (w 0x28ee25880588453 0x1ee451c8229089a 0x1a4417c87c31426 0x135c36f87c28453)) (q (w 0x8a417c8a3d0f8a 0xbe6226862c8453 0x2b943c583550451 0x135c51f87c48453) (w 0x1a463e18ae50f16 0x135c51cc5df1189 0x28f6572878b06aa 0x1edc3788bad0f69))) (q (q (w 0x284c3dc84b11432 0x1a443e182290f7a 0x1bc65d086148d23 0x14f465987c38a0a) (w 0x2f9c5c78ab90afe 0x284c1c684110816 0x12c43db86910f7a 0x23122bfca2b0452)) (q (w 0x135c2bf85df06aa 0x2c5a2bfcae50f16 0x1cd43c58a210b0e 0x2b94114857f0272) (w 0x60421a457f89ae 0x1b4c2938391039e 0xd6c29f85050f5e 0xeec3e284150f62)))) (q (q (q (w 0x284c3dc80390962 0x8a43de8ae50f16 0x15fc3e08615117e 0x263c3d841818d22) (w 0x1f142828200882b 0x254a462c96b0a56 0x73c462839f0926 0x1ec415c87af082a)) (q (w 0x13042628cc7023a 0x1ecc55c8af307a2 0x1e2c50987b909ae 0x183436e85bd15ca) (w 0x174c34682290f7a 0x15fc3e08615117e 0x6043db8a3d0d22 0xb7c0e788c4823b))) (q (q (w 0x28bc19283b6873f 0x284c3dc839f0f5e 0x8a43de8ae50f16 0x15fc3e08615117e) (w 0xe3a1cfc691147a 0xeec3d884130572 0x131402680d68573 0x25ec19e893f12c2)) (q (w 0xd743d8834f198e 0x1ebc46281cb03a6 0x32cc1cf81730572 0x1ecc0c087b7023a) (w 0x284c3dc84d70f76 0x183436e8ae50f16 0x4e439a82290f7a 0x185445f85d30c62))))) (q (q (q (q (w 0x28f4348857f0f82 0x109a08ec57f0506 0x331c3c9418187aa 0x8a652d88290236) (w 0xffa141c3470f2d 0x85c36d42b98c5e 0xede6a98814873f 0x280c3b2818b11f5)) (q (w 0xffe3f488771086 0x24c2209c9690f09 0xf5404f860d0572 0x2e3c51142b980fe) (w 0x109e0058a56882b 0x187a249c3130ed5 0xbec1808a851212 0x85403b846c8983))) (q (q (w 0x1a460788ce68aff 0xff61fe84050ae1 0x10160fd81f10a4d 0xe3a1c6c38d0885) (w 0x243447a4443964a 0x242628780d0918b 0x1c5c34e82e111dd 0xd2410b81390ce6)) (q (w 0x20bc283882c9263 0x254e52e881a927f 0xe3a4b0c21711a5 0x289a495cbaf1256) (w 0x1bec2a94a2795ca 0x28f6361842a945f 0x181c2b786ff13b5 0xe644ee842b08da)))) (q (q (q (w 0x290645c82ec947f 0x2762522c66f0441 0x24340b549d988ca 0x323c0fe8cc082d7) (w 0xbfc334490d990e 0x22fc293850b0dd6 0x22e42b342ff8c2a 0x29260c78780948f)) (q (w 0x292e6068b8d071d 0x131a526c53d179d 0x261c2d74a4f8252 0x9fc03688fa930f) (w 0x295e1aa879e94ab 0x219c43c8bd910b5 0x25e242dc51d0a2e 0x1b43e048799352))) (q (q (w 0x6243e249798eca 0x9dc38b4a598f12 0xf8c5d94a5b841a 0x298652a85d294bb) (w 0x9e4585854914e1 0x21dc3f487c104f6 0x1f241f487851086 0x2fda531c5d30d4e)) (q (w 0x2b7424c4a658aaa 0x29e66218a2a94ef 0x36c0ab8341140d 0x52c1b082f70566) (w 0x25d425a8a7906b6 0xd8c46a819f02fe 0x34240058a650412 0x79c5158aff081e)))))))) (q (q (q (q (q (q (q (w 0x26140168bf70766 0x14545f18a2a805b 0xb61d98bf5005a 0x36e5c8889b1149) (w 0x18bc11487071009 0x2ae20a5c60d0cf2 0x9dc592889f096a 0x5c1a48b9514c6)) (q (w 0x174c353860d0c5e 0xd840b98027005a 0x33340a587b0805b 0xb61b08173005a) (w 0x5fc0a5c72b0371 0x12c41b1802d0413 0x21a2016c35b14f2 0x28921d9c7bd0f32))) (q (q (w 0xfc45494805820e 0x1acc2f485d0913f 0x4e434e83710e12 0x4e438685ab0a96) (w 0x281e4d580b091ab 0x28961b885a50c1d 0x1c9a478c2c711e1 0x124c2b34a638272)) (q (w 0x36642c044938f4e 0x205c407868e94cb 0xb1c0d180bb05c6 0x1b6c37e86790512) (w 0x29e61a484570162 0x216097808502f9 0x4be0f484a71879 0x360068c0b190d)))) (q (q (q (w 0x316462f8bd112a1 0x7745c68a18894f 0x286601c83af085e 0x22c42db8267045d) (w 0x29ee56283e30b2a 0x1f92042c1970109 0x29f60d181a7179a 0x17042f6c7230bd9)) (q (w 0xd2c2b986871786 0x18c430a87030b12 0x1c8e1a4899d0ba6 0xbaa2f6cbc30bd9) (w 0xa7c5c886fd02b6 0x174c34686a705f6 0x4a42714a8b8692 0x1b8415389ef1b46))) (q (q (w 0x174c3188bc30bda 0x2a2c0fb84030692 0x170431d85aa89c7 0xd2c2b986870e46) (w 0x18c430a870312fa 0xd244ce84790ba6 0x18ee2c481f70806 0x100c31d83c3155d)) (q (w 0x23bc38785ab0602 0x174c353861512fa 0x7dc1a4899d08f2 0x360c013463b8b12) (w 0x16fc211849510ae 0x125656e86c30ade 0x188c214801b0939 0x12f406083dd08a6))))) (q (q (q (q (w 0x220c24a85cd151a 0x1fc435983c10a82 0x2b74361887b108e 0x1c6430a87030c1a) (w 0x267423c85a1013e 0x86c2c481f70692 0x86e36586bd106a 0xe145ba85071665)) (q (w 0x185438185a70436 0x16242f68bc303ee 0x1fc414381b5106a 0x1f1210dc87b0516) (w 0x1a64271838586ca 0xa9c4f785150436 0x1c8c2f681730b7a 0x211c3f8863b0502))) (q (q (w 0x11e42e9863110f6 0x16240fb8349133a 0x271a0fbc8351112 0x7dc1a58a8b070a) (w 0x7de41a85d30c62 0x5a40b280690841 0x136422380a08437 0xe1658585488143)) (q (w 0x4421eec35d0165 0x39400a40a5814a 0x207c1ad80b28853 0x9ec187896e8167) (w 0x64c4058808861f 0x2ca24ac7670f0e 0x1e1c24a80b38606 0x12f64de888a892b)))) (q (q (q (w 0x2a1a271c8cb12dd 0x232c0ce87a512fe 0x138c13b8d0f092a 0x2cc4658809097a) (w 0x2f426340b38f0e 0x183436e81230cf2 0x17e02f83f8892b 0x39433c832905d5)) (q (w 0x2ca25ec5d30d1a 0xc2417640b387ba 0x267416780b087bb 0x1672271cbc30e12) (w 0xca633c80b10652 0x230a2a4c3611171 0x22040b2456f830e 0x16fe2f086b88b4f))) (q (q (w 0x1f0c528463b8f12 0x1e0429f863b0166 0x2f8c48e83910942 0x1e242558a2307c6) (w 0x225a31dc7790962 0xefc4b588b904a6 0x7d411a81b50d5e 0x16ac2ba82cf0bd2)) (q (w 0x162435c87e70d32 0x1dfc3bb876f0a7e 0x22fc09c870d07f6 0x1e243c186150e06) (w 0xefe51183d10962 0x10341df8a210f09 0x1e0451184af0962 0x12c4255848a877f)))))) (q (q (q (q (q (w 0x14443bc83bf085e 0xb3411b8996877f 0x1c0c2fd860f0ae6 0x185423a87270e6a) (w 0x159c16886a30272 0x1dbc51085870bc2 0x141c3c483fb0eee 0x16fc3c2448b8f02)) (q (w 0x1e041df80b30916 0x288c2588789095e 0x23ec0b943bf8f06 0x5fc0bb826b0eda) (w 0x1dbc008850304ee 0x18c205877f0eee 0x24741f085d318de 0x9ae5118779077e))) (q (q (w 0x9ac3c28b2117f5 0x1e0c25886150e06 0xefc48e83d1075e 0x18ec3c2426b8ef2) (w 0x12c43bc826b091e 0xd84646817284d7 0xd8445c8668877f 0x2854611440b8f12)) (q (w 0x261c2f4875c8917 0x1ddc3b787090d72 0x18ee140853f0efe 0x1a9c31d8a1506e9) (w 0xa0424583110ba6 0x1e2429f840b02e6 0x9ac20c80390962 0x2ca205c7811b3e)))) (q (q (q (w 0x1e0420587890b7e 0x16544f6440b8962 0x12c420587850917 0x13cc3b9440b9446) (w 0x90c1328b1f06b6 0x9dc2ca850f0fb6 0x298c2fd424382fe 0x16fe05982658bc2)) (q (w 0x12c43c485030486 0x16542db8b8f0a7a 0x16fa121c40b1446 0x14f41218a131432) (w 0x1e2451184af171e 0x2002121c40b0962 0x240430f844b0cba 0x1aca11fc5e1047e))) (q (q (w 0x8fc16884d90e12 0x1dfc3bb876f059a 0x152c0fd86070e36 0x240435788f0847f) (w 0x184430784d90b22 0x1dfc3bb876f047e 0x1c6c09c87350bc2 0x8fe2a581fb0c0e)) (q (w 0x12842e3850517f5 0x8fc3be8a17088a 0x181c393871b0bf6 0x2cc2f085670272) (w 0x147c2b58a2307f6 0x1e1425887890816 0x12845b2423f8486 0x12bc258823f0fee))))) (q (q (q (q (w 0x8fe121840b0956 0x51423283391315 0x1d342528a54828b 0x1dbc39b876b0f5a) (w 0xd743b8877f0eee 0x1e0c2e9835f0eda 0x512121c26b047e 0x177c121877d1426)) (q (w 0x22e42b380b30ba2 0x1e2451184af06b6 0x9ac11f84190962 0x90e2328b44828b) (w 0x183c29e89fb0f09 0x2ca168c5fb133a 0xb442ef85e10486 0x284c3ba84b10f12))) (q (q (w 0x1c9c2e98631095e 0x1e0c0a281390e6a 0x5143ba8349047e 0x1dac3d6874c8487) (w 0x9ac10b831f1372 0xb461a4823f0f06 0xd8418fc8b90161 0x1dd41a482d102e6)) (q (w 0x12c4121877d028a 0x1b7a19cc50302fe 0x28643b580b3069e 0x12bc19c84d715ca) (w 0x5143ba84b10f12 0x2f0c64441458486 0x1c3416785e90d66 0x4e433486b90876)))) (q (q (q (w 0x1ddc3b785890d32 0x1e0c51183fb0efe 0x1e2429f823f04d6 0x1e140a287810962) (w 0xd2423a86108487 0xd342e482a3132e 0x1c9c39a871b0bf6 0x178409c86070d46)) (q (w 0x1ddc3b780b30a0e 0xb3e3c4878107f6 0xd24307858713d9 0x1dd409c87350486) (w 0x5ca121c4b1028a 0x5fc1688b910a92 0x32943be80390a06 0x174c35382430bbe))) (q (q (w 0x1dd416785110832 0x8fc3c1826b028a 0x1742121c4b11446 0x90c3c4835b1172) (w 0x22e41ca426b8962 0x175c1ae829d0ee2 0x177c2f080b31566 0x514288824304d6)) (q (w 0x5162588789047e 0x1b5a11fc27f0e99 0xeec059424382fe 0xa340c5845684d7) (w 0xb463888774859f 0x2ca19cc8630665 0xe561c8834d93ea 0xeee36d836d0e2d))))))) (q (q (q (q (q (q (w 0x3082042c10d0109 0x31b2030c43500c2 0x1a1a086c2a718f2 0x3104059440b854e) (w 0x1d5403788108897 0x1e14075881c8a93 0x18ee07281448b7f 0x1bd45ff469989fa)) (q (w 0x1ae61c88d368d5f 0x2ca2eec5dd0165 0x17142ee40938126 0x162370c4450a0a) (w 0x18ec662472381ee 0x109e21380b28ebb 0x20c446f8d9307d1 0x16bc1b786688ecf))) (q (q (w 0x4e4386854b0876 0xc4447185f88877 0x14ba2d7c371061a 0x1e64412477180fe) (w 0x1ec23c3c7711096 0x126c3a847a591de 0x64c0c5876c8937 0x684344449b8936)) (q (w 0x2212344c1a3034a 0x178435147c396aa 0x4a43f14801889a 0x136c2c786ce8fc7) (w 0x2d942f98a8089b7 0xa9c17d8a328b1f 0x1f6c05945f383ea 0x31e28780c68d9f)))) (q (q (q (w 0x2ca232c4650165 0xad405942b38566 0x175e2eb80b2856b 0x2ca2eac5d50165) (w 0x143c05945d98bb2 0x1f6e47480b28a1f 0x2ca28ac5bd0a29 0x16f416045cf8b9e)) (q (w 0x116e22d80b28583 0x2ca22fc45f0165 0x11ac059446388c6 0x11a623480b288d7) (w 0x2ca2f7c5ef0165 0x16f437242bb8576 0x18a631480b28dcb 0x2ca289c5bd0a25))) (q (q (w 0x2944059480994d2 0x22065b280b2903f 0x2ca445c8af0165 0x120405947318e62) (w 0x22be5b380b28903 0x2ca465cb450165 0x2f6c05947f38fe6 0x23a62de8b8691c7)) (q (w 0x2ca3fbc7f70165 0x2e4c05948f1980e 0x25ae62380b29203 0x2ca100c2010165) (w 0x309405941eb83d6 0x132e2de84ca9317 0x2ca31bc6370165 0x2acc05949b995b6))))) (q (q (q (q (w 0x27d661e80b293db 0x2ca4fdccbb0165 0x33640594a1799b6 0x294658480b29433) (w 0x15b20b0c1610165 0x341c059456d8b7a 0x1f7e2de87de94c7 0x326a534cd9f0165)) (q (w 0x6cc0594a818b7a 0x19de2de86768367 0x2ca33ac5bd0ce9 0x371c0594a8b9b72) (w 0x34606880b2951f 0x2ca01cc0390165 0x36840594105820a 0x4e00980b29527))) (q (q (w 0x2ca456c8ad0165 0x16f433e49f993f2 0xc6618c80b28cfb 0x2ca54ac5bd17f1) (w 0x2f5c05945318a62 0x11be2de846e952f 0x2ca15ec2bd0165 0x2e3405945f18be2)) (q (w 0x242648480b29533 0x216a525ca4b0165 0x4bc05945bd8b7a 0x216e4ec80b2825f) (w 0x2ca4ecccb10165 0x31c059458f8b1e 0x31e46f88308167 0xcca551c3030161)))) (q (q (q (w 0x47c26e834f03c2 0x7863498724823f 0x25ba349c3030ee9 0x141c68547259172) (w 0x14445284aab8c2a 0xb4c2e54aaf8632 0x174c31882a316b6 0x16b439685aa85a7)) (q (w 0x20b46b5880c8b5b 0xa9c2ce472d905e 0x1e1440e83031567 0x247e153891e956b) (w 0x2b062ec85df0ba1 0x12c4561ca471041 0x2b1e1af880c958b 0x20743558b0b1785))) (q (q (w 0x1acc4e58acb101a 0x1ff41c987af1032 0x19f408988110cf2 0x1f2c40b84d10cee) (w 0x1f6409c869d101e 0xfec24c8449088a 0x28ac2738773031e 0x183456e8671102a)) (q (w 0x19f63c88ac500b2 0x20644a981d517fd 0x195c548865f0dee 0xa14185881d0c3e) (w 0x9dc146828904fe 0x63c3aa8551150e 0x205c27388e90b32 0x4e434e87910f96)))))) (q (q (q (q (q (w 0x7562fb86070dfe 0x75440a8685158d 0x28ac3b984fd01d2 0x4e439a87910cfa) (w 0x174c318860d0dba 0x7565618ac500b2 0x291a144c35f0f5d 0x370c408430b8bee)) (q (w 0x1d545a1856f0226 0x126440a84450e0e 0x18343178add0ce2 0x1640a884f10ee6) (w 0xc2c41084b11456 0xf22185c7af03aa 0x24ec30344e78332 0x2b0a33ec67109e3))) (q (q (w 0x75418581990e56 0x1dcc0c7879083ab 0x1bde06785d88617 0x2b1a3ecc29d0bb1) (w 0x1dcc0c487af11de 0x184c3a1881c9397 0x272c13b836d082e 0x203c3e588171172)) (q (w 0x4e434e87351042 0x2b941de83cb096e 0xc2e1858a1509ae 0x29c409388b9021d) (w 0x203c3e5881701ce 0x13f427f43cb8616 0xa261e58288882f 0x29fc2158b570989)))) (q (q (q (w 0x111c22780dd01d2 0xa4c1cc87fd0f5e 0x1dcc3e588170796 0x18bc09c863d0d3a) (w 0x183436e8add0d86 0x105c3d740e99032 0x204421a8ab100c6 0x1641858a4b01d2)) (q (w 0x1ebc27e88268527 0x194440e43cb8616 0x349c40880e90656 0x1641e5808507f2) (w 0x13a440a82931036 0x135c6ca83bd078a 0x1cac59481d50a06 0x1dca042c19d0f5a))) (q (q (w 0x18f434e80590512 0x2054306862f0272 0x1eb4395850309d2 0x216042880d033a) (w 0x2c2074c8b91721 0x203418582898692 0xd7440587f48527 0x22e414987550616)) (q (w 0x1e3c4c74293810a 0xef660487f48657 0xa4a1e5c1130a5d 0x2052223c1990e56) (w 0x14be08981291242 0x1d5422382cf0f5d 0x2486406881d010a 0x2142a4830b082d))))) (q (q (q (q (w 0x105e25884470f5e 0x29e440d84b10719 0x1cac51585010a5e 0x2143aa8921082e) (w 0x203422387af0616 0x29843fa42938526 0x203c3e5881706ba 0x2143aa830b0526)) (q (w 0x329a042c4470f5e 0xb842e4441787ce 0x14065b18b5e888f 0x14be66e8c6d0f61) (w 0x34fa2a4c3470161 0xc0c3c047f584f6 0x61408d87709243 0xbac67e82e89397))) (q (q (w 0x29fe34685d2948f 0x432558c3630615 0x256c0b44ac386da 0x3440658a1892b7) (w 0x207a068c96b0896 0x25ae47884650962 0xed4562ca690a21 0x2b1e4b584650952)) (q (w 0xc2c08186790f5d 0x13440898ac701ba 0x168c3014ac788ca 0x260445384230ae2) (w 0x1fac34e86a10d7e 0x207425888211172 0xee440d852d0b66 0x2e7c1f083e71022)))) (q (q (q (w 0xf142ef8487071e 0x12a43c885d90722 0x32448080cf101a 0x16c56387cd14c6) (w 0xc2c54984d107a2 0x16e4b5850508ca 0x16a1dcc5df0fb1 0xf160a8805b85ba)) (q (w 0x108e22484790d45 0x18b21cbc3c3072d 0x1c6c30343c38bc2 0x121e18283728893) (w 0xdc2296c44d0b95 0x28121b8c5d30d4e 0x162455545a39232 0x18b611c82208c07))) (q (q (w 0x225a350c4e91939 0x13c424c46bf8e22 0xe8c467842e8fb3 0x233e4de88308747) (w 0x208a1d6c3ad0c19 0x255c4de491986ba 0x1324507496b8f82 0x283e181896e9303)) (q (w 0xf72563c3910759 0x11e453a43dd81d6 0x26742d180b107d2 0x19e250806694eb) (w 0x203a564c2e512dd 0x27741184acd86b6 0x5cc10b886493bb 0x208c568c38106fa))))))))) (q (q (q (q (q (q (q (q (w 0x2b5e1af87b295a7 0x2b2a56dcbe10959 0x27c4f889370b0e 0x14f43344ae18ad6) (w 0x2b8442383050b66 0x27c4f889370b0e 0x3ac3bb4ae18ad6 0x201e41c880715cb)) (q (w 0x1c7456e8ae50e81 0xdfc1c082a70b9a 0x2bae1b287b28e3b 0x1b54468858b1231) (w 0x343a3a0c0f70e82 0x292576c19d052a 0x240c21281710606 0x15bc326864f0c7e))) (q (q (w 0x2bb43ac806f030e 0xdf41bd87770eba 0xa1417d8338814b 0x312c4dd8859068e) (w 0x192c44c89130d3a 0xd74411811911ea 0x1441e806f0306 0x1164268400584a2)) (q (w 0x20ec41c81131426 0xd541ed8741083a 0x16e40bf803b0eee 0xa541038d0f0b6e) (w 0x2943ca80050eb2 0x16570884106fe 0xd245c885f31729 0xdfc1c089e4814b)))) (q (q (q (w 0x143c59d8a4a82e3 0x20ec1d78a6a8307 0xa9c38e816d1072 0x21041bf83810306) (w 0x1441b825115c2 0xdf452740059232 0x11240b8416d86fe 0xdf41bd89dc82e3)) (q (w 0xdec07b83ac852b 0x13e441c433986fe 0xce657088410672 0x1fe419c8295106d) (w 0xce656b8005800a 0x55c41d82f30f29 0x31406787311012 0x237431b838f057e))) (q (q (w 0x8340e08245048e 0x1b3c280890d163e 0x208c28782df06fa 0x2b8442083650672) (w 0x292a0abc0050f66 0x2b8442081570b2a 0xd7c411415782e2 0x1600287b302ae)) (q (w 0xfb44648a1d09d9 0x2af43ac415788ca 0xdfc1bd83ac848b 0x91e41c8ae51072) (w 0x20dc215806f0489 0x216441d879502ae 0x174c36e86a702da 0xdec30a89030c1a))))) (q (q (q (q (w 0x208c1b287b306fa 0x1bc429e824706ba 0x1441f838106f6 0x9160b68aea82af) (w 0x55e48c817102ad 0x26da179c1711045 0xdec0ab87f9039e 0x55e002883f0702)) (q (w 0xe3a19cc3030eed 0xce40ab43db8bde 0x14945b0857082af 0x181c30a86ff0e06) (w 0x20fc1c0837d06f6 0x160ab8841000a 0x55e1c0837b13a1 0x1dda19cc1890eed))) (q (q (w 0x14421833915e2 0x1ecc3fc81390d3a 0x8dc401442586be 0x20fc4cf81568893) (w 0x1c42cc875882af 0xa5448187b30856 0xdf41bd80390c2a 0x143c0ab40718832)) (q (w 0x1fe416f807101a2 0x5c42128ad31082 0xbca038c4251046 0x1c41234171884a) (w 0x91e2878d0280e3 0x55c14ac50f1121 0x1c441b87f905be 0x1094569884102e2)))) (q (q (q (w 0x5b2038c4f1100e 0xd74038415785fa 0x5c6258884682db 0x201a0b6c16d05e5) (w 0x1bfc36988470962 0xe041bd86071276 0xbce0028843107e 0x91441d80d1100d)) (q (w 0x143c30686dd15ba 0xbcc0b6835d1046 0x2a32038c2df00e2 0x1c442086150e06) (w 0x14421838106fa 0x141b0880e800b 0x2b441ad882280e3 0x2b320b6c005101e))) (q (q (w 0xd8c3d94245800a 0xeb4073877685e7 0xd8c3d9837f06f6 0x20e217ec005101e) (w 0x5b21bec2fd14d2 0x1c61be884100e2 0x27620b6c45f152d 0x55c3d9437d8306)) (q (w 0x208c002880f06c6 0x1c6038883b048a 0xdfc1c08c81013d 0xb2c447415780e2) (w 0x1a8c4b789bd0cd2 0x211c3bb831302ae 0xe0417e88390962 0x1c41c1837f0fa6)))))) (q (q (q (q (q (w 0xce417940718a3e 0x1fe40388005101e 0x161c20a893680e3 0x1b4c0b841578b66) (w 0x224c29e81571086 0x27c30389f10dfe 0x1c441f838106f6 0x1c417e883880e3)) (q (w 0x16002880f06c2 0x16da038c50f11e1 0x1fdc18e803b14b6 0x7140388a99071e) (w 0x7940b9850f1116 0x18141004157869a 0x79c445850f02ae 0xc745254157869a))) (q (q (w 0x7a41a6826d02e3 0x5c20f2c1570a1e 0xe240f542458a1e 0x2944240803b0ad2) (w 0x17445789cd0566 0x222c0ff850f048a 0x18da02ec1e5069a 0x6a411782bb0382)) (q (w 0x78c0ab850f06b6 0x17602e834d03ca 0x143c17886050bad 0x794445834d00ba) (w 0x26e202ec50f02e2 0x15a401a81a907e2 0x143c2cf81bd162a 0x55e2508336806b)))) (q (q (q (w 0x26e20b8c3a51761 0x175444084b10c0a 0x55e02e850f02ae 0x143c0b886ef0712) (w 0x143c47888af00ba 0x55e038815682e3 0x5841ad800f045d 0x7f413182d715f6)) (q (w 0xea40f585b90fe6 0x143c1c48b7f078e 0x5c4124857b00ba 0x19120b0c071048a) (w 0x5dc0bf822309fa 0x5cc52e835b0a06 0x104410681c504de 0x143c1d7838f1776))) (q (q (w 0x5840ab843300c6 0x9140b8857b00ba 0x15742fa41e380e2 0x22b458a41e5837e) (w 0x78c3f9853503ca 0xe3c0ab8b3b075e 0x5c4124807102c2 0x176287805d048a)) (q (w 0x1c603a812702cd 0x21220abcb3102c9 0x25ba0b0c779066a 0x59a0b8c28d0316) (w 0x226c67241e38d4a 0x51a0f2c1890852 0x25220a3c4d3182e 0x2a0c0b241eb8c56))))) (q (q (q (q (w 0x3374021893c83fb 0x1a3428688ab05de 0x23f20ffc00511a2 0x2c62f81018202) (w 0x9262878636848b 0xc82131c18f0fd5 0x119402e426d8326 0x20c2137c3b50952)) (q (w 0xace40e888d132a 0x27ec50c81ab0895 0x9bc525831d00ba 0x257405841ab8a1e) (w 0xb2e09c869d19c6 0xb5e4298d611379 0x684564881711f5 0x174c23d807f04be))) (q (q (w 0xbc60028615124a 0x1403e80770c2d 0x1dc4024861885e7 0xd7c3e042fd800a) (w 0xc9c41882fd0643 0xb2454282f304c2 0xbb417484f30176 0x207423f888d12ba)) (q (w 0xb5c24888770fd2 0x18544928607120e 0x110427f42fd8596 0xb2430f4337903a) (w 0x1cc17682e90c32 0x9e413d833704ae 0x181c16584f3120e 0x223440e87e910ee)))) (q (q (q (w 0x16219bc00512ba 0x65c602433998de 0x1e140c48320832f 0x1e412b81fe86f7) (w 0x3dc27f85d312de 0xdfe2a285fa83ff 0x6840d38d5b0fc1 0xe0e0028b128703)) (q (w 0xe26175894502c9 0xd320f2c1e50f09 0xce1378033076a 0xc24137cbd30cd1) (w 0x2074258888d0f0a 0xc821d4c3b506b6 0xc2434682ed01ca 0x12c444687850ba6))) (q (q (w 0xd6c1d481c5103a 0x59c32486128753 0xf1e3e08d931a3e 0x54c53784090cb1) (w 0x191c68f87e9078e 0x2a1c0fa864b129a 0x226434e847d0f46 0xf1c11e87c102ce)) (q (w 0x59c44c869d08fa 0x188c2c943c78f82 0x6c20080470482 0x13140a98613017a) (w 0x191c4a681650d9a 0x1a7434f8899121e 0x2c20a9c00509ba 0x31c20e4241818e))))))) (q (q (q (q (q (q (w 0x95447a44018f82 0x18343b386db0c5e 0x31c3d188310f82 0x50c08984099b26) (w 0xd840b98135027a 0x7d46ae88f48287 0x1d9c31782a3046a 0x19e437e86db0482)) (q (w 0x1f0443b87e90c1a 0x364c06387a31062 0xd643c240c7800a 0x1f04089860d0c5e) (w 0x207409a87a3027a 0x13c28841358286 0x33c064844b084e 0x4f642f8a6c8193))) (q (q (w 0xdd41b981f51a41 0x28aa0a1c6a70c62 0x9062358135143e 0xd663d1818f0f09) (w 0x4d423584d109d2 0x20c44ae83490162 0xd2451c441185be 0x109623582bb0bb2)) (q (w 0x90640e82410821 0x134426b84251061 0x9062358241026a 0x1f0419f834103c9) (w 0xd7c2be817310a6 0xd6c40e835d13fe 0x90400587db0bba 0x3c09a846b09aa)))) (q (q (q (w 0xcfc106886483cb 0x12dc06c44118a0a 0x1764244838f0822 0x1f6c2ee81e5110a) (w 0x135426883d10482 0x4d4007800b143e 0x30ec53640d988d6 0x90607287c083cb)) (q (w 0x10d2208c0f709fd 0x1f043508d9316f2 0x27aa213c62f084b 0xe9421244299426) (w 0x218440e862f0852 0x10942228564884b 0x218440e87c115ba 0xe94535442586be))) (q (q (w 0xd3c31889168853 0x1e8c33b871f0b06 0x14145da838f0b9a 0x20c40078d790852) (w 0x1324230844501b2 0x182c2ba434f826a 0x734460804b0853 0x26c42e6823b038e)) (q (w 0x2494381871911ca 0x185404f85cb05a6 0x22146b8891f0ce6 0x13242198063069e) (w 0x20c415380b5088a 0x7a211dc17301b2 0x3644ff85150016 0xb4e09a84d5085a))))) (q (q (q (q (w 0x7144d8835b1061 0x18c21682d30a76 0x145444284d502e6 0x4d44ff8615124a) (w 0x170430842d381b2 0x135c27589ab0646 0x1cd448989bf1062 0x35c409c809f10ca)) (q (w 0xf44268817305a6 0xd6c06c888509aa 0x31a191c13513fe 0x35c444b40c78d52) (w 0x221443f850710ca 0x10b606c813513fe 0xd6c21683610645 0xc8e09a84d507a2))) (q (q (w 0x10d2216c4ed11bd 0x1344169842d074a 0x10a2169c831026a 0x8ec2e584d307a2) (w 0x185438182d3088a 0x14546b88673048a 0x20c41538135110a 0xd3a11dc17301b2)) (q (w 0x34341f689ff123a 0x20c415381350476 0x61c4ad423b81b2 0xeb2122c8610f0a) (w 0x218422280f711c2 0x25941b287c108ce 0x9121a7c06305a7 0x23c3b2834f088a)))) (q (q (q (w 0xd8440e80f705a6 0x119c43083650f82 0x13fc5a083ac848b 0x1f041bd844501ee) (w 0x2074233886106be 0x35c438b42d386b6 0x8ec289847f1af2 0x3c1b1881d1406)) (q (w 0x364169824502e6 0x9140b98979069f 0x22142cb88e48853 0xd3c04d442d82e6) (w 0x2c501842d009e 0x20c41228173001e 0x1c5a1a7c42905a6 0x185449289b102c6))) (q (q (w 0x28b40634163800a 0xb4c1a780b506c6 0x204c2e640c781b2 0x31c40e82a70476) (w 0x1114442809f0e32 0x3641698831048a 0x364c35483c6818f 0x144c26b83a5176a)) (q (w 0x34345358063011a 0x15ac1f6804f1af2 0x914169834f018e 0x31e06c8135001e) (w 0x102c40e423b8646 0x3640b98d710476 0x20c409a80c713fe 0x92122c3650477)))))) (q (q (q (q (q (w 0xb4e18180e50312 0x1f0441880d90f0a 0x1aa42004245848a 0x8ec12289648647) (w 0x109a122c35d0477 0x11fc0ed839106be 0x2214430842510fe 0x5cc11d835b103a)) (q (w 0x31c4ff82450c1a 0x1f021a7c0d9026a 0x20741a0835f19ca 0xd6c3c281390d3a) (w 0x79419f43c78476 0x141c432820d078e 0x9141a78c5f10fe 0x8ec1ad84d507a2))) (q (q (w 0x31c4ff88850a2a 0x36409a800f0016 0x79609a8a6c818f 0x7944308cf30f09) (w 0x18bc3e0847b01ba 0xd7c06388530c1a 0x63c35087a283cb 0x7964c781e50f0a)) (q (w 0xd740b984130f81 0x18bc0f2846710c2 0xd7c06388530c1a 0x8ee23d889683cb) (w 0x9163c280e70312 0x214a1a7c5071109 0x1f040638861048a 0x1d94037822c848b)))) (q (q (q (w 0xa9c42983c9033a 0x20743c28323103a 0x79441880c7048a 0x4f2037c7c101b2) (w 0x1bc2338135001e 0x12cc27684d0818f 0x16743d18309111a 0x1f043c280e50e02)) (q (w 0x2074153860d0c5e 0x7944188135018e 0x1be037846701b2 0x242c063c36f1585) (w 0x5f41b2806302e6 0x1ba09ec00502fe 0x280c507406f86c6 0x16fc62a8860845b))) (q (q (w 0x4d40378ab501ba 0x1be06c81e51062 0x21fc2878c7f03d1 0x234500842d0e52) (w 0x20c440e800f0016 0x6aa06cc17300c6 0x157c2cc413581fe 0xc0c1364245811a)) (q (w 0x317c2228b5884db 0xc0c6364323954e 0x2c0b9832308fe 0x174c34682a70f0a) (w 0xd9440e809f0e32 0x65c3d1432386c6 0x36413682630eca 0x1a741b281730606))))) (q (q (q (q (w 0xc8c1b1881d0272 0xbb2191c3250f0a 0xd940b9830308fe 0xc0c13143c785be) (w 0x1a743c287a304c7 0x10061b1881d0272 0x9b406c81970ec9 0x16fc1928785156a)) (q (w 0xd8c40e81390d3a 0xd940b9832310c2 0xf6c44640d98802 0x1d942ff82db00c2) (w 0x9b43d185df0a1e 0xc0c13185d90bba 0xf1c0bd8ab502e6 0x1c9c346836502ea))) (q (q (w 0x207409c85d30d3a 0x37407e80cd0196 0x1bc3c2800f01b2 0x334560888c8197) (w 0x1d940cc81970e56 0x2ad42ce8983053a 0xd940b988610b7e 0x1e141b1881d0606)) (q (w 0x65c0bf822c819b 0x4b406680ff02fa 0x5cc1b1881d0f0a 0xa7c2a740cd86ca) (w 0x1ff42dd86010726 0x218444685bf093a 0x1e143f487ad0e56 0x2b7409c8727103a)))) (q (q (q (w 0x174c48582790c1a 0x334031809d02ee 0x20740b983030802 0x3c005836306ca) (w 0x1e1443b87e9016a 0x3e00280cb10a6 0xaa065c1cf07b9 0x1eb4430400f801e)) (q (w 0xd740b981ff045a 0x1f0419281890606 0x11141dc402b801e 0x22344c688ff0b76) (w 0x1d943d6872b10c2 0x53c306818715ba 0x1bc436802b1062 0xae3c2800f0f82))) (q (q (w 0xd2418980e702ad 0x1b9c601888d10c2 0x252c41881890a06 0x1f04015881d06b6) (w 0xae3c2806f001e 0x1f041a480d5112d 0xd6c418894b001e 0x5fc00787c100de)) (q (w 0x336015819d0eca 0x1d943c283030655 0x33440e875d033a 0x35600787c10056) (w 0x20c44a584bd0839 0x33440e830301aa 0x1bc015817f0f0a 0x1f02015c00f0f82)))))))) (q (q (q (q (q (q (q (w 0x1e6444b40cd90ba 0x1f04436883101ab 0xd6c037800f01b3 0x14530817281fb) (w 0x217407e40ff86c2 0x140a07ec00f0f82 0x1b9c446412d9806 0x1e1407e881d0786)) (q (w 0xac0968861089a 0x4b6281806f10da 0x20c44a582a70711 0x6741958764829f) (w 0x5fc3c28303029e 0x3f440e875d025a 0x1bc00787c10056 0x2344321810e8057))) (q (q (w 0x246c36a80650d4e 0x19e207ec0050ce2 0x3c3e0802b1a46 0x3c0158d9300de) (w 0x4b600787c10eba 0x1bc0078d9301b1 0xac096881d06b6 0xae00289a6801f)) (q (w 0x1a06cc0050c39 0x143114007800a 0x5de002862482eb 0x185a0bdc0050d65) (w 0x1430d4197800a 0x9b60028ace845b 0x72214fc00513f9 0x144cb41c9800a)))) (q (q (q (w 0xc8e0028cde85b7 0x1862195c00511e5 0x1406b4393800a 0xf1e002842081af) (w 0x12fa095c0050255 0x1457343db800a 0x102e00288fa8803 0x242a209c0051221)) (q (w 0x143474421800a 0x109e00286ba884b 0xa62087c005021d 0x140414299800a) (w 0x10a60028a608107 0x2352216c00514a9 0x141c24441800a 0x11660028bee870b))) (q (q (w 0x169a10dc0050435 0x142d74461800a 0x11fc39f85d2800b 0x59a233c81d02e6) (w 0xb74268447d9132 0xd94120448988ca 0x207414e863905d6 0x241c2ef89ed0bae)) (q (w 0xc4c28886070ba2 0xd4c16d424190fe 0x174405885eb0bd2 0x1fa40d5887f0cd2) (w 0x22341898a2307f6 0xb6e1bd87850962 0x2072120c2411119 0x1a9c087835b01ca))))) (q (q (q (q (w 0x18342e986410c5e 0xc8402087e910ee 0x3c12083a90d92 0x1e14258888d0626) (w 0x1672020c2db06f6 0x37425185d10772 0x104258888d12ba 0x152020c35b103a)) (q (w 0x564114405586ba 0x9060ac86988453 0x1f2207ec18701f9 0x1e3421441879356) (w 0x10a216dc74f0f3a 0x23143ab882b0f9e 0x9fc35542db85b6 0xb6c3a887b10f16))) (q (q (w 0xdd216dc1730372 0x19ec0b383219a92 0x18342e9862f0d4e 0xdee3e487fe86bb) (w 0x1b6a043c3a5010d 0x22ec28643a98232 0x265444443b981ee 0x284a1fdc81b105e)) (q (w 0x10ba043cdc5010e 0x198404383ef00ce 0x135468b80910012 0xaa4177406787de) (w 0xfbc5088066810f 0x19c6868d8880cf 0x24660b8067035e 0x2b8a1f7c46509a1)))) (q (q (q (w 0x227c53d4491933e 0x170c53b449d8b2a 0x3ac47f859d0c1a 0x2f142ff44a18612) (w 0x157c28144a3860a 0x12f611a8bc88967 0x25a43ba44bf83ea 0x19a454e88ee8993)) (q (w 0x1f1409c869d146e 0xd4c188861e89ab 0x1a7451a83e912de 0x6243ba44ed8272) (w 0x209426487b089e3 0xe643fd84008993 0x28dc3d2450188e6 0x6e41bd860c8a6b))) (q (q (w 0xdee4a8836102e6 0x18c04a808b05b5 0x28842bc88f08117 0x10cc1d3805d1572) (w 0x25441b1837b009e 0x22e1b0802d0116 0x2fca16dc6a90811 0x124198437b87b2)) (q (w 0xb8c33c43a7865e 0x3940a743d98dfa 0x114431414f8606 0x53e0a787848813) (w 0x44405b80190255 0x65c30f40198086 0x4461f68090816f 0x143c4fa453b9a26)))))) (q (q (q (q (q (w 0x153e60589cc8a8b 0x157e1cc8a3d0c19 0x225a2b4c2c906e5 0x8b407d456f9672) (w 0x1b0c29e88d881f7 0x35a2bdc60d130e 0xcc436d820f042a 0x1da22bec5d30c62)) (q (w 0x2bea0c6c7a7031a 0x8b435a45838a1e 0x27442d80388b27 0x165e23486f6813b) (w 0x6322cfca950951 0x12c42cc88b90ace 0x5f42658131028a 0x64c3b4418d82fe))) (q (q (w 0x12c429e88b90cd2 0x2240178539028a 0xed42cf84a9031a 0xbe1b1800b0206) (w 0x25440c6c0391429 0xed4254846502f2 0x140a0bcc103005e 0xd940448095013a)) (q (w 0x5fc017817902fa 0x2c1a017c1030012 0x25633a808982fe 0x243d68b070291) (w 0xeac2cf40098016 0x40c0058131144e 0x40c04a817d007e 0x5f41af800902fe)))) (q (q (q (w 0x26081817f012a 0x288c28189750071 0x207a04ac17f0012 0x12c4255809d8a22) (w 0x2404a846514d2 0x1eb424d4009805e 0x26004802f8372 0x2ac05782030079)) (q (w 0x5fc3a5803e807b 0x1b7c3d340959446 0x135c60189ab031e 0x5140c684b1142a) (w 0x288c207803c8157 0x349c004817f095e 0x25404480ab011a 0x22614089308013))) (q (q (w 0x23600487ad0371 0x1ec204acaa50fad 0x1b22055c793030a 0xdac55940af825a) (w 0x23424d41038fae 0x17842fd40098012 0x4b6160833e811b 0xba098ca250bf9)) (q (w 0x174a004c00906be 0xa7a017c2810816 0x48c33c414980f6 0x7400f81da82f3) (w 0x1240258864831b 0x64e1a48aa2831f 0x276c177829d0dc1 0x19c44384203839e))))) (q (q (q (q (w 0x143400c88aa853f 0xd961a288f88583 0xe5a1cac1c50729 0xe5e1e981771602) (w 0x241c49d84a30931 0x63c0b343ab914e 0xf4e0ba8666876b 0xda42f9440f83ae)) (q (w 0x24ec1d5829e8933 0x128e2aa8abc853f 0x1b22254c0f712d9 0xb3c41444cb80de) (w 0x2922cfc7b90ebe 0x27c48981390d3a 0x206c1cd8814814b 0x205460887908737))) (q (q (w 0x1c4405245a7810a 0x68c0d082608b5f 0x170604287908b7f 0x1ec22e1c34914e9) (w 0x170c40e45d5835a 0x205c3e5880d1036 0xf1607b83c48baf 0x50a2ecc9d7148d)) (q (w 0x85c2e985dd84f2 0x17be1a485e988ae 0x17ce28581770dd5 0x97a2faca351509) (w 0x21ea302c261108a 0x1a5444b46179a8e 0xd843b881728c33 0x1bac28488008c37)))) (q (q (q (w 0x1eb4013461d82ee 0x189647b85668c47 0xd244f7462b906a 0x205c51846379042) (w 0x25ec05882a303ea 0x26ac19e83e9012a 0x21231cc09f1226 0xc4c07d463f8eba)) (q (w 0x694155856b0736 0xcf431c80950162 0x1dc4413863f1356 0x266403d80750252) (w 0x18dc0ac809f1226 0x1dc4489817306c2 0xcf63158129013e 0x253c56e84d709e9))) (q (q (w 0x264404f860d0a06 0xcf619e817f0012 0x19e42ce807b07b5 0xd84406875d09fe) (w 0x174c3538a3511ee 0x20d4306862f00e2 0x1d5c3d68ccc8737 0x1fc23d84290da2)) (q (w 0x18bc415839b02e6 0x27c4f88a7d0c1a 0xe6e19e805d02b2 0x13d63c888b910b1) (w 0x5cc1b0875d010a 0x1a9c1cd88270d2a 0xe6e30685d30c5e 0x5fc0dc83eb0a05))))))) (q (q (w 0x56419e805d0736 0xe6e6da8b90867b 0xfae13b819d1a1d 0x6243be462b8ebe) (w 0x102c31586d08c73 0x219c3ee807f0852 0x18ae306862f0ba6 0x205418288e70651)) (w 0x18e4315817306c2 0xcf619e882910e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,18943649122957368540276134029824450600),(2,63145794518835847095676069033267298338),(3,1805962143481282566),(4,1761313),(6,9187564043223227007144),(7,16107331696),(8,72846414748459278966317232),(9,8043744285425212391538),(10,10551893420373096783894),(12,26127463994128974080537096271970471788561473650703),(18,4243016880121228558358),(19,14362820694),(20,120410953343179),(21,264949393471234821048244518918),(22,136903090692231),(23,34155843964615892427595790),(24,127008760782983),(25,1058472920454586482),(26,2765619115073187683853327991137435515696070770),(27,11437526324480443850790),(28,995415378846400626),(29,8892398125847945208020),(30,7379418285148323545222),(31,10470162465),(32,1080982120619196528),(39,129207314800782),(41,9187564043226314096814),(42,132505044115601),(43,16711901344),(44,14362787926),(45,986406528108871734),(46,129208120197234),(47,70730204146717879035895949),(48,7637875372410832822414),(51,14698537099),(55,131956093378672),(56,10551947481160811274251),(65,193132550029904561722414415878),(66,12215099446),(67,11437499269896189689875),(68,508965585724825647),(69,581894387238306826185109028924),(70,206716307136616),(72,8670960626971927199878),(73,8634062631926278717554),(74,65892287042749350055206967),(76,102265050841121),(78,9150639029330808291442),(79,416),(80,481935193746874447),(82,34760528474056617219178528),(83,9150404802557564420126),(85,837756402578964513),(87,1080939785864740919),(88,4026990624),(89,1121525515335147634),(91,247603725516224686323537100806),(99,777520040665255825968759955489),(100,69521315270104604231188594),(101,93696215596118192817561625),(102,131951999451169),(104,8338914727845095194738),(105,113813010899089),(106,824208763547549727),(107,247605841542286926641138581510),(108,1787947744971800582),(109,3357573164581626568726),(116,1441288232414699552),(125,212942008510136900825406062598),(126,19109680905699914192738925119757533201),(127,6751958709634278350865),(128,8523382168583600005267),(129,4243016879569996300310),(130,8634067138824910782578),(133,117658348609675),(134,6369444173129812637842476311650351),(135,435608955238972837932116600709331397296138),(136,1058466873409659014),(142,121509457936414),(143,114860719424477891580616733),(149,222846737750257574251306500102),(150,465521978768795551508016021619),(151,38386042735230309766337391595998986354),(152,940948080690393990574039859256),(154,8671010164365583343730),(156,413),(158,39555389699240286043962857525161479241204752457746),(159,1058466873409265803),(160,1080993112984207494),(161,8782565638935489725668479102959648),(162,1761304),(163,66499000662538279307149450),(164,123615579906890551015989263),(165,136899936370721),(167,594277112176858300195044327455),(168,117659958239255),(169,436941170468586717118562470338356907819023),(171,2213861508018545573910),(176,10552501493737053216794),(177,17780452830676257372643791779796344850),(178,1288047087694594070),(179,1288047087694594062),(180,1288047087694561294),(181,17044175241230),(182,1121520566727778418),(183,460562359671187540424050270239),(184,62126165319697),(185,1425454),(186,1823976541990764550),(187,1841990940500246534),(188,409845160357314579),(189,1837523629186318408),(192,12322906976431257542670),(193,1085496718316396658),(195,837755300181565472),(198,517972787932028935),(199,58830448975883),(201,32439284269081),(203,1751918947952836614),(212,91819019944070),(213,1058472920454709362),(214,9150404802557497311262),(215,124804368777350),(216,111234457600773039487164461),(217,1017933924591100018),(218,14905419600110310195234),(219,92918531571846),(220,10604478497),(221,99515601338502),(225,194621209362531),(228,255045873156951779398740230154),(234,12214755382),(235,10847144907794660253702),(236,10847144912192706764806),(237,517972787932479526),(238,8634116679520659103951),(240,3394610782212584783901),(241,2066251526631850197006),(242,1080984319642722416),(244,8523413684433464967302),(245,569514684466311547505743290383),(249,7302553858654636807934968194465862),(251,9150639005135377670199),(254,18136064199188913963876374),(255,282276625233717865230715060255),(256,9187577556224219463794),(257,7261870192064704909931283600498710),(258,1040455771018895529),(259,1085494517279613073),(260,16711401505),(261,15637487750),(269,963203790936997240536834424849),(270,247605539200129040543652315146),(271,10994736874783114616842),(272,10994736881380184383498),(273,1058472916629209118),(275,86867257516055),(276,981886983817388059),(277,1058470171138973835),(278,1769933346462318598),(279,837765199746654346),(280,12322780866295170981919),(285,824202164665835542),(287,79168125919256),(288,100059249369111),(289,761889),(290,13892837521),(291,71032915284523648158122098),(292,9150643533478043730034),(293,136905372786861),(305,1441184320042803225),(306,8121114728),(307,8707921662516351344815),(308,100067437764751),(309,62678270173213),(310,14942272545964605792262),(311,1040440376714797112),(312,1053928081825472543),(314,1396146123604959254),(318,13577348635934796931113),(321,927827290380279867),(324,3959881760),(327,2271877479334687806636249575604240),(328,1085466478256726191),(329,102266796482614),(330,71032915266509249380204658),(332,247611886318976968973818789919),(335,127248593081348227099713558),(342,11289668611578937106450),(343,11289920813158069854226),(344,11289920815357093109778),(345,96723216235197071279128608),(346,102816485367922),(347,1085496166949920910),(348,32342123373969347006685210),(349,100617327632498),(350,1017931725836279922),(351,837769598330101906),(352,26127463994133792572641112112475806934302799896598),(353,1441214007192518703),(357,9150666024530091565088),(359,62126366646289),(360,837731656252260376),(361,517946396431867929),(362,927828394320977935),(363,74962256181103973447884832),(364,136355885252793),(365,8855274911783164182575),(366,14832853207),(376,6714970653592272502815),(377,14351922699557398528015),(380,36574286205931623916429337),(382,74962256289203565623631904),(383,20106885893416393068388679796971061282),(387,11437526317883373985814),(389,12214255649),(391,25841274978329),(394,594280738806936846278479700010),(395,614054529363309102598229131288),(396,9187564043223428407410),(398,129207784546474),(399,136351656149024),(400,792372901218956279758641651726),(401,411077715827796721407849408258558233034758),(404,2176968032515577339926),(405,14942074387581001416719),(410,1288077324264357913),(411,74962256072979097403523103),(412,1040445325591035990),(414,74962293187201910008569887),(421,1414162722278776874),(422,1058472919313989746),(423,8855491060922825105507),(427,136905372336297),(428,131951865233441),(430,2176931999320511864846),(434,3367551376800415157656411500290138221190660130),(440,4026990640),(444,8486322008206566809616),(445,13355924648407215857675),(446,8892389116448727548018),(447,1693419988130259017),(448,1612415116274950179),(449,2028456387322359838346022978994186),(450,435578046205519662110949182453532078579718),(451,11437526291494759424041),(452,16926990841650492131721238),(454,9187564045424532250829),(457,14351814606019314769930),(458,1058472913676066855),(459,2194618929131117547133707317349356692469336431889643290630),(461,11806898058419373563936),(462,9150639022733872717984),(463,481918149437284378),(464,12027664488512367419398),(465,968390482010357899),(467,1414163272303001611),(468,270248416054075421),(469,15532703508846111809558),(470,47834259308566),(473,69521278119882135087472672),(474,86442144147048117584379915),(475,8043618185727237677083),(476,26297162157928485549760538),(477,2176927492972508094490),(478,100059182383134),(479,13577627863510076457063),(481,4464630027629118283801),(482,8080493622094966546455),(483,14351832620417824284678),(484,14698152093),(485,85214298890254),(486,968387733029568659),(487,16108069005),(489,1328580582980009990),(492,18136064266755552825303066),(493,34456525915544701768908806),(494,11437526309087280939033),(495,12175328513094859710474),(498,104576031409769848825667615),(500,4026925088),(501,132501688426545),(503,990912328974418034),(507,1288055334031769617),(509,96723216208175473514856480),(510,1630361895557537869),(511,130875075059018910893596686),(512,1825612476385536330874805383479311),(514,1612345298024603689),(516,262473513392659557448776220687),(517,1072086298937728802744458010638),(519,252553672137058329290067755014),(520,391843406298734606),(521,36574175457913735997775906),(522,132506923630807),(523,8670960626971792859293),(526,270246216292581401),(528,8782530964222715566986650928168974),(529,517967839459205205),(530,145657469609199642671983077534381105168402),(531,136122750940485778154724214206602305159174),(532,3689560502618242146321),(533,1504245711217672206),(534,130869909533786226404089873),(539,968389382498762887),(541,544997682620997665),(544,2454451369135417437953835462361122),(545,1121528812595151024),(547,111829918476946136319320103),(548,2150183024433192946639856491315210),(549,1017933926738837618),(553,12470404365078758055954),(554,12470512451469814947858),(555,3959816224),(556,143617366974359995321851920390),(557,118211795902578),(558,1657386792460615727),(559,120410819158130),(560,3189129079498501617188107814150684140422447110),(561,117112149532786),(562,120410953375858),(563,72544035498902454085812246),(564,118211661160562),(565,120410684416114),(566,463901001343385614),(567,8080637785666051260531),(568,75264524660099074420359198),(569,103367400792108542871592982),(573,355810211233259542),(574,1860004240370647054),(575,8855473083357954695207),(576,124259109585010),(577,7600878300365559554063),(578,132506722214088),(579,1441218405239021600),(580,120410952908914),(581,9150670557278186954957),(583,1117025214511374543),(584,517972787999858726),(585,136349911769116),(586,409868250168680467),(587,8486213873437535256623),(588,6368961373795883984928796530057262),(589,10604380193),(590,1085496716705767610),(591,1540278906820018198),(592,544998782669348889),(593,1121528813869981841),(594,9663946783),(595,69823804979453883109982376),(596,93695994163116321102151711),(598,16711868620),(601,13892845710),(606,2312442300053332911963914759372818),(607,282280554205729115229970063378),(608,7870322672225898957079418149060642),(609,16711393313),(610,1558296054712582170),(611,1558295504352788506),(612,86445796998760752275210287),(613,1080984316354281584),(614,66499000698567076326113426),(615,195611453197918226425913270294),(618,1117025209342713886),(621,63779258458189),(624,1053963273782313099),(625,1012669108237898796818969673760),(627,14698143901),(630,14315218391732326776864),(631,4169319975817327067153),(632,102258473967647),(633,66524144861216),(634,96723215973971791962357791),(635,1080992564033462302),(636,129208120172751),(637,50583642456090),(638,117659959279639),(639,17594266599438),(640,3813583975953095399874167421898407295639011343),(644,194620672491619),(645,194621209395299),(646,10551929453568162258970),(647,129208120270962),(648,15705358563),(649,15436898419),(650,15705333875),(662,522480784801194034),(663,767579045237236939775961128998),(664,70730241089731879131857010),(666,11807033202146885894174),(667,2066251526631850164238),(669,129207382008015),(674,71032915243979706371031154),(675,13208413748962376736809),(676,32439351377949),(679,1058456975187476648),(680,3221487645),(681,13282196226605859799080),(687,463918595677175822),(689,1085494518957547689),(690,1540278906819895327),(691,8121114680),(692,1441182670641324064),(694,986405980031524979),(695,14905793425268197957666),(701,69821590910728050070388750),(702,247606143921333798935885725702),(703,3800385095994014294027),(705,71032952232041246404968562),(709,10551803340134145040406),(711,9150643533480057020530),(713,1472695771055865862),(715,1098996516981465202),(716,14765252753),(717,1121528812594897041),(718,30790016974870),(719,8043618172539138613338),(721,62129588371516),(723,104580126996799920915529759),(724,1657386792527667271),(726,61146921975065661993044060364001869858),(727,34760786755517787174002720),(728,93699647046339306086391846),(733,544983387359035417),(734,1666451723256750181),(735,166029410197518),(736,12214255644),(737,297140067983796383705297338400),(741,63779392602162),(743,134705409581170),(744,8121122872),(745,432),(746,9150422830156790104094),(747,594281947880438504288783089696),(748,421967084667289578646179748031015021772834),(749,1080977165501472815),(750,71946777714159531832676183560560132128),(756,282282671412360457166193549344),(758,2434171436923296868801944423374882),(759,34458333912641107277504544),(760,9187537018878160076914),(761,34458297014635613919461382),(762,960738189015586716397334708256),(764,940945655496914586780666634288),(769,517976086736068650),(770,91282754872004453815599118),(771,420),(772,47758325740864593551917115),(774,428),(778,424),(779,25234964581),(780,86444948020647964447080479),(781,824202164665835546),(782,20106906175825391814368880318832787462),(783,14315123789751604543522),(784,2312442301262406305528384630046738),(785,102265118662742),(786,1116994970290380858),(787,15089887040847405711394),(788,986406529451376754),(790,10994750418568285085706),(791,3514655),(792,3547451),(793,98968060395688),(795,94909827244530060749135898),(797,118201191227415),(801,3547417),(808,132506856513737),(809,708163969013848120573620240416),(810,10662668463157113323554),(811,14499591230488700059682),(812,277331515939561726010775109666),(813,56829182271842393012879949434601021458),(814,3187043),(815,3186983),(817,3186987),(820,8121024568),(821,517946396431958042),(824,1540294300586926102),(825,481918149437308975),(828,17594266632214),(829,3547439),(830,63228026216470),(831,3186995),(834,114860719424482289627127837),(835,3959832618),(836,247723820377620494),(838,3547447),(840,11437373171306787553299),(841,102258474164279),(843,1116992773615460380),(845,231455318769768),(851,3547457),(854,3318099),(855,960749673774033640112840310822),(856,1035908187906162790),(860,113808983547975),(863,100612897726496),(864,27808651550416138681237526),(865,3514703),(866,1855615545748226073),(867,1657386792527921199),(868,1080944184179867760),(875,1310813),(876,36574249186331140179812377),(877,32989308600346),(878,3514715),(879,66528171753532),(881,1116972981198831736),(882,1062974317032202355),(886,32988503212049),(889,113812741644303),(894,32989308665882),(895,3449191),(897,3481963),(898,62129588420650),(899,16711393425),(900,1842027227269890082),(901,9150670556728431042760),(903,62129588273200),(904,62126366777376),(905,517972787932512298),(906,4464630030376420900896),(907,26391433527334),(908,3416435),(909,3449203),(912,544997681010171936),(913,963870379506655255),(914,136351656050720),(916,463901001410535438),(917,16711418013),(918,7261682063565781206096727329161263),(921,10551893412126692425745),(923,481935193209561117),(924,1540278906014588953),(929,132506721845357),(930,282282369181081190045405478946),(931,11437373169657520209951),(932,188030649032726),(937,792729752825872427),(942,3691241495),(952,355810211233259546),(957,270241818246037521),(963,65894058065251029718655002),(967,252227419736555537),(972,409860004838113311),(978,11806753963569981030430),(981,11806461172968749006865),(982,14429692049),(993,9150666053128802877545),(995,113260301500449),(996,62126433886240),(998,819735405792378934),(1000,837749804301860922),(1003,517946946456313882),(1004,5839142934),(1005,842271545871089778),(1007,1080990362527227960),(1009,1414180314733232159),(1011,66528037625912),(1013,1441184320109936669),(1014,128649974456375),(1015,86446239720617418101612566),(1018,3991996744684384869592982791661288652735299618),(1021,12618090908207934595091),(1022,56630687948822),(1026,968389382498607239),(1028,1017933926604423282),(1029,30789479956497),(1039,1117016966630621298),(1043,409860003831472150),(1049,128649974259743),(1066,157785757630486),(1068,1441184320109928477),(1069,986406525491798130),(1070,131948911796255),(1073,262473513392659557448776220682),(1074,58830449360938),(1079,2028471242300489109506482273075206),(1084,931005871429635979609993838622),(1088,9150643533480191475826),(1091,819742001720664094),(1098,196819561537571),(1099,1499182),(1100,3383583),(1102,100610615795727),(1104,235851083202582),(1105,136904634491087),(1106,10551947470165694996502),(1107,3449209),(1108,3088705),(1109,10551929453568162258958),(1112,132506923385005),(1113,1693419988130340967),(1114,1302574),(1115,69823804902845401987997718),(1116,16644489273),(1118,86445058993852977741291542),(1119,3481959),(1120,29922832695026112912244742),(1121,10551893412126692392977),(1123,1116994974383554617),(1125,777500097263769101223275757627),(1126,1441252493656293408),(1127,8855274856800871374880),(1128,3547423),(1129,11142297321521979711530),(1131,1441214006924009504),(1133,12765628834750780792858),(1134,1085496717980836020),(1137,986399381619105906),(1138,11142315338119512449038),(1139,981884780364947479),(1140,1058466323318284403),(1141,282280554095039643588122443794),(1142,1396182408629731366),(1143,175925820325936),(1144,15168348274),(1146,10551803340134145040398),(1147,136351924568121),(1150,8523382168583599734931),(1152,990912325082046578),(1154,127000640020519),(1155,3449143),(1156,1058472916428152946),(1161,3416379),(1162,2580767),(1168,126450682765367),(1169,132506654736553),(1170,3481903),(1171,98967590625448),(1172,120410953302163),(1173,129207314800844),(1174,3383607),(1175,8043708259925788049435),(1176,481917599413043247),(1177,517964540790104090),(1178,12765664862997775466522),(1180,9150638968851158327395),(1183,8634112156672665083962),(1184,3383639),(1185,7637861869858556444816),(1187,12766061192959392145434),(1188,8486430115490425069607),(1189,8855419042361449373723),(1190,3416445),(1191,3416411),(1192,118211392684167),(1193,8634112154473641828406),(1194,1040449725315539089),(1195,1116992773749678110),(1196,837768498281513018),(1198,1117024661197946937),(1199,8486484121853924925523),(1200,91277847448039477437923375),(1201,1035930179346415677),(1203,128653330300989),(1205,74962256073004386170961950),(1207,3758489632),(1208,10551749296938616569873),(1209,8633787858466026315806),(1211,8892141388778314014750),(1212,8855148803294063091727),(1214,3481969),(1215,321),(1216,995413179554685074),(1217,30789479899153),(1218,127007485706375),(1220,927789357228875799),(1221,8671010163818982113394),(1222,1540278906819698713),(1223,1531950),(1224,14362001441),(1225,8486484158686758821927),(1226,1441218405171912736),(1228,409860003831472142),(1229,65894058065325255209631776),(1230,63779258589244),(1232,93693817303194937204064271),(1233,1080950781651591198),(1234,8855364983772758269967),(1236,1116979576859156510),(1237,12483526717),(1238,226507516444728),(1239,113813010628679),(1240,11142315338119445266446),(1241,1117021357562339383),(1242,175925081931805),(1244,71032952232058840738758770),(1245,1441182120080048145),(1246,62126165450784),(1248,644071375254183978),(1249,16643465271),(1250,2312442300355490579888528234397719),(1251,9150639005139001606187),(1252,2312474499490454489182211777249312),(1253,409870999954382877),(1255,113260167282749),(1256,13208332681418425950255),(1257,118211392708743),(1258,129207784136843),(1261,108202661326189092844003375),(1263,8043712749231832006801),(1264,1080993118353596618),(1265,66524480462880),(1267,224307486441571),(1268,810742502202261534),(1272,3416427),(1273,136905372819687),(1275,132506990731465),(1276,1058473471284396146),(1279,1058466323049865370),(1281,131951059410991),(1282,1711429987989159996),(1283,102265050824736),(1284,8486322015906839584791),(1285,16175136817),(1286,118211393192086),(1287,30239791251481),(1289,14832853192),(1290,1802273),(1291,1049459124130234482),(1292,986406526230118514),(1293,960756330244685100811729256480),(1297,1761484),(1300,8670956116774760177821),(1301,2040012),(1302,14698127505),(1303,15053083657681976754216),(1305,52174349017582079009859655311515041832),(1306,175929981050912),(1307,136350045511710),(1309,16711598166),(1311,32342566095827116572925966),(1312,11438098318466759311382),(1313,136353804820680),(1314,14905446625006609326090),(1315,767611684168065468537604784168),(1316,126450682568733),(1317,129208120082546),(1318,1612416773058781282),(1321,4464639043075850993704),(1323,126454307012669),(1324,136350046027809),(1327,1035859254067978279),(1329,990912327095312498),(1330,1080993118353334442),(1331,1053962173465329862),(1332,129207314866290),(1336,10551929440923711389721),(1337,119860257620124),(1338,297140067983796383705364447264),(1340,55010072661427373574668305),(1342,1630431714076123171),(1343,311),(1344,8670987648570161209459),(1346,14315123789751940145186),(1347,175925618802717),(1348,132506856521949),(1349,1116972981198831730),(1350,1630365194696540234),(1351,8080642278820318175346),(1352,136905372786864),(1353,990912328974811250),(1357,16174678121),(1358,16174096433),(1359,13873392827809612955673),(1360,837701420219359255),(1361,32989040082969),(1363,1040449725517127830),(1364,7637843854910693818512),(1365,517973337956999210),(1366,262471398731836522570574807046),(1367,9187564044872695849074),(1368,10670751777),(1369,517946396499173398),(1371,837769590141607959),(1373,1085494518957400233),(1375,1058466322848276625),(1376,945853786403782712),(1378,1035952723563569266),(1379,109407246106646),(1380,247724370401951767),(1381,136905372827879),(1386,1121528814071767261),(1388,1085497260688998432),(1389,1121528813870309583),(1390,3514711),(1391,1612416766616059942),(1396,108202698242195238399959087),(1399,132506856521932),(1400,11806425144171730042905),(1405,8560329705972183711912),(1409,16711409821),(1413,1441184319908610073),(1415,8560329705974331457736),(1416,1040455772629491847),(1418,9150666051479267508390),(1420,616566985978863333128791556303),(1423,8707921672960638042284),(1427,14765236369),(1429,1058466323184050376),(1434,1080993118353195178),(1435,1080993118353457354),(1436,14905419600110645796898),(1437,1085496717980852429),(1443,544998780857417760),(1444,819754099772031030),(1445,1441218408795824169),(1448,708168201471382084932696539167),(1454,14020070494803673833564),(1460,122105972343534686665277474),(1462,1378133375638200343),(1464,1085496717980950733),(1465,1040449725516931207),(1466,1630361895557636173),(1467,13318999609771288756258),(1470,1058470172011749515),(1471,127008761258150),(1477,1044962122311319758),(1480,175925820325920),(1482,175925820260384),(1485,129758144053347),(1486,1116991675178483832),(1492,1121522765751042255),(1493,1044962122311327951),(1494,126458200187082),(1497,8670987639222433071242),(1499,1666395090622799925),(1500,9187527987483609186358),(1502,127007486197961),(1505,15089945614031377539106),(1509,13892698187),(1514,13893189647),(1518,129206509478030),(1519,132506856521931),(1522,1612416773058781222),(1524,86441553801713007995387935),(1526,1085496717511073962),(1530,1040455772629557383),(1534,56221839815635784063762582),(1535,891425031574052344718489354278),(1536,1121530463137489065),(1537,14832820381),(1543,132506990272683),(1548,136905372819688),(1549,544998780790308896),(1550,544998780790112281),(1551,136355885269192),(1559,1360178899908419598),(1562,13651113095330338922551),(1563,109411771653782901061181479),(1565,98416425255046),(1576,1441214007125409839),(1580,1040455773166624934),(1583,69823804979453883109982342),(1584,1058470171944542378),(1586,8855274904080005603375),(1587,129204025663563),(1588,11031603344631304355874),(1590,11437499272096421175334),(1591,127008023109774),(1595,1085496717980590253),(1597,1693419988063158328),(1598,247606446115881703097323814922),(1601,1441184319505956881),(1604,13577348635934797389872),(1606,13577348635934797389871),(1608,86865244250142),(1609,100066161795102),(1612,136905372278929),(1615,539769060099315557196938428422),(1616,1116992770998689846),(1620,1085496717980688557),(1625,8486430102296889712670),(1627,1040418382992457758),(1628,11437499272096421175318),(1634,117651435413527),(1638,963872585442344983),(1639,1035883993079472151),(1641,32342123247850964247633937),(1642,1035926881885814886),(1643,9150620988537844391975),(1646,11437373169657520111647),(1649,1441214007192444960),(1653,12322888959833724805134),(1656,126454441230369),(1657,86441406191725022686732313),(1659,747805852612901954708832616486),(1666,13893156879),(1668,127007485730951),(1671,16174678176),(1672,132502963609745),(1673,129207314800775),(1681,8855419025868774957083),(1684,1067482318196007054),(1687,111829881547431942942285874),(1694,1010267275345448851108805279782),(1695,487304290122605574901487157182466651111458),(1697,8043708243427744768027),(1702,8043744286519219970071),(1707,16949685320931284633034605010952142854),(1711,1080992567254687822),(1712,1117005969499996217),(1714,113813011087375),(1717,108203104088588605979025455),(1719,1116958684124274711),(1720,8855491099955487432747),(1721,7600896314764337471503),(1727,1022435325195247754),(1733,130304208887976),(1738,136353804779680),(1739,981886983817895994),(1742,8486484144393913065499),(1745,1414162721943052317),(1749,1360149213027319846),(1752,131953677172766),(1753,203417369329699),(1754,119854888337465),(1759,2312442299146564760276648040136722),(1770,113254932422687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe22169c2d30f11 0x18c63743898eba 0x24d46d98aac8c57 0x9c226893301de) (w 0x18c039807918de 0x209c4cc86dd0e32 0x18e6094860d013e 0x2aa231fc6c50ee9)) (q (w 0x31641d780110152 0x2f2c49a464198de 0x1e1c0b9464580c6 0xcf40ac892f06c2) (w 0x19264c687748c8f 0x18e4327c60d15ba 0x9c226836102e6 0x191c19e856b09f2))) (q (q (w 0x19040ee85028c73 0x4a4322899883bb 0x113404f894f0c9e 0x14541b081dd004e) (w 0x7760ac86470c72 0x209442b89951021 0x20d446385668c73 0x18ae31589988c83)) (q (w 0x15942d346458c82 0x18e43228027089a 0x174c4a78add0d4e 0xcf40ee809f0c1a) (w 0x169e55088b683bb 0x18fa322c32b0d05 0xb241ed46478272 0x19e42ce806500d2)))) (q (q (q (w 0x1de2034c0b109fe 0xd2406a8811083a 0xcf40ac8825125e 0x3543238834883b) (w 0x193e2068ad88c8f 0x20d44638a23085e 0x22e413b81e28cc3 0x60c637801100c6)) (q (w 0x7741d786610252 0x299a008c647083a 0x55a0f1c42f0c9e 0x1ce20abc2291356) (w 0xe443ba86c51282 0x2034463805d03c6 0x9c20e81dd106a 0x9cc21a464f8c8e))) (q (q (w 0xa444914273869a 0x118c240858f0026 0x31dc13983a5071e 0x2c441158a8b1676) (w 0x137430440138a1e 0xd2440d80850f22 0x3dc45c80da8457 0x191c01381590456)) (q (w 0x107400880130c9e 0x1e64327401383ba 0x4600981730022 0x14f45ca88a90bf5) (w 0x17842db85b304ee 0x1cec29e869a8027 0x161c2bc860f0a66 0x2a742fd41dd8bc2))))) (q (q (q (q (w 0x1cec35388a7172a 0x4c2c3860f0e7a 0x21c4009c5e10692 0x177422b422b9052) (w 0x17a40b942738ba6 0x8ac0c1886b06c2 0x212c43382df0692 0x8ae0088829067a)) (q (w 0x8ac40a83050511 0x46008882910e2 0xe944fb81dd085d 0x29641ce8d950692) (w 0x240bf81890eea 0x4419e8dd502b2 0x8ae02e839c83bb 0x5fc0048dd503ba))) (q (q (w 0x186a008c33d0022 0xf7c24a41dd8252 0x440a7881c8523 0x57c0178896829f) (w 0x2094418861b0476 0x8ee008882b0f9e 0x233434e88990c31 0xb543d68160867b)) (q (w 0x2334141836102e6 0x174c4cc862f0d4e 0x214c09481590c1a 0x586008823b03ba) (w 0x1d7433886231179 0x5c43178add0eae 0x203446388310c1a 0x209c3ae81d483bb)))) (q (q (q (w 0x776008816103ba 0x21b441483491199 0x32e211dc5d30d4e 0x8ec40a830511ce) (w 0x20a443885d30d1a 0x1d5a0eec01103ba 0x1f3c41580ff81fe 0x5cc47b89bc8507)) (q (w 0x44418839d86c2 0x21b206ac0d507bf 0x441ef80d50d7e 0xe220a7c14f01ab) (w 0x208409482a71172 0x135c5934389906a 0x3dc1dc86c10452 0xf441c88027089a))) (q (q (w 0x23c069843518de 0x1c840b981710eae 0x53c1c4880d118e 0x9a0a7c1dd01aa) (w 0x18c6378433128e 0x4a430689990dba 0x21b20a7c1dd029e 0x1b643be438982e2)) (q (w 0x31bc21a80270722 0x5cc1c4875f011e 0x21b440a83050e42 0x3540a7882910e2) (w 0x21720a7c01103ba 0x29620eec14f0022 0x13430e438982b2 0x3d4077825d11ca)))))) (q (q (q (q (q (w 0x5cc140867d02ba 0x131c6d9838906c2 0x27c33d86dd0e32 0x4a422685d30c1a) (w 0x26440c481dd0eea 0x1df428f814f0012 0x40a0eec14f0312 0x3dc0c487750252)) (q (w 0x2aca081c0091322 0x40c4148871060a 0x26440ee830b01ee 0x9a081c14f0012) (w 0x209c03180f718de 0x1d7440e414f9332 0x252c436861b104e 0x77600888531062))) (q (q (w 0x205418282891051 0x58411d438990e2 0x3cc1e941618022 0x1254310859d148e) (w 0x1c841ea82870516 0x231c41784f3090e 0x1a9c4158835101a 0x174c46880710d1a)) (q (w 0x8ee04f89f114fa 0x13d21e9c75d1035 0x1b2c22a80f70526 0x236c24a847502ee) (w 0x1ec1e983d507ca 0x8ec0948999104e 0x2344353807114fa 0x27c430686dd0ba6)))) (q (q (q (w 0x5841c4423b813e 0xa4c11d899a8527 0x5640ee805d02c2 0x16aa0b0c1030a3e) (w 0x1720eec5190a36 0x18843a3423b8206 0xf446378495004e 0xa2c3ab80d3011e)) (q (w 0x5c40b9868d050e 0x1c842e984f30162 0x20d440688c71062 0x40c008882b0f9e) (w 0x2082149c0d502c2 0x3bc2124389829e 0x206c3c88827068e 0xc4440b87cb010a))) (q (q (w 0xf4e0948305061a 0x53c04285490f21 0xe24315802707a6 0x3540b0823b0526) (w 0x35344aa875e829f 0x1c84194817102e6 0x21c44368815060a 0x58406a814f1052)) (q (w 0x53e27880d58022 0x5cc41982b90f8d 0x53c094805d06c2 0x40c0ac80091322) (w 0x3540c4877d01aa 0x1b6c13b87528207 0x174c353834911de 0x5ca0b0c0630252))))) (q (q (q (q (w 0x33740e281610112 0x217441981f7060a 0x3dc0a7812902d6 0x174c34689910616) (w 0x354081823b0012 0x3540c4877d0022 0xf402883f88113 0x10d40308433074a)) (q (w 0x19ec3c188e500c6 0x5cc68482810ba6 0x1e143ba84a506c2 0x6e40bf80110476) (w 0x22406a818902b2 0xe9402f803c80a3 0x23c684843500c2 0x6e40bf84a501a6))) (q (q (w 0x354044823b02b2 0x7dc18288ee807b 0xf40b982810eea 0xc2c0c485d30d4e) (w 0x354028823b10ba 0x17d422b40118022 0x1e442687d5078e 0xe4c10d403d80fe)) (q (w 0x17e0ba866e80a3 0x16bc4464061843e 0x1762044c87b1042 0x23e1a283430516) (w 0x109a06ac1130c35 0xa1c145807500f6 0x2234081c29909fe 0x53e43d87f11042)))) (q (q (q (w 0x3d41e3830d1509 0x11ec3b8835d0162 0x1fc017416180fe 0x27e44ea8a16843f) (w 0xcc22582f51876 0xeaa11dc50f0356 0x22c4117429381ee 0xec5b88bed0dca)) (q (w 0x10542558a2309a6 0x288a117c36105ba 0x1fc23e42b987ce 0xd8446681730d3a) (w 0xb7426981130692 0x20d415c822f111a 0x1b7a117c01110ae 0xbd626b84e91356))) (q (q (w 0x209417a80d509a5 0x35460e814481ab 0x4415c8011045e 0x215c6b7847a81ab) (w 0x333423d422f804e 0xd840b9882502b2 0x8bc00982b981aa 0x4e06a836102e6)) (q (w 0x39c117c2810f09 0xd840b9847b06ba 0x4c06a8027113a 0x1afc42940d58572) (w 0x4e00982b901aa 0x288c01d8c0f17d9 0xee1b384ab082a 0x26ac2dc82770e29))))))) (q (q (q (q (q (q (w 0x135c50984e90aae 0x20d4169882081ab 0xf0c3268b5081cf 0x9c40687750526) (w 0x4c01d80e701aa 0xca206ac01102b2 0x3540ea88b9198a 0x4c0ac80110076)) (q (w 0x22604488348077 0x2aca06ac0130c81 0x3540ea83050eba 0x15ac009803b0112) (w 0xee15484008027 0xdf2044c3050651 0x35600880130476 0x13944f089811101))) (q (q (w 0x6f458f40e78a1e 0xd345bf8b15006a 0x2ecc0a083e703ce 0xd8428781b30476) (w 0x6cc06a80e716fa 0x4c28780110476 0x117c4848544806b 0xdf206ac50f1012)) (q (w 0x26aa0d9c50f01a2 0x13bc3ab80b1145a 0x444128831118e 0x1e4408c8678837b) (w 0x79e0a789ab13c6 0x53c0f380890109 0x9c1e281b3037a 0x4c01a850f01a2)))) (q (q (q (w 0xe5424f40898022 0x1a74496894119ba 0x2244088d610c72 0xf1406a8881088a) (w 0x143c01a80d1004e 0x284a009c0110026 0x4c1f6853b177a 0x13a450a40138022)) (q (w 0x56400880358372 0x121a009c0130113 0x196c18b408f811e 0x5cc33982790546) (w 0x115c5c881f506c2 0x183434e8add0692 0x2d408080270272 0x145416f8bf50dc6))) (q (q (w 0x222441a801100ce 0x23f4371414f8026 0x129c1778b1101ba 0x2eac62c8559038a) (w 0xcba0d9c82100ce 0xc0421383450426 0x22ac3a38125003a 0x6cc01384a90a1a)) (q (w 0xa9c31789070c62 0x208430686070ba6 0x1fc441a8889029e 0x4c28a801110f6) (w 0xc8c33381d8829f 0x6a20d9c0790656 0x2fd40338c590202 0xd740d983e88203))))) (q (q (q (q (w 0x6a46ab81628353 0x6a610b8311061a 0x1fc441a89c706c9 0x6ce166817310f6) (w 0x2a9a0dec3af0b4d 0x19c23281011afe 0xd1c1ec885883b3 0x79e09c869d0232)) (q (w 0x207a11dcd73112d 0x41448084e1035e 0x5860b088968573 0x9a169c0f302d1) (w 0x7fc06e81131432 0x2034463847b0ee2 0x85c0a142f5904a 0x36ac3f4431784f2))) (q (q (w 0x117c465434d8342 0x13fc0a4867886cb 0x5d4071847a8293 0x115c1b0856f02e6) (w 0x49409087891616 0x1fc441a88570c36 0xdf609c869d10f6 0x1c9c34e8a9f0289)) (q (w 0x14f413243898272 0xdf43288389161e 0x2232132c0130a2a 0x21ec3f88857043e) (w 0x20c46b9802e86fb 0xe260ac882b0f9e 0xc842df83c71509 0xf433c439582ce)))) (q (q (q (w 0x18bc09c869d02d2 0x1c444d2403d8c1a 0x844d843a582b2 0x21dc4428b910352) (w 0xc842df81210502 0xe2401e83a502ce 0x9941b0817306fa 0x174c34e862f0cf6)) (q (w 0xb7c28f81390c1a 0xb6417b40218026 0x35fc15d85970a62 0x138415c881f099a) (w 0x2dcc16e810507de 0x24c25c403d88ca 0xf60ac803d0ca2 0x21dc6b883490285))) (q (q (w 0xe941ae828104f2 0xf41b081730712 0x8416f80130ba6 0xf240dc40218022) (w 0x224010403d82b2 0x11041b585f88043 0xa0422e827d0872 0x20d441788310b12)) (q (w 0x1cd4386882b104a 0x14f404640898272 0x4e40a7872715de 0x145432881011486) (w 0x23600880210026 0x26ac51687110505 0x19c5fa84cb0f92 0x14541b081730022)))))) (q (q (q (q (q (w 0x23604680130042 0x23401ec17f0079 0xd9447b408d8022 0x2c41f0838f183e) (w 0x284c03389ab028e 0x1d32080c5d30c62 0x1344089833512e2 0x40451684b908be)) (q (w 0x764013860d0c5e 0x1944509836102e6 0x564008808d0026 0xd242ee40218042) (w 0x20c443b8d7108ae 0xc4c16841018ba6 0x233414088d70366 0x1a7433d81730202))) (q (q (w 0x147c09c85d306c2 0x84046801305be 0xc7c010c011007a 0xec412408d9356) (w 0x167427f86790f9e 0x22e43ae814d1566 0x4425d808d03aa 0x1f3c00c403b8042)) (q (w 0xca427f8679028a 0x21445c875d0972 0x18f4317808d029a 0x24c25d81390c1a) (w 0xec00980210ca2 0x1d7419440198022 0x75c00082b0811b 0x187c32f867f148e)))) (q (q (q (w 0x272451a83530516 0x231c17a84f3090e 0x20ac3e78835101a 0x241c01d80110a3e) (w 0x4e434e82b30c0e 0x1092000c0210032 0x205c3e582c70176 0x4640f38da30b16)) (q (w 0x2c41f4869703ea 0x18c4306862f1356 0xc14046403b8ba6 0x401d808503ee) (w 0x4e434e82b307f6 0x601080130032 0xb0200cc0291525 0x1cbc32687750c86))) (q (q (w 0xd542ff829301ee 0x6f45a385e1004e 0x12ec3e78835118e 0x4400981d50a2a) (w 0x92014c0210002 0x75401488b90eba 0xec40d40298042 0x84009880d010a)) (q (w 0x257418281f68077 0x6bc04b8984811b 0x6448084b911e2 0x284c02a8503033e) (w 0x24e033865106ce 0x20a04bc2dd0031 0x74080c043017e 0x13fc33c80690b3a))))) (q (q (q (q (w 0x1f3c41889c903fe 0xca407b84191056 0x25c01380f7011a 0x56401480930076) (w 0x401080130022 0xea2000c011007a 0x225c4104011868e 0xa615581c88043)) (q (w 0x13cc1828721011d 0x21cc3f08819054e 0x241c09c869d10fe 0xf1c30f403b8c0e) (w 0x84c2c68572811f 0xa8c0e481628127 0xe7c33981250242 0x1fc443d8173138e))) (q (q (w 0x14414741059112 0x18dc17d81250c3e 0x41412883611042 0x18c44f881f50126) (w 0x27c22b80b10c5e 0x41630685070ba6 0xe140ba806502cd 0xa3c10d80e301be)) (q (w 0x28320a3c1b50c3e 0x94c555414d87c6 0x16dc29e85870922 0x23d20a7c2770b72) (w 0x183431780110812 0x6c155806082c7 0x68c12a8235008a 0x442c588f51b46)))) (q (q (q (w 0x174c318860d0c5e 0xccc11a814680c3 0x183431781290f32 0x7d41a485d30c62) (w 0x1a745858b9108ae 0xa140a3419f8272 0x13a459387690852 0x1e24585819f10e2)) (q (w 0x2e440fa80610f4e 0x21ec3f8883508ae 0x18bc09c869d0b42 0x2a742fe40618c1a) (w 0x178439388f712de 0x51e2b580610272 0x16d432c853d1129 0x161c11e84070f02))) (q (q (w 0x183c13b81f50626 0xd2422b8b910dbe 0x1842f08a35028e 0x181c34e87350dfe) (w 0x15ac2d080010272 0x446274811080c3 0x20d444483490209 0x443d87f11106)) (q (w 0x5ea082c0610b42 0x189c013837f0846 0x1dbc3c081450a0e 0x8f409c87270f06) (w 0xc4c307851b080e 0x1b7c39a81f5061a 0x178409c84570162 0x18408286250692)))))))) (q (q (q (q (q (q (q (w 0x29401040618002 0x20d4388887b0ad6 0x16a42924021911a 0x2dd42f2817b0a82) (w 0x141c2d1899d09c6 0x7d401088890b12 0x2c44be88bf0e06 0x22341a4861508ae)) (q (w 0x21ec3f88883106a 0x1c9c47b85fc8043 0x20b441881390a7e 0x22cc3c041058bc2) (w 0x2c439383130f0a 0x4141a485e10272 0x8600080610042 0x1bf405d82a30849))) (q (q (w 0x95444b40618cf2 0x51e0e588ec820b 0x67e2af815f0ff9 0x6a622a81770d95) (w 0x119406488050fa1 0x122c51140c980ce 0xa1c1458002835f 0x1f8c5ca8ce3058e)) (q (w 0x192c44c89130d3a 0xd2406d88a503fa 0xcf444640038252 0x21c41a48001035e) (w 0xf6405840db906a 0x2ec25f41af9042 0x1f8c1998b91172a 0x192c44c89130d3a)))) (q (q (q (w 0x5020d9c1290692 0x10cc1f883e3079a 0x6cc0b3806312a2 0x123c446800301ba) (w 0x842b580db10ae 0x4a40d782df10f6 0xe41a834910e2 0x2c40fa80ef0979)) (q (w 0x115c33c86db0dfa 0x6bc16f8003004e 0x20d443883490252 0x3fa001c02110f6) (w 0x36e3e7882b164e 0xe620c80390452 0x4a407fcdb50161 0x10ca01cc0390692))) (q (q (w 0xe744a5414d829a 0x56401c892f091e 0xa1c4318142835f 0xc44247894b0e22) (w 0x115c2e980b1061a 0xd24094812510ce 0x56401c892f035e 0x186c01cc2df0ad6)) (q (w 0x5320a1c0210006 0x18bc06e816700c6 0xe4412860d0cf2 0xb1c43388ea829b) (w 0x1e6413d82790176 0x115c33c86fd0162 0xe416f836102e6 0xc0a1814d0692))))) (q (q (q (q (w 0x74c13640398042 0x252c14589c9036a 0x20b441483530c7e 0xc14243882b0f9e) (w 0x28d41db84f3132a 0x3ea0a1c1390d3a 0xc4c3e580bb008a 0x2e444ca86fd0db6)) (q (w 0x59c00d8ab70692 0x1a7431781430cf2 0x123401c81390c1a 0xe600180210002) (w 0x5cc4de832b16d1 0x3ee3e7882b06c2 0x65c0da828b09d9 0x3ec0b480f504da))) (q (q (w 0x28d4306862f004e 0x4e43e7882b0d3a 0xfa207dc123024e 0x3ec143814386a6) (w 0x4e4414863f1296 0x3ec094839a81f7 0xe409c869d0006 0x19e40ac8ccc81f7)) (q (w 0x115c08286da829b 0x3ec0b3814d0692 0x3ee01c860d0c5e 0x1d1c09381d307b5) (w 0x2034463850d19ba 0x84000882d1052 0x1b6c0778dbe829b 0xedc40b86790dfa)))) (q (q (q (w 0x115c5c889950622 0x28d407d814d0692 0x181c34e862f120e 0xe401381390c1a) (w 0x36a001c0210006 0x6a201cc2291806 0x236c24a84c709b2 0x6c36e807507aa)) (q (w 0x19e4306862f02ce 0x36e385843280eb 0x36c4188589077d 0x18c03a8825095e) (w 0x1c34317803902ce 0x20a441781390c1a 0x43e78835105a 0xe624680210006))) (q (q (w 0xd2409480ff10e1 0x59c322817280eb 0x69405d82c7055e 0x19e437e862f06c2) (w 0xd2403a860d0162 0xe601082df0072 0x34a07dc3d5033d 0x8743ab857507a2)) (q (w 0x5cc143828b051a 0x252c2c48c8d1912 0x49c07d892f0c7e 0x20a4415870d02b2) (w 0x4e434e8835146a 0x3ee538877481a7 0x3ea06dc2b701b5 0x9c416882f01a6)))))) (q (q (q (q (q (w 0x59a069c60d0c5e 0x115c03a86db020a 0x18bc4f880d30692 0x401c860d013e) (w 0x188417540038006 0x51c30f4039860e 0xe4079839307b6 0x19e201cc1270246)) (q (w 0x121c1a980391542 0x20a440688c7146a 0x20ac3e78835105a 0x4e434e8607120e) (w 0x3a401080030002 0xe00181390d3a 0xfbc47b84e9140d 0x135c1aa8a1a8073))) (q (q (w 0x3d426981970256 0x1ff41e8804b0172 0x1cd434e84bb033e 0x22a03ac1130272) (w 0x11ac27487d11356 0x19c1f689ff09a6 0x207c22286488117 0x209404585111012)) (q (w 0x44c01c802700ea 0x1f3c41580210006 0x43068add105a 0x2864064823a8073) (w 0x2ce4276408b80c6 0x28d4039832b032e 0x3332064c1390d3a 0x19e40b380dd0116)))) (q (q (q (w 0x84306862f0072 0xe600081590006 0x272045cb3906e9 0x1e9c37184eb07e6) (w 0x51418980b0813b 0x18a41f78107013a 0x44c2328a8f1432 0x5cc4e385dc813b)) (q (w 0x67c42b83ed06c2 0x1e9c27484d307a2 0x44c16f887b1106 0x2742e98457004e) (w 0x225a069c3490232 0x1ff43c040fb872a 0x147428d860e81ff 0x1bfc1c08160820b))) (q (q (w 0x4e439a81050c0e 0x1d2440f41078692 0x18c02785111012 0x48e3068add09fe) (w 0x48c0af80f501f5 0xc4c08281070ef2 0x18bc33d80d3061a 0x174c058869d0e6a)) (q (w 0x27401381390c1a 0x8400081130232 0x27601c83490006 0xcc414e8ac50895) (w 0x6442b40d39226 0x192c0b382dd113a 0x23aa00cc34901a6 0x2ec069c235020a))))) (q (q (q (q (w 0x1b6c0fa8735061a 0x4e405886790dfa 0xd2416f801908ae 0x3bc16380d28033) (w 0x1bf436d81f50e6a 0x115c09c80b10cf2 0xd2404e8019004e 0x8400082df0072)) (q (w 0x122400140198006 0x1882001c1130042 0x241c1a980bf060e 0x3dc30380b10b3a) (w 0x20ac0108003004e 0x441688350f9e 0x19e400c88c7101a 0xe00c880d1542))) (q (q (w 0xc010c349063d 0x18c02740038032 0xe60ac8cf08033 0x1df204ec0010006) (w 0x62427880d38252 0x90c49940ef8006 0x3bc3be80091322 0x1dd2077c0030312)) (q (w 0x319c30940fb8252 0x5743fe4107898a 0xf5400489910abe 0xc342f581308247) (w 0xc0c480fa8257 0x3d41cb8cea81f7 0x48c3fe83d702ba 0x1bfc30686c30702)))) (q (q (q (w 0x244c8844f0c0e 0x3d45d68dd481eb 0x13ec262861707a2 0x6e42528b2709ae) (w 0x1b7409c872702b2 0x27407d80090c1a 0x1df4000800301de 0xa04ec0030312)) (q (w 0x1342001c09d007a 0x2644089815b0e92 0x5ca01ec4e90012 0x115c3ba405580aa) (w 0x3be2e78bfc813b 0x3d633d85bf0815 0x1f5a07dc28b06ed 0x252c418881d0692))) (q (q (w 0x3ee18080fa8247 0x2a4203dc07b05a5 0x1a745ca813184ee 0x262427f41478272) (w 0x56e43a80a4829b 0x1f920aec2170d0d 0x5860d181a70e0a 0xc0417d8235011d)) (q (w 0xd245c886870fae 0x1a743f488770532 0x1834317807b0272 0x64c3c2419f854e) (w 0x7c40d0840e8353 0xa9c65c812105de 0x20d41ee8774835f 0x6f668487548367))))))) (q (q (q (q (q (q (w 0x160a0e2c1c504dd 0x7820e5c5570ac6 0x21b43d1844d09ba 0x786250877483b3) (w 0xe3a0e5c50f0395 0x7c628780d516e2 0x17342e4847708a5 0x7f61e8871283ef)) (q (w 0x84e23d894905dd 0xe8210dc1a70be5 0x3dc07980ed0b26 0xaa4150802a8477) (w 0x241c27f82ef00f2 0xb1c1ed423d8c0e 0x73c03c82ef05da 0x5d452242438086))) (q (q (w 0x11b43948049046a 0x99607680f302be 0x1a340b2824302d1 0x29a4013424391a2) (w 0xc24300426f878a 0x20a423988248507 0x73c0d94285905a 0x20411686348367)) (q (w 0xe445ef842e8103 0x1cb441689d10a7a 0x8e417f428d927e 0x41a149cc8911a6) (w 0x258c6ce8333041a 0xeb2083c869105a 0x1a4410d80f90406 0x73c1cc89db0afe)))) (q (q (q (w 0x1bfc2e9868d0ad6 0x14242e642998c0e 0x1dd414188348547 0x1d3c08f875e8507) (w 0x1dd40758284823f 0x209429f8ae8850b 0xaae418882d106a 0x20d4632853f0525)) (q (w 0x19ec41587cf1062 0x73c09c870d0ba6 0x25cc4d48c348527 0x472157c7b10f7a) (w 0x1cac281805714e6 0xac61c68a2a823b 0x78601381e11069 0xa6a04dc2510135))) (q (q (w 0x9441b3429b84a2 0xae61288afa856f 0x7a215dc2511765 0x94462f41e984a2) (w 0xb4655f81728583 0x14a133c26702e5 0x81c0b9405384a2 0x4be128812e840f)) (q (w 0xa52169c94302e5 0x944233429584a2 0x5ce251817285b3 0x3ba16ec2510b05) (w 0x94412340ef84a2 0x72e12881ca848f 0x1db2128c0091321 0x9ac3cf42eb8196))))) (q (q (q (q (w 0x1ce448283dc85eb 0xa0e41a87750506 0x1db20e2c3910389 0xc2ea42f785f2) (w 0x1a4410d89da85f3 0x174c303868d0dfe 0xc1e28589d085ff 0x44c19689c102f9)) (q (w 0x3e4186c57d02fb 0x73c47682ed01ba 0xdc413d85d30d1a 0x9ec1864311860a) (w 0xdc417480dd01f2 0xc362e9868d05da 0x1ef217cc2df05f1 0x9dc687431f8fce))) (q (q (w 0x5fc194c3710643 0xc7c3e0832d8692 0x1ec417c82df12ae 0x1a342d843318006) (w 0x22d419843338ba6 0x1d5a19ec721066b 0x9dc5c883619a22 0xacc182880b09e6)) (q (w 0x4e434e8335067a 0x96a19ec33105be 0x280c1498371064e 0x1a340e782e90cf6) (w 0xb0c429425b8ba6 0xeec10a832705fe 0x96c12282ab02fa 0xba417680dd01f2)))) (q (q (q (w 0x1a740bf8331039e 0x1bfc2e9868d0272 0x15ac18287df0c0e 0x5f619e8251066a) (w 0x5f44168c5110fd 0xcd409c869d060a 0x9dc47781b282fb 0xc140be817f1a1e)) (q (w 0x1a3419e8251066a 0x96e09c85d30d3a 0x96c41683490651 0x5f419e817f060a) (w 0xc45a87c482fb 0x270c186425b82fa 0xd24074817f04a2 0x96c66b81390d3a))) (q (q (w 0xc3e2883505be 0x5f60be888310f6 0x22ac3a381d30201 0x20b441881710a1a) (w 0x174c34688d10f62 0x20ac41889c90342 0x11422441018f9e 0x1f3c416872911a6)) (q (w 0x147428b85c884b7 0x1a4407c81968527 0x88405d805e8557 0x11400d81a3046e) (w 0x234c63682e905da 0xa0416181cf0e52 0xbfe45a87b08587 0x143400e81a1011d)))))) (q (q (q (q (q (w 0x96a193c8ab0952 0xa043e480fb05f6 0x1a744158831119e 0x96e2e9867b0272) (w 0x1c6c052c2930149 0xa9c2b583298c0e 0x344c4f080908663 0x48c3e0409187da)) (q (w 0x1c443e041238e22 0x6a638881a8866b 0x3c409e433d84b6 0x18c4346825101ba) (w 0x1bac22882a286cb 0xa8e313861f032e 0x1d5c3ba830302e1 0x22f41bbc70706cf))) (q (q (w 0x20a4258805901ee 0x18bc28982df0122 0xdf60be88310c1a 0x26ac1c0caa30ee9) (w 0x286a0b7c16f070b 0x65c1aa850309ae 0x14340218501022a 0x12c402c80f71156)) (q (w 0xdf4412807b02de 0x18bc56e869d0e6a 0x20c43d8860d0272 0xb7c3e7882b105a) (w 0xa9c194411582fa 0x22d419881148653 0x5fc39580aa822b 0xd2426180948157)))) (q (q (q (w 0x52c0be43318156 0x28aa08ac11502fe 0xdf6004814b91d2 0xdf41a4872b0129) (w 0xe360bf817d0156 0x65a08ac8b50229 0xbbc34880f9074e 0xd245c883958982)) (q (w 0x12c43f4847f00b2 0x4e434e82df0e22 0x174c318868d0cf6 0x1c6c12d82a70526) (w 0x5f408a856b0c0e 0xcc61be833084b7 0xb0a1bec38d04b5 0x1a7441688310d26))) (q (q (w 0x174c346867b0272 0x167452f82ee871b 0x1f5c0d1811306ca 0xa9c14983490d0e) (w 0x1c6c12d837d071a 0x4542e986070d1a 0x6427f41158ad6 0x213c00f85288033)) (q (w 0x17b408180830b4a 0x115c30386ff059e 0x13fc17d8735020a 0x1a745c883d9024a) (w 0x34f2041c3490272 0x214c03d81490436 0xf64092808310fe 0x69430386ff11a2))))) (q (q (q (q (w 0x28cc15282e305c2 0x7d42e9863105f6 0x41434e8b9108ae 0x20e1a481390e6a) (w 0x526388879910d9 0x96e41882d106cd 0x9bc3fe8a6900b1 0x45416f825b104a)) (q (w 0xddc3f7425b905a 0x5f42e988d10eba 0x96e3d8825b1062 0xbec00c82e31465) (w 0x115c5c8810503ea 0x1cd434e856b0692 0x96c2e986310272 0x5f42fb856b0106))) (q (q (w 0x1db200cc25b022a 0x96c00c80838326 0x2e4406983d88033 0x4e434e83490326) (w 0x96c041801904b6 0x277a00cc2df056e 0xcf445a40d38336 0xc1a00cc56b0032)) (q (w 0x1304040865d003e 0x234c39481a3042a 0x73c348830d06de 0x1a3433d825102fe) (w 0x56430386ff0ba6 0x206128856b0532 0x2c0c5d489df007d 0x64004817f0412)))) (q (q (q (w 0x1cac04c403f82fa 0x5f400c809982fe 0x2040c8879682b3 0x1e7a040c2510532) (w 0x22d427380811492 0x1de414c87808323 0x5f42618018842b 0x20417a886884b7)) (q (w 0xd24082819104b6 0xfc10488b502b2 0x6408a81390e6a 0x99c2db401982fa) (w 0x1f8a01fc59507c6 0x4563be8be9122a 0x28aa01fc03f1455 0x5660be8019093a))) (q (q (w 0x9618180eb0049 0x3ae0ac81930ef1 0xf1c10d82e10d5d 0x1ec51981250242) (w 0x1db418082fb07b2 0x2e443c0876f0efe 0x15ac22b81930692 0x4e434e85a10bee)) (q (w 0x1bfc2e9863111a2 0xbba075c0eb0c0e 0x2092090c4c10556 0xe020c8c82d13b6) (w 0x1ec3fd846106aa 0x2b742e988d101ee 0x1ee25d87cf0c1a 0x1ec3d881990709))))))))) (q (q (q (q (q (q (q (q (w 0x1641cc828500ae 0xb7c41688250962 0x5f43068add02b2 0x1ec15380a480f7) (w 0x2962b586070e36 0xe9c0d182530241 0xd2422b86871722 0xa9c14984b100b2)) (q (w 0x1a34318871b00f6 0x174c303869d0cf6 0x5f416f80a50272 0x296383875680f7) (w 0x143446180750452 0x1ec4258805901ee 0x20ac3e782df116a 0x174c4688825105a))) (q (q (w 0x306203ac17d02b2 0x12c402c8ae90a7a 0x209430386ff00ea 0x5f400c8159105a) (w 0x22d4075807585be 0x660be807b0032 0x12c402c81930429 0xb7c03d80750032)) (q (w 0xa1200cc15902fa 0x5fc0ac817d00ae 0x25203ac01904a2 0x2b7403a89ab116a) (w 0x640bf80570c1a 0x640bf872b02fa 0x2b74142407582fa 0x73c177407b8c1a)))) (q (q (q (w 0x1a3404a8d9d06ca 0x181c38d85bd0ba6 0x1f5c08982a70012 0xd2434381a30e56) (w 0x56403a807b054e 0x640bf805704a2 0x177c100407582fa 0x9440c885050c22)) (q (w 0x1cd428184d71356 0x22d430386ff0272 0x5fc16f872b0372 0x5f40ac80750032) (w 0x41c082808080f7 0x1cd431886dd00f6 0x22d409c85d30c1a 0x140c4d581b909ae))) (q (q (w 0x5fc02b80750e56 0x660be81590032 0x1f043d887bb0b5d 0x22d400c80130ad6) (w 0x7bc0d085d880eb 0x25bc63683450686 0xa4c2e9868d0162 0x1ee15386070e36)) (q (w 0x8b432b8345074d 0x178c29781d70cca 0x1a3407c80f10a9a 0x167433485d11226) (w 0x944153809f0ba6 0x1eec3d482df110e 0x1f143e080818f62 0x1d400c80130a3e))))) (q (q (q (q (w 0x306c3e24075916a 0x126c1038d94812b 0x254075c00902fe 0xb7c3e288870f62) (w 0x22d403a80190026 0x5d4021866a80eb 0xe1c21081b504b2 0x3c41a2834318da)) (q (w 0x9441b8868d01f2 0xa0415385d30b3a 0x1ec43d487bb137a 0xb7c3e288870f82) (w 0x20d439088308087 0x1c44446409580ea 0x4e434e82b2820f 0x41c03a82df0e42))) (q (q (w 0x108204ac075012a 0x1bf4335836d04b2 0xa4c0d0813d0226 0x1c6c06e80f118da) (w 0x181c2ce868d0c62 0x3c615382510ba6 0x254083c00903c1 0x18c408688ee8243)) (q (w 0x4361a486a70d1a 0x10c18280f10241 0x25400c801300ea 0x5d422885cc8243) (w 0xbbc32e81cd0a12 0x83c1b281b50c3e 0x1bf419783a70226 0xbec34686310e36)))) (q (q (q (w 0x174c303836b0602 0x1fc443d82a701e2 0x2541288121106a 0x4c28f856b0086) (w 0x24aa021c0750032 0xd8204ac4f911d2 0x13cc40580f184ee 0xb7c41a88c70f62)) (q (w 0x10c03a80190026 0xbba010c2df0042 0xa8a021c0f9039a 0x41c0104121841e) (w 0x41e08685d28043 0x8601080751386 0xcc0d58135025d 0xafc12440758a1e))) (q (q (w 0x155c23582b9037e 0x143c06a81f11102 0x4be0098223116a 0xaec09ac3e71315) (w 0x220423580e7027e 0x17412380d5025e 0x4c11188b500ea 0x8416f80190a1e)) (q (w 0x86181807a8027 0x48a03ac55d1715 0x1a4c4de40d585be 0x68c09040e79062) (w 0xbec180832f074e 0x10c149810706d6 0x181c34686310e36 0x41e15382510ba6)))))) (q (q (q (q (q (w 0x16b467b860b088d 0x1c3433d871b0cc6 0x4e42e986070c3e 0xa043e482fb0602) (w 0x1f3c4158831137a 0x17dc00c851f0ad6 0x15b451541218026 0x3f43ba41238962)) (q (w 0x1a4c0ab87070eae 0x20a441587cf01ee 0x4c25880590246 0x4be17f80fd85be) (w 0x16401281150ed9 0xb7c00981230962 0x9645a812f054e 0x4564d58b030f61))) (q (q (w 0x9441887c901fa 0x48c06a40fd8026 0x35607e80250026 0x2c0c4d587c903b1) (w 0x9407e82a701aa 0x4c09184b100b2 0x41c45a402585be 0x15ac01280990412)) (q (w 0x27cc00c80130a3e 0xe12012c0130032 0x20943d8816f0e56 0x840a240d59062) (w 0x1262010c14b0a3e 0xfa4318871b0526 0xa9c2e9860700f6 0x6401080d481fb)))) (q (q (q (w 0x286a010c0250026 0x26ac6cb87ef0726 0x1cd446880710e56 0x4e42e9816f0d3a) (w 0x20c441488250f62 0x9400987cf1056 0xadc010856b0652 0x482010c8b505be)) (q (w 0x1f241a9870913ce 0x4e434e80fb0042 0x15ac3e7882b1062 0x3f2010c0190a3e) (w 0x840d4856b0692 0x4c4f980190a3e 0xcc400940218032 0x26408388b50042))) (q (q (w 0x4c00c851f0ad6 0x4d42f840218042 0x174258809100ea 0x8400c80130a1e) (w 0x2cc46e8a4a804b 0x4c010850f004a 0xec44140138032 0x86490807a8033)) (q (w 0x872012c35118f9 0x2c41f482fb050e 0x180c546804d004a 0x24fc417883101f6) (w 0x4e434e882b105a 0xee009809f13e2 0x1e82026c34f10fd 0x162038c78304c6))))) (q (q (q (q (w 0x179c3b68145064e 0x234416f81930126 0x27c4f885d30d1a 0x181c38d85c90526) (w 0xc4d440b3854e 0x1a7407d80b281ab 0x3f628380b38272 0x7d400b808f0fad)) (q (w 0xd245c880930bce 0x1fa43e08457015e 0x8428385c901fa 0x27c4f881390d3a) (w 0x181c38d82a70526 0xec009815b00ce 0x12c43914017916a 0x1ef442780190206))) (q (q (w 0xb7c0d3804d0a0e 0x181c38d82a70526 0x214a00cc15b0166 0x4c00c87c1033e) (w 0x5e45a80170076 0x1e6a00ccd2f1475 0x21b42cf81e70e0e 0x172406a80190f72)) (q (w 0x181c38d80210a0e 0xb7c00b82a702b6 0x5e45a803b0026 0x4c1048003055d) (w 0x1cac1384019916a 0x62010c17f0f7e 0x5e00b86070e36 0x221457880130f05)))) (q (q (q (w 0x4c00b81390d3a 0x25841b48c6c8077 0x23e1538673039e 0x107c03184311049) (w 0x2a34302839107a2 0x20bc41881cf13a2 0x174c33d882d127e 0x27c4f886070dfe)) (q (w 0x572049c0170026 0xe5412840af854e 0xec0868349039e 0xa4c05787e510fa) (w 0x1c6c00b8093054e 0x181c33d868d0c62 0x6ba00bc0130ba6 0x22ac2868125003a))) (q (q (w 0x1643b684a901ee 0x2043e2401d828a 0xa000c0cd0002 0x294503403b8962) (w 0x20c4001869302e2 0xc0c00e40818f62 0x147c16f808100f6 0x174c34688d1002e)) (q (w 0x2ac001401d916a 0x147c000407b8f62 0x2812000c01d002e 0x8406683490dae) (w 0x740bf807b0002 0x22d400981390e6a 0x5e0d1834c8003 0x762c483530b59))))))) (q (q (q (q (q (q (w 0x2212040c0e70001 0x1c6c15382930b5e 0x204153815d0c0e 0x1102040c0130002) (w 0x231c5ae827d0806 0x11742c48099106a 0x20ac41788310502 0x4e439a870d05be)) (q (w 0x174c33d80170102 0x23ba049c0010026 0x4c09c869d0fda 0x404989310126) (w 0x18c40408093018e 0x600085d30d1a 0xd9a040c00305fd 0x402049c8310f5a))) (q (q (w 0x24c02c84190d26 0x17dc53a89ab0f62 0x20c4040882b0f9e 0xb7c0008013105e) (w 0x2943fe8824814b 0x20b4049805901ee 0x17dc53a89ab05be 0x20c441587cf0102)) (q (w 0x1ec4009882f0002 0x143402580248127 0x70c02c8a8d0ae6 0x1ec4049851f0076) (w 0x27c4306862f0b12 0x1c2437582df013e 0x404085f714ea 0x3ec3e7882b105e)))) (q (q (q (w 0x20c400981390d3a 0x17dc53a89ab1606 0x20ac3e780010102 0x96009882f1062) (w 0x19ec03c80ed0645 0x73c12182fb0602 0x26f43e485d3005e 0xa0441587cf105a)) (q (w 0xd4c38685ac8077 0x26f43e4813905f6 0x147c040c7210502 0xec08a87c88127) (w 0x16240498721106a 0x20bc3e78001004a 0x1ea012c8310026 0x1d5a01dc025116a))) (q (q (w 0x9f4220843f048a 0x26441a88c70112 0x4e42c4870f0e1a 0x9401d828100f6) (w 0x1f3c415882f1062 0x2e42012c01305be 0xb7c09c869d011a 0x1e0a01dc013004a)) (q (w 0x4142fb81610b86 0x1e141a481390e6a 0x73417640898326 0x2960e287388127) (w 0x401280890075 0x152c334403b8026 0x11e45298b7502f6 0x147c143899d1786))))) (q (q (q (q (w 0x2d2c1a4812b140a 0x1ea43dd831f0f4a 0x255c3e287c10f7e 0x27c401282df0006) (w 0x1c9c34e809f129a 0x130c044c0130272 0x2ae45a803b0372 0x4e434e8c510049)) (q (w 0x3e404940b38156 0x19740e1818f01ae 0xe7c13c827b150a 0x24c41a586870622) (w 0x22146b8888d0692 0x22404680b310ee 0x5fc012800105be 0x19ec00b86310d1a))) (q (q (w 0x4c01d82510ba6 0x24c43c140018156 0x9414080b30606 0xd62012c0ab0026) (w 0x5fc00080250e56 0xbcc4d840018076 0x19cc54282a505c2 0xbec2e9867b07d2)) (q (w 0xee0d9882c804b 0x234a044cb770aa5 0x1e0a046c21104f2 0x174c346867b011e) (w 0x1941da408f8606 0x1672032c5d311a2 0x74c0ba83930552 0x6d430f86fb17fe)))) (q (q (q (w 0xdcc1a883530e12 0x181c37f81390d3a 0x25bc1a887f48127 0x1bfc09c869d06e6) (w 0xc0469f40ab8c0e 0x21f4047810c8167 0x194049408f815e 0x1cac0ce87571376)) (q (w 0x42d083731356 0x20ac3e781390d3a 0xc2fb8013105e 0x4c49f87b10d26) (w 0xb7c3204065905a 0x24c58183848127 0x1443b6406580ca 0x68c11a861f051e))) (q (q (w 0xd243438457074e 0xa2417d83030602 0x174c31888d10b42 0x19415382930002) (w 0x6445a86070e36 0x19200cc6070e36 0x6400985d3011e 0x24fc146819080a3)) (q (w 0x181c37f800105be 0x14412880190026 0xe9c348819680cb 0x4341a481cf0982) (w 0x10c05787e510fa 0x94403282a70526 0x18c438d801900a2 0x174c303867b0d1a)))))) (q (q (q (q (q (w 0x1a43ab40198026 0x26ac395819d0eba 0x4e434e801906e6 0x10e17f86930006) (w 0xbb41a8827b1389 0x1a741b9896f05d2 0x1462e9868d0272 0x10cc1c88adf17bd)) (q (w 0x1a4c0284065886a 0x20b402181cf011a 0x643e7882b105e 0x10e00985d30cf6) (w 0x1a616f80030359 0x162047c8a30ef9 0x1d74068877901fe 0x64c00c851105be))) (q (q (w 0x23c3be80430026 0x64c5c883d90252 0x1a409c869d0692 0x6602180830086) (w 0x64c3c44069916a 0x10c09c869d132a 0x15c0cd874c8107 0x47c0698d42811f)) (q (w 0x19cc0d280251606 0x320c0478783073e 0xd2408281931722 0x10c03480190106) (w 0x18c409c87350d3a 0x4c30686dd0ba6 0x5fc0e7830c8033 0x255c196402584a2)))) (q (q (q (w 0x1ec00082df0006 0x5fc0dc872b0032 0x1a645a80438032 0x9442e9868d0075) (w 0xc4201dc0690032 0x1ee43a88890692 0xd241b781050619 0x5fc0e7807b12c2)) (q (w 0xc84498407b84a2 0x1cd403d887d0107 0x5fc2e9867b0272 0x6400980010076) (w 0x1c201dc04300d2 0x92038c17f0e56 0x24c40828d9d06de 0x26ac04c8071073e))) (q (q (w 0x1cd434e872b00ae 0xec02180130272 0x6600c817f00d2 0x3c2012c8b505f1) (w 0x1a7441a84f30f56 0xbe401280010272 0x4e434e82df01d2 0x40758018804b)) (q (w 0xf7201dc8b5004a 0x174c3468309014a 0x62021c60d15ba 0x1a3409c87270506) (w 0x9443068add0ba6 0xc844774069804a 0x4e434e830500d2 0x1a6000802502fe))))) (q (q (q (q (w 0x1a441a80831111 0x4c012817f0076 0xc0c04e40258002 0x94548827712de) (w 0x140a01dc0010032 0x9401d817f15aa 0x600080190026 0x4e04b83af03c5)) (q (w 0x2a445ef82690865 0x225c3d740198aaa 0x225c18540258002 0xa2c16381628077) (w 0xfa437e80b1046a 0x15ac08c83470022 0x1e4440e8817101a 0x41de8001010a))) (q (q (w 0xfa4145806080d3 0x440b87cb101a 0xc08c85f70bae 0x1e441a3881d0f5e) (w 0x1a440d880d010a 0x18644b88b50002 0xa034c0010076 0x403487af007e)) (q (w 0x40ea403f916a 0x202402d8b1880e3 0x1c453c8113076e 0x1a400180550eaa) (w 0x4288881b101a 0x1fac3c84055807e 0x1541de407b9172 0xb4c28140558002)))) (q (q (q (w 0x5cc0428ad517be 0x16843d780031772 0x147c01f800100d2 0x1daa01fc8b500aa) (w 0x225c01f405591ea 0x207201dc0010076 0x2034185803f8e22 0x14d2041c03b0002)) (q (w 0x1a7400187c10502 0x20c1b1803b0272 0x1f14362876c8107 0x23e04181390006) (w 0x1a74406808500f5 0x1ee1b180010272 0x13543d8408f811e 0x2ac2041c0830006))) (q (q (w 0x23c04180938002 0x23e15b803a8107 0x25e01d81490669 0xfa43ab87071355) (w 0x1ec414085d3085a 0x20c3e7882b1062 0x61c26540998076 0xb401d80670222)) (q (w 0x26204ec083011e 0x20c104809d012e 0x76166801c812f 0xb6a04ec7110075) (w 0x21b466987650e0e 0x3c44286c900ce 0x20c047802d1062 0x262007c03b012e)))))))) (q (q (q (q (q (w 0xea007c00f013a 0x3e00787b1066a 0x3e00782090105 0x25e2898b3b0959) (w 0x9dc219806301e9 0x20ac2e985b917be 0x2f7c21940998076 0x296054829a813b)) (q (w 0x2f7c28a82050866 0x155412589f31522 0xac202bc0571146 0x25e041800f012e) (w 0x20c00784b10561 0x53c2a88792815f 0x20b421487570e0e 0x3c3e7882b105e))) (q (q (w 0x31e01d80970106 0x1e6422b814f10d5 0x23c00780570766 0x31c01d80970106) (w 0x10cc0528502812f 0x2f7c5448515040a 0x155412589f31522 0x20c01d808f012e)) (q (w 0x12d42cd4097801e 0x10a42b0875712b2 0x1f3c0478aaf0132 0x25c04180af1056) (w 0xc5a04cc00f0076 0xd2422b886b10ce 0xec00085d30f32 0x20c05788a30132)))) (q (q (q (w 0x42c0774099812e 0xc6c0ef8c010136 0x3428180a91576 0x1214515840d0866) (w 0x12dc5658a910632 0x2642aa8adb0496 0xec047802d012e 0x1e2a006c00f0106)) (q (w 0x1a14016c7510e0e 0x27c3188c83129e 0x174c3dc869d0e6a 0x9ca02bc0570272) (w 0x17bc3df40978692 0xec0008057015e 0x3c00687bb0f62 0x20c1048083011e))) (q (q (w 0x2032007c363001b 0x3c01fc001007e 0x66c3aa400f8076 0xfa413b827f1a1e) (w 0x44068791068e 0x340418b030076 0x2ac40068363001e 0x1f9a006c001001a)) (q (w 0x1ec2007c7c5146e 0x18201dc00d0712 0x1c443d8403f807e 0xfc03083630006) (w 0x15e01f80031b62 0x18414084570075 0xffa01dc03f06c6 0x1f044d282db0e0e))))) (q (q (q (w 0xec1b1800d0ba6 0xee030803f00ae 0xfe679807f00a9 0x15625b8a130b31) (w 0x3e001800f0f79 0x137c0ca85910ca9 0x4ac00283130bf2 0x1e941a484131696)) (q (w 0x1c9c39a80690502 0x4e421d869d0e1a 0x1ea43d8803b0f8a 0x3400187b50f76) (w 0x249461740058146 0x1a416a86150af6 0x1d4421e89a3001e 0x3400187b5000a))) (q (q (w 0x401d830b06c6 0xc2c0018db0800b 0x82400280010076 0x1601d80930076) (w 0x3e06780c502a9 0xc3d884d50009 0xb1c399828e8007 0x1bf4468823503ea)) (q (w 0x174c00880b107d2 0x20443c88119068e 0x440687cb102e 0x21400285a1001a) (w 0x8c8970002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,16644522142),(2,1966266),(3,1805962143481282566),(4,1761313),(6,1695930),(7,6936782004019558244492),(8,102257668653087),(9,4888640140241837245148121266585632),(10,10551893420373096783894),(11,166042362306595),(12,75264524655623514420068519),(14,7464223873909345674024313214599202),(16,1121524960679772193),(18,102265184960542),(19,14362820694),(20,19109741775203183226652356906829799434),(21,264949393471234821048244518918),(22,1121483170647343120),(23,34155843964615892427595790),(24,127008760782983),(25,1058472920454586482),(26,14698135585),(27,11437526324480443850790),(28,126450682568735),(30,12618559321049605070875),(31,708148853788291773414884245535),(32,1080982120619196528),(33,1040398040214986777),(38,8855491124144945102947),(39,129207314800782),(40,18943527324513387903853903513211125792),(41,9187564043226314096687),(42,136903895802001),(44,14362787926),(45,986406528108871734),(46,129208120197234),(47,1346594981489491974),(50,108207753240108960928555046),(51,14698537099),(55,131956093378672),(56,12483739763),(58,9187519004480456212649),(61,136351925395488),(64,34156139360230597164548128),(66,12215099446),(67,11437499269896189689875),(68,2434166482744992814041768730624034),(69,1000352269497775491762478137376),(70,11142315362309238022189),(72,1080993118353580239),(74,1058472920723611763),(75,34458075473573741372719136),(78,1085496168627691662),(79,416),(80,481935193746874447),(83,9150404802557564420126),(85,163354147403327258089368422175683916349472),(88,4026990624),(89,3991996744684384869592982976155753736374108194),(91,247603725516224686323537100806),(100,2454419164255842100553733996929030),(101,93696215596118192817561625),(102,131951999451169),(108,1787947744971800582),(109,9150670556728431075470),(122,130869909538296972857040910),(125,1441214006856851488),(135,435608955238972837932116600709331397296138),(142,136899936370718),(150,465521978768795551508016021619),(152,136905372786737),(156,413),(160,1080993112984207494),(161,3221594144),(162,1761304),(163,1121528813869031456),(166,7600450414419017719822),(168,117659958239255),(169,436941170468586717118562470338356907819023),(178,1288047087694594070),(179,1288047087694594062),(180,1288047087694561294),(181,17044175241230),(182,1121520566727778418),(186,1823976541990764550),(187,1841990940500246534),(188,409845160357314579),(192,12322906976431257542670),(193,1085496718316396658),(198,517972787932028935),(199,58830448975883),(203,1751918947952836614),(213,1058472920454709362),(216,111234457600773039487164461),(218,14905419600110310195234),(219,92918531571846),(220,10604478497),(221,99515601338502),(222,8523328107241296805904),(225,194621209362531),(228,255045873156951779398740230154),(229,72846451641938078321229871),(234,12214755382),(237,517972787932479526),(238,202317723639856),(242,1080984319642722416),(244,8523413684433464639535),(245,569514684466311547505743290383),(249,7302553858654636807934968194465862),(251,916177787546131378791088799762),(254,914293953456300074),(255,282276625233717865230715060255),(257,7261870192064704909931283600498710),(260,16711401505),(261,15637487750),(265,51512250300960634298956224269637640214),(271,34155844108738227463258143),(272,10994736881380184383498),(273,1058472916629209118),(275,86867257516055),(277,74961924193771443048415346),(279,131944684052504),(280,12322780866295170981919),(285,193140409412957761349448032266),(286,156547669236452464418905822690118446866454),(287,79168125919256),(288,100059249369111),(289,8782565639842110285384908540207126),(296,704545),(306,2150190451166623591223145204506647),(309,62678270173213),(310,14942272545964605792262),(314,1396146123604959254),(328,6693457639999320171120349900070922),(330,71032915266509249379713071),(335,127248593081348227099713558),(342,11289668611578937106450),(346,102816485367922),(350,1017931725836279922),(352,69823804979453883109654575),(353,53175408126124311449108911534423597103),(357,9150666024530091565088),(362,927828394320977935),(363,74962256181103973447884832),(364,72544035498868365467181078),(366,71032952232041246001872943),(373,767570581391386532721635745822),(376,6714970653592272502815),(377,14351922699557398528015),(379,391225626700386098492039684126),(382,74962256289203565623631904),(389,12214255649),(391,25841274978329),(394,594280738806936846278479700010),(398,129207784546474),(401,411077715827796721407849408258558233034758),(405,14942074387581001416719),(409,7896026205545046663206),(411,74962256072979097403523103),(412,1040445325591035990),(427,136905372336297),(430,2176931999320511864846),(444,8486322008206566809616),(445,13355924648407215857675),(447,1693419988130259017),(449,2028456387322359838346022978994186),(457,14351814606019314769930),(464,12027664488512367419398),(465,968390482010357899),(470,47834259308566),(476,26297162157928485549760538),(485,85214298890254),(487,16108069005),(500,4026925088),(501,132501688426545),(507,1288055334031769617),(510,1630361895557537869),(514,1612345298024603689),(517,1072086298937728802744458010638),(520,391843406298734606),(523,8670960626971792859293),(532,3689560502618242146321),(533,1504245711217672206),(539,968389382498762887),(545,1121528812595151024),(549,1017933926738837618),(555,3959816224),(556,143617366974359995321851920390),(557,118211795902578),(558,1657386792460615727),(562,120410953375858),(564,118211661160562),(566,463901001343385614),(567,8080637785666051260531),(568,75264524660099074420359198),(573,355810211233259542),(575,8855473083357954695207),(576,124259109585010),(577,7600878300365559554063),(584,517972787999858726),(585,136349911769116),(586,409868250168680467),(587,8486213873437535256623),(589,10604380193),(591,1540278906820018198),(592,544998782669348889),(598,16711868620),(601,13892845710),(612,86445796998760752275210287),(615,195611453197918226425913270294),(621,63779258458189),(633,66524144861216),(635,1080992564033462302),(636,129208120172751),(638,117659959279639),(639,17594266599438),(644,194620672491619),(646,10551929453568162258970),(647,129208120270962),(648,15705358563),(649,15436898419),(650,15705333875),(662,522480784801194034),(667,2066251526631850164238),(675,13208413748962376736809),(679,1058456975187476648),(680,3221487645),(687,463918595677175822),(690,1540278906819895327),(691,8121114680),(692,1441182670641324064),(718,30790016974870),(733,544983387359035417),(734,1666451723256750181),(735,166029410197518),(736,12214255644),(741,63779392602162),(745,432),(749,1080977165501472815),(760,9187537018878160076914),(769,517976086736068650),(771,420),(774,428),(778,424),(783,14315123789751604543522),(784,2312442301262406305528384630046738),(787,15089887040847405711394),(790,10994750418568285085706),(791,3514655),(792,3547451),(793,98968060395688),(797,118201191227415),(808,132506856513737),(809,708163969013848120573620240416),(814,3187043),(817,3186987),(825,481918149437308975),(828,17594266632214),(829,3547439),(830,63228026216470),(831,3186995),(834,114860719424482289627127837),(836,247723820377620494),(838,3547447),(851,3547457),(854,3318099),(856,1035908187906162790),(860,113808983547975),(865,3514703),(867,1657386792527921199),(868,1080944184179867760),(878,3514715),(879,66528171753532),(881,1116972981198831736),(886,32988503212049),(889,113812741644303),(895,3449191),(897,3481963),(899,16711393425),(907,26391433527334),(909,3449203),(912,544997681010171936),(914,136351656050720),(916,463901001410535438),(917,16711418013),(923,481935193209561117),(929,132506721845357),(930,282282369181081190045405478946),(932,188030649032726),(952,355810211233259546),(957,270241818246037521),(967,252227419736555537),(982,14429692049),(993,9150666053128802877545),(995,113260301500449),(996,62126433886240),(998,819735405792378934),(1004,5839142934),(1005,842271545871089778),(1021,12618090908207934595091),(1029,30789479956497),(1066,157785757630486),(1069,986406525491798130),(1074,58830449360938),(1079,2028471242300489109506482273075206),(1084,931005871429635979609993838622),(1091,819742001720664094),(1100,3383583),(1104,235851083202582),(1109,10551929453568162258958),(1112,132506923385005),(1114,1302574),(1116,16644489273),(1119,3481959),(1120,29922832695026112912244742),(1128,3547423),(1129,11142297321521979711530),(1131,1441214006924009504),(1134,1085496717980836020),(1137,986399381619105906),(1139,981884780364947479),(1152,990912325082046578),(1155,3449143),(1168,126450682765367),(1170,3481903),(1171,98967590625448),(1172,120410953302163),(1174,3383607),(1178,12765664862997775466522),(1180,9150638968851158327395),(1188,8486430115490425069607),(1191,3416411),(1193,8634112154473641828406),(1195,1116992773749678110),(1198,1117024661197946937),(1199,8486484121853924925523),(1203,128653330300989),(1205,74962256073004386170961950),(1207,3758489632),(1209,8633787858466026315806),(1211,8892141388778314014750),(1212,8855148803294063091727),(1215,321),(1217,30789479899153),(1218,127007485706375),(1223,1531950),(1225,8486484158686758821927),(1232,93693817303194937204064271),(1234,8855364983772758269967),(1236,1116979576859156510),(1238,226507516444728),(1239,113813010628679),(1241,1117021357562339383),(1242,175925081931805),(1244,71032952232058840738758770),(1246,62126165450784),(1249,16643465271),(1253,409870999954382877),(1255,113260167282749),(1256,13208332681418425950255),(1257,118211392708743),(1258,129207784136843),(1268,810742502202261534),(1272,3416427),(1273,136905372819687),(1279,1058466323049865370),(1284,8486322015906839584791),(1285,16175136817),(1287,30239791251481),(1289,14832853192),(1297,1761484),(1300,8670956116774760177821),(1301,2040012),(1303,15053083657681976754216),(1306,175929981050912),(1311,32342566095827116572925966),(1312,11438098318466759311382),(1317,129208120082546),(1318,1612416773058781282),(1321,4464639043075850993704),(1323,126454307012669),(1324,136350046027809),(1329,990912327095312498),(1330,1080993118353334442),(1343,311),(1344,8670987648570161209459),(1346,14315123789751940145186),(1347,175925618802717),(1349,1116972981198831730),(1350,1630365194696540234),(1357,16174678121),(1361,32989040082969),(1363,1040449725517127830),(1365,517973337956999210),(1368,10670751777),(1376,945853786403782712),(1379,109407246106646),(1380,247724370401951767),(1389,1121528813870309583),(1390,3514711),(1409,16711409821),(1413,1441184319908610073),(1420,616566985978863333128791556303),(1429,1058466323184050376),(1434,1080993118353195178),(1435,1080993118353457354),(1436,14905419600110645796898),(1437,1085496717980852429),(1444,819754099772031030),(1462,1378133375638200343),(1464,1085496717980950733),(1485,129758144053347),(1486,1116991675178483832),(1499,1666395090622799925),(1514,13893189647),(1518,129206509478030),(1522,1612416773058781222),(1535,891425031574052344718489354278),(1563,109411771653782901061181479),(1584,1058470171944542378),(1588,11031603344631304355874),(1591,127008023109774),(1597,1693419988063158328),(1601,1441184319505956881),(1604,13577348635934797389872),(1608,86865244250142),(1609,100066161795102),(1612,136905372278929),(1615,539769060099315557196938428422),(1616,1116992770998689846),(1620,1085496717980688557),(1625,8486430102296889712670),(1627,1040418382992457758),(1639,1035883993079472151),(1642,1035926881885814886),(1643,9150620988537844391975),(1646,11437373169657520111647),(1649,1441214007192444960),(1656,126454441230369),(1657,86441406191725022686732313),(1659,747805852612901954708832616486),(1666,13893156879),(1668,127007485730951),(1673,129207314800775),(1681,8855419025868774957083),(1684,1067482318196007054),(1694,1010267275345448851108805279782),(1695,487304290122605574901487157182466651111458),(1702,8043744286519219970071),(1711,1080992567254687822),(1712,1117005969499996217),(1714,113813011087375),(1717,108203104088588605979025455),(1733,130304208887976),(1738,136353804779680),(1749,1360149213027319846),(1770,113254932422687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb5201dc4b10005 0x34329814d0e0e 0x15e001860d0c5e 0x33cc1ae8707047d) (w 0x1834317807f007e 0x183431784c900ae 0x9c00680110006 0x9601280118076)) (q (w 0x19cc0ed837b0051 0xfe5408a2a8053 0xfc3df89730051 0x1db43428b0b0f72) (w 0x9e43a887070f16 0x144c1a484571906 0x1ef43da87bb0f62 0x1cd434e80271966))) (q (q (w 0x253c2e986310272 0x3401d809f13e2 0xa601280110006 0x94c58587450a55) (w 0x1db413c827b042e 0x940148457012e 0x4e430a869d117e 0x1ef401d80271966)) (q (w 0x443d887a90f76 0x12006c00d0002 0x1ec4001800d028e 0xe00182090022) (w 0xc0008ab100f6 0xc1b18070800b 0x22d43768754801b 0x1e441a3830b00aa)))) (q (q (q (w 0x203400280031606 0x3413540118002 0xc5818791101a 0x40088815000a) (w 0xc94000c00306c6 0x1630188828007 0x22243e189b318f5 0x3609c87271036)) (q (w 0x11ba002c0051119 0x40f2887f03fa 0x9615a80008023 0x2013c2250001) (w 0x4ec00040298fb6 0xfe09b80008077 0x202ac1330001 0xc1104057867e))) (q (q (w 0x1a600182ac80c3 0x2038c35b0001 0xd7c000407b931e 0x23e19d80008107) (w 0x2db2049c8e30001 0xc67b40978006 0x26e53180008133 0x2051c003193d)) (q (w 0x32a400040a59452 0x2be15e80008153 0x18b2062c00308b1 0x105c00040c78006) (w 0x34600181fe819f 0x2020c0410001 0xc1324001825a 0x356001862081a7))))) (q (q (q (q (w 0x14206bc0030485 0x254c2e640038006 0x14607680bb017a 0x2ee4a98ca10b8d) (w 0x2062073c9391105 0x13cc3d740e98c06 0x1b7449a8d4c81d7 0x3be02c860d0cf2)) (q (w 0xe4c11d86f503e5 0xfc02a81ba81e3 0x2745268434807f 0x1efa07cc50700ab) (w 0x1e4207ec7bd0c06 0x1f1207fc085136a 0x46c2e0410181d6 0x206c074881c8207))) (q (q (w 0x3f607e87c081d3 0x1e2a082c97f01fd 0x41e3e28887150e 0x1de2085c4b109f9) (w 0x19e2086c9cf1546 0x183431781670036 0x205439b87908037 0x4463d7881b1022)) (q (w 0x337208ac2fd00f5 0x4663e0847f12ba 0x36ac12e88d303d5 0xc54429411b8502) (w 0x454492830b0236 0x1ec28980910c2a 0xcac26d8290822b 0x6d403985e10d7a)))) (q (q (q (w 0x97466b89930c4e 0x36ac1a9835103ba 0x1c3416580170502 0xcdc30a89250272) (w 0x47e4b582fd0832 0x234c4c98a090cf9 0x185449282811b56 0x48603d830b04a2)) (q (w 0x47c128830b0232 0x7b408a8607120e 0x1ec2b58027124e 0x1c8419b4027841a) (w 0x3400280fd01d2 0x443018cf0800b 0x1ec0028009001a 0x4844ae82d88023))) (q (q (w 0x1412880f70022 0x1ec01380e901fa 0x34c0b34011841a 0x7ec363402789fe) (w 0x8cc2c381b501a7 0xa040ee8581166a 0x1624069802a81fb 0xcac07e800d000a)) (q (w 0x102c0008079016a 0x5c1a082cd03ba 0x249416589bd0502 0x18542e9896b0e1a) (w 0x4403d85130272 0x34e03d896b066e 0x15a07eca6500ad 0x29941e78001001e)))))) (q (q (q (q (q (w 0xa7402b400f8b02 0x3c24941158682 0x3e0bf8513030a 0x296208fc95710f1) (w 0x162414080391912 0x3409c870d00f6 0xc2c08c811f001e 0x1c9c48380d304a2)) (q (w 0x1ec00881390c0e 0x405a8322801f 0x262008c20d04b2 0x46611b80d398d2) (w 0x31e11c8c69018d 0x6d208fc32307d1 0xd4c090c86904da 0x46c56480910cf2))) (q (q (w 0x3ec3e4871711a6 0x1e44de82fb0d3a 0x1c3414081dd005e 0x185449280170272) (w 0xbc03c80110237 0x3ec0ee834105f6 0xa043e489bd002e 0x4e4386869d0a26)) (q (w 0x3fa008c615124a 0x1a7400880ff8502 0x198c03040118272 0xd4430f80450247) (w 0x3ec6d5825f06a6 0x1ebc0e782810f92 0x443d487bb0f7a 0x4e430a869d124a)))) (q (q (q (w 0x7443e40118ad6 0x83405a8000824b 0x73c46981298646 0xd0417d8079024a) (w 0x5c07d81dd0816 0x174c14087c9137a 0x249409c870d0d3a 0x1ae4241412b8c2a)) (q (w 0x2a3412c81db00c6 0x254c074881b005e 0x4ac3e588171032 0x1ed2095c09f13e2) (w 0x97c1e8812d9aca 0xa0454683910836 0x73c4b981db08ba 0x4ac3de87af0f7e))) (q (q (w 0x18544f8870d124a 0x17dc008809f0272 0xa8417d82e88023 0xfa41a980988257) (w 0x364195866d1672 0x21b459b83d1092a 0x1e4039809117ba 0x15ac0138063134a)) (q (w 0x249443b87c10fd2 0x2cc055412f8c2a 0x2360268885011a 0x22fc483812b025e) (w 0x1854303862f124a 0x207443f847f0c1a 0x144c00887e910ee 0x4600785f700f6))))) (q (q (q (q (w 0x1e7a055c20d01f9 0x1ec0e783790e0e 0x36ac14e80aa8167 0x6140c580b305de) (w 0xc2c128851301ee 0x181c4838615124a 0x324416140ab80f6 0xc2c2b580ab0f7a)) (q (w 0x249409c869d019a 0x1ec30389070c2a 0x1e401580208157 0xbbc12f83010552) (w 0x2cc66e812b1b56 0xa040c2818b03ba 0xc2c128807b01ee 0x185449281390e1a))) (q (q (w 0x32ca010c607120e 0x2a3412f83910de6 0x25cc0e781db0502 0x2ac01087bd0f7e) (w 0x27c30a89f1124a 0x334185825100f6 0x13fa007c00f0022 0x14640154011999e)) (q (w 0x144079827b0922 0x18bc27f8729004e 0x241c095871b0c1a 0x3d2010c1a30c0e) (w 0x9a055c25904a6 0x2494306862f0b7e 0x69c06440278c2a 0xe44294852b0a32)))) (q (q (q (w 0x185445f80ed086a 0xbb403c8063039e 0x73c2b580271172 0x2ce03d8607120e) (w 0x13cc542839305d9 0x358442687d50256 0x1cc03f8607120e 0x9c0e780b3019b)) (q (w 0x50a059c07b0ad6 0x14ac19588c11672 0x10d41e88391092a 0x7b402788710866) (w 0x1fc45ce88570256 0x1fc03980b310f6 0x73c013806300f2 0x144c054856b00f6))) (q (q (w 0x241c30a88bf001e 0xc142b340b38c0e 0x2ce059888301fb 0x17f2099c3051359) (w 0x4e413b87271536 0x26a43e2888701d6 0x3582059c00f0166 0x17f440a823113fe)) (q (w 0x1484291826d0096 0x205c3e581d10392 0x12403041359042 0x111409a813784c2) (w 0x19fc03485cb0b92 0x9e459c8a850cc6 0x13fc0b380f50172 0x174c40b87cb0ad6))))))) (q (q (q (q (q (q (w 0x1c9c30686c30c5e 0x1c6c30a89250272 0xf4424a40698c0e 0x3d602788150866) (w 0x18c03c84830192 0x4e434e8a3500d2 0x20643d788211942 0x1ec05987cb102e)) (q (w 0x151c28c81b48167 0x8442838d6b02ea 0x9c02880f30432 0x249427f85bf08da) (w 0xdc38d8615117e 0x4d63038907039e 0x7e410c81771a79 0x1ca4236805101e6))) (q (q (w 0x149c303871b09fe 0x4ee30a88bf039e 0xc1406485190bf9 0x1c6c09c872700a2) (w 0x4d403c85e10c0e 0xc1417682e9034a 0x4d60e78607120e 0x18c03f843510ad)) (q (w 0x22244e8813b0722 0x168409a87f101ce 0x4ca073c615117e 0x39c44181358bc2) (w 0x2da09ec07b0272 0x21940c6858d008e 0x1ca2023c46d1556 0x11c015801f1416)))) (q (q (q (w 0x172401b853d0552 0x73c6b5854713a2 0x26a43e287bf12e6 0x4f43d487bb0f7a) (w 0x1c6c4838615117e 0x21ba00fc07b0c0e 0xb2436f860f080e 0x76a01bc0c3018a)) (q (w 0x63c01b81d10046 0x183431784ff02ce 0x181c38d85c90e6a 0xde09c872706fe) (w 0xdc03180db0905 0x254c4108ca11036 0x205c40c87af0176 0x181c38d801f0f96))) (q (q (w 0x2ce007807b0166 0x3dc05bc4ad00b1 0x241c0e782ef0187 0x3372062c07b0c0e) (w 0x2ffc1e083a103f6 0x4f60e789d10a4e 0x47a05bc3ad016d 0x4f428b8301150a)) (q (w 0x5dc0cb86f90d6e 0x1e42fb85a10656 0x9c03f892500e6 0x31415082a90ad6) (w 0x185445f80c305da 0x1ec0e78607120e 0x1d8208fc0c5034a 0x4409fc06d1932))))) (q (q (q (q (w 0x2a403d811f19aa 0x144c00780b311ba 0x1ca413b8470823f 0xd0409441438f7a) (w 0x4ac13f83750e2e 0x185449281390d3a 0x32643a88607120e 0x4a60f687bb0f52)) (q (w 0x3264094806b0ea1 0x1ef44f481cf0286 0x144c03d80a9023e 0x4ea035c00f0166) (w 0x24942df80270a0e 0x22fc032411f8c2a 0x1ec03181cf0c2a 0x1014015804680cb))) (q (q (w 0xbb417780bf058e 0x76c1e080f10cf2 0x21343ea85071ad6 0x1fc039806510a2) (w 0x16840e7811f00f2 0x241c30a88bf0bee 0x44023c07b0c0e 0x2b4005820a81e3)) (q (w 0x9346c5824f0002 0x335414b809d0b6e 0x1b409f884f0ec2 0x11c078806300fe) (w 0x844044400180f6 0x2e394846d03f2 0x1efc30a88bf01f1 0x15c2044c0630f7a)))) (q (q (q (w 0x1ed44bb841f0e86 0x2edc005808905aa 0x35ac4e8853d0782 0x1eec3de87bf12e6) (w 0x1c0c38d80010f52 0x1ac30a8607117e 0x2cc2fb85a100f6 0x32643aa4001801e)) (q (w 0x1f2c0548b490852 0x15a2035c7af102e 0x7242f385c9012e 0x4e434e88170466) (w 0x1c34086070e36 0x102a003c7cb03a2 0x1f2c5a4835704ee 0x5dc5174089902e))) (q (q (w 0x97c01183c103f2 0x22204bc1db0922 0x1440c78097000e 0x17dc2d084ff02ce) (w 0x183431785d30f96 0x181c38d8615124a 0x1e40d89531032 0x22603180f90905)) (q (w 0x22fc035881b000e 0x440c87af0c2a 0x3c289807b0166 0x1e1b787288003) (w 0x3dc30389071481 0xc2c03d81cf04a2 0xe4421a8dd480d7 0x1adc09e85c5016e)))))) (q (q (q (q (q (w 0x1cc19581770df2 0x1c031807900fe 0xaa403585f711ba 0x241c17682ef034a) (w 0x73c30a8607117e 0xc2c07b85a100f6 0x3c289800104a2 0x3752035c0010072)) (q (w 0xbb4003807f00ca 0x94418580f7039e 0xe403d8607120e 0x1e000800f00d6) (w 0xc2c12882eb0f89 0x1ec3de8607120e 0x159a007c17f023a 0x1c0074065910e))) (q (q (w 0x70459a40018002 0x3e289811a800f 0x183431781cf025d 0x1c106800f10fe) (w 0x1ec00082c50a26 0x1ae091861e801f 0x235c18081191b55 0x73c056c2810f92)) (q (w 0x1ea43dd87bd0f82 0x1a7400082c5001e 0x1ec30a89250272 0x12540e4400f8ad6) (w 0xd4c10683d11b56 0x2f7440a8007166e 0x18c0398483009e 0x1ebc40e87c9005e)))) (q (q (q (w 0x3c3e588171032 0x249400082c50a26 0x8ea003c07b0c2a 0x8ec11e400f8782) (w 0x8640d18543043e 0x22fc6b583c10a32 0x2ce0e781db0c2a 0x160068005066e)) (q (w 0x8dc059807300d5 0xc046d5802103ba 0xa043e488d7002e 0x249409c870d0d3a) (w 0x232006c1cf0c2a 0x17dc00687e910ee 0x249416281cf000a 0x492002c615117e))) (q (q (w 0xa043e488d7060a 0x1a7400287e110fe 0x1732002c1390e1a 0xac15482ef017a) (w 0xa046d58729031a 0x25cc0e78d6b0a86 0x1eec3de87c10f7e 0x22fc49282c5000a)) (q (w 0x181c38d89070c2a 0xf444d781da800b 0x120c0748a8d0156 0x254c40d802f00c6) (w 0x205c40c87af103a 0x1c0c00380050f96 0x403d86150ba6 0x1e0e78716800b))))) (q (q (q (q (w 0x8630a892504b9 0x213c0b2804f0241 0x71c564806306a6 0xfa4178862f039a) (w 0x1ec30687170042 0x21cc3f08001058a 0x9b40fb402f8f7a 0x22ac0b380ed05ce)) (q (w 0x1ab40e6825709fe 0x181c38d860d0c5e 0xcac1c9808680d7 0x241c035826100e6) (w 0x142430a8607124a 0xbc59c8a850cba 0x15ac00082c500f6 0xbe3de88730fc2))) (q (q (w 0x394507825509fd 0x1ef403d802f0f02 0x12402f8060805f 0x15c1a083748093) (w 0x83418e80c5053a 0x4e434e8513000e 0x2f94682405780f6 0x23044e8405f8b72)) (q (w 0x341406283910552 0x416285131676 0x9e413d807300f2 0x185445f856b004e) (w 0x1ec002802f00ae 0xe4c154821280d7 0x213459c8a850656 0xb1402b806b0faa)))) (q (q (q (w 0x1fc30389070002 0x15ac017802700e6 0x21ec069405780f6 0xfa4279830106a6) (w 0x73c00381a312de 0x1ec2b58615124a 0x21e076808680d7 0xe4468280cd10ad)) (q (w 0x9e404388c10a56 0x1cc02b806b04f6 0xb14013807900fe 0x22fc0e7856b0002) (w 0xbc30389070c2a 0x32444b7405780f6 0x2a8c08a849680d7 0x23603d876d0606))) (q (q (w 0x1db2055cd290b6d 0xbcc15482ef01c2 0x11b403180ab0f6a 0x9dc542808d041a) (w 0x1400082c500d6 0xbc3038907039e 0x15c3dd87a900f6 0x15e3378098805f)) (q (w 0x236221838b0149 0x2044256855f00b1 0x20543c88b71011a 0x72413681170096) (w 0x1f2c289807b03a2 0x2e409b8819102e 0x18bc2b584ff02ce 0x1ec30a89250c1a)))))))) (q (q (q (q (q (q (q (w 0x120c12b805e8097 0x2a1413c86630096 0xb1408282771672 0x205c3e580050002) (w 0x206430a88bf0f5e 0xcaa025c07b005e 0x2ce4031848301ea 0x12c650810500d2)) (q (w 0x205c3e58001058a 0x1ec01788190f5e 0x12e490896e805f 0x4412b80870655) (w 0x4162804b1672 0x1f8403d8607120e 0xdd2008c7bd10e6 0x4f42838061046e))) (q (q (w 0x5dc33686b70df6 0x21c03c807f01b2 0x68c2fb81cf0b42 0x1c394806b008a) (w 0x185445f81390d3a 0x1ec0088607120e 0x116002802f003e 0x9e44608a9b0a4d)) (q (w 0x47c03c807304f6 0x22fc2d082c5010e 0x73c30389070c2a 0x9e469f404b84ee) (w 0x1ea43dd897304f6 0x7c2fb80450096 0x142d08001058a 0x73c0178615117e)))) (q (q (q (w 0x722008c07b0022 0x13fc10c821100a2 0x1854492802104be 0x22200fc6070e36) (w 0x11640d8615117e 0x17dc04b82790391 0x205c3e585a1058a 0x2ec65080368097)) (q (w 0x1440c7804b1042 0x11427f8167003e 0x2494306862f058a 0x1f2c303871b0c2a) (w 0x254c3d78819102e 0x1401780111036 0x472000c00100f6 0x12cc6ea400582fe))) (q (q (w 0xe4394806300fe 0x1f12008c07b02fe 0xc2c0088065000a 0xdbc66e40058002) (w 0xe40e78607120e 0x4185825100f6 0x73c1b783328023 0x2403d80110f7a)) (q (w 0x600280010616 0x2002cccf02c9 0x257c1dc40118796 0xcac0a9808a803f) (w 0xfc05a879f14ae 0x7c02c89d30d62 0x13c21a88690722 0x44031806d0ec2))))) (q (q (q (q (w 0x27542d0856b058a 0x213c43987e10a26 0x4089807b0ee2 0x4d444c80048023) (w 0x33541e5813f1106 0x1ec28980a90022 0x1e22002c0010226 0x27440d385170192)) (q (w 0x2cec06184350722 0x15ac01380630036 0x3b40728615117e 0x3943bc807b0cf2) (w 0x1ec3b880050cf2 0x1628980010226 0x1ee449a8a2300b1 0x44c2c28c6107a2))) (q (q (w 0x462898b3b0002 0x11b413b80630155 0x1ec008820d000e 0x12b408340078f7a) (w 0xfd42af803b00b2 0x83418e858507a2 0x144c00089d508da 0x1c3da81390d3a)) (q (w 0x1ec3de860d0dba 0x80c24f4011800a 0x1ed43de8cb3044e 0x23c18e84ac803f) (w 0xaa40ba40278a26 0x4044ab8b3905d2 0x1f400f8059004e 0x1c3da801100ee)))) (q (q (q (w 0x1b7445f89070256 0x183430a860715ba 0x1ea43dd87bd039e 0x16000807b000a) (w 0x10cc1e88a2301dd 0x2cec0b38063009e 0x1dc430688110c5e 0x144c03d80050f5e)) (q (w 0x31a002c0010226 0x20408d80fb06a2 0x1f84439887f0f92 0x1e09c869d0ad6) (w 0x15a008cbdd0959 0xcdc19583530502 0x15ac00880170596 0x19e40768615124a))) (q (q (w 0x143402c816700c6 0x73c089860d0c5e 0x3ec191401180f6 0x1f540958ce30502) (w 0x73c00889a5109a 0x59c0768073000e 0x144c3b886790036 0x183431780010226)) (q (w 0x185449281390d3a 0x1ec0028607120e 0x73c09580ac800f 0x1ea43dd87bd0f82) (w 0x4e434e856b000e 0x181c4838615124a 0x2072003c07b000a 0x4e434e800701fe)))))) (q (q (q (q (q (w 0xc8a002c07b000a 0x1e07d82fb05ca 0x460898ccf0cf1 0x1344e8800f0a4d) (w 0x73c30a88bf0fd2 0x4402380e6801f 0x6e000807b000a 0x6c007812b0019)) (q (w 0x59c0398011039e 0x408987710cf2 0x181c483860d0c5e 0xaa006c07b000a) (w 0x17842a385c90552 0x1c6c5db846d0016 0x73c0ed83c10c0e 0x3e30a88bf1ad6))) (q (q (w 0x3c443802305d9 0x1eec3d489070016 0xf04303871b176e 0x22fc6b581cf03b6) (w 0x954035400b8c2a 0x10d43da841f0aee 0x1c0c2d0800b00c6 0x76c1c8861512e6)) (q (w 0x2e3de81cf0f7e 0x1ca41e8841f0259 0x2c3e08281151a 0x25cc0e781db0722) (w 0x1c0c00687bd0f7e 0x2e03d80050c2a 0x9641e889af0a55 0x1bfc40e80e9151a)))) (q (q (q (w 0x254c04f89f10c0e 0x154031881b1032 0x1dc40b3881100c6 0x2c4a987af1032) (w 0x174c30388d10dfe 0x1ec00080050226 0x235c00387c88003 0x31bc42688530bb6)) (q (w 0x19e428680ed00b2 0x1a7403f807900c6 0x19ec00b88d10272 0x6c40da40058ba6) (w 0x143419c40078df2 0x13ca005c5d311a2 0x1fc42b80cd04ae 0x31bc01882c0801b))) (q (q (w 0x97a008c07b001f 0x394117801b9592 0x1ec2e984ff0cf6 0x8e2088058803f) (w 0x1c19584510ac9 0x19ec386801703ba 0x4e418082fb15ba 0x26f43e4860d0ba6)) (q (w 0x2682003c7210502 0x174c39280278d1a 0x11ec03d402b9386 0x8345cd85c8805f) (w 0x182c010825f05c2 0xa044de87c90b0e 0x1c6c2e9867b0102 0x1ea43e080218c0e))))) (q (q (q (q (w 0x428f807b003e 0x19ec098801a8063 0x6e03d85d309fe 0x97c13082350091) (w 0x270c2b38788806f 0x6c01cc4ff01ca 0xb200dc0310002 0x1a9c1818983150e)) (q (w 0xb63b6807b0ba6 0x3f43e240318036 0xfe250876c8077 0xc600d80310075) (w 0xcac17080c10b95 0xbec30581b5015a 0x1a9c33d85910602 0x1404089bd0f92))) (q (q (w 0x213428f89a50ba6 0xc44f9807f0faa 0x34000807b0ad6 0xb4018c03100f6) (w 0x2a1a016c0310076 0x202018ca8505f6 0x1fc4d287d51abe 0x1ec000851f003e)) (q (w 0x14c01c401f805a 0x14c006851500f6 0x1ec28a8001003e 0x13dc040400d805a) (w 0x400fc51f0f82 0x3401687a900f6 0xe4029803a8073 0xb403d85150002)))) (q (q (q (w 0xb9c01b400d801a 0x2a9c28284450b9a 0x59c00b80590022 0x37407680f701e6) (w 0x13fc317867b0e36 0x1ec30685d30c0e 0x44011402d8ad6 0x32011c02d0a2a)) (q (w 0xb6031800118de 0xcda003c00700f5 0x1c4bc8d230e0e 0x14027802d00b2) (w 0x8c031851f00f6 0x1b2201bc001001a 0xe6033806f130a 0x21b40f4844d158d))) (q (q (w 0x1c4bc80391a12 0x44002805902be 0x8c03180370a2a 0x4006851f00f6) (w 0x65c0188550800b 0x127c22687dd0146 0xe442de80590ff6 0x57c682804f005a)) (q (w 0x2c56e86a70e36 0x3430685d30c0e 0x1e403980630002 0x1b8a003c07b0036) (w 0x13fa005c7691a12 0x3dc00280530056 0x1c28a800f00b2 0x1603d8001001a))))))) (q (q (q (q (q (q (w 0x1ea428f8bd50041 0xfb4002800100f6 0x1e00287c1001a 0x182c05682e10a59) (w 0x20467189bd06a2 0x1ee42e9867b0d4e 0x1f0427c87b7000e 0x1ea4006851f00f6)) (q (w 0x15ac00280010f76 0x404a800c800f 0x3427c80008023 0x26a417b87c48037) (w 0x1ee400d87b713e6 0x1400080070022 0x4601f87c4800f 0x1c00087a9003d))) (q (q (w 0x4200dc07b000a 0x3c3db801b00a6 0x3400280070a2a 0x3fa000c00100f6) (w 0x1640e85d30d4e 0x6038800103a9 0x322003c06104c1 0x198c003400d80f2)) (q (w 0x102c13c8a850392 0x1d8a003c67b0b7e 0xa0400e89670e0e 0x1c342fb89bd0f92) (w 0x2007c07b0272 0xd400040118412 0x3dc14f86068037 0x82400d82510616)))) (q (q (q (w 0xc2a00dc0710002 0x94400d87c5007e 0x20c00880710002 0x252413a87788003) (w 0x6e1f689288023 0x143c0d580af0211 0x1fc008401d8066 0x1a7429b892d0906)) (q (w 0x2042008c8d70502 0x2caa00fc7790606 0x1d416e85f10ab6 0x174287807b02da) (w 0xbc16b40218002 0x8e000822300f6 0x6e427480cf1495 0x18ca015c00100ba))) (q (q (w 0xe3c2ac8481004a 0x2a45b881cb1372 0x174010802b0046 0x1ec287801d09fa) (w 0x35c2e9401d8002 0x21454387908043 0xde41f58a568047 0x8c267847f039e)) (q (w 0x14dc44c869d06e6 0x1fc00a80110f1e 0x1e444e588148023 0x9040a8808500b6) (w 0x46000807b0022 0x204442782410041 0x7403d80010022 0x5613c80028023))))) (q (q (q (q (w 0x1ebc3de81cf12de 0x400887a90f76 0xba008c01d00f6 0x4400f88b90216) (w 0x1a2a008c0111926 0x73c1cc82ed1142 0x13f439588b919e2 0x9440dc830b0f8e)) (q (w 0x74008817f0012 0x342008c07100f6 0x40178811003e 0x7602c84fd00f6) (w 0x44200fc24108f5 0x432012c05b010a 0x7c3c7875b0f5a 0x401282410606))) (q (q (w 0x740a2807b0022 0xe0c0e183fc803b 0x604093842b0dd2 0x73405083d504da) (w 0x2fc01e8cdd0efa 0x1b0c56e868d13e2 0x27c51f816b0b3a 0x1dfc3c1860d0ba6)) (q (w 0x1fc45c86890312 0xc2c3e384fd0e56 0x5fc00482510372 0x1ec0088001003a) (w 0x1ef43288d94803b 0x73c0ce87ad0e56 0x9e41aa80030f16 0x25bc55187510f82)))) (q (q (q (w 0x1ec0008983137a 0x1db418187bb0f52 0x1d24560401f8f5e 0x16ec306829d15ba) (w 0x6e427e872b14b2 0x7c0bf800904a2 0x743b687af0606 0x20c03880110002)) (q (w 0x7618189bc8023 0x7e1a981cf0005 0x9600080d100f5 0x342015c50f0121) (w 0x1ec000802d8606 0x1ebc00e87c0805f 0x1624040401d8eda 0xbc3b787830f0a))) (q (q (w 0x1dec0de402f80f6 0x2143e6879106aa 0x1ec28f8071005e 0x12dc509809b003a) (w 0x16403d80670056 0x4403884b109fa 0xae000805d0002 0xfdc017800f1039)) (q (w 0x19ec4688017003a 0x16427e802b0ba6 0x147c038807b0962 0xe4442a8168801f) (w 0x6404e853900c6 0x1c456d80590aaa 0x25ba00bc0010306 0x1db43d783030262)))))) (q (q (q (q (q (w 0x3c56d84fd002e 0x10da007c01100e2 0x344c0a0401788ca 0x41f680670126) (w 0xf8421840198022 0xa425683b110b6 0xa603380010896 0x403d8021005d)) (q (w 0x16427e801d000a 0x1ec00c85110052 0x16007801100e2 0x344c0dd81b70a9d) (w 0x19c1f688b10126 0xa458c40198002 0x1400c851102da 0x1600780110002))) (q (q (w 0x403d80210f01 0x1c402c807b005a 0x7c55140198002 0x1eec3b687bd0606) (w 0x13f403d80190f52 0x19e200cc00100e2 0x643d788150206 0x3c00284b109fa)) (q (w 0x4c005400580e2 0x2a9c22d84690746 0x10468284ff01ba 0xa541d789bd1016) (w 0x2e000807100f6 0x18f44688073021d 0x1f2c40b87730d3a 0x34409c85d309fe)))) (q (q (q (w 0x1ec005805909fa 0x4403880051172 0x294c61b400b8002 0x4cc4f880030c16) (w 0xc3c09c809f04f2 0x32dc3e28101014e 0x1ea43dd876d0f5e 0x22e403d851f0016)) (q (w 0xe0008071000a 0xfb400d80171515 0x2e008800100ce 0x174c4b7802709fd) (w 0x5e4006400f80f6 0x205c40a882109fe 0x1ec005800f0f96 0x2e03880051172))) (q (q (w 0x36038824100b5 0xd440b38127000d 0x3242e980b111a2 0x206441080e301be) (w 0x18ec3e588170ee6 0x15ac005800d11ce 0x1400188b900f6 0x36a003c00100e2)) (q (w 0x26f419b84ff00c6 0x352005c07100f6 0x3b424b877f0ede 0x8c000807b01ca) (w 0x1a7413c827b0016 0x1c09c896f0162 0x1400188b900f6 0x322003c01100e2))))) (q (q (q (w 0x19e43ec80790182 0x1f2c40b882109fe 0x1c02c84fd004a 0x1c400288b900f6) (w 0x1ea400a80ea800f 0x1ebc000807b0f76 0x1ebc3de87c5039e 0x1445c8003000e)) (q (w 0x2a2a001c07100f6 0x403384e91202 0x240bf8d090456 0x44104849b0372) (w 0x3372000c0030002 0x467881cf14fe 0x22e4185825100f6 0x603880030412))) (q (w 0x10c6788a7f0195 0x82452c80010eda 0x1ec00182510616 0x8300e2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h55 h59 h61 h62 h76 h95 h96 h97 h104 h108 h112 h114 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z322,Z4155,Z322,Z322⟩,(R u32 Z1191 32),(R u98 Z2151 98),Z3559⟩,⟨Z554,(R u32 Z1399 32),(R u112 (R u108 Z2474 108) 112),Z3805⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1048,Z1976,Z3324⟩,⟨Z351,Z1239,(R u108 Z2198 108),Z3616⟩,⟨Z630,(R (R Z1445 u76 76) u96 96),Z2598,Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),Z1768,Z2859,Z3956⟩⟩,⟨⟨⟨Z194,Z4093,Z194,Z194⟩,(R u18 Z1095 18),Z2030,Z3437⟩,⟨(R u1 Z424 1),Z1285,(R Z2297 u61 61),Z3684⟩,⟨Z660,Z1500,Z2653,Z3881⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2921,Z3977⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,(R (R Z1155 u31 31) u55 55),Z2097,Z3496⟩,⟨Z515,Z1343,(R u62 Z2349 62),Z3749⟩,⟨Z737,(R u127 (R u95 Z1597 95) 127),Z2691,Z3912⟩,⟨Z953,Z1880,(R u62 Z2966 62),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R u34 Z1924 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z331,Z4160,Z331,Z331⟩,(R u32 Z1199 32),(R u98 Z2160 98),Z3575⟩,⟨(R Z559 u76 76),Z1404,Z2511,Z3816⟩,⟨(R u32 Z783 32),(R u98 Z1735 98),(R u62 Z2755 62),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R Z1983 u55 55),Z3331⟩,⟨Z387,Z1251,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z634,Z1453,(R (R Z2619 u55 55) u59 59),Z3859⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R (R Z2880 u55 55) u64 64),Z3961⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4103,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2067,Z3460⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),Z2307,Z3704⟩,⟨Z669,(R u62 (R u32 Z1504 32) 62),Z2657,Z3885⟩,⟨Z924,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z305,Z4127,Z305,Z305⟩,Z1161,Z2106,Z3506⟩,⟨Z521,(R (R Z1363 u31 31) u59 59),(R u112 Z2359 112),Z3773⟩,⟨(R Z749 u31 31),(R u32 Z1617 32),(R Z2699 u114 114),Z3916⟩,⟨Z964,Z1887,(R u62 Z2977 62),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1027,(R u98 Z1948 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z341,Z1212,Z2183,Z3589⟩,⟨(R Z590 u44 44),(R u32 Z1412 32),(R (R Z2537 u97 97) u114 114),Z3829⟩,⟨(R u32 Z791 32),Z1746,(R u62 Z2768 62),Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1074,(R (R Z2006 u104 104) u111 111),Z3339⟩,⟨(R Z404 u104 104),Z1260,(R u112 (R u108 Z2255 108) 112),Z3639⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),Z2636,Z3866⟩,⟨(R u18 Z890 18),Z1790,Z2898,Z3965⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,Z2080,Z3465⟩,⟨(R u65 Z450 65),(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z694,(R u62 (R u32 Z1513 32) 62),Z2671,Z3897⟩,⟨Z936,Z1852,Z2948,Z3986⟩⟩,⟨⟨⟨Z310,Z4131,Z310,Z310⟩,(R u95 Z1169 95),(R Z2115 u97 97),Z3525⟩,⟨Z528,(R u95 Z1378 95),(R u112 Z2370 112),Z3789⟩,⟨(R u95 Z753 95),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),(R Z3922 u76 76)⟩,⟨(R u18 Z972 18),Z1894,Z2995,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1039,Z1958,Z3318⟩,⟨Z346,Z1227,(R (R Z2193 u44 44) u59 59),Z3596⟩,⟨Z621,Z1424,(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R u112 Z807 112),Z1763,Z2789,Z3950⟩⟩,⟨⟨⟨Z146,Z4081,Z146,Z146⟩,(R u18 Z1083 18),Z2014,Z3395⟩,⟨(R u1 Z417 1),Z1274,(R u108 (R Z2273 u76 76) 108),Z3665⟩,⟨Z653,(R u95 Z1485 95),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 Z902 82),(R Z1795 u97 97),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3971⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,Z2091,Z3489⟩,⟨Z472,(R u82 Z1329 82),(R u62 Z2335 62),Z3735⟩,⟨Z724,(R (R Z1550 u96 96) u126 126),Z2680,Z3904⟩,⟨Z941,Z1868,(R (R Z2961 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨Z317,Z4147,Z317,Z317⟩,(R u32 Z1184 32),(R u34 Z2134 34),Z3540⟩,⟨Z532,Z1394,(R u63 Z2398 63),Z3799⟩,⟨(R u95 Z764 95),(R (R u32 Z1632 32) u64 64),Z2732,(R Z3928 u76 76)⟩,⟨(R u18 Z983 18),(R Z1903 u97 97),Z3086,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4028,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1008 82),(R u34 Z1916 34),(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z323,Z4156,Z323,Z323⟩,Z1192,(R u98 Z2152 98),Z3560⟩,⟨Z556,(R u32 Z1400 32),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3806⟩,⟨Z779,(R u34 Z1714 34),(R (R Z2750 u119 119) u125 125),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,(R Z1979 u55 55),Z3325⟩,⟨Z353,Z1242,(R u108 Z2200 108),Z3617⟩,⟨Z631,(R (R Z1446 u76 76) u96 96),Z2610,Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),Z1777,Z2871,Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4095,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R Z2032 u48 48),Z3439⟩,⟨(R u1 Z426 1),Z1286,(R Z2299 u61 61),Z3686⟩,⟨Z663,(R u32 Z1501 32),Z2654,Z3882⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1811 34),Z2922,Z3978⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,Z1156,Z2100,Z3498⟩,⟨Z517,Z1344,(R Z2351 u48 48),Z3756⟩,⟨Z739,(R u127 (R u95 Z1598 95) 127),Z2692,Z3913⟩,⟨Z961,Z1881,Z2969,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R u98 Z1936 98),(R u62 Z3195 62)⟩,⟨⟨Z333,Z4162,Z333,Z333⟩,(R u32 Z1200 32),(R u98 Z2163 98),Z3578⟩,⟨(R Z560 u76 76),(R u32 Z1406 32),Z2512,Z3823⟩,⟨(R u32 Z785 32),(R u98 Z1736 98),(R u62 Z2761 62),Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R Z1984 u55 55),Z3333⟩,⟨(R Z401 u104 104),Z1254,(R u112 (R u108 Z2250 108) 112),Z3632⟩,⟨Z643,Z1455,(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,(R (R Z2881 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2070,Z3462⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),Z2309,Z3706⟩,⟨Z670,(R u62 Z1507 62),Z2664,Z3886⟩,⟨Z926,(R u108 (R u98 Z1839 98) 108),(R (R Z2935 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z306,Z4128,Z306,Z306⟩,(R u95 Z1163 95),Z2109,Z3517⟩,⟨Z522,(R (R Z1364 u31 31) u59 59),Z2362,Z3774⟩,⟨(R Z750 u31 31),(R u32 Z1618 32),Z2700,(R Z3918 u76 76)⟩,⟨Z967,Z1888,(R u62 Z2978 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u98 Z1949 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z342,Z1215,Z2185,Z3591⟩,⟨Z618,(R u32 Z1413 32),(R (R Z2538 u97 97) u114 114),Z3830⟩,⟨(R u32 Z794 32),Z1751,Z2776,Z3945⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3341⟩,⟨(R Z405 u104 104),Z1265,(R u108 Z2257 108),Z3641⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R u18 Z891 18),Z1791,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3967⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4110,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,Z2086,Z3467⟩,⟨(R u65 Z452 65),(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z695,(R u62 (R u32 Z1515 32) 62),Z2673,Z3900⟩,⟨Z937,Z1854,Z2958,Z3989⟩⟩,⟨⟨⟨Z314,Z4141,Z314,Z314⟩,(R u95 Z1172 95),Z2117,Z3536⟩,⟨Z529,(R u95 Z1379 95),(R Z2380 u126 126),Z3791⟩,⟨Z755,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),(R Z3923 u76 76)⟩,⟨(R u18 Z974 18),Z1898,Z3001,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,Z1959,Z3319⟩,⟨Z347,(R Z1229 u96 96),(R (R Z2194 u44 44) u59 59),Z3613⟩,⟨Z622,Z1429,(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R u112 Z812 112),Z1764,Z2795,Z3951⟩⟩,⟨⟨⟨Z159,Z4083,Z159,Z159⟩,(R u18 Z1087 18),Z2017,Z3424⟩,⟨(R u1 Z420 1),Z1277,Z2276,Z3666⟩,⟨Z654,(R u95 Z1487 95),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨(R u82 Z903 82),(R Z1796 u97 97),(R (R Z2911 u104 104) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),Z2093,Z3491⟩,⟨(R (R Z509 u66 66) u76 76),(R u82 Z1332 82),(R u62 Z2337 62),Z3737⟩,⟨Z725,(R u127 (R u95 Z1592 95) 127),Z2681,Z3906⟩,⟨Z950,Z1872,(R Z2963 u125 125),Z3996⟩⟩,⟨⟨⟨Z318,Z4149,Z318,Z318⟩,(R u32 Z1187 32),(R u34 Z2137 34),Z3543⟩,⟨Z536,(R u32 Z1395 32),(R u63 Z2399 63),Z3800⟩,⟨(R u95 Z767 95),(R u34 (R u1 Z1663 1) 34),Z2736,(R Z3929 u76 76)⟩,⟨(R u18 Z985 18),Z1905,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4029,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1009 82),(R u34 Z1917 34),(R u108 Z3111 108)⟩,⟨⟨Z328,Z4158,Z328,Z328⟩,(R u32 Z1196 32),(R u108 (R u98 Z2154 98) 108),Z3572⟩,⟨Z557,(R u32 Z1401 32),Z2488,Z3809⟩,⟨(R u32 Z780 32),(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,Z1980,Z3327⟩,⟨Z372,Z1247,(R u108 Z2205 108),Z3618⟩,⟨Z632,Z1447,(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),Z1778,Z2872,Z3958⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4097,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z2064,Z3445⟩,⟨(R u65 Z440 65),Z1288,(R Z2300 u61 61),Z3690⟩,⟨Z664,(R u32 Z1502 32),Z2655,Z3883⟩,⟨Z917,(R u108 (R u98 Z1827 98) 108),Z2932,Z3979⟩⟩,⟨⟨⟨Z302,Z4122,Z302,Z302⟩,(R u95 Z1157 95),Z2102,Z3500⟩,⟨Z518,Z1349,(R u112 Z2356 112),Z3763⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1599 95) 127),(R Z2696 u114 114),Z3914⟩,⟨Z962,Z1882,(R u62 Z2971 62),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u98 Z1937 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z335,Z4163,Z335,Z335⟩,(R u32 Z1202 32),Z2170,Z3579⟩,⟨(R Z562 u76 76),(R u32 Z1407 32),Z2513,Z3826⟩,⟨Z788,(R u98 Z1739 98),(R u62 Z2762 62),Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z1997,Z3335⟩,⟨(R Z402 u104 104),Z1256,(R u108 Z2252 108),Z3633⟩,⟨Z645,Z1464,Z2623,Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),Z1782,(R (R Z2883 u55 55) u64 64),Z3963⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4106,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2076,Z3463⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨Z671,(R u62 Z1509 62),Z2665,(R Z3895 u76 76)⟩,⟨Z934,(R u108 (R u98 Z1840 98) 108),(R (R Z2938 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨Z308,Z4129,Z308,Z308⟩,(R u95 Z1166 95),(R Z2112 u97 97),Z3521⟩,⟨Z524,(R (R Z1366 u31 31) u59 59),Z2364,Z3784⟩,⟨Z751,(R u32 Z1620 32),Z2710,(R Z3919 u76 76)⟩,⟨Z970,Z1892,Z2989,Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4040,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1037,(R u98 Z1950 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z344,Z1218,(R (R Z2191 u44 44) u59 59),Z3594⟩,⟨Z619,Z1414,(R (R Z2539 u97 97) u114 114),Z3832⟩,⟨(R Z799 u48 48),Z1752,Z2782,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3384⟩,⟨Z406,Z1268,(R u112 (R u108 Z2261 108) 112),Z3644⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R (R Z2907 u119 119) u128 128),Z3969⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4111,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,Z2088,Z3473⟩,⟨Z459,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),Z2678,Z3901⟩,⟨Z938,Z1866,(R (R Z2959 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨Z315,Z4143,Z315,Z315⟩,(R Z1178 u119 119),(R u34 Z2122 34),Z3538⟩,⟨Z530,Z1381,(R u63 Z2394 63),Z3793⟩,⟨(R u95 Z756 95),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),(R (R Z3017 u114 114) u126 126),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1044,Z1969,Z3321⟩,⟨Z349,Z1235,(R (R Z2195 u44 44) u59 59),Z3614⟩,⟨Z627,(R (R Z1441 u76 76) u96 96),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨(R u112 Z818 112),Z1765,(R (R Z2804 u114 114) u126 126),Z3953⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4087,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1089 18),Z2021,Z3432⟩,⟨(R u1 Z421 1),Z1280,Z2281,Z3670⟩,⟨Z657,Z1490,Z2647,Z3879⟩,⟨(R u82 Z906 82),Z1799,Z2912,Z3975⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),Z2094,Z3493⟩,⟨Z512,Z1337,(R u62 Z2339 62),Z3739⟩,⟨Z729,(R u127 (R u95 Z1594 95) 127),Z2682,Z3907⟩,⟨Z951,Z1874,(R (R Z2964 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z319,Z4153,Z319,Z319⟩,Z1189,(R u108 (R u98 Z2145 98) 108),Z3546⟩,⟨Z550,Z1397,(R u63 Z2401 63),Z3801⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1666 1) 34),Z2745,(R Z3930 u76 76)⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R u108 Z3117 108)⟩,⟨⟨Z330,Z4159,Z330,Z330⟩,(R u32 Z1197 32),(R u108 (R u98 Z2157 98) 108),Z3574⟩,⟨Z558,Z1403,Z2499,Z3813⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2753,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1059,(R Z1982 u55 55),Z3328⟩,⟨Z377,Z1248,Z2211,Z3619⟩,⟨Z633,Z1452,(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),Z1779,Z2878,Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),Z2065,Z3452⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),(R Z2302 u61 61),Z3703⟩,⟨Z665,(R u32 Z1503 32),Z2656,Z3884⟩,⟨Z922,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨Z303,Z4125,Z303,Z303⟩,Z1158,Z2103,Z3505⟩,⟨Z519,Z1355,(R u112 Z2357 112),Z3765⟩,⟨(R Z748 u31 31),(R (R u95 Z1600 95) u96 96),(R Z2697 u114 114),Z3915⟩,⟨Z963,Z1886,(R u62 Z2972 62),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R u98 Z1938 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z336,Z4165,Z336,Z336⟩,Z1205,Z2181,Z3582⟩,⟨(R Z588 u44 44),(R u32 Z1411 32),Z2525,Z3828⟩,⟨(R u32 Z789 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2767 62),Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3337⟩,⟨(R Z403 u104 104),Z1259,(R u112 (R u108 Z2254 108) 112),Z3635⟩,⟨Z646,(R (R Z1469 u31 31) u61 61),Z2630,Z3864⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R (R Z2884 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2077,Z3464⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),(R Z2324 u111 111),Z3718⟩,⟨Z689,(R u62 Z1510 62),Z2670,Z3896⟩,⟨Z935,(R u98 Z1841 98),Z2947,Z3985⟩⟩,⟨⟨⟨Z309,Z4130,Z309,Z309⟩,Z1167,(R Z2114 u97 97),Z3524⟩,⟨Z525,(R (R Z1367 u31 31) u59 59),(R u112 Z2368 112),Z3787⟩,⟨Z752,(R u32 Z1623 32),Z2719,(R Z3920 u76 76)⟩,⟨(R u18 Z971 18),Z1893,Z2994,Z4012⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z1038,(R Z1955 u104 104),Z3317⟩,⟨Z345,Z1224,(R Z2192 u44 44),Z3595⟩,⟨Z620,Z1418,(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z805,Z1754,Z2783,Z3949⟩⟩,⟨⟨⟨Z139,Z4079,Z139,Z139⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3385⟩,⟨(R u1 Z411 1),Z1271,(R u112 (R u108 Z2266 108) 112),Z3651⟩,⟨Z652,(R u95 Z1484 95),(R Z2643 u119 119),Z3874⟩,⟨(R u82 Z901 82),(R Z1794 u97 97),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4112,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,Z2089,Z3488⟩,⟨Z460,(R u82 Z1323 82),Z2329,Z3733⟩,⟨Z722,(R (R Z1549 u96 96) u126 126),Z2679,Z3902⟩,⟨Z940,Z1867,(R (R Z2960 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨Z316,Z4145,Z316,Z316⟩,Z1182,(R u34 Z2125 34),Z3539⟩,⟨Z531,(R Z1391 u123 123),(R u63 Z2396 63),Z3794⟩,⟨(R u95 Z758 95),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R u18 Z982 18),(R Z1901 u97 97),Z3071,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1046,Z1971,Z3323⟩,⟨Z350,Z1236,(R Z2196 u59 59),Z3615⟩,⟨Z628,(R (R Z1443 u76 76) u96 96),Z2594,Z3841⟩,⟨(R (R Z824 u76 76) u96 96),Z1766,(R (R Z2805 u114 114) u126 126),Z3955⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4091,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u18 Z1094 18),Z2027,Z3434⟩,⟨(R u1 Z423 1),Z1282,Z2283,Z3680⟩,⟨Z659,(R Z1498 u125 125),Z2652,Z3880⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2920,Z3976⟩⟩,⟨⟨⟨Z275,Z4119,Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),Z2096,Z3495⟩,⟨Z513,Z1341,(R u62 Z2348 62),Z3741⟩,⟨Z735,(R u127 (R u95 Z1595 95) 127),Z2690,Z3908⟩,⟨Z952,Z1875,Z2965,Z3998⟩⟩,⟨⟨⟨Z320,Z4154,Z320,Z320⟩,(R u32 Z1190 32),(R u98 Z2148 98),Z3553⟩,⟨Z551,Z1398,(R u63 Z2402 63),Z3803⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),(R Z3932 u76 76)⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

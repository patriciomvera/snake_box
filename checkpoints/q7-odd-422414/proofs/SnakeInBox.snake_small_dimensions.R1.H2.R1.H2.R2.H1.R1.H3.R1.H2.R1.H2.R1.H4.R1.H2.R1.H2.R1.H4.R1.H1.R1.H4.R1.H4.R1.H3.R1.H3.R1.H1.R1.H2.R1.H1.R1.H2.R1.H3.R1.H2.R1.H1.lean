import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58827026571307) (lf 14430150867) (lf 909375)) (node (lf 43433863553039) (lf 133603213631667) (lf 14161633435) (lf 95667712540696)) (node (lf 118207768879251) (lf 4501284810151336230954) (lf 495453140528185382) (lf 117659958689846)) (node (lf 2214830097) (lf 14564270217) (lf 16309313715) (lf 16912449648))) (node (node (lf 4765048839) (lf 8633859947400709554314) (lf 16443449557) (lf 3227913)) (node (lf 2951695242168969052172) (lf 1098979476296319124) (lf 15101305037) (lf 102265050841116)) (node (lf 119307280507029) (lf 4228341815) (lf 1925227) (lf 12483166266)) (node (lf 123705863905425) (lf 15906480331) (lf 1117027414004367540) (lf 123705863905425))) (node (node (lf 110511187370119) (lf 4058562945784431820814) (lf 1777753) (lf 3260741)) (node (lf 3422773267) (lf 828762948696850582) (lf 6510338135) (lf 13825064995)) (node (lf 3959644179) (lf 11953940565911115726914) (lf 68726792233005) (lf 13825343566)) (node (lf 1417385) (lf 114363102478534) (lf 576527280542384184) (lf 1417385))) (node (node (lf 13624369291) (lf 11879702697) (lf 136904298930391) (lf 85771570872336)) (node (lf 99516339626131) (lf 16711622837) (lf 123709823844512) (lf 100067235512366)) (node (lf 121506840682637) (lf 963883583378350214) (lf 7449731119) (lf 136354475212896)) (node (lf 8486322021408760414342) (lf 123709085573325) (lf 4722929499901061333052) (lf 8486322021408760414342)))) (node (node (node (lf 1204363) (lf 90068884532266470469812234) (lf 14430134419) (lf 8658067569)) (node (lf 5301723143) (lf 8929043885775664726162) (lf 14765605018) (lf 117657945423896)) (node (lf 819738705199775878) (lf 102816351084699) (lf 15503777959) (lf 128655075131446)) (node (lf 6509830161) (lf 129206509478091) (lf 2007157) (lf 6509830161))) (node (node (lf 13355786375) (lf 11879686315) (lf 9003002018649834406036) (lf 3309861)) (node (lf 97317584773263) (lf 30239992635415) (lf 14832803997) (lf 126454307012636)) (node (lf 101715094446217) (lf 516143) (lf 4501501008774590709802) (lf 13825065027)) (node (lf 319523) (lf 15906611405) (lf 2040023) (lf 319523))) (node (node (lf 756688309946753158) (lf 792729753094504590) (lf 53332287348761) (lf 3162451)) (node (lf 10403094675) (lf 31339772715033) (lf 778327) (lf 15033720928)) (node (lf 102814874558603) (lf 14228750536) (lf 139104127393965) (lf 123159664394326)) (node (lf 1368103) (lf 113813011087502) (lf 16712114361) (lf 1368103))) (node (node (lf 95118293049483) (lf 11879653521) (lf 136904298930389) (lf 102264245534736)) (node (lf 954848893111279762) (lf 16711622809) (lf 63229100089443) (lf 117659421818926)) (node (lf 990879889489084556) (lf 5436416071) (lf 67627817787443) (lf 16241279077)) (node (lf 3825606697) (lf 123709085573265) (lf 139104597410012) (lf 3825606697)))) (node (node (node (lf 1105927) (lf 129205167038635) (lf 5973385299) (lf 8657969249)) (node (lf 96216999387271) (lf 7852204085) (lf 68725987057749) (lf 10201464856)) (node (lf 963870385950048390) (lf 12550750362) (lf 66527500754985) (lf 138550679928886)) (node (lf 53328528744465) (lf 129206509461643) (lf 139104664576213) (lf 53328528744465))) (node (node (lf 11208417415) (lf 15906250925) (lf 423386749323493398) (lf 3309867)) (node (lf 114910844690577) (lf 279253416822489110) (lf 139103322218709) (lf 136349911810076)) (node (lf 7969822190145161576596) (lf 1507488) (lf 129758144512202) (lf 917571)) (node (lf 1368227) (lf 44535523106831) (lf 1990839) (lf 1368227))) (node (node (lf 2885902347) (lf 96218677297294) (lf 66526426865689) (lf 3260771)) (node (lf 12013723795) (lf 66524279021593) (lf 4722803383716721393744) (lf 917539)) (node (lf 12550627467) (lf 118211393167559) (lf 7584211047) (lf 14362214486)) (node (lf 88859811084653856798556166) (lf 62128917192783) (lf 8389615675) (lf 88859811084653856798556166))) (node (node (lf 918820095555379338) (lf 32439284424723) (lf 123709622395033) (lf 126453501706256)) (node (lf 3691192343) (lf 33539064487979) (lf 128658297348258) (lf 128654538260526)) (node (lf 279240770828025870) (lf 14027399367) (lf 549502933931802674) (lf 136354877866086)) (node (lf 15637749927) (lf 941365585509941392) (lf 1056891) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 129204361715851) (lf 14832804051) (lf 3293443)) (node (lf 113811198697607) (lf 16443154611) (lf 68725987057693) (lf 10469269532)) (node (lf 3246879176145877778440) (lf 68723570860061) (lf 136355080093896) (lf 123157785346106)) (node (lf 10805813393) (lf 6241755211) (lf 136905641074869) (lf 10805813393))) (node (node (lf 9740205152083657170950) (lf 61026049810471) (lf 14564384967) (lf 3309881)) (node (lf 7674638256168252850312) (lf 12416639143) (lf 139103322218653) (lf 12214255651)) (node (lf 1269787) (lf 614467) (lf 1941613) (lf 117661569302606)) (node (lf 10773348927599370633250) (lf 4058707078566841466894) (lf 1117025763931635894) (lf 10773348927599370633250))) (node (node (lf 10403045515) (lf 62125695688745) (lf 66526426767385) (lf 3252619)) (node (lf 14161436819) (lf 12416639129) (lf 123709890961617) (lf 16643981347)) (node (lf 3394471143134332141588) (lf 127007083520135) (lf 7449960527) (lf 126458870415456)) (node (lf 100617059360903) (lf 53331750395921) (lf 2072701) (lf 100617059360903))) (node (node (lf 1140973579) (lf 102816619602099) (lf 9150593986187708924056) (lf 136349106503696)) (node (lf 47832446984211) (lf 32439015923739) (lf 958565) (lf 138550143057966)) (node (lf 423372451980951566) (lf 14564335817) (lf 16443662515) (lf 136355146301546)) (node (lf 15637881001) (lf 1728595) (lf 1007727) (lf 15637881001))))) (node (node (node (node (lf 1138823) (lf 32438747488267) (lf 16309199059) (lf 778303)) (node (lf 3154239499) (lf 133603213598867) (lf 14765670602) (lf 100065759117336)) (node (lf 100615582834823) (lf 4501284810151336230938) (lf 15504007367) (lf 123157516910646)) (node (lf 6509830173) (lf 8560262142083443769480) (lf 16309182643) (lf 136355683172466))) (node (node (lf 9597689991) (lf 8633913990596238000266) (lf 14564368533) (lf 3244301)) (node (lf 2951695242168969052168) (lf 1499191) (lf 16980386013) (lf 113260167282716)) (node (lf 88520954929289) (lf 516155) (lf 4501501009324950700106) (lf 133053390143546)) (node (lf 15100813465) (lf 14832771277) (lf 1135041812513849524) (lf 15100813465))) (node (node (lf 92919001391241) (lf 4058562945234340462606) (lf 53332287348821) (lf 3293509)) (node (lf 5570256915) (lf 1515577) (lf 6510338127) (lf 13825761358)) (node (lf 3959644171) (lf 1679561) (lf 139104127639757) (lf 133054732320846)) (node (lf 1482921) (lf 936862535504150670) (lf 576527280542253112) (lf 1482921))) (node (node (lf 13624500363) (lf 97318524493969) (lf 123709622509721) (lf 10939924496)) (node (lf 99516339658901) (lf 136901614280857) (lf 123709823778976) (lf 102266258800686)) (node (lf 720662262378037388) (lf 1035941177416278150) (lf 62129856946257) (lf 138553498501216)) (node (lf 8486322024707295297670) (lf 114912858316945) (lf 4722929499901061201980) (lf 8486322024707295297670)))) (node (node (node (lf 1335435) (lf 102816082665643) (lf 16309182611) (lf 8658067553)) (node (lf 5301985295) (lf 1482805) (lf 120960373571738) (lf 123155503644696)) (node (lf 963853893275631750) (lf 102816283967642) (lf 1044962122311188646) (lf 12214730806)) (node (lf 18143888220177) (lf 15772262603) (lf 68727597867123) (lf 18143888220177))) (node (node (lf 10134610055) (lf 11611234445) (lf 1761367) (lf 3326245)) (node (lf 114910844559503) (lf 279253966913945638) (lf 16980353229) (lf 128653330300956)) (node (lf 119309428007061) (lf 12416589985) (lf 130307900334251) (lf 14362001475)) (node (lf 352291) (lf 15906480269) (lf 2039991) (lf 352291))) (node (node (lf 900812294115631238) (lf 96768768688294) (lf 66526426882073) (lf 3293523)) (node (lf 12013707411) (lf 66524279136297) (lf 778319) (lf 15436374118)) (node (lf 10537361547) (lf 1630279) (lf 130307833036972) (lf 14362124374)) (node (lf 30239724216359) (lf 1712209) (lf 1121530463204868280) (lf 30239724216359))) (node (node (lf 112710479093899) (lf 797232803100295312) (lf 123709622493337) (lf 113259361976336)) (node (lf 954862087519248530) (lf 136901614182553) (lf 106993846205060452603936802) (lf 123156980039726)) (node (lf 990879889489035404) (lf 5973286983) (lf 64329148555347) (lf 128658296356966)) (node (lf 7046897705) (lf 123709085556881) (lf 16980541676) (lf 7046897705)))) (node (node (node (lf 1006706695) (lf 129204227498123) (lf 6241820755) (lf 3162371)) (node (lf 113809185431687) (lf 4094074901) (lf 53332555767837) (lf 133051108442136)) (node (lf 1253401) (lf 102816283967642) (lf 66528037642281) (lf 12482797626)) (node (lf 88521223381137) (lf 15772246155) (lf 139104664576181) (lf 88521223381137))) (node (node (lf 13355901063) (lf 15906218125) (lf 423386199232135190) (lf 3309875)) (node (lf 6493974569610265067656) (lf 101717107957927) (lf 123709890928797) (lf 138548935098396)) (node (lf 7969822186296669536392) (lf 1441952) (lf 129758144512170) (lf 16241279043)) (node (lf 1400995) (lf 43435743043599) (lf 1892567) (lf 1400995))) (node (node (lf 9597722763) (lf 1450033) (lf 66526963769417) (lf 3342691)) (node (lf 14161207443) (lf 11511308765289616048152) (lf 4722803383716721393696) (lf 1335408)) (node (lf 837755303000948874) (lf 127007486189767) (lf 7584211023) (lf 133055269191766)) (node (lf 100617059377319) (lf 53331750412305) (lf 8255332459) (lf 100617059377319))) (node (node (lf 918828891648401546) (lf 63225878470707) (lf 136904298930329) (lf 128652524994576)) (node (lf 5838675991) (lf 33539064487963) (lf 133056343859362) (lf 11677859886)) (node (lf 423355958903881742) (lf 14564270279) (lf 549502383035138098) (lf 138553901154406)) (node (lf 12416589993) (lf 1008921229322190992) (lf 1056879) (lf 12416589993)))) (node (node (node (lf 4764852231) (lf 129205167022219) (lf 16443416787) (lf 3326211)) (node (lf 783705509597364358) (lf 12416622741) (lf 68725718556701) (lf 10940022812)) (node (lf 88520954929301) (lf 68723570810909) (lf 136355080093864) (lf 12483076154)) (node (lf 123705863938193) (lf 7315628109) (lf 139104664330421) (lf 123705863938193))) (node (node (lf 84122371432583) (lf 61026049777679) (lf 14430134471) (lf 3309885)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 139103053717661) (lf 12215148598)) (node (lf 1946378259) (lf 680003) (lf 68727060930667) (lf 123159127523406)) (node (lf 1384611) (lf 114912858300615) (lf 2039929) (lf 1384611))) (node (node (lf 11476787339) (lf 62125695688721) (lf 123709622509781) (lf 3187075)) (node (lf 7748434236364146507923) (lf 16711622839) (lf 123709890961569) (lf 16644333688)) (node (lf 88521223397525) (lf 127008023109831) (lf 7449960495) (lf 128657893703776)) (node (lf 127005338427527) (lf 62127843418129) (lf 68727329235005) (lf 127005338427527))) (node (node (lf 1140973575) (lf 102816485367955) (lf 14832787659) (lf 138548129792016)) (node (lf 3691175943) (lf 67623924949035) (lf 1892455) (lf 102266795671606)) (node (lf 423372451578298382) (lf 15638077641) (lf 134706483716307) (lf 138554169589866)) (node (lf 8560118009301034123400) (lf 63227757764691) (lf 1007711) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204359) (lf 58827831894059) (lf 14295916691) (lf 576527829895462974)) (node (lf 5301723147) (lf 6863008549520194945170) (lf 120960373571738) (lf 102264782405656)) (node (lf 118207768879239) (lf 4501284810151336165402) (lf 15504007335) (lf 12214640694)) (node (lf 2214797329) (lf 1663051) (lf 133605898215603) (lf 138554706460786))) (node (node (lf 10134560903) (lf 3288703019) (lf 16443482325) (lf 3178789)) (node (lf 88520417992845) (lf 31339772796967) (lf 15101304989) (lf 117658213859356)) (node (lf 101715094462601) (lf 4228309039) (lf 4501501009324950700074) (lf 136351925076026)) (node (lf 15100813457) (lf 15906513101) (lf 2040051) (lf 15100813457))) (node (node (lf 110511187435657) (lf 97318524510375) (lf 53332287348809) (lf 3342661)) (node (lf 5570453523) (lf 31339772813337) (lf 794719) (lf 14362001443)) (node (lf 102814874558611) (lf 1745097) (lf 139104127639725) (lf 136353267253326)) (node (lf 1482925) (lf 114363102478478) (lf 576527279736946744) (lf 1482925))) (node (node (lf 9887797121271134789642) (lf 11879702673) (lf 119311441666201) (lf 95667175669776)) (node (lf 117108525703317) (lf 12416524441) (lf 123709555343520) (lf 11677491246)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 62129856913489) (lf 15704342629)) (node (lf 3825541159) (lf 123709085573321) (lf 4722929499900524331068) (lf 3825541159)))) (node (node (node (lf 1335443) (lf 129204361732267) (lf 1089988771796639890) (lf 8658034801)) (node (lf 96216999387275) (lf 3825639475) (lf 14094516378) (lf 126454038577176)) (node (lf 963870386017198226) (lf 12550815914) (lf 1908841) (lf 133053121708086)) (node (lf 53328528777241) (lf 15772278987) (lf 112434676543674628493180980) (lf 53328528777241))) (node (node (lf 11208351879) (lf 15906218155) (lf 423386749323591750) (lf 3211559)) (node (lf 97316510998665) (lf 279253966913945622) (lf 14832738461) (lf 10469900316)) (node (lf 6789122479188201341064) (lf 12349472928) (lf 130307900137643) (lf 15033172035)) (node (lf 417827) (lf 1695823) (lf 1990887) (lf 417827))) (node (node (lf 1812062219) (lf 96768768688270) (lf 66526963769429) (lf 3342675)) (node (lf 14161191059) (lf 66524279136281) (lf 1843297) (lf 15704342563)) (node (lf 12550643867) (lf 56630687948871) (lf 138554371571884) (lf 126458199326806)) (node (lf 56628540153895) (lf 53331750412365) (lf 8389615731) (lf 56628540153895))) (node (node (lf 95118293082253) (lf 1466419) (lf 136903762026649) (lf 117657408552976)) (node (lf 1237015) (lf 9150418326558640242840) (lf 106994141370980030466244642) (lf 11677769774)) (node (lf 2214813711) (lf 5973352521) (lf 549502933931933778) (lf 15435956326)) (node (lf 11879653543) (lf 123709085524113) (lf 16980541660) (lf 11879653543)))) (node (node (node (lf 2617319431) (lf 102816082649227) (lf 6241853525) (lf 3187075)) (node (lf 113811198713999) (lf 12416622771) (lf 68725987057741) (lf 136349643374616)) (node (lf 48929945346057) (lf 68723570860085) (lf 136904835915977) (lf 113262180548666)) (node (lf 10805813401) (lf 1053955576194228362) (lf 139104933028053) (lf 10805813401))) (node (node (lf 13356032135) (lf 1062946280693907596) (lf 119311441748167) (lf 3211577)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 139103322218701) (lf 11677319203)) (node (lf 7969822190145161576584) (lf 12349472928) (lf 129758144315562) (lf 16643981379)) (node (lf 1466531) (lf 4058707078566841499718) (lf 1892535) (lf 1466531))) (node (node (lf 10403029131) (lf 26941189365777) (lf 53332287234073) (lf 3285391)) (node (lf 12013756563) (lf 12416639157) (lf 4722803383716721328160) (lf 16241279011)) (node (lf 1286173) (lf 113812943986823) (lf 7584210991) (lf 136353804124246)) (node (lf 96218610196615) (lf 62127843434513) (lf 8255332411) (lf 96218610196615))) (node (node (lf 918828892453707914) (lf 92484965266054652776169490) (lf 136903761928345) (lf 9664593936)) (node (lf 47832447000599) (lf 33539064422427) (lf 133056612294818) (lf 133052584837166)) (node (lf 423372451980984342) (lf 15638012103) (lf 16443662563) (lf 15704391786)) (node (lf 15637815465) (lf 1008921229322158224) (lf 1056863) (lf 15637815465)))) (node (node (node (lf 2617434119) (lf 6862972516324592599178) (lf 14295916693) (lf 3350935)) (node (lf 927820697673220230) (lf 16443187381) (lf 68725718491165) (lf 95667980976156)) (node (lf 84122774184073) (lf 68723570745373) (lf 128108541313192) (lf 126456320278586)) (node (lf 15100813469) (lf 14027432139) (lf 1135043461982863572) (lf 15100813469))) (node (node (lf 110510650499207) (lf 4058562945784431853606) (lf 14430134423) (lf 3350935)) (node (lf 1812127763) (lf 12282388647) (lf 139103053652125) (lf 12482723875)) (node (lf 1946378251) (lf 811075) (lf 68727060930637) (lf 126457662455886)) (node (lf 1417379) (lf 114912858300559) (lf 66528306077785) (lf 1417379))) (node (node (lf 13624270987) (lf 11879702701) (lf 119311441764505) (lf 3219847)) (node (lf 1220629) (lf 136901614297257) (lf 123709622460577) (lf 16912449571)) (node (lf 121506840682651) (lf 118211393151111) (lf 7449927759) (lf 15033303136)) (node (lf 8486322024707362447522) (lf 53331750363153) (lf 68726792364093) (lf 8486322024707362447522))) (node (node (lf 3154255887) (lf 133603213615283) (lf 14832787611) (lf 85772107743256)) (node (lf 5838921751) (lf 67623924949019) (lf 495453140528414790) (lf 12214362166)) (node (lf 1318945) (lf 14027399305) (lf 134706483585203) (lf 16241279088)) (node (lf 1400875) (lf 12470386349580669698066) (lf 1007679) (lf 1400875))))) (node (node (node (node (lf 1335431) (lf 58827026554891) (lf 16309215443) (lf 8658067577)) (node (lf 3154239495) (lf 8929061901273753084066) (lf 14765670554) (lf 113259898847256)) (node (lf 118209782145159) (lf 4501284809600976371738) (lf 127008828350631) (lf 126456051843126)) (node (lf 6509830169) (lf 13893214411) (lf 1099011914909499570) (lf 138555109113976))) (node (node (lf 11208302727) (lf 4094042157) (lf 14832803989) (lf 3195173)) (node (lf 97316511015053) (lf 31339772796951) (lf 16980353237) (lf 123155772080156)) (node (lf 119309428007063) (lf 516151) (lf 4501501009324950503466) (lf 138550948364346)) (node (lf 1008894837687255184) (lf 14027432077) (lf 2040039) (lf 1008894837687255184))) (node (node (lf 110512261243017) (lf 97318524510351) (lf 66526963769431) (lf 3162439)) (node (lf 10134659219) (lf 66524279136309) (lf 6376054863) (lf 14362632278)) (node (lf 10537361555) (lf 1745101) (lf 130307900154029) (lf 138552290541646)) (node (lf 98967590600866) (lf 114363102445710) (lf 16712114409) (lf 98967590600866))) (node (node (lf 86321394720907) (lf 11879686289) (lf 136903762043033) (lf 100065222246416)) (node (lf 810733705035423890) (lf 16711622825) (lf 1859683) (lf 113261375242286)) (node (lf 990879889489084564) (lf 1646665) (lf 1990771) (lf 917605)) (node (lf 2751782921) (lf 114912858284177) (lf 139104664527069) (lf 2751782921)))) (node (node (node (lf 89070240874630) (lf 102815948431499) (lf 1744981) (lf 8658034785)) (node (lf 113809185431691) (lf 4094107701) (lf 1810525) (lf 128653061865496)) (node (lf 963870386017198214) (lf 12550815898) (lf 66528037642343) (lf 136351656640566)) (node (lf 53328528777233) (lf 13893197963) (lf 139104933028083) (lf 53328528777233))) (node (node (lf 13355835527) (lf 11879686285) (lf 423386749323591702) (lf 3309863)) (node (lf 114910844559501) (lf 279253966913847318) (lf 16980353181) (lf 133051376877596)) (node (lf 7969714099905612644488) (lf 1507504) (lf 129207851638955) (lf 15435874371)) (node (lf 811043) (lf 61028331806791) (lf 1990871) (lf 811043))) (node (node (lf 5033287691) (lf 96768768655502) (lf 53332287332377) (lf 3318163)) (node (lf 10403111059) (lf 66524279119897) (lf 53332555800609) (lf 15704809578)) (node (lf 12550627475) (lf 98530627489893313900199942) (lf 7584211051) (lf 128657222615126)) (node (lf 56628540203047) (lf 53331750412361) (lf 8389615723) (lf 56628540203047))) (node (node (lf 112711552966797) (lf 32439284441139) (lf 136904298930377) (lf 123154966773776)) (node (lf 1677910023) (lf 1531963) (lf 133606435250403) (lf 126455514972206)) (node (lf 1812127759) (lf 5973286921) (lf 549502933931933746) (lf 133056342933606)) (node (lf 12416524455) (lf 1008921229322191048) (lf 16980476124) (lf 12416524455)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 14564368595) (lf 3195139)) (node (lf 113811198697611) (lf 12148170901) (lf 53332555702301) (lf 138548666662936)) (node (lf 3246879176145877778452) (lf 68723570860077) (lf 136904835670185) (lf 117660227125306)) (node (lf 123705863938201) (lf 1679437) (lf 139104933028021) (lf 123705863938201))) (node (node (lf 7305658333200028598407) (lf 1433647) (lf 14564384979) (lf 3277113)) (node (lf 7674638247921714299016) (lf 12416639155) (lf 123709890863261) (lf 11678277678)) (node (lf 7969822190145161560200) (lf 581699) (lf 129207784521898) (lf 16912449603)) (node (lf 1859747) (lf 4058707078566841499662) (lf 1761463) (lf 1859747))) (node (node (lf 11476770955) (lf 62125695688749) (lf 66526963769369) (lf 3277173)) (node (lf 14161240211) (lf 12416639145) (lf 4722803383716452892704) (lf 16241680498)) (node (lf 51129237069837) (lf 118210990497927) (lf 7449960551) (lf 138552827412566)) (node (lf 127005338443943) (lf 62128917192781) (lf 8255266875) (lf 127005338443943))) (node (node (lf 1171471) (lf 92487031319405306755432466) (lf 9150562459341049888920) (lf 133050571571216)) (node (lf 3691175955) (lf 67624059232283) (lf 827491) (lf 136351119769646)) (node (lf 423372451980984334) (lf 13490512009) (lf 16443662547) (lf 133056611369066)) (node (lf 12416524425) (lf 1008921229187940496) (lf 1056831) (lf 12416524425)))) (node (node (node (lf 4764917767) (lf 8633913991695816810658) (lf 14832836821) (lf 3211529)) (node (lf 1187857) (lf 16443154581) (lf 15101305045) (lf 100066027552796)) (node (lf 101715094462613) (lf 11658617006051033448476) (lf 136355079848104) (lf 128655343566906)) (node (lf 10805780625) (lf 14832738507) (lf 1135043461982863540) (lf 10805780625))) (node (node (lf 92919001325703) (lf 4058562945784431853582) (lf 972895731106496662) (lf 3178821)) (node (lf 5570224147) (lf 12282388631) (lf 9298167940976408625308) (lf 12483584058)) (node (lf 3959660571) (lf 630851) (lf 68727060930605) (lf 128656685744206)) (node (lf 1482915) (lf 113813078204559) (lf 576527280542384216) (lf 1482915))) (node (node (lf 11476885643) (lf 97318524526737) (lf 123709622509769) (lf 83572547584016)) (node (lf 86321931657363) (lf 12416622745) (lf 123709823844560) (lf 16912769148)) (node (lf 121506572230797) (lf 127007486173319) (lf 7449927727) (lf 133055940280416)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 4722929499901061333084) (lf 8486285992611741450374))) (node (node (lf 5301739535) (lf 102816619585683) (lf 14832722075) (lf 10939990040)) (node (lf 100615582834835) (lf 2287666513556575436826) (lf 495453140528414758) (lf 113261912113206)) (node (lf 2214830105) (lf 15638143177) (lf 16309313747) (lf 16643981424)) (node (lf 32438747504683) (lf 12470512450370236071954) (lf 909407) (lf 32438747504683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e26337825b0dd5 0xed23c5c5530769 0x1e361e885530986 0x1e3e2a885530e79) (w 0xf123c8c3790691 0x1bba3c9c3c906e2 0x1bca3cac76d0aaa 0x1e563ca85510abe)) (q (w 0x1d823cbc07d047d 0x26a3ccc7590a1e 0xf8c1e2479b80b6 0xd223cfc0950f3b) (w 0x143c2df47a188ca 0x1e9603e86708f47 0x120a3d3c5510c09 0xe743c847a9871a))) (q (q (w 0xd223d6c3c70f57 0xda3d7c3e307ce 0x9423d8c3bd06fa 0x73c11e47b3842e) (w 0x1ede0fe83108f6b 0x14c23dcc3cb09ad 0x111c2e147bb8af6 0x1efe16185c28f7b)) (q (w 0x6461ef819109ad 0x1f062a785570ed9 0x8fa3d6c7ad0791 0x111c26b47c3840a) (w 0x6d4141800e8f8b 0x1f261f483c68f8f 0x17123e5c50f0a01 0x1f3e30387cd8a1e)))) (q (q (q (w 0x1f46126805d0a69 0x61c3e9c0f102f1 0x8b42f547d5864e 0x1a8c1c686aa8faf) (w 0x138c20b87aa8fb3 0x1f6e244848709c2 0x13923eec2df038d 0x1b1c00747df88e2)) (q (w 0x51c0a5800e8fc3 0x1f960a686bf0fc7 0x3a3f3c6df001d 0x1afc00747e98d92) (w 0xd0430e86448d7f 0xf941a447eb8c56 0x139425a84b10fdb 0xd6c1e047ef89c2))) (q (q (w 0x1fb625087ec8fe3 0xd2425a83e109c5 0x1fce3f7847108d6 0x1fd625a84b10691) (w 0x17bc3fbc2310665 0x1f7617287dc8ff3 0x1fee25583870911 0xd2222ec45d0f41)) (q (w 0x13243ab47a187c2 0x132c26487388ffb 0x138c3d584828fff 0xe942f448018946) (w 0x3a401c3490b42 0x97419946bb8d76 0x201e2558348900b 0x1c0c38084470e1d))))) (q (q (q (q (w 0x202e17481369013 0x6e431a865d0c4d 0x18d624f83488c4f 0x1be4406c25d038d) (w 0x17342f1480f8dbe 0x203c13086f89023 0x1b1e36381c6901f 0xc32409c63f0681)) (q (w 0x20563ee81b3036a 0x18aa36fc6df038d 0x122230ec1b90c3a 0x984406462b871e) (w 0xcbc114830c901b 0x1bac10a87e8902f 0x206e10b824a9033 0x14ca40ec2170a69))) (q (q (w 0x128c243481f89de 0x208e26084d49043 0x209630586070ec1 0x209e30686110ec1) (w 0x1b24375880d0665 0x1a5c3048690901b 0x20ae26486e89053 0x138c1e0839f0691)) (q (w 0xc8c371482d87c2 0x20c626586e6905f 0x1812419c38f0905 0x132c3a248358b9a) (w 0x20e62648754906f 0x3a35bc6b7001d 0x13143a446c38d86 0x13143ac483b8992)))) (q (q (q (w 0x1d7c274875a907b 0x1314364483f898a 0x210625681648d93 0x210e04b82150499) (w 0x77a422c3290481 0x15443ba41df8362 0x4fc35448478aae 0x183c3bf48498e3a)) (q (w 0xc32413c8270eba 0x156c379484b84f2 0x153c378484d8eea 0x13d2426c84d0aaa) (w 0x1bda427c0610a6a 0x1d6a428c6e9088e 0x1532429c6eb0ab6 0xd1c1fb4855874a))) (q (q (w 0x162c2e14857868a 0x216e1af83c690b3 0x21760e081c505d9 0x217e1c283f90919) (w 0xa22430c44b0b85 0x218e186831101aa 0x15ba432c2730605 0x1d64433c4e90bf6)) (q (w 0x1d843b1858b0eb6 0x1d7429d852490d3 0x17fc2fd830d03fa 0x1d6c3ac84e90eb6) (w 0x9cc38c826d0ec6 0x16bc3af85b310d2 0x13243a485b70e06 0x21ae200843e90d3)))))) (q (q (q (q (q (w 0x10fa436c1ef03b9 0x14ec2ef486f88ba 0x21ce200834890e3 0x17ec43ac2730add) (w 0x21e61ae83c890ef 0x149a434c4c510d1 0xf2c1e3487b8a76 0x16cc2d7876e90fb)) (q (w 0x1d342d6875290ff 0x17d43e6487f90fe 0x220614a830e8f9b 0x1b1a441c3190bc9) (w 0x814121488583e6 0x20ea443c6030bfe 0x184a434c8690b52 0x431288898cb6))) (q (q (w 0x804103888b8372 0x223e262875a911b 0x1d342c585a70ea9 0xcc2448c87f0eae) (w 0xe040254893832a 0x1dc42d98754912b 0x169c2d4874c912f 0x16a43a94897912e)) (q (w 0x16bc3aa48998b4a 0x1d4a44dc8990f06 0x1c3244ec7010b62 0x227644e85b70b5e) (w 0x184e30a86130001 0xcba30ac37106c9 0x226a44fc2210452 0xabc15882cd04e6)))) (q (q (q (w 0x228e27485249143 0xf1a452c53b0bc9 0x162c2b848a78066 0x22ae13983009153) (w 0xf12456c2cd055d 0xc1230ac3c90c2a 0x88a457c24d03fa 0x22c6128824f0452)) (q (w 0x942459c26d0559 0x22c445ac1b10366 0x22de27485289163 0x170a0eec1b103b9) (w 0x26410e48b9859a 0x1f8e02d814d0fc6 0x180c2fd8273060d 0x22f60e782429177))) (q (q (w 0x10ec241848f0bbd 0x1ce42d48744917f 0x230e0db84f29183 0x14da462c4990bbd) (w 0xf22463c05f00c2 0x162c3af48c9871a 0x232e2d485af0ec2 0x232c2fd85f5117d)) (q (w 0xe3429885390ec6 0x16bc46184cb0e76 0x21a441d85b3098a 0x22fc42a83c0917f) (w 0xe3429b8531045a 0x16bc26588c30e76 0x1314434883b0b66 0x22fe265873a90d3))))) (q (q (q (q (w 0x232e02d805d0a6d 0x15ba466c1cf0481 0x131445f48cf8b12 0x17a2468c38d117f) (w 0xd412748d38b12 0x235e13982aa91ab 0x1d8246cc4c50d15 0x1c0246dc7030b56)) (q (w 0x1c0a46ec5ab0b52 0xb0c19848df898a 0x238e139857291c3 0x23962d385a509e5) (w 0x239e2d885b509e5 0xf241e2835107ed 0x23ae3c4823e91d3 0x120c403c4a7100d))) (q (q (w 0x17fc47586ea91db 0x1f7419748eb8c06 0x102424687e3034e 0x23ac04c8247001e) (w 0x22fc2a281fd0d92 0x1d7429b805b00ee 0x23442d788c30a62 0x1f7641d85b310d2)) (q (w 0x1f8e0a784090919 0x254049821d001e 0x14c42a286c90fba 0x14dc02d88bf10d2) (w 0x20ec2d985af1186 0x17fc45e47dd91a2 0x13143ee48eb8c06 0x120c25383488fbb)))) (q (q (q (w 0xf2421d835111df 0x14c42a188bf0fba 0x20ec2d985af1186 0x23ba3eec8d110d2) (w 0x14c421d83510a86 0x16cc2d788c30792 0x2344434883b117e 0xa2414a833091df)) (q (w 0x3c04c821d061e 0x1b243ee848d0812 0x14dc02d85b7117e 0x230c298854511de) (w 0x234441d85b30b5e 0xa7419848f190d2 0x10fc23e85ed0b42 0xf041fb885706f2))) (q (q (w 0x1f741ae80930056 0x150c47785a9117e 0x16cc2d788c30a62 0x23c443488d11076) (w 0x23ce26287e88fbb 0xd441e08379087d 0x120c25388f58692 0x1f744798409019e)) (q (w 0x14c402d854311e2 0x16cc2d788c30a6e 0x2344477883b117e 0x16843eb47dd90d2) (w 0x129c11188d1838a 0x23be2468483029e 0x1d6a478c4210b41 0x17fc2fd84c50a52))))))) (q (q (q (q (q (q (w 0x1f742d9883d107e 0xe1447bc83b0b5e 0x1f7443481fd11de 0x10242d785a90d92) (w 0x53c18848ef9076 0x23be47988ef11f3 0xb3447dc0f10559 0x1174080843e91fb)) (q (w 0x240613982ac91ff 0x23f2481c54b0bdd 0x1d843af871904e6 0x73c44349058e06) (w 0x24162628904910f 0xefc47788ff11b2 0x16dc45f8603070e 0x20ec20485af0b52))) (q (q (w 0x12ac47a48ef91e6 0x123424180cf094e 0x21a4479840911de 0x1e42477c8bf1076) (w 0x120c1e084a70956 0x2416301890491eb 0xa240e282210621 0x1f7423f8905061e)) (q (w 0x16bc2d485b70d92 0xa642f649079076 0x218e18688631213 0x17bc431822d0441) (w 0x16dc36487dd1217 0x117446c89070b5e 0x21a41ae88f5070e 0x23bc00288bf0132)))) (q (q (q (w 0x2412483c83b086e 0x241c2d785a90b6e 0x23d41c3845d11b2 0x23bc45f886906ba) (w 0x1baa46cc83b086e 0x1d6c3818719110e 0x238c38c4887898a 0x17ec26287030ebe)) (q (w 0x14e4469483f907e 0x234411048d38ada 0x218c23e831091eb 0xfe4200883f11ea) (w 0x26401588d9087e 0x1f7443488ef06ba 0x16a42db88bf0d92 0x20ec2d9883d0b5e))) (q (q (w 0xfe4188883e91b3 0x16402d805d091a 0x16bc2db87dd11b2 0x20fe41d85b3107a) (w 0xe3c23d88f510c5 0x16dc21d84010792 0x17a2431c5af0b52 0x1baa46cc5a10a96)) (q (w 0x1f433748ef898a 0x241e2c485ec920b 0x23ca486c14f090d 0x12341e4814f06ba) (w 0x243e41f88bf1076 0x121c18884a711e9 0x244423f890a9223 0x16bc2d485b7121e))))) (q (q (q (q (w 0x1b2445f883f10c6 0x242e43487dd1076 0x242c0a8838f0919 0x20ec3ee886910c6) (w 0x218e41f88bf0d92 0x10ec1a888071065 0x201a485c38f0792 0x243e1e4848306a2)) (q (w 0xf9c44384c51209 0x129c1a48351078e 0x20f447785b70fba 0x243c1c388630b66) (w 0x22fc434883b107e 0x1c6410288ba907b 0x121c09c84c50ebe 0x16dc46f85af107a))) (q (q (w 0x23bc3ee888f1076 0x70c46c483d90c6 0xd243d881dd0382 0xf1c479838708f6) (w 0x10ec20484010792 0x16dc3ee883d087a 0x242c2d785b30b52 0x21a441d88bf107e)) (q (w 0x93411885e88f63 0x240c0e288d10b42 0x16bc2d4840108f6 0x8c4126483d870e) (w 0x21a2431c5ef045a 0x22fc1c3854b0bde 0x20fc3d888630fba 0x7b4126486390d2)))) (q (q (q (w 0x7b401881e0910f 0x23da447c24d04a2 0x1eac21f888f03fa 0x129c1a48351078e) (w 0xe141c3883d10c6 0x16cc2db86c90fba 0x21a441d88bf107e 0x10ec48746c98f62)) (q (w 0x20fc36487b18792 0x1b26434883b117e 0x12323eec05f04a1 0x100c241483b887a) (w 0x15dc2f4483d894e 0xd2425583a50906 0x106c206483d907a 0x225c274889a907f))) (q (q (w 0x21a613682aa90c7 0x192245dc4250bdd 0x162c3a346498cb6 0x1fb624f87ec917f) (w 0x1232468c4e109ca 0x112c2e248d9871a 0x23be0fe852691bf 0xd22479c5890b81)) (q (w 0x23de22d845f070e 0xf22481c4070919 0x12841a4490586b6 0x243e25084829217) (w 0xd22488c50f0b81 0xd441e04913883e 0x245e2108348922b 0x246621083810691)))))) (q (q (q (q (q (w 0x246e22d845f0691 0xd2248ec6031159 0xdcc1a4491f88de 0x248e48d843e9243) (w 0x121a492c0d9090d 0x11ec4914927873e 0x127c4854929873e 0x24b613683129257)) (q (w 0xf0a497c2c30559 0x234c2914931870e 0x24760e7891c91a7 0x942499c8f30851) (w 0xe341e049358432 0x24e61f287a0926f 0x3a3fbc7f710a9 0x9ac199467f8cfe))) (q (q (w 0x18fa49dc1c3038a 0x18fe1a080011112 0x222613782711115 0x3a034c06902c5) (w 0x7cc17641bb8376 0x1382445c3330662 0xd1c23b84e50746 0x96c120493d8686)) (q (w 0x6e24a0c66d127f 0xde427047eb8fd6 0x131c374494389c6 0x163c2f449458dce) (w 0x25261ef84d6928f 0x252e255838b0911 0xd343738939126d 0x25361a584ef0dde)))) (q (q (q (w 0x17ec2f8844909a5 0x254625185ec929f 0x1b844a9c07d0ccd 0x255e2fd817492ab) (w 0x5d2493c9270919 0x230a4acc4c901e6 0xfac271495b8a0e 0x182c302495d834a)) (q (w 0x16bc2d984f292bf 0x258609f895889e7 0x121c24180610729 0xa642be85a092c7) (w 0x13840cd83f092cb 0x259e1a3834509be 0xc4a4b4c5890b7d 0xf441db452f8a5e))) (q (q (w 0x14ec291496b8aa6 0xd224b6c5cf0a9e 0x247a4b7c47108d6 0xa64186491f88d2) (w 0x25ce03f817692e3 0xc8c4bac13f02e9 0x143c22b85c492ef 0x197c0c0867c92f3)) (q (w 0x221e443825092f7 0x25f603080590789 0x14c24bfc7950c09 0x260e1c489818a86) (w 0x10c24c2c3930a6d 0x1fc0bc498781ea 0x262e30686f29313 0x5d24c6c0fd0861))))) (q (q (q (q (w 0x135a4c7c32701fa 0x115c26943cf879e 0x264e13483349323 0x77a4cac48f09a5) (w 0x60c34e41df83da 0x26661a68430932f 0x25624cdc49909a5 0x19141a0499d8272)) (q (w 0x267e2e886048c8b 0x5d24d0c03b0259 0x268e09c814d132e 0x123c254899709a5) (w 0x269619386e0932f 0x5d23d1c7a30de5 0x143c27e49a782fa 0x1bbc37987951353))) (q (q (w 0x23ee19388fa9357 0x17123f9c1a30fe5 0x139c27e49ad859a 0x26c60d184e0935f) (w 0xab23d1c7a30ddd 0x26c434049b3859a 0x214422586eb1363 0xd3437349b58882)) (q (w 0xbc1e049b79356 0xf2c26849b9878a 0x26f616185c09377 0xcc24dfc44b1171) (w 0x21444cb49c18346 0x120c24f86eb0d92 0x26c24cbc5a50b5e 0x1b824d8c4410896)))) (q (q (q (w 0x1ba442889c3931a 0x127c4d889c2938b 0x25141a689c50dd6 0x1bdc4cb838d0dce) (w 0x16c42d785a50dd2 0x1bda4cbc5ad0dde 0x265c4e1c98b0b4a 0x271e2c485de932f)) (q (w 0x27261e089b906c9 0x272e34080f30861 0x27361d483a10905 0x10b24cbc9970692) (w 0x62433249cf869a 0x274e0c184d493a3 0x27561d483a509bd 0x273a4ebc4030691))) (q (q (w 0x27243738945136a 0x1bbc1d083a9074a 0x1a024dac6f70dd2 0x1b8416689d98346) (w 0xfe44da89d693b7 0x16942d785ad132e 0x26d624784d0932f 0x27224eec0f102e9)) (q (w 0x277e1a489390712 0xd02487c38b121d 0x26ec4e446438c86 0x143c30685be9377) (w 0x278e03f83b693c3 0x1e324f2c1510919 0xd3427e49e7869a 0x1ea424f86ea93d3)))))))) (q (q (q (q (q (q (q (w 0x17a24f5c6e90982 0x13524f6c5910962 0xd344c649ef891e 0x1b8424f89b113e3) (w 0x1b9c2d286f70b62 0x26c637785af0dd2 0x27ce271841f09c9 0x26c44fac49f0f51)) (q (w 0x27de0fc832e9363 0x1ba42d2834d1389 0x27162d886ef0b5e 0x1ea41c6848f1375) (w 0x1bac42889c50dce 0x26c62d785a51362 0x26da4ddc7f50bd1 0x120c27383a31392))) (q (q (w 0x1ba4377838b0a62 0x16bc4cb89b10692 0x277a4d8c5a50dee 0x26c4364894513d6) (w 0x169437b898b0b5e 0x182430249b18b5a 0xc9c16d86e0936f 0x13c60db84f0938b)) (q (w 0x13d20f1c1b103c5 0x6d414444f5836e 0x8760d9821c8513 0x88a10fc1b3043d) (w 0x6cc11042238366 0x7860d881e08443 0xa12143c1b5050d 0x6c44364285836a)))) (q (q (q (w 0x23960db88e490db 0x13ca473c1b711cd 0x13e42c644f3836e 0x8260d5820889f3) (w 0x9d213bc1ad04ed 0xcec1ff4275835a 0xff619d83fc87ff 0xd3a0e8c1a903a1)) (q (w 0x6bc275434f866e 0x13b60d784ec89d7 0x6422c6c4c50fa9 0x6cc44f41918c22) (w 0x223e45a888e8fab 0x228244fc6111291 0x12cc4b343218642 0x213e0db884e9143))) (q (q (w 0x223245ac32711f9 0xc9c15641ab8356 0x23f62608430911b 0x135a4b3c32312c1) (w 0x132c4b949df8986 0x27ae262817492e7 0x20b24fcc61109a1 0x6cc47a482d8686)) (q (w 0x25e6307897891eb 0x268a4fdc449130d 0x20c40bc49a3898a 0x27fe415817893fb) (w 0x230cc6190001 0x185c000461b8c36 0x185e31281b88003 0xd020dcc6290371))))) (q (q (q (q (w 0x196c32343418c82 0x632e80008c4b 0x1942310c6590c41 0x19541a046298caa) (w 0x1906327864a8683 0x190a30cc64f0c31 0x18f430d46438c9e 0x6c60d8800e8c37)) (q (w 0x3a0dfc1bf001d 0x6cc00741b7836e 0x6d60da800e8367 0x3a0dec1bd001d) (w 0x1b5c007463d8d96 0x192e369800e8c8f 0x3a327c69b001d 0x1b3c00746518db6))) (q (q (w 0x3e331800e8cab 0x71a003c007038d 0x340e3400b8016 0x71e19e84ea801b) (w 0x71a275c33d09d9 0x13dc27541c789ee 0x13b620d896489d7 0x263a32cc3a50a95)) (q (w 0x130c4b5465b8992 0x198e02f884e8cbb 0x25ca34dc17f12cd 0x13244c646cb8312) (w 0x1b4e26389ce8d9f 0x14c236bc9d71361 0x265c36b857f0716 0x155c30246db9362)))) (q (q (q (w 0x2c00381b4909f 0x1906320863292cb 0xc3a4b5c05f0441 0x1fc4ff498d81ae) (w 0x18ce30c8632931f 0x10ba4cbc9590d01 0x3d421749b181fa 0x2806079842e93af)) (q (w 0x265a501c3871391 0x22ca4cbc17d0346 0x1a042c380f5059a 0x265c468846b0842) (w 0x16c437086db09e2 0x169437b85af0dd2 0x4e436d89630806 0x127c2018487064e))) (q (q (w 0x265e2d886e10692 0x18124c5c98b0ded 0x251437c8a058b9e 0x155c1ce83e1107a) (w 0x26942d786db0de2 0x3f44c746db8b62 0x5f423b81a10cca 0x280c27184df0dce)) (q (w 0x270c25089a50db6 0x1b843748997068e 0x1bbc2d885af0b4a 0x20f607e888c8db7) (w 0x18124a2c84d0c09 0xd2c1da498f8ab2 0x270e0798976932f 0x138a4f1c3d513c5)))))) (q (q (q (q (q (w 0x12dc1f58a078336 0x282e30d864c9413 0x2c00680070d6d 0x283e07e8178941b) (w 0x121a508c5cf1289 0x2564217813907f2 0x5f44ac4a1381e6 0x285e13688b4942b)) (q (w 0x15b236dc5ad0db5 0x6044b94a1989d2 0x287616c86809437 0x27a250fc2cd0b81) (w 0xb9c50649e989d2 0x112c5004a2185c2 0xcc2512c6811447 0x106c2f64a27902a))) (q (q (w 0x28ae4ee86e09453 0x1532289c5130fd5 0x14c429b8a2d845a 0x28c62a98604945f) (w 0x1e8a519c2c3065d 0xb40d84a358b16 0x25442c487a2946f 0x112c2da8a350df2)) (q (w 0x68c34085b70dd2 0x1b6c37a84e1134a 0x16d43774a358c6a 0x28e619386e113c2) (w 0x28e251dc58b13c1 0x1bcc37b86f50b16 0x28f64a886f89473 0x28d422084211472)))) (q (q (q (w 0x28d637b83490db6 0x251251cc07f02e5 0x1ea451fc6f10ba6 0x276622589d89483) (w 0x68434085b71455 0x13840be84df07e2 0x3b40ba4a2b8c6a 0x4e451583bb1246)) (q (w 0xd242008483090e 0x18d4270817d09be 0x68450986809457 0x1ba44ec817d07e2) (w 0x18d427084df1456 0x29162e986049487 0x1a02523c34b1191 0x29041fc81a31402))) (q (q (w 0x28ac37489d91486 0x1b6c37a863509c2 0x25f44dc86b693b3 0x276437b4a018902) (w 0x68c51249d9946a 0x154c41a8a3c944b 0x2562515c6e70de6 0xfa43328a3d830a)) (q (w 0x121c09c8a2b09c6 0x1a042438139142a 0x105c23584210dd2 0xd2451a89d908b6) (w 0x276636d86f50c6a 0xa6c50ac26b065d 0x24cc07381c3038a 0x33c37789db0a1e))))) (q (q (q (q (w 0x20ac49185b30b6e 0x120c1dd81a3033a 0x20c426f83e90de6 0x20aa418c4e1090e) (w 0x20aa418c8310802 0xd244ec883108b6 0x1faa418c6f70c6a 0x1bca29ec53f0a7a)) (q (w 0x16ac4d2453f9462 0x5e2499c8311247 0x16542f649d981e6 0x28ae09c848693b7) (w 0x263a51ac1390911 0x28ba4c7c6f10ba6 0x4e432d4a2f871a 0x20d44ed86f89483))) (q (q (w 0x1bd449985a70f2a 0xd2441886350db6 0x18d42d4882a8c6b 0x9b418746359062) (w 0x24ce16c88929063 0x15ca521c3270dc2 0x162c2ef4a4989ce 0x29360be84d49497)) (q (w 0x2832527c4e70add 0x4ca528c2e505be 0x13bc2984a53853e 0x13c00b861a94ab) (w 0xffa00bc3b9076a 0x13e2168431017e 0x2fc1ff80170c99 0xe5200bc42d0862)))) (q (q (q (w 0x3141fe464d8742 0x148a1fec56f0ada 0x1bba1cdc39b0732 0x11f42f74a578b5a) (w 0x296e2c5887094b3 0x53434e818309ad 0x122252ec48f090e 0x17ba52fc1510726)) (q (w 0x20544494a61900e 0x60c34e87f914c7 0x1682532c4d702fa 0xf443794a678532) (w 0x1a0448388b894d3 0x1b8453489b514ca 0x1be442886f70b6a 0x1bd42ea86e30b9a))) (q (q (w 0x11fc18748b98a7e 0x29741fc89ce936b 0x1ba4377885109a2 0x175437188b914d2) (w 0x135a45cc53f0dea 0x26c437049cf87a2 0x17b42be830e94bb 0x29962d688b88afb)) (q (w 0x1b82535c14d061d 0x299437785b113e2 0x22e645c86e910a2 0x16cc37b89070f45) (w 0x22e437a85cd0df2 0x265c21f47a38a7e 0x53c1c286b7020a 0x1bcc1e884870906))))))) (q (q (q (q (q (q (w 0x14b4188499794be 0x125c31f49f18912 0x274c2678177010a 0x5344d1869d01ee) (w 0x16dc37089f10272 0xf4435a86e50dda 0x1b8c52f86b70022 0x1bd42e986f10baa)) (q (w 0x1a044cb84090bde 0x1104229844d08ae 0x1b8c37886f30f46 0x17342ea85d30df2) (w 0x14fc2fc86f70dea 0x133e45c85af1172 0x1a7437983d113a5 0x173437c87a3895e))) (q (q (w 0x14fc267848f0dea 0x265e1668978899f 0x133e45c85af099d 0x103245cc1490621) (w 0x243c4d1c48901ae 0x274e1a384a10716 0x272a4f8c40d0905 0x261a4e5c44108e2)) (q (w 0x16c437786e1069a 0x110423886810b5a 0x299622586ce930f 0x10344c6c0d91319) (w 0x29be108831094db 0x1994538c07f0771 0x1bac27283cb07da 0x1bbc1a68987099e)))) (q (q (q (w 0x1b6c2fc86e90b5a 0x1be429f85cd0dea 0x27f24c3c4cf0dd6 0x1a0433280f300fe) (w 0x261c0be81a3034a 0x133c37583ad0dd2 0x15c61fc8570930f 0x1be437a85cd0a7d)) (q (w 0x17ba4c3c9870b5e 0x138c31a8a73874a 0x1bac4c384a31286 0x150c51f4a75899e) (w 0x18d437a89870bde 0x25c251fc4cf0dd6 0x254424185a10a5a 0x1b8c3788a2507f2))) (q (q (w 0x1bcc51885d50ba6 0x17bc53a86f70dea 0xd1426786eb130e 0xe542444a25947e) (w 0x103400480d714eb 0x16244a84a7792c6 0x289651286e894f3 0x16840e1829d1429)) (q (w 0x174c378854512a2 0xd1437a85ef0c0a 0x137c1f686f30aa6 0x28fc4c38a2508be) (w 0x261c25184cf0dd6 0x1712512c4cf0dd6 0xd344e54a3f8586 0x4dc06380ea9397))))) (q (q (q (q (w 0xd3453840c7826a 0x1bcc2a985ad0dde 0x1b6c1f686650796 0x137c26786eb144a) (w 0x1ba2538c4cf0dd6 0x29c65128a710b5e 0x29c422f89cb0dd1 0x133c3758a250db6)) (q (w 0x261c2518a2514ae 0x1352267c4cf0dd6 0x12a41a449878932 0xea451649cb895a) (w 0x1352512c5310a6e 0xba41984a2d87a2 0xfe41c288d294af 0x120a469c4870912))) (q (q (w 0x17c10e4a7187f2 0x151e29885370a8e 0x11d4236c46d0691 0x28ae515865a94f7) (w 0xba419a4a7d87f2 0x107c1d1879094ff 0x268e4d184828f23 0x1e8a540c5450bdd)) (q (w 0x4540bc47a3891e 0x51c2434a838146 0x2a1e2d384ce950b 0x17b2544c38b1301) (w 0x27ec3704a8b8b2e 0xb7617582dd0d02 0x279c4fdc3851345 0x2a3e2e385ec951b)))) (q (q (q (w 0x2a32548c38513cd 0xb7454785cb0b2a 0x2a1c377834d0de6 0x2a045458a0d0dd2) (w 0x1be426786eb0de2 0x2a362a185ee85bb 0xc3418880d50511 0x133c2d482dc951f)) (q (w 0x1e8c37a85cd0ba6 0x14fc2e686f90dd6 0x3cc47e42dd8dea 0x11d4546846c8f47) (w 0x1bbc1a687a30d02 0x110426786e9150e 0x1342236c4cf0b52 0x1104236848f14d2))) (q (q (w 0x174c37c86f105ba 0x1bd4375853f0b9a 0xed41a289fa85bb 0x1ba44e9834d0c6a) (w 0x1bc42fc85a70dde 0x128c26f83cb0ba6 0x1bd429f85cd0df2 0x133c2d482dd099e)) (q (w 0x11844e9898e88db 0x133c16e846d123e 0xd1c31a42dd8dea 0xe144b6446d868a) (w 0xe8e1d1834888eb 0x1bc229fc48f1469 0x1b4059498f940a 0x133c2d282dc93f7)))))) (q (q (q (q (q (w 0x133e1a389a285bb 0x268a502ca2f144a 0x27e251ac7a9082e 0xdcc4e44a698796) (w 0x105c3d449c98782 0x2a4e03b8176950f 0x87254ac3871345 0x23c35b4a97845a)) (q (w 0x230c2984a998126 0x2a762a285ea9537 0x2a7e212841b0f51 0xd224ebc44913ad) (w 0xd1c54a49db93b6 0x2a8e2e9884e9543 0xe345024aa58de2 0x2a4e09c8a92940b))) (q (q (w 0x1234553c0d9061d 0x1adc10e8aa9829e 0x8b41e289b900b6 0x2aae1c685370a62) (w 0x8b45108a4d0661 0xe3429883cb0a6e 0x288647282dd0dce 0x2aaa526c9cb0911)) (q (w 0x239416e86e71442 0x169c3778aa50dd6 0x2a341a44a218dea 0x14dc02d83c4951b) (w 0x107c5434aab8722 0x2ab61a983c0950f 0x2abe1c68a930911 0x26e410e87e30d6d)))) (q (q (q (w 0x14c429b822d1556 0x35c5004aab871a 0xe343d484891403 0x20462c588109563) (w 0x1b9c3798a691555 0x29a627986eb05ba 0x2832559c19f0661 0x2acc17282df153a)) (q (w 0x2ad62d9897e953b 0x151426a817d144d 0xe3455585310796 0x17342ea86f90dc6) (w 0x13cc16e86e7156a 0x1bac53484570d02 0x289e51086f70dea 0x73628881cd09fd))) (q (q (w 0x16cc3778a271549 0x158c2ef45118dea 0x16fa2b1c58b09a2 0x1bcc30284d10aca) (w 0x288437b851110a2 0x12bc2f645bf8dd6 0x19940c7869d144f 0x2a743404a69953a)) (q (w 0xf7c2b28665135a 0x1be42df858909a2 0x1e542da86e10ac6 0x1bd437b86f30c0a) (w 0x1bac510851110a2 0x16fe1618ab28acb 0x25124d6ca511565 0xa742d045658aca))))) (q (q (q (q (w 0x199453484a71566 0xf2c1ef86811562 0x1bcc26984d1030e 0x144442882dd0dce) (w 0x173437c86eb1442 0x1bd42b285d30de2 0x14460cc833089a3 0x1bc22b2c39f1225)) (q (w 0x99c40a4a119422 0xaaa510c3310666 0xdd41e04a518586 0x1adc1c883c494d3) (w 0xf9c1e383551532 0xf8c36b4a9d9532 0xe3454c8a9d078a 0x102c0a7848c8daf))) (q (q (w 0x1e761c4879c9557 0x2a7654e8a990692 0x8627f8021069d 0x213a1a7c3890781) (w 0x1fc2427c6f10b9e 0x16fc34047f1870e 0x19942e286e1059a 0x16bc42885b107be)) (q (w 0x16b437786f30a1e 0x1bcc4fc85a50dee 0x13442d285af10a2 0x213441a44d18dd6) (w 0x123c3dc8ab08b7f 0xb7437386eb09a2 0x230c2a38a2e8f73 0xe34244814d0b66)))) (q (q (q (w 0x126434e848f0b7e 0x1b9c37584d10df2 0xf222a3c6f505ba 0x1adc54c85bf86be) (w 0x230c06b814b10ae 0xe3450284891346 0x151c4a28ab10f52 0x1a7424782dd0dce)) (q (w 0x173437584d10932 0x10a22a3c6f90dea 0x16bc2a3459f8b3e 0x215e2058a848d6f) (w 0x213a4fcc5ad0a8d 0x1be44fc86ef0f72 0x2a162d28850909f 0x1bac2a386b7109e))) (q (q (w 0x213e32d86e08d6f 0x4e42d986e90b6a 0x134424783f9090e 0x1ba42da8a5c9533) (w 0x214252eca990b66 0x1bac2d98a5d0b4e 0x1bbc3dc8aa494bb 0x23a254cc6f514ba)) (q (w 0x2a7c41f8a9d155e 0x2a2424480d70bda 0x1b9c24787a9071a 0x297446186b705ba) (w 0x8427e4a9d89a2 0x189432483fd0b7a 0x16a437b84531026 0x8637286ed0dd2))))))))) (q (q (q (q (q (q (q (q (w 0x10ac42885ab109d 0xe6c46981390042 0x1bc42e9855709d2 0xb7424786eb153a) (w 0x1bd452e86ef0d6e 0x862688a99082a 0x152a03cc0790c25 0x16bc010439b868e)) (q (w 0x1fec500848289fb 0x227c33245bd870e 0x134424785ec8c4b 0x1f54186484f8d6e) (w 0x175c37185c30586 0x15dc2bc88330c0a 0xb7437384d1091e 0x1bbc3dc86f10aae))) (q (q (w 0x163c37b858914ba 0x2a1435b8021109e 0x86375802109fa 0x215c33286d7131d) (w 0x1b9c24c869d0a8e 0x123c37586f905ba 0x1b5c378855709a2 0x215c01081890cca)) (q (w 0x151c24784990d3a 0x1b9c37584d10df2 0x13f64fc86ef05ba 0x1a040be87f91359) (w 0x123c01084fd030e 0x1bac4e886eb09a2 0x129427140218042 0x13f63e3830e89a3)))) (q (q (q (w 0x118437480f313fd 0x1ade0ce84e28a8f 0x5f421a8a930909 0xe1c27183c1078a) (w 0x11b449c891b0942 0x1b5e16e86e70042 0x1b8e1e0838d1289 0x12843dcc63506e6)) (q (w 0x1b9c010846d1272 0x1f5637c85cd05ba 0x1a041e280770a8d 0x24e448f8473070e) (w 0xb74373802108da 0x68c23b484f82fa 0x1ee4010846d0686 0x24e43ea84e3109e))) (q (q (w 0xb74373802108da 0x1b5e37c86d70b9a 0x5f423985470d01 0xf1403b84a109c6) (w 0x128454a4547870e 0x1dc07681788f73 0xd441e383c11252 0xb74373846d1272)) (q (w 0x84250863502fa 0x230c50289448fab 0x139426f87d50ace 0xb74373846d1272) (w 0x1be42e686d70042 0x213c1a986e2909f 0x128431a86f90b9a 0x11b449c86d709be))))) (q (q (q (q (w 0x1b5e01082dd0dce 0x2842371c17d13b1 0x24e41b983c1071a 0x1be416e86e708da) (w 0x8436b86f50db6 0x137c3ea84e4909f 0x1b9c2368939109e 0x1bd23eac02105ba)) (q (w 0x26aa469c6d70b4a 0x16b451784e7129a 0x1b5c37a86db0686 0x8416e86e708da) (w 0x234c37b87d50dd2 0x283c37447d5928a 0xf14370835100ee 0x1bc41c685b10782))) (q (q (w 0x13940be87d50b9e 0x1b9c2368939109e 0x1bd436d86f905ba 0x268a36bc0210dae) (w 0x1bc648f84610942 0x1ba23eac7f51519 0x25bc340891b0dc6 0x18d41b983c700ee)) (q (w 0x128c27184df0b7a 0x1b9c23689390dae 0x17aa010c02105ba 0x11bc3fa42dd8b2e) (w 0x17b2236c4e509c6 0x184437945bd8b26 0x1bca371c0210daf 0x278c379484f8c12)))) (q (q (q (w 0x842f981a50cca 0x251606c840c91a7 0x1b6c4d1838511a5 0x138c237846108d2) (w 0x1b9c42786f90946 0x262c37186eb0042 0xe744d148d38042 0x262c48f846108d2)) (q (w 0x128c46983790db6 0x1b8c375884f0df2 0x151c48f46e38042 0x2a522a3c60b0dd6) (w 0x118423484a30db6 0x1b5c375846f123e 0x1b8c01085470df2 0x1b6e1f0891e8a8f))) (q (q (w 0x1b6c469c6d70dd5 0x262c37180210a8e 0x3cc4fe45478042 0x1b8e03f85a90dd2) (w 0x84427c84f0df1 0x234e4698020929b 0x69434086e30cc9 0x13840be86e70346)) (q (w 0x234c2a3894d0946 0x276a371c0211316 0x128c42748d3900e 0x213e36b86eb09be) (w 0x1bcc30489db0df1 0xf8449c83e5093e 0x262c36b86eb109e 0x8601085470dc6)))))) (q (q (q (q (q (w 0x261a2a3c2310bd5 0x266c34e46d787be 0x213e49180208dc7 0x248e2fe85f70bc1) (w 0x18924a6c9c50041 0x1b8c312c17d0332 0x1b8e0be80210bee 0x13fa3f5c31d0fd5)) (q (w 0x99c332498789ce 0x1a0416a8191141a 0x841938a430dc2 0x4ac0b5498b83e6) (w 0x21662fb8858931f 0x1b824d5c1fd0a49 0x26b61938187143a 0x19944e8c3df09a9))) (q (q (w 0x842fb84d293f3 0x1bac19889fd82fa 0x1a040cf89f893ff 0x17dc42786f708ae) (w 0x1bcc4ff817d0042 0x1b8a427c6eb0662 0x1b842d586f708ae 0x1a740ca8681064e)) (q (w 0x84198884f0932 0x1b8e37586f90de6 0x842fb89ad09a5 0x1a744c58332909f) (w 0x213e379884f0932 0x1a044c5c2d91349 0x213c4e286f708ae 0x1b8c4fe884f8042)))) (q (q (q (w 0x1a724d6c6f90dd6 0x1bcc4d684990c4a 0x1be437586e3109e 0x115c4a686f68c4b) (w 0x1b8c4c586810c4a 0x1222312c6eb0042 0x85418846e3932a 0x25360fe823e909f)) (q (w 0x14da4d6c2170625 0x115c44f49c589de 0x27f62e886fa93f3 0x186a452c5cf1149) (w 0xd224ffc1410286 0x1e7a500c4b70966 0x2c35d479f8712 0x5341884a11801a))) (q (q (w 0x290e2a9870a943b 0x1c2a52ec9370dfd 0x2974542c7090a9e 0x29761b983791486) (w 0x1bfa546c0071421 0xd22549c553069e 0x1bfc5498a95950e 0x2974542870b0aa6)) (q (w 0x2a66048824e9527 0x2a7624184371345 0x1b82552c2170621 0x1aec38580990aaa) (w 0x12243d6805901ae 0x1e44543838d0f52 0x2a1452186ff1526 0x2abe04b83c89527))))) (q (q (q (q (w 0x2ac644381e104a1 0x2ad638385510e15 0x133a55bc5030a61 0xea41ad84ef0712) (w 0x133c2d68a04899f 0xd6c1c48ab70a86 0x9421c4ca93156a 0xe2454a44cf806a)) (q (w 0xe3451a438994ba 0x242e20f890a89df 0x297624480d70905 0xcca1c4c3891509) (w 0x290c37f4a9382fa 0x121a1c4c3891487 0x16e254ac41f082e 0x11da55bc4f10b0e))) (q (q (w 0x9f41864ab99286 0x5342be84869577 0xfa4271457d895e 0x9a41728334957b) (w 0xb7c1338a10957f 0x284655f83310666 0x2844560c1870d05 0xb7c1984a1182fa)) (q (w 0x2b1613383329587 0x2b1e55f8ac3000e 0x28465608a1102fa 0x2af2560c283061d) (w 0x5f45088703094a 0xf1c1cf89209593 0xdcc4854921878a 0x2b2e0bf869e9217)))) (q (q (q (w 0x242c4164ac99592 0x27cc564868312de 0xfa40be84e5157a 0x1c3a416ca110e06) (w 0x242e22b844911ba 0x17ba508c095049d 0x23c35d4ac98462 0x16b43864acd8126)) (q (w 0x1c2c1ea8666959f 0xb7c1728a8c95a3 0x2b561a9834895a7 0x2b5e2bb841b0b41) (w 0x149256cc09b0789 0x24c1e34adb840a 0x201c2434add86ba 0x2b8614c828895bf))) (q (q (w 0x944571c1fd0a51 0x2b9e06881b495cb 0x123424484190745 0x942574c3710747) (w 0x1d6a575c1b30362 0xf8c3374aed840a 0xf241c2852887c7 0x2bb6576871895df)) (q (w 0x2a5e29b8a970a61 0x2ba61e48ae90789 0x19a2578c38d0a6d 0x7f44964af384b6) (w 0x17aa496c23d0562 0x8f257ac2890532 0x73c2804af784a6 0xc06102830095f3))))))) (q (q (q (q (q (q (w 0x217e294885f0ae5 0x279420684190911 0x2bf61c2852695f7 0x103257fc2310a95) (w 0x73c3ac4b018832 0x129c5148ade9607 0x12cc49c44a7868a 0x22b2582c4e51453)) (q (w 0x15242f748ad81ea 0x2c2636d846c960f 0x1384585c6db09c5 0x17ec50c4b0d8d92) (w 0x14cc1d085369433 0x2c46304899e961f 0x19ae045807d0cd5 0x5e2589c611139d))) (q (q (w 0x2c0c3814b158116 0x1c5409f86a29607 0x1c8409f86ac962f 0x2c6e13286769633) (w 0x2c7600580070c8d 0x2c7e130825d000d 0x2c86130825d12c9 0x2c8e00580070d7d)) (q (w 0x92a592c3271519 0x2c00381b30362 0x92c02c8a36964f 0x53c1058a37849a) (w 0xb64592820b0622 0x262a594c2e505be 0x1bea4c5cb290652 0x262c594c3270646)))) (q (q (q (w 0x34591498b85b2 0xb6412e8b249647 0x262e4c582e505be 0x262c595c3291349) (w 0x23e451b498b85b2 0x2c9e0068b26965b 0x1682597cb2d0621 0x17bc598c5eb084a)) (q (w 0x2cd615b830c9667 0x244259bc5f70b81 0xae41254b398bee 0x2cf6204843e9677) (w 0x14ca59fc2111669 0x92a527c5fd149e 0x2a025a0c1f303de 0x1682598c5451662))) (q (q (w 0x22ee3eb822d1176 0x14ca5a1c041025d 0x2d1e1068b458a8a 0xee25a4c2950619) (w 0x1c825a5c6030c02 0xe9c0b54b4d92f2 0xe525a7c4b709c6 0x3645a8c48d124e)) (q (w 0xb84173800696a7 0x2204144830e96ab 0x1bac192870296af 0x22fe45f874296b3) (w 0x21625adc5f70b85 0xc94379485988ae 0xc943744b5d8e16 0x163c2f54b5f8e02))))) (q (q (q (q (w 0x2d8e1a686fe96c3 0x1d25b2c4e90e0d 0x2d9e05980b9074e 0x85c5b4c3a90a95) (w 0x2d245b5c5ed0bd6 0x199a5b7c29d16db 0xcc25b8c26513a2 0x2dc25b9c6831316)) (q (w 0x2dca5b8c6030bee 0xc9c35d4b73864e 0x2dde10b853696eb 0x16e25bcc5ad156d) (w 0x1c0a5bdc4f50a16 0xc9c3854b7d864e 0x2e06173833496ff 0x13c25c1c48f1219))) (q (q (w 0x161c10b8b858b5a 0x35e56080d711f2 0x2da62f58b690bd9 0x162c5674b87853a) (w 0x17dc3e787070b86 0x22742478a4a9713 0x2e24220844b09c2 0x1c2429d89f90e06)) (q (w 0x17f42fb8b49042e 0x1c3c1618b730c06 0x2dfc132866705c2 0x2db438849f99656) (w 0x994333818513f2 0x7141938b731656 0x27e61998331053a 0xccc12e82611649)))) (q (q (q (w 0xcc24fccb2b13f2 0x11f42c34a4b96de 0x2dbe28784fe96db 0xd225b9c1d51531) (w 0x93a1f5c3eb07da 0x12225c4c02b0062 0x14f25c5c3930296 0x14f616882cf08b2)) (q (w 0x561b780150071 0xe61f9834307e9 0x2d04127805b0445 0xdbe0f981ef0382) (w 0x54a1f9c4af034d 0xb9c19743f580c2 0x2e3e335823e971b 0x147a5c8c14d090d))) (q (q (w 0x15543024b9386fe 0x2e5e1a1851e972b 0x1e1a5ccc38d0789 0x209641287630c1e) (w 0x1a12428c8510dd5 0x1ba25cdc7250896 0x16ac2db86f70896 0x1a225cec6e10d02)) (q (w 0x1a0a5cfc6830b6e 0x147a5d0c70f0896 0x112c3454ba386f6 0x11243b04ba5888e) (w 0x1a225d2cba50d2a 0xcd25d3c74908ae 0x2eae1308ba985ae 0xfc25d6c37b0a39)))))) (q (q (q (q (q (w 0x1d525d7c345068e 0x1a3a5d3cba5174e 0x1d7a5d8c75b0892 0xcba5d9c6930892) (w 0x16c1254bb584ba 0x2ee64c589c0976f 0x93a3e8c2190fa1 0x7c41274bb7976e)) (q (w 0x5fc4ee41f183ea 0x2eee17489c093bb 0x2b9a5dec34d11f9 0x2efe1878311042a) (w 0x25c25e0c48f090d 0xf4437f4bc3842e 0x9a45464bc58e16 0x12943ed4bc784ce))) (q (q (w 0x138c22d89389793 0x2f3648d84e49797 0x2f3e18c813f0605 0x1bfa5e8c0e3026d) (w 0x16241504bd38116 0xc0c2f180dd04da 0x3762e8831902b2 0x1f0a0acc9b915b1)) (q (w 0xb8c5e847c38ab6 0x8c432c4ad994f6 0x2f464fc8b288cb3 0x2b0a569c2d915a5) (w 0x67c55f4bd5832a 0x560f3801497af 0x25920f3c19514ad 0x181c4084965801a)))) (q (q (q (w 0x229630488a49023 0x18924d8c4c91361 0x132450746258d92 0x2c4e2618b12941f) (w 0x2cc2516c6111459 0x175c56d4b31838a 0x255e2fe895695b7 0x1e8a52dc5d314b5)) (q (w 0x107c49047a38892 0x292e0e28a4a9243 0x177a5ecc6070c09 0xd0c5014bdb8c12) (w 0x28c63088a309407 0x288a5eec4cb13c5 0x13244ec4a238992 0x2f7e2a789b693b3))) (q (q (w 0x28e25f0c60f09ad 0x11a43784a39898e 0x158e2ff85628de3 0x4360868005021d) (w 0x283a087c4c113ad 0x130c51649d7864e 0x35e14180d6945b 0x296a141c55b15b5)) (q (w 0x1e444904a5b8c1a 0x2f8e2e68bd895b7 0x2f72518c4c31461 0x173c5ef4bdd8aa6) (w 0x158e2f9856297bf 0x230a5f2c22d0a95 0xcba5f3c5050b02 0x15e45334be990ba))))) (q (q (q (q (w 0x1d8c0c186b294cf 0xc002815297d7 0x26a62a889a897db 0x2ba25f7c4a314b9) (w 0x9945684bf1871a 0x2fce16a832e95a3 0x2fd63a383d30cf5 0x2fde33083d30d45)) (q (w 0x18c5fcc22d0445 0x2edc5fc4bfb8a5a 0xb545934bb78496 0xc644084bf985ae) (w 0x2ff632984ea9023 0x283616b82d51419 0x2ffe3a3834d0ee5 0x8724efc3d113bd))) (q (q (w 0x207c52a80630452 0x207e04c88a6843b 0x229e2998b0f0a99 0x2c52ac00d15d5) (w 0x2c3e12e8261163e 0x2c7c005800d0c79 0x300616a826104ba 0x1c005800d0ca1)) (q (w 0x97416a82db1807 0xe4430a4c0583e6 0x162c3ab4c078006 0x11fc2984c098ea6) (w 0x2d6e22b8b5a9817 0xc3a606c29d12a1 0x69a607c0d1019e 0x201c2f64c1182ba)))) (q (q (q (w 0xace159830c9827 0x212c4b5c96b061d 0x128c2f74c15838a 0x2e740d18850982f) (w 0x306e19486ee9833 0xc3260ec3290df1 0x144a60fc2b7045a 0x17dc2e185c108b2)) (q (w 0x17dc5ce85c28a27 0x2e765dc8b2b0546 0x2caa5dcc1a50661 0x3cc4cc4c218b62) (w 0x308e2da8b2a9333 0x14f422c87eb0bc1 0x17dc24d849d13c2 0x14f2167c2cf0bfa))) (q (q (w 0x17dc2ef89e108a2 0x1a0416882cf0bfa 0xcc40ce81a30d3a 0x306c37286ed0d6a) (w 0x1bdc5ce82c31846 0x1bcc5958c1d0b56 0x162c2d586f6859f 0x30741678c210dea)) (q (w 0x162c58e42cf9656 0x2c00686510fce 0xacc12442d1800e 0x9741058b3a8567) (w 0xb5c2d882d10a7b 0x1ad616782d505b6 0x2fe2167c53d059d 0x2ce4325453d980a)))))))) (q (q (q (q (q (q (q (w 0x2c00686510c7a 0xb6c16a82c3000e 0xb3e16786b505ae 0x1c005800d036d) (w 0x1bb60fe830c8d6b 0x2592167c5b5059d 0x13a42b947eb84f2 0x2cee122832e9673)) (q (w 0xc9c3844b9d9096 0x306e193869e97f3 0x199c341890b113d 0x6540ce8b7d064e) (w 0xc7460d8199183b 0x2ca44fc817d0c06 0xa2c144431d96fe 0xc3c06c8407063e))) (q (q (w 0x190c0a68b910c76 0x113c24784950e02 0x64426a844908aa 0x5f419186030bee) (w 0xf7c38286fd13f2 0xc745bf86670d06 0x6745be81950332 0xc9c59489f91836)) (q (w 0x12240fe8afc863f 0x2ca430085fd0622 0x17f42b8848288ab 0x2e5c5bd45718e1a) (w 0x169c04c802f072a 0x1c1c0ed82510b66 0x1c342b8856f09d2 0x2cbc1308b2104fa)))) (q (q (q (w 0x2fe42fe830d04da 0xbe193814f02a2 0x15c630085fd15f9 0x18ee20e841b0541) (w 0x1674321c5a91345 0x18ec07482a10aee 0xcac58f85710906 0x7f40d181550bb2)) (q (w 0x26446a83c88ae3 0x2d54289870e8b3b 0xc242b8832f0586 0x1c14341802f0416) (w 0x2dd419386fd0d72 0x2cac22a8151029e 0x123c18d831d16fe 0x17742ed849b093a))) (q (q (w 0x2ca44fc8bf90346 0xbe18f849916fa 0x14dc2a684f313a5 0x1c3218dc217103a) (w 0x153418ec327149e 0x2c9413e831b0716 0x28dc136825d04c2 0x85c18688f90622)) (q (w 0x12642ed8b7d005e 0xc7c5948b2b0bb2 0xc6e2c5870e805f 0x126e19384558e1a) (w 0xc7613e88e5063a 0x9842a68b250a66 0x17641c58a3704ba 0x12761368b291656))))) (q (q (q (q (w 0x169c26f8bad0b95 0x1bfa289c387123e 0x199c22a851313c6 0x6943018601064e) (w 0x2dfc59489f9070a 0xc9c56886fe88ab 0x11542ef45139656 0x70c13e8b490532)) (q (w 0x11fc01785fd0bee 0xc4424e8bf90a76 0x2dfc594830d11f2 0x12745908b2e893b) (w 0x2cac594830d11f2 0xb9c130832e893b 0x176e5c285868ae3 0x7f410b887b17f1))) (q (q (w 0x2cac30085fd093a 0x12761c28b7f1652 0x1bfa2eec49b0bbd 0x2e8438048d5864e) (w 0xf54193866693c7 0x17dc2ef4a4f96fe 0x2fe2568c02f0bfa 0x2d5629c853b103a)) (q (w 0x2dee10b88e50a6d 0x27e426d84691345 0x27a438344699652 0x1434193870d11ba) (w 0x16942d384690b96 0x17f42fb85df0b12 0x2dfc5aa802f0c02 0x2cac24e8b7b17f2)))) (q (q (q (w 0x169414444699652 0x82c46ec30d11f2 0x15c423482e1164a 0x23542d48b291656) (w 0x2c941058a8e88d3 0x29a24f4cb2b1652 0x272228ec51d06f6 0x1e841e24a6989ba)) (q (w 0x25c42cc82470f26 0xcbc28e8a690b96 0x16a42d389e905c2 0x2cac2b884690b4a) (w 0x11a624e8b2913f2 0x161c150863b01d1 0x9f42ef858901ae 0x98440e8b2509e2))) (q (q (w 0x17dc5da832f10aa 0xc7c0aa85d90bfa 0x2d544fc81a3005e 0x2ca45958b7f093a) (w 0x2dd44e380d6863f 0xc7c19588430b3a 0xbc2fe85f70b72 0x2dfc24e8b5513f2)) (q (w 0x35e2348b291656 0x177218fc3270e0d 0x17dc06b851d8b5e 0x12745aa802f0bfa) (w 0x11a45948b2b16fe 0x166655585b881af 0x16642fe85f70a39 0x26e41e2809716ea)))))) (q (q (q (q (q (w 0x12745aa802f01ae 0x11a45948b2b16fe 0x147604c85be81af 0x17dc06b85ad0bb9) (w 0x12745aa802f0bfa 0x11a45948b2b16fe 0x12745aa8ad081af 0x12765948b2b16fe)) (q (w 0x1a0c44e89e31331 0x16bc2d6831f064e 0x235424e849b0ace 0x27e40d1860301ae) (w 0x2cba06bc4691652 0x5f45164469842e 0xbc5bf8b2913f2 0x78224ec0d716fa))) (q (q (w 0x1c3c56e85710b66 0x1a0c22484570e02 0x199c04a819f049e 0x134c26a83cb07be) (w 0x180c2fb832716e2 0x2dfc59489f902fa 0x235406b8b7d005e 0x230a017cb2b093a)) (q (w 0x9f412880d783b6 0x2cbc5ba8b210132 0x2cac594830d11f2 0x9b418e8b20893b) (w 0x14cc18688f9165e 0x14e429d8bf9042e 0xc765bf8b291656 0x16665958b7b1651)))) (q (q (q (w 0x229c03080d70361 0xe141db807704a2 0x248c13e849b0b32 0x9741308513164a) (w 0xbc2ec86030c02 0xc3446a8b2b063a 0x35e594831111f2 0xf4452781a516f9)) (q (w 0x144e5bf8b2913f2 0x35c5948b2f1655 0x215428383c281af 0x25c33188c304a2) (w 0xc4424e827d0722 0x9844538b25061a 0x2cbc5948b2b04ba 0x2ca459585d901ae))) (q (q (w 0x13a4193870c81af 0x53c594449d97f2 0x22945c18b288a0f 0x2dfc283831301b2) (w 0x2dd406b8bf9005e 0x2ca4421824d0132 0x180c60e45079656 0x2cac1328b7f02fa)) (q (w 0x2dc22cccb2913f2 0xbc45245bf8932 0x35e5bf80d717f2 0xd41e484551245) (w 0x5445ba809904a2 0xc34188897104fa 0x2df406b848f11f2 0x2dfc0be83270b7e))))) (q (q (q (q (w 0x27e4195831d005e 0x98412e8b251652 0x141c2cc8c1b1656 0x115650e8b2881af) (w 0x2fe401788a516fd 0x199c03f8b4a8a0f 0x126c2f04599864e 0x1c1c2d685a70937)) (q (w 0x17dc3808599069a 0x144c18e802f0bfa 0x235459489f9034a 0x186a289c32701ae) (w 0x126a2ccc13d0276 0x17dc28985af0b52 0x144e18e802f0bfa 0x144c5be84991459))) (q (q (w 0x35c46a84551836 0x2dfc59489f902fa 0x35c10b850681af 0x135a22acb2b1652) (w 0x199c34183df1216 0x126460d8199032a 0x5f430185f708aa 0x141e5948b7f13f2)) (q (w 0x11542478afd0911 0x7f418e86010bfa 0x2cac06b821717f2 0x127429244559652) (w 0x17f42d3831f093b 0x2fe40fe831d0c02 0x35c5948b2b042e 0xbc2fe85f70936)))) (q (q (q (w 0x16242ed449b863a 0x278c21785e107f2 0x17f42fb849b0b4a 0x85c18e802f0c06) (w 0x1a0c079842b0612 0x141c5be89f90346 0x2ca459580d708aa 0x17f42d7849c805f)) (q (w 0x2fe40fe831d0c02 0xbc38085b3063e 0x2cac59480d7042e 0x544189402f864e) (w 0xc761c989e481af 0x1faa18fc09104a1 0xc3222ac26704d2 0x2e9c269449b8502))) (q (q (w 0x141e0e28b86893b 0x126e108849b1661 0x2da4599839b0b41 0x144e13f830c8737) (w 0x16fe1cd82311665 0x176e45382310a65 0x27822eec3f91781 0xd3400b45e18896)) (q (w 0xb940d18334802f 0x1e862e6856e8c77 0x210e5a48b410d69 0x229619189f90d09) (w 0x1a4a46ac4c90d11 0x1a3c2478a5b0b5a 0x248e3f686c89217 0x1a4448585a70d29))))))) (q (q (q (q (q (q (w 0xd2434b8353126e 0x248c24f84a10946 0xc3c342490b8d92 0x16a434a858b10ee) (w 0xe3c0158ae7173e 0xf041e3892908fe 0x13a421584a30d2e 0x242c34685af0d26)) (q (w 0x23541a889370d1e 0x1b24250849f0692 0x1a1a43bc6c90fda 0x21de43b890b8996) (w 0x1c005800d0cfd 0x2c00386549247 0x82c47c4929801a 0x3400381b29333))) (q (q (w 0x279600386c2938f 0x293e39e81cf0dfd 0x1daa534c3230609 0x82568c55f0ab6) (w 0xc8c3e1482f905e 0xa0e274828295bb 0x2112180c3230601 0x1eac4d14afd80fa)) (q (w 0x21962ea88649683 0x2d2e34488fb0e01 0x1c7a5aac0810e85 0x1a225b8c5d50ba6) (w 0x1c225bac0fd01e2 0x13525bdc6fb040a 0x183c4c84b838c1e 0x2646364875f0d26)))) (q (q (q (w 0x2c00680070fd1 0x59c02a8072970b 0xc8c46b405582d6 0x1a14079871680e7) (w 0x1a0c079870091af 0x61c3374b8796ea 0x2c0074b97830a 0x34003863c973f)) (q (w 0x3458e4bad8016 0x1f40e78844963b 0x1bea5e0c6690e3a 0x16bc2d8871701fa) (w 0x2c461918b1097f3 0x277260dc0fd055d 0xc8c1814c1d827e 0x21a6434830c9843))) (q (q (w 0x22b25a2c2111689 0x13ac27f4c23839e 0x9c41584c258ca6 0x40408281b2984f) (w 0x30ae045873a9853 0x30b62b0808b1089 0x30be3b188350ebd 0x1812618c3230c09)) (q (w 0x156c39f4c338d92 0x12dc4b74c358ac2 0x30e623186a5186f 0x233261dc2650665) (w 0x108423b4c3d8aaa 0xd342ae83b8987f 0xc8c5c381749883 0x31160ea824e9887))))) (q (q (q (q (w 0x1ce2623c07d02ed 0x85c50e4c49871a 0x31361eb86449897 0x2c42627c22b0445) (w 0x12443224c518d92 0x114c1e74491892a 0x314e0ff823c879f 0xc3a62ac1510fc1)) (q (w 0xb1c30e4c5784f6 0x302443a42c78596 0x21d63ab85d10ea6 0x2c4262cc2190499) (w 0xe3452e4c5b8a9e 0x317e1c689b898bb 0x1a92630c1430c25 0x17446184c63827e))) (q (q (w 0x319e1c5853498cb 0x1ffa619c3231865 0xfa42724c69871a 0x138425983ea98d7) (w 0x15443a84c6d89ca 0x1b1a637c56710fe 0x6743ed4c7185ca 0x4fc3528c73894a)) (q (w 0x181c44d4c758272 0x1a2263bc56718ca 0x6541994c798b1a 0x1c5c6378c7698f7) (w 0x24f414d805498fb 0x6745ea8c7f8662 0xf845014c81894a 0x68c4b788d09407)))) (q (q (q (w 0x9440e483209907 0xc8403b81708643 0x1c04191830503fa 0xc8c45743218ba2) (w 0x1a245c38320915f 0x16b463a8a031906 0x1c5c63e86c90ffe 0x31de63b87168643)) (q (w 0x98412e8c8105d9 0x2c3419983311906 0x12940ce8a03157a 0x31dc36487ff0b5a) (w 0x31bc19083190d4a 0x22443d043218e2e 0x1d3c39c8a0509ce 0x1d442a785510aa6))) (q (q (w 0xc0a637c7530bb2 0x9cc637430398ea 0x31be3a987170e02 0xcbc63d82c31695) (w 0x1c5c380875304e6 0x98412e86c69697 0x1ee263bcc7b17aa 0xc0c62847b9868e)) (q (w 0x9cc2e883230ea2 0x1c5c3a9870118de 0xcc41708c808607 0x1d443638c51033a) (w 0x1a94130826504ba 0x257c3a44c518632 0x3144199819d0d92 0x31bc18183190d4a)))))) (q (q (q (q (q (w 0xc0e38b85d10646 0xc0a4afc19d0661 0x31dc34443038642 0xc860c181870d4a) (w 0x6043448bd50d49 0x97433686c7030a 0xccc628c26104ca 0x1d32181c30302fa)) (q (w 0x1b5c3a44c6f8b5a 0x2e9c2e146d78d92 0x1b5e30486d698f7 0x184a63ec1391791) (w 0xf844b7461381f6 0x17441918bce9903 0x32161178162979f 0x21fa643c96f09c1))) (q (q (w 0x150c6434c898a1e 0x25ba645c5d70e9e 0x24e426f4c8d874a 0x32462ea8c30991f) (w 0x1b22649cc1d0d49 0x17546194c958946 0x219619188649867 0x1384271846b07d5)) (q (w 0x32662c785ec992f 0xe845ee8c490a95 0x164c2cd89a3070a 0x1b1c3a885ed0bde) (w 0x994336825d04c2 0x1b243a483df13de 0x1d4430682650cda 0x31fa4f7cc510eaa)))) (q (q (q (w 0x310a5eecc77033a 0x17b414e83310346 0x268c634854a9893 0x17bc2c9859b0f72) (w 0x4fc62487ff12a2 0x31441328bdd0d4a 0x97413086c713de 0x270616f89c097bb)) (q (w 0x1c5c4f784a317b9 0x31ea4f7c3030eae 0x31dc19782c3120e 0x1d5430783030eae) (w 0xb7c6214bdd8e92 0x1e44094c49865e 0x3dc07d849702ee 0x5d45c18453089a))) (q (q (w 0x67c33683df17c2 0x1b143a5872b05da 0x1d2436487010646 0x1a2203cc13f0eaa) (w 0x1d4403c82e513ba 0x4fc62487010646 0x1d241908bdd0d4a 0xcbc19987170d92)) (q (w 0xc8c4ee407993de 0x1c025eec13f1707 0x4fc0d186891706 0x27bc199819d0d4a) (w 0xdba5c1c71700f2 0xa7456b82ed0f52 0x68c5c187ff12a2 0xc0c3ab8333065e))))) (q (q (q (q (w 0x127203cc07913de 0x1d2430786c9091e 0x27443a8449d8eaa 0xccc24e819f0cda) (w 0x1e424789ef0642 0x1d543a4860f0d92 0x27be2ea8752893b 0x1d5c03c84a30939)) (q (w 0x307434440798606 0x27464e8866c893b 0x98412e8a8b0d8d 0x17542d287529707) (w 0x4fc5a586a4983b 0xcbc64c82e91886 0x1b2438b8b830642 0xc0c3ab80790e92))) (q (q (w 0xcbc2e489509697 0x1d5c03c8b831696 0x9944e84b4b8606 0x1d443088c95091e) (w 0x1a924e8c7490642 0xba45c384af12ea 0x1d2419089d1065e 0x325403c87170646)) (q (w 0xc8618187571696 0x12e43528bbb0939 0x1c5c1918c950642 0x1e418187570e02) (w 0x157c30240799696 0x1ba42af88968607 0x68427243218b76 0x225e2d3874c893b)))) (q (q (q (w 0xaaa4bacb87055d 0x22ac43f49d18646 0x1c5c2e887010646 0x1e4374855f0eae) (w 0x2d2e1c689c49157 0x8e45a580730ea5 0x1c5c38088ab03fa 0x157c3a6855b0e9e)) (q (w 0x1e437485610e72 0x1ba42af8c6e80e7 0x71c5a588748473 0x7f40ff82c70ca6) (w 0x1b143a580731156 0x156c3a787170e02 0x158439c855f0e9a 0x1ce3aa80790dd2))) (q (q (w 0xb34446827310fd 0x1c040ca8689170e 0x8e2455c7550abe 0x71c43a423980f2) (w 0x1b143a5861d0ca6 0xc5418b855f0ab6 0x72c15541c78eae 0x1d4c13981c70557)) (q (w 0x1c0438b83230472 0x1cc3aa80790dd2 0xc6435288ab11c2 0x1e4374875700e6) (w 0x1ce03c83210e2e 0x267a0e3c2cb0555 0x1b243ab87490c16 0x1ce03987170646)))))))))) (w 0xaa612182a902f5 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,1188999232510689289),(11,155187038290210930435637096831234848866338),(16,95663820357678),(23,12214837311),(28,123159329751184),(39,102158438038471720364048454),(42,66498447125093785481150608),(52,6383294111765882896523),(57,9298167937126372917334),(60,963872587053916246),(99,534854176828936409132123234440),(107,102816283967627),(110,30575915336141758412534769552011272218),(134,117659959230615),(135,436896998114123801),(172,7674777890848391692426),(200,4169401061505165893649),(213,2170465435547780508135207559380998),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(227,4464391319254534053929),(230,4464607518428148195369),(232,10847144907794660253702),(238,1035927981531660455),(239,1035925232752582790),(240,1035927981128999046),(241,1035927981531652230),(243,16711393433),(248,128104850071694),(260,10994736881380184383498),(270,73450951463264431780536494),(271,1053944579064430763),(272,1053937981860438154),(273,1053944578930204810),(284,8966081492409895477334),(314,11289668611578937106450),(315,11289920815357093109778),(321,4243237584543737667631),(322,837769598330101906),(323,1089973376620331187),(324,1089971177462849682),(340,2231297807869448973710161273372686),(345,56524108186546687029100686),(355,123617129618052973334986786),(359,76170628512829654730006574),(360,76171477310752275358351477),(366,139104932954293),(384,4501487472134567903279),(385,4722915978655341985839),(397,9150404784419448447030),(398,129206710657163),(399,788223404419457159),(416,14794739153262386675778),(423,1058460275534569670),(439,1053944579802652841),(452,119309226336310),(461,9335169527061232910508),(465,114912522731674),(487,38690090776634817505730592),(497,8265082711157211136016),(501,123709286916241),(505,9335061429120404750480),(506,914332989407846546),(510,102158733285470935664214100),(511,1522279351851835410),(554,842273747646161041),(558,119311441690777),(564,129205167063215),(566,1139547610023592096),(570,914299451417124962),(584,123315045737123898500644930),(589,9335169523209788121261),(590,1013428677374058641),(595,16980287642),(615,896312544523829383),(616,123709018079389),(629,194621209395299),(630,136355885244595),(631,8929282598548698480847),(632,15705358563),(633,1859799),(634,16242262243),(636,13724936101522781667380),(638,1094477524124123270),(643,139103925903541),(648,12349317265),(649,102816619511955),(654,1040445326933483655),(663,8670992143371883397274),(670,833266548122943608),(671,13556752411),(675,139104596926637),(689,2535603294400293739227754827317336),(690,121510599155912),(696,16711540905),(702,139104529899677),(710,53330005139470),(716,15089733908563463725062),(718,932356185352691847),(719,5111781311527836122423186156847252),(734,139104530170037),(735,9335169527061232910513),(749,1135036313881682090),(750,10335526995),(752,4464634545523806363673),(777,117570471175457089647689738),(778,8486466158039661658246),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(784,3252489),(786,138553498910766),(787,11548112178695171801122),(788,3285347),(789,120960171851915),(793,11326598117525976858630),(794,8301953677456122576942),(797,123706870669465),(798,1035908187906162790),(799,2028448957264014187361744988487686),(800,2777395),(801,1121529362887901386),(802,15052993570294320398402),(803,1089951383434608754),(804,3187027),(805,80273610948720),(806,1067481768373346442),(807,702641815480746012),(808,1116972981198831736),(810,1053922586415644778),(812,130307833077937),(813,47832447057946),(814,508960089509019662),(817,1090000867430719627),(821,113259361722383),(831,684627416971264024),(845,47832715468825),(858,124806650757288),(859,123709823778973),(861,819735405792378934),(863,837749804301860922),(865,927821796849270862),(867,963869287847886934),(868,1835103),(869,436892598725197841),(871,48384350666807),(873,463919145969926223),(875,554661819743394718282082918417),(877,1121520016837714127),(879,1135006073687965820),(881,61056436064227560790884384),(886,12550815787),(888,1121529363223486666),(964,8264925050529462878257),(965,4169387543009098809414),(966,508960089509019718),(967,126457662546031),(968,14832836817),(969,113813011112078),(970,15436464239),(971,4058562945784431853585),(972,9150621011627119288416),(973,783720353071489158),(974,1058459725644046478),(975,1058459725644292241),(976,563013732814045234),(977,53332152991769),(978,1035907085977903119),(979,4722915984153504366654),(980,129207381934287),(981,119311240405195),(982,977397681265098894),(983,116562259992721),(984,1139528917117911182),(985,1058448728514674830),(986,33249260347934903160397866),(987,12550619179),(988,1089994819244777677),(989,9039999100585275711690),(990,4722911482202741727288),(991,833236307928842328),(992,15435948139),(993,3947882487389555646478),(994,38690090776634818042658848),(995,1094477525801844870),(996,1013423728900579470),(997,4464621033075656671270),(998,4464621029226829250616),(999,4612231016111619637304),(1000,1062978716488294539),(1001,3468267139273010126862),(1002,1139539913442230472),(1003,139104596893867),(1004,914316493377355804),(1005,123709823385754),(1006,788221204657979531),(1007,1013424278857842841),(1008,963850593868234838),(1009,118211057508499),(1010,86322065752122),(1011,1134987379708313724),(1012,1008886590141939808),(1013,842273747646120104),(1014,123709890896079),(1015,1139534415280070816),(1016,1040449725382910157),(1017,139103322103961),(1018,139103322218696),(1019,138554371612832),(1020,139102986281120),(1021,139102114128026),(1022,138552827412575),(1023,14362984543),(1024,9335065930524431892640),(1025,626472622208433566263493066932),(1026,11745468576),(1027,16980353224),(1028,9150593984536427307062),(1029,9187451414198067822728),(1030,1008905283315695662),(1031,1135006074023149614),(1032,4612231017210392829981),(1033,14315123807345938333762),(1034,102816753746073),(1035,102816686686381),(1036,67706745750898610778406958),(1037,1058448728581857446),(1038,1062978718233223343),(1039,936862533691826311),(1040,139103322128538),(1041,4722803382616874156064),(1042,138555109933185),(1043,16644833409),(1044,138548666703896),(1045,117659421892654),(1046,932345188155047969),(1047,102266259095598),(1048,12550619187),(1049,120960373612683),(1050,4722929496052367867966),(1051,136353267253343),(1052,136353804124255),(1053,118211057238167),(1054,47832514355250),(1055,1103514963975757970),(1056,7563885732483294199948),(1057,8375664084311025746090),(1058,495422350444249102),(1059,15704383591),(1060,1035930179346415643),(1061,102816619602090),(1062,15704899695),(1063,102816082509963),(1064,9150593984535890436142),(1065,1053965469784858720),(1066,138554371612844),(1067,133605428011155),(1068,37783396492990287110930457),(1069,1040445877024571527),(1070,1116994424628682904),(1071,381322408580641962601415589930),(1072,4722911482202070384665),(1073,65977879126102),(1074,517946946456313882),(1075,4280162597888548659250),(1076,6899847929592644296742),(1077,972895731307823254),(1078,1035929631336022183),(1079,7933045819780329840790),(1080,38690238463189494776291420),(1081,118211661627592),(1083,121506236194840),(1084,968387732895285383),(1085,37783433377478385053810730),(1086,113812742193233),(1087,7651246166),(1088,102816753819802),(1089,38690238463185095320100893),(1090,7896039728446677811286),(1091,96218677321870),(1092,16616688732438838669006218255830958086),(1093,1116992775226917016),(1094,30790016974870),(1095,8486322025257252348046),(1096,1135024761694109782),(1097,12349317273),(1098,977373487780929670),(1099,136903559790678),(1100,16711041110),(1101,8053997654),(1102,7651115062),(1103,4169401061505165950993),(1104,1013428677710037149),(1105,36876480744838482845556778),(1106,819743103312715800),(1107,1135036313881641130),(1108,4612235524110098776114),(1110,4464503913093844484121),(1111,53199193063047703353057306),(1112,8633913992245169733770),(1113,806178421918326806),(1114,66524144877593),(1115,36876480744837932821069866),(1116,102815746990219),(1117,9335169527057608974507),(1118,33249260347934903093248014),(1119,9298248997517256466510),(1120,113257751429198),(1121,16242229475),(1122,38690238463189494440665117),(1123,129207784136843),(1124,129206509420686),(1125,129207784038539),(1126,33249260347934903160397838),(1127,1103448986633388082),(1128,123709555335328),(1129,139104932692168),(1130,117657945497624),(1131,963872585039691799),(1132,129206710821018),(1133,123153356161078),(1134,1121499123767738538),(1135,4722911475605000618009),(1136,1310777),(1137,4501523521823851372599),(1138,2040035),(1139,1859767),(1140,67707778930728215499636878),(1141,3800457151388492054542),(1142,139102315430088),(1143,6309335972843594014794),(1144,1117027414004408500),(1145,1103452285570973752),(1146,626472622208496616655927206026),(1147,1013429227600077003),(1148,12550750355),(1149,30790016974873),(1150,436897548205604886),(1151,7933045819780329840787),(1152,4243030392569445408790),(1153,133605092835482),(1154,1040449725315760270),(1155,16980344949),(1156,139102986346675),(1157,113259898986520),(1158,120960373448851),(1159,129207717478605),(1160,4722911482203815600184),(1161,121510599164104),(1162,968388282987135177),(1163,134704738697416),(1164,134704738697353),(1165,123709622509772),(1166,36573806500493921026777110),(1167,136904298930380),(1168,995414828620832910),(1169,810742502202212376),(1170,120958292803731),(1171,14094540954),(1172,1053941280395296874),(1173,15101305032),(1174,3793191914662709949794618148438038),(1175,833200019615399958),(1176,936862535705477262),(1177,12282208409),(1178,1058442130840731787),(1179,129206576603334),(1180,123709286916303),(1181,99517480566928),(1182,9150598488137598763160),(1183,34156212967058508257304590),(1184,4340792216068984735397028978540558),(1185,123709823721632),(1186,1089988771796639923),(1187,1139547611231781084),(1188,38689795628729638756548625),(1189,139103993176218),(1190,6309281903255759478798),(1191,4538335941879778246681),(1192,16980541665),(1193,819734300642893839),(1194,819750799357165583),(1195,67622112804886),(1196,391847254589390873),(1197,133056142303399),(1198,123709823754385),(1199,15101001885),(1200,3210012724440099692569),(1201,1053963273178300620),(1202,98968060395688),(1203,391845605321973785),(1204,1103452285570973784),(1205,8633918497494601662635),(1206,563012083009732682),(1207,123709622419609),(1208,134702725243050),(1209,355818457570426897),(1210,64684246648806723102892070),(1211,423370802713567254),(1212,4464621029226963206169),(1213,702645114417455128),(1214,114363102093451),(1215,8486285970618488438846),(1216,1139539913509281994),(1217,1139539913509298381),(1218,129207784259723),(1219,1022377595532795942),(1220,3468343704314966097937),(1221,12416393279),(1222,14161502355),(1223,66498926798986497085350028),(1224,73148276912643758413807648),(1225,101166412464273),(1226,8154037394664548139040),(1227,4464621029226963197977),(1228,102816082665619),(1229,38690238350587407785787421),(1230,698105775159246873),(1232,55616491349509745386070151),(1233,1089992070465749194),(1234,100067235586094),(1235,725131221214117910),(1236,544997684231815238),(1237,6309335972843594014818),(1238,1058448728716075162),(1239,1022377595532795974),(1240,48384350765111),(1241,4464391319254533873686),(1242,121509659500722),(1243,4612235519711716819006),(1244,114363102478471),(1245,1139544861982859464),(1246,833236307928842344),(1247,4722911482202070376473),(1248,15100977305),(1249,3468379731462717677593),(1250,1094503917571096746),(1251,810742502403670154),(1252,8486479672687237652682),(1253,14832697501),(1254,15906521293),(1255,38689795628729638756933664),(1256,265743168031834150),(1257,1090000317541171405),(1258,130307229155533),(1259,47832447057934),(1260,391847254589382670),(1261,1139547609688015048),(1262,3468267139272808808473),(1263,4722875442959758254112),(1264,544999334170386520),(1265,9150548930945954291766),(1266,62266321312731442619433038),(1267,4169428084752130891850),(1268,1089971177462759487),(1269,436883250863095830),(1270,1139544312227045589),(1271,1089988765822926907),(1272,8929215041255417397394),(1273,123709354016928),(1274,1058469621786099919),(1275,15637807273),(1276,102816552321087),(1277,53199119357155448965939336),(1278,837769594638655542),(1279,15089733922307694616582),(1280,123709890822301),(1281,1035951623716331725),(1282,9298249013467222294735),(1283,1013430876397346961),(1284,123708816728209),(1285,12507189738243388162054),(1286,833266548055834670),(1287,391847256132943886),(1288,932341891634348177),(1289,66494388463055062129967129),(1290,828758000491888784),(1291,98414411309081),(1292,4280162597888548659282),(1293,355818457369100305),(1294,12550750365),(1295,4722911482203211227161),(1296,102815075868817),(1297,66526292623385),(1298,1135036313882042570),(1299,16980541597),(1300,1013431426220679325),(1301,990907372581347360),(1302,508960090381475872),(1303,1135036313881927884),(1304,549501283456376894),(1305,1441849),(1306,73148683047310937955098826),(1307,792729753094414482),(1308,3210089270789955305489),(1309,4612231017211802476632),(1310,391847254186729489),(1311,833236307928744024),(1312,85217990074400),(1313,113261912383542),(1314,4722884457307113766974),(1315,129206508961863),(1316,1022384193340588082),(1317,1139513522210070688),(1318,111064097464474),(1319,8486430115490425069607),(1320,833200019615399974),(1321,74054676273597726984421512),(1322,54408119017795615619891334),(1323,16711418009),(1324,139104060334235),(1325,4612231017211802509404),(1326,14765605011),(1327,129207381745803),(1328,16980476104),(1329,102815881207961),(1330,544983388365709337),(1331,136355885252787),(1332,549472143847800858),(1333,12550815901),(1334,1089988771796639931),(1335,129205167038618),(1336,14765604947),(1337,139102986576077),(1338,8634067131677480796298),(1339,73148646153821141134328012),(1340,16980385909),(1341,136903761952921),(1342,990839752347803680),(1343,136901010129049),(1344,139103993299117),(1345,1906766880251053822288073121210382),(1346,128655075172406),(1347,129207180632271),(1348,139103993348301),(1349,139104932823221),(1350,819754099772031030),(1351,1089973926376145066),(1352,7489887057315329925199),(1353,1441825),(1354,14564368538),(1355,8670987639222433071242),(1356,792729752825897095),(1357,1090000867968205002),(1358,1089992070667075786),(1359,134705946730703),(1360,1089992070465708237),(1361,4722884455657577889854),(1362,129205167055002),(1363,116011027349651),(1364,13557522579),(1365,133604220297363),(1366,1040445877025063113),(1367,932356186829086859),(1368,8486322025257252274310),(1369,12349284497),(1370,126456051916854),(1371,614092012594657280801826586802),(1372,614086269680446730454357508248),(1373,133603213615274),(1374,1013430876330262673),(1375,92919471218833),(1376,133603213394067),(1377,12148015257),(1378,11611144337),(1379,87971199066247),(1380,139102986313901),(1381,819740897712545817),(1382,7637771781922016583734),(1383,127005807755318),(1384,128658296397871),(1385,101716369547318),(1386,1040448076048335047),(1387,136355885244596),(1388,75263159357832243644145800),(1389,121510599188622),(1390,481917598943272974),(1391,139102315413658),(1392,1103514961828012178),(1393,6309335972843526832202),(1394,433329189410821919893816623178),(1395,98416425255046),(1396,113813010727054),(1397,788210208669253766),(1398,8634085135073625366571),(1399,512567023331643174520758222890),(1400,129207784562858),(1401,6862837375892594237487),(1402,9335142502161444135058),(1403,6530642832140206948390),(1404,4058752127206894788655),(1405,73147908202978552159813771),(1406,495422350444249105),(1407,130307833036977),(1408,1089992620221554834),(1409,8486511180284925698087),(1410,8302030247448095752349),(1411,139102986543277),(1412,9335174021313870815392),(1413,9187491979584358441120),(1414,1121517267387154527),(1415,98967926202510),(1416,563012083211026491),(1417,508960090113040416),(1418,3468343704315972812822),(1419,927843788289327131),(1420,102265051283483),(1421,1089968428347703312),(1422,1089970077414260850),(1423,98967926202503),(1424,810746351097077906),(1425,837768498281513018),(1426,819754099772031039),(1427,810744701695393960),(1428,12483739711),(1429,12215238719),(1430,842269899086971035),(1431,102816149790890),(1432,1139547061408850093),(1433,1139547061408858292),(1434,102816753836202),(1435,544999333566079032),(1436,4501523526773063172146),(1437,101166815207591),(1438,972895730300797075),(1439,1058448729185902765),(1440,8929215042904819138769),(1441,65289410570967669760229511),(1442,1139539913509134509),(1443,1139539913509036205),(1444,102816753819818),(1446,56219515188070186161209369),(1447,1013422626838913172),(1448,1053957775351300234),(1449,8634004066435935133834),(1450,8929151935873978343439),(1451,8929066406522781909138),(1452,1008906383766847551),(1453,4464634536725028732953),(1454,100067235987519),(1455,963870387493060671),(1456,139104933011692),(1457,7600878270131204579382),(1458,8486321992267675230262),(1459,435806883542358030672054009992),(1460,139104597393580),(1461,9335151482422194176171),(1462,9003105606939358675099),(1463,4464621033075656900646),(1464,128655343706227),(1465,792729753027223687),(1466,117657945169943),(1467,1058470170803527855),(1468,614092012926716688527107997874),(1469,8633913996085943459883),(1470,123157516910655),(1471,12214730815),(1472,136901010202784),(1474,1008905284121591904),(1475,117659959230487),(1476,96768768532615),(1477,129207381500043),(1478,16711549097),(1479,62264992867876677941059626),(1480,120960373448861),(1481,136355079987368),(1482,4722915984152900124719),(1483,123154966257689),(1484,129206576603278),(1485,9150422813659485626426),(1486,6899911046516270555303),(1487,54408008319304680359378960),(1488,9150404799260976144438),(1489,136355079921832),(1490,1117015863091470423),(1491,1117015867252736089),(1492,100617126486176),(1493,100617059377312),(1494,1035926881885814886),(1495,117112015798416),(1496,8634085116382599127127),(1497,8929233021562488823895),(1498,12349464749),(1499,8744810635517526139046),(1500,15101001873),(1501,16711950489),(1502,3800466176732373311510),(1503,842269347921715334),(1504,569508638435044727787111186479),(1505,1103511113872875695),(1506,927841585306673206),(1507,819754100107386934),(1508,123705796829338),(1509,8302025744398761451680),(1510,1013428127618662560),(1511,68723436568605),(1512,12215124031),(1513,927841582420713487),(1514,12147990681),(1515,11342651537),(1516,4612235524109763330110),(1517,4612235521361185701980),(1518,423370804257071129),(1519,563012083009699902),(1520,4464548966684519170080),(1521,4612231017211601076286),(1522,130307833036971),(1523,15235178663),(1524,1116992774958588056),(1525,1135030261869674529),(1526,102265051635847),(1527,139103322062995),(1528,129206509060238),(1529,12282405040),(1530,9298086833846011830353),(1531,7600761199081552486428),(1532,133603145498647),(1533,130305752514731),(1534,224308023345251),(1535,9298194954321929101383),(1536,8486335540454650929254),(1537,1116991675178483832),(1538,833266548257185912),(1539,8671005660219421343883),(1540,9298249001915302977622),(1541,1062978719844114587),(1542,139103321923765),(1543,12550594707),(1544,8265136729060617158800),(1545,16980541640),(1546,8633918500243850543278),(1547,16980476129),(1548,74961296806285408341508142),(1549,391847256200241190),(1550,1121513963214520379),(1551,1067455928440643757),(1552,549472143847866394),(1553,36573806464468972835561497),(1554,123314639953795221704990758),(1555,2287662007757119340563),(1556,968367938397724810),(1557,1008919572671488015),(1558,43433930907686),(1559,623994928076636209867993628734),(1560,576527829895462971),(1561,1008876692993589307),(1562,128656685785135),(1563,1013431426757140633),(1564,8302030247994227081244),(1565,11745362065),(1566,34155954712645875041427470),(1567,9150688561780017922200),(1568,3800452665383265624078),(1570,792729753027199111),(1571,3468267134874963623953),(1573,129205167055005),(1574,1010193227901060127682560852034),(1575,1053944578862850186),(1577,33247747701406211737231398),(1578,7896048721899956518998),(1579,102816485163155),(1580,1058442681200525451),(1581,563012083009699899),(1582,129207381909651),(1583,129206576603271),(1584,117570471193471488425607174),(1585,963856087936098331),(1586,576529479162904635),(1587,129758144340138),(1588,129206979223647),(1589,1013428677307007121),(1590,1013428674152865937),(1592,7896039728446342111318),(1593,15100780698),(1594,1013427569674379291),(1595,963866538062061654),(1596,7895891064023134167054),(1598,123705796829211),(1600,1013429227197423769),(1601,123708951330969),(1602,6530926612800183943316),(1603,1013430876128936089),(1604,544998234658775126),(1605,42041642854913546420900425698097414203),(1606,1067476821309268121),(1607,1013430876934668495),(1608,576523981604765755),(1609,529885488389482957708808609817),(1610,16980353119),(1611,1013430873176088721),(1612,139104933011676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d42155c14118c1 0xc8637483158aaa 0x31d430ec5d114d1 0x21d63ab871700e6) (w 0x181c03c832118c9 0x22ae38b87570eaa 0x96c03e87c30e9d 0x24e43a8866d150e)) (q (w 0x129427184e107d2 0x1a940ce88ab0ffe 0x1c5c19188750632 0x1cc3ab80790dd2) (w 0x21d63038c648f87 0x1d42309c0f70c25 0x139c0e788ab96de 0x31a44e285370e9a))) (q (q (w 0x7f4102874f10ea 0x1ba438087550f86 0x1c5c03c83210eae 0x90c0e788968f87) (w 0xaa61548700912f 0x19b46358a09123d 0xaa4045807d0e72 0xc1418c86a5033a)) (q (w 0x31d42e88323060e 0x2c34250891e8553 0x2c324cfc1a518d6 0x225a586c19d094a) (w 0x1ffc4cf866d00fa 0xaa638083230552 0x225e0bd8bbb170d 0x1cc3e18c750646)))) (q (q (q (w 0x247c6354b4b8e2e 0x1ce433681a50f3a 0x2dbe03b808b00fa 0x1d340e7893f0ea1) (w 0x31a44cf89c50cda 0x1d3c5b78b4b0ffe 0x1f0c15481fd040a 0x1d5c37487010646)) (q (w 0x1c5c03c80730642 0xc8c63a83068553 0x1c0413987570ba2 0x21d43ab47c38ea6) (w 0x14dc27387a090eb 0x1d5c604887518d2 0x30823d0c75304e6 0xbd444b487598ea))) (q (q (w 0x1d5c2e8832310ea 0x2dbc380875304e6 0x1c040fe87a10eaa 0xc843e182050e9e) (w 0xc6443242f58dd2 0x1ffc5868c750d4a 0x1d3c3d0875505ea 0x1d4c3e181fd040a)) (q (w 0x1c5c03983210552 0x1d5c03c86e90e02 0xaa6170833080e7 0x222430d8bfd0399) (w 0x247c27241cd84e2 0x139425b891e85eb 0x28cc15747a189c6 0x8f4121825302de))))) (q (q (q (q (w 0x73c2af8323060a 0x1f0e2878750860b 0x7e2af801f0a02 0xb1c32984eb1155) (w 0x7fc0e6801f055e 0x1d2c39583050406 0x73c2af83230d8a 0x1e4190401f84e6)) (q (w 0x1b2438b83230c0a 0x7363a487550c1e 0x13e2101c2570ea1 0x13ac22686290cae) (w 0x183c27f85c10b8a 0x9bc0e787550bb2 0x80c0438888860b 0x1cac121823d0106))) (q (q (w 0xb2c19186c50e96 0xbec18281cf0eaa 0x17e42eb85d50f86 0x1e437480730e92) (w 0xbee38087550e2e 0x1ba438081cf13a1 0x73417d871700f2 0xb1e1638c2485f7)) (q (w 0x1b143a5823d0406 0xb1a101c1cf0646 0x1f0c17d820303fe 0x1c04362874b039e) (w 0x17e43aa80790dd2 0x1c5c0e685d50bae 0x73438b85d510fe 0x1b246188716839b)))) (q (q (q (w 0x184403c86e90aaa 0x18620ffc7490ea2 0x7fa101c0870106 0x73638b81cd183a) (w 0x7fe191822718a5 0x2af2113c5910bd9 0x80c0dc42c7834a 0x7fc121823d04b2)) (q (w 0xc8c362874b0e56 0x24e422084de83ff 0x25442c485910b86 0x1d4c61887ff192a) (w 0x1d4212cc70104e6 0x1d5412c82fb8c1a 0xc8c57b833484b3 0xb3434481a30586))) (q (q (w 0x16b400f874c860b 0x9cc3a98305040a 0x7fc3a8401f854a 0x964152801f05e2) (w 0x9bc13887530472 0x1ba4380871704e6 0x1d540e6807300f2 0x1fcc45a8688803f)) (q (w 0xbec61841ff8ffe 0x1d54380831503fe 0x138464685ee83ff 0x1ba211cc4a309c6) (w 0x158461841ff83fe 0x8e212cc7390ffe 0x7c0ff42718346 0x73403980790e2e)))))) (q (q (q (q (q (w 0x7fe25c87da803f 0x5c2152c5a5003d 0xbc6191807d030a 0x19b40d283e908d9) (w 0x1a245c3825905e2 0x269a12ccc751776 0x240416183310646 0x9642fa8bbb170e)) (q (w 0x1d4c380832318ea 0x1ba438b801f054a 0x7e0e6807300f2 0x68c0ce8c930d11) (w 0x32242e240798646 0x1c0403c84e10882 0x1d4425185fb0be2 0x7343aa801f0baa))) (q (q (w 0x200203cc71700e6 0x27b44dd87ab0f76 0x322c270894309c6 0x1d4c2eb874f0346) (w 0x1e212cc4a30baa 0x1a243808755059a 0x1cc0e6801f04b2 0x17543a985a50e2e)) (q (w 0x2ba200fc717003e 0x1ce29b88cb00be 0x1e611482310a69 0x30c20e6c29d0bd5) (w 0x165c5b442598bae 0xbc62c986c6854b 0x281a17dc3230f4d 0x247c2704305894a)))) (q (q (q (w 0xc861f687f4862b 0x5aa0d0c1a1192d 0xdf409744f980da 0xb5c56286c68a03) (w 0x18a6198801f05aa 0x195e3e088470ed5 0x111c3a283d31045 0x18cc13b47bb89a6)) (q (w 0x18ce10a88b884ef 0x1c3a3e0c65b0e19 0x8b418847c38cb6 0xcdc19d84329047) (w 0x6b40608276908f 0x6b6589877c8183 0x9de2e785cd0eed 0xc7a432c65b0e21))) (q (q (w 0x22c4eb431f842e 0x222603e817890eb 0x275a44bc09904a1 0x111c33c48ab80ee) (w 0x1d023ddc7bb09a6 0x1f1245ac5590a9e 0x1f1245cc6b117ee 0x22e424c878717ea)) (q (w 0xc9c38847bb8f76 0x157c39e48b9805e 0x111c3bf499f8ac2 0x269e26a84d307be) (w 0x1c424e2c5cf0eb5 0x18243ae49d18b9e 0x281e4eb870293db 0x1c2a12fc25f0499))))) (q (q (q (q (w 0x2c4e34abd9626 0x2bde2cc8644938f 0x2332586c65b0e05 0x111c44f48cd8abe) (w 0x2dbe44f877c9697 0xa24004822111f1 0x1cfc2e987429707 0x25ae4b5830c97eb)) (q (w 0x2fde2b085550e81 0x122c031852d0441 0xc3c2f784ed1046 0x2874257814d0bda) (w 0x18c296864c9047 0x2ff62e687528c9b 0x124e24b84930c89 0x196a24bc9d70711))) (q (q (w 0x18843114c1d827e 0x188e03681688c43 0x2e7e003800d173d 0x1d0a610c29912c9) (w 0x3940b24c258baa 0x38c0b344a98952 0x5240a287e89887 0x3146021812c9893)) (q (w 0x314e3c085cf0ee9 0x318620f8427025d 0xc3a3dbc7b70a4d 0x343274c6584fa) (w 0x17ba637c00b000e 0x343254c75895e 0xb4a63dc00b000e 0x8a44e346278c4e)))) (q (q (q (w 0x32260c186a098ff 0x322e59185d71251 0x2dc439185d70eed 0x1d4c2e9874e991b) (w 0x325e07e82b09927 0x2a3a64dc5d30ef5 0x23f264ec23f03fa 0x1de247ec34d088e)) (q (w 0x198264fc7250bae 0x2da2650c1830312 0x67c1994ca3838a 0x329e2e8871e994b) (w 0x1c9a654c13f12e5 0x1e02655c5d70b9e 0x1c22656c6110c16 0x1dd2657c6fb0bae))) (q (q (w 0x9aa658c721040a 0x1c52659c1c3038a 0x2bcc3904cb58116 0x32de0c1897695e7) (w 0x32e62ea85d10f09 0x32e439385cd0e45 0x4e44a683109973 0x6043534cbb82ee)) (q (w 0x19a409f8660997b 0x5da65fcb1904b6 0x318c38b4cc18cd6 0x330e1c981ba98c7) (w 0x33160e2859316d1 0x248a663c8890cd9 0x6240c3865f04ce 0x61c0c1867c9993))))))) (q (q (q (q (q (q (w 0x333658b81749997 0x273e39c89cf0ea1 0x333e34384570e89 0xc32668c4570e49) (w 0x1f43344cd3938e 0x33443424cd582f2 0x2226079888899a3 0x335266bc4990d61)) (q (w 0x12643564cd591ae 0x99c63d4cd98f02 0x335e66b878699b7 0x5dc4ac807d0cbd) (w 0x311e623866c99bb 0x197a66fc1990669 0x2c72670c189030e 0x99c1964ce397c6))) (q (q (w 0x329a673c19919cb 0x1f44ec4ca79956 0x33ae1c68a9699d3 0x284a676c5b50f29) (w 0x26560c38995030e 0x284e1948b151999 0x265619484491329 0x33363ba85d70e41)) (q (w 0x1e12677c13913d5 0xc3a13bc2771936 0x2c45cc499d933a 0x2fcc198826b0152) (w 0x2cc429b89c705aa 0x326e1c685ab11ce 0x122424685851449 0x32ac653877a8b0b)))) (q (q (q (w 0x1c742eb876a994f 0xc3c25389449957 0x25160a684af1722 0x2b12642c32b1909) (w 0xd1c23c4cf18332 0x1b7c6718c0288f3 0x1d3460489e099c7 0x1df267ac75119e7)) (q (w 0x1dea67bc78117c6 0xc0a67cc727040a 0x1d5c3a683038b9a 0xa8c2db85b5113a) (w 0x1d5267dc9950652 0x115c67ec5b70b56 0x335c678867899ff 0x1d1426b84d307a6))) (q (q (w 0x305613c8c149a03 0x25fa67bccf70efd 0x2b44302497f846e 0x151e2a38b689a07) (w 0x2d363928b4d0e39 0x16842a4841b12c5 0x273a682c5ed0bde 0x26540c38cff0b6e)) (q (w 0x341e0cc8166939f 0x326a684cc930c09 0xcbc44f866d04d2 0x1b1a685c751046e) (w 0x2cc468582d505ae 0xca42db85ab1a12 0x33fc11b85b50f2a 0x265467d85b1139e))))) (q (q (q (q (w 0xca43024995830e 0x33ee0be8330939f 0x6246508bd5173d 0x3426118826a99ff) (w 0x318e1948c63188d 0x2e522b5c56b0f09 0xca42d886930baa 0x24cc685c6910d0a)) (q (w 0x301c54b4933932a 0x34362da838d0b6e 0x1f12685c9951a15 0xf4462047c587a2) (w 0x344664689ce9a1f 0x1dbc3a1808b1a1d 0x32d46874d138efa 0x1754390871d0e2a))) (q (q (w 0x27bc38b4d0f9a26 0x22c68687449a27 0x1ac409f817700ee 0xca449985ab0e4a) (w 0x8dc2d885b51186 0x16c42da87951a22 0x1f143a14933846e 0x1f162ea877d0ea6)) (q (w 0x1f163e28d0f0e2d 0x2a5a4bfc32912fd 0x1f14686838d1196 0x24cc11b85b712fe) (w 0x1f162d885b51186 0x16d43e28c8d1a05 0xb6467d85b10652 0x20d434947c59a16)))) (q (q (q (w 0x1e0c1818770906b 0xca42d885ab0f0e 0x16c441a48cb8b6a 0x1a342af86970652) (w 0xc7241ac9950b6a 0xc7613b8a5f1602 0x273a499c1b30a6d 0x340e11b85b50f2a)) (q (w 0x342e19782110bb5 0x9dc6858ab31429 0xb643e282371a06 0x16d42d888c3106a) (w 0x1eee2dd87ba942b 0x2274681c5cd0ead 0x28944d147bb8f76 0x1eea687c3470716))) (q (q (w 0x1e543028277140a 0x230c2db8a1517ae 0x8dc15188930b62 0x20d416c88cb0652) (w 0x65419647bb8b6a 0xb6467d87ba9197 0x16ac59947bb906a 0x8dc2d88cb31a12)) (q (w 0x330241ac7bb065e 0xc4429b8139071a 0x8fc0fe8a158652 0x94c194867900fa) (w 0x3306198817d065e 0x2856198817d1429 0x19b25c7c329171d 0x8fc26b807d088e)))))) (q (q (q (q (q (w 0x34441e581589a23 0x7f4296821b171e 0x2ccc2df8cc1142a 0x230c3ca85b70b56) (w 0x20d40e185b10b6a 0xcbc1298329046e 0x1f143dd833102fa 0x22c64d868682b3)) (q (w 0x155460a81fd047e 0x1a4449185b1061a 0x67c133826908aa 0xcbc198825302b2) (w 0x1f144ca8329046e 0x291434941598f76 0x1a3c2ad83290b62 0xb5449182db0936))) (q (q (w 0xb643dd87c505ae 0x1d420acc99502b2 0x1ab216dc6910892 0x1d3a22ac66107be) (w 0x266c22a47bb9762 0x25243c0445589ae 0x227c39047c58cf6 0x1f124a4c669106b)) (q (w 0x2d34342445588aa 0x1c8c42c87248f8b 0x265619186850e4e 0x2d6a50acb550ced) (w 0x29164918c0305a2 0x19fc32888590fcd 0x9a466d467f8c8e 0xc1e191830690b3)))) (q (q (q (w 0x310217fc32305fd 0x131465b4b4d898e 0x277619389dc898b 0x23121e7c4c3079d) (w 0x2418e44c38c16 0x220e2e88882863b 0xb3a462c4b10bd9 0x175c18042cf8652)) (q (w 0x233619288cc8603 0x2c525aac60f0b85 0x13044d34b158996 0x269e19282b08983) (w 0x2a0a5c7c47f0621 0xc8c06e4a83830a 0x22de2ab88b681bb 0x5a4dbc5cd136d))) (q (q (w 0xc9c60d4017898e 0x24061918900898f 0x71a1e7c60f079d 0xc7465c41c7864a) (w 0x23162c888c4863b 0x2e722b1c5f90ac5 0xca458a4b9d85aa 0x22de2e988b6962b)) (q (w 0x2ec642589650619 0x2782261c53b0985 0x306e3a0873d117e 0x103420c834714e9) (w 0x30542df441996a2 0x310611689c694eb 0x17b265bc96519a5 0x330c29b4cc18b42))))) (q (q (q (q (w 0x334e6598bf29987 0x1d3c3a8825b15b9 0x336e114822095bb 0xcc25d4c2691751) (w 0x14ec3ad4d1185aa 0x345e0408b4c9a2b 0x1a9a5cac5cd1729 0x3cc09f868b032a)) (q (w 0x56418187629a33 0x5643af85b50eb2 0x222433e43038652 0x19ac4ec467d8cc2) (w 0x22243aa4d1b8d2e 0x222619486790d2a 0x9dc2e68a051a35 0x1a4a4bfc32912fe))) (q (q (w 0x25fc68dc67719d2 0x16d44738cf50652 0x2e54348497f9112 0xca422586930d2e) (w 0xf6c57b8c46972b 0x96c6638a8301de 0x1d44228845900fa 0x1d2c39586a50cda)) (q (w 0x25fc5ca86890d8a 0x1a32077c3291112 0x157c2da867119d2 0x33a434b43db8652) (w 0xf6c4e785cd0cf6 0xf6e1948d1b0652 0x18142af85b50e99 0xf6c3ab87530b9a)))) (q (q (q (w 0xc0c0d281a30652 0x197a181c5b102fa 0x27821edc6790896 0x16fc197445194f2) (w 0x1a9c09f8719182a 0x3cc34582d9032a 0x11660be817902ee 0x30541888be51665)) (q (w 0x4fc09c87190ff6 0x66434586a712b2 0x1f439d866f033e 0x8dc3a484590116) (w 0xe6a22cc17d02b2 0x1fee5998311045a 0x27541978be51669 0x2ccc4a888f114ea))) (q (q (w 0x3374623497f982a 0x8dc60a87fb0272 0x11640d181a502fa 0x33523fdc3290606) (w 0x318c66e867d027e 0x6740d281a30ff6 0xc0c194817d08b2 0x19f64a281a688b3)) (q (w 0xb6419782531975 0x564337807d0cfa 0x1fee181832902fa 0x1dc39d8a470861) (w 0x1a2c0798179162a 0x1fec523c19f174e 0x1d2422c832902fa 0x34640bb47fb82b2)))))))) (q (q (q (q (q (q (q (w 0x19ba53ac17d02f2 0x1c6453a807d148e 0x5f40ac87490ff6 0x2eba3fdc4590652) (w 0x23c42d084df153e 0x334c523c4a312a2 0xc0c22c823714eb 0x19a2181c7fb034a)) (q (w 0x1fee33b84598baa 0x1a4c53cc5d50d09 0x8dc676830295ef 0x1a3c2eb86848607) (w 0xc0e2d88302972b 0x17ba617c159185d 0x2bfe25187b915fe 0x11da181c5ab0605))) (q (q (w 0x24f41f884e513e6 0x318e18c8a68988f 0x22225cdcb9b0e2d 0x222633c8695030a) (w 0x30ba65dc1850cc1 0x5fc3594c2f8652 0x3bc4bd8be3198f 0x9ac1148311029a)) (q (w 0x8dc198833305ae 0x222644483290606 0x338a66ac17f0d59 0xcc419982d504ce) (w 0xc0c4448cdd9752 0xfe45c848898652 0x6140778a23094a 0x1e0c3a986930cee)))) (q (q (q (w 0xca4181888919ba 0x2d0427140ef985e 0x2d0616c83309113 0x8dc676830301de) (w 0x30be0bf897681df 0x273a66ec96f09c9 0x8dc67680ef1972 0x273e16a8ce281df)) (q (w 0x25ee4bd817f1975 0xcc2077c5ab01dd 0x31045d84cbb8606 0x338e59985bf0a8a) (w 0x1d7438c85551865 0x23c42f64c338ebe 0x30cc2518ce989c2 0x32ec16b833319c6))) (q (q (w 0xc0c0778d1102b2 0xf545a640ef8b56 0x1c54619c0810607 0x1caa65dc6690e3a) (w 0x30cc3a34847908e 0x1a3a619c67b0ee6 0x1fe2676c74f0896 0x128c2714cf58946)) (q (w 0x3be2d880ee9a33 0x1d34451c53b1145 0x1a042f086ee9a37 0x1ba42c581a30b6a) (w 0x1bd437986250dee 0x70c0778261101e 0x74e0e9881a9a3b 0x347616b8d1d065d))))) (q (q (q (q (w 0xb0c5c28a45139d 0x1d542608678948b 0x28ec3ac4d1f8ec2 0x34863b1875f0eba) (w 0xb461688b5b1245 0x25240a687eb061d 0x34840d386050646 0x195c13b817d174e)) (q (w 0x11524a4c26504ba 0x1156449832f04ca 0x1d443a784c30d49 0x11542238c090eae) (w 0xb0222ac89304ee 0x2e740a788190206 0x1c643f5830f061a 0xcbc12e8455170a))) (q (q (w 0x5f44a48c310c4a 0xcbc32b82771a3a 0x2e9222ac0ef0c4a 0x347c66b889f032a) (w 0x1d843aa877f0cf2 0x5f4197826508aa 0xb4222ac0ef0c4a 0x1f140a683110416)) (q (w 0x9dc0d386050646 0x19fa261c2c30cae 0x2664159808d0122 0xb541618a450416) (w 0xb64161899505b2 0x195c13b84c30c0a 0x130e16c832b05aa 0x162c5f18799166d)))) (q (q (q (w 0x130c3b1875f0eba 0x69a261c2c30cae 0x5440a681bd0122 0x82c4cc82b30622) (w 0x19fc64887248cff 0xb6426187831806 0x195c22a82d50656 0x16d407786251a3a)) (q (w 0x130e10b8bb088ab 0x1c84334889f0e31 0x111c38c467f8646 0xc8c33f87c58e2e) (w 0x1db42ae87408cff 0x2814302878f8f1e 0x230c0be867f1293 0x224c66b49999972))) (q (q (w 0xf7c26b84d5174a 0x1d843aa877f0cf2 0x97413284c31332 0x1c624ccc17d065e) (w 0x2652522cb85167e 0xc8c52282d1167e 0xb4616c82d50586 0xb4465c88c31291)) (q (w 0x34744cc832b08d2 0xb46077862508aa 0x1d846018a051a01 0xb5416c8ba705a2) (w 0x34740be88c31332 0x16d422a80ef0c4a 0x11562c585e085a3 0x1be437486ef0d02)))))) (q (q (q (q (q (w 0x178637a86f30dee 0x14a44f0853b0ad5 0x1dca294c42f0a4e 0xf241c2852910f6) (w 0x306a294c03301da 0x5cc21885270766 0x19ea1d9c65704ee 0xecc29d87471472)) (q (w 0x3b432b82770a52 0x2bbc3a043b399e6 0x1d4433a84e91472 0x9dc1d9876d0efa) (w 0xece01980ed0cae 0x1dd43bd8a3b0ed5 0x1a5a1d9c3b30eee 0x14a634686931146))) (q (q (w 0x112c3ab8d1b0ea5 0x112c34845298a52 0x33b4294856b8ea2 0x53c160810b0766) (w 0x7f412282470272 0x2ed43f5830d061e 0x195c13b82cf065e 0x1a321d9c0ef0bc2)) (q (w 0x1a5a294c74d0896 0xecc30246258b16 0x9dc0d28d1d02fa 0xece16881a30cae) (w 0x2ed43f589ab0619 0x1dc15946f98a76 0xb3c4e781790416 0x13a407986f90656)))) (q (q (q (w 0x1dfc3bc87710d2a 0xecc3c187550f0e 0x34740be80ef0bc2 0x195c13b82d10346) (w 0x1c8422a871c8567 0x1a1438b87270e46 0x195c13b8c310767 0x1c944e186b088ab)) (q (w 0x115437cc7550d2a 0x68c0ce817d0566 0x342c13542b385a2 0x11545da84c288ab) (w 0x11a2167c2cf065e 0x8222ac4c304ba 0x1c92167c455059e 0x281439e43b38766))) (q (q (w 0x1e9c424867112e6 0x28f222accb91186 0x1d4433a86911632 0xece1d9832308aa) (w 0xeca22ac7a70a51 0x3bc46182b3059e 0x68c0ce8d1d02fa 0xace2da82d1034a)) (q (w 0xb3e34889c30d59 0x19ba168ca5d0c8d 0x17821d9cca1197a 0x112c3e7452981de) (w 0x203c4918c7b0d8e 0xb0c16a8c051802 0x14a412e82610662 0x296a294c2b301de))))) (q (q (q (q (w 0x16d429445e1891e 0xacc19982b31682 0x14a60bf86a88567 0x1c7434689c30d51) (w 0xb3c390480f8e9a 0x16c415942cf8ea2 0x1d8c22387568567 0x2526223875890f7)) (q (w 0x1e024caccd50d21 0x5fc35349998b9a 0x270e58987469357 0x15ba159c5b70565) (w 0x101c24149cf8b16 0x291612d87969473 0x2bbe349817f0d5d 0x1a0259bc5590e79))) (q (q (w 0xcbc16182d911be 0x1bcc2878c150b7e 0x2ef437546f78dee 0x1b9a428c6e910a2) (w 0x1a0407988511936 0x227c332819f04d2 0x1bbc374817d0dd6 0x69453a46658de6)) (q (w 0x28341978c190cca 0x1ba437786f71662 0x16dc15982a301de 0xcc416b8ce28ccb) (w 0xacc33283331a22 0x99433e46658b62 0x19445a5800e8cfb 0x40c3f088190c96)))) (q (q (q (w 0x9940be82370cfa 0xb04067884b042a 0x16fc187832b173a 0x1994130825d0fd6) (w 0x27342f7467d8566 0x2bfc2518a770dcf 0xb04067883f0cfa 0x1fac1878b9d0b36)) (q (w 0x97413085bf0a8e 0x19f615986650656 0xb5c5998c411669 0xacc33e832f17e6) (w 0x130c13081d28cfb 0x34442df41d39662 0x74c2db867d0666 0x74e2d882b30cca))) (q (q (w 0x74c41785b701dd 0xc8c33f872481df 0x20d42ea8b6e8987 0x1c842a8871c8ccb) (w 0x1d742a887588cfb 0x1bde0be84c28ddf 0x18545da838f0445 0x93c12681d90572)) (q (w 0x1c5437b8265012a 0x1c7438b88d7177a 0xc8c39287c50e32 0x88c0cf867e8447) (w 0x88e191872502fa 0x143c5da896916d1 0x68c5cd8a3f0e42 0x1c8438e850f0446))))))) (q (q (q (q (q (q (w 0x74c15983230e4a 0x994197422381de 0x323411186048cff 0x1bda111c65703a6) (w 0x175458e46f78cfe 0x175438e48359646 0x19fc0d348518ede 0x1d7a46bc0ef0cff)) (q (w 0x199446fc7190baa 0x144430286658ff6 0x1bdc5d3817d11ae 0x19c246bc1d301de) (w 0x154434687590322 0x25a603b8bf08323 0x25640bc8a0d8272 0x6443a8869101e6))) (q (q (w 0x235c3c7867f0a22 0x3bc0be81d30dee 0xbea0c8cba70446 0x31ec5d682fb906a) (w 0x64416a82d71646 0xacc1118b3103a6 0x67c26186048323 0x19fe0e9817d0322)) (q (w 0x1df437bc5d50e41 0x67c332867e91af 0x19960e9817d0322 0xe345cc879307ed) (w 0x19fc123832e8cff 0x1e3c544838d0a6e 0xb6407788c30cca 0xacc1118191033e)))) (q (q (q (w 0x1d44223875c8447 0x175439242d98efe 0x1f1233fc7830ccb 0x237c33f844713de) (w 0x1d344a4877093df 0xb644f786050aa2 0x6440cf84c30446 0x1c720c8c17d03a6)) (q (w 0x1c94390822388a2 0x154440744518646 0x68c0ce817d0c0a 0x68c0ce817d059e) (w 0x88e2ea82228987 0x1c8c357813f12ad 0x6740be80f30446 0x344c46b81a315ee))) (q (q (w 0x74c22884c30cfe 0x1be2111c1910566 0x2e6c191817d08aa 0x19fc2258d128567) (w 0x15ac3bf445195ee 0x68c11184510566 0x6460e98191033a 0x25ca111c7c50e49)) (q (w 0xfe451142b38646 0x327c2eb8cec88a3 0x16c40c844559736 0x130e13083348323) (w 0x2eb40e982fb1645 0x3bc4028bab18f6 0x3be2d881911a22 0x1d6a0c8c2c312f1))))) (q (q (q (q (w 0x22c20e9c7190bae 0x16dc07742fb8392 0x15ae25c8ce881df 0x138c19986590bdd) (w 0x16d407746f98972 0x42c0678bbe81df 0x1dfc2a887708217 0x2360468c588f8b)) (q (w 0x2bc24a4c1b3114d 0x85406b4a3f842e 0xc3c13f81b281af 0x53c3254a758622) (w 0x2cfe612871495ff 0x2d0606f81930259 0x58a4c2c2191309 0x175438a4b4b8326))) (q (q (w 0x2dbe257848696b7 0x225609888950259 0x29d25cdc4af0d61 0xddc0994a75909e) (w 0x2cdc3b54bab86e6 0x2ec65fe8756966f 0x2fce3b785d30ed5 0x2cdc2ab855d0e7d)) (q (w 0x18402c8614966f 0x22c2e8874697fb 0xe1c2424c01996a 0x25c4818614980b) (w 0x100c49c4c15871e 0x306e1f284de9833 0x24da612c4c90e9d 0x230a1d1c38d0746)))) (q (q (q (w 0xe344648a9706be 0x1f456e4a978006 0xb1c56d8c6a95bb 0x1be264dc1a518b3) (w 0x2b7433646f9833a 0x132438b8c9b15bb 0x1b244738d0d1056 0x2b7438b4c9b8ffe)) (q (w 0x24c4158add8992 0xc6758c9b0ffe 0x254264dc8e70ffe 0x24e45028cbd953e) (w 0x76404c88b11732 0x1b2447385b11936 0x1b2264dc7ff0006 0x16c464d897f92fe))) (q (q (w 0x190413a4cd58b56 0xa3420980c507fa 0x17042b6886714b6 0x143c66a87fd1812) (w 0x22743a6875109d2 0xa8c2fd85f50992 0x326c17785ab1072 0x3162da85b1184a)) (q (w 0x1d4213acc950bdd 0x132444e874d1146 0x17fc5f282750ffa 0x280c61282a30bf6) (w 0x225c0fe86c90b6a 0x3163ff80c503b2 0x2a7c4738951145d 0xe344dc83e11272)))))) (q (q (q (q (q (w 0x31636487ff018a 0x1cf21fec91b0d91 0x132c3a046418996 0x3162db80c49147) (w 0x26ee1a185431375 0x1d1a60acbfd1829 0x28ec3a94c9b8996 0x335626487e09477)) (q (w 0x1d4266bc4c90e99 0x296c3a94ce38992 0x1ff42d588390992 0x34c243848f0946) (w 0x338c2d886c9019e 0x296e61280c519aa 0x1ffc4bf82c715b9 0x325441585ab0d92))) (q (q (w 0x2b7613f830e92ff 0x77c1974ce9829e 0x219c161826d0582 0x13243a98c090b82) (w 0x30942d885f512fe 0x296c2d588390a1e 0x77e66b8ce3018a 0x2ed412e82b9176d)) (q (w 0x9d215cc5ef0a96 0x53c13f831317ca 0xae436487ff0f72 0x16c43ff87b9192a) (w 0x77c0628cd50d92 0x9d6274896c83bf 0x13a423a85e114b9 0x77c3fe84c90ea6)))) (q (q (q (w 0x16c461285ab1072 0x31466a8ce319ae 0x281464a8a5c83bf 0x31466a81df071a) (w 0x77e3ff85b11186 0x2bea15cc83f0bd9 0x10322f0c00902a2 0x1b242468489093e)) (q (w 0x16c4004838f17fa 0x16dc3ff80c503be 0x152c0e28d04818b 0x77e36484a30bde) (w 0x12628d80490705 0x13a4433c4cb0e85 0x132c39f497f92da 0x120c1fc8a1894b7))) (q (q (w 0x162c4bf8a19870a 0x148a4bfc86714b6 0x254257dc5fb0bfe 0x152a478c1c511e2) (w 0x128c2f788f109de 0x268a277c6c90f72 0x312478c3470742 0x25f424440c58b6a)) (q (w 0x1024486497d871e 0x29ce539891a976f 0x338c12d84c90cd9 0x1c5e2648716992b) (w 0x132e06284cb0dfd 0x1b242f789d503bd 0xb340d1890a83bf 0x228a485c4cb0d92))))) (q (q (q (q (w 0x19042d4883712fe 0x27324bfc7ff0b66 0x1b2448d85ef086e 0x16a44bf8c9b03be) (w 0x10dc48741df8ffe 0x6745f6497f9236 0x33ce136830c99db 0x17d4680c9111145)) (q (w 0x1b24270890b0c82 0x241c2e04d058b16 0x1904451850f0bea 0x341464d84e11216) (w 0x16a441b86c912fe 0x77c3ff88670b66 0x241e078890083bf 0xf02682c38707f9))) (q (q (w 0x77c6828483086a 0x1b22685c6c909be 0x13243804ced99da 0x2fc0b84d0d818a) (w 0x22a40e3828b0356 0x13dc186826d0512 0x149c29181fd067a 0x3142fd85ff0c06)) (q (w 0x6ae264887e817f 0x171416680bf0d25 0xb4415850b0a1a 0x216c1af80770132) (w 0x4427a8d0d0bea 0x2fe6128ce30a76 0x2fc66b84c91475 0x110466a8ced19c6)))) (q (q (q (w 0x1ee448f883912de 0x138c0be8d0b0ffa 0x4e40ef88330d92 0x2fe2418385090e) (w 0x71e06284c9003d 0x342c0e3890d017d 0x2fc20b8a6c817f 0x28d205fcd0b038e)) (q (w 0x2fa27bc1df18d2 0x1ee448f84f709de 0x137c36481df1a16 0x9d438340bf8d92) (w 0x1c2c38487110e1a 0x1f40b84275818a 0x1bca277c60302e3 0x19d427484ef15ca))) (q (q (w 0x17ec2ff876d0eea 0x5c60b8867089df 0x13de31a88ef04a1 0x17d43b5853b02e2) (w 0x1b242fd85ff0c06 0x14ec2748afa82e3 0x143450f868e8a1b 0x162c2fa81710a1e)) (q (w 0xf841f283e909de 0x2b9431a41718d92 0x1dcc34b84e9123a 0x17fc2fa81710ef6) (w 0x1b241f083e50bf6 0x247429d84f682e3 0x1dbc34987770f0a 0xc413a81710efa))))))))) (q (q (q (q (q (q (q (q (w 0x17ec2ff85f50212 0x1b241f083e5018a 0x167c1a4417181da 0x46e082811b037e) (w 0x1e1c3bc886312d9 0x33c08d81710efe 0xe141de83bb087e 0x20cc24384830272)) (q (w 0xf841fe842b07ca 0x1b2405f85b302fa 0x100449c411b83be 0x1b2405f811b02e3) (w 0x5c43d4411b83be 0x13842d4811a84eb 0x2fc13a83e107fa 0x152a08dc6c903be))) (q (q (w 0x1fcc2f7865917d2 0x27d44ed8275818a 0x24e420083e107ca 0x77c36480bf0236) (w 0x17d447085c28237 0xff62648c08877b 0x137422083bd1071 0x20e41fe86c9017e)) (q (w 0xa5c21443bd8236 0x7f4186828912e2 0x120c48683850a4e 0x24e406285fb0bfe) (w 0x46c6718c250a76 0x13760ef86c9017e 0xd7c1dd85e119a9 0x13be1c785e08777)))) (q (q (q (w 0x2e8c18681c30511 0x325411f850b03fa 0xf244158077005a 0x3142ff86030a3a) (w 0x1eda27bc6c907d2 0x335427b83850902 0x17fc26e84050776 0x14ec27a89390bf6)) (q (w 0x1b2405f8ce3184a 0xeee0ef811b09de 0x13243a98a190a19 0x20e41fe87fd19c6) (w 0x71a26ec11b184a 0x137466b83bd0776 0x6aa0e3c11b0ffa 0x1ea41fc85fb0ada))) (q (q (w 0x230c27d84e703be 0x20e41fe81c7140a 0x169c0d5c11b03be 0xeee2648898838f) (w 0x338c24183850a1a 0x335c61281ab0ffa 0x1c5a1dec11b038e 0x137668685fb11c6)) (q (w 0x14942b981fd19e5 0x137429d85fb0bfe 0xef41fc83bb09d2 0x338c61281c719ae) (w 0x71e0d5811b0ffa 0x28141dec5a71185 0x77c08d81ab038e 0x46c1f082748237))))) (q (q (q (q (w 0x6ae0ef86c9017e 0x6ac0e3ca9f0bd9 0x46c0ef80bf1272 0xf8408d89db0d92) (w 0x1b240ef80bf07ca 0x235208dc5af017f 0x343436482cd0346 0x77e2d680be8357)) (q (w 0x77c66b87cf19c5 0x20e436484e30356 0x77e220811b0ffa 0x25f452e89b919a9) (w 0xb3446a42758ffe 0x25bc2d68cd70f9a 0x11040ef83e119c6 0x34343ff80bf0d92))) (q (q (w 0x39a0efc11b1072 0x10a455b80c9052e 0x17042c4819d0346 0x121c2d68cd70a1e) (w 0x138449c81ab0806 0x2fc06285f509be 0x1ffc0ef8ce31072 0x1f32073c11b0d92)) (q (w 0x16b466b8ce30356 0x2fc26f84e30882 0x6ae08d88390d92 0x1ffc0d588c51271) (w 0x2fc36480e70236 0x9d2073c0bf0b4a 0x1ffc63487a91832 0x2fc36480e70236)))) (q (q (q (w 0x39e2d48836817f 0x128448d84e51216 0x190208dc6c9017e 0x17d42c585b31a02) (w 0x46c2518c9b10ce 0x39e07386c9017e 0x39c21c8d050781 0x9840fb832e8237)) (q (w 0x6ac4fb83828357 0x69404d804904c2 0x12841a486c909ca 0xac05f86c9093e) (w 0x1261e0838f078e 0x6ec0d5c51b0705 0x12421f88ff0246 0xe3c1e3843f0056))) (q (q (w 0xd241a883c108f6 0x13942d485b3093e 0x1b24250811b01ce 0x143c4d74049817e) (w 0x1262d7804881cf 0x10fc6148a1f10ed 0x2894299847b0726 0x2f6c29c853b14b6)) (q (w 0x20dc320858b0a1e 0xdc427985a90b66 0x132c64d83491146 0x123c2fd85f510ce) (w 0x136424f84a10946 0x1fb405f86c90092 0x16bc02480bf0d92 0x129426486a48093)))))) (q (q (q (q (q (w 0x46e02480bf0d92 0x24dc612887119c5 0x20e42dc83fd06a6 0x123c06285fb0bea) (w 0x1ffc3f684a30ffa 0x2fc24f84a10692 0xf02062c0490d92 0x2aa466a412388ea)) (q (w 0x17d4441871709de 0x309429d811b091e 0x31447287ff140a 0x128c02487fd19c6) (w 0xd5423a80bf0d92 0x23945028c2509d2 0xeec2d38cd719c6 0x127c2508349018a))) (q (q (w 0x1ffc36484a30ffa 0x13a409180bf0092 0x335c6718a05184a 0x3141dd88e50b4e) (w 0x1ffc3f684a30ffa 0x31602486c9017e 0x335460a8af91055 0x34342ff834b06aa)) (q (w 0x127c25083490ffe 0x143c06286c9017e 0x48e0248ce319ae 0x48c4418aab0e2d) (w 0x1243fe848f0bea 0x46c05f86c90946 0x2b0438b41df818a 0x48c0ef888308fe)))) (q (q (q (w 0x16b408d848f0bea 0x338c29d8839018a 0x128c02487fd184a 0x20aa091c0bf0d92) (w 0x1f1c0fe809911d6 0x162438b85870622 0xe3c03b85df1106 0xf041e3847b08fe)) (q (w 0x13c4671853b0246 0x123c2fd85f5184a 0x1fb425187fd1a1a 0x46c36487ff017e) (w 0x12406285ad19ae 0x338c0738a2e8237 0x335c08d89370696 0x12842ff88390b5a))) (q (q (w 0x1ffc05f87ed0946 0x169406286c90092 0x116c3ea4049818a 0x6dc0de8948817f) (w 0x2e41178074818b 0x85455840e7816a 0x48e07a89008237 0x3aa0dec3a5128d)) (q (w 0x77e09781350536 0x18120fbc3a50a61 0x181c3c042758092 0x154c3ba43838c1a) (w 0xb3434743bb916a 0x181c304877e87c3 0x10a603f867a87fb 0x11d66708b970d15))))) (q (q (q (q (w 0x134a264c0491621 0xeec39f44cb8092 0xfb427243bb916a 0x13760248c3089a7) (w 0x1e8227bc25b1199 0xe0c3c3450d833a 0x2f5c5ea86de8707 0x135602484d48a37)) (q (w 0x19ec34b8cf10a35 0x148e68a875c8a37 0x1ad4261c2e50985 0x149e0ca8bd5100a) (w 0x5d224ec3ed0939 0x18343a041758092 0x18343ba453b8e8a 0x1314355459f8ef2))) (q (q (w 0x134e0d284d2898b 0x17063b8860d0ed9 0x170e30683d50cf1 0x11d22e2c0f102e9) (w 0x17d60be85df9876 0x1fd22fdc1991875 0xff41c145ff88be 0x1a8c0bf86868707)) (q (w 0x19c40e7866687fb 0x9f410589648c07 0x181e31984fc8c0b 0x18161888605061d) (w 0x5da31ac1db1531 0x1b411041778092 0x5140db464180ce 0x5140d9830c8d93)))) (q (q (q (w 0x181e31986070f8e 0x1d8a319c1490d91 0x4e40bb45238a46 0x1c5e17288ca8d93) (w 0x1d8a3dbc2150365 0x27723e6ccad13da 0x47c0b147cf8092 0x1ffe04581768ffb)) (q (w 0x222a3e9c0490fa5 0x25cc333482b9276 0x9f413089649067 0x20de10b830d165e) (w 0x5e241cc8bf0e89 0x12421641798092 0x135e02484d6885b 0x5ea0b9c04902e5))) (q (q (w 0x124218417b8092 0x10ce02484328863 0xeda217c049085d 0x1241dc43b78092) (w 0xed602483b48773 0x2f8a431c049113d 0x1244bb48678092 0x1e2e024878a90e3)) (q (w 0x13a43bc04917b1 0x124648404f8092 0x8602480209107 0x2a8a44fc04917bd) (w 0x1245f048a38092 0x9660248258916b 0x2f72417c049105d 0x12462d48bf8092))))))) (q (q (q (q (q (q (w 0x235602489b6918b 0x2a0a470c0491311 0x1240ac48eb8092 0x1e9e02487a682b3) (w 0xb3a477c04919ed 0x12440742cf8092 0x242e0248c2e901f 0x284a48ec0491335)) (q (w 0x124423493b8092 0x3be02480ee908f 0x942024c0490dc5 0x9fc15d81b50056) (w 0x2526308877c8dc7 0x5da4b6c5f712b1 0x2f0437d4977827e 0x26261a5843092fb))) (q (q (w 0x10ba4cdc1cf134d 0xe141da49af87f2 0x26e61c283b6936f 0x1a6c38e49db8906) (w 0x7824eec68d0d52 0xd3421849ed805a 0xb9c1708b269427 0x287e03e81789433)) (q (w 0x1b7a51ac07d0cd9 0xb9c1708c7b0c12 0xcbc1708a8e8dbf 0x296e0e28a8e9477) (w 0x28ec1058a19065d 0xb8410586c69507 0x28ee1978b8d1476 0x217a54cc5a51505)))) (q (q (q (w 0x7f442fc5f30be2 0x5f41368a410622 0x13a44ce87110f0a 0x1dcc3c2817d0bee) (w 0x1dec10b85da953f 0x68c34b8757153e 0x165c4e38a8e953f 0x98412e8a9f12a2)) (q (w 0x169c4728a990b4a 0x2a7e52083109533 0x7f4136830910bd 0x85c3ba84e9133a) (w 0x1a443a8876d153e 0x2a64304877d0e16 0x68c0be85f70b4e 0x126426a485f8b4a))) (q (q (w 0x238433b499d8d5e 0x2a7e0c281789533 0x24ac2704aa380fe 0x2b9625284e0956f) (w 0x5e257cc13902e9 0x12943574afb80ee 0x2e5e2da870c9623 0xf1442d838f0c8d)) (q (w 0xee604583b89783 0x1d0a4efc9df0ef9 0x30c31f43c38786 0x155413a463f8826) (w 0x339c1348b1c97b3 0x47408f80e30166 0x2f6e16f8b1c823b 0x1e441338269026e))))) (q (q (q (q (w 0x47405a80b302d6 0x2c7416f851097bb 0x2f7e357806d04d2 0xcb45edc2e517b5) (w 0x2f740368bdf17c3 0x52c323802b004a 0x1abc33b8693019e 0x1b45ed8ab2804b)) (q (w 0x4740b14bdd8d5e 0x58a08ec6af17ba 0x29c1348b1d01c6 0x1ff46734bdd97c2) (w 0x9408e8bdd00da 0x60c34986770d5e 0x960be81870312 0x38c08ec9931639))) (q (q (w 0x10c5ea8b1c8ffb 0x2f6c3fe8bdb025a 0x4bc3c880ba8087 0x10e67880428ffb) (w 0x1aba4c9cc511639 0x6240c186770086 0x1a4a012c02502fa 0x58a012c025030e)) (q (w 0x183413a4043814e 0x13640af80b497bb 0x2f7e057816a82bf 0x57e500838102bd) (w 0x2f8e194808b02f5 0xb1c3a18c3b0dea 0x57c0be80250ebe 0x943af8c6d0272)))) (q (q (q (w 0x108c683415f82fa 0x5f463684e307d6 0x57c25280250ebe 0x1a4c48d875301e6) (w 0x1d7c504817d18da 0x4e40bd415f804a 0x9a458e829b0086 0x1a4c3a980f30666)) (q (w 0x21740af807717a2 0x246c3be860d01de 0x5f4636891f0f06 0x10e012875f1412) (w 0xcc20afcb911971 0x19da021c17d0086 0x10e3498043030a 0x2bba211c5ab01dd))) (q (q (w 0x24ac27140438086 0x19dc0c086ae95df 0x2f6c0be8267169e 0x4ac012875f12de) (w 0x33ec0be83330086 0x19dc0c08b1097a3 0x2f44270833304ce 0x1d7c0be8cfb17b6)) (q (w 0x1e12012c043004a 0x9d2021c7230992 0x2f463a18b118aa6 0x1d4a604c9d304ed) (w 0x11ac22d869312b2 0x2c4c3af4c158bfa 0xe343be8743182a 0x2dbc5c88139191a)))))) (q (q (q (q (q (w 0xd14220802511da 0x1d0a60ac41702be 0x94646838d13be 0x10324efc5f10882) (w 0x277c5c8814d154e 0x1d0a4efc75f182a 0x3cc21741ad835a 0x30241fc896f0d26)) (q (w 0x277c3a9844102be 0x4e41fc8b6e954f 0x1a4c0798a3d085e 0x138c0cd81970cee) (w 0x11043a989df154e 0x277e60a87ab0bfa 0x246c553c3a10bdd 0x1dc1e381ac9813))) (q (q (w 0x17f4220802502f2 0xdcc604875f0f56 0x22720d6c3a10692 0x10ac0d68c1981e2) (w 0xe8422e8693182a 0x57a0d6c9df0bde 0x2a744ef81ad086e 0x26041a4415f982a)) (q (w 0x6b640384830802 0xf2c1e884df0ebd 0xde41b989369303 0xca42aa8a4493bf) (w 0x2a7623b89d4948b 0x1bc260ac4491625 0x159c4e946f18ace 0x26de4db8482984b)))) (q (q (q (w 0x2956005800714a9 0x2a3a614c5f711c1 0x9440104c2f9692 0x88403185e09863) (w 0x161c4738b788bc3 0x29de2518a7691cf 0x2de625c819b09c1 0x26e2628c0f31851)) (q (w 0x3f46144c5b80fe 0x31a6075812e9853 0x5da10fc5e1043d 0x11fc29b45e180fa) (w 0x325630487469923 0xcca12fc20d04bd 0x5f43144c9b833a 0x1a940a688808c53))) (q (q (w 0xcc416f868902fe 0xcca314c17d0c52 0x2b1431486c704d2 0x6243a4462982fa) (w 0x224a656c6290cda 0x30e427183a7131e 0x554656817d12de 0xe9e656817d15ca)) (q (w 0x19b41d381810d49 0x61434443a78c52 0xe9e314866d074e 0x31fc547823116c1) (w 0x1d543ab82e10d8e 0x7cc00f860d0c12 0x263e03b81768c53 0x132a61cc139074e))))) (q (q (q (q (w 0xde46344cad891e 0xf7c26a4c69868a 0x5d409c860499ab 0x82c12e8b2e99af) (w 0x338e09c87ce99c3 0x1d5c2e7860904e9 0x33563088cd499db 0x92a679c89f0ead)) (q (w 0x78a4f6c24d13da 0x2be4187402d805a 0x4ee09d87ce83c7 0xac413686ed0479) (w 0x4ec10181b904ae 0x1b143a582c50592 0x1a940e785550e56 0xcc40cf86890332))) (q (q (w 0xcc40cf8b87055e 0x73c5af801f146a 0x31e209dc6e90e02 0x2ee41988749033e) (w 0x4ec4a0813b0e02 0x15545af8701039e 0x173413a413b8dd2 0x95e5d882748373)) (q (w 0x96c1978cb31939 0x15545af866d146a 0x1d3400f85ad0dd2 0x2e6439c413b8276) (w 0xa640bc8ca30116 0x1b1c57c83a7061e 0x9a413380b10152 0xb1619883a7065e)))) (q (q (q (w 0x113c04385991899 0x5d426a82c986da 0x1d5c24c891d02f2 0x2e1c30886a5058a) (w 0x67c3a481990d12 0x7c09d8bb90662 0xe9c39586c50e96 0x2b5209dc6e916be)) (q (w 0x1ebc1e283c7070e 0xd241a98936858b 0x113e06c828886db 0x1fd424ec4710939) (w 0xd7c3f046c78342 0x20540cf8ac48ddb 0x2d7c1d381788fc3 0x30ba4a0c6e9146a))) (q (q (w 0x28d449f48bb9176 0x25d42aa87e10cda 0x1c042d6874d039e 0x4ec16186e916be) (w 0x2aa437647e1803e 0x87c1c688c90b72 0x1dc045873909de 0x21740bc86e9003e)) (q (w 0x1f846178b5f074e 0x87e5c3801f0276 0x5d426a82c90995 0x1a943a4861102f2) (w 0x17bc67881a5091e 0x31fc62089c70666 0x250410f82e705c2 0x1b143a58689170e)))))))) (q (q (q (q (q (q (q (w 0x1ba45af83a70e56 0x7c09d87e1185e 0xb7c45d8814843f 0x4ec3f0821f05d2) (w 0x2d84617421f803e 0x2e1a164c2290462 0xabc199866d033e 0x1c0411e825304b6)) (q (w 0xb0c374855516be 0xb7c63844ef8276 0x1d342d682568d8b 0x1824374855516be) (w 0x1c040e7821f0eae 0x95e277821f8dd2 0xb0c5af88690e01 0x7f410f801f0276))) (q (q (w 0xe2c40e413b84ae 0x2394299421f8a86 0x13be2a7827484af 0x225a374c74f1926) (w 0x174c27746ed83b6 0x18a419847398e9e 0x1d243aa8a3b10be 0x7c09d86110c1a)) (q (w 0x1d2e19387008c53 0x159c31483270e71 0x292c44247398e02 0x1f861988333100a) (w 0xbc612e82f10a8d 0xb0c40a820b10d1 0xbc63ab82f1065e 0xbc413082e5065d)))) (q (q (q (w 0x27c3ab87e1034e 0x55426683a70dae 0x67c161897485e3 0x1c041328c3b065e) (w 0x1d5236bc74b0276 0x9842b8832f0322 0x31dc3448b8719ae 0x1b5c33682f10d4a)) (q (w 0x16b43a68701074e 0x1d2c00f813b0ea6 0x20c415841918e72 0x68c5c381750272) (w 0x1c043a581910e92 0x33ca0c8c01f074e 0x1d3c3a581910fc2 0x20da0c8c01f0276))) (q (q (w 0x7c09d819119c2 0x139c448856e85e3 0x229c186826d09f6 0x229c4618ce1042e) (w 0x85c3a98ce11762 0x7c09d819105e2 0x1ecc0ed8c548adf 0x30e410b8aa511f2)) (q (w 0x3242336caa5064e 0x15bc484866d1186 0xbc4552830d151e 0x4ec3808191042e) (w 0xc9c0bb4191803e 0x1ecc03b8aa50272 0x7c09d8701074e 0x30e2178c1910392))))) (q (q (q (q (w 0xcba2b7c701064e 0x143c4e38261137a 0x1d542c485930c1a 0x16b43a685a516d2) (w 0x7c186820b05e2 0x1d3c2a78ced0276 0x19b6380832705e2 0x35413e8b210491)) (q (w 0x7c09d866d0612 0x6462b781910392 0x644124c6290dd1 0x6461788701064e) (w 0xb0c36288fb0d11 0x1c043028261065e 0xc44105830f04da 0x7e00f813b0322))) (q (q (w 0xa641cd8571138d 0x92209dc20b16d2 0x7e178874b003e 0x2cca0c8c1c50549) (w 0x32b42f641cd839a 0x7e00f87508493 0x9d2152c2cd16a9 0x3ec2cc42f18ab6)) (q (w 0x15be03f817702f2 0x1ed2314c5cf05e1 0x68c5c3466d8abe 0x73c528832e8d13) (w 0x1b5e4aa81788d8b 0x1ba63338ca90d3d 0x1c060be81a5033a 0x1ce619189f90df5)))) (q (q (q (w 0x1d2e22184450c89 0x1d3620484070511 0xccc19881f318fd 0x1ed6305891c8eab) (w 0x142a3f0c17d02ed 0x204a40ec5ad09ea 0x15921ecc3d907ba 0x30ec37943dd86e6)) (q (w 0x159603f808b0cea 0xf1c27183dd09c9 0x1dc2b28741078a 0x1596251838287bb) (w 0x16ac42f869b0e41 0x1ab41a887510aca 0x24ac0d18691033a 0xe1c54a83488acb))) (q (q (w 0x10e43a848378272 0x137c1b9883712da 0x1d041e283c70aca 0x1a4403e807f0de6) (w 0x5f40d281a30cea 0xdce03b83cb07ba 0x128c495846f0705 0x2a8a1eec4e309ca)) (q (w 0xf722b2c5f701e6 0x2fa1eec75d0796 0xdcc3f040bf88be 0x13b418743738bee) (w 0x1bce25185ed090e 0xe0c1b981391632 0xdce3ae83dd033a 0xf7624183f5090d)))))) (q (q (q (q (q (w 0x29d447c81510c95 0x85457f43f583b2 0xaf418943f587ea 0xfd40ec8a74857b) (w 0x2cec28943f583b2 0x1f862fb84228a27 0xcba41bcb350581 0x9e413f8b21056e)) (q (w 0x20de1fa8837056f 0x23bc434c5070735 0x20dc10b820b0cae 0xadc2da82c10b56) (w 0xade1fa85b10fc2 0xb5616a82d718f5 0xad416a820b0619 0x16437142b5856e))) (q (q (w 0xc3418882bb04a2 0x3fc08542bb856e 0x854015864b0b6e 0x1eb464740ff856e) (w 0x31442cd84a30e82 0x209c1c1867516d2 0x2c3c077826502fa 0x40c01986910662)) (q (w 0xc3c3a880cf0c96 0x85410585b7057e 0x3fc10b82b7056a 0xaec07f824f0576) (w 0x764289864a81ff 0xaec15a821501fe 0x944eb40ff8b56 0x15f44a241038e1a)))) (q (q (q (w 0x7662bc830e8217 0x18a215ac5a5104d 0xade3ad86eb16b2 0x1d6c15dc54f0eb9) (w 0x2ccc4e78762857f 0xa8c2d5826d11b6 0x159c0e28a8f061a 0xfd6413888285ab)) (q (w 0x8c411482d50e32 0x19b43ac4513857e 0x144c2dd85a711b6 0x1d6c16a8719040a) (w 0xb56114823104a6 0xb543af82b504e9 0x108c5ac42d5857e 0xafc13a45138bee))) (q (q (w 0x13a43ac42bf8a26 0xad4413875f0b4e 0x1bac3ad82d5057e 0x15e42f542bf8a26) (w 0x1c643af8763061a 0xb562eb85d30b9e 0x8a416a825d057d 0x1d7215fc75b0462)) (q (w 0xb562f58763118a 0x8b44f682830dd5 0x13a446782d50a72 0x169c46d875904e6) (w 0xfd40e085bb0b56 0x1d6c15d875b057e 0x8b42f587cc8507 0x71419788dd0b92))))) (q (q (q (q (w 0x144c45142bb8b56 0xb521fac20b05ab 0x1d6415d83f513da 0xaee0e085ab0b4e) (w 0x209c16ac51304e9 0xafc14187190576 0xfd63ad87590aae 0x92c4f68b2d0579)) (q (w 0xa0c38c81c107ea 0x16d454742bd857e 0x1c642b381c5057a 0x2a4c0ba42bd8506) (w 0x16d415b43f581fa 0xade2b38b330ec6 0x1d6427485230a49 0x82c5998853056e))) (q (q (w 0x209c15e81fd045a 0x159c14187190576 0xa0e15f875b038a 0x1c6215bc55705a9) (w 0xadc4f6820b09ba 0x16c415a82bf0382 0x1d7c2d687590aae 0xfd2141c75b0506)) (q (w 0x17ac11683110272 0x1e6451988f30e06 0x16bc3b087490eba 0x1d8c2d885a50b5a) (w 0x174c2e787190ebe 0xa0c2f885fd0bae 0x142a141c75b057e 0x14b45f242b786b2)))) (q (q (q (w 0x17bc1868483139a 0x292c65942bb8946 0x14ac18642bd8666 0x15d42c084f10bd6) (w 0x2e6464642bf8b5a 0xd6603e84f685ab 0x32e21fac4470995 0x16cc3a944f78946)) (q (w 0x148e2ad84dc8a27 0x144a292c5a70f05 0x86429b453981fa 0x3f421943918722) (w 0x15f6304877c8aeb 0x13ba039c38d00e5 0x1c8c1918777191a 0xf2c2a983b689df))) (q (q (w 0x1e0a2c0c4df0efa 0x1a4c2c0846f1446 0x10240d183490ea6 0x121c3ed83f9080a) (w 0x128c52e838500fe 0x53c15987228b03 0x29741c585810272 0x16063a184a3004a)) (q (w 0x122439181390565 0x1604323839314be 0x19dc3a184a3004a 0x19dc01289728567) (w 0x100448d834909a6 0x1c322c0c1390e86 0x18a62fb83270846 0x18a42c08c5b0911))))))) (q (q (q (q (q (w 0x1df41e586770aa6 0x246c1a484df09a6 0x160620084a30e86 0x1b8e25189d50bdd) (w 0x3bc3a4c7cf0e19 0x67409c860d0d5e 0x1a4c68c84890efa 0x118c5398c090f06)) (q (w 0x1b8e25186e308c2 0x1b8c25185810905 0x226c50b82ba8f33 0xe541598bed113a) (w 0x67421580610902 0x13840d281a30d26 0x1e6425186e31236 0xacc2c084868567))) (q (q (w 0x1a4a159c4a30dc6 0x16063af82bb8346 0x240a7898d16a1 0x7cc14e8b1c8dc7) (w 0x33023ccc3330662 0x16a409a812f0536 0x30623d6c1050082 0x944ab48378856)) (q (w 0xd243d68693106e 0x57c09c85430802 0x20de2238b128f5b 0x12bc52e82b90905) (w 0x2216020813290a7 0xa7444285c50d25 0x16a444e85ed0b42 0x14c43d6815b087a)))) (q (q (q (w 0x942fe88c3035a 0x191c244813902be 0x214c200842b14ba 0x16cc64684af0906) (w 0x2c6c126415b90a6 0x1dc03f808b0dea 0x14b43be8981076e 0x12bc0af85f90bde)) (q (w 0x32341c68743070a 0x27bc26b415b82b6 0x17161a689b682bf 0x1c823d6c19b13e5) (w 0xf2c3d688df07a2 0x1fec1ea872090a7 0x268a1eac34910a6 0xd1c1c58a8909e6))) (q (q (w 0xf540e387148ff7 0x12bc64687fb0692 0x1fec0e3834887ab 0x22841f741c7895e) (w 0x8465a89da87df 0x1c542fc85fd146e 0x1dc0458c3090a7 0x14b442981ed076e)) (q (w 0x51c4768835070a 0x17bc253841b0b36 0xf540e387150bda 0x17f454087fb0692) (w 0x17542578c8d0bf2 0x33409941c782b6 0xbac2d4840d01a6 0xd141a1804714f6))))) (q (q (w 0xd145ea85a085d7 0xe343c943b7838e 0x3bc15286fa87ab 0x56c2ea85f119a2) (w 0xedc57b867f0b12 0xede0ce8942854b 0x12bc0e382a511be 0xede25783b6854b)) (w 0x1e8c1a685a70e39 0x237c57b85a91a26 0x17540e382a5076e 0x41b82b6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,1188999232510689289),(11,18943730260033700543557558457627852834),(15,14362787926),(16,11677450286),(18,16241279009),(22,1035927981531652239),(23,12214837311),(28,123159329751184),(33,9298248986521670393966),(36,7453178230496528367648),(39,12470512452569527910470),(42,66498447125093785481150608),(52,6383294111765882896523),(57,129207784562827),(60,129206173704365),(70,1058442681200550027),(95,1139539913442271447),(96,282270278373146871828672757766),(98,1135036308512653446),(99,534854176828936409132123234440),(107,102816284008587),(110,3732411540056366993715972156923930),(115,515044717463179285298995609736),(119,16644497536),(127,102816619552880),(129,1089971173032910862),(133,139102583742621),(134,117659959230615),(135,436896998114123801),(141,69520134529876093897367686),(142,73146801299246691850002546),(145,4243142982560129671193),(157,76473487368702099878961323),(172,100613904670767),(173,76473487152512822338871410),(175,41210976767118297758225683717888278560),(184,1013428127820030159),(185,17593931055118),(186,34087008157718),(187,34087008157710),(188,34087008124942),(189,34086605471758),(200,139104932937909),(208,123709823328401),(213,614087780690106756606738104456),(214,9335110971468709183688),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,576529479498580030),(221,92918531571846),(222,9335174031209676808397),(223,99515601338502),(227,76473487215579161315852411),(230,1139547061408858297),(232,10847144907794660253702),(233,1053965470590263392),(236,134706483388570),(238,1035927981531660455),(239,534854175943384603354314457224),(240,1035927981128999046),(241,842270991014166550),(243,16711393433),(248,128104850071694),(251,1058470171273437386),(255,1139534411521564826),(257,14942159963120948363279),(260,10994736881380184383498),(270,73450951463264431780536494),(271,1139539912099848367),(272,1053937981860438154),(273,9150593984536695742522),(275,139104530170069),(284,139103321718937),(292,9335151449981365977120),(299,136905037275306),(300,70376127029307),(303,1058442131310518414),(312,16980385945),(314,70376932360254),(315,138554707361915),(321,128657894252640),(322,837769598330101906),(323,1089973376620331187),(324,1089971177462849682),(338,626472622319213095600411197563),(340,16711590048),(341,14351864159359312551942),(345,9335142496116344995954),(346,16309289089),(347,8560329705973458714759),(348,9335142493367498858642),(349,1089994815687245848),(350,1139513522209947792),(351,139104530227387),(354,1040448076047851662),(355,123709823770769),(356,76473745411448850015985837),(359,7896044218850487435296),(360,8929215034653381017714),(362,8929160994209852932219),(364,1117015867252408409),(365,963853890657984601),(366,139104932954293),(373,9187568535829147361433),(376,576527829693874223),(378,1121520016233693344),(381,8633913992243559088167),(383,270248416591036442),(384,481918149437308975),(385,4169428079254035374094),(386,123709018054801),(387,549471593488007194),(394,1121520017038999712),(397,9150404784419448447030),(398,1135040161366761595),(399,8670811983992216232071),(400,1139534415615631505),(416,14794739153262386675778),(423,1058460275534569670),(428,508963386433069073),(438,8671010162719604728012),(439,1053944579802652841),(441,1116963633604853841),(449,16913465473),(452,119309226336310),(456,1058470171138973835),(461,9335169527061232910508),(465,1058459725308936346),(467,14362001441),(473,123155772473377),(474,495439944778072134),(475,139103322054813),(476,495439944778039343),(477,15705161839),(478,16712089827),(481,73147686842055714153578574),(487,544988886527975456),(490,129206509445262),(492,117269494288329120636485649),(493,9150269686874108518416),(494,990907379225952402),(496,8633760840166997958711),(497,8265082711157211136016),(501,123709286916241),(503,65289853513530961213063325),(505,9335061429120404750480),(506,4722911471757045719072),(510,927827295346475041),(511,1522279351851835410),(524,73148646126795141430788234),(525,5132056293489997436222553812066383),(529,1499264),(532,1134986279256711183),(534,48384350765126),(535,48384350765078),(536,48384350666774),(537,47834259308566),(551,1089987120515678387),(552,116006597615641),(554,74962034856206089942163545),(556,837748703783444496),(558,119311441690777),(564,129205167063215),(566,1139547610023592096),(570,123155504037921),(572,9150593986187239162008),(584,123315045737123898500644930),(585,123314123386407213708361757),(587,8006706644150860906510),(589,9335169523209788121261),(590,123708548259985),(596,7859033637662647066764),(608,74958123619489625705545745),(609,96218610139289),(610,8633778846318566268950),(611,47832514355238),(612,68727060938811),(613,576514084792107040),(615,896312544523829383),(616,123709018079389),(617,123709555286161),(618,576514084792041504),(619,576514084523606048),(622,70376932360251),(629,194621209395299),(630,136355885244595),(631,8929278076251399929969),(632,15705358563),(633,1859799),(634,16242262243),(635,1089994819714367611),(636,8117346603139205333137),(638,1094477524124123270),(640,65289705903524282327285908),(643,139103925903541),(646,136904298856605),(648,12349317265),(649,133056410042454),(653,1134993426081841168),(654,1040445326933483655),(657,576527829693849647),(658,133056410091634),(659,124806315090073),(660,1035913683047555097),(663,8670992143371883397274),(668,1089998111067529239),(669,136353267327054),(670,833266548122943608),(671,13556752411),(675,139104597393585),(689,309521584070648515997811310680),(690,581012185988407313),(693,76473708765680672200458397),(695,8295701142369303961101054555430929),(696,16711540905),(698,47834259308599),(702,133049565028466),(704,1089959628160892952),(706,9298253517065238765722),(710,53330005139470),(716,15089733908563463725062),(718,932356185352691847),(719,136355146375274),(734,139104530170037),(735,9335169527061232910513),(736,136354877939814),(737,9150233649832362909775),(738,66498668206768152319230031),(749,1135036313881682090),(750,10335526995),(751,1008902534537084961),(752,279249017567920145),(762,123157047607329),(765,11745337489),(767,1139534415615697111),(769,8486322008206566809616),(770,1094477525533655194),(771,1094477525533565062),(777,14351864157160289263626),(778,8486466158039661658246),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,562982942729912346),(784,2203913),(785,8117346603139205382289),(786,9297843626821280489496),(787,297135834677144667480610062360),(788,16241279039),(789,120960171851915),(793,1022419930287661190),(794,1040428282691068039),(797,123706870669465),(798,1035908187906162790),(799,16617236416925606785221221818539524102),(800,8633859946850014077069),(801,1121529362887901386),(802,15052993570294320398402),(803,1089951383434608754),(804,3187027),(805,80273610948720),(806,130305953980587),(807,702641815480746012),(808,1116972981198831736),(810,1053922586415644778),(811,15705358447),(812,130307833077937),(813,47832447057946),(814,508960089509019662),(817,1090000867430719627),(818,1116994970424639603),(821,113259361722383),(822,3800308532600855978026),(830,126456320352314),(836,1013427576117665815),(845,47832715468825),(858,124806650757288),(859,123709823778973),(861,819735405792378934),(863,837749804301860922),(865,927821796849270862),(866,6493717818795933188143),(867,139103321661585),(868,85216312164366),(869,436892598725197841),(871,48384350666807),(873,463919145969926223),(875,55012544907955713199046678),(877,1121520016837714127),(879,1135044007711572097),(881,128656686407827),(883,139102986584269),(884,450657327719861502288828219424),(886,1040445325121503367),(887,126458870489184),(888,1121520016837656691),(889,1139547060267606170),(891,102262836715632),(892,139103926231197),(896,68008792693288696231190582),(907,96768365928601),(924,100066296062006),(932,8929043849481713565721),(933,123314123386405015691821122),(934,968389930576674995),(938,12080996512),(964,8264925050529462878257),(965,508950743660183622),(966,508960089509019718),(967,15436726383),(968,14832836817),(969,113813011112078),(970,15436464239),(971,4058562945784431853585),(972,1103514961156767858),(973,783720353071489158),(974,1058459725644046478),(975,1058459725644292241),(976,1121520016233332893),(977,53332152991769),(978,1035907085977903119),(979,576527830096863294),(980,129207381934287),(981,119311240405195),(982,1013427028106649745),(983,116562259992721),(984,1139528917117911182),(985,1058448728514674830),(986,563003285641101341),(987,842269349062525062),(988,1089994819244777677),(989,8634085150470546735193),(990,4722911482202741727288),(991,833236307928842328),(992,8929043849485605928986),(993,9150404781668655431706),(994,136354877866095),(995,1094477525801844870),(996,1013423728900579470),(997,4464621033075656671270),(998,16913268865),(999,30238516133913),(1000,1062978716488294539),(1001,279253415614423054),(1002,1139539913442230472),(1003,139104596893867),(1004,914316493377355804),(1005,123709823385754),(1006,788221204657979531),(1007,1013424278857842841),(1008,1499199),(1009,118211057508499),(1010,86322065752122),(1011,1134987379708313724),(1012,1008886590141939808),(1013,842273747646120104),(1014,123709890896079),(1015,1139534415280070816),(1016,1040449725382910157),(1017,139103322103961),(1018,139103322218696),(1019,138554371612832),(1020,139102986281120),(1021,1139543762404081869),(1022,4482848325663525781442146834940040),(1023,355818458577109018),(1024,9335065930524431892640),(1025,626472622208433566263493066932),(1026,11745468576),(1027,16980353224),(1028,9150593984536427307062),(1029,9187451414198067822728),(1030,1008905283315695662),(1031,69521130672060028032958496),(1032,4612231017210392829981),(1033,14315123807345938333762),(1034,102816753746073),(1035,102816686686381),(1036,67706745750898610778406958),(1037,1058448728581857446),(1038,1053969871657287846),(1039,936862533691826311),(1040,139103322128538),(1041,1139547057717362845),(1042,138555109933185),(1043,16644833409),(1044,138548666703896),(1045,9150404811360369311888),(1046,932345188155047969),(1047,12483674158),(1048,12550619187),(1049,55011437810577314846867482),(1050,8929061900173704495227),(1051,4464621025927757422624),(1052,9298276038911934242894),(1053,118211057238167),(1054,47832514355250),(1055,1103514963975757970),(1056,7563885732483294199948),(1057,8375664084311025746090),(1058,495422350444249102),(1059,14361845782),(1060,1035930179346415643),(1061,102816619602090),(1062,15704899695),(1063,102816082509963),(1064,1089997566144110694),(1066,138554371612844),(1067,133605428011155),(1068,98967925956720),(1069,1040445877024571527),(1070,1116994424628682904),(1071,616562149537521436536150958209),(1072,4722911482202070384665),(1073,508960090112655377),(1074,9297978736457355100186),(1075,563016481593212990),(1076,9335169527061232951468),(1077,972895731307823254),(1078,1035929631336022183),(1079,7933045819780329840790),(1080,32437740740630),(1081,118211661627592),(1082,391856601981902880),(1083,563017031751680062),(1084,968387732895285383),(1085,9298167937122211668057),(1086,113812742193233),(1087,7651246166),(1088,102816753819802),(1089,70376462598203),(1090,65289410679054060817121415),(1091,96218677321870),(1092,73148314112429463764107424),(1093,1116992775226917016),(1094,30790016974870),(1095,8486322025257252348046),(1097,12349317273),(1098,455612715245090992391564951686),(1099,932341341542989959),(1100,16711041110),(1101,8053997654),(1102,7651115062),(1103,68727060914238),(1105,576523981403512894),(1106,819743103312715800),(1107,1135036313881641130),(1108,4612235524110098776114),(1109,78620920307744),(1110,4464503913093844484121),(1111,53199193063047703353057306),(1112,8633913992245169733770),(1113,806178421918326806),(1114,544988887132012576),(1115,517972787932512298),(1116,16912924735),(1117,626472622208284932630570762413),(1118,33249260347934903093248014),(1119,32439284244505),(1120,113257751429198),(1121,16242229475),(1123,129207784136843),(1124,129206509420686),(1125,101166882201753),(1126,463901001410535438),(1128,123709555335328),(1129,139104932692168),(1130,563013182924111934),(1131,133053390217328),(1132,129206710821018),(1134,1121499123767738538),(1135,1089994267609227360),(1136,355818457570394129),(1137,4501523521823851372599),(1138,2040035),(1139,74962403921718345767469234),(1140,67707778930728215499636878),(1141,26901551244726859519369230),(1142,139102315430088),(1144,1090001416717254861),(1146,626472622208496616655927206026),(1147,1013429227600077003),(1148,12550750355),(1149,30790016974873),(1150,4464575989931483717654),(1151,7933045819780329840787),(1152,517946396499173398),(1153,133605092835482),(1154,1040449725315760270),(1155,517946396499173401),(1156,139102986346675),(1157,32437539381270),(1158,120960373448851),(1159,129207717478605),(1160,4722911482203815600184),(1161,121510599164104),(1162,968388282987135177),(1163,134704738697416),(1164,134704738697353),(1165,123709622509772),(1167,136904298930380),(1168,995414828620832910),(1169,810742502202212376),(1170,120958292803731),(1171,14094540954),(1172,1053941280395296874),(1173,15101305032),(1174,3793191914662709949794618148438038),(1175,833200019615399958),(1176,936862535705477262),(1177,8670987639219748421766),(1178,1058442130840731787),(1179,129206576603334),(1180,123709286916303),(1181,7600896313664087523350),(1182,9150598488137598763160),(1185,123709823721632),(1187,1139547611231781084),(1188,133049564938337),(1189,139103993176218),(1190,6309281903255759478798),(1191,4538335941879778246681),(1192,16980541665),(1193,819734300642893839),(1194,819750799357165583),(1196,391847254589390873),(1197,133056142303399),(1198,123709823754385),(1199,15101001885),(1200,3210012724440099692569),(1201,1053963273178300620),(1202,98968060395688),(1203,391845605321973785),(1204,129206509060111),(1205,1053945129088696492),(1207,123709622419609),(1208,134702725243050),(1209,355818457570426897),(1211,279255614637711374),(1212,4464621029226963206169),(1213,85772108693537),(1214,569508639837150428363871354927),(1215,129207717535959),(1217,1139539913509298381),(1218,129207784300683),(1219,1022377595532795942),(1220,109407313256470),(1221,12416393279),(1223,78619242397722),(1224,73148276912643758413807648),(1225,40212879281571180919325734689263722610),(1226,85772108431393),(1227,4464621029226963197977),(1228,138546720432240),(1229,463901001544753174),(1230,599210131844018519090729189408),(1231,126457662529583),(1232,55616491349509745386070151),(1233,1089992070465749194),(1234,100067235586094),(1235,247725470450499606),(1236,544997684231815238),(1237,1008892084880678937),(1238,1058448728716075162),(1239,116004383023126),(1240,48384350765111),(1241,4464391319254533873686),(1242,121509659500722),(1244,914291202865094670),(1245,1139544861915750605),(1247,4722911482202070376473),(1248,15100977305),(1249,76169927252788489052946464),(1250,1053965466496622688),(1251,98967590625448),(1252,8486479672687237652682),(1253,14832697501),(1256,1135007169910759478),(1257,1090000317541171405),(1258,130307229155533),(1259,47832447057934),(1260,391847254589382670),(1262,8486340029209193005143),(1263,129207180583113),(1264,544999334170386520),(1265,9150548930945954291766),(1266,62266321312731442619433038),(1267,4169428084752130891850),(1268,1089971177462759487),(1269,436883250863095830),(1270,8486322025807343861928),(1272,8929215041255417397394),(1274,1058469621786099919),(1275,15637807273),(1276,102816552321087),(1277,53199119357155448965939336),(1278,837769594638655542),(1279,15089733922307694616582),(1280,123709890822301),(1281,1035951623716331725),(1282,9298249013467222294735),(1283,8264961052936457420814),(1284,123708816728209),(1285,12507189738243388162054),(1286,129206508019727),(1287,391847256132943886),(1288,932341891634348177),(1289,463919145969901590),(1290,8929151952371149299727),(1292,1121498023853416620),(1293,355818457369100305),(1294,12550750365),(1295,279249017567887377),(1296,102815075868817),(1297,66526292623385),(1298,1135036313882042570),(1299,16980541597),(1300,1013431426220679325),(1301,990907372581347360),(1302,508960090381475872),(1303,1135036313881927884),(1304,549501283456376894),(1306,963849490866233359),(1307,792729753094414482),(1308,133605428486346),(1310,391847254186729489),(1311,1058470171139072175),(1312,85217990074400),(1313,113261912383542),(1314,62125561430033),(1315,76473708765686172778659984),(1316,1022384193340588082),(1317,1139513522210070688),(1318,111064097464474),(1319,8486430115490425069607),(1321,74054676273597726984421512),(1322,810744151738220686),(1323,16711418009),(1324,139104060334235),(1325,1089973926376087722),(1326,14765605011),(1327,129207381745803),(1328,16980476104),(1329,102815881207961),(1330,544983388365709337),(1331,136355885252787),(1332,549472143847800858),(1333,12550815901),(1334,1089988771796639931),(1335,129205167038618),(1336,14765604947),(1337,9335065932174034919633),(1339,626470808524578758238228037836),(1340,837753101829955608),(1341,136903761952921),(1342,990839752347803680),(1343,136901010129049),(1344,139103993299117),(1345,9187568522633732817071),(1346,128655075172406),(1347,129207180632271),(1348,139103993348301),(1349,139104932823221),(1350,819754099772031030),(1351,1089973926376145066),(1352,7489887057315329925199),(1353,1441825),(1355,73148682988747097684164743),(1356,73145325262432085811134486),(1357,1090000867968205002),(1358,614089896642359503180113969304),(1359,279236922268852238),(1360,1089992070465708237),(1361,355818457100632081),(1362,129205167055002),(1363,139102986543307),(1364,13557522579),(1365,133604220297363),(1366,1040445877025063113),(1367,932356186829086859),(1368,8486322025257252274310),(1369,12349284497),(1370,126456051916854),(1371,123709555277984),(1372,614086269680446730454357508248),(1373,133603213615274),(1374,6715051740377945391136),(1375,92919471218833),(1376,133603213394067),(1377,12148015257),(1378,11611144337),(1379,87971199066247),(1380,139102986313901),(1381,819740897712545817),(1382,7637771781922016583734),(1383,127005807755318),(1384,128658296397871),(1385,101716369547318),(1387,136355885244596),(1388,75263159357832243644145800),(1389,121510599188622),(1390,102816619380883),(1391,139102315413658),(1392,1103514961828012178),(1393,6309335972843526832202),(1394,123709554950301),(1395,98416425255046),(1396,113813010727054),(1397,788210208669253766),(1398,8634085135073625366571),(1399,123709018407072),(1400,129207784562858),(1401,837748699420827695),(1402,9335142502161444135058),(1403,1089973374606598168),(1404,85216312164374),(1405,78619242397718),(1406,495422350444249105),(1408,1089992620221554834),(1409,8486511180284925698087),(1410,8302030247448095752349),(1411,139102986543277),(1412,9335174021313870815392),(1413,9187491979584358441120),(1414,8264961052936457420826),(1415,98967926202510),(1416,576527830096666686),(1417,508960090113040416),(1418,43433863675926),(1419,927843788289327131),(1420,102265051283483),(1421,1089968428347703312),(1422,1089970077414260850),(1423,98967926202503),(1424,810746351097077906),(1425,837768498281513018),(1426,819754099772031039),(1427,810744701695393960),(1428,12483739711),(1429,12215238719),(1430,842269899086971035),(1431,102816149790890),(1432,1139547061408850093),(1433,1139547061408858292),(1435,128658297176175),(1436,4501523526773063172146),(1438,972895730300797075),(1439,1089984372004577358),(1440,55616380669045303061651592),(1441,65289410570967669760229511),(1442,1139539913509134509),(1443,1139539913509036205),(1444,102816753819818),(1445,5792971277609987088524),(1446,463918595744325646),(1447,1013422626838913172),(1448,1053957775351300234),(1449,8634004066435935133834),(1450,544999333096521784),(1451,8929066406522781909138),(1452,1008906383766847551),(1453,927843786075037774),(1454,100067235987519),(1457,7600878270131204579382),(1458,8486321992267675230262),(1459,435806883542358030672054009992),(1460,139104597393580),(1461,9335151482422194176171),(1462,9003105606939358675099),(1463,139102315061402),(1464,128655343706227),(1465,792729753027223687),(1466,117657945169943),(1467,1058470170803527855),(1468,1139534415279661201),(1469,8633913996085943459883),(1470,123157516910655),(1471,12214730815),(1472,136901010202784),(1473,599233708074473546525510582444),(1474,1008905284121591904),(1475,117659959230487),(1476,96768768532615),(1477,129207381500043),(1478,16711549097),(1479,121509659500714),(1480,120960373448861),(1481,136355079987368),(1482,1053944577587634200),(1483,133056410042422),(1484,129206576603278),(1485,1139547059998621724),(1486,842273747780362407),(1487,810742502202146832),(1488,9150404799260976144438),(1489,136355079921832),(1490,1117015863091470423),(1491,1117015867252736089),(1492,100616656650385),(1493,7416487435122425118868),(1494,1035926881885814886),(1495,117112015798416),(1497,8929233021562488823895),(1498,12349464749),(1499,120960708993171),(1500,15101001873),(1501,16711950489),(1502,3800466176732373311510),(1503,842269347921715334),(1504,73148535419309650628165746),(1505,1103511113872875695),(1506,927841585306673206),(1507,819754100107386934),(1508,123705796829338),(1509,8302025744398761451680),(1510,1013428127618662560),(1511,68723436568605),(1512,73147612721771263569043518),(1513,927841582420713487),(1514,12147990681),(1515,11342651537),(1516,576527830096527407),(1517,1089972826193207410),(1518,549505682576883774),(1519,66498631615052520713519249),(1520,8929016859778578849906),(1521,43433863626774),(1522,130307833036971),(1523,15235178663),(1524,1116992774958588056),(1525,1135030261869674529),(1526,102265051635847),(1527,139103322062995),(1528,129206509060238),(1529,1089999768120156262),(1530,1089999766509543502),(1531,13825335343),(1532,133603145498647),(1533,130305752514731),(1534,8486466158036507517062),(1535,9298194954321929101383),(1536,9298086856935688495119),(1537,1116991675178483832),(1538,990907380635639962),(1539,8671005660219421343883),(1541,1062978719844114587),(1542,139103321923765),(1543,12550594707),(1544,8265136729060617158800),(1545,16980541640),(1546,4169401057656271274009),(1547,16980476129),(1549,1013430876934627529),(1550,391845606865502237),(1551,1067455928440643757),(1552,134702188298408),(1553,36573806464468972835561497),(1554,1058469621853167731),(1555,2287662007757119340563),(1556,4759651827619046096913),(1557,1008919572671488015),(1558,43433930907686),(1559,1089973926577488042),(1561,623991300635166644618685767727),(1562,128656685785135),(1563,1013431426757140633),(1565,11745362065),(1566,34155954712645875041427470),(1567,9150688561780017922200),(1568,130304208887976),(1569,8117382631936224346265),(1570,792729753027199111),(1571,614086269459036254273870692496),(1572,8264983604474263158880),(1573,129205167055005),(1575,1053944578862850186),(1577,138554169581680),(1579,102816485163155),(1580,1013423726350442638),(1582,129207381909651),(1583,129206576603271),(1584,8154420235271450837128),(1585,4612235490020338933786),(1586,133603213615258),(1587,129758144340138),(1588,4239521313466557384883049461858440),(1589,1013428677307007121),(1590,1013428674152865937),(1591,810742502202245148),(1593,15100780698),(1594,16980476061),(1597,98967590600816),(1598,123705796829211),(1600,1013429227197423769),(1601,123708951330969),(1602,6826092539524871831700),(1603,1013430876128936089),(1604,837755299107913761),(1605,8633913994994351669371),(1606,133056611958907),(1607,1013430876934668495),(1609,1089999767046414422),(1610,1135020364452995150),(1611,391847256133091366),(1612,139104933011676),(1613,15100936349),(1615,1117021362931589240),(1616,85771571437601),(1617,139104597393589),(1618,11812413585),(1619,138554170097787),(1621,1053968769125146726),(1623,1053944579600900150),(1624,1053944574902657067),(1625,99517682008208),(1626,927843781712404495),(1627,102816418201768),(1628,138554706968699),(1629,569514684613822455750634979375),(1630,1139539913442238671),(1631,6862891436129948917787),(1633,8670987621629105946758),(1634,139104530284725),(1635,1134992876326101017),(1636,6641625096038661234721),(1637,85772108308513),(1638,128655343706224),(1639,9150512885652569923662),(1641,100617462071440),(1642,508960090381090833),(1644,1134992875521319005),(1645,1053939631262097546),(1646,1013424279059169433),(1647,101166882201745),(1648,12550791341),(1649,85215842377753),(1650,101166680899729),(1651,101166680875153),(1652,12550856851),(1653,8670987641971212140682),(1655,698111272717385750),(1656,11611119761),(1658,139103321825440),(1660,9298212957725321977899),(1661,1507361),(1662,12281905238),(1663,6346436650215787995169),(1665,1135024762096869462),(1668,1067450430144184464),(1671,9298249013467222294733),(1672,12282405024),(1673,1089988770051088470),(1675,3800421136337515962385),(1676,139103322112160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129e1a2838d0c85 0x12bc253841b0e29 0x175464681c7054a 0x1714689441b82b6) (w 0xbac2d385a90e3a 0x129c38a83d10836 0x165c41a83b711be 0x71c54085f9054a)) (q (w 0x17546468721095e 0x2b820adca2702b6 0x1eca0acc5eb02b2 0x71e10b824d03da) (w 0x1d52152c5390edd 0x244a175c331052a 0x4c609681310702 0xede23584710fa9))) (q (q (w 0x106e2f88569137d 0x5e2235c0b117bd 0x67c05d44a78bfa 0x15a619481788177) (w 0x1a322e2c79504e9 0x10ba321c759030e 0x1a4a2eec4cb0bba 0xc5233fc6970b9a)) (q (w 0xc565008a090336 0x2c1a429cb090fdd 0xb6c3ae4891896a 0x231641181a69143) (w 0x233e39389770d65 0x236e38e85d10ee5 0x271a477cafb0499 0x5ea479c1ef1102)))) (q (q (q (w 0xc5fe4913864e 0x196423f85ee923b 0xc3c019881f0792 0x328c10a8299037e) (w 0x303c3d98251049e 0x24fe04b86ba903f 0x207e127881f161d 0x25061868b8f1211)) (q (w 0x286428381ef05d9 0x91410b832f1316 0x250429b8b68928b 0x2cbc590829917ce) (w 0x33844a2830d11f2 0x23e449f49459172 0x298244bc89704a2 0x24fe3c983c50cb2))) (q (q (w 0x11fc2f783a117c9 0x2c3c14c830f127e 0x338410b8b69049e 0x159c430889c927f) (w 0x141c341870f0736 0xcbc161898b1432 0x2da42c4893f048e 0x17dc4a28897042e)) (q (w 0xca437088b919c2 0x1bfc19383230df6 0x21862fb8423064e 0x225e1e4839d078d) (w 0x1e244a2c5551089 0x163c2a347898eba 0x31ec3068c0292af 0x2ea46888ac512db))))) (q (q (q (q (w 0x16ac4bac827034a 0x32543a049818846 0x674688856a9317 0x1a540c58966931b) (w 0x19e467e86b10fe6 0x16c44c6860d0e4a 0xb3a4b3c8270706 0x62c1c188270fe6)) (q (w 0x19d435687f30d22 0x16dc2d8898d12ce 0x108c29d88270706 0x28d20c5c5ab1302) (w 0x1e12167c07d07b6 0x209c21143db8afa 0xb024b3c5ab0afb 0xc345ce8247103e))) (q (q (w 0xcbc13087eb1806 0xe0c07f860d19c2 0x1834670853d01de 0x3fc2d580ef0a76) (w 0x307c59940ff8316 0x334c16b896d0b62 0xb06077838312ea 0xcbc2d88a470b7d)) (q (w 0x25d466982c10a7b 0x259c077838301fe 0x29da07fc5ab0316 0xd24251891f1836) (w 0xb062558aa08317 0x3fa2dfc5e10ced 0x102447f47eb875a 0x108e2f88422903f)))) (q (q (q (w 0x296247fc1510c8d 0x23d452d83110a96 0xd5c22e843f1132 0x3c407e8693003e) (w 0xd141a1800301da 0x9425348f58546 0x9dc646823711ea 0xd543d783c6894f)) (q (w 0x22c03e8bf50cee 0x129e1a284a700ee 0xc3247ac9790ef9 0x17b42f78ae117ca) (w 0x296c2a549678686 0xb3447a497997ca 0x2ccc52985ea91eb 0x10422e8105039a))) (q (q (w 0x128c3af88f50d26 0x1444c889b12ce 0x9dc646834312f2 0x23d643f82a3003e) (w 0x17f41d68cef0831 0xf224c0c0050006 0x2fd404c8355136a 0x1d7c07e80251302)) (q (w 0x23d421583450316 0x844bc82dd0512 0x32341a185fd094e 0x17bc151800504ee) (w 0x32341a182a312f2 0x2f045fa418b84ee 0x1d7c1bd80771302 0x128c0ed82b70206)))))) (q (q (q (q (q (w 0x3f40c589670b72 0x129c01088f50856 0x9dc27a85fd0546 0x62e0028025191a) (w 0x62e0c584230e19 0x32344bc827714c2 0x2a84520841885bb 0x14001802505ba)) (q (w 0x1c3413b818b100e 0x25e42f744a79926 0x1ebc1ae893091eb 0x22c03e8bf50cee) (w 0xb740bb834700ee 0x17f401084a7004a 0x2a9c1a442dd8272 0xb7456f84890802))) (q (q (w 0x129c13b818b100e 0x14570830e85bb 0x201c24483a10bd2 0xe8664682770316) (w 0x17a604c835d112d 0xcbc322856f1635 0x22d414e8453089a 0xf442d487830b42)) (q (w 0x2fd42f682b30ebe 0xe840a686af0bd2 0x32342fe8347072e 0x1df43b487330daa) (w 0x9dc0c58807004a 0x23d416e84a70e1a 0x9dc0c58807191a 0xaca16ec7eb0567)))) (q (q (q (w 0x23c42f742b38b6e 0x9dc0c588070566 0x258c20082b88567 0x62c40380050692) (w 0x62e15982dd04ee 0x23fa159cce90c8d 0x172445d42dd829e 0x336c13d832f0fae)) (q (w 0x8dc32382b30442 0xb7413b830f0622 0x1d7a159cc8d0316 0x2da425185e702b2) (w 0x24031820f0912 0x17c4188830f0566 0x32340c582dd04ee 0xc4409d830e80c7))) (q (q (w 0xb7403180210277 0x323413b85fd0316 0xd142ca8c1280c7 0xd142008ade82b3) (w 0x83e23d843e8317 0x34642108a731111 0xd5c43742b389c2 0x3c407e868f003e)) (q (w 0x11f40ba870901da 0x25e457a4397900e 0x113c24343a1861e 0x15c41cd4421861e) (w 0x310421081510442 0x10862f78a8f045a 0x17a4339897317e9 0x9940be865511e2))))) (q (q (q (q (w 0x4e40a7815112f2 0xc3c4b5832f0662 0x10840e28299053a 0x9dc2fe85ef0bda) (w 0x323403185d30846 0x195425583968843 0x17f4211814f02a2 0x1aac64681830272)) (q (w 0x1084251875b095e 0xe5e03185d304ee 0xe5c187827b0741 0x10842558c8d0846) (w 0x336c36243a184ee 0x169c09d8bf30042 0xa2400489791666 0x1c242fe830f04da))) (q (q (w 0x2a3c13b84210956 0x18c2e983a10846 0x2d52031c397191a 0x175c339413b888e) (w 0x16c403142778cd2 0xfe44d8801e872f 0x18c3d588011472 0x128c2708441195e)) (q (w 0x116c47343a1994e 0x329c03185910806 0x128c27083970742 0x6f448f43a1994e) (w 0x18c25184e10742 0x169403141bd994e 0x10860c482768743 0xcb2211c5ed194d)))) (q (q (q (w 0x111c21185890f7e 0x17c432c85af003e 0x327c0e9817d00c6 0xe5c1d08ca70bde) (w 0x1aaa211c17d037a 0x108a226c6a10bae 0x329c0c1844d095e 0x108e0be81bd03a6)) (q (w 0x339c05d812902d5 0x2afc64582670466 0x18c2f785ed0b26 0x11340be8ca7095e) (w 0x2e5205dc4210306 0x74a05dc0bb030e 0x329c21180bb1a32 0x30ec4bd40bb82fa))) (q (q (w 0x8a40a682df12d6 0xccc187830d0eaa 0x2ee05d817d0662 0xee2210c9a50041) (w 0xc9433643b98ac2 0x113619189768847 0x23c2229c5510f95 0x16ac46e43a98752)) (q (w 0x129e194823e88fb 0x22f22b7ca891a1d 0xc9c0ba45d38abe 0x19161948a1e8bd3) (w 0x18fa336c37d18d1 0xd141f7463f8676 0x15ae0ce856a87df 0xe0a00bc55d002d))))))) (q (q (q (q (q (q (w 0x1734454455d8dbe 0x1b7e30687a68d8b 0xfba2e9c3250ba5 0x136453943ef868e) (w 0x1e9e0e288ba89b3 0x7a3dfc65b003d 0x18c32d87cb8b5e 0x1c243f5c0bb072e)) (q (w 0x1c42400c139072e 0xe5c40085cf0fd6 0xb7c00347eb8272 0x2744384480185ca) (w 0x1fac1878ca690df 0x222604580208fd7 0x31120ecc1d90b0d 0x27143b145878132))) (q (q (w 0x1de42e78786912f 0x1fac0de8d189153 0x846118b94837b 0x32ac2fe836f05ca) (w 0x18c2d28c9f0b5a 0x218c562827686df 0xcc466685071916 0x327c223833106de)) (q (w 0x6f40e980630b4a 0x1fac05d8397195e 0xc346628754837b 0x6f63f58063037a) (w 0xc3c2f682bf16d9 0x6ee0a781ba84ef 0x11da1b7c64d0905 0x24e42a584df0686)))) (q (q (q (w 0x161c5088607034e 0xcbc40a81ef06de 0x8b4620896b04c2 0x164c18681bd0bde) (w 0x9dc2bb85910b1e 0x11de03187eb0856 0x141e0ae84a3034d 0x53c3288b551031)) (q (w 0x141c04881a5174a 0xb0c40a81ef049e 0x271c11b8261065e 0x1624186805f12d6) (w 0x18c13b858f0b26 0x1fac1878477037a 0x11de09d87c28123 0xbb416181a30506))) (q (q (w 0x163c04881c1102e 0x4e413b85890b26 0x2ec1cb8063061e 0x327a048c1bd0fd6) (w 0x128c0e983a107ea 0x1fac05d85f1091e 0x29f44d845078122 0xe5c65780bb088e)) (q (w 0x24428383a1193e 0x141c05d8a2a8b23 0x26bc1cb8091195e 0x16440e981a308aa) (w 0x24465780fd0742 0x2462158397037a 0x2ee3858b130e05 0x1d520dec355078d))))) (q (q (q (q (w 0x205a1aacbd5032a 0x2443e543a190ba 0x1382048c063072e 0xe0c0774455833a) (w 0x16462be84a30a0f 0x224418684ed12c5 0xeb44b68c410936 0x17b42be80ef01fe)) (q (w 0x126e28385910bde 0x164c32685b713e1 0x3fc1d6859b1096 0x14f2276c5ef0bda) (w 0x53c276849b05ae 0x16442be85070de6 0xdce2e1837285af 0x1834358813f0e49))) (q (q (w 0x183433a449b9632 0x126c4b984ed8cf2 0x5f407785f701fe 0x15f40d282d7033a) (w 0x2ebc2d8880285af 0x3464688894312ea 0x141c07780ff075a 0x3be16b85910afa)) (q (w 0x12c419985a10a8d 0x183435640ff8ff2 0x183439242d78d62 0x16ac07745078e42) (w 0x1acc30486ac81df 0x1d8c2e887188a7b 0x332c4d5868a8afb 0x3bc2f688b88b23)))) (q (q (q (w 0x1f0e48489648b87 0x27b23e5c1951009 0x3c42f447eb841a 0xabc14680c08ff3) (w 0x23ec34848038562 0x206607788b8902f 0x2d02425c0ef1651 0x22c3a0485d8202)) (q (w 0x1224580848c9123 0x22f65ea83b29177 0x23762988c410a6d 0x2bda473c0fd0e0d) (w 0x110453d843101ea 0x1bec2ea870c91e3 0x23942b788f091eb 0x2cfc1a6856f91ea))) (q (q (w 0x16a400f8063071a 0x23c62d388510b56 0x7c1a6856f00c5 0x169c42885ab0b52) (w 0x27243c889a28adf 0x16a42d38063150e 0x15bc59f45ab91e2 0x2e2c0ad456f8b56)) (q (w 0x56e65c8063095e 0x18c65c84ab0ff5 0x6345618af68957 0x5f401285d50d42) (w 0x24dc59f45ab82b6 0x18c1bd8375145a 0xb8c4a78af686eb 0x123c46b83750b96)))))) (q (q (q (q (q (w 0x15bc2cb85ed1826 0x32e42d585a91a26 0x237c27b8a8a85c7 0x32e2171ccb905c6) (w 0x14ca1bac4ab11a6 0x20d42a285c70fae 0xdd428a85171186 0xdd61718cb900c6)) (q (w 0x21446898a9111b9 0x2cfc2d388e50b52 0x17bc25188df11ae 0x18c17188350a8a) (w 0xef467545159972 0x20d4109820d0a2a 0x137a109c06305c6 0xed446f83cb09ee))) (q (q (w 0xd341c285f913ce 0xed6031838d167e 0x20d42a2821304ad 0xb9c1718cb900c6) (w 0x11e02380c68427 0x18c2f383b50a61 0xed44d140c79972 0x16544288d13018e)) (q (w 0x172c2d388e50b52 0x32e446b83750426 0x27f438840c78ade 0x95e077801e8427) (w 0xb8e34b85d10d09 0xdd633485d10cf5 0xed635085d10d65 0x239a063c5a5018d)))) (q (q (q (w 0x10bc21689b116c6 0x10b60a68bc8877b 0x14560d0849d1255 0xc5228bc0ef1115) (w 0x2a4a2b7c7a107da 0x18c13a45ab84ca 0x1e8624e8aee8b8f 0x245a1f7c3ef07d5)) (q (w 0x1fee25c8b791286 0x2f3448d83e907dd 0x60463743ef9412 0x25bc02387f4906b) (w 0x12c425c81c305ca 0x27542a54047896a 0x1c842a7871e8963 0x21462518ac8896b))) (q (q (w 0x1aaa469cac509d9 0x1bfa46bc6730302 0x20ce0ba80fd1066 0x9aa46ec60d0f05) (w 0x2e8c27248e7834a 0x16d434f48f19726 0x1d52362c6c504e6 0x23fe187831104fa)) (q (w 0x24207cc0f9184d 0x13fa48bc06304fa 0x89a0f5c1eb03ca 0x2d9438442278976) (w 0x24c62478cd48977 0x244648885890bda 0x253e54389df0691 0x8224b1c4f30a6d))))) (q (q (q (q (w 0x1f1c4d642098c62 0x25364a685368c63 0x2fb44b3c9cb0f51 0x25d61a28bf10806) (w 0x22d23d6c3e90f59 0x1f433a48b5888e 0x34c06788d892ef 0xc04b811a9303)) (q (w 0x263624e8ab68237 0x26962a885b30d51 0x297c10b86ed0c9d 0x154436286a88c9f) (w 0xfe452e864f0d42 0x1f6435486ab0f52 0x15442a7869d0d46 0x123c46a85550aa6))) (q (q (w 0x269413a464f8d62 0x1ac430684470d4a 0x9d234ec6a70b9a 0x1a9c327869d0ac6) (w 0x158e35885cd0c1a 0xfe44fa893906d9 0x1ee450284e70ada 0x162c2e685d90ace)) (q (w 0x154435485530d46 0x23544d2854f0d56 0x13821b6c6b10ac6 0xc1a273c4e31902) (w 0xc0c390456383fa 0x1a2c45687608b17 0x1ec155464f8e06 0x1a76191817902ea)))) (q (q (q (w 0x26d21f7c19b07dd 0x14fc66a46a58532 0x19743a1453f82ee 0x17f429f8385071a) (w 0xcc229fc02500c6 0x163434986c597b6 0x16a4598842b113a 0x265c34948d580c6)) (q (w 0x14fc33b88d5033e 0x226c43f889d0efa 0x2c443be489d8856 0x85c2ed846891ab) (w 0x3c44498692934b 0x206450d89130d5e 0x76c3a1825100ee 0x946077870d0dda))) (q (q (w 0x21544ad8a1b0785 0x18433189351032 0x18cc0db86af00b2 0xc4458d813904a2) (w 0x3384421846911f2 0x1864d288c3042e 0x132c4c88bb31135 0x9d2128c75f1292)) (q (w 0x236403143c38c52 0x5e446682a48c67 0x3c432242a58c52 0x3bc152870c8cc7) (w 0x5e2152c25b00fa 0xa943be49358c52 0xa9637a8677004a 0x256e0cf8ac517b5)))))))) (q (q (q (q (q (q (q (w 0x67c4ad8ce51325 0x24bc672811c92b7 0x1c3434980f10c52 0x123c128411d81de) (w 0x4740be81a5090e 0x36406582a512b6 0x9b406a80d104f6 0x24b40e7876e81a3)) (q (w 0x2c43be85551782 0x1d0c03b807d0cee 0x3c43148b1502f2 0xcc4197825302fa) (w 0xa2414a870d0dea 0x1ed2058c0ef01a2 0x9449a411d888e 0xa962af887e84a3))) (q (q (w 0x8fc0e582550c2d 0xc4430981fd0486 0x3f41528177027a 0x1da439986d504a2) (w 0x94077870d0c52 0x65433b807d0d5e 0x2c43498331033e 0xa2414a828b0dea)) (q (w 0x1a4a058c0ef01a2 0x18a40ba80f11566 0x9409c80ef0e1a 0xa5437a86290b7e) (w 0x4e407780d10512 0x1b12058c0250162 0x1782068c19f158a 0x34433b413d8302)))) (q (q (q (w 0x72e37a8629027a 0x1abc5ea8355151d 0xc2a0e5c0ef0396 0x96c61e425186aa) (w 0x40c2e9887e84ab 0x19dc03e80ef0e1a 0x1bd4068831303fa 0x34605881cb0272)) (q (w 0x72e270895d123d 0x1e12145c2a90ea9 0x18243c1875f10a6 0x2be2152c60d1292) (w 0x3c4058830f0c52 0x1a4c01280ef0e1a 0x6943af40b181a2 0xc2e03e87d281a3))) (q (q (w 0x157e25c87990bd9 0x187a2dfc7c10ea5 0x9458945e18002 0x1134357461388ae) (w 0xe641b588128c2f 0x197451683b9082a 0x1df404583d11626 0x5e407d81770556)) (q (w 0x1ccc36a808b004a 0x3bc38686290ed2 0xaae37a80b10e46 0x13dc1b5c2b312a1) (w 0x128c1b543999972 0xee61ed827486d7 0x18a41cc856106d6 0x1bd405882ab0ebe))))) (q (q (q (q (w 0x67450a861686d7 0x1d7c012836b034a 0x1c8c37a83ad0556 0x1cc67542ab8162) (w 0x1bd4314830a86d7 0x105601280ef0e1a 0x9d44a480d10549 0x156c03186290efa)) (q (w 0x128c16340d18eee 0x25243af83db054b 0x1dc5f880d08ac3 0x18a40ba81790272) (w 0x105433b80f1004a 0x1d0c077870d0dea 0x2ac19940d18556 0x230c28188c9126e))) (q (q (w 0x1dda055c19f06d6 0x158431486f505e2 0x34434980ab00c6 0x2ae05882ab0e86) (w 0x1ddc102807d0ba5 0x1bd43b788c306d6 0x2c439180ef0e1a 0x2ac33b82ab0e86)) (q (w 0x1f4507887e8163 0x3bc38686f50c52 0x13ec0558677004a 0x317c16840ab8162) (w 0x18c1e140b1871a 0x1b244dc848c81a3 0xb464a483c28557 0xf0e06386130f05)))) (q (q (q (w 0x4e00982f30181 0x4a20ac4470a25 0x464156804d0526 0x1ccc081865b022e) (w 0x1c3407e80250c52 0x122009c44b059a 0x45e0ba8139071a 0x10543af80250c52)) (q (w 0x1e0c30687f30ebe 0x2a6208cc0fd0b4e 0x1d0c41b875f0d8e 0x9431480fd0232) (w 0x1df45cb85a70f06 0x21fa08cc4fb10fe 0x1a4c077870d0026 0x13ec2d387830232))) (q (q (w 0x2ddc4a08a8e8027 0x23a208cc0ef042e 0x1dc03f8743071a 0xcbc44e8b1b04ca) (w 0x1a4c1388bdb0ebe 0xbdc35785b90f9e 0x464391815b018e 0x2d1c54480ef0e1a)) (q (w 0x4e05580131186 0xab2149c9970f05 0xbce078817505e6 0x2be417bc84f0155) (w 0x158607680250c52 0x191c0678bbf0155 0x153c3be45618ac2 0x18a413a86138eee)))))) (q (q (q (q (q (w 0x1eca30bc0631292 0x26b2018c0310056 0xc43238ae7019e 0xbde17b861f8156) (w 0x231c3d985051185 0x2ac30f82f700b2 0xbdc068861305ef 0x64446e877c8a0b)) (q (w 0xac0558b89161e 0xbdc2b0850507b6 0x18a41dc40438086 0xc6445780aa85ef) (w 0x1e1465c86af027e 0x12642c045058e46 0xcac38680dd117e 0x4fc05580ef161e))) (q (q (w 0xf6c3c2850502fa 0x113206ec7230d5e 0x1abc0be80dd00ee 0xd7c54d40dd8e46) (w 0x141604c88c9071a 0x3722b0c1a309cd 0x18a44c74581833a 0x197649084e48c3f)) (q (w 0x1b1631489730e85 0x28041f28bcd0b7d 0xa6c3628b4f00aa 0x9741308b1b163a) (w 0xccc1988c3b0d5e 0x3bc2c0861d0632 0xc662ec82ef0156 0x174431488d50e85)))) (q (q (q (w 0x14122dfc5d907b6 0x2974058864710aa 0x2ac247838d1716 0x14e40ba40b18bb2) (w 0x2c426a45058c52 0x1ddc4ce85d907b6 0x2c6c3be83df113e 0xf6c055862904ba)) (q (w 0x16fc18c875f0bb2 0x37606e83328163 0x1c341aa87f90d25 0x37430f824d01de) (w 0x2c405585d905de 0x37604a82d48163 0x2ac12e819d0abd 0xb341798a688633))) (q (q (w 0x1c3431485970f06 0x2704349806301de 0x97458e80b10f0a 0x1e144a880ab04c2) (w 0x252427742f38162 0x1df417782f30ebe 0xbfc153891085e7 0x16cc009876f02ea)) (q (w 0x218c223875304ea 0x2524077870d0c52 0x165c3c18b1b0efa 0x97458e82f30bda) (w 0x2c43c280ab04c2 0x1dbc20a88628027 0x165c3c180130aa2 0x98412e8b1d0bda))))) (q (q (q (q (w 0x2c6c3be80b10f0a 0x1df43af89310156 0x1d22009c0ab1636 0x2c744e0869301de) (w 0x1abc055826104ba 0x2c43c280130632 0x1a4c45f86ae8027 0x1dbc06382928163)) (q (w 0x68c05842938e1a 0x72440140b1833a 0x1dc026807b049e 0x18a4055873302f2) (w 0xa9e31486ca80f7 0x152c5f281c113d9 0x40e03b810285e7 0x2aa17fc1950985))) (q (q (w 0x940af431988d2 0x57e0638949099a 0x1a4c3238371103d 0x13cc1498985035a) (w 0x32e41e5815f0b66 0x2ac031838d0b3a 0x22740af41ad8956 0xb5433b807707be)) (q (w 0xc6465c81ad01ba 0x3bc03180ab0efa 0x19dc03f853e81bb 0xf0c3498be1033e) (w 0xc6465c80c71662 0x18c06e87430efa 0x113c46c40dd85a2 0x1df20afc06301de)))) (q (q (q (w 0x3bc54741ad87a2 0xb440558063042e 0xa4c13c87c08527 0x85c1868139004a) (w 0xb440558063154a 0x2a9409c82a684f3 0xa4e16880ab00c6 0xf22153cb1b0155)) (q (w 0xb561c6835d0132 0xb543a18293054d 0x2a9416e82790ea6 0x37416880630156) (w 0x2c6c03f889c84f3 0x9e465c80dd0156 0x9426b429385a2 0x1e0c22381ad1292))) (q (q (w 0x6b61688279018e 0x6b60d682930ea5 0x7f429b85051185 0x374012813f0026) (w 0x9e40ad86af0e46 0x3bc3868063071a 0x4e16881ad0e86 0x1d0c06ec5530ef9)) (q (w 0x1dc12785091192 0x21fc38680fd02f2 0x9405586290b6a 0x6b627d86170026) (w 0x1dbc13cc5510ef9 0x1c320d6c013035a 0x1dbc01285b50a0a 0xa4e009877d0aa2))))))) (q (q (q (q (q (q (w 0x1e60d6838d00f1 0xa4c09c8aa50155 0x12bc2a68534854f 0x2fc42448247095a) (w 0x1c8c09f86af071a 0x6b40558079054e 0x4a03cc2930272 0x184c03c874301ba)) (q (w 0x76c18f40138026 0x4c4e9875e80f3 0x2f4206ec5130856 0x6b63068629129e) (w 0x23443a185530991 0x4c3af8581035a 0x169c3c180dd0e46 0x37665c87850efa))) (q (q (w 0x1aba0d6c943188d 0x94314819d12c2 0x1d7c15d80130ebe 0x2be43ed42938026) (w 0x9431480fd0526 0x4c3af84a30e46 0x144c06e85b50e1a 0x2a3c14c895081bb)) (q (w 0x16d40558217061a 0x18406e80130ebe 0x131a030c0dd0156 0xb0c26340dd8392) (w 0x1c3428981c9065e 0x40c127429381de 0x2ac28980ef0526 0x1a4c16685248207)))) (q (q (q (w 0x1c34009875f1382 0x98412e8b1d01de 0x1e0a149c1030156 0x4fc2f442a790be) (w 0x1c3428980fd004a 0x1d7c0ce86af01de 0x183415342bb8026 0x9d4009875f0156)) (q (w 0x10ac31482bb0e46 0x1ddc3be854f00c6 0xa9e077851300c2 0x10c41a580dd0a15) (w 0xb843c188f10896 0xa9c4e083310d26 0x1d7c27a851301fa 0x2c74077870d0026))) (q (q (w 0x40c055826104ba 0x1e12030c29300c2 0x19643be889f14c2 0x1ea06ec7770c52) (w 0x943148175027e 0x1a4c33b80f100f7 0x6740d181a50d5e 0xccc06e80130ebe)) (q (w 0x1fd41dc40dd81ba 0x18c009875f0c52 0xa4e03182f68207 0x2c743918a8b0de5) (w 0x98412e8139027e 0x2ac314807b02ea 0xa4c009875f004a 0x1a4c33b86af01e2))))) (q (q (q (q (w 0x138c0d181a5033a 0x4c3af80dd0206 0x1ee0d18cdc804b 0x137c22f846f0b71) (w 0xf6c15180610946 0x226a06ec0130ebe 0x19dc1f287430aca 0x1e0c5dd869307da)) (q (w 0x9406e877d0c1a 0x96009875f01a2 0x2894021820f0b71 0x18446185bb0946) (w 0x1d7c3be837106f2 0xc0c44c40438026 0x1e0c3be80610ede 0x1d0c4a1807f0086))) (q (q (w 0x1d7c1f6867707ca 0x26942c040438026 0x230c009875f0156 0x3c448940d180c2) (w 0x1a4c357807f027e 0x1d7c39181a3033a 0x46433b87430026 0xf941f6804301a2)) (q (w 0x230c009875f0156 0x10e01282a300c2 0x18446181190155 0x1c8a06ec02501a2) (w 0x4c3af80dd0162 0x34644d28cb88163 0xbd436f878281bb 0x10c058877d01ba)))) (q (q (q (w 0x1d7c05586290686 0x184461876f0026 0x10044fa4043804a 0x6943ea8a8907e2) (w 0x25fc26f84e101a2 0x24ac03088c30b72 0xa8c2dd80130ebe 0x1aba058c043004a)) (q (w 0x2a0c64d87230d36 0x1d7c5dd86930156 0x2a2c58e40dd8026 0x1fd444c80dd04c2) (w 0x18446180ab168e 0x2c72009c0130ebe 0x98412e80d10552 0x2c43c180250156))) (q (q (w 0x27b41068a1881bb 0x2ae0558061065e 0x37405580d11701 0x10c01282a30026) (w 0x1dbc13c80b10f06 0x3bc386401380c2 0x18944f040138026 0x10d448740258faa)) (q (w 0x10e343891b069e 0x117c3fa88f71471 0x173c43b40618d0e 0x155c43080610d2e) (w 0x118434a868d0d1e 0x1a544308bdc80c3 0x184031869108c2 0x1fc4347868d0aae)))))) (q (q (q (q (q (w 0x116c34389391236 0x116c34389390086 0x1a5401280128087 0x116c22f84410b5e) (w 0x16cc34884610d1a 0x9444f868e804b 0xa043a686e680c3 0x246c0488b95122e)) (q (w 0x9d422f87f5004a 0x1a3c2ac80610d2e 0x1a4430680250086 0x1a0a030c4610d2a) (w 0x184055c3270fc2 0x1564055827480c3 0x1a54348860d0086 0x1a3c030806308c2))) (q (q (w 0xc9c13a4025804a 0x18648180128087 0x171a058c54f04b1 0x15442d7860d0156) (w 0x1a4434a85b30d1a 0x1a0403e825481a3 0x3bc34180ab0232 0x16cc34685af09e6)) (q (w 0x1a02055c0d10d22 0x34405589a506b2 0x1a0c2d984f30d1a 0x2ada055c69101de) (w 0x3760d280d189a6 0x2ac32f4025804a 0x4a012c5a9004a 0x1a342a885af1106)))) (q (q (q (w 0x183401286850b66 0x2ae2d486950d22 0x4a081c5af0025 0x1694009420f8b5a) (w 0x966257816884ab 0x332213cc6110d21 0xccc2f6829d04d2 0xa060be84af0a22)) (q (w 0x16cc2fa867f0b89 0x182c0be88a50b5e 0xa04077868b0d2e 0x1a2c66584750d16) (w 0x152c1a18a9c8503 0xccc0be81728527 0x3bc5c3813900ee 0x15e45b441738b5e))) (q (q (w 0x33842348173061e 0x32dc2c9827682e7 0xa9e47981ef0612 0x2cbc1538173049d) (w 0x1bfa0b9c32f19c2 0x5ca153c66700fe 0xaee1978ce1102a 0x32dc55d859316d5)) (q (w 0xaee15d826104ba 0x199a168c1511549 0x2dfc19382dd90c6 0x4cc586844102ee) (w 0x1dc01184a3034e 0x6d401881db0f66 0xa5c08c88c305a2 0x4e40ae830d11f2))))) (q (q (q (q (w 0x17b45b48aa5042e 0x99415d80ef003e 0x32dc525832b02fa 0xb745be402384c2) (w 0x6d64198b7f064e 0x209c0da80431011 0x5f413280ef003e 0x4e404885971496)) (q (w 0x2f0c1dd8299061e 0x10e1308cb70046 0x10c0d18293182d 0x165c2cd8bc31496) (w 0x24fc1308cb70046 0x8c4b88247048a 0x21a2011c261196e 0x3bc5418c2f042e))) (q (q (w 0x8e15d8023065e 0xaec011820b14b5 0x1844381402381de 0x9d415680438e16) (w 0xc3c1368063109a 0x3bc5c380231656 0x8b459982e90422 0x8a419782c3038a)) (q (w 0x1a2a0dac0ef14b6 0x2e1c0ba424584f2 0x1d540be80231656 0x7141168b3305d2) (w 0x6d409c8229065e 0x17bc25180ef14b6 0x6d60778a5b045a 0x1f5c114858f17d1)))) (q (q (q (w 0xb24445427981de 0x71407783310666 0x32646848be88527 0xab60e080ef0bde) (w 0x8c14981a50946 0x68c67a42bb836a 0x11dc58642bb8576 0x19e40c487608593)) (q (w 0xb7641e870285a3 0x162416482d10f7a 0xc3441385eb04da 0xb0c17482310272) (w 0xccc47f8ac50eaa 0x6d40e2801f0662 0x5da17bc0ef0576 0xb2400f431992aa))) (q (q (w 0xb0c17b817d0576 0xb72164c0ef05d2 0x4e4187826d0276 0xb0c15d801f0592) (w 0xfd4586413b81de 0x123c41383110272 0x4ec2c485ed0fae 0x5f407782bb003e)) (q (w 0x287a09dc2e905ee 0x4ec387867901fa 0x2cac010801f05d2 0x67c0be802301de) (w 0x13043b0413b85ee 0xc62164c8270cf2 0xc4409c80ef0cb6 0x67c09d832f0452))))))))) (q (q (q (q (q (q (q (q (w 0x7c59582f702fa 0xab209dc02301de 0x8c19782671822 0x9e418882930576) (w 0xbb2114c1b50276 0x8a40e081c50b4a 0x4ee07781b50276 0x2e3413484a307e5)) (q (w 0x2a3c3aa813b196e 0x6d62cb85a501de 0x2a3c144852d1551 0x2da42f580ef0b4a) (w 0x22ea114c13b036a 0x14da13cc52d0612 0x8a413d82791282 0x2da42f588e50b4a))) (q (q (w 0x3a2114c13b036a 0xa82064c4270192 0x136c0d340e985c2 0x7cc0fa82690b96) (w 0x3240748cb7171a 0xc3c186828b02ba 0x32609d81b50452 0x25ac074c52d1345)) (q (w 0x17b42ca85ef0046 0x2a2c2d280ef151e 0x122a0aec13b0192 0xc2400482210a5a) (w 0x2a3c0ae8ae1089e 0x3242f685ef1516 0x4ec01180ef0b4a 0x30bc659832e8193)))) (q (q (q (w 0x20aa0aec0ef151e 0x180c45641b581de 0x15a403e865f0cf2 0x2cac5c386d701de) (w 0x7c0da817d0842 0x6d607780c90046 0xa7414a82770b71 0x694114c3311116)) (q (w 0x6d606480ef036a 0x8a606480ef0451 0x9e62c9827d04ed 0x922149cb030c9d) (w 0x5f45d385b90af2 0x8c01082930452 0x7c06481b5104e 0x15e42dc424981de))) (q (q (w 0x2e1c12481e28543 0x78e077822902fa 0x92634880f50e15 0x21845ac8b1316b9) (w 0x2e9c01180ef03c6 0x8a40be80c9036a 0xe6c14c8b68836b 0x16b408b81e392d6)) (q (w 0x6d4430801f1742 0x1bfc064870f0c1e 0x61c07780230276 0x222a08bc0ef0d06) (w 0x3bc0be882d057a 0x199c32286e08453 0x1bfc114802301de 0x1c0c15280c901de))))) (q (q (q (q (w 0x2e1c07786ff022e 0x332c58a411781de 0x42c2518b870e06 0xcc4445829d0bda) (w 0x3bc37081170192 0x2e1c58a410b8046 0x1b8408b810b02fa 0x25aa085c02301de)) (q (w 0x142a08bc2c31166 0x30bc0e6852b1312 0x7bc0fc81170b5a 0x3bc5958269065e) (w 0x7362968940822f 0x9e4187827b1175 0x7e657c813b196e 0x7342f786a50bd5))) (q (q (w 0x73459581f8839b 0x45c65b827903c6 0x42c0be8ba7170e 0x7c01180c9036a) (w 0x45e0d2813b01de 0x32408b80231189 0x57418486f2839b 0x45c0da80c90b5a)) (q (w 0x166c07441f98046 0x128c4a88c17148e 0x7e44b5830d0b5a 0x6d4064813b0046) (w 0x196a074c1cd022e 0x7c41181178b22 0x222c44081390216 0x3a419880c901de)))) (q (q (q (w 0x3034445410b8046 0x324074833101de 0x7b413540c98216 0x2054198819f065e) (w 0x3a606480230276 0x1e6c1b083f70789 0x2a3c28585430a5a 0x2532085c5b903c6)) (q (w 0x23e466141b58a5a 0xfdc1e3866b036a 0x8446385430136 0x25ac1508b688137) (w 0x16b43ca83650136 0x19ac0da409b8216 0x152c46381ba8217 0x26e595809b0686))) (q (q (w 0x336c29686150215 0x11f43ca805f0f36 0x2cac010809b0b4e 0x9ac0fa8cb304a6) (w 0x120c2f385ca8137 0x336c2068a7b0a5a 0x169423e81590752 0x67c13581f51966)) (q (w 0x205419780230662 0x23b2085c13b0192 0x16e415b88070572 0x120a0dac00501de) (w 0x6d413b8ad70bce 0x7d465983090a5a 0xc002810b04d6 0x68c0cf80e90136)))))) (q (q (q (q (q (w 0x205419880ef065e 0x6d606480230276 0x14dc2bc8b8f0bd9 0x3bc0da830d151e) (w 0x67c19780231966 0x32409d88150662 0x2da42bc81e2836b 0x1408581b512d6)) (q (w 0xcbc077809b0006 0xcc4074819f0346 0x324011813b102a 0x3542bc8ae08137) (w 0x3a4605896a81d3 0x3bc04d85ef0bd6 0x2cca04dc0230276 0xcc40cf832f1966))) (q (q (w 0x324011813b102a 0x3a4295815c81d3 0x26c15f84f511ca 0x4ec40a8331033e) (w 0x1e2204dc0c90046 0x3a6581866f00fa 0x78a085c6030561 0x16b42d3844f11b2)) (q (w 0x3f42b4866b0216 0x840778a450cce 0xc3c136831103fa 0x1c2c4bb8a0e8217) (w 0x32cc01080ef0216 0xcc40be819f0136 0x3245958815065e 0x3bc00f80230276)))) (q (q (q (w 0x32c43088aec8137 0xa1406a89248193 0x42e04884a31212 0x4fc0be81ff0d55) (w 0x4ee0bd81790272 0xfa40d2846d0b3d 0x22c03e873f0ce6 0x6d6308877482bb)) (q (w 0xb3407789070e11 0x7362d4809a8377 0x674355815d0899 0x1dec0e6871f02fa) (w 0x1d6c3ba859f0c12 0x3c409d41e3836a 0x3bc38485f702ba 0x18243bd81cd0e3e))) (q (q (w 0x6d43ad87750b3e 0x167c0f18a570d1e 0x4ec10285068277 0xe944a389a282bb) (w 0x2ebc1f884610f56 0x128c0e5894309c2 0x5740dac85308da 0x7cc4288cb682bb)) (q (w 0xcc41998c2f04fa 0x7f4077815d061a 0x78e585898a82bb 0xe0c07785a9003d) (w 0x7e60e2847c83eb 0x7e40ffc55d0661 0x182433a41f98706 0x182438542298cf6))))) (q (q (q (q (w 0x7e213bc0ef0e22 0x1c820fcc15d03fa 0x7e467c82798c12 0x57609d820502ba) (w 0x6441998957151d 0x57406487cd104e 0x209a0aec1fd01de 0x1f4a0fcc7cd039a)) (q (w 0x17dc304869112ee 0xa8418586968543 0xa8611482770bee 0x92152c5f7143d) (w 0xa82012cb8701e2 0x6940d1817d039a 0x1c3a150c15d03f2 0xab6077870b0c1a))) (q (q (w 0x13b415680250549 0x7e40d181a50542 0xa860ae817d01de 0x694342830b0cd1) (w 0xa845bd80c90346 0x4ec10280ef0bee 0x12a064c15d02fa 0x10fc0998bab0052)) (q (w 0x1c0c30587108097 0x108c5d6413b81de 0x1e5c114415d8b4e 0xa9630486968543) (w 0x1e5a15bc0f10155 0x8a415cc5f70be6 0x94c198855d04ce 0x69415042bb8192)))) (q (q (q (w 0x17dc2f987cd0576 0x32ca150c2530192 0x255c14382e11772 0x1e5c27642bb81de) (w 0xaf62fb85f3034a 0x7cc4b6879711a5 0xaec15e8331052a 0x32411b85f70be6)) (q (w 0x205215dc2a104a6 0x3bc198888b10a2 0x9432284ec857b 0xaf40be81a3034a) (w 0xa642d480ef055a 0xa8415d809b0a8e 0x2b840048cda8533 0x3bc2a38191151e))) (q (q (w 0x64414342bb92ae 0xa6441389570576 0xa66150823701de 0x2e0a150c49b060d) (w 0xa5407782870f4e 0xad40e682868577 0xcbc14a80ef104e 0x73415d42b58532)) (q (w 0xaee14a80ef050e 0xae615c825b102d 0x3242d282ad09da 0xaec0d281a30586) (w 0x8dc199832f056a 0x8a215ac29904da 0x68c0d282770572 0x91447d813a8573))))))) (q (q (q (q (q (q (w 0xb0c15c882505d2 0xad414c8333065e 0x1e0209dc0c904da 0x2ac5c34299979e) (w 0x18243b642b581e2 0x266c4ee42b98ee6 0xaf612984228577 0x1132012c0250c89)) (q (w 0x1a1215fc07d0302 0x2d3400f42dd81e2 0xc661d0896a85ef 0x2cca18fc5af0135) (w 0x68c176434f8ace 0xd760778333065e 0x1c6215fc2bf09d9 0x1a9a1b0c7210c22))) (q (q (w 0xb721bcc6ad0c22 0x3bc28386fb1776 0x233c226827885bb 0x17dc0be819d0a7a) (w 0x3d415242798f9a 0xa9613b80ef0492 0xe6e63d86111709 0xafe41381a5057d)) (q (w 0x209c09c84a30fb5 0xcc4473832e8743 0xe96413896d053a 0x1db21d4c07d0451) (w 0x1d021dcc7590c22 0xee21e1c73b0c22 0x94c06484230b4e 0x32421187a487b7)))) (q (q (q (w 0x17cc11f85a704a6 0x8fe12980c90bee 0x9a419882e102b9 0xf6c11f81a504ce) (w 0xc1a0aec0c904a6 0x108a11fc5f1027e 0x1ab4354866104b6 0x32413985a7047e)) (q (w 0x574199819d034a 0x19a416e8644847f 0xccc0d2817d047e 0x7342d2801302ba) (w 0x7c0918254847f 0x9140e683610b52 0xcbc16182e9047e 0x72a091c0ef02ba))) (q (q (w 0x5760d2846d0642 0x199c38580c91489 0x48c077804302ba 0x32fc5c385e88247) (w 0xccc31d817d034a 0xab441380ef04a6 0x16bc37c85c10846 0x209c15680c90b5a)) (q (w 0xb5a0aec123063e 0x4a0e5c19d057e 0x17dc09e415d82ba 0x33144b68ac509da) (w 0xb5a09ec1230742 0x48c413813d0df2 0xc7c28388270396 0x4f60ae80130246))))) (q (q (q (q (w 0x9cc06485f10541 0x48c156813d0a0e 0x4ec0e0896b0193 0x209c0e1856b046e) (w 0x57609e85670246 0xcc41d2829d01fd 0x8dc1998547104e 0x48c0ae813d0ace)) (q (w 0x67418c80c881ff 0x48c41380ff0346 0x32609d823701de 0x1f340d283a904f1) (w 0x69411480250192 0x9dc077817d0346 0xccc012c0c90f9a 0x48e13381fe81ff))) (q (q (w 0x6042b480fd03e9 0x9dc09182290752 0x4ee07f80250192 0x1a4209ec1850cc5) (w 0x9dc1c1813d14ae 0x8a20aec0250192 0x1f341c1815d0ade 0x32409d853d004a)) (q (w 0x4f452b86968277 0x4ec30481230452 0x32413b838301fe 0x18243934025804a) (w 0x110450940c98e42 0x262a07fc4e103c6 0x8a41e589391a2e 0x127c23784d305ea)))) (q (q (q (w 0xa9407f892b0942 0x6d415c85a9003e 0x191207fc0ef0b4e 0x3bc055865f170e) (w 0x48e07f81a502fa 0x4ee2fb83a90fa5 0x3bc2f98af312f9 0x7c0ce82ba827b)) (q (w 0x9cc07785a9170e 0x73409e85a50026 0x5f42d381230276 0x1bea091c0ff034a) (w 0x1a7c4aa81cd089a 0x8dc077812304ee 0x3fc0ce81a502fa 0x48e306869081ff))) (q (q (w 0x254209dc5b30135 0xe0c0e28237074a 0x2bf4276413d81fe 0x17041298267039e) (w 0x25b459885ad065e 0x4f417685f3055a 0xe0c01280ef01fe 0x48c34a413d81fe)) (q (w 0x4f40e185168247 0xc2c276413d81fe 0xab409e817d034a 0x3fc09180ff0bee) (w 0x138423182f681ff 0x2040d180ef008e 0x1fcc29d837309da 0x133407f83830d8e)))))) (q (q (q (q (q (w 0x68c19940818b82 0x8dc6848c16827b 0x1b1c0d180810666 0x2cc2040c0ff0706) (w 0x4f41358d09043a 0x4ec07f86c7046e 0x20601283830102 0x20402383b709c1)) (q (w 0x9407f81a30706 0xe6a012c0ff1776 0x325a023c2e705c2 0x4c139801f0bee) (w 0x16a404d83610b4a 0x3bc01280430f9a 0x9402183b9039e 0x9441385a701de))) (q (q (w 0x206c1a38978804b 0x17bc077831f0b42 0x17b414e835d03de 0x94010832f104e) (w 0x3c443840818bee 0xab4091850705ae 0xccc0ce81a302fa 0x209c2518081104e)) (q (w 0x3084671830e8103 0x16bc46181190a8e 0x67416b80230b66 0x270409182ad1496) (w 0x209c12e826112da 0x17dc01280210102 0x67445f82d681ff 0x48c156829d0662)))) (q (q (q (w 0x974130896d1382 0x20407f8507104e 0x25442fb80250042 0xadc5ba4081904e) (w 0x151c2a482f281ff 0x169c2e485eb16d2 0x17dc012802101de 0x22fc59141238102)) (q (w 0x32dc4918a8d18de 0x64437c8123176a 0x2045dd857101de 0x48e2fb80250042) (w 0xba412288bf06c1 0x15c40c8839b176a 0x10c2fb80250042 0x4f607780810246))) (q (q (w 0x12bc64c89010025 0x7e41b0813d06f2 0xb0c174824501e2 0x10c0c8839b176a) (w 0x842b880ef0246 0x48e04085f7004a 0x2864023832b0369 0x17dc01280210102)) (q (w 0x19d4308866e808f 0xe341238792827b 0x30a41e1415d95e2 0x7c472813d02ba) (w 0x17b402188070b52 0x5f4132859712a2 0x94010832f0662 0x48c04080470bee))))) (q (q (q (q (w 0x10341ee404381de 0x342d4819d0946 0x564021839b196e 0x15c402383310b4a) (w 0x17dc01280210102 0x2941cf80708087 0x1f4429a85ef02c2 0x8342a2824d046a)) (q (w 0x48c021880504ba 0x10e2fb80250042 0x16a442f40478706 0x68c07f88ee80e3) (w 0x94010833302fa 0x10c13b87cd0bee 0x15744af87cc8103 0x84040804304ba))) (q (q (w 0x14f2052c5f7004a 0x3fc41480a51216 0x29602182770f9a 0x294038c0710191) (w 0x11c0778bbb0662 0x10c12e855d0f9a 0x17dc01280210102 0x3bc48580708103)) (q (w 0x3fc0ce853d1052 0x1f345dd80810516 0x17dc0128021008e 0x9d4012c04304ee) (w 0x11e13286788087 0x1a5a038c19d0859 0x1cfa040c68f0b9e 0x1daa052c7470b9e)))) (q (q (q (w 0xd345ff80c98b9e 0x99453f4123814a 0x5760128b10827b 0x220a0b0c02509b9) (w 0x2fdc4414191804a 0x940dc41b5804a 0x1d1c0e6893a8373 0x22c34380f10372)) (q (w 0xaa40be8199033e 0x8dc5fb8b2b17a6 0x72e335801301de 0xaba0e6c83916a9) (w 0x2cfc04d85b3149e 0x3c416681cd0086 0x2fdc3a28ccf0d0e 0x22c11b80ef1656))) (q (q (w 0x67c61580ef17a6 0x72e33581cb034a 0x4a0e6c4070025 0x9f400941e38b62) (w 0x7d62b385a283df 0x13d20fcc7c70025 0x15fc00941ff8ace 0x8a62bd8012843b)) (q (w 0x135a11ac5670511 0x94265423f804a 0x91e2018012848b 0x4a135c5670819) (w 0x160c00942758816 0x9e601285e484ef 0x178a13ec02509a9 0x159c2dc4289804a)))))))) (q (q (q (q (q (q (w 0xa862bb80128517 0x20fa143c567050d 0x159c46142a58ace 0xab655580128553) (w 0x4a15bc5671409 0x9445142b990ae 0xafe56080128577 0x27a216bc56716ad)) (q (w 0x2fe400942dd8ace 0xba664c801285c3 0x1302176c5670f71 0x159c54742f3804a) (w 0xbde2b38cb885eb 0xc72183c5850025 0x159c46f430b8ace 0x12601280488633))) (q (q (w 0x4a18ec567152d 0x28e4009431f8c0e 0xd1e30280128643 0x29b21aec4fd0025) (w 0x159c20c43618ace 0xde62b38c2e86e7 0xfd21c1c56709ed 0x942ee439b804a)) (q (w 0xe862b38978873f 0xaca160c5670581 0x159c03142b38ace 0x7660ec801280c7) (w 0x12aa1d2c5671175 0x16f400943a98ace 0xee647f8012876f 0x148a1e1c56711e9)))) (q (q (q (w 0x159c0ad43db804a 0x4662b3811882b7 0x4a113c2270025 0x2aec00943dd98ca) (w 0xfce0128bd887cb 0x4a1fac0250b89 0x9417843f78c62 0x100e2b3844e85e3)) (q (w 0xe62203c5670c65 0x25d400943998ace 0x57e2b3815e8817 0x21a2012c0250161) (w 0x5cc00940b18ace 0x4e662801282e7 0x10a0e5c5670395 0x2784385440d97ee))) (q (q (w 0x10663c78042882b 0x1086300855b0041 0x21f2211c1a301fd 0x123c122443580ee) (w 0x113e0c186aa8897 0x2b4a22dc84d0085 0x634122446989f2 0x11de433871088db)) (q (w 0x1c0a23ec3890085 0x119c230868308da 0x119e34f8441091e 0x17fc38184410895) (w 0x1a0c510866688db 0x11b40be818d031e 0x1c3c23b85ff0e06 0x63e34f838908ce))))) (q (q (q (q (w 0x123c26d82450e05 0x27e4233c17d0882 0x119c39c446d831e 0xb762b882dc88cf) (w 0x20642338a8b1656 0x11de04d88b888cf 0x1c1a241c3230df6 0x170c2c489e10b66)) (q (w 0x1c3c241846d16fe 0x110419186fb08ce 0x11b648b804288cf 0xbd2241c38910cd) (w 0x17bc54585711882 0x110418d84148917 0x162420a431b8e1e 0x110418d87110bda))) (q (q (w 0x16a42d987070e1e 0x6420c7c467031e 0x63e0c786fb0712 0x1bea18dc34308f1) (w 0x1b1c33344158322 0x10c04d83c288f3 0x63e0c784670712 0x119c0c781b90e21)) (q (w 0xbc241418f8712 0x4e460286fe88cf 0xc543338a3d1546 0x12dc341842f07f2) (w 0x11bc239801f170e 0x119c3878461123e 0xbe0c78441005e 0x247c0bc82c1054d)))) (q (q (q (w 0xbc388846f062a 0x212a160c461031e 0x614160846788ee 0x11bc18a8b870cce) (w 0xb06341818f08c2 0x5d40be82b312a1 0x288c1fc84870272 0x12e400f8b8708ce)) (q (w 0x1c44160870f0d06 0x1ada159c18f005e 0x1c4415984b909b2 0x8e2159c18f005e) (w 0xbc38882b3032e 0x1ce4021402f831e 0x61c22e86828473 0x1c2c0668b1304d6))) (q (q (w 0x12bc37f841702ce 0x1c444a5894f16de 0x56c2e68063029a 0xbc381818f0882) (w 0xace5628a6284d7 0x9ae135873908f9 0x1a7c34182b30ccd 0x5f40c181870312)) (q (w 0xb066788ad28567 0x63418ac4af0d3d 0x6342518702831b 0x11e4381418d8d06) (w 0x634230c1830302 0x30d4021418d862a 0x2a044fd8acd195e 0x2b4c5e3812901be)))))) (q (q (q (q (q (w 0xcc437082df08d2 0x5f439c82b30bf6 0xace3638703031a 0xace15984610d3d) (w 0xc561598acb0d05 0x1c0c50487fb0bd9 0xacc3418315030e 0x2d3a159c18d02fa)) (q (w 0x1384198896f0256 0x6140c486830e06 0xacc333818d02fa 0x4ac0c0869e8257) (w 0x1c0a095c2b30cce 0x684333418d8306 0x60c0c086830e06 0x1a7a0d0c69f02fe))) (q (q (w 0x1e444c6418d831a 0x1a0c0c0866702fa 0x199c0d087a102fe 0x1a7c0bf86830302) (w 0x2f1a0c6c17d031a 0x2f1a0d0c18d17aa 0x68405c42b381c6 0x5f419641a182fa)) (q (w 0x11aa057c0af062b 0x6340be81370f22 0x68405780b30566 0x632057c18d02fa) (w 0x29c19640b39696 0xac35d80cf0166 0x29e057817d025a 0x164088826b00c1)))) (q (q (q (w 0xac053800900ba 0x2bc0be8137025a 0xc54159818c80bb 0x84c021405d80ba) (w 0x634160805c814f 0x1144e5818c80bb 0x2f1c19640af80ba 0x6340be80e30252)) (q (w 0x2b4569832c8167 0x2cc057816b00da 0x1760c6817d00ba 0x1c0a056c8930319) (w 0x5ac0378189190e 0x6340be80ad15a6 0xe2056c05d0cce 0x2b402e818d094a))) (q (q (w 0x2ce0c48702815f 0x6340578a290cce 0x1ea057c0ad00ba 0x2b405780b3096e) (w 0x2b602e8667031a 0x624381817d15c9 0x2be02e8667031a 0xc0c094cacf0e0d)) (q (w 0x2bc0178463003e 0x624381870b054e 0x2be37f805d0cce 0x39449c817d09c5) (w 0x686057818d015a 0x24e40d087df1401 0x63405680e502fa 0x17433380b3015e))))) (q (q (w 0xe240be823880bb 0x2b40388212815b 0x634572818d0256 0x61c38140ad82fa) (w 0x17602e8683015a 0x31b2056c451003d 0x1e445c840af8336 0x2ce05783eb082e)) (q (w 0x1c2c1c484c90e21 0xfac05982270df6 0x66c26880af005e 0x1fbc4a18c3e815f) (w 0x29c252819d0bda 0x53c3ad10c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,139103925870706),(10,1188999232510689289),(11,2312449737063961360003637638086690),(15,14362787926),(16,11677450286),(17,139102583742639),(18,7584178235),(22,1035927981531652239),(23,1013429225384730678),(24,1058448728514551943),(28,123159329751184),(33,8188182590),(35,1116990026111975440),(36,909811793634459680),(37,4381532852081048213366829793575056),(39,12470512452569527910470),(42,66498447125093785481150608),(46,12214255649),(48,118211057238130),(49,15704481907),(52,6383294111765882896523),(56,15101026461),(57,129207784562827),(60,8671010148973494280327),(61,123709018439833),(64,1135035759159369752),(70,1058442681200550027),(72,15704932475),(77,16980295867),(82,1135035762783248462),(83,41210631941394119274179758590845108278),(85,123709487775768),(86,963886330948821017),(87,1013409982253768758),(88,9335169522659897999475),(93,8264961048537874219040),(95,1139539913442271447),(96,282270278373146871828672757766),(98,1135036308512653446),(99,16711630971),(100,1053968765031506022),(104,123709554950289),(107,102816284008587),(110,15101264017),(115,515044717463179285298995609736),(116,69521499588936998782238767),(119,183),(124,3210012724441643270163),(127,123705259122711),(129,1761394),(133,9335106467317379678331),(134,117659959230615),(135,436896998114123801),(139,8264843990132471554074),(140,9335110971466829914227),(141,8486434621845811880075),(142,4612231007314452414493),(145,76170960747889306324623431),(148,100063209373750),(152,66800678634040638034854036),(157,16980435131),(158,1121492525221355665),(172,16980582613),(173,102265118482547),(174,67077793243198),(175,7637762792865307517043),(176,8188182587),(184,1013428127820030159),(185,9334894771196119941234),(186,34087008157718),(187,34087008157710),(188,34087008124942),(189,34086605471758),(197,139102651064474),(199,977381185167450166),(200,7718420539),(213,614087780690106756606738104456),(214,614086269680433215253939159184),(216,91819019944070),(217,94018043199622),(218,113257415663663),(219,124804368777350),(220,68727195156542),(221,70726625077493879655555097),(222,936862535436583047),(223,99515601338502),(227,1058448728514699406),(229,7600873798419293265935),(230,14430134386),(232,10847144907794660253702),(233,1053965470590263392),(236,8338874180054748971122),(238,1035927981531660455),(239,534854175943384603354314457224),(240,1035927981128999046),(241,1499250),(243,16711393433),(245,495452590436720681),(247,102816485367922),(248,128104850071694),(250,1135041810500321395),(251,1058470171273437386),(252,842271545871089778),(255,15705333875),(257,14942159963120948363279),(260,14905446625006609326090),(263,1892466),(270,15235440754),(271,1139539912099848367),(272,1053937981860438154),(273,9150593984536695742522),(275,139102516387954),(276,134705409843314),(282,819754100241612915),(287,53332220182560),(290,53332488683552),(291,14295916658),(292,819738702582046743),(296,842270997390508185),(298,2039922),(299,1753174),(300,1139498677192310924),(303,1058442131310518414),(312,16980385945),(314,14161174642),(315,14161436786),(316,563017030879117372),(318,53332488618016),(320,1008924524231794712),(321,128657894252640),(322,837769598330101906),(323,837769598330101875),(324,563017031415988284),(325,1117019165787865203),(329,5030607101830246737927361733836847),(332,1134968682708353053),(336,16443400306),(338,1103499570611110003),(339,927841588460568591),(340,15436898419),(341,63472664173795652833378318),(342,111063224967282),(346,1013409981917487127),(347,9298217483321223012467),(348,120956816351346),(349,63229100089406),(350,797193762584780842),(351,102814673166450),(354,1040448076047851662),(355,123709823770769),(356,74961665606036353924653088),(359,74961296707196870690463759),(360,1117015862554853409),(362,1058464123825021063),(363,6899915549564329934963),(364,1117015867252408409),(365,963853890657984601),(366,9187298302807329628223),(368,102262232268823),(369,1135009370880303128),(372,139104932823154),(373,12013887648),(374,1013427577795747955),(376,67077390450735),(377,9150021960307166150673),(378,842273197957398643),(379,138550948356211),(381,8633913992243559088167),(383,96218610114713),(384,481918149437308975),(385,4169428079254035374094),(386,123709018054801),(387,9298217470124734234738),(389,1135024763170676851),(396,1008908579367706720),(397,1117015867454496920),(398,71032029692171177501450355),(399,842269348122902642),(400,120960709116018),(416,14794739153262386675778),(419,842269348861263986),(423,1139547061005746291),(426,11476902041),(428,508963386433069073),(430,842257801975742578),(432,963886882651332723),(437,1058470171139063982),(438,74959156763271189135605788),(439,1067474072060412075),(441,70730056581745549841088627),(442,1135009370343432208),(444,842274847359058035),(449,1013431424676487283),(452,119309226336310),(456,1058470171138973835),(459,15704973435),(460,1013412181478170739),(461,544988887400505376),(463,5682034072250747191318),(464,8744810645413869043827),(465,1058459725308936346),(466,963881381267652723),(467,14362001441),(468,112712425103475),(473,123155772473377),(474,1135009371148738588),(475,139102986346610),(476,102815075876978),(477,15705161839),(478,8486430115491096485970),(481,837769594504372278),(487,544988886527975456),(490,129206509445262),(492,117269494288329120636485649),(493,67077390426159),(494,102816485163122),(496,8633760840166997958711),(497,8265082711157211136016),(498,102816485294194),(501,123709286916241),(503,123709487816849),(505,67077793103919),(506,126455515136062),(507,71031291772857637833588850),(510,927827295346475041),(511,1522279351851835410),(513,950359589014364275),(515,945869731537051763),(517,71032251147682251260616818),(518,113257885450287),(522,837769593967460406),(524,126457662619710),(525,37178933583177474428526617),(528,11677851755),(529,123705863102487),(532,1134986279256711183),(534,123707608793245),(535,48384350765078),(536,48384350666774),(537,47834259308566),(538,113812741693455),(549,121502545149984),(550,32437740740622),(551,1053928081825996833),(552,116006597615641),(553,544997684231585830),(554,123709823844509),(556,837748703783444496),(557,128654538391614),(558,119311441690777),(563,14362787903),(566,1053945129289498686),(570,123155504037921),(574,977381182885314614),(581,76473745560068737230823539),(584,123315045737123898500644930),(585,123314123386407213708361757),(587,8006706644150860906510),(590,123708548259985),(595,495422350444281870),(596,7859033637662647066764),(600,1067481769648521388),(602,128655343607866),(605,8634112154473641828406),(609,96218610139289),(610,8633778846318566268950),(615,896312544523829383),(617,123709555286161),(620,1139534415347245265),(627,1013430876330262681),(629,194621209395299),(632,15705358563),(633,1859799),(640,65289705903524282327285908),(646,136904298856605),(648,12349317265),(650,15100747921),(651,136351522750616),(653,1134993426081841168),(654,1040445326933483655),(659,124806315090073),(660,1035913683047555097),(663,8670992143371883397274),(688,123709823770777),(689,770182610449481754),(692,25840670916622),(696,16711540905),(698,47834259308599),(702,1135030263882932320),(707,932341891634372743),(709,56218851033216042974453774),(710,53330005139470),(712,123155772538913),(716,15089733908563463725062),(718,932356185352691847),(725,11745239073),(745,463901001343385614),(749,1135036313881682090),(751,1008902534537084961),(752,9777071615334374522886),(769,8486322008206566809616),(778,8486466158039661658246),(780,14942159955973048975366),(781,15089733908562725388294),(784,2203913),(785,8117346603139205382289),(787,297135834677144667480610062360),(789,120960171851915),(794,1040428282691068039),(797,123706870669465),(798,1035908187906162790),(799,2028471242300489109506482273075206),(800,8633859946850014077069),(801,1035951069798907937),(804,3187027),(805,80273610948720),(806,130305953980587),(808,1116972981198831736),(810,1053922586415644778),(811,15705358447),(813,47832447057946),(814,8302030243050049241230),(818,1116994970424639603),(821,113259361722383),(822,517519691585273118271856623762),(830,126456320352314),(836,1013427576117665815),(846,117570471193471488761184273),(858,124806650757288),(861,819735405792378934),(863,837749804301860922),(865,927821796849270862),(867,139103321661585),(869,436892598725197841),(871,48384350666807),(873,463919145969926223),(877,1121520016837714127),(879,549505682576826430),(881,128656686407827),(884,450657327719861502288828219424),(886,1040445325121503367),(887,126458870489184),(888,1121520016837656691),(891,102262836715632),(892,139103926231197),(896,68008792693288696231190582),(907,96768365928601),(924,100066296062006),(933,123314123386405015691821122),(938,12080996512),(965,508950743660183622),(966,508960089509019718),(967,15436726383),(968,14832836817),(969,113813011112078),(970,15436464239),(974,1058459725644046478),(975,1058459725644292241),(977,53332152991769),(980,129207381934287),(982,1013427028039540881),(983,116562259992721),(984,1139528917117911182),(985,1058448728514674830),(986,563003285641101341),(987,842269349062525062),(989,8634085150470546735193),(991,963870379506663450),(993,1139531664017686696),(994,136354877866095),(996,1013423728900579470),(997,96218878550169),(999,30238516133913),(1004,914316493377355804),(1006,788221204657979531),(1009,118211057508499),(1010,86322065752122),(1011,1134987379708313724),(1012,1008886590141939808),(1013,71032878224385271357874344),(1014,123709890896079),(1015,1139534415280070816),(1019,138554371612832),(1022,4482848325663525781442146834940040),(1023,355818458577109018),(1024,101716369547399),(1026,11745468576),(1027,16980353224),(1028,9150593984536427307062),(1029,9187451414198067822728),(1030,1008905283315695662),(1031,69521130672060028032958496),(1032,4612231017210392829981),(1033,14315123807345938333762),(1034,102816753746073),(1036,2064447),(1038,1053969871657287846),(1040,139103322128538),(1047,12483674158),(1048,12550619187),(1049,62266394973562412032327706),(1050,6641602578040792293393),(1051,4464621025927757422624),(1053,118211057238167),(1054,47832514355250),(1056,7563885732483294199948),(1057,8375664084311025746090),(1058,495422350444249102),(1059,14361845782),(1060,1035930179346415643),(1061,1523775),(1062,15704899695),(1068,98967925956720),(1069,1040445877024571527),(1070,64986551913254707258335368),(1072,639039),(1073,508960090112655377),(1074,9297978736457355100186),(1075,563016481593212990),(1077,972895731307823254),(1078,1035929631336022183),(1079,1135035761172635702),(1080,32437740740630),(1081,118211661627592),(1082,391856601981902880),(1084,968387732895285383),(1085,9298167937122211668057),(1088,102816753819802),(1090,65289410679054060817121415),(1091,96218677321870),(1092,95662813724687),(1093,1116992775226917016),(1094,30790016974870),(1095,8486322025257252348046),(1096,113257214238735),(1097,12349317273),(1098,455612715245090992391564951686),(1099,1135035763991208032),(1103,68727060914238),(1104,1008923974476628057),(1107,1135036313881641130),(1108,1135043461243691128),(1109,78620920307744),(1110,4464503913093844484121),(1112,8633913992245169733770),(1114,544988887064903712),(1115,517972787932512298),(1118,1008905832602140705),(1120,113257751429198),(1124,129206509420686),(1125,101166882201753),(1126,463901001410535438),(1128,123709555335328),(1131,1053928084376207393),(1132,129206710821018),(1133,1135033562417815654),(1136,355818457570394129),(1137,4501523521823851372599),(1141,26901551244726859519369230),(1142,139102315430088),(1148,12550750355),(1150,4464575989931483717654),(1152,517946396499173398),(1154,1040449725315760270),(1156,139102986346675),(1158,120960373448851),(1159,129207717478605),(1161,30238314774542),(1162,968388282987135177),(1163,128655411290235),(1164,134704738697353),(1165,123709622509772),(1166,1035945575932190859),(1167,136904298930380),(1171,14094540954),(1172,1053941280395296874),(1173,15101305032),(1177,8670987639219748421766),(1179,129206576603334),(1180,123709286916303),(1181,7600896313664087523350),(1182,9150598488137598763160),(1185,123709823721632),(1186,508933149326360590),(1189,139103993176218),(1191,129207180583116),(1192,16980541665),(1193,819734300642893839),(1196,391847254589390873),(1198,123709823754385),(1201,129207046324394),(1202,98968060395688),(1203,1058461375046156445),(1204,129206509060111),(1207,123709622419609),(1209,355818457570426897),(1213,85772108693537),(1215,129207717535959),(1216,129206509035667),(1217,1139539913509298381),(1218,129207784300683),(1219,1022377595532795942),(1226,85772108431393),(1227,4464621029226963197977),(1228,138546720432240),(1229,463901001544753174),(1231,126457662529583),(1232,55616491349509745386070151),(1234,1135036313881764015),(1235,247725470450499606),(1236,544997684231815238),(1238,1058448728716075162),(1240,48384350765111),(1241,4464391319254533873686),(1245,1139544861915750605),(1248,15100977305),(1249,76169927252788489052946464),(1251,98967590625448),(1253,14832697501),(1258,130307229155533),(1259,47832447057934),(1260,391847254589382670),(1263,129207180583113),(1265,9150548930945954291766),(1266,62266321312731442619433038),(1269,436883250863095830),(1270,8486322025807343861928),(1274,1058469621786099919),(1275,15637807273),(1276,102816552321087),(1279,15089733922307694616582),(1281,1035951623716331725),(1283,8264961052936457420814),(1285,12507189738243388162054),(1286,129206508019727),(1289,463919145969901590),(1292,1121498023853416620),(1294,12550750365),(1296,102815075868817),(1298,1135036313882042570),(1302,508960090381475872),(1303,1135036313881927884),(1304,549501283456376894),(1307,792729753094414482),(1311,1058470171139072175),(1312,85217990074400),(1313,113261912383542),(1314,62125561430033),(1316,1022384193340588082),(1318,111064097464474),(1319,8486430115490425069607),(1322,810744151738220686),(1323,16711418009),(1326,14765605011),(1330,544983388365709337),(1331,136355885252787),(1333,12550815901),(1335,129205167038618),(1336,14765604947),(1340,837753101829955608),(1341,136903761952921),(1344,139103993299117),(1346,128655075172406),(1348,139103993348301),(1353,1441825),(1359,279236922268852238),(1362,129205167055002),(1364,13557522579),(1366,1040445877025063113),(1367,932356186829086859),(1368,8486322025257252274310),(1370,126456051916854),(1372,614086269680446730454357508248),(1374,6715051740377945391136),(1375,92919471218833),(1377,12148015257),(1378,11611144337),(1379,87971199066247),(1383,127005807755318),(1384,128658296397871),(1387,136355885244596),(1388,75263159357832243644145800),(1389,121510599188622),(1390,102816619380883),(1393,6309335972843526832202),(1394,123709554950301),(1395,98416425255046),(1396,113813010727054),(1397,788210208669253766),(1401,837748699420827695),(1410,8302030247448095752349),(1417,508960090113040416),(1418,43433863675926),(1419,927843788289327131),(1420,102265051283483),(1423,98967926202503),(1425,837768498281513018),(1426,819754099772031039),(1427,810744701695393960),(1429,12215238719),(1430,842269899086971035),(1435,128658297176175),(1436,4501523526773063172146),(1438,972895730300797075),(1441,65289410570967669760229511),(1442,1139539913509134509),(1443,1139539913509036205),(1444,102816753819818),(1446,463918595744325646),(1447,1013422626838913172),(1448,1053957775351300234),(1449,8634004066435935133834),(1453,927843786075037774),(1459,435806883542358030672054009992),(1460,139104597393580),(1463,139102315061402),(1464,128655343706227),(1465,792729753027223687),(1467,1058470170803527855),(1469,8633913996085943459883),(1474,1008905284121591904),(1475,117659959230487),(1477,129207381500043),(1479,121509659500714),(1480,120960373448861),(1484,129206576603278),(1485,1139547059998621724),(1487,810742502202146832),(1489,136355079921832),(1490,1117015863091470423),(1491,1117015867252736089),(1493,7416487435122425118868),(1494,1035926881885814886),(1498,12349464749),(1499,120960708993171),(1502,3800466176732373311510),(1506,927841585306673206),(1508,123705796829338),(1509,8302025744398761451680),(1511,68723436568605),(1513,927841582420713487),(1514,12147990681),(1515,11342651537),(1521,43433863626774),(1525,1135030261869674529),(1526,102265051635847),(1527,139103322062995),(1528,129206509060238),(1531,13825335343),(1533,130305752514731),(1536,9298086856935688495119),(1539,8671005660219421343883),(1543,12550594707),(1546,4169401057656271274009),(1547,16980476129),(1550,391845606865502237),(1552,134702188298408),(1553,36573806464468972835561497),(1554,1058469621853167731),(1557,1008919572671488015),(1558,43433930907686),(1561,623991300635166644618685767727),(1563,1013431426757140633),(1565,11745362065),(1567,9150688561780017922200),(1569,8117382631936224346265),(1572,8264983604474263158880),(1573,129205167055005),(1575,1053944578862850186),(1577,138554169581680),(1579,102816485163155),(1580,1013423726350442638),(1582,129207381909651),(1583,129206576603271),(1584,8154420235271450837128),(1585,4612235490020338933786),(1587,129758144340138),(1589,1013428677307007121),(1591,810742502202245148),(1593,15100780698),(1594,16980476061),(1597,98967590600816),(1598,123705796829211),(1601,123708951330969),(1602,6826092539524871831700),(1604,837755299107913761),(1607,1013430876934668495),(1616,85771571437601),(1618,11812413585),(1619,138554170097787),(1625,99517682008208),(1626,927843781712404495),(1627,102816418201768),(1629,569514684613822455750634979375),(1630,1139539913442238671),(1635,1134992876326101017),(1644,1134992875521319005),(1647,101166882201745),(1648,12550791341),(1650,101166680899729),(1653,8670987641971212140682),(1656,11611119761),(1661,1507361),(1663,6346436650215787995169),(1665,1135024762096869462),(1668,1067450430144184464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129405384511721 0x29e341870f003e 0x12940ce8bcb08a9 0x2e1a053c0a70167) (w 0xe2422a412b8b66 0x2762053c0a7094a 0x63600f805d08ce 0x13820cdc19d0e71)) (q (w 0x67457241a1960a 0x68211cc02f0427 0x9ae0ce850d0db6 0x682159c23904a9) (w 0x65c0d0c4e7186e 0xace15980a7814e 0x25ba160cc7d12e5 0x1be444585ef0a86))) (q (q (w 0xc5625c819d08aa 0x1bfc0cd805d0581 0x66e15980af0cce 0x66c0cb818d0d05) (w 0xacc05782a70856 0x7c11c8102815f 0x6641dc40af815e 0x70410589ec831b)) (q (w 0x66e2a08278832f 0x4c416f82e50019 0xb7c172800a84f3 0x1fa40c4800e8567) (w 0xb061938042801f 0xcc40f9829b0015 0x15540b0432d8666 0x12bc2518590882f)))) (q (q (q (w 0x118625183b288a3 0x1c6461d84170dd5 0x28840c1875d0632 0x175420b446982fa) (w 0x11ac61d882e88d7 0x288423486a10d5a 0x114423084a302fa 0x1186438869e88a3)) (q (w 0x17405785150dd1 0x192402740af8646 0x22d41e783cd1026 0x1bf4382870f1012) (w 0x1334081801f00ba 0xe6c20986d2809f 0x1743878809009e 0x9542668103003e))) (q (q (w 0x1c0a027c20f0e0e 0x2e1c37d804f015e 0xd34094404f8206 0x13e081801f009e) (w 0xe82057c94f00c5 0x2cac25785ef1896 0xc8c37d818f1032 0x2af437f412988fa)) (q (w 0x1742208129015e 0x2932094c02f0e06 0xf0c031814d0716 0xd0e0948343031e) (w 0x1b841a1832908f9 0xd0e1a1847c8743 0x12f424581950635 0xc8c39c86fb1032))))) (q (q (q (q (w 0xe84094802f031e 0x32c11a41298686 0x63e1878167052e 0x1bfa14bc5530e41) (w 0x2ee404805d0176 0x10a01fc03f0259 0x12945c8431b8aa2 0xd0e07784668647)) (q (w 0x1e1a1d0c07b12f5 0x24402143cd90f6 0x104e0c38684879f 0x11a60d981b70a6d) (w 0x224a178c2f10ce5 0x654420411f823e 0x4840a5845d00d6 0x3bc00181090222))) (q (q (w 0x424092889280d7 0xaca088c0ef0006 0x654088813700d2 0x1ac07780030212) (w 0x3bc0018109023e 0x56c02140698296 0x42648b8ca680d7 0x1c0a088c8970085)) (q (w 0x225c08fc0ef0582 0x4863ad875d0a9e 0x1c0c1938295079d 0x3bc3ad875d0a9e) (w 0x4941418b84824b 0x4940f98332824b 0x16cc01141258662 0x205405881728047)))) (q (q (q (w 0x1c0c19381111432 0x3bc3ad875d0a9e 0xcac0cb81250656 0xcbc088c12501de) (w 0x1d742a7846c824b 0x4941308b850eb6 0x1c0c1938111176a 0x153c08f411181de)) (q (w 0x8c09041258eba 0x4943ad40238222 0xffa011c02303a6 0x10cc20880c31416) (w 0x134044834d1426 0x192061c17902ea 0x196050817702ae 0x7405e85e10029))) (q (q (w 0x5e40bb80a30352 0x96c43188eb0482 0x108410384a6803b 0x192050c25b046e) (w 0x9f408a80150c42 0x804051817910c6 0x7419f8241148a 0x96c11b84210652)) (q (w 0x211a00ac0770142 0x59a00ec72b01fa 0x72032c9cb028e 0x175447140a18b66) (w 0x72051c33b067a 0x28c38940bd8206 0x4464d487348147 0x26c2d4813b0e5e)))))) (q (q (q (q (q (w 0x456398833d066e 0x155419281b90179 0x1b9408a87370e62 0x4863c6872c822b) (w 0x45605e81150145 0x18a088c0c70221 0x4540218125947e 0xeb443087310aa2)) (q (w 0x1cbc05e82a90146 0x1cbc2a881608147 0xcdc38981110e62 0x2f6398872f067a) (w 0x446398831b0e5d 0x246c26f83cb0f15 0x18c4d2821f0946 0xce419b81030552))) (q (q (w 0x48408a87290e62 0xce419b83270222 0x2f405187290e62 0x1bf200ec0a1003a) (w 0x1d8a00ec01d01de 0x7dc62f40a18136 0x18a051ca2f071a 0x7142a640bd954a)) (q (w 0x16dc27982f50a66 0x258c03182f70716 0x61c122411180c6 0x73c2d98772822b) (w 0x842db87110243 0x18c2e685fd042e 0x1d1a0abc2f70222 0x90c03b88790116)))) (q (q (q (w 0x840fe85f902ae 0x1f8c0d985fd042e 0x18c17b821b0b9a 0x48412141578222) (w 0x1c442fc87470116 0x85c01081fd0b6e 0xe342fe82f70222 0x4462e6806302ae)) (q (w 0xc62038c071198d 0xe0c090c451145a 0xe345ad85ef091e 0x444279815b0a62) (w 0x4820abc6f700c6 0x2dc1f58121891e 0x9c5ad818b0912 0x2fec0f0887917da))) (q (q (w 0x56c088824d049e 0xe343d8417384ca 0x29745f78120832f 0x2dcc12686bf17f6) (w 0x1fc334817304c6 0x1d40ab819716b6 0x16cc1d484f3168e 0x56c03b81110b6e)) (q (w 0x4862ea86f700c6 0x54e2448a5d02a5 0xe341b589050551 0x18c2fe8021196a) (w 0x4840abc0770baa 0x1b0c57588888243 0x1204188417380ee 0xd5c2f7843f0c9a))))) (q (q (q (q (w 0x65e031838d0222 0x1cf43a08a4f08a5 0x1ecc010808b1182 0x21cc21f834b006a) (w 0xe2c03b842b032e 0x2edc0b985b30b6e 0x17f4031838d0242 0x7740f6832e832f)) (q (w 0x17b20dcc03710da 0x71603b81b91232 0x7140e387c30619 0x65c21c85ef0c9a) (w 0x1dc2fe8bb702e6 0x2d142db838d0716 0x18c09085b30552 0x2f40dc41738222))) (q (q (w 0x72c65b40bd80ee 0x19ac07380b704d2 0x78203ac07500ee 0x1d401087b3038e) (w 0x1e441c080bd00eb 0xe3403b85fd087e 0x11ec403847f0b6e 0xaa45a28173095e)) (q (w 0xe2c08881210b66 0xdc403a40b780c6 0x201c05b835706ee 0x16dc5a28173095e) (w 0x4442fe85b30552 0xe341c5812100ee 0x76c154407580c6 0x2de3d98aeb16ee)))) (q (q (q (w 0x1f8c05b85b70371 0x18c03b812100ea 0x9e2d98027006a 0xd621d835711d9) (w 0xf41a4840111d9 0xaa45448035006e 0x19ac08880270b66 0x1f8c05b802110f2)) (q (w 0x18c03b812100ea 0x1d43f184690bfa 0x11a2013c0630242 0x1ecc44440358fc6) (w 0x303c03b81b10d86 0x18c2fe8035071a 0x115c08a4035804e 0x29e4247831900eb))) (q (q (w 0x33c08084871042 0x31c33286bf0812 0xd405bc1110baa 0x242411a4035804e) (w 0x41c002830d017b 0x33e0888035004e 0x39e031854318cd 0x18c067847f12c5)) (q (w 0x11444f58c2a819f 0x8407681110946 0xcc46485fd0062 0x4e403b8027006a) (w 0xdba018c063029a 0x33c01885ef087a 0xd401988c90222 0xc603b8063004e))))))) (q (q (q (q (q (q (w 0x20ea067c3eb09bd 0xc401383110a5a 0x299c187411580c6 0xc40c585a90bd6) (w 0x1f3a018c1150222 0x1d208ac01d0b32 0x33a03ac01d0926 0x1d438c84a3017e)) (q (w 0xd243348367022a 0x1a840c5894b00fe 0x2fb41e18a7916b6 0x199435e871b02b6) (w 0x4144648031018e 0xd400881070066 0x4442ea8063004e 0x8644b1402780ee))) (q (q (w 0x18c013839302ae 0x86c0a883108063 0x9e03180270062 0x1faa018c38d00c1) (w 0x1b3c00f40358382 0x246a03ac34b06b6 0x5c3b940bf92ba 0x110410783cb081e)) (q (w 0x138427187470692 0xb1c4ae82f71286 0x1d8c33d8071094a 0x5f436e8187030a) (w 0x5e663801d0eae 0x6143b183ef0cf5 0x5e00b8cc7030e 0x7a038c23707e9)))) (q (q (q (w 0x41e07e80cf8b66 0x12a08ac0ef1655 0x69c082856d07f2 0x29ac14f814f0366) (w 0x2c94187830d01ae 0x99413085891842 0x17f45da832f16d2 0x46425d812913f2)) (q (w 0x16cc07783270552 0x12e26681151032 0x2da4058829d05b9 0x206407783790416) (w 0x1c0c2588c168163 0x4640588bb50096 0xc9c09485b30552 0x212c08a80ef1032))) (q (q (w 0x40c233404b8686 0x10c025c04b01de 0x4f206bcb370163 0x13a45714115833e) (w 0x12208cc2bf11f2 0x4863ae842b1142 0x19d2094cb1902e9 0x60c0c0875d0d8e)) (q (w 0x195a09ec6ad132a 0x196c3a841578b66 0x4f40cbc5b302e7 0x9cc35682990272) (w 0x1c2c0a781470e42 0x69e37b8042827b 0x158c29b41b18096 0x195c3c7838d0373))))) (q (q (q (q (w 0x1c8413986f70272 0xaa4077870b029e 0x53c39086f702c2 0x4e408181728383) (w 0x5ce0e080ef0e16 0x6043ae85150ce9 0x70635689950306 0x83a0b9c14702e6)) (q (w 0x4f60b985b5027a 0x7040c384a50eb9 0x92416d839e82e7 0x7160818751027a) (w 0x71e00e869d07b1 0x4dc0f9822f18f5 0x11405c80b515b2 0x37c0e386750326))) (q (q (w 0x110c03b8b191396 0x9140bc81750796 0x123c3b386d104fa 0x3f40258a7b0e42) (w 0x121c493875d038a 0x40c3a88275027a 0x307435640b58e16 0x4f424380b5094a)) (q (w 0x40c3a8872104ea 0x11440540b58e16 0x29ec06f81890cea 0x272c25286910eba) (w 0x2d40be81c102e6 0x9d409e8487124e 0xb946788c7a816b 0x37c0cc813705be)))) (q (q (q (w 0x1b43fe40b9808a 0xb94093885918f6 0xcd2036c19905be 0x2e40368bd510b2) (w 0x1b60cc80df008a 0x2e607e8173073d 0x1b433a818905e5 0x123c4e580b90d22)) (q (w 0x1d4413a813d090e 0x1b608182d90eba 0x49e35681c110e1 0x1d4407e872100da) (w 0x70460e406d8206 0x1b439084a50d5a 0x1d4413a813d090e 0x123c1cd406d8206))) (q (q (w 0x10340104137890e 0x1c2c05a806c82e7 0x14bc0ec406d83c6 0x1234036800503f2) (w 0x2d6004813d04ea 0x2d40ec820f09e1 0x9d4036800503f2 0x8fa036c009027a)) (q (w 0x1d7205ac4310762 0x2f3c3c088210d96 0x1d0439086ad1632 0x22540ca804b0cea) (w 0x1ab20e2c13d000a 0x64e0be819310e2 0x4b40228065024d 0x2457380cb0326)))))) (q (q (q (q (q (w 0x9b40e280fd000a 0x140048ae70196 0x70c385872101b2 0x3bc0368287052a) (w 0x26cc3bf412d8ea2 0x1bdc058878f0b4e 0x1c2c124804b0d22 0x4b43a8806d04da)) (q (w 0x10c2da878e825b 0x12c096806d0dee 0x64e2d9878e825b 0x1b437b812d0086) (w 0x55c021412d8096 0x4b446c806d0dee 0x10e02580d9027a 0x195c02581a700d9))) (q (q (w 0x69e09e80d911b2 0x2e434881950261 0x12942d3875d05b2 0x249c39081270ea2) (w 0x16d438580fd090e 0x16d414382950ea2 0x2457380cb034e 0x36409e812d000a)) (q (w 0x116a021c04300da 0x2e609e88d90096 0x93c1df89f70a15 0x462065c26103ae) (w 0xe14065876d0cae 0x2e46708c7b0eea 0x10c13d815f091a 0x36409e88d903fe)))) (q (q (q (w 0x19342f540b980da 0x22442e940cb8622 0x2694453802103fa 0x1db41548a6f0196) (w 0x1c2c246806d0b66 0x2405c8b5104fe 0x12c021813d01b2 0x2d4410b81728233)) (q (w 0x12c09e80d90012 0x2c2093c13d0622 0x2e4093412d97ee 0x26c4cc41278086) (w 0x1b40218119024e 0x101c065848c8233 0x32e09e806d1332 0x266406584090135))) (q (q (w 0x29ac0e040cb80da 0x26b42d383f4824f 0x12c09e81190196 0x57e02582ba8197) (w 0x1dc0b9c12713ad 0x57c3b641a795d2 0x1b406587750b4e 0x69e09e81a68197)) (q (w 0x11042d38c8f05b1 0xfe4202847b1362 0xf1a0e3c751038b 0xc8c3f681c11156) (w 0x9f421a89d68397 0x123c0e5875d024e 0x24ac06582d8824f 0x49c1a583530862))))) (q (q (q (q (w 0x3f40d381c7121a 0x109408c870b0ea2 0x32e48683870692 0x169c1a981cb05b1) (w 0x1c2c07e84310196 0x49a065c90d0ea2 0x2434065834b0172 0x1c2c0e2870b0ea2)) (q (w 0x3640d340b98ea2 0x1d4409e80b9091a 0x292467540b98e16 0xfe403686f70012) (w 0x1b4203845a8197 0x195c0c8412791b2 0x1c84036813d11b2 0x69e09e8add0b6a))) (q (q (w 0x12c03686f708b5 0x71406588d8838b 0x1b43908273027a 0x4cc1be83c08197) (w 0x48424b82c31756 0x25433a8189107a 0x272c2528ae90eba 0x1db2090c2a308f6)) (q (w 0x15843ae41338a16 0x10243a889d70312 0x2a7c34841c58cea 0x3f433a81c50096) (w 0x195a0e2c4090ea2 0x72e04a8bf1058a 0x71409081c113ad 0x34c2048751019a)))) (q (q (q (w 0x34e09e84050396 0x2072090c47b15d1 0xf1c158837b0392 0x12241c3834906a6) (w 0x1dc5f886570242 0x4f407e840501a6 0x34e02584090ea2 0x13a40e4837b0265)) (q (w 0xd2c2b982b1078e 0x1d441fc80fd0866 0x36404887750812 0x1b409e8bf103fe) (w 0x2ce43b641338096 0xfe4099870b0b6a 0x2fc406c80910eea 0xe1c1a4806d027a))) (q (q (w 0xaec3b64133880a 0x2fc43ba85b5038b 0x12c03b806d027a 0x22dc0e3876c8397) (w 0x9cc390831303fa 0xe1409981cb0e16 0x2fc43ba80d90812 0x1224036813d00ee)) (q (w 0x48609e80770242 0x1bdc13980d30161 0x3bc385806d0e42 0x484077870b02e6) (w 0x34e204875101b2 0x1b2090c8ab17e1 0x4ce204840506c2 0x1c2c09980d30195)))))))) (q (q (q (q (q (q (q (w 0x4f409380cb81de 0x240403640d38096 0x37c34880f10e42 0x4f4065804301b6) (w 0x2ed42b88c7a824f 0x49c16182cd0efe 0x36c07080df0d22 0x34c02180cb027a)) (q (w 0xb342d4877e8087 0x10c1518691021a 0x3b448082c31126 0x10e390806d0086) (w 0x582069c6570161 0x236420381970cae 0x10c0e08b190e42 0x10e036813d0196))) (q (q (w 0x10c38580cb034d 0x1dd405c81c48087 0x32c46c804315ba 0x10e025806d027a) (w 0x1dd403685b30389 0x10c065813d11b2 0x26c0fa40438096 0x364036890d084a)) (q (w 0x299a05cc27b0232 0x2e45db84250b52 0x2e609e830f0232 0x16d4390878f0321) (w 0x1b405c81b08197 0x10c065806c81b3 0x12c20c40db8172 0x31cc0e0812881c3)))) (q (q (q (w 0x4f406d870b01fa 0x36e02587510172 0x3bc38580b50b19 0x1a4445080f3030e) (w 0x2d63ae87510e82 0xb6402185a70f1d 0x8fc1d7843081e7 0xb7c63d410d81fa)) (q (w 0x232c0e0411985ca 0x994125820d0232 0x3cc08681890cea 0x1d743a887410392) (w 0x841dd80db016a 0x12c02180d917ee 0x1c8413980fd0562 0x12c03680b90ea2))) (q (q (w 0x2d4065870a816b 0x1b603680b90086 0x10c036819301b1 0x2d60258c2280db) (w 0x5d205cc8911225 0x12c11e40cb8096 0x36e025817881b3 0x5ea079c04b02ed)) (q (w 0x12c157410d8096 0x49e02582b08233 0x219a094c04b12b1 0x12c4f541338096) (w 0x5ce0258a30827b 0x186a0bac01d0c31 0x741a04177803a 0x5ee00e881282f3))))) (q (q (q (q (w 0x82000c01d0001 0x744ff40218096 0x65e02589d88327 0x16620d3c04b113d) (w 0x12c45641b1803a 0x71e00e8490838b 0x3020e5c01d0405 0x12c47040c1803a)) (q (w 0x78602586de83af 0x1c020f6c01d0e95 0x12c41941f38096 0x3e602580f883eb) (w 0xfd20fbc04b07e5 0x12c1b642018096 0x81e00e869c8407 0x572106c04b0555))) (q (q (w 0x12c3ff415d8096 0x87e02582928433 0xbc2035c04b00d5 0x12c061422f8096) (w 0x12c038401d803a 0x1c609c80ca8097 0x192a061cb150041 0x25c325423d80da)) (q (w 0x1a600480688483 0x7ca121c0ef0d11 0x24741d241f381de 0x78c1c780090856) (w 0x96e56880b08493 0x16d412485b704ad 0x98e1c78ae88493 0x2414001805f1561)))) (q (q (q (w 0x2ba41248097071e 0x2ba213fc097071e 0x185455785090fba 0xe3c001809704fe) (w 0x9fe07e8a84812f 0x2c2143c54f0d55 0x18c05842938b9e 0x8214cc84d052b)) (q (w 0xd643ac40e981d2 0xa7e031804a853b 0x15f214ec29d0cdd 0x804151c3750312) (w 0xecc12c805b0622 0x5f41318053011e 0x107455c4259812e 0x12140b2845504d6))) (q (q (w 0x14c1c781a1094a 0x14e12c817d04c6 0x15843f684a100f5 0x964029897b00f7) (w 0x83a029c263011e 0xe3c0048053074a 0xaa41b5825a80a7 0xecc188815b0b66)) (q (w 0x16c04780970042 0xe3c029806104c6 0x1fb425083a080b7 0x5c42714165894a) (w 0x14c02d8165090a 0x98c047838f02fa 0x11c45c380da80a7 0x139412180da80b7)))))) (q (q (q (q (q (w 0x98c03b805300b6 0x18ac49587ed0492 0x59610e807280b7 0x24ac3f6891500b5) (w 0xa7a02dc38f0c56 0x25c01082a900e6 0x5c62d9838f00c2 0x1c2c38483df0029)) (q (w 0x98c04788ab0cce 0x9240b8801f00a6 0x1dc50380970042 0x7c02d805304c6) (w 0x12340b2824902e2 0xe3c0b88009074a 0xe3c4b18c06802b 0x14e00a805900be))) (q (q (w 0x1c2438580250df5 0x40c00f80cb01fa 0x540a880530272 0x57c38e40258492) (w 0x1c7a02dcb7107b6 0x945b8805b02c2 0x14c04b802115a2 0x2472012c01502a2)) (q (w 0x1c7a047c0150206 0x23c5b8841700b6 0x8402980250382 0x540a8814b012e) (w 0x60c1f48718804b 0x58403e86a10cd2 0x1fbc38c40539226 0x39c350894f0306)))) (q (q (q (w 0x14c2ea8b7105ee 0xf140a8805f0272 0x52c0e0855502fa 0x17407e80970042) (w 0xe3c0128905003e 0x14e124801500b2 0x14c02dc20f0049 0x201c15285ec80a7)) (q (w 0x24143c9800911da 0x16c02c838f004a 0x318c388405f802a 0x845bd869f0df6) (w 0x25c5b8805f0cb6 0x14c0a8814b0272 0x94482801f00b6 0x92400a8059071e))) (q (q (w 0x14c281807280a7 0x5402c80250792 0x31744994015871e 0x297400a81b7002a) (w 0x14e06380b0804b 0x1aca02cc1cd090d 0x115202dc1810426 0x19ec0c086b30966)) (q (w 0x19ea02fc96f0a2a 0xd2424e896f00b6 0x5743c0405b80be 0xc1202fc7ad0e8e) (w 0x19ec00b805f07d6 0x16c34b8185198e 0x27c2148b4c80b7 0x4f202fc75707a6))))) (q (q (q (q (w 0x1dc07940738272 0x317c1c68024811f 0x1b0c2a9864a812f 0x39e0c48674813f) (w 0x2f5440284c3173d 0xb7c1728b9e827b 0x5f40c4813c82bb 0x155401084cd08ea)) (q (w 0xfe44b340e781ce 0x39e0738ca082bf 0x9cc0e480fd024d 0x5c62d9825682cb) (w 0x2c20d0c3d10419 0x1d5417a41cd8b9a 0x99412e8cfe841b 0x84e0be84c30666))) (q (q (w 0x23620c6c14d0319 0x1aa121c409028e 0x61c140406b85de 0x2ac3454249899a) (w 0x2d3c25280548157 0xcc41308b9f0536 0x5f440281850666 0x16ac4bd82490156)) (q (w 0x58a02ac17d0bbe 0x1fa2055c067065a 0x2e1462480ab18ae 0x14420c2c26704d2) (w 0x14077814d05ae 0x6161f781850206 0x61438c806b0205 0x2a4c1f7875d0aaa)))) (q (q (q (w 0x154010824902fa 0x1ac495859080d7 0x92622f84d2830b 0x5f40c280bf09c1) (w 0x1ae03585910492 0x1ac23a84a512f5 0x13640888320817f 0x138c48d839d025a)) (q (w 0x11d405980bf09c2 0x154010806b12f6 0x118c572405582fa 0x1acc10186ac80d7) (w 0x19a44e0820c8167 0x60433c867b1022 0x2cc05fc0ef02fa 0x1384251848f0b52))) (q (q (w 0x5f402a806b08c6 0x31ac070406b8206 0x118c08181110b66 0x118c03584e10946) (w 0x152035c17d00aa 0x1520c2c17d157e 0x4144d04203994a 0x6fc0a480aa841b)) (q (w 0x2ae16f80e3041a 0x5f4055896514d5 0x1541018267030a 0x3413d82508157) (w 0x61402a80ab028a 0x192055c20304ce 0x196071885d008a 0x6fc033814b02c5))))))) (q (q (q (q (q (q (w 0xb7c071820d00ca 0x2c8c235810280cb 0x154055806510b2 0x84133818502fa) (w 0x2e12032c20304ca 0x2b12033cc6f0306 0x1545eb806702fa 0x19a032c06b00ca)) (q (w 0x113c3ad4067958a 0x58e0e481268157 0x15403282df19f5 0x15403588bd00cb) (w 0x200401f8006830b 0x1a4007403f820a 0x1941d980550202 0x51c007406980d6))) (q (q (w 0xd22080c3b30296 0x4bc020802910d6 0x41401f806f08ba 0x5f40b3816b0202) (w 0x1ac03283b300aa 0x4145a14029830a 0x3214159403f88ca 0x10fc2048333001e)) (q (w 0x404098812f06ee 0x12b4232803f00d2 0xecc02a817d1396 0xa6014806b00ca) (w 0x3e003800b001d 0xfe3b181890cf5 0x1ac03288930765 0x4cc081406980aa)))) (q (q (q (w 0x1942d482d101ce 0xd542ed406f80d6 0x1bc27982830666 0x61406f82e5001e) (w 0x1ac03283b30bb2 0x154014806902fa 0x1742d9829c8053 0x1ac3ae806501de)) (q (w 0x1ac0c2817d101a 0xb946848c7480d3 0x84c0be83310666 0xa401f83b300d2) (w 0xa602a806b00ca 0x49a01fc3bb0161 0x1b404f405583ca 0x2f5c49440658aa6))) (q (q (w 0x19cc3478cf117aa 0x13340558189030e 0x40c0ab829480d3 0x1d3c034865a80d7) (w 0x1be077870900d6 0x17bc11983ab0a95 0x4fc355819502d2 0x2ae38f806f0272)) (q (w 0x3f405584af0989 0x1c2438f806b0e9e 0x66c0bc40ab81de 0xb4c3138637062e) (w 0xa3c14882888203 0x110c21741018202 0x1114122410587f6 0x4be035874f00d2))))) (q (q (q (q (w 0x44c09780550201 0x9cc055877b020a 0x1d3c07e80630e3e 0x1d94077870900d6) (w 0x1ac3a7839b0d9a 0x1c7c139883d00d2 0x1ac3a780ef0e12 0x40608a802080ab)) (q (w 0x64c10380870ce6 0x1b3422281ed02f6 0x1d3c07e80690eca 0x44e077870900d6) (w 0x8fc1b4801b0c7d 0x1a4089865a8037 0x111c3bc80ef0e12 0x1c7c082806b0e9e))) (q (q (w 0x1d3c077870901fa 0x1dec02a849500d6 0x6c21841058156 0x41432d81431362) (w 0x1ac3a780fd00d2 0x1c2438f87650d9a 0x1dec02a849501de 0x1d3c03489d70156)) (q (w 0x6e077870900d6 0x49a02ac3d70ee9 0x3f44eb80198032 0x79c35581b11062) (w 0x1a436684470ef2 0x6c3a780ef0e12 0x914037813900d6 0x1a412240ab80d2)))) (q (q (q (w 0x7b402a827c820b 0x1a43b280ab020a 0x63a02ac06b0e9e 0x123c24c86ab032a) (w 0x1dec037813900aa 0x1ac077801b0136 0x24a417f82208037 0xc440b4822b00ae)) (q (w 0x654535814d03de 0x130c3e5892880ab 0x64c0654057832a 0xd240088367038e) (w 0x1cfc1c783870caa 0x15c0108b150912 0x59c07180e501be 0x3f403487650d9a))) (q (q (w 0x3bc384806b0e9e 0x1aac02a871f032a 0x1c400d848f0932 0x1ac3a780fd00d2) (w 0xe7a008c0ef0e12 0x3f4034806f0272 0x1de422380ef0e12 0x443bd801b05d2)) (q (w 0x46035874f091e 0x111c3bc801b04a9 0x41200dc06b0e9e 0x1eea008c01b0022) (w 0x115c3bc84cd0b52 0x49a00dc0110d1e 0x15606d807705f6 0xa5202bcb370529)))))) (q (q (q (q (q (w 0x9542d3806b8cae 0x1dac0f0877480df 0x16cc03787790157 0x38e0dd871e81bf) (w 0x1c24008810f0d1d 0x53408b40e581de 0xfe4243813901c6 0x37c3a784cd01ca)) (q (w 0x1a3c0378779041e 0x112c07787090022 0x1de4055801b00d2 0x3d4446401b80de) (w 0x4434782cd0e9e 0x24413680ef0e12 0x18c03787790206 0x12bc1db40118036))) (q (q (w 0x36200dc0630212 0x82037c1e903ca 0x82c01040ab99c2 0x37e166883c81b3) (w 0x3961e180e38836 0x8207ac4af0d4d 0x1dc06d4105954a 0x43e58986908213)) (q (w 0xd6077825d0069 0x18ba089cb770041 0x244a08ac1d102ea 0x18b400080850286) (w 0x240409382cb03a2 0x19f4058400184e6 0x3e006800e810b 0x1bfa08bc2870d59)))) (q (q (q (w 0x194a027c0fd009e 0x82097c4eb02ee 0x29943424131849a 0x52e2d982228267) (w 0x9020abc2390d3d 0x1cc02441678132 0x128c65e8c8e8093 0x24ac3f68aac82d7)) (q (w 0xd4c1f383c082ef 0x2640ed88b082f3 0x616081825682f7 0xb120c7c2f9024d) (w 0x2e6c2444193812a 0x1c620cdc139027e 0x196c12b41b18322 0x17e02f867a8377))) (q (q (w 0x95a0e3c94f02d5 0x2dbc35341d193ae 0x128c07a41e19042 0x2c5c41b86ac81eb) (w 0x61607e818483cf 0x6ea0f4cbc51169 0xf2c04b41bb8206 0x25e1cd88b5091e)) (q (w 0x2fc413a80990ca1 0x13a0f6c01511b2 0x2a220f7c01d03c6 0x1e1a101c9bb0452) (w 0x243a103c7250ba2 0x64438a42038406 0x7940d481148417 0x79601380da822b))))) (q (q (q (q (w 0xbdc13880e30d09 0x95c0c887250162 0x34415340e38b66 0x1bec34f844d03e6) (w 0x38c11c802f0dfe 0x42c653402f81de 0x24ec09c8c7281a3 0xbc10740e38196)) (q (w 0x8c010402f8b4e 0x9945618b268217 0x7ce0cf84c3100a 0x5c20d8c02f0361) (w 0x4023417181fa 0x49c0e481a9049e 0x1fc04481410042 0x36c0658b1500ee))) (q (q (w 0x1162000c4fb04e6 0x75c072810f03e6 0x3bc2d982570446 0x405880c30e4a) (w 0x82c01781b102e2 0x440e94001841e 0x197c0ca813c805f 0x60298000808f)) (q (w 0x24040a08115024d 0x420a408984e6 0x8fa000c20f01de 0x1972061c0db086a) (w 0x1a140d184e70fda 0x9cc0e48725038a 0x2fc401180551162 0x36c06580770272)))) (q (q (q (w 0xbb40e340e5802a 0x43e17b831900c6 0x30a072c0e504ad 0x9cc0a580c380ea) (w 0x1dc09c8bf100aa 0x133400a80db0196 0x16cc00080ef01ca 0x68c167405582e2)) (q (w 0x39622080dd11a2 0x39403a87c9045d 0x1f409c8bf1023e 0x3bc06d80cb00ee) (w 0x840b885b30002 0x16cc000810f00aa 0xa3c31c82d281cb 0x1b64180806f0396))) (q (q (w 0x9cc4808141040a 0x95c11184470892 0x2fc400880c3099a 0x36c06580770272) (w 0x5c42d9800101de 0x14c07280550042 0x14e0d188d08003 0x83c00080ef0829)) (q (w 0x25c0778a850003 0x156077870f04ae 0x594458406f83a2 0x5400884210187) (w 0x1cc5f840e58002 0x3f4037807701ca 0x118202ac25700aa 0x1c0c02980a70256))))))))) (q (q (q (q (q (q (q (q (w 0x1de2029c0ef0712 0x275c029406f87c2 0x1ce000805504ae 0x14c00a80c31099) (w 0x15412b80770002 0x29045f8407380e6 0x14c03989d700ee 0x83c12b800100aa)) (q (w 0x15625a800080a7 0x5dc4a7845502a5 0xe3404b8719184a 0x83c12b801500aa) (w 0x14e2d980530e4a 0x15603b8163049d 0x290a039c1430111 0x154c3ae408981de))) (q (q (w 0x6403940a78e76 0x275c32d80fd04e6 0x6612b808917ee 0x64039c2970e29) (w 0x16cc029800109f6 0x1f92000c5a7041e 0x5e446483a30126 0x32240c4866900ea)) (q (w 0xe3402e814b0e32 0x30944a788d08033 0x62029c02902fa 0x24c18e40758322) (w 0x10c3ae864b01ce 0x5402980750aaa 0xa64010800101de 0x313c12640758b4e)))) (q (q (q (w 0x64c13280950952 0x6240bd86690fca 0x1c6400c84131912 0x40be80ef0322) (w 0x2baa00cc01500ea 0x1a404a854f0086 0x54011817b01ce 0x9425784508047)) (q (w 0x8c1c682b70a3a 0x33428040238052 0x5e446c893708ea 0x272c0a3835313be) (w 0x10e4c0838d02fa 0x97c0c9842704f1 0x16441d980950f3e 0x940db89810086))) (q (q (w 0x5f40ff838d0a3a 0x169c00c4043802a 0x1d400080430046 0x6402982948033) (w 0x51c5e440238002 0x5fc28a868e8087 0x1954021811711ae 0x5f40bd823d0a9e)) (q (w 0x400c801500ea 0x400c80530046 0x3c1328b268033 0x5f44028bd50986) (w 0x8e04a8c58801f 0x6d203ac1810165 0x56c0b940898032 0x1c5439087191912))))) (q (q (q (q (w 0x30e00c80010112 0x62420981f30cd1 0x40c880cd8e32 0x1a8c007868681cb) (w 0x23404f806d0aa6 0x60c0c382650c6a 0x39405383bb01ce 0x30c01080190002)) (q (w 0x30e00c812c814f 0x1a84138817f14f1 0x30c072c15b05ee 0x22604480a70002) (w 0x27c032804307f9 0x99428a8635011a 0xfc2021c3bb02fa 0x25ea032c4e31286))) (q (q (w 0x128c25280b3017e 0x30940218065091e 0x6441dd802902fa 0x405380890042) (w 0x2c2021c5a70032 0x10c039817d0732 0x60008019014e 0xba00cc0690eb5)) (q (w 0xbf44d3402f8bae 0x10e01483a701fa 0x1d6a000c001041d 0xbc05840118022) (w 0x2ac2017c0010cae 0x95a034c3c9099e 0x26431e82430242 0x2c43c7801517e2)))) (q (q (q (w 0x407787071092 0x17b2039c139005e 0x12bc5b78bd515ae 0x2fc2044c6b10d2a) (w 0x15443c7806d02ce 0x409c80730162 0x9cc0dc4073805e 0x95a046c38d0552)) (q (w 0x9543e28103012e 0x455a878f011a 0xbc03986ef01de 0x270a039c0010162) (w 0x31c1e68207012e 0x30543a2408d84ae 0x17b2044c1ed0112 0x12bc5b7809f8542))) (q (q (w 0x22404b81e7014f 0x95c09c80c7011a 0x2c6405387808113 0xbc09c81030112) (w 0x4fc03985d10baa 0x3d404f81e08113 0x224046c1390afa 0x22603985d5027e)) (q (w 0x1c3c12b809703d1 0x2240dd87030206 0x3bc03985d5018e 0x293c0934073805e) (w 0x403982008113 0x29e0d7812e813f 0x1f6205fc7950321 0x36c0458c01095e)))))) (q (q (q (q (q (w 0x148402c80610062 0x275c045808880b3 0x25c0cd820680c3 0x16412b8061071a) (w 0xbf409f8139018e 0x1d6202cc5d5030a 0xbf40c280591336 0x17540c240598baa)) (q (w 0x3bc02c80cb013e 0x40398021005e 0x13c58a4059813e 0x40c12b80970dfe) (w 0x31c02c87030e1e 0x1cc010809f0baa 0x185202cc02f01de 0x99404a838d0b3a))) (q (q (w 0x584030c0e70f1e 0x1cf2039c0bf0052 0x10ca044c76d02e6 0x18541a58bed02be) (w 0xe345f883d51192 0x403080b0812b 0x18602c8029005e 0x27e0e7818f0ba5)) (q (w 0x6da044c0010111 0x2fc446c809304ea 0x19c4044836b002a 0x3f409c816d013e) (w 0x1cc0c4805d074e 0xa40308021005e 0x22600080ef00b2 0x13fc0f5850f05a5)))) (q (q (q (w 0x9bc0e580a70c72 0x293c093811901f2 0x3bc05c873d0d82 0x244c041808717c6) (w 0x244c03b809501fa 0x18401087950112 0xbc290818700e6 0xa41d380fd0002)) (q (w 0x186077805900ba 0x403086ef0161 0x16ac02383b280c3 0x11e02c81870312) (w 0x188c6218bd71759 0x190c42488db095e 0x84021899b0c06 0x5f40008189008e))) (q (q (w 0x17401483a701fa 0xbf402c813901de 0x175409f808d00c2 0x3c1d9404380c2) (w 0xd22007c5ab08ea 0x150c03b866b07aa 0xa8c63a810d044e 0xa41d380fd0766)) (q (w 0x8402180ef00ba 0xbc03085d5001e 0x2f5c4f2404780b2 0xae45c583b71502) (w 0x300434386a3095e 0xd24205836480e7 0x1e74041c3d51192 0x43403b808b00e6))))) (q (q (q (q (w 0x40c18187008e 0x17401483a701fa 0x3c010804301de 0xbc02c80610baa) (w 0x2e641f18082808f 0x43403b8c2b00fa 0x10c0078021008e 0x17407e80610baa)) (q (w 0xbc02c8029074e 0x75a007c00101de 0xbe338873d030a 0x95a021c05501b5) (w 0x432023c103009e 0xa34060404f9802 0x73c04381270232 0x4042404d809a))) (q (q (w 0x5d41044055801e 0x174c4668051044a 0x86407b80fb02de 0x283406d40518042) (w 0xd4459e40598196 0x260c40386bf015e 0xe441c6815305aa 0x186154815b05ee)) (q (w 0x3b407e82570206 0x3c07786fb0002 0xb5405b407380aa 0xe4404b825700c2) (w 0x18606387250552 0x25c12b80710061 0x1c9438c807300c2 0x40078055018e)))) (q (q (q (w 0x70c01c81aa8063 0x22140ef80eb033e 0xd2435f80411002 0x10dc20484010876) (w 0x9c4c281a11512 0x17e4154815b05ee 0x1c544cb8685006a 0x31c39287210062)) (q (w 0x1c64000871d00aa 0x1bec07e825701da 0x95c08180ef001e 0x3c07786fb01fa) (w 0x3bc0f2828a8073 0x10602a80c70002 0x40c12b82231779 0xc438a80390082))) (q (q (w 0x31c000871d0e32 0x4da018c00f00aa 0xa1412b827501aa 0x18c04880130206) (w 0x1c640778031194e 0x3c02a80c70e4a 0x67c02281de8027 0x10242008af30692)) (q (w 0xea40d0894508ba 0x56c013836b0e2a 0x1c842fc87190552 0x4c01081cf00aa) (w 0x95c07680010e3a 0x1bec078868501fa 0x3c170800f01de 0xe6154836a8063))))))) (q (q (q (q (q (q (w 0x36a020c98706d5 0xe4022c0cb009a 0x1c5201cc71d0042 0x840188039162a) (w 0x3c07786fb0026 0x3f402240318002 0xc4031810304ae 0x438e80130042)) (q (w 0x154077800f0df6 0xc600780cc8027 0xc401081cf0081 0x1c74390850f0bf2) (w 0x1bec06387250002 0x154007801301de 0xc447e87148063 0x31c39280010e3a))) (q (q (w 0x1bec01483a701fa 0x3c38c801301de 0xae4142403180aa 0x329c048801b095e) (w 0x4c644815b0062 0x154007871901de 0x95c23188d0801f 0x3c07e80ff0846)) (q (w 0x4e02c80ef0df6 0x130c01a89c11645 0x1bec07f84230002 0x1484028800f01de) (w 0x1bec000871d0d7a 0x69461d401b81de 0x2c540eb80210cd2 0x3c00987150036)))) (q (q (q (w 0x19a403f858a8027 0x438e800f0a2a 0x95c09987248037 0x40c12b834d0036) (w 0x3bc37d80010e3a 0x2754517401b818e 0xc61c6853102d6 0xc4378897f0515)) (q (w 0xaa400780ef071a 0x2e1c08440318002 0x3bc5018c830106 0x3c01881030002) (w 0x1e3c0c880128063 0x3bc02380010062 0x75c33040398062 0xb0c198819d0d46))) (q (q (w 0x9cc021890104ca 0x4fc0ab80cb027e 0x3bc07180cb0042 0x1a6400e4041801e) (w 0x2f24017801d8d46 0x4e400781a30a2a 0x203a017c0010196 0x95c0178c73003a)) (q (w 0x32c09c813f0206 0x76020800f0002 0x1bfc08181ef04ad 0x10400e87070d72) (w 0xc401c800101de 0x30fc4a840138026 0x7625184e11286 0x3bc25c83b70629))))) (q (q (q (q (w 0x2344501894e805f 0x5f400780010063 0x38201cc0130052 0x20d40ae40418002) (w 0x25ec19884c305be 0x10e0be84e1094a 0x229a01cc0390081 0x149c5ea84c3138e)) (q (w 0x1c52020c255005e 0x16a00dc0390036 0x24f400d85d1003a 0xc41cc80c70a2a) (w 0x3c009817d0052 0x6b200dc0390002 0x14c2020c4a50082 0x138c101821d0fee))) (q (q (w 0x25bc250890f0716 0x6c021804112f6 0xe406380350732 0x4c0be80290062) (w 0x39200dc001001e 0xe4009800f0baa 0xbc09c804e806b 0x1741d380fd18e6)) (q (w 0xc401c80c701de 0x3c009817d0052 0xb8a017c0350002 0xbc00e83b502fe) (w 0x4c014817d001e 0x212200ec039018e 0x32ec08682fd1336 0x1454335802f0382)))) (q (q (q (w 0xc400d8021003a 0x3f4000817d001e 0x4c02e8029074e 0xef2009c03901de) (w 0x194220839d14e2 0x6e07784e109c6 0x4c00780d101a5 0x1e02000c00101de)) (q (w 0x3e33d83cd10c6 0x772009c2650041 0x85c010401d846e 0xc604c8020805f) (w 0x8201ac1db0041 0x92c010403983aa 0x10e11b82208083 0x1e52023c2150041))) (q (q (w 0x984010404d846e 0x14611b884c809f 0x8202ac88f0041 0x2bac0104059910e) (w 0x18658f802080b7 0x82032ca370041 0x210c010407183e2 0x1f6596802080e7)) (q (w 0x8203fc2371965 0xd1c0104083863e 0x21e61d8020810b 0x82044c2370c81) (w 0x26b4010408d94aa 0xb611b802c812b 0x8204cc6ed0041 0x16ac010409f8b0e)))))) (q (q (q (q (q (w 0x2be1fb8020814f 0x8205bc11b0041 0x1e401040b9934a 0x2fe3db802080f3) (w 0x3a2060c1250041 0x1a401040c3846e 0x86011802080d3 0x92011c029074d)) (q (w 0x961c680a3144a 0x2c2051ca41003d 0x91c243405180a2 0x1a8c3da8746818f) (w 0x17c3b940cb8e76 0x336177800080bf 0xc3406a847f0179 0x2f629b80010622))) (q (q (w 0x401782a90172 0x4081809a81a3 0x2541c9830681ab 0x10403e8039015e) (w 0x2ac1f286b5009e 0x35400080b9005e 0x106077803981a2 0x6da04ac02701e5)) (q (w 0x1a415681130062 0x401780b7071a 0xe3408982a903c6 0x29c65040af8002) (w 0x2de50e8000814f 0x2068c3110001 0x84400040e184f6 0x39610d800081c7)))) (q (q (q (w 0x2017c02f0001 0x54400040e783f2 0x3ae0a7800081d3 0x2078c14d0001) (w 0x52400040f58612 0x3e60a2800081ef 0x207dc30f0001 0x11c00040d981b2)) (q (w 0x3fe1568000808f 0x2084ca6f0001 0x2e44000410d921a 0x4564408000821f) (w 0x208bcb490001 0x2aa40004119981e 0x1ce03980008237 0x203ec07d0001))) (q (q (w 0x20c000411f971e 0x21604280008107 0x2090c35d0001 0x414000412585ea) (w 0x49e3718000820b 0x2055c0ab0001 0x76400041138226 0x4be48b80008257)) (q (w 0x2099c3b90001 0xf74000413d885a 0x5061f28000827f 0x205cc0b90001) (w 0x26c000414394d6 0x1e603c80008137 0x205fc0bf0001 0x304000413b8276))))) (q (q (q (q (w 0x28605080008183 0x112000c18d0001 0x1640464045819a 0x196c09c80d080b3) (w 0x336020806a811b 0x3520a2c04101a5 0x18404f4147819a 0x3c4041813f010a)) (q (w 0x39c13a812a8107 0x47434f4085817e 0x4da04fc70f0e22 0x3d4081801f04ee) (w 0x51444b80911152 0x9540668041028e 0x20dc454412b819a 0x34c6298897014a))) (q (q (w 0x8c408f85ee826f 0xc403480590262 0x2c4097809101ce 0x4ac06680410cae) (w 0x23400f4069802a 0x1a40a2886f0206 0x1a609580cd0082 0xef2046c0cd0205)) (q (w 0x2c4c06540e78882 0x47e09b801e8197 0x4408085cf00bd 0x48c3d18081112e) (w 0x47c0a28897014a 0x1a40a3808d003e 0xa404d405f8082 0x2360438ca080d3)))) (q (q (q (w 0x51444b817d0106 0x104066805f00d2 0x111c38b86b08107 0x271c1de804f174a) (w 0x3645a8813f07f2 0x232080c10b008e 0x8c0be810101e2 0x554053408d8216)) (q (w 0x20c020810b011a 0x2faa041c0cd00be 0x195c04d80b70526 0x10404180190052) (w 0x66066825500be 0x10400c839701a5 0x10604880b08033 0x16202fc02f0529))) (q (q (w 0x3d40204059811e 0x1aa041c6570083 0x3e40df408d805e 0x304069408f81ee) (w 0x15a060c2a9015e 0x15e06080d1005e 0x30649c81bd0691 0x302063c49f018d)) (q (w 0x40c0428a030062 0x5405780d109e2 0x212060c019018e 0x41427880d1008e) (w 0x39c26f408580ae 0x128c2448395073a 0x21ba063cb5107f2 0x31c06b81230aea)))))))) (q (q (q (q (q (q (w 0xfe4081801f0032 0x414042800316a2 0x18202bc0570182 0x3ac05f40859382) (w 0x2e415480bc818f 0x1ae046806b0552 0x20e057808300ad 0x4e40a080ab00b1)) (q (w 0x166041806b00ae 0x16401c8b370081 0xe602b807d00ae 0x7c01c801303e9) (w 0x16403581390206 0xa4145403980ae 0x16606080418072 0x280c0788c8312f5))) (q (q (w 0x5f400c80210052 0x25ea010c03900b2 0xccc0438059810a 0x3ac078817d017e) (w 0xe8402a866c8107 0x244c250892b00ee 0x17401180fd0036 0x50407581390042)) (q (w 0x104043897b0106 0x3c401c801902fa 0x66035825500ae 0x24ac1f68a5712f5) (w 0x5f409e84e509c2 0x24ac4ae897a8037 0x6c2378473123e 0x6607780188037)))) (q (q (q (w 0x142c1bd80710a3d 0xd41af8031078e 0x70c5d1881c8043 0xd41af803110b6) (w 0xbc00c80bf046a 0x442a7806c8047 0x153c037888c8063 0x13c018806d0c76)) (q (w 0x9fc01180e1138e 0x16cc00f805f150a 0x6406c80fb04da 0x16cc1b94023805e) (w 0xbc0118019008e 0x11c017802316a6 0x34400c820f01f6 0x6401080c68047))) (q (q (w 0xfc01781ff0046 0xbc01180f50122 0xbe09d80188043 0x8600c8021041d) (w 0x3ac07481b70225 0xc600c8099071a 0x31201ac0210046 0x3a407580190276)) (q (w 0x7d400f40398046 0x6401c80790b66 0xd601a80230272 0x2642d987bf0d75) (w 0x6407580e9007e 0x18c01080230272 0x27402d4035806a 0x1f9c0d386548073))))) (q (q (q (q (w 0x3ac07481c1005e 0xbe00c809901e2 0xba01fc08f0249 0x8c01a80210062) (w 0x2e40398330805f 0x5f400c813b0156 0xcc2018c0350042 0xfc0328061022e)) (q (w 0x4c01c403f81f2 0xe607580e900fa 0x1f401c801300b1 0x8401f80a70216) (w 0xc401a802f02fa 0x16d400c820f0046 0x4e00c85a70032 0x8b4021852d0235))) (q (q (w 0x16a40048013069e 0x2607d809b046a 0x6600482a90049 0x1d52010c013053e) (w 0x30cc4cc40238332 0x12c0888d030b9a 0xc611a80fa805f 0x87a011c023005d)) (q (w 0x10fc00f8ba70196 0x12fc20f834506c6 0x1644036810d124e 0x345eb8023000a) (w 0x100c08c802f01c6 0x6943aa400581f6 0x24010802f000a 0xc409380310026)))) (q (q (q (w 0x12c00940058042 0xb9c134832e8043 0x38c4e38019005e 0xa5400280090026) (w 0x160688013009a 0x1c443b983590cf5 0x4444eb8d028013 0x8e0fe82bc8033)) (q (w 0xf407680a9006d 0x6cc2b4807f06ae 0xbac072832f0692 0x34408a818b01c2) (w 0x252c009809b01f6 0x4c0e1801d005f 0x22c5f8873c8063 0xc6018801300ee))) (q (q (w 0x1dca01ac115065d 0x25a43a340318062 0x17e40098c2d108a 0x211201bc5cd00c6) (w 0xe600981cf0bf2 0xdc01c80270135 0x17340188013039e 0xc6002802100c6)) (q (w 0xc412980350009 0x26c013802e8063 0xc42e6871100c6 0x140e1801d0042) (w 0x454198401d8026 0x1600e817d000a 0x173408888651a05 0x7600281390042)))))) (q (q (q (q (q (w 0x4e404a80a30009 0x1c3a017c0050042 0xfa40ac8703012e 0x254c5cc801f0f5e) (w 0x3cc03b802717a6 0x4c00e802f0042 0x4c14f80050272 0x8632d80ce803b)) (q (w 0x36a013c13b0039 0xc600e802f820e 0x4b201ac1f70e15 0x22c01387470b9a) (w 0x1f9a018c0310026 0x2fc446480eb06be 0x444185801900ee 0x2fc200cc5cd00c6))) (q (q (w 0xbc03b80210272 0x64028801d0062 0x4c00e80270062 0x1c442e680348033) (w 0x3bc00c80270026 0x1a428d80b28033 0x2840c381830312 0x17342d380190052)) (q (w 0x860348018803b 0x145409e80750cf5 0x7401080170d2e 0x169c00c817d0b9a) (w 0x1a5c28a867a802f 0x2fdc00b80b0803b 0x19c1d940178026 0xbac05b402182fa)))) (q (q (q (w 0x7345f540278286 0x72017c0290136 0x2cc0bf8181039a 0x267c078802f0036) (w 0x26c00b80050026 0x1607780190052 0x7045f585550399 0x64014809b0026)) (q (w 0x5e00c817d004e 0x5c029806300a1 0x1600c80050026 0x14081401784aa) (w 0x6e002820e8033 0x35200ec0450e79 0x2c5400e4029800a 0x1a0a00ec013000a))) (q (q (w 0x72017cbd3032e 0x6c0778019170e 0x4c00c801f005e 0x3243b9402f81de) (w 0x87c1c680488063 0x7c00d802f0026 0x5c5d380ef170e 0x9b406f40358032)) (q (w 0xd445480910102 0xa40778019003e 0x24e462f4037802e 0x3fc10e81b713ea) (w 0x1400a838d004a 0xde0178029006e 0x22a404080b50061 0x4c00c801f006e))))) (q (q (q (w 0x5c014801b01de 0x4c01a825a8063 0x71201ac0310036 0x1dc405880db0476) (w 0x6c00b80130d1a 0x40c00f82b50062 0xc60778005006a 0xc400280450025)) (q (w 0xc60778035056a 0x1a7c08781030159 0x115c12287b5091e 0x121c56d80dc806b) (w 0xfe409c807712a6 0x278c217812901b6 0x1c0c081801f170e 0x1a0c3878711006a))) (q (q (w 0xbc01480170062 0xbe07780050026 0x1a32000c0050001 0x5c28b40318a52) (w 0x50201ac02f02fa 0x5f400283330046 0x4c077802f00ba 0x5f40138031006a)) (w 0x8e002820f005e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1286289),(2,115),(3,98967590600839),(4,76170812957729849741287471),(5,98967590600843),(6,98967590600851),(7,623996741465752960073286295584),(8,15705309290),(9,46),(10,1695883),(11,249),(12,215),(13,231),(14,1035941167684124694),(15,14362787926),(16,1008905283853058081),(17,152),(18,138554237534415),(19,1310877),(20,253),(22,1035927981061693487),(34,4206321549807121072150),(46,12214255649),(61,15101190297),(68,8633846428353745231919),(79,623996739915965223262289838112),(82,1135035762783248462),(93,9150593984538038681654),(97,8486511180288147324975),(98,1135036308512653446),(104,1392794),(105,15705358458),(116,1269899),(119,183),(120,1286299),(125,1458330),(127,13557194866),(129,1761394),(132,15772000410),(142,4612231007314452414493),(144,84671657459826),(153,10738679922),(159,12147966066),(211,8389533803),(219,124804368777350),(224,10469900321),(291,14295916658),(356,74961665606036353924653088),(385,4169428079254035374094),(461,544988887400505376),(473,123155772473377),(650,15100747921),(821,113259361722383),(980,129207381934287),(983,116562259992721),(1024,101716369547399),(1054,47832514355250),(1079,1135035761172635702),(1082,391856601981902880),(1124,129206509420686),(1161,30238314774542),(1312,85217990074400),(1377,12148015257),(1379,87971199066247),(1383,127005807755318),(1459,435806883542358030672054009992),(1515,11342651537),(1525,1135030261869674529),(1583,129206576603271),(1584,8154420235271450837128),(1644,1134992875521319005),(1647,101166882201745),(1650,101166680899729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x11200ec0fd0039 0xc0c37f402f81fa 0xc638386670e16 0x14074813f0015) (w 0x29443a886e8017 0x4d41bf8518806b 0x4c016802b03f6 0x2d9a015c0ef0046)) (q (w 0x1c134802b19be 0x67c001803b1002 0x2c06240038046 0x4fc0018bd7001a) (w 0x1e01180050212 0x6c00b801d0175 0x360778019003e 0x67c5eb8ac30041))) (q (q (w 0x1c00ec0f10046 0x3400d80170052 0x3bc01a8012800f 0x40c00f80d30052) (w 0x3bc00380050036 0x4845eb800a800f 0x9b441e40038006 0x17467280fb0586)) (q (w 0x14081801f000e 0xc0778023033e 0x6c0118017027e 0xe003801d000a) (w 0x8c003c195004d 0x2c1d9800c8017 0x2240b440038006 0x8c0cf801301a2)))) (q (q (q (w 0xcc63087a88017 0x24c3d788c9048e 0x3fc0db8c5f0076 0xa40028025071a) (w 0xc00a8023033e 0x145208120801b 0x8c0cf8ac6803b 0x7c0018015003a)) (q (w 0x2a001c01901de 0x27c1cd80f1091e 0x7c01480030e1e 0x3400c80ef002e) (w 0x2c00187028017 0x69c5f5400381de 0x4400180010382 0x1a7a000c029001a))) (q (q (w 0x1400986a9005e 0x1264004400381de 0x26077801319b2 0x3c004811d0591) (w 0x5c00d80c30006 0x3bc0098019003e 0x8c00380010052 0xecc0be80268007)) (q (w 0x7a000c0010006 0x428a81030062 0xe0778023000a 0x1e011807b0001) (w 0x140778acf0005 0x4e40994003800e 0x19ac00180fd1226 0x1454081801f000e))))) (q (w 0x68c07780050026 0x230002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h15 h79 h94 h95 h96 h97 h109 h111 h114 h120 h123 h125 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1027,(R u109 Z2091 109),(R u63 Z3245 63)⟩,⟨Z310,Z1274,(R u109 Z2320 109),Z3922⟩,⟨Z542,(R Z1469 u157 157),(R (R Z2619 u59 59) u179 179),Z4039⟩,⟨(R u15 Z779 15),(R u98 Z1840 98),(R u123 Z2953 123),(R Z4164 u120 120)⟩⟩,⟨⟨(R u1 Z104 1),Z1072,(R u98 Z2157 98),Z3353⟩,⟨(R Z377 u136 136),(R Z1337 u94 94),(R u109 Z2357 109),Z3945⟩,⟨Z595,(R u63 Z1566 63),Z2700,(R Z4061 u120 120)⟩,⟨Z821,(R u98 Z1937 98),(R Z3015 u114 114),Z821⟩⟩,⟨⟨Z176,(R Z1154 u151 151),Z2223,Z3637⟩,⟨(R u1 Z423 1),(R Z1388 u95 95),(R u63 Z2388 63),Z3993⟩,⟨(R u15 Z630 15),(R u34 (R Z1729 u2 2) 34),Z2773,(R Z4110 u120 120)⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),(R (R Z3093 u59 59) u188 188),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1213 96),Z2255,Z3896⟩,⟨Z491,(R u96 Z1433 96),(R (R Z2484 u111 111) u128 128),Z4017⟩,⟨Z712,(R Z1794 u97 97),(R u63 Z2826 63),Z4139⟩,⟨Z967,Z2039,(R Z3199 u190 190),Z967⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1048,(R u109 Z2103 109),(R u63 Z3266 63)⟩,⟨(R u15 Z318 15),Z1285,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3929⟩,⟨(R Z559 u79 79),Z1490,(R u123 Z2640 123),Z4045⟩,⟨(R u15 Z786 15),Z1881,Z2965,(R u15 Z786 15)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1103 82),Z2166,Z3495⟩,⟨Z387,Z1355,(R u109 Z2362 109),Z3955⟩,⟨Z605,(R u63 (R u15 Z1573 15) 63),(R Z2726 u181 181),Z4079⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R u127 (R u123 Z3050 123) 127),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1176 u95 95),Z2230,Z3697⟩,⟨(R u65 Z437 65),Z1402,(R u63 (R u15 Z2401 15) 63),Z4000⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,Z4115⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R u123 Z3101 123),Z917⟩⟩,⟨⟨Z281,(R u96 Z1225 96),Z2261,Z3902⟩,⟨(R Z507 u66 66),(R u96 Z1439 96),Z2499,Z4023⟩,⟨(R Z721 u94 94),(R u34 Z1800 34),Z2919,Z4147⟩,⟨(R u18 Z981 18),Z2046,(R (R Z3224 u125 125) u128 128),(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨Z88,Z1058,(R u34 Z2119 34),(R u63 Z3272 63)⟩,⟨Z332,(R u18 Z1303 18),Z2341,(R Z3936 u120 120)⟩,⟨(R Z564 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2656,Z4049⟩,⟨Z795,Z1894,Z2997,Z795⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),(R (R Z2195 u59 59) u171 171),Z3524⟩,⟨Z399,(R (R Z1367 u59 59) u155 155),Z2367,Z3959⟩,⟨Z614,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R Z2747 u119 119) u125 125),(R Z4095 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1965,(R u127 (R u123 Z3057 123) 127),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1181 u95 95) u119 119),Z2239,Z3771⟩,⟨(R u65 Z446 65),Z1414,(R Z2456 u176 176),(R Z4009 u120 120)⟩,⟨(R u109 Z664 109),Z1777,(R u63 Z2811 63),(R Z4120 u120 120)⟩,⟨Z940,Z2019,(R u63 Z3128 63),Z940⟩⟩,⟨⟨(R Z295 u66 66),Z1247,Z2267,Z3912⟩,⟨(R u15 Z518 15),Z1452,(R (R Z2537 u97 97) u114 114),Z4029⟩,⟨(R (R u15 Z745 15) u143 143),(R u98 Z1826 98),(R (R Z2935 u59 59) u185 185),Z4156⟩,⟨(R u82 Z1000 82),(R Z2060 u120 120),(R u63 Z3232 63),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1065,(R u98 Z2148 98),Z3325⟩,⟨Z345,(R u82 Z1323 82),Z2345,Z3941⟩,⟨(R Z590 u140 140),Z1510,(R (R Z2694 u114 114) u120 120),Z4056⟩,⟨(R u96 Z817 96),(R u34 Z1910 34),Z3007,(R u96 Z817 96)⟩⟩,⟨⟨(R Z165 u2 2),Z1142,(R u123 Z2204 123),Z3586⟩,⟨Z404,(R u123 Z1376 123),Z2371,Z3983⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2753,Z4103⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1983 u167 167),(R u123 Z3068 123),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1189,Z2243,Z3854⟩,⟨(R u65 Z452 65),(R u96 Z1426 96),Z2472,Z4013⟩,⟨(R Z694 u142 142),Z1782,(R u63 Z2820 63),Z4135⟩,⟨Z960,Z2026,Z3177,Z960⟩⟩,⟨⟨(R u15 Z302 15),Z1262,Z2275,Z3916⟩,⟨Z528,Z1464,(R u34 (R u18 Z2561 18) 34),Z4033⟩,⟨(R (R u15 Z749 15) u143 143),(R u98 Z1836 98),(R u123 Z2942 123),Z4160⟩,⟨(R u82 Z1011 82),Z2064,(R u63 Z3238 63),(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1037,(R u109 Z2096 109),(R u63 Z3246 63)⟩,⟨(R u15 Z314 15),Z1280,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3923⟩,⟨Z546,(R Z1470 u157 157),(R u123 Z2634 123),Z4041⟩,⟨(R u15 Z781 15),Z1850,(R u123 Z2954 123),Z4165⟩⟩,⟨⟨(R u65 Z115 65),Z1074,(R u98 Z2158 98),Z3375⟩,⟨(R Z378 u136 136),Z1341,(R u109 Z2358 109),Z3949⟩,⟨Z596,(R u63 (R u15 Z1569 15) 63),(R Z2721 u181 181),Z4062⟩,⟨(R u96 Z822 96),(R u98 Z1942 98),(R Z3016 u114 114),(R u96 Z822 96)⟩⟩,⟨⟨Z184,(R Z1155 u151 151),Z2224,Z3639⟩,⟨(R u1 Z424 1),Z1394,(R u63 Z2390 63),Z3994⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),Z2787,Z4111⟩,⟨(R u82 Z907 82),(R Z2006 u111 111),(R (R Z3094 u59 59) u188 188),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1214,Z2256,Z3899⟩,⟨Z497,Z1436,(R (R Z2485 u111 111) u128 128),Z4018⟩,⟨(R Z718 u94 94),(R Z1795 u97 97),Z2862,Z4140⟩,⟨Z969,Z2041,(R Z3200 u190 190),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1051,(R u109 Z2109 109),(R u63 Z3267 63)⟩,⟨(R u15 Z320 15),Z1288,(R (R u109 Z2327 109) u125 125),Z3931⟩,⟨(R Z560 u79 79),(R (R Z1494 u94 94) u95 95),(R Z2643 u119 119),(R Z4046 u120 120)⟩,⟨Z788,(R u109 Z1886 109),Z2966,Z788⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1108 82),Z2170,Z3496⟩,⟨Z389,(R (R Z1363 u59 59) u155 155),(R u109 Z2363 109),Z3956⟩,⟨Z607,(R u96 Z1649 96),Z2733,Z4081⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),(R u127 (R u123 Z3051 123) 127),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1177 u95 95) u119 119),Z2233,Z3704⟩,⟨(R u65 Z440 65),Z1403,(R u63 (R u15 Z2402 15) 63),Z4006⟩,⟨(R u109 Z653 109),Z1746,(R (R Z2802 u114 114) u120 120),Z4116⟩,⟨Z922,Z2011,(R Z3123 u128 128),Z922⟩⟩,⟨⟨Z282,(R Z1231 u120 120),Z2262,Z3906⟩,⟨(R Z510 u66 66),Z1440,Z2511,Z4025⟩,⟨(R Z723 u94 94),(R u34 Z1801 34),Z2920,Z4153⟩,⟨(R u18 Z985 18),Z2052,(R (R (R Z3225 u94 94) u125 125) u128 128),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1059,(R u34 Z2122 34),Z3317⟩,⟨Z333,(R u18 Z1305 18),Z2342,Z3937⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2665,Z4051⟩,⟨Z814,(R u109 Z1898 109),Z2998,Z814⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1121 82),(R (R Z2196 u59 59) u171 171),Z3560⟩,⟨Z400,Z1369,Z2368,Z3960⟩,⟨Z615,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R Z2748 u119 119) u125 125),Z4097⟩,⟨(R u82 (R u65 Z862 65) 82),Z1971,(R u127 (R u123 Z3061 123) 127),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1182,Z2240,Z3774⟩,⟨(R u65 Z447 65),(R Z1420 u32 32),(R Z2458 u176 176),(R Z4010 u120 120)⟩,⟨(R Z665 u79 79),Z1778,(R u63 Z2814 63),Z4121⟩,⟨Z948,Z2020,(R u63 Z3135 63),Z948⟩⟩,⟨⟨(R Z296 u66 66),Z1248,Z2268,Z3913⟩,⟨(R u15 Z519 15),Z1453,(R (R Z2538 u97 97) u114 114),(R Z4030 u120 120)⟩,⟨(R (R u15 Z746 15) u143 143),(R u98 Z1827 98),(R (R Z2938 u59 59) u185 185),Z4157⟩,⟨(R u82 Z1007 82),(R Z2061 u120 120),(R u63 Z3234 63),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1069,(R u98 Z2151 98),Z3327⟩,⟨(R Z347 u79 79),(R u82 Z1328 82),Z2348,Z3942⟩,⟨Z592,Z1519,(R (R Z2695 u114 114) u120 120),Z4057⟩,⟨Z818,(R u34 Z1922 34),Z3010,Z818⟩⟩,⟨⟨Z172,Z1148,(R u123 Z2210 123),Z3603⟩,⟨Z405,Z1381,Z2374,Z3984⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1668 1) 34),Z2755,Z4105⟩,⟨(R u82 Z901 82),Z1985,Z3071,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1192,Z2250,Z3866⟩,⟨Z455,(R u96 Z1427 96),Z2474,Z4014⟩,⟨Z698,Z1789,(R u63 Z2821 63),Z4136⟩,⟨Z962,Z2027,Z3196,Z962⟩⟩,⟨⟨(R u15 Z305 15),Z1267,(R u109 Z2307 109),Z3917⟩,⟨(R u15 Z529 15),Z1465,Z2594,Z4034⟩,⟨(R (R u15 Z750 15) u143 143),(R u98 Z1837 98),Z2946,Z4161⟩,⟨Z1021,Z2067,(R u63 Z3239 63),Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1038,(R u109 Z2097 109),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨(R u15 Z315 15),Z1282,(R (R u109 Z2324 109) u111 111),Z3924⟩,⟨Z547,(R Z1471 u157 157),(R u123 Z2635 123),Z4042⟩,⟨(R u15 Z782 15),Z1852,Z2958,Z4166⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1077 18),(R u98 Z2160 98),Z3488⟩,⟨Z381,Z1343,(R u109 Z2359 109),Z3950⟩,⟨Z599,(R u63 Z1571 63),(R Z2722 u181 181),Z4063⟩,⟨(R u96 Z823 96),(R u98 Z1943 98),(R u127 (R u123 Z3045 123) 127),(R u96 Z823 96)⟩⟩,⟨⟨Z185,Z1156,Z2228,Z3641⟩,⟨(R u1 Z426 1),Z1397,(R u63 (R u15 Z2392 15) 63),Z3995⟩,⟨Z650,(R u98 Z1736 98),Z2788,Z4112⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),(R (R Z3096 u59 59) u188 188),(R u82 Z910 82)⟩⟩,⟨⟨(R Z272 u2 2),(R u96 Z1216 96),Z2258,Z3900⟩,⟨Z498,(R u96 Z1437 96),(R (R Z2486 u111 111) u128 128),Z4020⟩,⟨Z719,(R Z1796 u97 97),Z2865,Z4143⟩,⟨(R u18 Z972 18),Z2042,(R Z3201 u190 190),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1053,(R Z2114 u97 97),(R u63 Z3269 63)⟩,⟨Z329,(R u18 Z1290 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3934⟩,⟨(R Z561 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2647,Z4047⟩,⟨Z790,(R u109 Z1892 109),Z2990,Z790⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1109 82),(R (R Z2191 u59 59) u171 171),Z3500⟩,⟨Z391,(R (R Z1364 u59 59) u155 155),(R u109 Z2364 109),(R Z3957 u120 120)⟩,⟨Z612,(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2736,Z4085⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,(R u127 (R u123 Z3055 123) 127),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),Z2235,Z3706⟩,⟨(R u65 Z441 65),Z1404,Z2435,Z4007⟩,⟨(R u109 Z654 109),Z1763,(R (R Z2805 u114 114) u120 120),Z4118⟩,⟨Z926,Z2013,(R u63 Z3125 63),Z926⟩⟩,⟨⟨Z287,Z1235,Z2265,Z3907⟩,⟨Z512,Z1444,Z2513,Z4026⟩,⟨(R u15 Z726 15),(R u34 Z1810 34),(R (R Z2933 u59 59) u185 185),(R Z4154 u120 120)⟩,⟨(R u82 Z997 82),Z2055,(R (R (R Z3226 u94 94) u125 125) u128 128),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1063,(R u34 Z2128 34),Z3318⟩,⟨Z336,(R u82 Z1316 82),Z2343,Z3938⟩,⟨Z574,Z1507,Z2681,Z4053⟩,⟨(R u96 Z815 96),(R Z1901 u97 97),Z3003,(R u96 Z815 96)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1126 u94 94),Z2198,Z3582⟩,⟨Z401,Z1370,Z2369,Z3981⟩,⟨Z616,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2750 u119 119) u125 125),Z4099⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u167 167),(R u127 (R u123 Z3062 123) 127),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1185,Z2241,Z3823⟩,⟨(R u65 Z449 65),(R u96 Z1421 96),(R Z2459 u176 176),Z4011⟩,⟨Z671,Z1779,(R u63 Z2815 63),Z4122⟩,⟨Z949,Z2021,(R u63 Z3137 63),Z949⟩⟩,⟨⟨(R Z298 u66 66),Z1256,Z2269,(R Z3914 u120 120)⟩,⟨Z522,Z1455,(R (R Z2539 u97 97) u114 114),Z4031⟩,⟨(R (R u15 Z747 15) u143 143),(R u98 Z1828 98),(R u123 Z2940 123),(R Z4158 u120 120)⟩,⟨(R u82 Z1009 82),(R Z2062 u120 120),(R u63 Z3235 63),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1070,(R u98 Z2152 98),Z3328⟩,⟨(R Z348 u79 79),(R u82 Z1329 82),Z2349,Z3943⟩,⟨Z593,Z1520,(R (R Z2696 u114 114) u120 120),Z4059⟩,⟨(R u96 Z819 96),(R u98 Z1932 98),(R Z3012 u114 114),(R u96 Z819 96)⟩⟩,⟨⟨Z174,(R Z1151 u151 151),(R u123 Z2212 123),Z3613⟩,⟨(R u1 Z417 1),(R u123 Z1382 123),Z2375,Z3985⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1669 1) 34),Z2767,Z4108⟩,⟨(R u82 Z902 82),Z1988,Z3085,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1210 96),Z2253,Z3868⟩,⟨Z459,Z1429,Z2479,Z4015⟩,⟨Z701,Z1790,(R u63 Z2823 63),(R Z4137 u120 120)⟩,⟨Z965,Z2029,Z3197,Z965⟩⟩,⟨⟨(R u15 Z308 15),Z1268,(R u109 Z2309 109),Z3918⟩,⟨(R u15 Z531 15),Z1466,(R (R Z2615 u59 59) u179 179),Z4036⟩,⟨Z777,(R u98 Z1838 98),Z2948,(R Z4162 u120 120)⟩,⟨Z1023,(R Z2086 u45 45),(R u63 Z3240 63),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1039,(R u109 Z2102 109),(R u63 Z3265 63)⟩,⟨(R u15 Z317 15),Z1283,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3928⟩,⟨Z558,(R Z1473 u157 157),Z2636,Z4044⟩,⟨(R u15 Z784 15),(R u109 Z1880 109),(R Z2963 u125 125),Z4167⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1087 18),(R u98 Z2161 98),Z3489⟩,⟨Z382,Z1344,(R u109 Z2361 109),Z3952⟩,⟨Z601,(R u63 (R u15 Z1572 15) 63),(R Z2724 u181 181),Z4064⟩,⟨(R Z825 u79 79),(R u98 Z1944 98),(R u127 (R u123 Z3049 123) 127),(R Z825 u79 79)⟩⟩,⟨⟨Z187,Z1158,Z2229,Z3642⟩,⟨(R u65 Z434 65),Z1398,(R u63 Z2399 63),Z3996⟩,⟨(R u109 Z651 109),(R u98 Z1739 98),Z2789,Z4113⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2009 u111 111) u119 119),(R u123 Z3099 123),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z275,(R u96 Z1222 96),Z2259,Z3901⟩,⟨(R Z506 u66 66),(R u96 Z1438 96),Z2488,Z4022⟩,⟨(R Z720 u94 94),Z1799,Z2912,(R Z4145 u120 120)⟩,⟨(R u18 Z973 18),Z2044,Z3220,(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1057,Z2117,(R u63 Z3270 63)⟩,⟨Z330,(R u18 Z1299 18),Z2329,Z3935⟩,⟨(R Z563 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2652,Z4048⟩,⟨Z792,(R u109 Z1893 109),Z2992,Z792⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1114 82),(R (R Z2193 u59 59) u171 171),Z3505⟩,⟨Z395,(R (R Z1366 u59 59) u155 155),(R u109 Z2365 109),Z3958⟩,⟨Z613,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2745,Z4091⟩,⟨(R u18 (R u1 Z840 1) 18),Z1964,(R u127 (R u123 Z3056 123) 127),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1180 u95 95) u119 119),Z2236,Z3756⟩,⟨(R u65 Z443 65),Z1410,Z2448,Z4008⟩,⟨(R u109 Z663 109),Z1768,(R u63 Z2808 63),Z4119⟩,⟨Z935,Z2016,(R u63 Z3126 63),Z935⟩⟩,⟨⟨Z293,Z1236,Z2266,Z3909⟩,⟨(R u15 Z517 15),Z1447,Z2525,Z4028⟩,⟨(R u15 Z735 15),(R u34 Z1814 34),(R (R Z2934 u59 59) u185 185),Z4155⟩,⟨(R u82 Z998 82),(R Z2058 u120 120),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,(R u98 Z2145 98),Z3319⟩,⟨Z342,(R u82 Z1322 82),Z2344,Z3939⟩,⟨(R Z588 u140 140),Z1509,Z2693,Z4054⟩,⟨Z816,Z1905,Z3004,Z816⟩⟩,⟨⟨Z139,Z1129,(R u123 Z2199 123),Z3585⟩,⟨Z402,(R u123 Z1371 123),Z2370,Z3982⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z4101⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1982 u167 167),(R u127 (R u123 Z3063 123) 127),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1186,Z2242,Z3847⟩,⟨(R u65 Z450 65),(R u96 Z1425 96),(R Z2460 u176 176),Z4012⟩,⟨Z680,Z1781,(R u63 Z2817 63),Z4123⟩,⟨Z950,Z2025,(R u63 Z3139 63),Z950⟩⟩,⟨⟨Z300,Z1260,Z2273,Z3915⟩,⟨(R u15 Z524 15),Z1457,(R u34 (R u18 Z2551 18) 34),Z4032⟩,⟨(R (R u15 Z748 15) u143 143),(R u98 Z1829 98),(R u123 Z2941 123),Z4159⟩,⟨(R u82 Z1010 82),(R Z2063 u120 120),(R u63 Z3236 63),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1071,(R u98 Z2154 98),Z3352⟩,⟨Z353,(R u82 Z1334 82),(R u109 Z2356 109),Z3944⟩,⟨Z594,(R Z1521 u32 32),(R (R Z2699 u114 114) u120 120),Z4060⟩,⟨(R u96 Z820 96),(R u98 Z1936 98),(R Z3013 u114 114),(R u96 Z820 96)⟩⟩,⟨⟨Z175,(R Z1153 u151 151),(R Z2218 u111 111),Z3632⟩,⟨(R u1 Z421 1),(R u123 Z1383 123),Z2381,Z3986⟩,⟨(R u15 Z621 15),(R u34 Z1715 34),Z2768,Z4109⟩,⟨(R u82 Z903 82),Z1997,(R (R Z3092 u59 59) u188 188),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1211,Z2254,Z3895⟩,⟨Z486,(R u96 Z1432 96),(R (R Z2482 u111 111) u128 128),Z4016⟩,⟨Z706,Z1791,(R u63 Z2824 63),Z4138⟩,⟨Z966,Z2031,(R Z3198 u190 190),Z966⟩⟩,⟨⟨(R u15 Z309 15),Z1273,(R u109 Z2311 109),Z3921⟩,⟨Z541,(R Z1468 u157 157),(R (R Z2616 u59 59) u179 179),Z4038⟩,⟨(R u15 Z778 15),(R u98 Z1839 98),(R u123 Z2952 123),(R Z4163 u120 120)⟩,⟨Z1025,(R Z2089 u45 45),(R u63 Z3244 63),Z1025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

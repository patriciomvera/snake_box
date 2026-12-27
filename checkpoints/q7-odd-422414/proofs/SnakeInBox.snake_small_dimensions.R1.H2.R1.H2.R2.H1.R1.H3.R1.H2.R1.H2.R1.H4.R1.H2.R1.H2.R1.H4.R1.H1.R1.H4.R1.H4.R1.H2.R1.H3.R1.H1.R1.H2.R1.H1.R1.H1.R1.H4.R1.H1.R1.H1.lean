import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2522525 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 7852236853) (lf 121510733389981) (lf 113259361976336)) (node (lf 1677910023) (lf 103366643761306) (lf 130307900137643) (lf 1917034)) (node (lf 88521223381137) (lf 1053962173398221003) (lf 139104664395965) (lf 88521223381137)) (node (lf 7315234859) (lf 14832836821) (lf 3473729) (lf 7315234859))) (node (node (lf 1663119) (lf 30239992635415) (lf 6376087631) (lf 133051108442136)) (node (lf 7969714099905612644488) (lf 139100905906333) (lf 64329148424243) (lf 7969714099905612644488)) (node (lf 56628540203047) (lf 15906480269) (lf 3482023) (lf 56628540203047)) (node (lf 26941189349391) (lf 53332287332377) (lf 3391835) (lf 26941189349391))) (node (node (lf 3154239495) (lf 8120639543) (lf 15705358563) (lf 128655075131446)) (node (lf 14698373275) (lf 1468216364308684806) (lf 68727329415221) (lf 14698373275)) (node (lf 3288670217) (lf 53331750412305) (lf 3522847) (lf 3288670217)) (node (lf 3288719377) (lf 51133398212635) (lf 3359083) (lf 3288719377))) (node (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 1908841) (lf 136353267253326)) (node (lf 2214813711) (lf 14027399305) (lf 136905641107641) (lf 2214813711)) (node (lf 58827831877675) (lf 14698586323) (lf 3522863) (lf 58827831877675)) (node (lf 11289920813158069854226) (lf 53332555816989) (lf 3219847) (lf 11289920813158069854226)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 139103322218653) (lf 128652524994576)) (node (lf 10256632912558071889926) (lf 4094124077) (lf 129207784521898) (lf 2031736)) (node (lf 123156108116120) (lf 6241787981) (lf 2040033) (lf 123156108116120)) (node (lf 7315365933) (lf 16443416725) (lf 3178821) (lf 7315365933))) (node (node (lf 909820593553129612) (lf 1396146124410372118) (lf 12986944728738600517664) (lf 113260167282716)) (node (lf 7969822190145161560200) (lf 1135011022027194524) (lf 1666395090623021106) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 12322848423588720623630) (lf 3244303) (lf 100617059377319)) (node (lf 1360113478899417102) (lf 15101272277) (lf 3375457) (lf 1360113478899417102))) (node (node (lf 9961593105863934074886) (lf 8120639541) (lf 56631493189671) (lf 113262180548666)) (node (lf 85837127663781805736280076) (lf 126457663258823) (lf 139104664576213) (lf 85837127663781805736280076)) (node (lf 12416524455) (lf 123709085573321) (lf 3260709) (lf 12416524455)) (node (lf 97318524526737) (lf 12765570287405265141786) (lf 3309933) (lf 97318524526737))) (node (node (lf 1812111379) (lf 33539064422427) (lf 1621361843598065704) (lf 128657491050586)) (node (lf 1288081172622131214) (lf 50033081294923) (lf 1121530463204868280) (lf 1288081172622131214)) (node (lf 1342130966965354539) (lf 1744981) (lf 3277107) (lf 1342130966965354539)) (node (lf 133603213615283) (lf 53332555767837) (lf 3539325) (lf 133603213615283)))) (node (node (node (lf 109961364504713) (lf 12685058197) (lf 8265136760400524181660) (lf 85772107743256)) (node (lf 84628054252200188107210772) (lf 8389107757) (lf 1639370194860736556) (lf 84628054252200188107210772)) (node (lf 1482921) (lf 7315496973) (lf 3195139) (lf 1482921)) (node (lf 15906218155) (lf 14564253847) (lf 3162439) (lf 15906218155))) (node (node (lf 13758603405) (lf 101167352135846) (lf 15101305041) (lf 1277980)) (node (lf 50031738724379) (lf 175925618933792) (lf 134156727894226) (lf 50031738724379)) (node (lf 100067236446375) (lf 114363102478534) (lf 3293467) (lf 100067236446375)) (node (lf 792729753094504590) (lf 16711950553) (lf 3539297) (lf 792729753094504590))) (node (node (lf 13892968591) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 128655343566906)) (node (lf 121508719730829) (lf 5973352521) (lf 2039929) (lf 121508719730829)) (node (lf 11879653513) (lf 123709085524113) (lf 3211559) (lf 11879653513)) (node (lf 97318457376912) (lf 990912328639266970) (lf 3424627) (lf 97318457376912))) (node (node (lf 5570224147) (lf 1414163272302936090) (lf 136355079848104) (lf 126458870415456)) (node (lf 6509830173) (lf 13893214411) (lf 1711436585662906428) (lf 6509830173)) (node (lf 129205167038635) (lf 7852466261) (lf 3211577) (lf 129205167038635)) (node (lf 133053390684339) (lf 105181121517887267174711324) (lf 3441023) (lf 133053390684339)))) (node (node (node (lf 1400973) (lf 1499191) (lf 9298167940976408625308) (lf 119856968712216)) (node (lf 101715094462601) (lf 103916399599773) (lf 138554371817676) (lf 101715094462601)) (node (lf 30239724216359) (lf 14832771277) (lf 3293443) (lf 30239724216359)) (node (lf 15906349229) (lf 14497136790) (lf 3539279) (lf 15906349229))) (node (node (lf 1140973575) (lf 1515577) (lf 63229100089443) (lf 1425454)) (node (lf 10404369013426366930962) (lf 1745101) (lf 2007157) (lf 10404369013426366930962)) (node (lf 1384489) (lf 113813011087502) (lf 3359007) (lf 1384489)) (node (lf 96218677297294) (lf 16711884953) (lf 3457383) (lf 96218677297294))) (node (node (lf 114910844559497) (lf 136901614297257) (lf 127558852821190) (lf 119860592590926)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 1693419988130136120) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 1008921229187940496) (lf 3359023) (lf 8560118009301034123400)) (node (lf 63225610018867) (lf 1810525) (lf 3375481) (lf 63225610018867))) (node (node (lf 116560313385109) (lf 102816351084699) (lf 1630362445917470794) (lf 138553498501216)) (node (lf 794657) (lf 129207314800843) (lf 16980549821) (lf 794657)) (node (lf 15772016811) (lf 14564368595) (lf 3350935) (lf 15772016811)) (node (lf 4094107701) (lf 123709890977949) (lf 83572547584016) (lf 4094107701))))) (node (node (node (node (lf 1006706695) (lf 12416622771) (lf 139103053766813) (lf 119856431841296)) (node (lf 3691192343) (lf 102816283967642) (lf 129758144512202) (lf 136355146301546)) (node (lf 123705863938201) (lf 1679437) (lf 3129438) (lf 123705863938201)) (node (lf 4094042157) (lf 16443449557) (lf 3506497) (lf 4094042157))) (node (node (lf 1400987) (lf 1396146674501828646) (lf 778331) (lf 136349643374616)) (node (lf 7969822190145161576596) (lf 1135011022429913260) (lf 1666395641519816786) (lf 7969822190145161576596)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 3514795) (lf 56628003266567)) (node (lf 26941189316623) (lf 66526963769417) (lf 3490139) (lf 26941189316623))) (node (node (lf 5301723143) (lf 66524279136297) (lf 16242229475) (lf 1490998)) (node (lf 119859250954395) (lf 13893181639) (lf 13724918087124272185396) (lf 119859250954395)) (node (lf 7046832169) (lf 53331750363153) (lf 3178789) (lf 7046832169)) (node (lf 3288702993) (lf 12765570287955625001034) (lf 3391851) (lf 3288702993))) (node (node (lf 7674638256168252850316) (lf 1531963) (lf 66527500755017) (lf 138552290541646)) (node (lf 1812127759) (lf 15638143177) (lf 16712016089) (lf 1812127759)) (node (lf 58827831894059) (lf 16309199059) (lf 3178801) (lf 58827831894059)) (node (lf 11289920815357093109778) (lf 68725718605909) (lf 3375485) (lf 11289920815357093109778)))) (node (node (node (lf 92919001391241) (lf 12685090997) (lf 139103053717661) (lf 1179664)) (node (lf 12282175639) (lf 4094124061) (lf 1941613) (lf 2064508)) (node (lf 123156108083344) (lf 7315529805) (lf 16913465568) (lf 123156108083344)) (node (lf 7315234829) (lf 9003002018649834406036) (lf 3227973) (lf 7315234829))) (node (node (lf 10537279629) (lf 101717107957911) (lf 12986944728738600452128) (lf 119857237147676)) (node (lf 1269787) (lf 3825606689) (lf 134706483716275) (lf 1269787)) (node (lf 127005338443943) (lf 12322848423588720590862) (lf 3211543) (lf 127005338443943)) (node (lf 1360113478899384334) (lf 16711885013) (lf 3408225) (lf 1360113478899384334))) (node (node (lf 11745239183) (lf 3825541145) (lf 1612345848116297798) (lf 119859250413626)) (node (lf 121508719730843) (lf 1646665) (lf 139104664576181) (lf 121508719730843)) (node (lf 11342766217) (lf 114912858284177) (lf 3309861) (lf 11342766217)) (node (lf 97318524493969) (lf 121510733439179) (lf 3285391) (lf 97318524493969))) (node (node (lf 5570207763) (lf 32439015923739) (lf 136904835915977) (lf 1785946)) (node (lf 1288081172219478030) (lf 58829979639883) (lf 2072701) (lf 1288081172219478030)) (node (lf 102816082665643) (lf 5973385299) (lf 3309875) (lf 102816082665643)) (node (lf 133603213631667) (lf 68725987057741) (lf 3359103) (lf 133603213631667)))) (node (node (node (lf 109962438312073) (lf 16443220149) (lf 9298167940976811344028) (lf 100065759117336)) (node (lf 84628054252200188107210760) (lf 8389107741) (lf 139104127639757) (lf 84628054252200188107210760)) (node (lf 1482925) (lf 14027432139) (lf 3227907) (lf 1482925)) (node (lf 12685025453) (lf 14161600663) (lf 3359055) (lf 12685025453))) (node (node (lf 95118293082253) (lf 101167352135830) (lf 15101304993) (lf 136349911810076)) (node (lf 3959644179) (lf 178126521466952) (lf 134156727894194) (lf 3959644179)) (node (lf 126455515512999) (lf 936862535504150670) (lf 3375389) (lf 126455515512999)) (node (lf 96768768688294) (lf 15101272217) (lf 3309923) (lf 96768768688294))) (node (node (lf 113261375783055) (lf 101717107974297) (lf 128108608643271) (lf 1523770)) (node (lf 6936696433977169445004) (lf 7047159881) (lf 66528305946681) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 941365585509941392) (lf 3309863) (lf 15637815465)) (node (lf 97318323159184) (lf 120960977617050) (lf 3506547) (lf 97318323159184))) (node (node (lf 3422773267) (lf 1414162721943142426) (lf 1925227) (lf 128657893703776)) (node (lf 270361) (lf 129207314784459) (lf 1711436585126035516) (lf 270361)) (node (lf 15772000427) (lf 5973385237) (lf 3359035) (lf 15772000427)) (node (lf 3825639475) (lf 123709890978005) (lf 3473791) (lf 3825639475)))) (node (node (node (lf 1663117) (lf 31339772796967) (lf 6510338139) (lf 123155503644696)) (node (lf 119307280507017) (lf 139100906021037) (lf 138554371817644) (lf 119307280507017)) (node (lf 56628003282983) (lf 15906513101) (lf 3326211) (lf 56628003282983)) (node (lf 15906218125) (lf 14094483606) (lf 3162451) (lf 15906218125))) (node (node (lf 3154255887) (lf 3825655861) (lf 194620672491619) (lf 102266795671606)) (node (lf 12550643867) (lf 14228750536) (lf 68727597867123) (lf 12550643867)) (node (lf 3288670247) (lf 1712209) (lf 3408159) (lf 3288670247)) (node (lf 1450033) (lf 123709622493337) (lf 3178857) (lf 1450033))) (node (node (lf 114910844690577) (lf 136901614297241) (lf 127558852821158) (lf 123159127523406)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 1693419987324829752) (lf 8117414155484147122316)) (node (lf 1400875) (lf 1728595) (lf 3408175) (lf 1400875)) (node (lf 32439284424723) (lf 53332555817045) (lf 3424633) (lf 32439284424723))) (node (node (lf 116560313417877) (lf 846779546229620890) (lf 1630362445917470762) (lf 128658296356966)) (node (lf 2214830097) (lf 14698537163) (lf 16980484317) (lf 2214830097)) (node (lf 15772115115) (lf 14832804051) (lf 3375425) (lf 15772115115)) (node (lf 3825639445) (lf 139103053766869) (lf 85771570872336) (lf 3825639445))))) (node (node (node (node (lf 1543626759) (lf 12685058227) (lf 123709890928797) (lf 123154966773776)) (node (lf 3691175955) (lf 1548349) (lf 129758144512170) (lf 138554169589866)) (node (lf 123705863938193) (lf 5436448843) (lf 2072825) (lf 123705863938193)) (node (lf 3288702989) (lf 16443482325) (lf 3522881) (lf 3288702989))) (node (node (lf 1663131) (lf 1396146674501828630) (lf 778319) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 1135011022429913244) (lf 1666395641519816754) (lf 7969822186296669536392)) (node (lf 10847144907794660253702) (lf 1695823) (lf 3547567) (lf 10847144907794660253702)) (node (lf 25841409253391) (lf 53332287234073) (lf 3244381) (lf 25841409253391))) (node (node (lf 43433863536647) (lf 66524279136281) (lf 16242262243) (lf 136351656640566)) (node (lf 1286173) (lf 15503794375) (lf 136905641320661) (lf 1286173)) (node (lf 7046897705) (lf 123709085573325) (lf 3195173) (lf 7046897705)) (node (lf 3288670225) (lf 12765570287955625000986) (lf 3457387) (lf 3288670225))) (node (node (lf 7674638256168252850312) (lf 33539064487979) (lf 66527500754985) (lf 123159932829786)) (node (lf 1288081172622163990) (lf 15638012041) (lf 16712016057) (lf 1288081172622163990)) (node (lf 1342104577880981547) (lf 16309248211) (lf 3211569) (lf 1342104577880981547)) (node (lf 102816619602099) (lf 68725718605853) (lf 3391869) (lf 102816619602099)))) (node (node (node (lf 110511187435657) (lf 12416622741) (lf 139103053652125) (lf 136349106503696)) (node (lf 12215058583) (lf 8389107771) (lf 68726792478797) (lf 12215058583)) (node (lf 160532187676712) (lf 5436448781) (lf 3162371) (lf 160532187676712)) (node (lf 11879686315) (lf 14564352199) (lf 3293509) (lf 11879686315))) (node (node (lf 11611021453) (lf 101717107859607) (lf 12986944728738332016672) (lf 123155772080156)) (node (lf 3959660571) (lf 175925887434784) (lf 134706483585203) (lf 3959660571)) (node (lf 127005875314855) (lf 12322848423038629232654) (lf 3490073) (lf 127005875314855)) (node (lf 1360112928808026126) (lf 14564368537) (lf 3490145) (lf 1360112928808026126))) (node (node (lf 13892722831) (lf 8120639529) (lf 1612345848116297766) (lf 123157785346106)) (node (lf 121508719763613) (lf 5973286983) (lf 1135041812513849524) (lf 121508719763613)) (node (lf 15637749927) (lf 123709085573265) (lf 3326245) (lf 15637749927)) (node (lf 97318457409704) (lf 121510733439131) (lf 3482023) (lf 97318457409704))) (node (node (lf 1812127763) (lf 1414163272303001642) (lf 136904835915945) (lf 136354072559706)) (node (lf 1318945) (lf 120410416455883) (lf 1711436585663037532) (lf 1318945)) (node (lf 11745468587) (lf 6241820755) (lf 3424567) (lf 11745468587)) (node (lf 102266796671155) (lf 53332555702301) (lf 3383707) (lf 102266796671155)))) (node (node (node (lf 1171597) (lf 16443154581) (lf 9298167940976811278492) (lf 102264782405656)) (node (lf 84122774184073) (lf 103916399665309) (lf 139104127639725) (lf 84122774184073)) (node (lf 12081004712) (lf 14832738507) (lf 3260675) (lf 12081004712)) (node (lf 15906250925) (lf 14497235142) (lf 3457359) (lf 15906250925))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 1013430876934635680) (lf 138548935098396)) (node (lf 6107127827) (lf 1679561) (lf 134156727763122) (lf 6107127827)) (node (lf 126456052383911) (lf 114363102478478) (lf 3391773) (lf 126456052383911)) (node (lf 96768768688270) (lf 16711885001) (lf 3342691) (lf 96768768688270))) (node (node (lf 44533509398543) (lf 136901614297269) (lf 128108608413863) (lf 136351925076026)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 1693419988130267224) (lf 8117288054694580748428)) (node (lf 15637881001) (lf 1008921229322190992) (lf 3244331) (lf 15637881001)) (node (lf 1466419) (lf 120960977551514) (lf 3309941) (lf 1466419))) (node (node (lf 99516339658901) (lf 103916399648939) (lf 59930565173323) (lf 1835104)) (node (lf 270353) (lf 14698520779) (lf 16980549869) (lf 270353)) (node (lf 12550791339) (lf 7852499029) (lf 3391803) (lf 12550791339)) (node (lf 4094074931) (lf 123709890977997) (lf 3506559) (lf 4094074931)))) (node (node (node (lf 1269903) (lf 31339772796951) (lf 6510338127) (lf 128653061865496)) (node (lf 119307280490633) (lf 139100906021021) (lf 138554371571884) (lf 119307280490633)) (node (lf 56628540153895) (lf 15906611405) (lf 3350935) (lf 56628540153895)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3277139) (lf 8707709976289488486540))) (node (node (lf 5301739535) (lf 3825655849) (lf 194621209395299) (lf 113261912113206)) (node (lf 14698127515) (lf 1630279) (lf 66528306159701) (lf 14698127515)) (node (lf 3825541159) (lf 53331750412365) (lf 3473695) (lf 3825541159)) (node (lf 3288719405) (lf 123709622395033) (lf 3211625) (lf 3288719405))) (node (node (lf 6493974569610265067656) (lf 136901614280857) (lf 127558852591782) (lf 128656685744206)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 16712114361) (lf 8117414157133615890572)) (node (lf 32438747504683) (lf 63228026183699) (lf 3457327) (lf 32438747504683)) (node (lf 63225878470707) (lf 53332555817037) (lf 3449251) (lf 63225878470707))) (node (node (lf 1237015) (lf 103366643826858) (lf 1630362445917274154) (lf 1884262)) (node (lf 6509830173) (lf 15772278987) (lf 16980484285) (lf 6509830173)) (node (lf 3288703019) (lf 16443416787) (lf 3408193) (lf 3288703019)) (node (lf 7852204085) (lf 121510733455517) (lf 100065222246416) (lf 7852204085))))) (node (node (node (node (lf 2617434119) (lf 12148170901) (lf 123709890863261) (lf 126453501706256)) (node (lf 3691175943) (lf 4094124085) (lf 129758144315562) (lf 1982578)) (node (lf 123705863905425) (lf 6241755211) (lf 2072801) (lf 123705863905425)) (node (lf 7315267629) (lf 14832803989) (lf 3547567) (lf 7315267629))) (node (node (lf 1663147) (lf 1396146674501730326) (lf 1843297) (lf 102265050841116)) (node (lf 7969822190145161576584) (lf 1135011022429847708) (lf 1666395641519685682) (lf 7969822190145161576584)) (node (lf 10847144912192706764806) (lf 12322848423588720623686) (lf 3383707) (lf 10847144912192706764806)) (node (lf 1360113478899417126) (lf 66526963769369) (lf 3318163) (lf 1360113478899417126))) (node (node (lf 5301985295) (lf 3825639449) (lf 1892455) (lf 138550679928886)) (node (lf 85837127663781805736280084) (lf 15503843527) (lf 136905641320629) (lf 85837127663781805736280084)) (node (lf 11879653543) (lf 114912858316945) (lf 3227941) (lf 11879653543)) (node (lf 11215841098488869093392) (lf 12765570287955624935450) (lf 3244397) (lf 11215841098488869093392))) (node (node (lf 7674638256168252833928) (lf 33539064487963) (lf 1621353597059530792) (lf 126458467762266)) (node (lf 1288081172622163982) (lf 1663051) (lf 136904835801273) (lf 1288081172622163982)) (node (lf 1342130966160048171) (lf 133055538430163) (lf 3162419) (lf 1342130966160048171)) (node (lf 133602945179827) (lf 68725987057749) (lf 3416479) (lf 133602945179827)))) (node (node (node (lf 110512261243017) (lf 16443187381) (lf 9298167940976811344076) (lf 138548129792016)) (node (lf 1253401) (lf 8389107765) (lf 68726792478765) (lf 1253401)) (node (lf 1417385) (lf 7315628109) (lf 3187075) (lf 1417385)) (node (lf 12684992683) (lf 14564352151) (lf 3342661) (lf 12684992683))) (node (node (lf 13758505101) (lf 100617327796375) (lf 15101305049) (lf 128653330300956)) (node (lf 6107144219) (lf 175925887369248) (lf 133605898215603) (lf 6107144219)) (node (lf 127005875364007) (lf 114912858300615) (lf 3244315) (lf 127005875364007)) (node (lf 96218744414351) (lf 15101272265) (lf 3514795) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 8120639513) (lf 1612345848116068390) (lf 126456320278586)) (node (lf 121508719730837) (lf 7047028807) (lf 1135043461982617780) (lf 121508719730837)) (node (lf 12416589993) (lf 123709085556881) (lf 3162407) (lf 12416589993)) (node (lf 97318457409680) (lf 120960977617098) (lf 3391859) (lf 97318457409680))) (node (node (lf 3422740499) (lf 1414163272303001626) (lf 128108541313192) (lf 138553095848026)) (node (lf 270365) (lf 129206509478091) (lf 1711436585663037500) (lf 270365)) (node (lf 12550774955) (lf 6241853525) (lf 3522871) (lf 12550774955)) (node (lf 133053122248883) (lf 68725987057693) (lf 3408255) (lf 133053122248883)))) (node (node (node (lf 1269901) (lf 9002857885867424759956) (lf 9298154428528259072156) (lf 113259898847256)) (node (lf 119307280507029) (lf 139100906021045) (lf 130307900154029) (lf 119307280507029)) (node (lf 1368103) (lf 15906480331) (lf 3285391) (lf 1368103)) (node (lf 12684992653) (lf 14497235094) (lf 3490127) (lf 12684992653))) (node (node (lf 1171471) (lf 100617260679318) (lf 1859683) (lf 100067235512366)) (node (lf 6107389979) (lf 1745097) (lf 133605831098546) (lf 6107389979)) (node (lf 126456052433063) (lf 114363102445710) (lf 3490077) (lf 126456052433063)) (node (lf 96768768655502) (lf 14564270233) (lf 3424615) (lf 96768768655502))) (node (node (lf 114908697043081) (lf 101717107875993) (lf 127008828350631) (lf 138550948364346)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 1693419988130267192) (lf 8117414157133615939732)) (node (lf 15637749897) (lf 1008921229322158224) (lf 3309867) (lf 15637749897)) (node (lf 32439284441139) (lf 120410617757850) (lf 3252619) (lf 32439284441139))) (node (node (lf 117108525703317) (lf 103916399648923) (lf 58830516477995) (lf 136354475212896)) (node (lf 6509830161) (lf 15772262603) (lf 16980549853) (lf 6509830161)) (node (lf 129205167055019) (lf 7852433429) (lf 3522875) (lf 129205167055019)) (node (lf 7852171315) (lf 139103322218715) (lf 3539327) (lf 7852171315)))) (node (node (node (lf 1400975) (lf 31339772698647) (lf 794719) (lf 1245208)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 1990771) (lf 6789122479188201341064)) (node (lf 30239724199943) (lf 14832738445) (lf 3449251) (lf 30239724199943)) (node (lf 1433647) (lf 66526963769429) (lf 3359067) (lf 1433647))) (node (node (lf 43433863553039) (lf 3825655833) (lf 133606435250403) (lf 119858981978166)) (node (lf 120409073885339) (lf 56630151028807) (lf 68727329415253) (lf 120409073885339)) (node (lf 3825606697) (lf 53331750412361) (lf 3490079) (lf 3825606697)) (node (lf 3288719401) (lf 1794139) (lf 3342697) (lf 3288719401))) (node (node (lf 7674566190327676371080) (lf 136901614182553) (lf 127008761233574) (lf 1687630)) (node (lf 2214813719) (lf 15638077641) (lf 136905641238745) (lf 2214813719)) (node (lf 58827026571307) (lf 1522279351851835410) (lf 3506479) (lf 58827026571307)) (node (lf 11289668611578937106450) (lf 68725987057755) (lf 3187075) (lf 11289668611578937106450))) (node (node (lf 1677910035) (lf 103366643826842) (lf 1630361895557480490) (lf 138553901154406)) (node (lf 6509830169) (lf 15772377291) (lf 16980353213) (lf 6509830169)) (node (lf 4094009387) (lf 14295916693) (lf 3440961) (lf 4094009387)) (node (lf 4094074901) (lf 139103053766861) (lf 102264245534736) (lf 4094074901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaea346c3650729 0xb5419a468f85ba 0x17b429c46918672 0x15ea34ac57b0d27) (w 0xe9c30f46978bda 0x39234cc6890cea 0xd1c19a469b816e 0x161629285848d3b)) (q (w 0x14fc15885230b05 0x176e2ee85da8d3f 0x10fc22c457f8afe 0x1a8e1db82ba8d43) (w 0x10b2352c5ed0ab1 0x1aa607c86a7883e 0x140a355c6930b51 0x1ab629185f58bea))) (q (q (w 0x1ac607486af8a7e 0x1ace29385eb0a05 0x17b42f546b58bb2 0x10b435bc5030b52) (w 0x1aee2f685728d73 0x4342c685a70a95 0x136235fc2b30d7b 0x14842dc46b58d6a)) (q (w 0x8ca360c4510b73 0x1a5c2ac46c38292 0x1b1617c83ce8ab3 0xf3a363c14d08e1) (w 0xc4c34746c986ca 0xcda366c3370d97 0xd2c15d46cf8042 0x14942a046d1868e)))) (q (q (q (w 0x1b4e0bb81b88a83 0x9f236ac121034d 0xf8431846d783d6 0x173429e46d98cd6) (w 0xa2c31846db8aba 0x1b7e03e82328dbb 0x3e4370c0b701cd 0x1b3636683388dc7)) (q (w 0x1b9633e812d0c85 0x1812373c1630351 0x199a374c0f901ea 0x177c2b34667858e) (w 0x4340f085430acf 0x1bae120822283c3 0xe62107c20f099d 0x39a376c2d505ba))) (q (q (w 0x1aec2bd46ef8db6 0x14842ae81aa8d77 0x1bce074853d0de3 0x3a237ac12f08b5) (w 0x16aa37bc2af0d2a 0x178a2d5c5e50bce 0x16bc2d646f98a4e 0x165237dc5830b5b)) (q (w 0x16bc2cb45958b9a 0x15b22afc55f0b2f 0x1be429c451f8a3e 0x16a42f6859e8a73) (w 0x167e2f385748adb 0x2f432546f98a76 0xd2415d46fd8176 0x1c0616383308dff))))) (q (q (q (q (w 0x140a37fc3f50dfd 0xbb41ea45f18be2 0xeb4351470387fe 0x1486290855c8d47) (w 0xaea2c0c6f10b01 0x17342f946f1868a 0x6ac2aec5030aba 0x158629285608e0b)) (q (w 0x8da0b6c16d0369 0xffc15d4707825e 0x1c2e2f385e48e13 0x9ba291c5230a7d) (w 0x149e2bd85270ae6 0x4342b885e10a89 0x78c28b85688a7f 0x162415945178a92))) (q (q (w 0x43428e854c8a93 0xacc0fd86bc8a3b 0x15a602881b88a9b 0xf522b8c01d0371) (w 0x8c13e457385f6 0x10aa386c27f0d7b 0x1bec157470f8d6e 0x1c460bb84868df7)) (q (w 0xaba389c43f0909 0x17b42c945818b02 0x168238ac5a90b27 0x165429e47178bce) (w 0xe1c067807a8a7b 0x8419845958422 0x4bc0dc4719866e 0xa3414586348e37)))) (q (q (q (w 0xabc34b85ea8e3b 0x1a5e14985eb8a06 0x94234fc69f01d1 0x10e433942518a7e) (w 0x1ee103807a8a7f 0x1c7e31680af0cc9 0x1c8602881750369 0x18b433c83e50cc9)) (q (w 0x1c9618d849c8e47 0x1c9e15b82b906b1 0x17422e0c5ed0b81 0x176426d45d18bba) (w 0x80c105827e89b7 0x149e29382ac8bdb 0x150c394c5df0a19 0x57c395c10d0002))) (q (q (w 0x173e2f385ce8e5b 0x1a0a397c1630359 0x156415747318482 0x143400045598352) (w 0x12ec253450d8a1e 0x143e2f3855a894f 0x156e11f82410c45 0x1222292c5250aed)) (q (w 0x188e0118577804a 0x1cce00f80210911 0xf3c384c3fb0e11 0x17162e685c48e6b) (w 0x17360c781930369 0x9ba39bc1470369 0x58c23e473983ba 0x1cf62f385c28e77)))))) (q (q (q (q (q (w 0x9b239fc43908fd 0x143c2e147418a4a 0x16242ef859a8a1f 0x170e1f986fe8b37) (w 0x18e437fc1c10c15 0xb0c1d482ba8e87 0xe623a2c39b072e 0xf5a3a3c3af0586)) (q (w 0x17742db474986ca 0x177636181328b6f 0xcd2361c2c70671 0xfd415d474b803a) (w 0x1d3e1c082ba8e9b 0x74a3a8c31507a5 0xebc15d41d38226 0x75411b47538752))) (q (q (w 0x1d5e1bd82ba8eab 0x73a3a6c3f30e99 0xe520e7c1d1021e 0xd2437841d1865e) (w 0xd260a48132865f 0x1622378c5dd046d 0x162615980010e52 0x75e0eb81db0e55)) (q (w 0x8da394c213099d 0x7ac141475983d6 0x104c15c84148eb7 0x105601283388827) (w 0xf523aec365072d 0x12c23afc3ff05e6 0xec2fe4761870a 0x145c08646378c6e)))) (q (q (q (w 0xc6418f80608a2f 0x6ec0da87428ec7 0xc440c586be8ecb 0x13cc124824d06ee) (w 0xab406380c909e2 0x62e2bd85330bc6 0xdde07286ab0851 0x12da299c75107ad)) (q (w 0x115c22146ab83d6 0x1d9e2f3853a8ea3 0x10a23b4c4bb0d69 0x1c5c2f746b78d6e) (w 0x1db628183c30ed7 0x62a3b7c41b07be 0x62e0778293015e 0x1dc616f82d508b9))) (q (q (w 0x1dce1e98025079d 0x12a23bac2930559 0xe2a3bbc47f04d6 0x16821c5c3930722) (w 0xeec15d45a18ece 0x2bc1e343bb877a 0x84c13e43bd85d6 0x2b407247678412)) (q (w 0x1dee163839a8ef3 0xaa239bc7370371 0x943a5477d8a0e 0x1dfe24984828e97) (w 0xa23c0c1eb0965 0x5ec3ad47838056 0x10b619f842c8f0b 0x140a3c3c6af0d35))))) (q (q (q (q (w 0xfbc35b47898bde 0x1e361ef86b68f17 0x140c2f285e70bdd 0x163e2c782b28bcb) (w 0x140a2f7c6ad0b45 0x14942fb45f38be6 0x15ba356c50304e6 0x8942fb856f8b0e)) (q (w 0x3fc35b45878a06 0x1e462b782288f1f 0x1e4e19a801f0911 0xe5a3cac2c90729) (w 0x4cc1184797873a 0x1e6e16483988f33 0x116a3cec14f0469 0x1e86236879f825a))) (q (q (w 0x1e8e26381e70965 0x117a2c5c58b0565 0x1e22363c4590d8e 0x9c42bac5750bce) (w 0x138627082328f4b 0x11ba3d3c0b704e5 0x79c25a47a9829a 0x2dc1e347ab898e)) (q (w 0x16362c682b28f5b 0x133a3d7c2f3079d 0x1ec625884b70412 0xf419487150855) (w 0xace2cd82b28f67 0xf5a2cdc5af0b45 0xea43ca45a38182 0x1ede01384828f6b)))) (q (q (q (w 0x15d413747b9890a 0x15fe2bf82ac8aeb 0x1dae281876b0789 0x1eda3ddc2c70729) (w 0x39a3dbc713087e 0x108c34d47bd807a 0x1b8e20f86e28d37 0x23c6c41b0f19)) (q (w 0x146c00045198a32 0x144628880008a37 0x2289c5130001 0x150c08640018a2a) (w 0x150e2a2810c8a2b 0x4322a2c5470219 0x17dc281410d8a96 0x14d62f385348a07))) (q (q (w 0x14da296c5af0a59 0x177c2c845378b5e 0x152e2ef854e8a8f 0x150a288c5e10a21) (w 0x175c28945438bc2 0x15162eb85448a27 0x22a7c5d70b15 0x169c29840018b96)) (q (w 0x14662d385188a63 0x146a2c5c5a70b19 0xa2c156451b8af2 0x163616886be8af3) (w 0x119623184650d7d 0x15aa2c8c6b30af5 0x45c11a456b8a32 0x16be1bd87608b4f))))))) (q (q (q (q (q (q (w 0x172e259837d096d 0x1e22ebc2910a39 0xac2108c0d90422 0xd6c25a45df8b22) (w 0x179e12681e08bc3 0x17de2fa852301c9 0xab23b0c5850559 0x128427845918b22)) (q (w 0x1efe0c8849c8943 0x1f0e24187c18912 0x1b7a3e2c07d0731 0x162c2e446df83aa) (w 0x119a0c4c1890922 0x12922e4c5430b7a 0xd6c1cb47c783aa 0x2bc1f283c48f93))) (q (q (w 0xace159835e8f97 0xaea3b6c2eb0ed9 0x12a23e6c40b081a 0x3fc15647cf886e) (w 0x1f4e1ad83948fa3 0x12423eac3670729 0xb1422c44918b8e 0xd7e2ce835e8b8f)) (q (w 0x120a2cec43f0f61 0xb141cc47d7887e 0x1f6e1b184b08fb3 0x13243ed43838706) (w 0x1f6e04583988993 0x1f760f384cb0965 0xfc62a785a507e1 0x1dca2a7c0bd07a9)))) (q (q (q (w 0xbfc2a745a586ca 0x1f8615e83988fbf 0x10a23f1c2c50729 0x1d222d5c4f10b56) (w 0xbfc1ea47e5817a 0xb6422d47e78182 0x8140f747e988be 0x8920f7c2830502)) (q (w 0x7a425947eb83aa 0x2ec14044cb8996 0xac23f7c17b0fdb 0xa342f547f18af6) (w 0x62e1f2818a8fe7 0x1f523fac5e509e1 0x1c323fbc2b7058a 0x1f43e447f983d6))) (q (q (w 0x1ff617383d48ff7 0xaea3ffc1eb0461 0x1efa400c40107fa 0x1efe2418489063a) (w 0x200e2a2855502cd 0x7c2402c13108b5 0x201e11b82350406 0x202616283b50731)) (q (w 0xaea365c3790d95 0x171a405c3b50756 0xc6434745c788d6 0xa34156468f8702) (w 0xe6422a8234901b 0x204614682ae901f 0x128a3bfc2f30efd 0x1332409c5f10ba2))))) (q (q (q (q (w 0x2c05348158426 0x138627084b2902f 0x9fa40cc3190575 0x7a425a481b83d6) (w 0x7ac3cc481d898e 0x207e0a9846e8f33 0x1592410c2c708b1 0xce22b2c1c70a86)) (q (w 0xbf419c4823809a 0x1b3c3804825809a 0x209e109827e8d9f 0x1292414c80107a9) (w 0x1f52415c4c103b2 0x1e4a416c2b70586 0xbf4361479385fa 0x20c63a583d4905f))) (q (q (w 0x13c2419c2fb0e01 0xd6c1cd48358976 0x20e615b8410906f 0x130a41dc38f09d1) (w 0x1d3a261c58b0baa 0xdc426145d5862a 0xcd2100c20106e3 0x20f602684c385fa)) (q (w 0x13161b184c50961 0x806279820109d9 0x17760f585dd0eb1 0xcc234ec2ef0d39) (w 0xb0c38c475985de 0x210610281ec907f 0xd9a3abc3150ead 0xb8c363484386f2)))) (q (q (q (w 0x7419c484588b2 0x212618d82ba908f 0xe52425c2490a39 0x213619883cb8796) (w 0xe52427c2c30d19 0x2c41e248518586 0x215621f86c690a7 0x13d426781130939)) (q (w 0x191c14e862489eb 0xa0242bc3df07c2 0xf64278485982ea 0xc341b9854c90b7) (w 0x324063813f030a 0xc361d98398830b 0xa0a1b9c24f0c89 0x10fc244454d82ee))) (q (q (w 0xa6414a81148c8b 0x217e059851a90bb 0x2186124828f0559 0xa3c15681fd09e1) (w 0x6f40df851490c7 0x219e05a851890cb 0x21a620384050575 0x21ae14382470559)) (q (w 0x21b60de81bf0219 0x21be14082050505 0xa02438c0bf0501 0x10fc1c1487382ee) (w 0x21d602883388707 0x21de39b81350371 0x116a3a8c49f0ea1 0x15b41e148798256)))))) (q (q (q (q (q (w 0x10fc3e0456d8852 0x131c25947c18fae 0x4ac0d9487b83d2 0x2bc21180e690fb) (w 0x211e163884690ff 0xf4a440c04d0669 0xc643a548838e12 0x221e20f8674910b)) (q (w 0x64c444c2050551 0xf541bd88189117 0x7b240cc2d507ae 0x223625b84b10412) (w 0xe62447c02310ed 0xb22365c3370d96 0x22461cd839705ae 0x12da449c365096d))) (q (q (w 0x22561b284b10412 0x12da0bfc17f0e55 0x22561b2889503da 0x8d244bc17503dd) (w 0x9c43b4899825e 0x226e19b8335058e 0x116422f814d0261 0xa2c07d82ae913b)) (q (w 0x227e18e849c81f7 0x117223ec50f08f9 0xb1c22f450f85c6 0xce440c83349143) (w 0x228e16282ba9033 0x12a2452c2c71139 0x7c411948a786b6 0x201c09981110292)))) (q (q (q (w 0x48c08d872a9153 0x48e24584868237 0xcd4161831906b1 0x15840d348ab8672) (w 0x22be0ee8222915b 0xb1c36186cb0ef5 0xde41c686cc8d97 0x22c6163845c871b)) (q (w 0x2052459c2c51139 0x11bc27445018a02 0x20560cc849c88df 0x1d5245ac40307a9) (w 0x10e42524755822e 0x121418b8488916f 0x11c01d86009173 0x22ee02386b08c03))) (q (q (w 0x22f632980ad0c61 0x22e424288150501 0xa343a08502902b 0x22fe28c85568e83) (w 0x16b42e9416582ca 0x230600e81b48ba7 0xdec1b348c38502 0x172c10743cd879a)) (q (w 0x10fc22f420f8966 0x231e21f845a918b 0x6ca464c20b04f9 0x1212465c14f0292) (w 0x173414048cd892a 0x80c46448cf82d6 0x53c0a481b09193 0x234e1a0865e91a3))))) (q (q (q (q (w 0x23561ef83e10c69 0x235e31983a70c21 0x236632683e10c4d 0x19ba193c2eb064d) (w 0x235646a862b07de 0x122246dc0210e91 0x12e42f048dd82ee 0xad415b84168bc3)) (q (w 0x1c8e46a872291bf 0x6d246ac08d072d 0xaea470c1750096 0x2302471c34f06a2) (w 0x239613e82830326 0xd561aa82b506ad 0xca21abc29d10e1 0x108417585f50b2e))) (q (q (w 0x239e17583c690e3 0x11c2474c0bf07a5 0x139e273815505c6 0x23ae17182d70d41) (w 0x116a476c12d03d9 0x11c440248ef88da 0x23ce107823291e3 0xcd247ac23503d9)) (q (w 0x13c19a48f785f2 0x44c15348f9869a 0x1b042f942a5854a 0xb7c23842a78872) (w 0x23ee17586848d83 0x23f61ca82d90f29 0x8c247fc01f0365 0x14444d490183e2)))) (q (q (q (w 0x23fe47f81b69137 0x240e1ec83d30e45 0x1d4a482c31b090d 0x1d4054490787ea) (w 0x14061c285009213 0xef23d6c4230f59 0x108c3e543bd8842 0x1ef621287bc8f97)) (q (w 0x17d2370c4230dc1 0xed4416490b883e 0x1db6210876c921b 0x122487c28b0bd5) (w 0x12ca024c5130a52 0x1132267c5cb099e 0xbe440c45298872 0xa9615282169223))) (q (q (w 0x11c2489c0231181 0x3723f4c45b0fd2 0x22e424e491580ea 0xbac23f4917890a) (w 0xb9617280129233 0x83a48dc08b0465 0x101c3a9420f83d6 0x247e0f28114923b)) (q (w 0x1a1a1bec37d0999 0x1d4a490c68b0976 0x9414042ed85da 0x24960bb88c29247) (w 0xf52493c0810a35 0xa6448f4929817e 0xa02495c2830502 0x24be0dc892d803a)))))))) (q (q (q (q (q (q (q (w 0xe5c1cd82d70e9d 0x7ac0f284cc8e9f 0x245c0ca8484899b 0x15de2bb82809263) (w 0xcd2499c12f0461 0x20d249ac01f004e 0x178427845e58bca 0x166c2f185e1878a)) (q (w 0x45249bc5f50d66 0x452464c8c91196 0x9fa49cc25504b2 0x209c3c0493b852e) (w 0x8c0138748904f 0x24fe056862a927b 0x1b9a4a0c0e70dc2 0x199223ec16308fa))) (q (q (w 0x24fa4a1c65b05d6 0x4d447f493f816e 0x18ec0b18640928b 0x25260578626928f) (w 0x157e0d4855f0651 0xf4a456c8ad0a05 0x252e1b285330e9e 0xb8e16c82e30d19)) (q (w 0x1a3422982fb11f9 0xb8c15d85d50b5e 0xd941e985330e92 0x23f60bf81a685c7) (w 0x1e02466c1711199 0xab2107c20f09ba 0x127226ec23f01e6 0x95404643218642)))) (q (q (q (w 0x11c379494d84ba 0x25461698466929f 0x1b9c32081210cf5 0x5440e6467b8356) (w 0x177a4a9c06300be 0x65403145df8482 0xf6406c49558336 0x2dc01d80e692af)) (q (w 0x1f4612787d092b3 0x1d9a2ebc28f0bad 0xf9c2c7495b8046 0xbfc244495d87d6) (w 0x69e0b481a692bf 0x7ac267817b0ecd 0xe8c21647678f02 0x258624f8900885b))) (q (q (w 0x2392092c0070249 0x12c0b648e582ea 0x23be09588ee82db 0x1ac2248c5450921) (w 0x3e42c8454580fa 0x1c5c2f04963883e 0xdc0db45e18e16 0x259e043850c92cb)) (q (w 0xef2159c2b30789 0xf8442949698b42 0x1abe35787bc92d7 0x113422882cf08d1) (w 0x25be059850c92db 0x2144b349718a2a 0x25ce020851892cf 0x122439980231031))))) (q (q (q (q (w 0x6340ca848692eb 0x25e609788fe92ef 0x1e7a4bdc3d90d6d 0x16fc4b6479f82aa) (w 0x8c24bfc51d12fb 0x1b824c0c2050416 0x25cc4364983808e 0x1cee175873a930b)) (q (w 0x78a4c3c2410c49 0x5d43f641e38ad6 0x262605d892a8ad7 0x14be289852f0171) (w 0x262e07486db0359 0x78a4c6c51910d9 0x71415841e380e6 0x264600c80da931f))) (q (q (w 0x1bda4c9c3df09e1 0x125c24349958076 0x265e11d8514892f 0x265224bc171092d) (w 0x234c30549958382 0xdde057837691a7 0x1fd24ccc3850999 0xdcc30947f587be)) (q (w 0x11c07443738ab6 0x1c1609087048c27 0xdac18280410b11 0xf141e3887f06ba) (w 0x1adc38b82d10a82 0xf843c4870f0a06 0xf841bb435d815e 0x70401f855886d7)))) (q (q (q (w 0x183412085fc807f 0x183c1ef860286ef 0x18c4149868a8b13 0x18c4057866a8c1b) (w 0xfb41f4858e9337 0x26760ea857487db 0x1b82480c12d1201 0x1fcc3d285230342)) (q (w 0x267e05b828d0bea 0x92412682890219 0x212c15649a18b16 0x1adc19f857b07da) (w 0x6a21f6c6b90d66 0xc2c0c4426984d2 0xf1a0c4c4ed09e2 0x1e243878717060a))) (q (q (w 0xcc06c430587ba 0xc2e30682ac8067 0x13b608a891f1275 0x18ea425c2090229) (w 0xa84019493b816e 0x268e01283228067 0xff44d2c07701a9 0x27e03a809e934f)) (q (w 0x22240bc257102d 0x79c48d40898a56 0x152c093452b84a6 0xac02f49a990ca) (w 0x26b60a4845a9357 0x15d24d1c9a301b1 0x10dc22849af83ba 0x26ce1ef867e9363)))))) (q (q (q (q (q (w 0x19824c3c9870c65 0x243a4dac63d0482 0xdc03149b781fa 0x4ce0a581329373) (w 0x19a634283df0cd1 0x4523d3c1630f4d 0x4c43f449bb831a 0x194c0b186808263)) (q (w 0x26fe0238648937b 0x187a4e0c0f10ef1 0x260c33540ff81fe 0xe9c32a49838ca6) (w 0xfbc31849c38c2a 0x11c43f49c58d16 0x10a243fc6350cc6 0x1e24e3c4270d32))) (q (q (w 0x34e06980d9070e 0x121a3b3c43f0ecd 0x2dc33749c98e4a 0x270446b49cb8cae) (w 0x21141cc48d79386 0x180c05b85fe939b 0x273e07480e50076 0x1a1a4e8c0bd07a1)) (q (w 0x27323b4c68b0ed2 0x20cc3fb49cd858e 0x208442286c70d82 0x44448046c1858e) (w 0x20ce15e88368d8f 0xe623b4c7690d11 0x5ec2444837858e 0x136e35984da9203)))) (q (q (q (w 0x192a46cc8d90c95 0x1ea4e9c627015e 0x246c1cb80a306fe 0xbfc3f249d58116) (w 0x1a0449088b68fcb 0x46c45648b78d0e 0x1de434d862a93af 0x18c41ae866a93b3)) (q (w 0x54c22d435d8d0e 0x1bbc0d449db825a 0x126418d89548ddf 0xb8400949dd8936) (w 0xb92170c05d00c6 0x66c19042e582ae 0x5b60e4816c8337 0x25aa190c421064d))) (q (q (w 0x107c4e043278836 0x253e212894e883f 0x10b2413c1e5104d 0x3d44ca441d883a) (w 0xdae20d836a885b 0x251245dc4251175 0x10943574945821e 0x108621088e68d5f)) (q (w 0x1fd2473c42312b1 0x3c41b5441b8836 0x1a2445b867c86d7 0x6460c881148feb) (w 0x1fa245bc199122d 0xaf43e24917825e 0x22840a686c08f8b 0x1f8c15d46c19042))))) (q (q (q (q (w 0x25661ce87c88fc7 0xaf4254875508a1 0x1d561cb839906b6 0x130e17e89c90985) (w 0x23fa4b5c4390ea9 0x230446d49958252 0x42246dc93d036a 0x270603280610056)) (q (w 0x1e142208827099d 0x277e05d89c983d6 0x142a4f0c0bd1051 0xa6c27649e3884e) (w 0x23443ff49e58502 0xa6c00e81150252 0x5d436b8283052e 0x25ec1ea48d183d6))) (q (q (w 0x1654052497b804e 0xbec38183d50d46 0x27940b784ec8b2b 0xb0c38182ba89db) (w 0x56c142855893cb 0x22b24f3c28304fe 0x169e140815b0b4e 0x1a1c39e83c10e7d)) (q (w 0x7ac3c4878f0bee 0xa0413f868102b6 0xdac318829d0fde 0x118c2c743c18cd6) (w 0x136c28d83dd07b6 0xf0403f80810f1e 0x1e3a1e0c24f0cd6 0x1cfe01383d507b2)))) (q (q (q (w 0x1cfc140828512c5 0x1a6430f824f0782 0xf0633e89e3084e 0x1bfc005810100b9) (w 0x169c00c801f0376 0x95c1ae829d0502 0x6f41f645a789da 0x165432f80470b02)) (q (w 0xa041ab82850c62 0x4cc08b813912f6 0x13b412b8639046a 0xa743f786808273) (w 0xd8415e807b054e 0xe741cb8399014a 0x45c09981390de2 0x177434385a7046a))) (q (q (w 0x13b41e082570116 0x1ee33e89e30c72 0x1f41b5808b0d31 0x18c4335835d0bba) (w 0x18e421380bb0182 0x22a203dc0f900f6 0x1f3401940a5893e 0x4ce02f8953001a)) (q (w 0xd1c3e689a50575 0xac02681330696 0xa244c689d68267 0x1e9c13881f500de) (w 0x140c2928681137a 0x4ca09cc653016e 0x1c3c34c86d90202 0x4e441e833b0d52))))))) (q (q (q (q (q (q (w 0x239c32f80410c16 0x19ac4c187870dc6 0x16a43298639084e 0x4ce2fa85230d66) (w 0x11c0d684490659 0x1a044de865f08fe 0x95e17382ff05f6 0xa2c4db81a10f49)) (q (w 0x22f41a3c63101ce 0x4cc12b83d50806 0x148c2cb85610e7a 0x18e42fa85030f12) (w 0x19f403d89e30ca6 0xaec1b187968267 0xcec1a584430d52 0x4e441e869d0912))) (q (q (w 0x1f4020865f0c16 0x17dc073898311ce 0x2ac32986390cd6 0x16a4011801d004a) (w 0x19f42fa85230d66 0x4e405e83468273 0x194c31c85f50a46 0x1ee03d81330156)) (q (w 0x1b6419389590d6d 0x3e403d41338c62 0x1f404588d680f7 0x188421c87768273) (w 0xbfc1ad83650c3a 0x17dc1ea83d305ce 0x22c09c89c30806 0x1cf42fa852300fa)))) (q (q (q (w 0x257a09cc7890b9e 0x93c35a425782f2 0xd1e14e856a864f 0x15121aec40307a5) (w 0x6ec0d88235006e 0x4a44b185eb0472 0x5d414084ed050a 0xdd4193861e8363)) (q (w 0x1ae418483f10116 0x1acc2d4841d0d6e 0xc9c1d38138864f 0x100c1ea82fb0cbe) (w 0x1de434d88bd0cd6 0x148c275807d01ca 0x4ca09cc6530bea 0x19ac32985f50b36))) (q (q (w 0x136c14484648267 0x15ec12787d110d6 0x268415843278d66 0x15ec02a83430bd6) (w 0x72c08a40558d66 0x354019806300ea 0x154305802b0202 0xf6c19d83270c3e)) (q (w 0xdc35b86b907b2 0x119423b844a8687 0x9cc144828702ce 0xf2403782bd0aea) (w 0xd6c2ab851b0732 0xe8c3cb858b0b1e 0xd0c0b3c39d073e 0x1b8c18280050266))))) (q (q (q (q (w 0x67c3358787016e 0x14942fa859b0a46 0x194c2f885b70a06 0x1bc28641338362) (w 0x39c2ba8549000a 0x22f4145841f07d2 0x194c2fa85230c62 0xd0e006805e84e7)) (q (w 0x1ad4127861f0202 0xfc41b483750576 0x234c20e8273018a 0xbec00d82f50cbe) (w 0xcec18483d50042 0x16a435b86b907b2 0x1a02062c3bf0d66 0x1a1c3aa843904ae))) (q (q (w 0x3141ce894b0886 0x16dc0d881390266 0x13ac3c485f10b9e 0x31603d89e30cfa) (w 0x16dc03e839d12d5 0x17dc35b86810b9e 0x1a1c24487890be2 0x30446886d90886)) (q (w 0x19f403d89e30176 0x31401180250156 0x45414289148267 0x2c0dd81c90bd6) (w 0x182c080805f00c6 0xcec19380550c3e 0x1adc35c83d907b6 0x1f4371800502ce)))) (q (q (q (w 0x148c2cd85250b6e 0x140c2f885f7060a 0x30c329819f0bea 0x7400b80ab0cd6) (w 0x1bc0be872a80ab 0x15d43d28249049a 0x18c414589b712c6 0x39c0028055017a)) (q (w 0x194c2fa85f70a46 0x2ac33e807b0266 0x15634480f9018a 0xf1203dc20701b5) (w 0x17d42cd86b712b2 0x36a062c5f700fa 0xde43cd41338712 0x4e64488367056e))) (q (q (w 0x59e39989310369 0x59a0d8c24d131d 0x16bc207416782f2 0x9ce212865e840f) (w 0x19aa184c1750505 0xd8c3a243278846 0xf3a1b4c345065e 0xebc41641d183a2)) (q (w 0xdd617d883086d7 0x1b1a1d3c361065d 0xdd413943c18f3e 0xfb63a9888687d3) (w 0xd141f683a703a1 0xc9c443827307d2 0x213416182ba83a3 0x221c1f983f5085e)))))) (q (q (q (q (q (w 0x742139c1d104e6 0xc9c13988870862 0x1ec43ab87be83a3 0x48433e42738b5e) (w 0x18e4193c6430dd6 0xfb6451868c87d3 0x1b221f8c17510ed 0x5ec24343f385fe)) (q (w 0x198c210866e87eb 0xc54180441f8d0a 0x1c5c1e2866a8603 0x3bc2fd442383a2) (w 0x2dc1e2442581ea 0x2dc062442783a2 0x112607c865a818b 0x108a232c0f90ce5))) (q (q (w 0x18aa23bc07d0f92 0x3cc308454581de 0x7444ce89368b17 0xc742d784168b2b) (w 0x1fca2d3c7b7087e 0xadc20745cf83a2 0x15740d645fb856a 0x1992308c1d10242)) (q (w 0xc74103461d81f2 0x1652103c7b7087e 0x16561ec80b7051a 0x19aa310c2eb0d01) (w 0x47411345958b2a 0x165434542438486 0x17be2f788528b2b 0x187a2c5c0ef0b15)))) (q (q (q (w 0x1a660e886750f1e 0x7443b688530c5d 0x1aa60e887890e2e 0xd6c1cb807d13b1) (w 0x7442fa85230d52 0x1b1e28385948d53 0x18b2371c76d0d01 0x3e438b8673077a)) (q (w 0x1aa60e886a90f12 0x1cfe07c80ef0c59 0xf6433586a90cbd 0x250c3d646a98d8e) (w 0x110444647458ce6 0xd6c1cb87e30116 0x16b43a289c7084e 0x98c3c485f50e2e))) (q (q (w 0x102c20683d903a2 0x3e43a2440b8b2a 0x102c0e887890e2e 0x19ac35486c707b2) (w 0x109e27d87b68817 0x7ec03582410bcd 0x5f40638853055a 0x17ac29a87170b0a)) (q (w 0x1e2428185750f4a 0x19dc31680b10516 0x74424f83d90d8e 0x2c6204867480d7) (w 0x1042035c06b0b2a 0x1edc21f831d0992 0x7ee2838664818f 0x20e2035c59500d6))))) (q (q (q (q (w 0x74406245e7856a 0x1aa61248514818b 0x1ac1ec80c50cd5 0x7442f7862c80d7) (w 0xf643ca835b0a0e 0x31428385e6818b 0x2c42058595084e 0x3e42ca81fb0b2a)) (q (w 0x1ae2ca850500d6 0x18c2062c43f1165 0x19d40e886b701fa 0x1ac217839d07b2) (w 0x2c62ca80b101fb 0xe7435b86a301fd 0xf6405880ff83a2 0x165407e840d00d6))) (q (q (w 0x7441b9859080d7 0x1dd42f0857c8163 0x18c430f899b049e 0x21fa07ec1d10d12) (w 0x198c31a868512d2 0x183405840fd81fa 0x23944c0877c8163 0x18e20fdc70d025e)) (q (w 0x1c3414281fb01fa 0x1ac32980b103d6 0x133a07ec41307b2 0x7ac4e4878112b6) (w 0x194c07e84410162 0x104a058c58b00d6 0x11dc2fb40fd8866 0xf644cd81d10f12)))) (q (q (q (w 0x2c605884130766 0x2c40fdc0ef0c61 0x17fc4dc80e68163 0x17ac35785410376) (w 0xa4c32480af0a06 0xc7c07781d10c4e 0x189c32b84170632 0xdec3da440b80d6)) (q (w 0x109c07e840a884f 0x237c20980b10b4e 0x102e18a83f481fb 0xfd407e4477863a) (w 0x109c20b831d062a 0x2c446f84130b4e 0x3f607786348163 0x18a2058c0b10cd5))) (q (q (w 0x4842fe43f58f96 0x142405844178c0e 0xd043d940b18826 0x109e0e8855c8827) (w 0x1932209c1d10825 0xe3c270455d81f2 0xf64371865e89c3 0x10bc3f1859186b6)) (q (w 0x2c42858407080a 0x182c0e588e08b2b 0x2a22d3c6210826 0x169a2f0c25f0016) (w 0xa6408a867501f2 0x14241ec881d0ad6 0x17be06583088b4f 0x197a2fec4af0ad6))))))))) (q (q (q (q (q (q (q (q (w 0x169e32985fd0b4e 0x15ac14c88ef0229 0x1ac32985a710f6 0x23522d3c0b10b2a) (w 0x1c3425584e904be 0x1fb40b7881d022a 0x194c1ca84530ff2 0x17f62ca806b0162)) (q (w 0x16a42e089190d01 0x56c07686750852 0x10dc05d828101a6 0xcb2316c1d1073a) (w 0x197a31ac1d10c42 0x207428483d90c5a 0x17f4405831f0772 0x1ac05885950ca6))) (q (q (w 0x12bc05d827e8bfb 0x1ac05886530bfa 0x1bfc30085588bfb 0xc640ad801f12a6) (w 0xdec257840f0506 0x18e4035865311aa 0x279a316c67501f2 0x2c37f86e90c02)) (q (w 0x97c27480a90956 0x194c23686390c5a 0x4b4118462d80d6 0x18b4357c1eb1272) (w 0x1a12316c06b0ca6 0x56c25c89190b56 0x16a42e08283096a 0x18d22d5c1d10852)))) (q (q (q (w 0xa41cd8037057a 0xa142d58275011a 0x74421485a90b26 0xd6c310856c8b57) (w 0x74421b80f90b56 0xe741dc865f0cea 0x32c14283010c5a 0x1abc06680cf01a2)) (q (w 0x17f414c8295022a 0x1ac05885090ca6 0x3462d3859507b2 0x235425689ad09d1) (w 0x1ba44a7456d88da 0xe5c3b1807d0dfe 0x12b408b81470296 0x15b412f84e908b6))) (q (q (w 0x7c0b7811508da 0x142405d827f0502 0x18e4329865f10f6 0x182a12fc6530ff2) (w 0x56c00f803f12a6 0x15b42f08052807f 0xfa029c2830052 0x14c00f89530dd2)) (q (w 0xa1431c887b022a 0x1e8408a403f8532 0x33414c887b007e 0x197c12f80cb019e) (w 0x1424329831f0632 0x187c0418612807f 0x1504029c1d10c86 0x19d407c84290b62))))) (q (q (q (q (w 0x197c1dc839d0c72 0x138435540cd83a2 0x194c01f80cd03d6 0x169c06885af081e) (w 0x1ac1ec85950a12 0xfe33583010162 0x1ec2066c0f70825 0xfc22085af0b22)) (q (w 0x97e28480d18cd6 0x9fe1dc839d0d31 0x9fc3ca835b0dc5 0x34412f865f0bf6) (w 0x1fe201fc3d9007e 0x19aa068c1eb0bde 0x74402a403f807e 0x1ae035865284bf))) (q (q (w 0x9fe1bd83810f29 0xab40dd82851185 0x235400780a88603 0x45446480d1095e) (w 0x33c14c88150506 0x10cc2b580cb052a 0x101420387530576 0x3e01f81770162)) (q (w 0x2a618e83150e21 0x81c054827f081d 0x1ac01f800f0bf6 0x10fc0628272801f) (w 0xa0c065827c8153 0x11c0ea81ad02b6 0x19f432183270242 0x147c31c806b0cbe)))) (q (q (q (w 0x2a42f985210be2 0x744058803f001e 0x1d9c4ef400f8d12 0x1ac01f80b1001e) (w 0x9fc23b840e801f 0x142400740a980d6 0x19f40908642801f 0xfc10380a88163)) (q (w 0x141c007c00f0bf6 0x15bc03e87ea807f 0xd6c281874f096e 0x2a60e883d90eda) (w 0xe7c38b80850565 0x1e242fb830505a2 0x2bc0e8870f0d6e 0x196c32c86610c52))) (q (q (w 0x1c5c1de8630818b 0x19ac34081d10f12 0x127c1ec873f018a 0x31a062c643007e) (w 0xac2063c00f0a0e 0x102c20840cb8602 0x31c01f85e704fe 0x1ac062800f09f6)) (q (w 0x1db407f87d2807f 0x1a02062c66b0d02 0x1104120866b0152 0x31e07c86768153) (w 0xb1433a80c50cbd 0x102420683d90f9a 0xfc00784fb0f6e 0x197c0548688818b)))))) (q (q (q (q (q (w 0xfc007840d018a 0x18fc3b686408153 0x12c41ad865f0152 0x3c27b83d90882) (w 0x1ac14e87ef018a 0x1daa01fc00f007e 0x141401f40a983a2 0x13fc386403f801e)) (q (w 0xfc007806b03d6 0x74402a8674801f 0x1e5413f8366807f 0x24743fb4055801e) (w 0x754293406b90d2 0x4bc44c82370472 0x33e0e880e4818b 0x10a2068c1d101d1))) (q (q (w 0x74407340e583a2 0x3a60e880ea81cf 0xf12075c1d1078d 0x7441e140ff83a2) (w 0x9ce0e8842a840f 0xca2159c1d10791 0x744195430183a2 0xc760e8832c8633)) (q (w 0x1ac218fc1d10ded 0x744379432783a2 0xcae0e8869e8653 0x1ada196c1d10d2d) (w 0x7443bc438183a2 0xf0e0e88586877b 0x1ad21e2c1d10d65 0x74428143c783a2)))) (q (q (q (w 0x101e0e885f08793 0x17d2204c1d10f11 0x7442f9440b83a2 0x10460e886ac881b) (w 0x1ae2209c1d10bed 0x7443a0442983a2 0xa9e0e882a68857 0x243a219c1d11025)) (q (w 0x744387447783a2 0x13860e8855e895b 0x179227bc1d11281 0x7442ba44ff83a2) (w 0x149e0e885de8a07 0x22b22afc1d10bd5 0x744382456d83a2 0xc160e883048aeb))) (q (q (w 0x10b22c3c1d10f49 0x7444cf442d83a2 0x16560e889ae8b23 0x1da22d3c1d10ddd) (w 0x7444c545ab83a2 0x177e0e889d88b83 0x136a2f0c1d1139d 0x7443c544db83a2)) (q (w 0x179e0e887868bcb 0x102a0e8c1d10c25 0x1d3402a45eb8b36 0x11f6175847c8bdf) (w 0x17c6067869b1291 0x3422f9c11712d9 0x5dc2bb45f5807a 0x17de3e283188aef))))) (q (q (q (q (w 0x1aa2fec02b01a9 0xe942c7406b87f2 0x1a5407343a58742 0xcda07dc0ad01f6) (w 0x11c18c4613809a 0xcf41ee82728633 0xe5c104837c8c43 0x82627485050466)) (q (w 0x146a314c0ad01cd 0x4f40bf462d80fe 0x6ac0d4806d000e 0x15042b080d101ce) (w 0x1c28d417f83f2 0x74407381ab00da 0x7e602386930d4a 0xaba32cc71504e5))) (q (q (w 0x5fe2c282b102fe 0x1fc0488069019d 0xb643d4823480d3 0xee412d83990412) (w 0x1a662a083c88d2f 0x1344d5469f81d2 0x1ab638584088d4b 0x372357c3b30869)) (q (w 0x66e24e819b0332 0xd406a809d00cd 0x1ace08884708d63 0x104235ac1bb0abd) (w 0x4bc22f46b782c6 0x1ae644581b488bf 0x39a363c5a10565 0x194a2ccc5990a82)))) (q (q (q (w 0x14f43de46e383ba 0x166418046ef8602 0x1bce1e287f08b33 0x19ec32785750c75) (w 0x1bde37c82708cf7 0x1be6256871f0825 0x177e2ef85f10c95 0x32a2f8c3d904e5)) (q (w 0x1d841e4470582ee 0x1a5634a80ce8e1f 0x73608881130399 0x145a38ac5c50819) (w 0x50c2e4451783ea 0x1c7e2cb840a8b93 0xaca3a0c3df0959 0x12342c6474585d6))) (q (q (w 0x12b41c084bf091e 0xf142f184f109e6 0x140b0872a891b 0x148c20980e704e2) (w 0x12fe204859f0816 0x12b22c6c03d0ddd 0x7fc39546ef87de 0x2440a080030306)) (q (w 0x34404982b100d2 0x70c0e286a88007 0x15e2034c2af055a 0x141c01f409181de) (w 0x50609785050127 0x70e14b829b0229 0x247c08a820b0465 0xdc2e641ff8252))))))) (q (q (q (q (q (q (w 0x1dd42bd869301ce 0x9dc07782330472 0x18c40a0868b0156 0x123214bc1ff0532) (w 0xd6c26086751206 0x1fd425484a50a12 0x50c11c823303aa 0x17442c2844d055a)) (q (w 0x101c1e4832d0b6e 0x19f408b86810872 0x1a1c31882850d16 0x1d6c221848503f6) (w 0x6640c78299052e 0x7fe0a0812f03fe 0x20cc054429790b2 0x18c434083e5054e))) (q (q (w 0x30405d866b0aee 0x2ac345867d022e 0x4bc2218687052e 0x5ac0a081ff0dae) (w 0x50448f86bc8283 0x50614b81ff0252 0x64c08a41ff846a 0x50410581b31196)) (q (w 0x5d449781ff02ea 0xc15641418282 0x7fe34a82ac8007 0x6ec0778695055d) (w 0x18c405582851182 0x50403e82830176 0x182c07a831e852f 0x6cc01b804b0376)))) (q (q (q (w 0xa1414b822f0372 0x15c214bc14100fa 0xa5c13e8281045e 0xa920a0c1750282) (w 0x8bc44d42978506 0x226a14bc0a3052e 0x11fa14bc29704a6 0x90432a429b8e2a)) (q (w 0xcb61a6874a854b 0xaec1c28387052d 0x6e402f800d10d2 0xcb428389350036) (w 0x23e41a68435062a 0x13c0e483b3022a 0x1eb4313404f8396 0x2bc07542978c56))) (q (q (w 0xc5604c839681d7 0x177c14b80eb0a89 0xf2420485410e2e 0x248c18a80a300fa) (w 0xf641c389530326 0x10d443487570576 0xbc402f83bb001a 0xd3401080270036)) (q (w 0x13e17d82e7009e 0x13e027834d1101 0x3ae33580b70ca5 0x104214bc7910791) (w 0xb741ac431583ba 0x436143810c865b 0x8f4144897101cd 0x157c2a080870476))))) (q (q (q (q (w 0xe1e1e483270de6 0x259c13782870a29 0x25bc4cb43e581c6 0x75c1f284130786) (w 0x8f402183c90a4a 0xabc15883870512 0x25d20ebc3c50af6 0x100c494438785f2)) (q (w 0xc76023831c87cb 0x157a194c03b0651 0x23fc0dd8859050a 0x12c374801d045e) (w 0x3cc30d44118a12 0x14fc338447f81f2 0x14fe1898904891b 0x4ce4cc81330999))) (q (q (w 0xaba2b8c08b0b15 0xbdc24345798c1a 0x186e45d865e8b9b 0x14f60e8853d0639) (w 0x1cfc37480bb0bf9 0x10440dc469581da 0x186a208c22f02ea 0x186e208863900fa)) (q (w 0x1dc04b84cd09d1 0xeac27440978456 0x79404b80790712 0x22c23f40798456) (w 0x17204bc5090c36 0x24ac015815702a6 0x3b439f86e90176 0x133646986748713)))) (q (q (q (w 0x186e076805d0dd1 0x1a1a354c4ad0ce9 0x199a35ec44b0872 0x19d433486bd1366) (w 0x1aa415e84070b6e 0x45419c833b08da 0x5ec01389351032 0x7ac00f827902de)) (q (w 0x1414284809703ca 0x207c4e0416f88c2 0xb6404588a105ca 0x10b4305804d0c26) (w 0x1d2c140828500fa 0x9e622286a90676 0xb9606080bb0e45 0x19ac31882fb1251))) (q (q (w 0x19d41ec83df07de 0x141428482790d16 0x66414042798c72 0x11b419c8115003a) (w 0x121c480844308a6 0x7ac0b7827905fa 0x104404b822f03ca 0x13437f855e82df)) (q (w 0xc4015835884f3 0xc634883350052 0x564045890d0021 0x24ac018804d039e) (w 0x9e401440118a12 0x8ac0088889032e 0x14142088639012e 0xa14117816f03d6)))))) (q (q (q (q (q (w 0xdf441d401184ee 0x44018c5050b46 0x7ac0b7822b03ca 0x19d41ef866a8023) (w 0x13a425c86ad09e2 0x4417d82f11016 0x5bc284822b050a 0x4604b85050d16)) (q (w 0x1d2c172833b0df1 0x1aa20acc0c10176 0xe4427481330e46 0x24d419c80310676) (w 0xa0400f8019004e 0x5640b7822b03ca 0x1f404b85090a0a 0x9d4008403183d6))) (q (q (w 0x1a3c27440118062 0x254c03c86950a02 0x7ac13a82990712 0x3b420885050456) (w 0x1ba40158097009a 0xc628480110e7e 0xac018808b01a5 0x3b439f86e90176)) (q (w 0x460f285090022 0x228436182fd0889 0x1e631188148063 0x1b82016c02d05c1) (w 0x17b408a40978d32 0x265408a40d38292 0xce418983368267 0x104c36f850282b3)))) (q (q (q (w 0x65e22a87a882df 0x211a0e7c0110469 0x1d2c14141e5804a 0x13e4386422b926a) (w 0x8d60f584b3041e 0x9c11a86c30881 0x8d63ff817b003e 0x2ac05d857103fd)) (q (w 0x1ffc11c82350506 0x1f40f587f9050a 0x19d436c8272846b 0xcec1578765069a) (w 0x16a42bd801d0046 0x9de48d858a84eb 0x9dc13a8693019d 0x2ac3fc828503d6))) (q (q (w 0x7ac11580c10176 0x8ae11a822d00fa 0xce422083930d55 0x115c413811484eb) (w 0x9c19c8275025a 0x1d6c3c2818f003e 0x8ae3fc82350456 0x34e3ad818f01a5)) (q (w 0x7ac25984f9041d 0x4544728348831f 0x7419c818f08ae 0x52410580d3004a) (w 0x1fe411582370466 0x206a0a4c65f03d6 0x7ac119823701a6 0x63e0e7823081a7))))) (q (q (q (q (w 0x73e15b83611105 0xb2027c107009d 0xadc13f402d821e 0x3ee07780fa841f) (w 0x97a115c1010d61 0x22c34b423589a2 0x9de060830884eb 0xcd213cc1bb12c9)) (q (w 0x255a13fc6911092 0xb8615982070156 0xb20cbc2d9032d 0x1684073402d803a) (w 0x12743dc42d981fe 0x30c00b80dc8693 0x185412786548187 0x91612283c686b3))) (q (q (w 0xdf643c815310f9 0x13da1c4c0b70e89 0x39a208c93f0dee 0x1e72216c4f713a6) (w 0x23ec3374453828e 0x89c0f981e289ef 0x36439f44f98452 0xa9431d450181da)) (q (w 0x190c1208688854b 0x180437f85a68ae3 0x169e120880c8b43 0x11c32f46678cda) (w 0x189c14986568cd3 0x30c06b46278e3a 0x35e2a385ba8187 0x18e40ad80370c21)))) (q (q (q (w 0x120c46e848904fe 0x12222a3c2ef0572 0x27820c8c4830322 0x1d0c2af448985f6) (w 0x1a9c19f895c8b77 0x61c28a466d81ca 0xab409f84f310c6 0x5f44014697855e)) (q (w 0x612136c26d0d57 0x141c39f418585a2 0x22c12d880e85a3 0x1ac62f584208d5b) (w 0x836053820d0141 0x161a35ec93f13a5 0x8419146d782c6 0x1be649d863e8dbf))) (q (q (w 0xab4139818501c9 0x14d42bd85a9055e 0x1c56145853b0d26 0x113238bc749001d) (w 0xe5a09ec145027a 0x11a20a2c363075a 0x155c0b4444d8b7e 0x155e1a686fe88d3)) (q (w 0x21d238ec0f50c15 0x138c422472b85fa 0x23ac15d44e388b2 0xac10843838706) (w 0x70401d817e8423 0x1396272818e8e8b 0x19d23aac03b0c15 0x1d141e4475781f2)))))))) (q (q (q (q (q (q (q (w 0x27e129809e8e8b 0xfd21f8c05107e1 0x102c2cb859b0632 0x3f408a816d0c72) (w 0xd3c15d83610a8a 0xaf419d834d06a2 0xd6c2128817061a 0x27541298507072e)) (q (w 0x1cfc1d980ed0116 0x24d401440fd8b16 0x1343a582f1005e 0x94e01b83268053) (w 0x106a0e9c11103a5 0xc36387838109a6 0x55622d81550fd1 0x12fa1fac8b70909))) (q (q (w 0x104c0e281f300de 0xa342e7870f0a06 0x22741c9888c838b 0x116e0ac82ba8837) (w 0xadc1d583630f29 0x7b4420807a8757 0x116e163845a80f7 0x196a242c7bb06c6)) (q (w 0x25ba25fc6730d62 0x134e06880cf0072 0x24922a2c86b12e1 0xfd60bb83f51262) (w 0x196e0df824b0de5 0x2d420980710565 0x1c3a038c40b0b36 0x196418046b1850a)))) (q (q (q (w 0xf5c1e982e707b2 0x16a42f883ce8cb3 0x39c2cc869305ce 0x6122ccc6590156) (w 0x1bbc38781858a6e 0x14de1f7840b0bca 0x85e03a825d042d 0xce2101c2030e0d)) (q (w 0x18b41d2425d804e 0x54c0a3845c8bcb 0xd161a2875882a7 0xf0a2f8c1931191) (w 0x99e209870f04ce 0xf62fa803d0bed 0x6cc49985f104f9 0xdec25a45f1825e))) (q (q (w 0x1c7c19045f7870a 0x18b646286868643 0xf6e1ed83dd0a91 0x10041fe880b07d9) (w 0x1966449868687bb 0x1a1a377c3f707a5 0x67c45244b7896e 0x133e26786868e0f)) (q (w 0x39a259c4b30d0d 0x7ec2af47598d32 0x12823b0c6530dba 0xf1428180a90bc6) (w 0x1d8e284873e8943 0x26923acc0470eb1 0x1d9e00d88e3004a 0x3d607a80f30bf1))))) (q (q (q (q (w 0x27423b4c04b0f05 0xf3a3b5c2fb1002 0xdd617d8375074e 0xdd43a685c3107d) (w 0x7740d2829686eb 0x1c4c34341a5862a 0xc561b28686852f 0x1a1a0f8c49f03e1)) (q (w 0x7a434341e783ce 0xd96263868683d3 0x1a1a1d3c4b10d0d 0x10fc34344b1896a) (w 0x111624f8444887f 0x1a1a255c4ab0d0d 0x127c1b344af895e 0xd8e1b1868686cf))) (q (q (w 0x1a1a0f5c1eb0d0d 0x127c22144b58e92 0x131e3d886868887 0x1a1a2e1c7ab0d0d) (w 0x127c3ea459d8b3a 0x132626486868e27 0x1a1a350c6a10d0d 0x172c34345af8b5e)) (q (w 0x131626286868b97 0x1fda3a4c7d70d0d 0x1a343434777893e 0x1de63cc86868d1b) (w 0x1a1a3bec8550d0d 0x22543434781909e 0x1e1624f88068f07 0x225a3c3c7c10d0d)))) (q (q (q (w 0x127c1e64789893e 0x1e2e24f8920879b 0x1a1a3c7c7ff0d0d 0x22343434791903a) (w 0x1e6649e86868f2f 0x1a1a3aec75d0d0d 0x252c34342e385c6 0x132e26586868f37)) (q (w 0x1a1a3cec7dd0d0d 0x1914343479f8f46 0x1e8e47986868c8b 0x16aa295c52b0d0d) (w 0x127c36045ab893e 0x1e9624f87f48d83 0x1a1a1b5c49f06d5 0x127c09c436986d2))) (q (q (w 0x1e9e46d86868273 0x1a1a1e0c49f0781 0x1b24343400f801e 0x1ea63fc86868d93) (w 0x1a1a1f6c3ed0d0d 0x127c104475b8eb6 0x9d624f82748413 0x1a1a3d5c8c70d0d)) (q (w 0x34c34341498292 0x7be24f81ee81a7 0xc23d6c49f1085 0xfcc3434031893e) (w 0x1c5e38b868687e7 0x1a1a3d8c7e50d0d 0x169434345dd8bba 0xe0e1c186868b4b)))))) (q (q (q (q (q (w 0x1a1a20dc41b0d0d 0x5143434485890a 0xeae1d58686828b 0x1a1a035c49f00d5) (w 0xf74343449f8bee 0x17de36e865287bb 0x1a1e0e581c90229 0xf0a3d9c3730de5)) (q (w 0x8c4c847b583ba 0x1944153864e8f6f 0x1ade0ee86b68f7b 0xa8a04ec09d00bd) (w 0x82c13047c18326 0x15c1dd843484c3 0x15e0068869006a 0xcaa1ddc1d50961))) (q (q (w 0xfd4402432b8472 0xfd621f83f48f8b 0x135a3e4c1bf12fd 0x1d622bfc2410afe) (w 0x88a3e5c0ef015e 0x2272092c225024a 0xb5c28747d19146 0x143e0d2869e85af)) (q (w 0x3c631580f10cc9 0x6221ddc4b90775 0x178c13980e50742 0x90415640e58b52) (w 0x5be11c816e8313 0x8221d0c3f911d1 0x18ae045825b0772 0x184a3e9c04d0dd1)))) (q (q (q (w 0x1b4419946138da2 0x11fc1294333809a 0xcc4045807d065e 0x1f5e282868a8fab) (w 0x10923eec07d04a5 0x1f743f1c0ed01aa 0xdfc411801d002a 0x1f5619c87d506f6)) (q (w 0x1784363c0b70d8d 0xac23eec6030bfe 0x15ec39681a1048e 0x196c038829b0082) (w 0x52421c8327078a 0xbf430187dd0c12 0xc942fc860705f6 0xec19345f985ce))) (q (q (w 0x12122fcc35b0bf2 0xca2018c0310ee2 0xa0c3ee41c18382 0xc408b822f0382) (w 0x17e417d8027004a 0xcdc07a82e706b6 0x1f41c7808b0faa 0xca6363869a8383)) (q (w 0x157c142827b0bfe 0xdfc19745f98c06 0xf6417080db0216 0xd6c15982070d7a) (w 0xe42a240db8bd6 0xac406880cf0496 0xa241e485850a82 0x9ec06d86190c96))))) (q (q (q (q (w 0x157a01cc0f5050a 0xcdc00d803901ea 0x6ec0dc822f0bf2 0xbec0138025036a) (w 0x22c07a81c10c72 0x1f41ad87d505ce 0x1bca01cc7d50042 0x67206dc05d0376)) (q (w 0x126406d805b0d62 0x96428281150026 0xfc23f8239129a 0xcdc1a6834b0062) (w 0x134116808b071e 0x6c17e82f10072 0x16e3ea80270faa 0x123412f801101d5))) (q (q (w 0x101c20985d10952 0x1f4018823103aa 0x461b1838f06b6 0xa0c33583290ca5) (w 0xd6c03e8011045e 0xcdc1a686d108fe 0x13402d82e70116 0x9c17e82fb0072)) (q (w 0x1f8a008c7d5004a 0x35201cc01d002a 0x193202dc01b004a 0x16a06dc6650652) (w 0x4042fe419d8206 0x461c980108203 0x155c01d83770de5 0x13d425941b5869a)))) (q (q (q (w 0x192c26985488383 0x148c4e583df07d6 0x104c214836f0b12 0xce2103c4ad0816) (w 0xcda118c2fd04a6 0x1ba4118425384a6 0xe4c412839300fa 0x1d5407b80d08463)) (q (w 0x102c291860b0cea 0x1f419988750c72 0x3de17d83610726 0x18ea13dc25d0371) (w 0x21da194c63f0652 0x1af4209425d84ba 0x1e2445281368697 0x4dc39f834a826f))) (q (q (w 0x13419c80250202 0x1f404687190e4e 0xdfc11884450022 0xe3c1c9871306f6) (w 0x16c39f402581ee 0x14413d413781da 0x178408085de84f7 0x16c00a83388697)) (q (w 0x69446c405b81aa 0x1af407880e901fe 0xd2c076864300b6 0x3a600e841480b7) (w 0x102c291859b00b6 0x1f4046827b0c72 0x1c4c1bd837f06b6 0x9407b838f0726))))))) (q (q (q (q (q (q (w 0x9c0f740258022 0xdc19c84130156 0xdec0128695064e 0x4403e871306fe) (w 0x9607b8393071e 0xec020841709f1 0x98c1f886390c6e 0xf2420983270ade)) (q (w 0x16e25782828077 0x121401382df1042 0x2292078c6cf0672 0x3c4028801f00b6) (w 0x1f4309803b01d2 0xe4c0128363071e 0x1f4129403b8022 0x178412e863880b7))) (q (q (w 0x102c1938523006e 0x1cc4135829a81d3 0x14141148227054a 0x104c1e482070ade) (w 0x36c1948821086e 0xb9c16582df022e 0x14443a845b0062 0xcec36880e906b6)) (q (w 0x1a642f0403186c6 0x16c36880310c72 0x3dc1c7807d0076 0xe4c01283630462) (w 0x1b4437440318022 0xee018802506c6 0xbc400d83430575 0xec374804d0666)))) (q (q (q (w 0x2341c9802506c6 0x96008803101da 0xc631c81b5064d 0xe4212819d0671) (w 0xcbc218837f0062 0x1f42848719069a 0x4404680250726 0x142436088768063)) (q (w 0x9c1978363088a 0x1cac0288875066e 0x441c980250062 0xe441d686cc8023) (w 0xc60088850804b 0x19ea01cc367001d 0x18e422287d1084e 0x16e10f86f28077))) (q (q (w 0x36e3dd8011106d 0x202c06d40e9873a 0x3de03e879a81e3 0x132c466837d0229) (w 0x3fe21f83f502ee 0x1d4a0bbc2fb1031 0x1d343b941a5868a 0x6d618a868d058a)) (q (w 0xc540da842f0ee5 0x1f401b86ca836b 0x36c3478700840f 0x36c3d6877a8463) (w 0xac413c80d084a7 0x59a12ec5850a82 0x9ae21f889d0a0e 0x14243be82b70b39))))) (q (q (q (q (w 0xe9c25b884b092a 0x18b4350814d087e 0x70213cc363052e 0xaec1cc846b045e) (w 0xa5c45c838304f2 0x9ac350862d087e 0x11c415a87868383 0x9c0c8879f0f3a)) (q (w 0x1a840a6843f0382 0x228a0a6c26b0c5a 0x7060a6843f1172 0x1f143cb426b86c6) (w 0xe5c3f48471045e 0xe0c14b849d021e 0x7042e582b71172 0x141c1358509087e))) (q (q (w 0x70401387488383 0x141c15c878684d7 0x9e60e0826b0902 0x10fc08881e71009) (w 0x9ec476819084f7 0x23d20c8c43f0f56 0x65c23881550222 0x23c20aac43f0322)) (q (w 0x55426787a30222 0x16741c9816702f6 0x141c0a6843f0a12 0x9e40e0826b0902) (w 0x554162814c82ab 0x55603f8926829b 0x7060de81bf0a39 0x1d3a135c3610575)))) (q (q (q (w 0x33a13cc40f06f6 0x11b43d5427b8dee 0xaec1c187d8852f 0xe041f0866a8537) (w 0x124c17b874885e3 0xca621f84c90536 0x1a241a1c5a70ca5 0x6421a2c68b0c86)) (q (w 0x4c21a5c1ed0d66 0x5e41a584cf0222 0xa6c15a88b9062e 0x4c621f879706c6) (w 0xe0c14d8363072d 0xc5c48081308537 0x1682098c29b087e 0x1404030831781d6))) (q (q (w 0xa8c0c889db02ae 0x1ccc0a684cf022a 0x10b20abc639087e 0x197c02381ad0db6) (w 0x1ca410a85010f6e 0x79c3f484b3022e 0x18e409881570222 0xc6c3c980190e2e)) (q (w 0x5e40b9817b0e92 0x56c15c8023004e 0x53421f829b1172 0x1e843cf81148263) (w 0x186c18b4157887e 0xa5c0a3814b00c2 0x10fc399814d022a 0x104416c864a80c3)))))) (q (q (q (q (q (w 0x1d8c31386bd0cd2 0xd94259807b0e46 0x55c3cb835b00c2 0x1c5c24186390636) (w 0x5e40b9817b0d96 0x188c399801905ee 0x10fc14d88b902b6 0x1e641948131029a)) (q (w 0x6621f829b1172 0x5fa030c5710e1d 0x143203dc3c9008e 0x9f43294045808a) (w 0x6b4098c15b04ca 0x1bc0fa8865008a 0x89c111852703aa 0x190c05886890ae2))) (q (q (w 0x1484203851f0cbe 0x1160308285081a 0x4c60ea82850261 0x4c430880050a19) (w 0x15c4113806f0cfa 0xfa40fa88650162 0x149c03084070a3e 0x4c63448643033e)) (q (w 0xc9c03e804d0d95 0x259c0fa8514828f 0x51c0d182270446 0x147c0de86ff037e) (w 0x190c20380610a4e 0x18609885710d12 0x118c22582cd09a9 0x52e2208782828f)))) (q (q (q (w 0xf6a0abc16f0e1d 0x10a41c0833f12ce 0x1343a9832c82df 0x5ce19c8331072a) (w 0x19a407c816f064d 0x19ac1928643073a 0x1b020c8c6390cea 0xc620f3c0db0772)) (q (w 0x5ec03c42158e3e 0x39c29c84f280f3 0x99634581fb0c1a 0x32443183110921) (w 0x1c2c29a860d04ca 0x1a2c3ba813f0a76 0x1a4c2bd85790c62 0x15e4132818701ce))) (q (q (w 0x32607386930af6 0x1c3a132c5070ce9 0x684314427d8bee 0x102c3b085870a46) (w 0x7ec2fb86310ca6 0xa5e0cf86f08343 0x104c13e821d0a05 0x119a13ec5f70ca6)) (q (w 0xe8433a429b8b7e 0x18e215cc1fb01f2 0xf14022857b0e0a 0xb6621386e6859b) (w 0x15b2188c6390d02 0x1034290872f130a 0xc6645e80c8862f 0x1f3a18dc4390d01))))) (q (q (q (q (w 0x15c031432986b6 0x15e1a6804f00ca 0x1a7a032c7450c71 0x1e343eb432d8cd2) (w 0xf242b782268697 0xdbe32186390162 0x1bcc0fa81830ac9 0x47407985f509ba)) (q (w 0x19f411382250242 0x15ec20585230cbe 0x8fc1e4856f078a 0x48632180830c86) (w 0xaa40ad80bb0eb5 0x43c03e87a90b82 0x1a2408b85050222 0x93c3c787790bba))) (q (q (w 0x3cc0a086390472 0x1a4c2bd82ac821f 0x1f43d481d1050a 0x19a408786f10223) (w 0x5040f5863901e6 0x39a087c65f0242 0x34c2bd80ab0d26 0x22ea088c111055a)) (q (w 0x44411c823300fa 0x19a43d4828501e6 0x197c0a081eb0c72 0x486060879a8223) (w 0x18e443786870f4d 0x182c1ca82bd0a7a 0xae404680cd0d46 0xbec1ec875b0cbe)))) (q (q (q (w 0x14cc03e879905ce 0x30409083d707a6 0x2162066c3150cea 0x8431c82770d72) (w 0xaf432f853d0f32 0x241c3a683950f02 0xf5c1e986ef05ce 0x3341d0863101de)) (q (w 0x2ac20941f5862a 0xe8431880ef03ea 0x48403e8315019a 0x3be079861e819b) (w 0xc3d480830c85 0x14b42918585050a 0xe7420583c90e1e 0x187c1d88689049e))) (q (q (w 0xdba001c3b301de 0x190c1f8823f0106 0x43e08783250292 0x5d406583c50af5) (w 0x102c29180528243 0x190c11f81210c72 0x43c06d81110cbe 0xc2a029c0030c3e)) (q (w 0x141c017810705c2 0x1d0c2cd8585050a 0x102c1e4870f0242 0x1a2432185710a4e) (w 0x115c0e184ce805f 0x14ac11b87a90dca 0x1424017821903d6 0xb1434082bb05d6)))))))))) (q (q (q (q (q (w 0xe6433584470032 0xc1cb836306b6 0xbe066865f00a6 0xf14345818b0c61) (w 0x10d434485070206 0xb2416586ed0a12 0x334335800f005e 0xbe02980030732)) (q (w 0xfc431c85090261 0xbc19280db0292 0x238c38e402f8006 0x7ea029c0ed086a) (w 0x3c3a3810790d2 0xe5c1b1802f00a6 0x802001c0cd0006 0x1a2c1ef876f08ea))) (q (q (w 0x13441a5850505a6 0x10dc2a386810262 0x16dc0588451089e 0x102420386390e16) (w 0xaec32183f10606 0x36c16181490cfa 0x19d4066866b064a 0x18e2017c2bd0eae)) (q (w 0x1a2c31a83470cd2 0x1db43b785970db2 0x6434082eb0816 0x19d4066866b0592) (w 0xd8c017865f057a 0xe5c001839906b6 0x15ac36c876c80a7 0xb3431c82850d02)))) (q (q (q (w 0x15c402285850312 0x1a2412f83c90c86 0x48a022c65f0cd6 0xba4340820102f6) (w 0x1dbc3b6870b05ce 0xf7c268835b0812 0x1141a585050d16 0x19ac02982cb058a)) (q (w 0xbc32f87570cea 0xe641cb835b06c6 0x642017c0cd0006 0x1a2c05d834701a6) (w 0x19ac178878d0c62 0xc3ab8675019a 0x11632f802f073a 0x1b2c02880610c71))) (q (q (w 0x34e1f8863880a7 0xc940a480530262 0xbc1ce834b008a 0x1d5c33a80cd0cd6) (w 0x5241f840038006 0xaf44d8402f864a 0xee40ea8395096e 0x147c2db861f0452)) (q (w 0x2c4203823f0ae2 0x19f4017863906de 0x190c001801100fa 0x182017c3250292) (w 0x5241dc83b30eae 0x11601780db064a 0x22c412284df0d11 0x89c25881170972))))) (q (w 0x101c1e1851f03aa 0x187c11f80db073a 0x4403e8639008a 0xc940a486430006) (w 0x1440124045805e 0xbc06d8045011a 0xbe00183250292 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801926),(1,12550586482),(7,121510666289266),(8,14161666199),(12,129208119640178),(18,977394928861765774),(20,114363102503057),(22,6494033124652630605969),(23,13893066866),(24,118761148981399),(25,76472675437228434505547921),(28,995415378645115086),(29,4746608795493227689332519303774222),(30,100955858448253203230490641),(31,136354878718135),(36,2877899250978227609606),(39,1013423727491358865),(42,8486497689285307252936),(43,68009715026031669142495374),(45,247724370401951767),(48,1117006519255556128),(50,11677204497),(52,14316114619603850887185),(53,1040455223813054579),(56,50032745381907),(60,138554237534395),(61,43433930907680),(68,14462490561363849658374),(72,175925820325917),(73,139104865796279),(75,50031738748942),(78,537328847096122236276697055372),(79,55315034689386229911437448),(82,8486340044054076768371),(84,50583642456090),(88,126456051392551),(97,66498963705999737239085204),(98,571983612963129055019895357466),(99,136354475212833),(100,76168082497304775570440206),(101,11806758476523107713056),(102,14698373234),(103,157232310468630),(104,157232310435854),(105,1035941726299537454),(107,2957639),(109,15503917263),(114,8356662276777069475202611024232473),(115,157232310468622),(116,15503843417),(117,14631256091),(119,1245217),(120,136904701501644),(122,10201727009),(123,120406858940439),(125,265738768240222222),(126,114911247302689),(127,1058472918575865970),(128,8117274542246364086417),(131,123709890822177),(134,1819487788522111016),(141,3800263492206267260946),(146,767611684168065468537604784168),(152,1117019163639275552),(153,824257699667894444),(155,1008927276434358305),(156,1035947774888296563),(158,1612345298024603689),(160,12550856879),(162,117108257243250),(163,113652235457531251960594505),(165,8634112174819372351602),(166,129208120254578),(169,127006882013353),(170,27447730199),(171,824191721117319194),(172,113813212414094),(178,2140029502325308669958),(179,138554237534383),(182,11745468561),(183,29319808829436374234169367),(185,945869734893142214),(187,120410416038030),(191,1950085030084870158),(194,71281717476027459592656562891572617242),(196,1441218405239021600),(199,1121499123901980838),(203,15637995687),(205,76171071383316655280201876),(206,8302025736698287300756),(208,102265050751002),(210,1058469622054510790),(211,747805852612901954708832616486),(216,1441218403963764753),(218,127008694296690),(224,224853617942575),(226,4612167936025257263121),(230,12148154542),(231,139102919499930),(232,1288072927291637782),(233,12148154512),(235,355816809846669344),(240,34456378341592113233592338),(241,4206118886174890352646),(242,15503843483),(243,1040455772629311603),(244,102816485367922),(245,102816619585650),(247,842273197286178931),(248,102266662445171),(252,15238852620565615075360),(253,1277985),(255,270246766115504150),(257,8523229028602338467990),(259,127007484731407),(260,75264192533139554221342835),(262,7969808679346279465096),(263,126458669998286),(264,544757696257672149703024877713),(266,43985767284783),(267,75264635128894884081279129),(277,4462667441652123926058495919726737),(280,127008425763018),(282,126456119107681),(289,11437526317883373985814),(296,36269877760486248263516184),(297,1040451374582775923),(299,129207784661167),(302,15975668589030485000214),(303,136354878382177),(304,1116996623853338792),(306,2072672),(307,265743168031686678),(308,91276150149420264703877134),(309,120410684883144),(310,6368939076971017257972522568499240),(313,1585320401323032608),(314,1121522763334623347),(316,9298167940976811278486),(317,2213875024315052933142),(318,837755296289128474),(319,1067469673812541582),(331,1035928531555762223),(333,1837526379173314600),(338,1116994974383554617),(339,517972787932479526),(345,1558295504352788506),(360,16979820577),(363,127008157278374),(364,481917598943272974),(369,128107802738802),(370,1135030263950303325),(374,1013430327245922507),(384,1504246261309063182),(386,436899196801646618),(388,102816284008602),(390,37783396411922746918273056),(392,1053937974276128782),(394,14698569842),(395,32340942624705050115883026),(396,76169189527136880120037390),(397,128650578813027),(398,1504245711217672239),(399,270242368068960270),(400,481935193277063238),(403,2147663886),(404,1666456670857748530),(405,833192321490272270),(406,113252851990550),(407,123709286916303),(409,954876934013632657),(417,11806753945432401305632),(418,11807051250632135983136),(420,1135036313881903276),(426,123159329751184),(427,1139531114798727325),(428,1116994972370288697),(430,1139531116342124698),(431,1801502528748806162),(433,14295916658),(434,136905640812658),(435,119860996235379),(436,1013424829016227954),(437,1013429776818970739),(439,1035927981530742806),(440,36272091640011414164799540),(441,136351656902713),(442,15101288655),(448,53332488683552),(449,1058472920589369458),(451,129207784661199),(452,12765628834200420999227),(453,9003002016999626956948),(454,119311173279886),(464,1013430326775996573),(466,1837521980254421017),(469,1121522765348323442),(477,115456573587507),(478,1288061931168702486),(480,8523413677836462268531),(481,30790016974870),(482,413),(483,66528238829624),(484,432),(485,995415928669298886),(486,121510196109427),(494,9187519001732012286066),(498,1139531115805499549),(502,8523382169133691535474),(505,129207382007922),(515,420),(516,416),(517,428),(518,424),(521,2147696662),(525,69823804848835749483831410),(526,12987052816778052313120),(527,856730678146176996341057290266),(528,12765628834750780792858),(529,1878120897555611674),(530,10470162465),(532,53332220182560),(533,68723436568618),(537,63779392733266),(543,129208120270962),(545,15436898419),(546,15705333875),(548,123159127375905),(550,1837534625711849512),(553,100617193595030),(559,1040455772025577647),(562,128657893703713),(564,1819512527466627115),(567,75264635318065311360942248),(571,32438814507037),(574,267427390608980068933149515790),(575,15033630753),(580,120410416414877),(584,4021867631414115401768),(587,1058458625931436205),(591,121510330515570),(592,37783175028475312430604314),(595,13651153631026661179442),(597,134705409581170),(598,53332488618016),(599,124808731189362),(600,134154512908402),(602,120410080493682),(607,70730425516595134570651674),(609,9298217472873043673230),(610,136904366006386),(611,9298276030116244635762),(612,139103389261938),(614,123159127916625),(621,66527433523256),(624,24181431311148993462222862),(625,127008761389254),(626,1121524412870746278),(627,15638143161),(630,1139513522344231066),(635,9298212975317508284491),(639,563016481593065532),(640,8265132240304329556001),(641,32989308665882),(646,26105495558),(647,4243016879570935824406),(648,26373931014),(649,26642366470),(650,213308745809960),(651,34456636623030742931537938),(652,27179237382),(653,27447672838),(654,224853617901608),(655,3449143),(656,3481903),(657,3514655),(658,3547451),(659,66524144861216),(660,13208386729564038815782),(663,3320675157441081655302),(664,3318043),(665,120410617782426),(667,37782510801550379187413018),(670,2914918868504595922966),(671,129206643695786),(672,3547423),(673,216057524879400),(674,792299458421976331781299970054),(676,213310893555784),(677,3186983),(678,1058448728716075162),(679,120960977551517),(684,2213825487468602064910),(685,136349642858551),(686,123157785034785),(687,4026925088),(688,3547439),(691,3186995),(692,113811198918822),(695,3547447),(696,16644489273),(697,120960977592474),(698,463901001410535438),(699,1058470169864003759),(700,1441290429693034528),(703,4464634540573118095392),(704,2213825487468333629454),(706,3547457),(707,32989308600346),(709,10470228001),(710,2951834876848168452113),(711,224306009833544),(712,562999985160183840),(713,3383631),(714,517946946456313882),(715,3514703),(716,66196436693305054948753422),(717,3514715),(719,3416379),(721,120410617757883),(722,14765744242),(723,11806479223651947700256),(725,1135043453257449528),(726,3514721),(727,124259646742642),(731,3449191),(732,3481959),(733,95667175784480),(737,1121511768218574962),(738,3481963),(739,136904701657289),(740,3874275662226906292268),(742,129758144340138),(743,68723436552224),(744,3449203),(745,3039585),(746,121510599155912),(747,224858516987944),(749,3449209),(754,3579069212449608753158),(755,50031738748950),(758,102816753819802),(759,8486515705333084176584),(760,8523238035801391882410),(761,108816532386240517144068136),(765,1135030266232520905),(768,113259361722383),(776,463901001343385614),(782,123159932780577),(784,12986944727088460570656),(785,15772434587),(787,138550948626493),(788,1288061931168702478),(789,1121523862846251123),(794,12323478933583866413070),(802,1058472919582457970),(812,124259512238194),(819,792356586586802898517040226336),(820,13824811023),(822,123323420671523352985853984),(829,747786514375157185341655736334),(835,98967926202513),(838,120411020378226),(840,113813011112078),(841,3383583),(843,117279825469335655615528992),(845,1288079525166710806),(846,1058459725644046478),(847,1745010702),(849,14564294809),(850,7674777867757506666632),(851,1585320401054597152),(852,123151476981792),(853,3910943957748170448936),(854,9187528014428624052377),(855,1013430876397371545),(858,11878760480),(859,4243233054552609906714),(861,2629947),(863,3099395317540793450536),(864,1117019716349190259),(865,127007486197902),(866,1058466873409683663),(868,120960977551474),(869,127007485771918),(873,1058448728514674830),(874,11142297321521979711530),(875,481918149437284378),(878,10469482555),(879,8707854109071897649292),(880,1288079525166710798),(881,102262299353139),(884,15033565217),(885,1396182408629731366),(886,14027399318),(889,3758489632),(890,1044962122311065775),(892,981886985562406939),(893,194067829227552),(894,86322065391674),(895,9664077871),(896,127007553347786),(897,1139531116141191322),(899,1040455772629549103),(900,139103053766856),(901,3416445),(902,12617998514),(903,4026990624),(904,1062978718233223343),(905,981903480251269235),(906,86744006640063546397007898),(907,995408780903792754),(908,13960339654),(909,1040432130981970062),(910,1179681),(912,113812004274351),(913,1135030266030686301),(914,138554371612844),(919,11142315338119445266446),(922,1139531116342493384),(923,96218677321870),(924,11585073225236054728730),(925,109411771653779054783848495),(926,3416427),(927,15033663521),(928,563003285842821152),(930,3154378769),(931,123708951306390),(933,13960339611),(934,123709890977992),(935,121510129402006),(936,124807925784691),(937,15101272268),(939,1835041),(940,43433863675930),(941,842273747041992818),(942,120411019985010),(943,1139539913039519898),(946,93468153200689),(947,557139516310153269815631093905),(948,7453272829182474403985),(949,986403781008228509),(953,14765744338),(954,1441220603993653277),(955,1040451375187173491),(957,127007687565462),(959,1139539913509396685),(961,1017933924792713330),(962,837770147146154099),(964,842273197621723251),(965,138546586230899),(966,563003285842886688),(968,1121511768487010418),(970,1035946675645563080),(972,14698242162),(973,120406859235442),(978,111834936590387714158649394),(981,1058473471284396146),(982,119861331779699),(983,1058466873409683661),(984,129207314391154),(985,1116992773346951200),(986,517946396499173398),(988,15839617250),(990,70730646787462470421659686),(991,1135036313882042570),(992,1135011022429913265),(993,1135036313881903306),(995,1666430276203339874),(996,7261399774850182154168361883631654),(997,50033081049117),(998,139103053611165),(1001,123159195017249),(1005,118760544854169),(1007,129207382007965),(1008,14496743495),(1011,129207382007995),(1015,129205234262173),(1021,14496194583),(1022,120960977158219),(1024,121510733349021),(1028,136904701452438),(1029,16711885004),(1030,1441220604195176480),(1032,1441220604195110944),(1035,65288746528717261354746001),(1036,986402131404865678),(1040,127558852821199),(1044,986399382491603098),(1045,13651153627726985224245),(1047,129208120107150),(1050,14020088512500852293692),(1067,57128644878783260614418486),(1068,103366643802266),(1069,1711489362825216060),(1070,103916399558813),(1071,224854087524358),(1072,1441220608355901472),(1073,14020966716625668972576),(1074,213308745850927),(1075,222657211752454),(1076,123709890822301),(1078,222104838873135),(1079,102816485294234),(1080,481935193277063182),(1081,1058449279075868826),(1082,113813011087535),(1090,121509928083611),(1093,1135011021960126620),(1095,1035927981598662798),(1096,126457931743382),(1100,1040432681274695830),(1103,138554371711148),(1105,127007821758663),(1107,1666447868322136114),(1109,8265136754352538648718),(1111,11437499272096421175334),(1114,1139531115805253786),(1117,43433863675926),(1118,12483526683),(1119,20065697798),(1120,96768768688283),(1125,101716571013289),(1127,842269349196808334),(1135,1135028616763613340),(1137,123709286916241),(1143,1121523315976298665),(1147,1058466322915647630),(1150,6125438744705404038538038238920710),(1151,11812593830),(1152,129207784521915),(1155,123709890978009),(1156,65288783476248604570755208),(1157,3506273),(1160,1058466322848104590),(1161,11812593819),(1163,9150625516330956480680),(1164,13355924648408021327914),(1166,123709890961565),(1167,842273747646120104),(1169,111613048217770),(1173,6899906535768945041562),(1174,103366643761295),(1186,1035927981665935533),(1187,8633913996085943459883),(1192,1621353597059670056),(1194,8744693534779314937998),(1200,6863017558368784269427),(1201,6510051384),(1203,26105798679),(1206,108816532174561988472799270),(1207,213858971246598),(1208,2176950012070290743302),(1209,222654258888719),(1211,129206173704365),(1212,127005875372207),(1214,123323642009937538569273382),(1215,886401339703391376240919511078),(1219,1116992773615460380),(1220,842273747042107549),(1225,14020088509750865256508),(1229,14631010331),(1233,584374197137547170308611612812),(1235,66196547657538609962229900),(1236,252556090431464459462022324230),(1237,7674566196924947480712),(1242,1117005969499996217),(1245,98967926169768),(1246,128655343083563),(1247,927843781712404495),(1250,138548934877277),(1254,1117019716349190294),(1261,1040455771018895529),(1262,9298226494914899878030),(1264,120410080870557),(1266,9335038906177552965786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522525,get4 s2522525 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522525 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1161e383bb0785 0x9740fd80bb0611 0x89c08b800300fa 0xf241e1851f03aa) (w 0xc03e8571080e 0xa1434b40538c86 0x19d442c850d07be 0x142405580b50086)) (q (w 0x1f433580cf064e 0xbc282868b0cbe 0x1024385840b0a46 0xc06683c90b0a) (w 0x43c2848756821f 0x78c159405380a6 0x1141e3835b03ee 0x254426b40458786))) (q (q (w 0x78c28d81f70b7e 0xbac022832d00e6 0x19ac131814d0d02 0x102c2cd83c30d12) (w 0x47c1b784470bb6 0x101c28f82270232 0x1f4017865f019a 0x18e432185710006)) (q (w 0x1d5c45d404580a6 0xc03e804500e7 0xbc32f80530c72 0xc03e8072808b) (w 0xbc32f80530c72 0xc9a022c0450a12 0x18e430f866901e6 0xbc02281410116)))) (q (q (q (w 0xaba001c00300fa 0x16142b080e704d2 0xbe20583c90a46 0x1a42022c2fb0969) (w 0x14e022801d05f6 0x11418a88850ee5 0x22ac4bb802c80e7 0x1d3c04581090986)) (q (w 0x1cc15d85af0882 0xbec39a801d0046 0x2f43b980530e9a 0x743618045062a) (w 0x244a016c2fb008a 0x2ac0d040458d6a 0x11631380450c72 0x162c1a6804f00c5))) (q (q (w 0x114076873f084a 0x182a00bc01d002e 0x1bfc329863101f6 0xdc02680510c72) (w 0x29200bc01702ee 0x14440c40458022 0x5c05e82fb009f 0xad4161817280a7)) (q (w 0xcc2039c2fb0ed6 0x11403940a58dda 0x8140f840cd805a 0x139c085823301b2) (w 0x44222882103ce 0x541bc87df065e 0x8c43808073009a 0x14c06686c301b6))))) (q (q (q (q (w 0xb417d8017017a 0xa0414285ba802f 0xdd4026801f0fa6 0x5c06082fb1032) (w 0x97c032860480a7 0x1ce3a3874c80cb 0x5c060804f00a5 0x202c032401785f6)) (q (w 0xfdc39083330732 0xb4422989e50462 0x1c0c0e783d50022 0x3042d183e509da) (w 0x292027c01705f6 0x73c008870913ca 0x5c17d83d707aa 0xcdc16e839480a7))) (q (q (w 0x1961e687090586 0x1b0c0328045079d 0x13c00b802d05f6 0x18c200bc053003a) (w 0x45c1c387bd08ee 0x1c6c0dc81bb0886 0x8c05e891301fa 0x21d440c8335057a)) (q (w 0xb4027801700a2 0x1b0c447401785f6 0x206400b805105f6 0x1ca016c05105f6) (w 0x169c34140118022 0x11634286410ca2 0x13e1ba87d302ed 0xbec2b9801107ad)))) (q (q (q (w 0xcc419d86a88023 0x4417d83d507b2 0x1bfc2bc4011809e 0x13431c83c90b0a) (w 0x1224016804f02ee 0xd8400889e50586 0x1c92008c2fb07ae 0xfec24f81ed0226)) (q (w 0x23dc221827f0d92 0x5c17d8387090e 0x44060801d0046 0x44060814b009f) (w 0xa2c1384053802e 0x2ac4a386250c76 0x3041e48525017a 0x18e402780170022))) (q (q (w 0x1adc3294017805a 0x18bc145859480cb 0x14c00b80650ca2 0xb431c80bd0156) (w 0x1b0c00880c1009e 0x4617d8011003a 0x59200bc31507a5 0xbac48c84790302)) (q (w 0x14a42dc840c805b 0x14e076855e809f 0x1452032c8bd0341 0x1ce329828712ce) (w 0x296281821d0825 0x157a066c3b31211 0x190a079c2930a6e 0x80c44c40fb8dc6)))))) (q (q (q (q (q (w 0x1ce435d818881fb 0x258c0c2855e8213 0x42e4858381095a 0xcf418083070959) (w 0x18e2087c40b0b2e 0x1fc28c411192f2 0x48631a866a8227 0x10c044c5110111)) (q (w 0x1522091c6e10d36 0x5264b3816f073e 0x52e28789bf0d3d 0x14544b789670d3d) (w 0x6ac0ae8119023e 0x4661e485610352 0x96365802501b5 0x193208fc2f51051))) (q (q (w 0xe6a0a6c67305b2 0x131a0aec3990f5a 0x3e433841658882 0x6e40a789ba82e7) (w 0x153c39f4177836e 0xaac08c86388303 0x13c43da876903fa 0x178c07080df02b6)) (q (w 0x7741e285030856 0x1ba42ae873f051a 0x97c0a6863881bf 0xdc02581bb090e) (w 0x17c033818d032a 0x1bb408a82c504b6 0x27c40b8399014e 0x3b406f86430116)))) (q (q (q (w 0xac20086a307b2 0x1ba423f8801001a 0x2f40c080110e2e 0x3e433c409f8e7e) (w 0x27c05e88b501bf 0x11c270409f8e7e 0x6ec343863902c6 0x3402f805d0676)) (q (w 0x1dc22484650576 0xbfc01082f500ea 0x100c01581370022 0x1cfc23f80ed01be) (w 0x27c173855d0dd2 0x36403a87c081c3 0xf2c07cc02b0202 0x3402f805d05aa))) (q (q (w 0xbd44d386a30576 0x11fc076802b0042 0x2f427586e90e7e 0x17639f809f01c2) (w 0x1d9431c86010075 0xa8c22c808b128a 0xb7c16a86ed0f82 0x238c03a835301b2)) (q (w 0xc4c013801b0042 0x1dcc1ea8361033a 0x11141d984350a0e 0x1f7c07680bd002e) (w 0x6e02e801107f2 0x354108837f0ee5 0x2f400d80f50056 0x7ec02e80ed07f2))))) (q (q (q (q (w 0x18c0a880128037 0xa3427f401380be 0x17610a865c8077 0x1bf432489bf10e1) (w 0x18e402e80ab0dae 0xe6415e82c90e36 0x1dc06182850116 0x27e00d840501da)) (q (w 0x28c050800b04c1 0x1bf419086488143 0xe5415e805d0dae 0x190c055814b06c6) (w 0x16410580cc80bb 0x141c0b689130546 0x238c20280770202 0x16402e863880b3))) (q (q (w 0x121c04f80a100fa 0x66c142801d0046 0x1dc3b380c30202 0x6c07684050a12) (w 0x1d4c47183510676 0x7ec0778507069e 0xa7c08a40598e3a 0xd8c1ca405d8542)) (q (w 0x16602c8756813f 0x1d5c02c834d0e39 0xc6018874680b3 0xecc050c43510d2) (w 0x3b407a86e9084a 0x10d40188106819b 0x3863ab805901da 0xedc1d680290575)))) (q (q (q (w 0x3860708059019a 0x162c01487530141 0x3b406680e108fe 0x84406a40cd80b2) (w 0xd601a8013003a 0x1efc1a4802112a9 0x18e2070c4350f72 0x6ec33d81078096)) (q (w 0x26ac01b802b00ce 0x1c741e4856101c2 0x1c4c16d81390116 0x17bc10782b511be) (w 0x3b41d984350a0e 0x3bc06680590036 0x142a070c7570886 0x46617b83230926))) (q (q (w 0x1a8c08c838908c9 0x1ba4015840b0b36 0x45401980f88233 0x17c106814f003a) (w 0xb2416d80a700ce 0x22441ad81190732 0x1574007805901da 0xac224801b0c3a)) (q (w 0x3840fd80cd01de 0x15d431c40338dd2 0x17c0dd8687006e 0xac03a809500ce) (w 0x2a41ef86748233 0x52e06f861d06b6 0x1740a5809b0f29 0x7402f800b001a))))))) (q (q (q (q (q (q (w 0x46406a80dd0156 0xac019808b0c86 0x16407686e902e6 0x38400d800f03f6) (w 0x3c35780cd01de 0x3b406680ef01c2 0x18a019c0590036 0x30c08087c1003a)) (q (w 0x464321409b8056 0x3e2066c0ed0116 0xac033805f003a 0x354066839881c3) (w 0x5cc3e9801d0592 0x384006802b0772 0x1ba423f873f0a0a 0x3b402c80330a12))) (q (q (w 0x6e40e6809a819b 0x1f6c1cc8135012a 0x3e43a580230592 0x2c00680cd00c6) (w 0x11fc1dc801b01c2 0x1ba439f802b0a0a 0x3b402c80330a12 0xe1404c846e819b)) (q (w 0x1a9415d82790016 0x3342fd80550052 0xee4374873f0036 0x3b402c850908fe) (w 0x7ea014c0330a0a 0x3b421a800f00d6 0xa406d80590036 0x37c27f80c68067)))) (q (q (q (w 0x8240cb878480ab 0x190c04587db04b6 0xf642ae80550b2a 0x36c00787770f9a) (w 0xcc39f80290036 0x1574146861d016e 0x3c3bb87cd01be 0x1cfc014801b01b6)) (q (w 0x1ab410440558066 0x17404d406b84b6 0x1dc05180c30416 0x22c40b839706ce) (w 0x1cfc02c801b01da 0x26602a80330dd2 0x30c05582850b29 0x13f406c409b81aa))) (q (q (w 0x384010801d0646 0xaec1cb809500be 0x164076807706ce 0xcc374873f0056) (w 0xa400d877700aa 0x3b404c86430136 0x1cfc015855d0036 0x26602a80330dd2)) (q (w 0xc8a04dc38b013d 0x28c04d82bb13ba 0x17408a82130416 0x1914005800d0326) (w 0x74011805f00c6 0x3b406a81370186 0xac014801b00b2 0x15401986e90e7e))))) (q (q (q (q (w 0x1914188409b8132 0x1a1c01b8021003e 0x254033805f0376 0xa42ae805901da) (w 0x1d404c86e90056 0x256019873f0136 0x2c033814f014d 0x66436f806280cf)) (q (w 0x19c02e81150f82 0x2541cc82c50576 0xac014805901da 0x1dc03a80550dd2) (w 0x19e019873f0136 0x45415d81951345 0x17c031800b001a 0x1dc0338501003a))) (q (q (w 0xac02a809b00ea 0x3b4019873f0dd2 0x7404e405580b2 0x1cfc076850101ba) (w 0xec00740638dd2 0x17543e6823101be 0xa402c806307b2 0x31c00d855d076e)) (q (w 0x1ba439f802b0772 0x37a01dc0550766 0x1cfc1ec87cd106a 0x124c39d846480c7) (w 0xc8c11580f90916 0x102439e870b00c6 0x1cfc015855d01da 0x6ec23e40638dd2)))) (q (q (q (w 0xc8c11584650916 0x18e4031800f0c8a 0x7c025801d0892 0x16401b87d30042) (w 0x6c30e855d0052 0x31c1d683b70576 0x1ba439f802b0772 0xec14280550766)) (q (w 0x2c02e850a8037 0xac01d801b00be 0xecc1dc873f0dd2 0x2e02c80ed00aa) (w 0xea41d7891d0069 0x162c07a80330ea6 0x3b402c800b08fe 0x3541bf88e28017))) (q (q (w 0xc401c401b886a 0x6c43483f9080a 0x10d403b88e28037 0x7c0f740298202) (w 0x34018805f001e 0x22c014843110d2 0xac00d83a1072e 0xecc00580ed0176)) (q (w 0x7ec38e80ef0eae 0x218c19f83708017 0x1e344c984a1061a 0xc1414683df0e82) (w 0xf142bd84090e16 0x3e0bf83c8801b 0x6e1cc838d0735 0xa620987fb0151)))))) (q (q (q (q (q (w 0x16a42f386210291 0x10c42f4031878a 0xd60b586388067 0x18e201cc8cf0c71) (w 0x3fc31c403b8196 0x1661e0891680ab 0x16d202ec1771131 0x219202fc43d0a36)) (q (w 0x3f402e406390c2 0x189c387405d825e 0x1f401b805c80cf 0x102c291841301ce) (w 0xf61ce803c80bb 0x12f4143857f024d 0x163c432855108ce 0x146c28685110b7e))) (q (q (w 0xd7a03ac1bf000e 0x81c04b40018002 0x3a41c040778bce 0x169c331409587be) (w 0x25e32486610c7a 0x1a40d882890219 0x1c6a034c50d0a32 0x12e025809982f2)) (q (w 0x1763ac805d0c71 0x5ba04dc12f0f09 0x692018c0310746 0x179a04ec0db058e) (w 0x19d402e86430062 0x1a2433586530cbe 0x141c1a240a381d6 0x28c02e83c90b0a)))) (q (q (q (w 0x194c03b865f01d6 0x9ca03bc00b0cd6 0x19b2051c33d07d6 0x91c28e80a7874a) (w 0x21b42c040a98146 0x30e1258247024e 0x16b405185e50cd9 0x1544061880d0b06)) (q (w 0x2040aa85110a32 0x2a412840c3851a 0x25bc03185ce818f 0x18e02380410cc6) (w 0x32e2e785270c8d 0x10a42a085970079 0xf61a083c90816 0x22f4066c4030fbd))) (q (q (w 0x1b7206cc07701ab 0x15ec15780cd819a 0x1e1403e80cf0d26 0x3643ac8639025e) (w 0x44206cc0770ca6 0x3640dd80d50eb2 0x33408440d980ee 0x1a2403b864301aa)) (q (w 0x142c32f865301b2 0xe0c26483ec819b 0x142c03b843f0efe 0x188c17140cd819a) (w 0x6432c822f0f56 0x4406640d5887e 0x13fc32b40cd80ee 0xf641fc83f70c4e))))) (q (q (q (q (w 0xf54055805c81b3 0x7fa06cc64901b2 0x2b430f807d049e 0x18c431387db0732) (w 0xfe41fb8907058a 0x18e206ec0770e9a 0x8c00e871b00ca 0x36406e83d50fbe)) (q (w 0xbfc03b80cd0d12 0x1f4209402380ee 0xb143188399015a 0x1dc3a683f9120e) (w 0x2b4084864280cb 0x1dc3ef86310c4e 0x33432980650a0e 0x1da011c0230d12))) (q (q (w 0x10fc3c1802301aa 0x33404e80770046 0x47c13540238016 0x1e12032c0bd07a6) (w 0x2a4406409d8726 0x1c6a066c57b0b52 0x1d43974027804e 0xbc08780b30d02)) (q (w 0x11c02e88bb083a 0x16a41e48561088e 0x194c33a865f078a 0x111402c86390d12) (w 0x1d6409240758046 0x4ec28a854b12de 0x22bc1448287010e 0x3ec293818904ce)))) (q (q (q (w 0x15ec32f86430ae2 0x194c203851f078a 0x1d622380750d12 0x31438a807d0779) (w 0x31614680ad07de 0x19b203ac00b00e9 0x28c20e858f073e 0x366008807681ab)) (q (w 0x25cc47e8553024d 0x376017855f0082 0x92406e89a9062d 0x1d206ec163049a) (w 0x100c2d2407581b2 0xa2c052809081bf 0x2461e2857b015a 0x1c241fd82d707d9))) (q (q (w 0x4bc18a877307fe 0x18a41ec871481c3 0x11c31888bd0ee6 0x37c076c65f01d3) (w 0x1dc0708639062a 0x19d432980750a16 0x172426d40e18016 0x1d74331841d073a)) (q (w 0x1f414682870b5a 0x99c4b1890b0306 0x3be32182410196 0x9f207ac08701a1) (w 0x1f43cd80ab01be 0x194c321824104ce 0x384344807500ee 0x37c077865281bf)))))))) (q (q (q (q (q (q (q (w 0x1a2403a8077088e 0x44005867501c2 0xcc209407580ee 0x141c03a4033864e) (w 0x344031841281bf 0x102c29183c50af6 0x374003872e80c7 0x2cc3458681101a)) (q (w 0x37c031866901ce 0x16431c86890ca6 0xf242bd85230ac2 0x86422383c50816) (w 0x1d2003c023088a 0x2c03b8007036a 0x37c1a2400781b2 0x1e00383c50af6))) (q (q (w 0x1a02cc2ed0d91 0x12fc33240078016 0x1d603e813880c7 0x22bc144811d00e5) (w 0x190c2b8818904ce 0xf142bd867d046a 0x1a2400384070a3e 0x2192039c6750ca6)) (q (w 0x123c23d407792ce 0x4433040b382c2 0x3761b686be81b3 0x18e2039c50700e5) (w 0x1cc34540df82ce 0x92409f849080e7 0x61c27f830f0e1e 0xa341e285e309de)))) (q (q (q (w 0x3862e786890976 0x10e4219814701b9 0xc3c0c380e10cfa 0x16dc09f824909de) (w 0x1c3c27f85d90bc6 0x12ec1e284070b9e 0x1c3448653051a 0x204089407380e6)) (q (w 0x38608e86ea81bb 0x2b418a835d0c61 0x1cc07580ab0ca6 0x1c04940ef8d16) (w 0x19ac01886428127 0x24c13284130cbe 0xc607786530d12 0x18404280690091))) (q (q (w 0x1a2400283250c86 0x15ec20980310ca6 0x102c29180e7078a 0xc634580ef0126) (w 0x4403e83151121 0x3bc00380698826 0x55a018c0730062 0xc40758653051a)) (q (w 0x15ec1a186f88127 0x93435540ef878a 0xa34065880d0b0e 0x218423987590ca6) (w 0x1a2407783c50af6 0x32e01884eb0126 0xcec1b487410c99 0x51415d82ef066a))))) (q (q (q (q (w 0x192c31d80830c2a 0x6e03e801b0586 0x140c127806f0111 0x6c146880d0b4e) (w 0xdc00280cb012e 0x148c077841301ce 0x24c1e2840b0af6 0x1a24039803109d6)) (q (w 0xacc1f180008037 0x166c175842100e2 0x102c29180e7000a 0x145c11240018826) (w 0x38428a40898486 0x224043896703c6 0xe740144089816a 0x282014c3df0f1a))) (q (q (w 0x19341d9810306d2 0x20c04b86150052 0x224209800100fa 0x21840c486270522) (w 0x193c325863b054a 0x114203851f0caa 0x13ac00383c50af6 0x1cc049801b0062)) (q (w 0x1be405b86668003 0x124091863e8113 0x1b5c052806f000a 0x714209850301ce) (w 0x20341b9808f0112 0x102c2918001051a 0x13ac1e2857b008a 0x6049801b0062)))) (q (q (q (w 0x19341ac83f900cd 0x5c3cd82350116 0xc427580ab0caa 0x1a400380730002) (w 0x16003800100e6 0x18cc1fe82ff02c9 0x187c127870e8037 0x12d400b808b0036)) (q (w 0x2b405583150f36 0x403984eb000e 0x5e0188005051a 0x7cc09f817d018d) (w 0x15ec2d4826f1022 0x9ec29d86930b3e 0x6e14680cf03fe 0xc9400d807d1121))) (q (q (w 0x6e06c83150432 0x110425c885b07e5 0x9bc0ea86590962 0x11618a859f0e16) (w 0x1982024c3251121 0x1d74483804900b2 0x11429d80cf00fa 0xc54146801b0cee)) (q (w 0x1bc0be81e08037 0x140c2c3813f0492 0x6c2e7870f0826 0x1400b828d0432) (w 0x40188073000e 0x11043d88986800b 0x1c3c32187830122 0x40028653051a)))))) (q (q (q (q (q (w 0x600380730062 0x2002c71501cd 0x1e28280018016 0x74c01b832b12c1) (w 0x1f447f80990376 0x1bd200bc12f0136 0x165200bc017088a 0x1a2c3298643051a)) (q (w 0x34345401b81d6 0x19ac329865f016e 0xc602180f4801b 0x19d400085050019) (w 0x1a1c0b68132801b 0x12604c8638808b 0x22f4002c0050c61 0xf64400831880b3))) (q (q (w 0x22f44e280c880cf 0x11cc033806500d3 0x11c024406788d6 0x1260008067006e) (w 0x13a434984b901c9 0x117403e822d03a2 0x20041da82c51012 0x5a033c47307b2)) (q (w 0xb2c03340178096 0x187c03487df13c2 0x5c31c862b008e 0x4239868b05fe) (w 0x5e00680070092 0xc7c1e88037004d 0x18c40dd80bd1002 0xa3406288ff00fa)))) (q (q (q (w 0x4bc235868b0f0a 0x1114097845f013a 0x200402c40278002 0x2714002404987b2) (w 0x1fc0614005917a 0x12403280048097 0x18e4023800108d6 0x194c0038017004e)) (q (w 0x1a4c0664005801a 0x12c0df81bd03a2 0x1a2c30f828d0ab2 0x11c2238219137a) (w 0x111437a86390c56 0x40038017000a 0x18e2002c65f0ca6 0x18c4076868b018a))) (q (q (w 0x4282831507ba 0xadc1da83ec802f 0x5c3b94027856a 0x343298005062a) (w 0xe743f082a6800b 0x1afa00bc3810d02 0x128c15f814303fa 0x173c40683e70166)) (q (w 0x1a2c21c82a7009e 0x17441e2857b0d02 0xd6c08b8017080e 0x1f4448878504ae) (w 0x5e221810f064e 0x4fc0e3896f0ac5 0x173c40680b302ae 0x1a043458439051a))))) (q (q (q (q (w 0x95c01e83c50af6 0x67c00380170086 0x19f4204873d0886 0x5e00680050ca6) (w 0x6f430f80810a89 0x1d6445d802f037e 0x5c31c8275008e 0x194c00083c50af6)) (q (w 0x11200bc65f000a 0x166426683150b86 0x400b800d062a 0x1e6411781b8805f) (w 0x10643d884410cb2 0xeac1e9879b0a66 0xf601b83150a0a 0xa3401e80ab02ad))) (q (q (w 0x1414329868b005e 0x40068017000a 0x14f415e868c800b 0x14cc173807d1016) (w 0xbe18a83d70f36 0xc5401780bd01d1 0x400286390ca6 0x19d432f800d002e)) (q (w 0x25c200bc643000b 0x165411e823b02fa 0x75c146880d0856 0xc41e2857b0d16) (w 0x194c0ee840b0a46 0x197c0038017005f 0x197c0178642802f 0x18c41ee8064805f)))) (q (q (q (w 0x190c3298091004e 0x400b8005001a 0xc7438487fc801b 0x228a013c2bd058a) (w 0x1a8c1cb839906c2 0x10e22286c0807b 0x22ec01b89110cbd 0x11605580f7064e)) (q (w 0x1b143d786a30c2d 0xc541ce838107b2 0x104c03e80830eba 0x11a2022c0450eb2) (w 0x18442ba817d0a32 0x126042808701c6 0x18e2025c1290c71 0x6cc31c405982f2))) (q (q (w 0x1a60dc863880cf 0x18e2037c1750c71 0x6bc31c4073825e 0x146028863880ff) (w 0x18e2040c12b0c71 0x72431c40898396 0x24639b8638811f 0x18e2049c7110c71)) (q (w 0x230431c40978f12 0x26e46586388133 0x18e204ec6d30c71 0x245c31c40a18dea) (w 0x2ce42c8638815b 0x18e205bc8ef0c71 0x21cc31c40bd8aee 0x31648986388187))))))) (q (q (q (q (q (q (w 0x18e2063c54d0c71 0x15a431c40cb8282 0x33e0cf841a819b 0x18e206cc5f10c71) (w 0xca436240e182ee 0xe1c00d40e5870e 0x5c22180070432 0x5e00085090016)) (q (w 0x292074c0070d15 0x15ec406828d01d6 0x194c00880e9078a 0xcc02f897c81db) (w 0x150433e865f0062 0x87410d84070b6e 0x149411d826d03b6 0x20342e7813f0792))) (q (q (w 0x1a2c14683c50af6 0x1c26880ed08e6 0xce32980170002 0x11407485910cd5) (w 0x5c01986750ca6 0x5e00580010a12 0x33c00c40238046 0x10fc06f4019887e)) (q (w 0x11628280228067 0x11400dc2190035 0x3942e986a6808b 0x1c04118839d0676) (w 0x194c0ee82f901b6 0x3400b80450cea 0x8c284800b002e 0x1142828032808b)))) (q (q (q (w 0x11400c80170046 0xba00bc219002e 0x6c00880070432 0x19f200cc00b000e) (w 0x564078401b8636 0x1e0c0754023858e 0x3a4146880d014a 0x110432980190432)) (q (w 0x5e00b83c50af6 0x2c00b80ed0019 0x183c27b858c801b 0x142400640178cc6) (w 0x6f436a400d8002 0xa3c3e4401982be 0xf142bd82ad0de6 0x25fa017c4070b6e))) (q (q (w 0x175c14d4033847a 0x360068642808b 0x19ac34580eb0051 0x2c00380110cea) (w 0x1c2848000800f 0x4284800d000a 0x16127861e8003 0x98c000c00b0001)) (q (w 0x360698000800f 0x2001c0030001 0x15c401d405f80de 0x15ec02f83570e7e) (w 0x1be2858001078a 0x204bc0970001 0xa5400040a583d2 0x34e0b88000819f))))) (q (q (q (q (w 0x206dc17b0001 0x2fc00040c18182 0x2ee05d8000817f 0x2072c2810001) (w 0xa0c00040e9853a 0x3b6003816881d7 0x2e2077c00703bd 0x7ac00040b9800e)) (q (w 0xd601a800081eb 0x207bc2990001 0x1f9c00040f98e1a 0x3f63f7800081f7) (w 0x2049c0930001 0x27400040ff90ae 0xe601c8000813b 0x2080c5ed0001))) (q (q (w 0x24ac0004103923e 0x43649180008213 0x2089c007034d 0x125c00041198f22) (w 0x47e003852e823b 0x2059c0b30001 0x2404000403b8076 0x4963ad80008247)) (q (w 0x205ec0bd0001 0x31c00040c38186 0x49e42e8000818f 0x2065c0cb0001) (w 0x63c00041299312 0x4be17280008257 0x2099c92d0001 0x364000413589ca)))) (q (q (q (w 0x4de437800081b3 0x202ac0550001 0x1c016400180f2 0x1e0038048805b) (w 0xe601c80910229 0x19d434580f30c61 0x141404b80ab017e 0x32c001800b00de)) (q (w 0x964025812a8093 0x1be0c486428097 0x42a03cc28501c9 0x18fc31280ff015e) (w 0x161414280e90312 0x1a2402480b30792 0x24628586750016 0x2be05580750825))) (q (q (w 0xc0248091001a 0xb2048c5050016 0x13dc21c803100e2 0x19bc33f86850cc6) (w 0xf242a0844301be 0xb2059c40d0b8a 0x6c32f86810062 0x110c06f8029016a)) (q (w 0x10342e283c90a82 0xc32180b30cd6 0x2c0248091001a 0x4aa016c0cb0cea) (w 0xd403f811504aa 0x4dc01c40318096 0x1a2403c806e806b 0xe602f83c50af6)))))) (q (q (q (q (q (w 0x2bc01c40498182 0x2c0018049001a 0x40a006c02d0a12 0x32016c089011e) (w 0x1d4419c400d8196 0x2f4099810d019a 0x64c00e84c28073 0x15c401d40498132)) (q (w 0x2c02f83c90b0a 0x1be0f2800c8077 0x1e605689db0221 0x1c9444f80530869) (w 0x8404984fd0a16 0x45422981530722 0x6ec07282850326 0x364033802d03a6))) (q (q (w 0x1e4222809d00b2 0x74006803b00e6 0x1e40398445013a 0x362016c00d0076) (w 0xec01680f500be 0x79c046402d801a 0x12401c403b84a6 0x25c02f802d0a0a)) (q (w 0xe4222803a8073 0xe604b800d0182 0xdc04e875102b9 0x104c291807d01ce) (w 0x141406f80ab0816 0x18c014866a8077 0x102c2cd8723083e 0x2ec01d80ab0a12)))) (q (q (q (w 0x141404b80390182 0xc8a014c00b005a 0x12ac274880b0e2e 0x126c05b846d0136) (w 0x39428280f7024e 0x41c1aa80150042 0xd407580510a12 0x12bc2e34039801a)) (q (w 0x3404f83950576 0x131415d403b9016 0xc8c01d8457058a 0x664033800d0e2e) (w 0xd5401c82a91116 0x1440838021002a 0x15401685090a0a 0x17c01a80e501d6))) (q (q (w 0x1bc00ac029001a 0x7404080688043 0x1bea01ac00d022a 0x19d400b82730526) (w 0x23c26680c1025e 0x2ac01685050376 0x2ec31880350132 0x3402a802d0a12)) (q (w 0xa4010805f002a 0x17c09b40158016 0x15f41574017802a 0x4bc0dd82850846) (w 0x141406080c501f2 0x2ac1ad80a50a12 0xb400a80170232 0x33c10b40178052))))) (q (q (q (q (w 0xd9400b81fb08fe 0xa42848015014a 0x4244454015805a 0x28200bc0c70186) (w 0x19c00b8445026a 0xc409285050096 0x1cc095825501c2 0x7400a800d005a)) (q (w 0xb4095825501c2 0x36006801500e6 0x56006800b0261 0x1e193800701cd) (w 0x88a00bc5050029 0x44a00ec1d90476 0x1554436855f0522 0xb9c038851312e6))) (q (q (w 0x4434e866b0f86 0x1c01b86690082 0x1d14305868b08e6 0xba003c40d0a42) (w 0x6c34080190066 0x16e428f801d000e 0x103420385230a42 0x19f434580b10816)) (q (w 0x3422180170c86 0x1e005801509a2 0x149c00e8077044d 0x11c203851f136a) (w 0x13641698044802b 0x15ec2ec818909ae 0x146c22640178482 0x6ac00482cf0286)))) (q (q (q (w 0x3b200cc2a7009e 0x12ec00b4021917e 0x1f4365865e802f 0xa602380370826) (w 0x1c33480230d81 0xb60068037088a 0x198400a81a30a4d 0x68c1134015808e)) (q (w 0xc6383800c805f 0x6ac28c801d10d9 0xc9c04380850ade 0x7600683c90ac2) (w 0x3415e80270241 0xee426d8688804f 0x11741cc8461073a 0x87c32f861f004e))) (q (q (w 0x102c2cb801d022e 0x39c055808300fa 0xc9c01883c90a82 0x16c0d5401d888a) (w 0x1c016801c8067 0x36c243401d8c86 0x1d7c01e402d85fe 0x43c20e81490cd6)) (q (w 0x2ac344861f04ca 0x16a403e80830eb2 0x341e283270cbe 0x3400a8007003a) (w 0x18400640158a0a 0xba00ac505002a 0x156c1e487b30ade 0x5600a8642803b))))))))) (q (q (q (q (q (q (w 0x3ec44f80db0b99 0x187c01e82f3023a 0xbe193807d0106 0x16cc436843b1055) (w 0x39c345866b10ce 0x15042e880870066 0xf2420383270ac2 0x342398447005e)) (q (w 0x6fc00b8688805f 0x197c1e2807b0d16 0x540178006802f 0x6b40be8020805f) (w 0x19a400640218356 0x8ec3ba402f805e 0xbac4b3811f10ca 0xee41cc82bd063a))) (q (q (w 0x1f401986810c3e 0x165c0438083010a 0x148c34580e70b0a 0xf242b083270816) (w 0x197c0068015005e 0x5a017c00d0cd2 0x1c017800d088e 0x11140184015802a)) (q (w 0x12a41108020802f 0xc43bd843706b6 0x174403e8085010e 0xf2420383270ac2) (w 0x5e00b8473001a 0x3401180250039 0x38c01b8007002a 0x5400b800d0052)))) (q (q (q (w 0xb2003c643000e 0x3f200ac0fb09f6 0x19ac3e5863101d2 0x5600a800d0cbe) (w 0xb40728199113d 0x5e07d80c101b6 0x4b4095401d802a 0x266c064402184b2)) (q (w 0x36c09487230cd2 0x8400e8473001a 0x5600380150a16 0x40409680d30229) (w 0x76119823701d6 0x1f405584a503aa 0x101c45d805d0ba2 0x421b86890f16))) (q (q (w 0x1424283800d0cbe 0x200ac007002a 0x8600a84430a0a 0x54010803f000d) (w 0x21840e080d48043 0x5c2838020804b 0x19a403a8326802f 0x5600a800d002e)) (q (w 0x111401384e30731 0x2ac193807d0b2e 0x197c006840b0eb2 0x19a433a850504be) (w 0x5e00a800d000e 0xe941ce806b0c3d 0x2712010c6750cda 0x130427883d900ca))))) (q (q (q (q (w 0x1f440480210a3a 0xab42bd869301a2 0x17a400681bf037a 0x1a2c33a85b10146) (w 0x84045861e804f 0x19d4051866d074a 0x13044c9866a8043 0x842eb851d004e)) (q (w 0x19d434585b10bd2 0x9e00681bf037a 0x219a014c3bf0171 0xa433581210012) (w 0x8429885a90b26 0xa3c2eb806d10da 0x1dd415680d101ce 0x197c01385850a82))) (q (q (w 0x2600681bf0d16 0x18ac04584550731 0x37406840278772 0x2a443685b10a82) (w 0x4ac013861f048e 0x6f40df80090472 0x19d4345865f001a 0x4ac013861e8013)) (q (w 0xac42eb82390496 0x840fc857b055e 0x34004817f0b62 0x29a004c68b0cbe) (w 0xc9c30f85ad02aa 0x2413a840b021e 0x2633a868b0cbe 0x3c2c285ad0049)))) (q (q (q (w 0x2434483c90816 0x19a432f868b0cea 0x540068007002e 0xecc00285aa8013) (w 0xd6c3448397073a 0x21942b380ef094e 0x1b4283868b10c2 0x1d642c285d100fa)) (q (w 0xf24203800f064e 0x3410c85090d12 0x1c00486690cbe 0x35c1604005801a) (w 0xa9c294896d059e 0x2621c80410346 0x46c11b84c10f8d 0x1f40368019022e))) (q (q (w 0x6fc004832701ce 0x102c2918439037a 0x17442db83c90ac2 0x16f42f94009880e) (w 0x8e409e85430256 0x157c3798291051e 0x2420385b709a2 0x622180008013)) (q (w 0x3c438c801f0a7d 0x400282c70046 0x4433540018a0a 0x1a2c2848675012a) (w 0x22007c505000a 0x1a2c340867d0036 0x3c2688325001a 0x400380050a0a)))))) (q (q (q (w 0x10dc0ea88a68003 0x2ac4e6801d0ef6 0x148c2e8807d01ce 0x42058407064e) (w 0x20ba004c005000e 0x10c0028009006e 0x48a004c001000a 0x4a007c44305fa)) (q (w 0xd34082802b00ae 0x75428387a48027 0x266c209807d052e 0xdac305804d0026) (w 0x101c2e887450cea 0x3c008825f001a 0x1c00280010012 0x30016))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h69 h79 h95 h96 h107 h120 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2522525 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u18 Z1306 18),Z2364,Z3906⟩,⟨(R u15 Z517 15),(R (R Z1497 u95 95) u125 125),Z2736,(R (R Z4158 u56 56) u120 120)⟩,⟨Z814,(R Z1899 u97 97),Z3222,Z814⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3617,(R u18 Z1083 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1355,(R u63 Z2396 63),Z3937⟩,⟨Z613,Z1546,Z2922,Z613⟩,⟨Z935,(R u98 Z1950 98),Z3335,Z935⟩,⟨Z1132,Z2236,Z3735,Z1132⟩⟩,⟨⟨(R u15 Z317 15),(R u32 Z1401 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4045⟩,⟨(R u69 Z664 69),(R (R Z1768 u33 33) u43 43),Z2972,(R u69 Z664 69)⟩,⟨(R u18 Z982 18),Z2020,Z3467,(R u18 Z982 18)⟩,⟨(R u32 Z1190 32),Z2285,Z3801,(R u32 Z1190 32)⟩⟩,⟨⟨Z402,(R Z1442 u96 96),Z2647,Z4112⟩,⟨(R u15 Z726 15),(R u98 Z1838 98),Z3113,(R u15 Z726 15)⟩,⟨Z1032,(R u107 Z2091 107),Z3543,Z1032⟩,⟨(R Z1259 u17 17),Z2333,Z3868,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),Z2371,Z3913⟩,⟨(R Z536 u43 43),(R u32 Z1502 32),(R (R Z2752 u119 119) u125 125),(R (R Z4163 u56 56) u120 120)⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1916 34),(R u128 (R u127 Z3296 127) 128),(R (R Z826 u79 79) u96 96)⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3632,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1367 u31 31) u59 59),(R Z2458 u64 64),Z3949⟩,⟨Z617,(R Z1552 u96 96),(R (R Z2938 u59 59) u61 61),Z617⟩,⟨Z948,(R Z1982 u55 55),Z3385,Z948⟩,⟨(R (R Z1153 u31 31) u55 55),(R u107 Z2250 107),Z3758,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z323 u5 5),(R u32 Z1407 32),Z2610,Z4053⟩,⟨Z695,(R (R Z1795 u67 67) u97 97),Z2997,Z695⟩,⟨(R u82 Z998 82),Z2042,Z3493,(R u82 Z998 82)⟩,⟨Z1211,(R Z2302 u61 61),Z3816,Z1211⟩⟩,⟨⟨(R u1 Z411 1),Z1455,(R (R Z2673 u50 50) u56 56),Z4128⟩,⟨(R (R u15 Z749 15) u31 31),Z1854,(R Z3121 u123 123),(R (R u15 Z749 15) u31 31)⟩,⟨(R (R Z1048 u5 5) u17 17),Z2117,Z3559,(R (R Z1048 u5 5) u17 17)⟩,⟨Z1268,Z2342,Z3879,Z1268⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u82 Z1331 82),Z2377,Z3918⟩,⟨Z588,(R u32 Z1515 32),(R (R Z2776 u50 50) u56 56),Z588⟩,⟨(R u82 Z907 82),(R u34 Z1924 34),Z3319,(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R u107 Z2205 107),Z3642,(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1389 u95 95) u123 123),(R u128 Z2475 128),(R (R Z3957 u56 56) u120 120)⟩,⟨Z628,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2959 u123 123) u125 125),Z628⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3447,(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1176 u95 95),(R u107 Z2255 107),Z3764,(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z342 69),Z1418,(R (R Z2620 u55 55) u59 59),Z4060⟩,⟨Z717,(R u34 Z1810 34),Z3071,Z717⟩,⟨(R u82 Z1008 82),Z2055,Z3500,(R u82 Z1008 82)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2324 u111 111),Z3837,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),(R (R Z2699 u114 114) u120 120),Z4135⟩,⟨(R u15 Z781 15),(R u69 Z1882 69),(R (R Z3200 u61 61) u64 64),(R u15 Z781 15)⟩,⟨Z1058,(R u34 Z2131 34),Z3582,Z1058⟩,⟨(R (R Z1286 u73 73) u81 81),Z2354,Z3883,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1341,Z2381,Z3930⟩,⟨Z599,Z1534,(R (R Z2800 u114 114) u120 120),Z599⟩,⟨Z922,(R u98 Z1942 98),Z3325,Z922⟩,⟨(R u82 Z1120 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3688,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z305 15),Z1394,Z2499,(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z643 u5 5),(R u98 Z1739 98),Z2965,(R Z643 u5 5)⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z3460,Z970⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 Z2259 107),Z3789,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z398,Z1429,(R (R Z2641 u119 119) u123 123),Z4104⟩,⟨Z721,(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),Z721⟩,⟨Z1021,(R Z2063 u120 120),Z3536,Z1021⟩,⟨Z1239,Z2329,Z3858,Z1239⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1490,(R (R Z2721 u55 55) u61 61),Z4140⟩,⟨(R u32 (R u15 Z787 15) 32),Z1892,(R u128 Z3216 128),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u69 Z1065 69),(R u98 Z2145 98),Z3613,(R u69 Z1065 69)⟩,⟨(R u18 Z1299 18),Z2359,Z3895,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1316 82),Z2365,Z3908⟩,⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z4160⟩,⟨Z816,Z1905,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z816⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3618,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3938⟩,⟨Z614,(R Z1548 u96 96),(R (R Z2933 u59 59) u61 61),Z614⟩,⟨Z936,Z1955,Z3337,Z936⟩,⟨Z1135,Z2240,Z3739,Z1135⟩⟩,⟨⟨(R u15 Z318 15),Z1403,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R Z667 u73 73) u79 79),(R u107 Z1777 107),(R Z2989 u50 50),(R (R Z667 u73 73) u79 79)⟩,⟨(R u18 Z983 18),Z2029,Z3488,(R u18 Z983 18)⟩,⟨(R u32 Z1196 32),(R Z2297 u61 61),Z3803,(R u32 Z1196 32)⟩⟩,⟨⟨Z403,Z1447,Z2655,Z4113⟩,⟨(R u15 Z735 15),(R u98 Z1839 98),(R u128 Z3114 128),(R u15 Z735 15)⟩,⟨Z1038,(R u107 Z2093 107),Z3545,Z1038⟩,⟨(R Z1260 u17 17),Z2335,Z3873,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1325 82),Z2374,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u107 Z548 107),(R u32 Z1503 32),Z2753,(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1917 34),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R (R Z828 u79 79) u96 96)⟩,⟨(R u18 Z1095 18),Z2166,Z3635,(R u18 Z1095 18)⟩⟩,⟨⟨(R u69 Z275 69),Z1370,(R Z2459 u64 64),Z3951⟩,⟨Z618,(R u32 Z1623 32),Z2947,Z618⟩,⟨Z950,(R Z1983 u55 55),Z3424,Z950⟩,⟨(R (R Z1154 u31 31) u55 55),(R u107 Z2252 107),Z3759,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1411 32),(R (R Z2615 u55 55) u59 59),Z4055⟩,⟨Z707,Z1799,Z2998,Z707⟩,⟨(R u82 Z999 82),Z2044,Z3495,(R u82 Z999 82)⟩,⟨Z1214,Z2307,Z3823,Z1214⟩⟩,⟨⟨(R u1 Z415 1),Z1464,Z2681,(R (R Z4129 u56 56) u120 120)⟩,⟨(R (R u15 Z750 15) u31 31),Z1866,Z3177,(R (R u15 Z750 15) u31 31)⟩,⟨Z1051,(R u34 Z2119 34),Z3560,Z1051⟩,⟨Z1274,Z2343,Z3880,Z1274⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1332 82),Z2378,Z3923⟩,⟨Z590,(R u32 Z1516 32),Z2787,Z590⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3321,(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),(R u107 Z2211 107),Z3680,(R u82 Z1113 82)⟩⟩,⟨⟨Z287,(R (R Z1390 u95 95) u123 123),(R u128 Z2477 128),Z3959⟩,⟨(R u15 Z630 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2960 u123 123) u125 125),(R u15 Z630 15)⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2006 u111 111),Z3451,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u107 Z2256 107),Z3773,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1423,Z2623,(R (R Z4061 u56 56) u120 120)⟩,⟨Z718,(R u34 Z1813 34),Z3087,Z718⟩,⟨(R u82 Z1009 82),(R Z2060 u120 120),Z3505,(R u82 Z1009 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2325 u111 111) u125 125),Z3840,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),Z2700,Z4136⟩,⟨(R u32 (R u15 Z783 15) 32),Z1886,(R (R Z3201 u61 61) u64 64),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u69 Z1059 69),(R u34 Z2132 34),Z3589,(R u69 Z1059 69)⟩,⟨(R u18 Z1290 18),Z2356,Z3884,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1343,(R u63 Z2385 63),Z3931⟩,⟨Z600,Z1535,(R (R Z2801 u114 114) u120 120),Z600⟩,⟨Z924,(R u98 Z1943 98),Z3327,Z924⟩,⟨(R u82 Z1121 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3697,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u32 Z1395 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4034⟩,⟨(R u69 Z652 69),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2966,(R u69 Z652 69)⟩,⟨(R u18 Z971 18),Z2011,Z3462,(R u18 Z971 18)⟩,⟨Z1182,Z2262,Z3793,Z1182⟩⟩,⟨⟨Z399,Z1430,(R (R Z2642 u119 119) u123 123),Z4105⟩,⟨Z722,(R u98 Z1829 98),(R (R Z3096 u59 59) u64 64),Z722⟩,⟨Z1023,Z2064,Z3538,Z1023⟩,⟨Z1247,Z2330,Z3860,Z1247⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1494 u95 95),(R (R Z2722 u55 55) u61 61),Z4153⟩,⟨(R u32 Z791 32),(R u69 Z1893 69),(R u128 Z3217 128),(R u32 Z791 32)⟩,⟨(R u69 Z1069 69),(R u98 Z2148 98),Z3614,(R u69 Z1069 69)⟩,⟨(R u18 Z1302 18),Z2361,Z3896,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),Z2368,Z3909⟩,⟨(R u15 Z524 15),Z1500,(R (R Z2748 u119 119) u125 125),Z4161⟩,⟨Z818,(R u34 Z1906 34),(R u128 (R u127 Z3291 127) 128),Z818⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3619,(R u18 Z1088 18)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3944⟩,⟨Z615,(R Z1549 u96 96),(R (R Z2934 u59 59) u61 61),Z615⟩,⟨(R Z940 u17 17),Z1958,Z3339,(R Z940 u17 17)⟩,⟨Z1141,Z2241,Z3745,Z1141⟩⟩,⟨⟨Z319,Z1404,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4048⟩,⟨Z671,(R u107 Z1780 107),Z2994,Z671⟩,⟨(R u18 Z985 18),Z2039,Z3489,(R u18 Z985 18)⟩,⟨(R u32 Z1199 32),(R Z2299 u61 61),Z3806,(R u32 Z1199 32)⟩⟩,⟨⟨Z404,Z1452,Z2656,Z4124⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1841 98),(R u128 Z3115 128),(R (R u15 Z747 15) u31 31)⟩,⟨(R (R Z1044 u5 5) u17 17),(R u107 Z2102 107),Z3546,(R (R Z1044 u5 5) u17 17)⟩,⟨Z1262,Z2339,Z3874,Z1262⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1328 82),Z2375,Z3916⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u32 Z1504 32),Z2761,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1918 34),Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1103 82),(R u107 Z2198 107),Z3639,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z276 69),Z1375,(R Z2460 u64 64),Z3952⟩,⟨(R u15 Z621 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2948,(R u15 Z621 15)⟩,⟨Z952,(R Z1984 u55 55),Z3437,Z952⟩,⟨(R (R Z1155 u31 31) u55 55),(R u107 Z2253 107),Z3762,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1412 32),(R (R Z2616 u55 55) u59 59),Z4056⟩,⟨Z713,(R u34 Z1801 34),(R Z3016 u114 114),Z713⟩,⟨(R u82 Z1000 82),Z2046,Z3496,(R u82 Z1000 82)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2309,Z3830,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),Z2682,Z4131⟩,⟨Z777,Z1880,(R (R Z3198 u61 61) u64 64),Z777⟩,⟨(R u69 Z1052 69),(R u34 Z2122 34),Z3575,(R u69 Z1052 69)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2344,Z3881,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1334 82),Z2379,Z3924⟩,⟨Z593,Z1532,Z2788,Z593⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),Z3323,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1115 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3684,(R u82 Z1115 82)⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R Z2483 u111 111),Z3960⟩,⟨(R u15 Z631 15),(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R u15 Z631 15)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3452,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u107 Z2257 107),Z3774,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z363,Z1424,Z2630,Z4063⟩,⟨Z719,(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),Z719⟩,⟨(R u82 Z1011 82),(R Z2061 u120 120),Z3521,(R u82 Z1011 82)⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),Z3848,Z1235⟩⟩,⟨⟨Z497,Z1478,Z2706,(R (R Z4137 u56 56) u120 120)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u69 Z1887 69),(R u128 Z3214 128),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u69 Z1063 69),(R u34 Z2134 34),Z3591,(R u69 Z1063 69)⟩,⟨(R u18 Z1293 18),Z2357,Z3885,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1344,(R u63 Z2390 63),Z3935⟩,⟨Z606,Z1536,(R (R Z2805 u114 114) u120 120),Z606⟩,⟨Z926,(R u98 Z1948 98),Z3328,Z926⟩,⟨Z1126,Z2223,Z3703,Z1126⟩⟩,⟨⟨(R u15 Z309 15),(R u32 Z1399 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4038⟩,⟨(R u69 Z653 69),Z1746,Z2968,(R u69 Z653 69)⟩,⟨(R u18 Z972 18),Z2013,Z3464,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),Z2267,Z3794,(R u32 Z1184 32)⟩⟩,⟨⟨Z400,Z1436,(R (R Z2645 u119 119) u123 123),Z4109⟩,⟨Z723,(R u98 Z1836 98),(R u128 Z3110 128),Z723⟩,⟨Z1025,Z2083,Z3540,Z1025⟩,⟨Z1248,Z2331,Z3861,Z1248⟩⟩,⟨⟨Z512,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u32 Z793 32),(R u69 Z1894 69),(R u128 Z3218 128),(R u32 Z793 32)⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3615,(R u18 Z1077 18)⟩,⟨(R u18 Z1303 18),Z2362,Z3901,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u82 Z1322 82),Z2370,Z3912⟩,⟨(R u15 Z529 15),(R u32 Z1501 32),(R (R Z2750 u119 119) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨Z821,(R u34 Z1910 34),(R u128 (R u127 Z3293 127) 128),Z821⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3620,(R u18 Z1089 18)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1366 u31 31) u59 59),Z2435,Z3945⟩,⟨Z616,(R Z1550 u96 96),(R (R Z2935 u59 59) u61 61),Z616⟩,⟨(R Z941 u17 17),(R Z1979 u55 55),Z3341,(R Z941 u17 17)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2242,Z3756,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z320 15),(R u32 Z1406 32),Z2594,Z4049⟩,⟨Z694,(R u107 Z1789 107),Z2995,Z694⟩,⟨(R u82 Z997 82),Z2041,Z3491,(R u82 Z997 82)⟩,⟨(R Z1205 u56 56),(R Z2300 u61 61),Z3813,(R Z1205 u56 56)⟩⟩,⟨⟨Z405,Z1453,(R (R Z2670 u50 50) u56 56),Z4127⟩,⟨(R (R u15 Z748 15) u31 31),Z1852,Z3117,(R (R u15 Z748 15) u31 31)⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2115 u73 73) u97 97),Z3553,(R (R Z1046 u5 5) u17 17)⟩,⟨Z1265,Z2341,Z3875,Z1265⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1329 82),Z2376,Z3917⟩,⟨Z565,(R u32 Z1513 32),Z2762,Z565⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3318,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R u107 Z2200 107),Z3641,(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 Z277 69),Z1381,(R u128 Z2473 128),Z3956⟩,⟨(R u15 Z622 15),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2958,(R u15 Z622 15)⟩,⟨Z961,Z1985,Z3445,Z961⟩,⟨Z1167,(R u107 Z2254 107),Z3763,Z1167⟩⟩,⟨⟨Z336,(R u32 Z1413 32),(R (R Z2619 u55 55) u59 59),Z4059⟩,⟨Z716,(R u34 Z1802 34),(R Z3017 u114 114),Z716⟩,⟨(R u82 Z1007 82),Z2052,Z3498,(R u82 Z1007 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2323 u111 111) u125 125),Z3835,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),(R (R Z2696 u114 114) u120 120),Z4132⟩,⟨(R u32 (R u15 Z780 15) 32),Z1881,(R (R Z3199 u61 61) u64 64),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u69 Z1057 69),(R u34 Z2128 34),Z3579,(R u69 Z1057 69)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2345,Z3882,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1337,Z2380,Z3928⟩,⟨Z595,Z1533,Z2789,Z595⟩,⟨Z917,(R u98 Z1937 98),Z3324,Z917⟩,⟨(R u82 Z1119 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3686,(R u82 Z1119 82)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),Z2488,Z4017⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),(R u15 Z634 15)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3456,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2258 107),Z3787,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z392,Z1428,Z2636,Z4064⟩,⟨Z720,(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),Z720⟩,⟨(R u82 Z1012 82),(R Z2062 u120 120),Z3524,(R u82 Z1012 82)⟩,⟨Z1236,(R (R Z2328 u111 111) u125 125),Z3854,Z1236⟩⟩,⟨⟨Z498,Z1479,Z2719,Z4139⟩,⟨(R u15 Z786 15),(R u69 Z1888 69),(R u128 Z3215 128),(R u15 Z786 15)⟩,⟨Z1064,(R u34 Z2137 34),Z3596,Z1064⟩,⟨(R u18 Z1297 18),Z2358,Z3886,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1349,(R u63 (R u15 Z2392 15) 63),(R (R Z3936 u56 56) u120 120)⟩,⟨Z612,Z1545,Z2912,Z612⟩,⟨Z934,(R u98 Z1949 98),Z3333,Z934⟩,⟨Z1129,Z2235,Z3733,Z1129⟩⟩,⟨⟨Z310,(R u32 Z1400 32),Z2525,Z4040⟩,⟨Z654,Z1752,Z2971,Z654⟩,⟨(R u18 Z981 18),Z2016,Z3465,(R u18 Z981 18)⟩,⟨(R u32 Z1187 32),Z2276,Z3800,(R u32 Z1187 32)⟩⟩,⟨⟨Z401,Z1440,(R (R Z2646 u119 119) u123 123),(R (R Z4110 u56 56) u120 120)⟩,⟨(R u15 Z725 15),(R u98 Z1837 98),Z3111,(R u15 Z725 15)⟩,⟨Z1027,(R (R Z2088 u33 33) u43 43),Z3542,Z1027⟩,⟨(R Z1256 u17 17),Z2332,Z3866,(R Z1256 u17 17)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4157⟩,⟨(R u32 Z796 32),(R u69 Z1898 69),(R u128 Z3219 128),(R u32 Z796 32)⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3616,(R u18 Z1081 18)⟩,⟨(R u18 Z1305 18),Z2363,Z3902,(R u18 Z1305 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

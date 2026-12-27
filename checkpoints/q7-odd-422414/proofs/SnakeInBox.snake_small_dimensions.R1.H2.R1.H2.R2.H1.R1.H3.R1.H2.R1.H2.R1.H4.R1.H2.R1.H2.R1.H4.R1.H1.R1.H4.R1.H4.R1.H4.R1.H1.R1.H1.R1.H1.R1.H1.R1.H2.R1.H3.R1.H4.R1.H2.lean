import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2260485 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15638143177) (lf 3473723) (lf 9518817198302440800262)) (node (lf 1237015) (lf 12617996333166656798742) (lf 3449251) (lf 1237015)) (node (lf 127005338427527) (lf 63229100089443) (lf 11677417518) (lf 127005338427527)) (node (lf 101167352037526) (lf 66528306159669) (lf 15033253984) (lf 101167352037526))) (node (node (lf 13355835527) (lf 5436432455) (lf 3457359) (lf 13355835527)) (node (lf 118209782145159) (lf 66526963769417) (lf 13087408144) (lf 118209782145159)) (node (lf 11678343306) (lf 127008761233574) (lf 12214550582) (lf 11678343306)) (node (lf 11584834534455803985946) (lf 2007277) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 112159850864778) (lf 123709085524113) (lf 3440993) (lf 112159850864778)) (node (lf 50031738724379) (lf 12765570287955625000986) (lf 10201284632) (lf 50031738724379)) (node (lf 96768768688294) (lf 1630362445917274154) (lf 16107044922) (lf 96768768688294)) (node (lf 614467) (lf 3260675) (lf 614467) (lf 614467))) (node (node (lf 792713258540826760) (lf 6241853525) (lf 3244397) (lf 792713258540826760)) (node (lf 10335993998) (lf 6510338135) (lf 10469810204) (lf 10335993998)) (node (lf 63225475784723) (lf 13577380161131920359472) (lf 123159664394326) (lf 63225475784723)) (node (lf 6912925767) (lf 3326245) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 1204363) (lf 7181393995) (lf 3547567) (lf 1204363)) (node (lf 47832447000599) (lf 118761685926038) (lf 3359103) (lf 47832447000599)) (node (lf 1515697) (lf 827491) (lf 11677679662) (lf 1515697)) (node (lf 66524279136281) (lf 66528306077785) (lf 868453) (lf 66524279136281))) (node (node (lf 10268778631) (lf 1504253957957533710) (lf 3359063) (lf 10268778631)) (node (lf 31337759301641) (lf 136904298930391) (lf 9664544784) (lf 31337759301641)) (node (lf 4094042157) (lf 13282160193960349040712) (lf 12214681654) (lf 4094042157)) (node (lf 33539064438813) (lf 1941693) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 25839664226311) (lf 50033618231379) (lf 3309923) (lf 25839664226311)) (node (lf 85772310036618) (lf 53332555817045) (lf 10201415704) (lf 85772310036618)) (node (lf 1450033) (lf 62129722712109) (lf 14362894422) (lf 1450033)) (node (lf 1728707) (lf 3449251) (lf 1728707) (lf 1728707))) (node (node (lf 5570224147) (lf 14832836821) (lf 3375473) (lf 5570224147)) (node (lf 53328528744465) (lf 778327) (lf 136349911810076) (lf 53328528744465)) (node (lf 7852171315) (lf 132506990739632) (lf 131955757547606) (lf 7852171315)) (node (lf 127008023060679) (lf 3457327) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1543626759) (lf 6241755211) (lf 3260741) (lf 1543626759)) (node (lf 10268893331) (lf 53332287348821) (lf 3473791) (lf 10268893331)) (node (lf 1908921) (lf 57731273482311) (lf 11677810734) (lf 1908921)) (node (lf 16711622839) (lf 13872528070709319761976) (lf 131956831289446) (lf 16711622839))) (node (node (lf 5033287691) (lf 5436448785) (lf 3539287) (lf 5033287691)) (node (lf 972861642219094152) (lf 123709622493337) (lf 85772107743256) (lf 972861642219094152)) (node (lf 25841409253391) (lf 132506789404873) (lf 548922) (lf 25841409253391)) (node (lf 4228341807) (lf 1056831) (lf 4228341807) (lf 4228341807))) (node (node (lf 11745239183) (lf 63228026216531) (lf 3457383) (lf 11745239183)) (node (lf 846763051944411276) (lf 15101305045) (lf 95667980976156) (lf 846763051944411276)) (node (lf 11879702673) (lf 16108069068) (lf 15033983072) (lf 11879702673)) (node (lf 1679555) (lf 3383707) (lf 1679555) (lf 1679555))) (node (node (lf 10403111059) (lf 14832803989) (lf 3391859) (lf 10403111059)) (node (lf 417827) (lf 106390194929471084095537232) (lf 14362001443) (lf 417827)) (node (lf 1499191) (lf 64329148555347) (lf 827482) (lf 1499191)) (node (lf 1646665) (lf 3408183) (lf 1646665) (lf 1646665)))) (node (node (node (lf 4764917767) (lf 7315628109) (lf 3342663) (lf 4764917767)) (node (lf 12282159251) (lf 66526963769431) (lf 85771570872336) (lf 12282159251)) (node (lf 32438747488267) (lf 127558852821190) (lf 12214288438) (lf 32438747488267)) (node (lf 33539064487963) (lf 136905574121656) (lf 16643981418) (lf 33539064487963))) (node (node (lf 10403045515) (lf 7583965201) (lf 3473755) (lf 10403045515)) (node (lf 1269787) (lf 136903761928345) (lf 10201022488) (lf 1269787)) (node (lf 11142112669538808283150) (lf 16712016073) (lf 15033172026) (lf 11142112669538808283150)) (node (lf 1540280) (lf 8658034785) (lf 1540280) (lf 1540280))) (node (node (lf 1187857) (lf 102157552558725185994768402) (lf 3342697) (lf 1187857)) (node (lf 10335993998) (lf 15101304989) (lf 13087506460) (lf 10335993998)) (node (lf 1974449) (lf 62129722695729) (lf 16107724912) (lf 1974449)) (node (lf 116561924391106) (lf 3178785) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 14161436819) (lf 48934106587159) (lf 3342709) (lf 14161436819)) (node (lf 30239724199943) (lf 123709890961617) (lf 868387) (lf 30239724199943)) (node (lf 11437260579666835849238) (lf 1666395641519685682) (lf 933978) (lf 11437260579666835849238)) (node (lf 14564270279) (lf 3522871) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1138823) (lf 14564270217) (lf 3522875) (lf 1138823)) (node (lf 30238247673875) (lf 12617996332616565440534) (lf 3187075) (lf 30238247673875)) (node (lf 1450151) (lf 106993846205060452603936802) (lf 11677491246) (lf 1450151)) (node (lf 100617260679318) (lf 13724918087123332661300) (lf 131956428636256) (lf 100617260679318))) (node (node (lf 11208417415) (lf 5436399631) (lf 3490127) (lf 11208417415)) (node (lf 7896026202252887867526) (lf 66526963769369) (lf 117657408552976) (lf 7896026202252887867526)) (node (lf 1400970) (lf 1908841) (lf 123157516910646) (lf 1400970)) (node (lf 11584834533905444192282) (lf 2007261) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 112160656171146) (lf 132506252353681) (lf 3490145) (lf 112160656171146)) (node (lf 50031738707979) (lf 12765570287955624935450) (lf 123155503644696) (lf 50031738707979)) (node (lf 96768768688270) (lf 1630361895557480490) (lf 933946) (lf 96768768688270)) (node (lf 680003) (lf 3293443) (lf 680003) (lf 680003))) (node (node (lf 936828446616682632) (lf 14564368595) (lf 3309933) (lf 936828446616682632)) (node (lf 18143888220177) (lf 794719) (lf 10469851164) (lf 18143888220177)) (node (lf 32439284424723) (lf 132507057660081) (lf 14362124374) (lf 32439284424723)) (node (lf 5839052807) (lf 3244331) (lf 5839052807) (lf 5839052807)))) (node (node (node (lf 1597579) (lf 6107521035) (lf 3178821) (lf 1597579)) (node (lf 47832446984211) (lf 118761685827734) (lf 3383707) (lf 47832446984211)) (node (lf 1450121) (lf 860261) (lf 123156980039726) (lf 1450121)) (node (lf 1405189058262892568) (lf 66528306077753) (lf 16107044965) (lf 1405189058262892568))) (node (node (lf 13490135177) (lf 1504253957554880526) (lf 3408215) (lf 13490135177)) (node (lf 48932092911641) (lf 123709622509721) (lf 131951059927056) (lf 48932092911641)) (node (lf 7315267629) (lf 13282196222757368004680) (lf 131953610063926) (lf 7315267629)) (node (lf 1423171020843745308) (lf 16443482301) (lf 1423171020843745308) (lf 1423171020843745308))) (node (node (lf 3154255887) (lf 63227757764691) (lf 3342691) (lf 3154255887)) (node (lf 1286173) (lf 53332555817037) (lf 131951596797976) (lf 1286173)) (node (lf 26941189365777) (lf 13429720636300764741676) (lf 737347) (lf 26941189365777)) (node (lf 1859779) (lf 3482023) (lf 1859779) (lf 1859779))) (node (node (lf 5570453523) (lf 16443449557) (lf 3457393) (lf 5570453523)) (node (lf 1297089471455658000) (lf 1843297) (lf 11677319203) (lf 1297089471455658000)) (node (lf 4094107701) (lf 132506990543024) (lf 14362230870) (lf 4094107701)) (node (lf 127008023044231) (lf 3506479) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 2617368583) (lf 7315497035) (lf 3293509) (lf 2617368583)) (node (lf 10268893319) (lf 66526426882133) (lf 3506559) (lf 10268893319)) (node (lf 1400875) (lf 1612345848116297798) (lf 131953073193006) (lf 1400875)) (node (lf 1515673) (lf 136905641107641) (lf 136354877866086) (lf 1515673))) (node (node (lf 2885902347) (lf 6510223433) (lf 3359067) (lf 2885902347)) (node (lf 972878684850667668) (lf 136904298930377) (lf 10200834072) (lf 972878684850667668)) (node (lf 11142112670088899674150) (lf 16175145191) (lf 1597498) (lf 11142112670088899674150)) (node (lf 4228309039) (lf 778303) (lf 4228309039) (lf 4228309039))) (node (node (lf 11745222795) (lf 50033618214931) (lf 3211625) (lf 11745222795)) (node (lf 990878240020267148) (lf 123709890928797) (lf 100066027552796) (lf 990878240020267148)) (node (lf 11879702673) (lf 1974385) (lf 15436636262) (lf 11879702673)) (node (lf 1679561) (lf 3457297) (lf 1679561) (lf 1679561))) (node (node (lf 14161207443) (lf 9003002018649834406036) (lf 3424627) (lf 14161207443)) (node (lf 811043) (lf 106390194929471084095537184) (lf 737315) (lf 811043)) (node (lf 31339772698647) (lf 64329148424243) (lf 15435874394) (lf 31339772698647)) (node (lf 7047028807) (lf 3424567) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 9597689991) (lf 14832771277) (lf 3359055) (lf 9597689991)) (node (lf 14429642899) (lf 53332287348761) (lf 95667175669776) (lf 14429642899)) (node (lf 58827831894059) (lf 127558852821158) (lf 12214362166) (lf 58827831894059)) (node (lf 32439015923739) (lf 136905573990584) (lf 16107061360) (lf 32439015923739))) (node (node (lf 11476787339) (lf 132506252353741) (lf 3490139) (lf 11476787339)) (node (lf 32437539397651) (lf 9150562459341049888920) (lf 10201096216) (lf 32437539397651)) (node (lf 97318524510351) (lf 59930565173291) (lf 827450) (lf 97318524510351)) (node (lf 1540272) (lf 8657969249) (lf 1540272) (lf 1540272))) (node (node (lf 82209907429036952849072140) (lf 116562394103954) (lf 3391851) (lf 82209907429036952849072140)) (node (lf 1261718) (lf 14832803997) (lf 117658213859356) (lf 1261718)) (node (lf 16174686353) (lf 13577380161132188991568) (lf 933955) (lf 16174686353)) (node (lf 1630279) (lf 3178789) (lf 1630279) (lf 1630279))) (node (node (lf 117108525670547) (lf 48934106488855) (lf 3252619) (lf 117108525670547)) (node (lf 56628540203047) (lf 15101296856) (lf 16107044899) (lf 56628540203047)) (node (lf 11437260579116744491030) (lf 1666395090623021106) (lf 16643981402) (lf 11437260579116744491030)) (node (lf 15638012103) (lf 3277113) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 1204359) (lf 6107537483) (lf 3277117) (lf 1204359)) (node (lf 47830433718291) (lf 119311441649815) (lf 3219847) (lf 47830433718291)) (node (lf 1515687) (lf 106994141352965631956762658) (lf 13087653934) (lf 1515687)) (node (lf 1515577) (lf 16645005524) (lf 15033319520) (lf 1515577))) (node (node (lf 13355901063) (lf 1504253957957566534) (lf 3162451) (lf 13355901063)) (node (lf 31338296188951) (lf 123709622509781) (lf 9664413712) (lf 31338296188951)) (node (lf 4094009387) (lf 66528037642343) (lf 12214640694) (lf 4094009387)) (node (lf 1548349) (lf 2007229) (lf 1548349) (lf 1548349))) (node (node (lf 1171471) (lf 1080978823225868432) (lf 3514795) (lf 1171471)) (node (lf 10537361555) (lf 12765570287405265141786) (lf 10201374744) (lf 10537361555)) (node (lf 96768768655502) (lf 1941613) (lf 16643981370) (lf 96768768655502)) (node (lf 811075) (lf 3326211) (lf 811075) (lf 811075))) (node (node (lf 1204243) (lf 14832804051) (lf 3342701) (lf 1204243)) (node (lf 53328528777241) (lf 6376087639) (lf 131951865233436) (lf 53328528777241)) (node (lf 63225878470707) (lf 132506789224625) (lf 126458199326806) (lf 63225878470707)) (node (lf 6912794631) (lf 3408175) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 1597587) (lf 7181262859) (lf 3195205) (lf 1597587)) (node (lf 47832446984199) (lf 118211594469526) (lf 3408255) (lf 47832446984199)) (node (lf 1908913) (lf 893029) (lf 11677769774) (lf 1908913)) (node (lf 1515703) (lf 13872528070710125199448) (lf 933989) (lf 1515703))) (node (node (lf 1812062219) (lf 1712209) (lf 3424599) (lf 1812062219)) (node (lf 101715094462601) (lf 136903762043033) (lf 9664610320) (lf 101715094462601)) (node (lf 7315365933) (lf 13282196226605860028488) (lf 12214747190) (lf 7315365933)) (node (lf 1548445) (lf 15906611389) (lf 1548445) (lf 1548445))) (node (node (lf 9731956875) (lf 63228026200147) (lf 3359079) (lf 9731956875)) (node (lf 103914386186389) (lf 53332555816989) (lf 136349643374616) (lf 103914386186389)) (node (lf 62125695688721) (lf 13429734148748914294828) (lf 1597530) (lf 62125695688721)) (node (lf 11953940565911115726914) (lf 3514795) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 10134659219) (lf 14564368533) (lf 3482023) (lf 10134659219)) (node (lf 319523) (lf 53332555800657) (lf 12214255651) (lf 319523)) (node (lf 7852204085) (lf 132506722107568) (lf 136353804124246) (lf 7852204085)) (node (lf 963880284776317062) (lf 3522863) (lf 963880284776317062) (lf 963880284776317062)))) (node (node (node (lf 4764852231) (lf 6241787981) (lf 3342661) (lf 4764852231)) (node (lf 12282175639) (lf 48934106603545) (lf 3539327) (lf 12282175639)) (node (lf 32438747504683) (lf 1612345848116297766) (lf 11677876270) (lf 32438747504683)) (node (lf 2039993) (lf 136904835801273) (lf 16107044970) (lf 2039993))) (node (node (lf 9597722763) (lf 7584096337) (lf 3391835) (lf 9597722763)) (node (lf 972878684850667656) (lf 123709622395033) (lf 95667712540696) (lf 972878684850667656)) (node (lf 11142112670088899674126) (lf 16712016103) (lf 14362001466) (lf 11142112670088899674126)) (node (lf 12685090993) (lf 210015311609918) (lf 12685090993) (lf 12685090993))) (node (node (lf 11745222791) (lf 63227757748243) (lf 3228009) (lf 11745222791)) (node (lf 990895282651873428) (lf 15101305037) (lf 10469457948) (lf 990895282651873428)) (node (lf 16174686383) (lf 70926084186217) (lf 1597546) (lf 16174686383)) (node (lf 1745097) (lf 3490065) (lf 1745097) (lf 1745097))) (node (node (lf 12013756563) (lf 1761367) (lf 3277173) (lf 12013756563)) (node (lf 1315106070263595042) (lf 106390194929471084095471648) (lf 15033172003) (lf 1315106070263595042)) (node (lf 11437260579666835947558) (lf 1666395641519816786) (lf 868442) (lf 11437260579666835947558)) (node (lf 7047094345) (lf 3473719) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 10134610055) (lf 15906513101) (lf 3408207) (lf 10134610055)) (node (lf 14429642887) (lf 66526426882073) (lf 100065222246416) (lf 14429642887)) (node (lf 58827831861259) (lf 1044962122311188646) (lf 13087719478) (lf 58827831861259)) (node (lf 11584834534455804051498) (lf 136904768684216) (lf 136355548954736) (lf 11584834534455804051498))) (node (node (lf 11476885643) (lf 123709085556881) (lf 3318163) (lf 11476885643)) (node (lf 50029725442067) (lf 51133398278219) (lf 13087473688) (lf 50029725442067)) (node (lf 97318524477583) (lf 1630362445917470794) (lf 15435874362) (lf 97318524477583)) (node (lf 1507504) (lf 3162371) (lf 1507504) (lf 1507504))) (node (node (lf 82209907429036952849072136) (lf 1744981) (lf 3457387) (lf 82209907429036952849072136)) (node (lf 1261710) (lf 14832738461) (lf 10469720092) (lf 1261710)) (node (lf 1466419) (lf 13577380161132188991536) (lf 16644595832) (lf 1466419)) (node (lf 5839069255) (lf 3260709) (lf 5839069255) (lf 5839069255))) (node (node (lf 116558434312338) (lf 12617996333166656897094) (lf 3375481) (lf 116558434312338)) (node (lf 15503581351) (lf 15101296848) (lf 933923) (lf 15503581351)) (node (lf 101167352135846) (lf 2007157) (lf 15033213024) (lf 101167352135846)) (node (lf 14564335817) (lf 3391803) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1597575) (lf 7181279307) (lf 3350935) (lf 1597575)) (node (lf 30238247673863) (lf 118761685926086) (lf 3416479) (lf 30238247673863)) (node (lf 1908903) (lf 1859778) (lf 117659421818926) (lf 1908903)) (node (lf 31339772813337) (lf 2039929) (lf 136354475212896) (lf 31339772813337))) (node (node (lf 13356032135) (lf 1504253957957566478) (lf 3293523) (lf 13356032135)) (node (lf 48930482233367) (lf 123709622509769) (lf 123154966773776) (lf 48930482233367)) (node (lf 7315234859) (lf 62129454243913) (lf 126456051843126) (lf 7315234859)) (node (lf 33539064504349) (lf 1941725) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 25839664226315) (lf 1728595) (lf 3162467) (lf 25839664226315)) (node (lf 10537361547) (lf 1810525) (lf 126454038577176) (lf 10537361547)) (node (lf 96218677297294) (lf 62129722712141) (lf 14362001475) (lf 96218677297294)) (node (lf 1630403) (lf 3350935) (lf 1630403) (lf 1630403))) (node (node (lf 1812127763) (lf 14295916693) (lf 3285391) (lf 1812127763)) (node (lf 53328528777233) (lf 778331) (lf 10469916700) (lf 53328528777233)) (node (lf 1466514) (lf 132506990739664) (lf 14362165334) (lf 1466514)) (node (lf 98531217821732469624815622) (lf 3440943) (lf 98531217821732469624815622) (lf 98531217821732469624815622)))) (node (node (node (lf 106662426919046) (lf 1679437) (lf 3227973) (lf 106662426919046)) (node (lf 10256777027746147745798) (lf 1777753) (lf 3441023) (lf 10256777027746147745798)) (node (lf 1515657) (lf 958565) (lf 126455514972206) (lf 1515657)) (node (lf 12416639129) (lf 13872528070710125068344) (lf 15435907174) (lf 12416639129))) (node (node (lf 2885804043) (lf 6510223437) (lf 3490135) (lf 2885804043)) (node (lf 828746454143238280) (lf 136904298930389) (lf 136349106503696) (lf 828746454143238280)) (node (lf 1433647) (lf 136905372803303) (lf 136351656640566) (lf 1433647)) (node (lf 4228341815) (lf 134156258083004) (lf 4228341815) (lf 4228341815))) (node (node (lf 9731956871) (lf 63227623530515) (lf 3424615) (lf 9731956871)) (node (lf 121508719730837) (lf 51133398294557) (lf 10469269532) (lf 121508719730837)) (node (lf 1450159) (lf 16175177933) (lf 15033172035) (lf 1450159)) (node (lf 1646787) (lf 3547567) (lf 1646787) (lf 1646787))) (node (node (lf 10403094675) (lf 16443482325) (lf 3359091) (lf 10403094675)) (node (lf 352291) (lf 53332555735073) (lf 1597475) (lf 352291)) (node (lf 7852236853) (lf 1085497268139327664) (lf 15033172058) (lf 7852236853)) (node (lf 1035937878814244998) (lf 3359031) (lf 1035937878814244998) (lf 1035937878814244998)))) (node (node (node (lf 2617434119) (lf 7315529805) (lf 3211591) (lf 2617434119)) (node (lf 14429659287) (lf 53332287348809) (lf 83572547584016) (lf 14429659287)) (node (lf 58827831877675) (lf 1612345298024710182) (lf 136351119769646) (lf 58827831877675)) (node (lf 16711622809) (lf 136905574121688) (lf 933994) (lf 16711622809))) (node (node (lf 10403029131) (lf 6510223377) (lf 3440987) (lf 10403029131)) (node (lf 972878684850651272) (lf 136904298930329) (lf 100065759117336) (lf 972878684850651272)) (node (lf 11142112670088899641358) (lf 16712081641) (lf 737338) (lf 11142112670088899641358)) (node (lf 12617973936) (lf 8658034801) (lf 12617973936) (lf 12617973936))) (node (node (lf 783705509597364358) (lf 63228026183699) (lf 3309929) (lf 783705509597364358)) (node (lf 990895282651873420) (lf 123709890863261) (lf 10469531676) (lf 990895282651873420)) (node (lf 1450129) (lf 62129722695761) (lf 16107044931) (lf 1450129)) (node (lf 1745101) (lf 3277079) (lf 1745101) (lf 1745101))) (node (node (lf 14161240211) (lf 48934106587207) (lf 3309941) (lf 14161240211)) (node (lf 1368103) (lf 106390194929471083827036192) (lf 15435874339) (lf 1368103)) (node (lf 11437260579666835947542) (lf 1666395641519816754) (lf 16107044954) (lf 11437260579666835947542)) (node (lf 14027399367) (lf 3506487) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 11208351879) (lf 14027432077) (lf 3440975) (lf 11208351879)) (node (lf 14429905047) (lf 66526963769429) (lf 9664151568) (lf 14429905047)) (node (lf 90067113590792198824411146) (lf 127558852591782) (lf 117659958689846) (lf 90067113590792198824411146)) (node (lf 11584834534455804051482) (lf 1121530463204868280) (lf 16643981426) (lf 11584834534455804051482))) (node (node (lf 24740957921293) (lf 132506252353737) (lf 3375457) (lf 24740957921293)) (node (lf 32437539397643) (lf 12765570287955625001034) (lf 117657945423896) (lf 32437539397643)) (node (lf 792729753094504590) (lf 1630362445917470762) (lf 868410) (lf 792729753094504590)) (node (lf 581699) (lf 3187075) (lf 581699) (lf 581699))) (node (node (lf 114908697059469) (lf 7852433491) (lf 3178861) (lf 114908697059469)) (node (lf 1228942) (lf 6510338139) (lf 123155772080156) (lf 1228942)) (node (lf 32439284441139) (lf 13577380161132188794928) (lf 14362034262) (lf 32439284441139)) (node (lf 6912811079) (lf 3309861) (lf 6912811079) (lf 6912811079))) (node (node (lf 116558702747794) (lf 12617996333166656897046) (lf 3424633) (lf 116558702747794)) (node (lf 15503646887) (lf 15101264080) (lf 100067235512366) (lf 15503646887)) (node (lf 101167352135830) (lf 66528306159701) (lf 126458870415456) (lf 101167352135830)) (node (lf 15638077641) (lf 3440955) (lf 15638077641) (lf 15638077641))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1686253814d0a15 0x8921a5c30d0695 0x7622d1c23505c6 0x122c22645a583fa) (w 0x113c24083e6889b 0x16a6240847e8b4f 0xbdc23f84810881 0x11fe192838c8883)) (q (w 0xf461e884890769 0x12222d5c48b087d 0xed421f85ad8916 0x11422d8c2f70b5f) (w 0x16ce18b84518796 0xed42d6c5ad08f9 0x16de24584688b6b 0x4ca1eac44507a9))) (q (q (w 0xb3427245b981f6 0x124c1da45bb8aee 0xed41e784948b7b 0x170608d81348b7f) (w 0x170e0fb81fd0515 0x37a2e2c2b505fd 0x25c06d45c7812e 0x147a2e5c5070b93)) (q (w 0x173606d8095012e 0x110a2e7c549001d 0x11b42104443888a 0x174611f82fe8843) (w 0xfac211c4450845 0xf261e483f28ba7 0xfce21f848b0865 0x3a219c48707f9)))) (q (q (q (w 0x154400745d58a9a 0x175e299800e8aa3 0xed22ecc0c5018e 0x16fc1fc448f891e) (w 0x176e16881d88b7f 0xba42af45dd85aa 0xf2c1f445df85ce 0xfbe24583ee8bc3)) (q (w 0x10b21e6c3cd07ed 0x122c21443f78902 0x10b628e800e8853 0xed41f4846d0921) (w 0x25405743e9826e 0xf3c1f645e3831e 0x17961fb841e87db 0xf822f3c40b0399))) (q (q (w 0x3721e3c0f5078e 0x24406d43e180a6 0x71c0e4828c8bd3 0x17b621983f08bd7) (w 0x10d22f7c48b0835 0x10ae21585f1890e 0x161e1db83bb0b0d 0x1fa2f9c10d0739)) (q (w 0x33e0368271019e 0x17d605b80b505f6 0x9b403780cd00fd 0x2542f185f501b6) (w 0x3a2fac18f0372 0x17ac00745f78a0a 0x17ee18085808bf3 0x1672249c4450925))))) (q (q (q (q (w 0x161e2c385830772 0x145a1e5c3cb08d5 0x11ca235c5070532 0xb9c2b744738902) (w 0x11be245846e8bfb 0x122e29080fb0ae5 0xe422ffc48707e1 0x120c1de460188fa)) (q (w 0x3d400083db0c07 0x181e151838e8c0b 0x4e2304c48708e1 0x9b403f460b8236) (w 0xefc1de80008c1b 0xefe24383e4877b 0x183e2a2811b0a2d 0x100a2fec2e30bf9))) (q (q (w 0x62430343cf879e 0x181e04080e08807 0x106a308c0fb062d 0x17b40ba441b8b6e) (w 0x17b60b2837a8b6f 0x184e01e803b01b9 0xe1230ac07301b5 0xefc238426b84d6)) (q (w 0xefe236845c870b 0xd0222ec165033d 0x121c22d44718236 0xd4230bc3f108b7) (w 0xf3c0ce435186c6 0x1096241842486c7 0x762227c481089d 0x4341b5448184d2)))) (q (q (q (w 0xa9c0ec461986ce 0xacc0ec461b854a 0x10d62ff84348c3b 0xe720aec15d0305) (w 0x4441cd45ff8646 0x178409a461f872e 0x12f400746218802 0x175617385d48c47)) (q (w 0x73400086030815 0x57c0b186048817 0x180e173857a82bf 0x18960dd81090371) (w 0x372313c23f03b1 0xb9c2904629809a 0x18b617384c08c57 0x18be17f821b05f5))) (q (q (w 0xaee0e981d70576 0x37a318c3230731 0x6e2319c0dd00e2 0x7f417d4635831a) (w 0xba4283463785fa 0x157c06084da8c73 0x18f60fc81ec8c77 0xe3a31fc23d05f9)) (q (w 0xbca1c7c3b50b5a 0x17c424645ad8b5e 0x190e1da82bf0c83 0x594160843502ed) (w 0x102a21ac1af04a2 0xc7a322c2050416 0xdea323c1ff03ee 0xda20cdc3430336)))))) (q (q (q (q (q (w 0x924205464982b2 0xac40ec425384a6 0xabc30e464b856a 0x187611d8626855f) (w 0xc9415184410721 0x189e11a82f48883 0x10ba2dfc5bf02ed 0xed21e6c177079a)) (q (w 0x8d41ad44918922 0x193e0ab81bc8c9b 0x124e1da8493085d 0x732246c48d0769) (w 0x2b40304415882a 0x12242d582f0815b 0x10be222842e8913 0xed40d183cf0929))) (q (q (w 0x19460f782868b57 0xa221fcc40907f1 0x6f2204c287004a 0x4440de4653830a) (w 0x195e1fc817a8cab 0x11fa328c4090ca1 0x35426845b58b6a 0x196e0f0827c8cb3)) (q (w 0xe7232ec3250625 0x197e19a831b020a 0x7b2207c40f0399 0x9e18c831b004e) (w 0x198618c81070641 0xff61fe84870919 0x104c0e644878342 0x198e19683128827)))) (q (q (q (w 0x10ea244c4890769 0x6bc280443b888a 0xff61fe819e888b 0x6da17ac5af05e9) (w 0x190416045af834a 0x7841124641876a 0x199e0f085a28ccb 0x37a334c0b901b5)) (q (w 0x19b606d866b8072 0x7b2337c19109fd 0x72412d41ed838e 0x7be0e381ee84b7) (w 0x11fa31ec1c70c79 0xc2c194447f876e 0x6fe0df81e68653 0xcb20f3c30b0655))) (q (q (w 0xc3c1c1432b8616 0xd36186834c865b 0x47a12cc1c304b1 0x3cc18240ef81de) (w 0xc0e0798302823f 0x1912182c3b90805 0x70c12943838382 0x100e1dc844084a7)) (q (w 0x21e1c3c30001 0xf0400043c5878a 0xf061ed80f48003 0x3d21edc3dd01e9) (w 0x10340e640f587be 0x73620881cc87bb 0xf4a1dac4950769 0x120c22343d388da))))) (q (q (q (q (w 0xf7624283dc87bf 0x103a206c47b08a9 0x119c000440f88f6 0xf6e23383da8003) (w 0x109a0e6c4670399 0x10f41e14411887a 0x104e21e84128787 0x47a1e2c4070789)) (q (w 0x714181411f838a 0x47e184811e8607 0x3a181c3090605 0x8741a8440789de) (w 0x109e2a9800e86a3 0x3a21ec559001d 0x1574007444189b2 0x11562aa800e888f))) (q (q (w 0x10d2233c4a1001d 0x824332443585ca 0x10762f8841c88db 0x6f223dc1af0cdd) (w 0x63c2fa84838216 0x125616382fc890b 0x1232277c2090589 0x82432145598be2)) (q (w 0x8401280de8c87 0x77420540258c7a 0x1b403e463d83c6 0x18fa322c0db01a6) (w 0x64c0dc466585ae 0xc8c07b831e8ce3 0x181e05c86068ce7 0x37a33ac0050191)))) (q (q (q (w 0x25415d4677808a 0x15641614679813e 0x16be0c285ae8ab3 0x19ee0a481a50375) (w 0x6e233ec1db0449 0x524329467f830a 0x176e28285da8d03 0xa1a23dc47b0a01)) (q (w 0xaf612382bd0cfa 0xe0a33ec08904fd 0x1a160f1868383ba 0x115a343c37d06e9) (w 0x13c06f46898826 0x6f40a4805c809f 0x18e202ec1850152 0x176c17d40a9854a))) (q (q (w 0x11404080de8c73 0x10841fb822704fe 0x35221bc439086e 0x2e406084d1035a) (w 0x14041048437058a 0x8b4136828f0a22 0x141c12885db05fa 0x14140ec8639054a)) (q (w 0x5241b044378a2a 0xe440c2838b037a 0x11f41c6846908fa 0x2e404080da8717) (w 0x18e60d281b88873 0xbea21bc4370a11 0x176c28281d90152 0x2e406a40a9886e))))))) (q (q (q (q (q (q (w 0x10de123828881ab 0x6e22edc62f0151 0x121427f418f831e 0xa32242c501035e) (w 0x96c146468b8042 0xe402b80050042 0xaec33c80db01be 0x8f40d7848509fe)) (q (w 0x75c16a82fd0a02 0xc941c542bb8152 0x8940ed86610a1e 0x144c2de83d10846) (w 0xc1c116823b0412 0x145c28282fd0a22 0x142415d80a905aa 0xa1a11dc5db051e))) (q (q (w 0x49c1a642bb848e 0xf12242c343067a 0xb14019867980ce 0xb2c20a82090682) (w 0x9fc15f81dd03c6 0xfdc2f8845b04fa 0x974104848f091a 0xd141a781d90a22)) (q (w 0x13ac281850d0a0a 0x6fe00a81be8d1b 0x1a3e11a82270b46 0xe32244c2350911) (w 0x16a418083710652 0x114c2308485091e 0x190c12683dd081e 0xca6246845b0412)))) (q (q (q (w 0x8dc1b5815b0935 0xe36178836b845a 0x144410483010679 0xf1420c4453868a) (w 0x95c0198419802a 0xb0c2d182270d1e 0x17c410486430682 0x16f4211848d08b6)) (q (w 0xb420c4033846a 0x168c113868f04ae 0xd0611a82bf0586 0x91c20cc0970511) (w 0x11241818375090b 0xcc1a082050826 0x14341ad8389064a 0xa6415084eb0a06))) (q (q (w 0x11cc15184b5053e 0x108c24685f1091e 0x8d41e884690b7a 0xb6c16e81d88067) (w 0x121624286428683 0x1a3c2d1831106b5 0x116c2118469067a 0xc4624685bd07a2)) (q (w 0x1a32232c3c708c9 0x66c162468d84a2 0x93412b840a8337 0xd0c1a3811d0336) (w 0xc9418081df06b6 0x76c00a86610a1e 0x144c11a85a3044e 0x145c27585030a1a))))) (q (q (q (q (w 0xd42fb424d8412 0x1ec20480dd01ae 0x304139850709a2 0xb0c12382510172) (w 0x12342f882090c86 0x89420b81be80f7 0xa8417683dd044e 0xc6c081836c837f)) (q (w 0x76c1128333045a 0x3541624273850e 0x1a3206ac24704ce 0x354139850708d6) (w 0x143c03d82cd09a2 0xe9c1a7845303b2 0x93410483a10752 0x16f421184910796))) (q (q (w 0x11cc24685f108b6 0x14141838501091e 0x12d203dc5150a22 0x2e42e5838d0546) (w 0x82432182c304a2 0x16f4221848d0be2 0xaf4180819a84cf 0xb2c10482ed037e)) (q (w 0x892139c2750592 0xa8614381db06d6 0x96a06ac1ad01a9 0xb1405c80d50c2a) (w 0x17c410482a1048e 0xb1c2de8423091a 0x145413382cd09a2 0x10e413f40d58a12)))) (q (q (q (w 0x11ac1288267858a 0x1ec06a42a18a0e 0x108c24883cb049a 0xc1c239845b0b7a) (w 0x12342f882a10a0a 0x82428b848f07ee 0x142428a85010a22 0x2e4060865880f7)) (q (w 0xdc433f838e81ab 0x76413680d5058a 0xea41d3834f067a 0x14042888505068a) (w 0x1454246845b0be2 0x8bc19440d5851e 0xeba150c2f10466 0xb3426881ad04d6))) (q (q (w 0xa3c06a82a1058e 0xf2c126835300f6 0x17c422d84230886 0x12342de849108e6) (w 0xc1c2808209091e 0x143428285150a22 0x142428b850b0a06 0xca06ac2eb00f7)) (q (w 0xaec1ba4033851e 0xe24287830303d2 0xd2c0958361064a 0x103c20984610892) (w 0xa3c0f885030a1a 0xaf60ed82ba849b 0x93410285a3057e 0x11ac14f828f046a)))))) (q (q (q (q (q (w 0x10ec21184850a2e 0x16f406a848f08e6 0xcc15184b5051e 0x12441e5848908d6) (w 0x95c0cd40338a2e 0xd0c01780ef078a 0x6fc1a481e50602 0x82418885a3044e)) (q (w 0x108c27582990a22 0x116c24784730876 0xf7420b8415091a 0x1434165840f07c6) (w 0x16f406a81f10a06 0xcc1648517046a 0x11fc1c080f481df 0x8d4188868f0692))) (q (q (w 0x19e20dfc48f0b52 0x94413f82c5005a 0x168c1138015037e 0x105c07785110412) (w 0xb241ee8413082a 0x3540f880330596 0x16f4211842f0876 0x13ac281850d046a)) (q (w 0x1cc12d402d8a2e 0xc62019c28b050e 0x1442039c1e90662 0x11ac15184b5090a) (w 0x144206ac517051e 0x16f422180d50542 0xb428b85030a1a 0x3be0ad81ba81ab)))) (q (q (q (w 0x39424d84d1035a 0x9cc28041bf81d2 0x10ec239845b0a22 0x16f4247848d0846) (w 0x35428b85030a1a 0x1ea0f4c46b051e 0x114c183850f00e6 0x19c2039c2eb0a0a)) (q (w 0xdac17b424d835a 0x1cc12684b5037e 0xc62039c5bd0886 0x143c03d8331060e) (w 0x94413e81e103b6 0x10bc22d80730a0e 0xbac28285bd091a 0x144c06a82cd09a2))) (q (q (w 0xb628a81e9005a 0x892039c1850c71 0xf1203dc2150422 0x8a411280310022) (w 0x7a60d681b881ab 0xddc1ba806b04b1 0x8560ad81bc80d7 0x84610c82110679)) (q (w 0x142210cc40d08c1 0x7ec18d402d805a 0x7ac14542738642 0xa8630e82fc853f) (w 0x6e405a80cf016d 0xa8415282fa819f 0x7540fb803285db 0x8ea194c2ff0623))))) (q (q (q (q (w 0x78c1c1423b8c6e 0x20413f82830526 0xafc05c80bd01b6 0x12341fb85f10582) (w 0x13ac2868251091e 0xca205ec1f10a2e 0x142405e8507054e 0xb1c2ee82d909a2)) (q (w 0xb428585050476 0x1b403f402d8a2a 0xa7a036c0b5016e 0x11406e407f813a) (w 0x2f60b38182816f 0x78e0c2828f0735 0x169211dc1970379 0xdd2149c2690436))) (q (q (w 0x2a214fc48f08e6 0xb2054c1d503ae 0x95c1e24329866a 0x1054280819b023a) (w 0x140c28682cb0592 0x190a0cdc34309d6 0x77c283819b0576 0xc4c0ed81e103ca)) (q (w 0x116c194850f0602 0x123421d844f08e6 0x82428a85bd091e 0xc8c28585090a22) (w 0xddc0b2866e84af 0x14041cb839d06fa 0x11cc32f850f0602 0x14141838515091e)))) (q (q (q (w 0x95e12b802d0a22 0xb428283070cbd 0x78401985068577 0x177417d42c983b6) (w 0x198c10c834c8663 0x7d410b8357024e 0x894189833d0686 0x1234211844f08b6)) (q (w 0xc0416485bd091e 0x95c05482bb0a1e 0xe1c28685110412 0x85e28a8509005a) (w 0x894289822d06d9 0xc6c0ed81030b46 0xc1c2de84230632 0x144210cc3290a0a))) (q (q (w 0x86628482190412 0x142a12bc0450c0d 0x6fc28942198432 0x196a0dfc2f30912) (w 0x6fc28542bb84a2 0xab425a83d1087e 0x16f421782bb0a0e 0x142414782190a1e)) (q (w 0x6fe01682170a2a 0x8240f281df0335 0x4c0cd41e58602 0x89411583170466) (w 0x82418081bf03ca 0x113c239845b0a22 0x123c24684230876 0x142c10c850f0b7a)))))))) (q (q (q (q (q (q (q (w 0xaea0cdc5150a12 0x10ec13341bf8926 0x144410485bd085e 0x66c154850704a2) (w 0x14542848217051e 0x5a4196402d805a 0x19f20b4c37506f6 0x91c146419b8536)) (q (w 0x85e0cb81b883cb 0x96a10cc323063d 0x94413f426784c6 0xca606280d88593) (w 0x36a1a5c25104f9 0x6540dc43578132 0x19221b5c3a906b7 0xe721b5c36b066e))) (q (q (w 0xcde19b8371832a 0x144c1dc836b0a2d 0x6f21c1c50b0776 0xacc2ee4389832a) (w 0x14141c6c2ff05fa 0xb41db85170706 0xe5408681bc8737 0xaec2f2846c872b)) (q (w 0x144418380270a1e 0xaee28a85070a0a 0xa3c0fe82a9072a 0x145c2ed8395845a) (w 0xe860168513076e 0x145c1cb83a305f5 0xe840ff802d076e 0xedc28b839b072a)))) (q (q (q (w 0xb41c185090a26 0x8042ee82fc872b 0xe9c17e439b8a0a 0xe0c17f839b06ce) (w 0x19521b3c395005a 0xa3c15282bb06ca 0x8fc282861d045a 0xd9c30e82d105f6)) (q (w 0xe0c2848505072a 0x22421a402d805a 0xaee1e18476847f 0x59a1b2c149036d) (w 0x5f60be81810132 0x6f21b3c1090375 0x30416043838be6 0xe56062842c8583))) (q (q (w 0xe521cdc2090585 0xb4c0ec4395818e 0x48c0a343a185ae 0xe9e09181408747) (w 0xd0a1eec0fd0635 0x10a430043e38412 0x10360c981bc8813 0x3f40a0441782ae)) (q (w 0x14ac11c849c8853 0x99e133828a886b 0xe8a229c09d0aa1 0x7ba235c147007a) (w 0x11de146828903f2 0x160223fc1250c09 0x27406f44858236 0x121624285388927))))) (q (q (q (q (w 0x36a24dc5b7033d 0x26c31144eb8136 0x18241bc4503897e 0x14361f681328a13) (w 0x1812287c16502e9 0x28a288c1c50612 0x15fa289c0030012 0xc041bb45a381f6)) (q (w 0x16de0f082288b4b 0xfa22e5c23906c1 0x168c29143e981f6 0x176e11c84a68b47) (w 0x19322f9c235044d 0xd8c1da45f78776 0x10b40d785d686c7 0x14dc0d78520885b))) (q (q (w 0x11160d984448c0b 0x36a20ec41d044d 0x9cc0f64607812a 0x60c03a835683db) (w 0x1856082814084e7 0x41409f46398212 0x7c06f413f8212 0x134407284b48c93)) (q (w 0x1d4082818289a3 0x12c203ac09f0bf2 0x1d20c1c4e90546 0x27c06d809f0cd6) (w 0x1d400280bc80eb 0x1d404f8649013e 0x14e416684d480eb 0x10b401e813e817b)))) (q (q (q (w 0x37c06e809b013a 0x6bc03a81b109fe 0x53c0918614885b 0x6c427f842d00a6) (w 0x48a216c1af00ea 0x414324c14500a6 0x10b403a8519088a 0x1d428c84450c2a)) (q (w 0x89203ac109085a 0x82411342258412 0x111606284ea885b 0x37409f803d0245) (w 0x2d430680ae827f 0x94a014c0930052 0x2ba102c20b040a 0x53c0de40af8216))) (q (q (w 0x94e02a81468417 0x6ea275c1050379 0x13ac0a0413b8276 0x8f412081d889d7) (w 0x41432486388c1b 0x17c41cd41098212 0x140f74615891a 0xcfa31cc25b0066)) (q (w 0xcd418d464d8236 0x19662e981368cab 0x16ce18085b30921 0x15660d880c10ab1) (w 0x196e2a2829d0971 0x198e297829d096d 0x19ae17f81ff06e1 0x19ac0ec826f0c3d)))))) (q (q (q (q (q (w 0x9be28e862f05f6 0xa6c28f80750705 0x6bc147826f0a46 0x19be03a820a8cd7) (w 0x12dc33586630a3e 0x198e0d781b109fe 0x6f20c8c1910739 0x198c0a7839d831a)) (q (w 0x26604c82728cd7 0xa240bf807902cd 0x59e03b828880f3 0x5fe14381fb0ca1) (w 0x7ee2c0829b0991 0xa2a01dc03b0281 0x27c2e1414183de 0x64428b829d0a0e))) (q (q (w 0x18bc17f81d903fe 0x2a6282828f0152 0x141c23d809f00f1 0x142c151829b0a2e) (w 0x198c33584b50152 0x2d203cc1b1051e 0xa3c27f80950906 0x64c10540958326)) (q (w 0x6bc0d880950153 0xec0a2407980f2 0x74c32585d08077 0x2d611a852a812b) (w 0xbfa0c8c3250a4d 0x72c18341d38c36 0x9ce17282c883df 0x11b2164c093009d)))) (q (q (q (w 0x7f4188430785ce 0xc46079851083fb 0x6fa236c3bb0c4d 0xedc2da41bf85ce) (w 0x120e1dd848888f7 0xe2a02ec0a500b9 0xb840cd40a5876e 0xb86172834a8337)) (q (w 0x11b21a5c2e30be5 0x14014438b85c6 0xb8e17184828053 0x1a2a236c2e70c85) (w 0xb843024483803a 0xecc114841f07ee 0x122608481bc85c3 0x6c427f850582aa))) (q (q (w 0x8641b04511835e 0xe241d88149027a 0x78429381db08d2 0x13fc03c804505c2) (w 0xc6209ec1af0362 0x4f4295832f03de 0xb840ed81e10a4e 0x4f60d7804500f2)) (q (w 0x4f428f82a904dd 0x3f418f413d835e 0x144429580a50646 0xb840ed81e10a4e) (w 0x4f4297866f0a3e 0x6c427f804500f2 0x2a425b413d835e 0xecc1d882f701d2))))) (q (q (q (q (w 0x13fc028849d00f2 0x14b203cc1af0362 0x6bc03c8523027a 0x8c0514079887e) (w 0x1d40de81450326 0x37c06e8071037a 0x6bc0d884ff029e 0xc7a03cc079027b)) (q (w 0x149c0ed8111020a 0x8a403a851f03c2 0x6bc03c85ef0766 0x53c09e8045037a) (w 0x1e60d781b109fe 0x19d2082c3010629 0x55421a40038006 0x4441b6426f82a6))) (q (q (w 0x127411c852b037a 0x8b409e805104de 0x6bc0d884ff00f2 0xda209ec39d00f3) (w 0x3141ab41af8752 0xc9420482808363 0x9be1d983b103c2 0x14c170c0c701b9)) (q (w 0xbde02880de80a7 0x6340bec10302f9 0xc8203cc079027a 0x9441ba413d83da) (w 0x17ac0fc848083db 0x9ca0fcc289051a 0x53c2144369853a 0xe760f0831686eb)))) (q (q (q (w 0x6f417d810b019d 0xea60b28176819f 0x140a204c0790971 0x140221ac275013a) (w 0x4ca240c02d00f2 0x15ba1c2c377070a 0x6cc28c45018412 0xe941cc450380f2)) (q (w 0x193430b8174874b 0x5940d9830101f6 0x84c12f86888a23 0xdec1bb81f30656) (w 0x144418a83170686 0xefc22883010236 0x5d41f8860907ea 0xc560d980fb02ca))) (q (q (w 0xc5e28c811b0a51 0xcae07380e5092d 0x892287c0790a1d 0xb9c277422585ce) (w 0x10b6216852889df 0x6d61b381b5035d 0x6be0da81af036d 0x89a0dac6210341)) (q (w 0x6ba1b3c1350ba6 0x14341da41af82b2 0x4cc017847e8a1b 0x1e41fe402f826e) (w 0xdc619a837087fb 0x89c0f082090b1d 0x3ec2c7447f8452 0x4dc2e085290a23))))))) (q (q (q (q (q (q (w 0x16d60a981ba8a2f 0x174e06e80c70b9d 0x3722f7c0c50bd1 0x31c31445f380a2) (w 0x185e03c83d08c0b 0x1952310c2350b61 0xb4c306462781fa 0x192c169c2ff05f6)) (q (w 0x24419446298cca 0x20407b817a8653 0x3f432484288c87 0x8e01183a28c93) (w 0x66603c81990b7d 0xcb21d1c2cd0581 0x5942b5466384be 0x19c606185aa8cd7))) (q (q (w 0x183222ec07908b9 0x19d617d82fd0562 0xf0233cc16507f9 0xd441d7467d8352) (w 0x53c244435185fa 0x65419c839e8d13 0x15242ee82b30756 0xce608f864c8567)) (q (w 0x45408c80f902bd 0x1a360d2835a8d17 0xd8e03c811b06c5 0xaba24dc0790935) (w 0xb5e17e82ff05ae 0xf2422e843902f5 0x1e41f283e70866 0x30c2af468f82ca)))) (q (q (q (w 0xddc331837a8d23 0xf7c23c83030cc7 0x19c2349c3c1078e 0x1a412c83c30232) (w 0x18241bb837b06fe 0x9662088079091a 0x5e40c4840d097d 0x4cc09c814904ae)) (q (w 0x159c03c811b0342 0xed421983ed07f2 0x104603c80fb091a 0x4dc338c1490819) (w 0x5ec0c48257097e 0x1a5603c81650a1e 0x3d4181838106ed 0x6140f440f58892))) (q (q (w 0x19c26d85bf0d2f 0x3e407a83c30176 0x67408c81150d2a 0x15ac0b2845d06c6) (w 0x10cc30483ed07f2 0x151c208848d076a 0x14d403c84f10ac6 0x17f434485070a3e)) (q (w 0x10462b0856d0772 0x59434ac3630acd 0x17f428f85350ad6 0x15a41dd86890a0e) (w 0x10462b0841106d6 0x1e409481150265 0x16ac12b81388d33 0x1a6e03c83b507da))))) (q (q (q (q (w 0xed41fc867f0a1d 0x69403c856d0772 0xfec041818a8d3b 0x4dc00883db005e) (w 0x6141b2816b01f6 0xfe434c850f02f6 0x15a41dd83b507da 0x59434e838706d6)) (q (w 0x158c2a380fb0ad6 0x147c29a807909e2 0x15842fe86890a0e 0x23a017c411034a) (w 0x1a742b5408f860a 0x147c2fe85610822 0x2ec0d5418b8a6a 0x5bc04741ab880a))) (q (q (w 0xef409483d70782 0x95c03385c10002 0x13c42b185470752 0x16a41da83f907da) (w 0x1cc03c83b9091e 0xee42d585670d22 0x62b5816500f2 0xde42258381078d)) (q (w 0x3d412c80690606 0x19e03c848d0c12 0xf0c033867f0b7d 0x46c08c811501ea) (w 0x3e42b581650002 0xee424686090316 0x13c42b185470ada 0x141c28f853500f2)))) (q (q (q (w 0x6942b085fd0d12 0x147a000c02f0822 0x46c349408f8cd6 0x5d40bd816b0d36) (w 0x182427885630d32 0xed41fc83ed091a 0x6ea0c5c3bb00f2 0x1e412b81350292)) (q (w 0x6a40f484da84b3 0x6a62788563078e 0xd7c1ae81f503cd 0xc42094c129025a) (w 0x1a4409483db0356 0x6a422c84790cc6 0x9640cc818502d6 0x147c27885630b56))) (q (q (w 0xdac2b48387034a 0x11a41da83ed0c12 0x1e4246808f07a2 0x5ac03483a88253) (w 0xde4181844b078a 0x454349816f06ee 0x3e4094811b0232 0xfe4047856b0316)) (q (w 0x151c24683b50c12 0x14d403c84f10ac6 0xe1c20885fd0a3e 0xeec3448507005e) (w 0x1584000836b0ad2 0xbe04785348003 0x4ca047c11b0acd 0x4a603c819d0cf6)))))) (q (q (q (q (q (w 0x5240dd81ad0c75 0x2e406e8045026e 0x23c094416b80f2 0xfd41f885e10866) (w 0x141c28f807902ea 0x19c1e180f48253 0x16ac2e08119022a 0x6ec02280b90292)) (q (w 0x2040d280df01b6 0x16fc34a860907da 0x151c2ef848d076a 0x15b403c84f10ac6) (w 0x19e07c80fb0ad6 0x5dc07a80830785 0x4a207ac3c908e6 0x19e283851f00ce))) (q (q (w 0x147c24d868f02d5 0x10cc047819c8253 0x36c040817707e2 0x1032047c0790172) (w 0x8402b416b82b2 0xdb40f78243063a 0x3d20bac1bd0222 0x4d42e08119022a)) (q (w 0x5ac25f81750292 0x37c06d80450072 0x17841e481770102 0x23c0cf840107fe) (w 0x3dc07d80f90aca 0x13c42b185470252 0x141c2b5851f00f2 0x15b403383b70ad2)))) (q (q (q (w 0x19c0d2862480cf 0x5641db856880cf 0x18ec0d285df07fa 0x6140f4867f037a) (w 0x14d42b6802f00ce 0x1a4a017c0010d12 0xacc17d406781f6 0xbea047c2b7042e)) (q (w 0xe9207ac3510726 0x177208ac195066a 0x6ec0dc80f50c8e 0x3dc07d8565022a) (w 0x15241c681650252 0x3d6346856b0a3e 0x4dc2e0803f00cd 0x11cc071804b00b6))) (q (q (w 0xffc25183d30bc2 0x69422e81570802 0x6e40a484db0c76 0x6140c381bd03d2) (w 0x8b404784bf01ea 0xe1c2b58165071a 0x15242788563005e 0x141c28f853500f2)) (q (w 0x672000c0010d12 0xc041bd402f8236 0xee01d83a6807f 0x50a02dc4650699) (w 0x824238406780a2 0x3d615782fa811f 0x177208ac2fd047a 0x4a61c681150482))))) (q (q (q (q (w 0x17120bac11b0369 0x634000418b8482 0x12c09a41998c9e 0x8dc11a84aa833f) (w 0x6ae02584ac8353 0x6d607d86590b6d 0xc620fac2090951 0x16620e5c1cb038e)) (q (w 0x78432e42178c1e 0x9a413880b0847b 0x96618385268163 0x412157c24b0815) (w 0xdac2cc42b381f6 0x46c2ca43038b2a 0x140c24043058a82 0xc760ab81ba8633))) (q (q (w 0x15121b2c1e10b21 0x3a4251436d8546 0x3a424c4379897e 0x12e2195c32b0962) (w 0x55c1c4436d86da 0x132c07284e48727 0x1f21d3c2e3074b 0x1f606880d704e2)) (q (w 0x34604081db03c9 0xc9406bc3d10c01 0x2f605e853683cb 0xf16265829b0ad1) (w 0x14d20fdc1fb0acd 0x136a1e9c4b90536 0x4821ebc4b10536 0xe9c2d641218c26)))) (q (q (q (w 0xf6e01c8056874f 0x37a1f8c0390191 0x10d21edc0db07b6 0x1e40d043f5812e) (w 0x68e03c81a28343 0x17020cec0790339 0xba42db43fb80f2 0xb7e16f83a285d3)) (q (w 0x33a04ac1cf0129 0x1e40ba40cf8326 0xe8e078868a82eb 0x16a1f4c1b307d1) (w 0x1e42d5405b861a 0x102e03c8516880b 0x57a172c2e508fd 0x1e424340f181e2))) (q (q (w 0xc661d9831882bf 0xe6a1d4c0790751 0x1e4017439b85ce 0x6d60d981b4805f) (w 0x99a0bec17d0379 0x12e2133c4830042 0x5f21d9c49f01d2 0x18142a8417d831a)) (q (w 0x10ce32d85348823 0xbec21ac2b10541 0x9cc0f085728897 0x9ac1a844598502) (w 0xa6429c426b85f6 0x61410543518a6a 0x41e083803a8417 0x6f222ec1030379))))))))) (q (q (q (q (q (q (q (q (w 0x3041cd44658292 0x10de147843688e3 0x151211ec3010479 0xfcc1cd435186a2) (w 0xfce06082cd0716 0xb640d6826b0375 0x11e611a82e884d7 0x96c0ea82630281)) (q (w 0xfe128803e8283 0x19420a0c14108ed 0xc041f1426384d2 0xabe12a82ae84d3) (w 0x11fe2ef80a101bd 0x99a243c2e70ae5 0x28423f8005800a 0xb9c2bb40a18bbe))) (q (q (w 0x7240e3828684cf 0x50403b8356850f 0x2842ef809f08ee 0x11de17e85fc86af) (w 0x26223fc2e70a6d 0x37c01c85f901fe 0x177c04f80a101b6 0x6141d4409986ae)) (q (w 0x15740ec409f8102 0x1752050c2a9054e 0x1e003800b001a 0x15d2027c09d009d) (w 0x1c2ee40ff85ce 0x11de23b83578bfa 0xbfa173c2e70af1 0x177c2fe8477054e)))) (q (q (q (w 0x10e021806288ef 0x11dc2ef81fd06ad 0x177c17685fc80c7 0xaac17d4357800e) (w 0x43421444998c5a 0xf6c01c812307ba 0xa140f580df01b6 0x3441bd41eb8cc2)) (q (w 0x113423783a90cba 0xc9418080a507de 0x11fc0b281eb090e 0xbec14782a50c1a) (w 0x8b40c481ef05ce 0x18ac00385df08ee 0xd5c13386030132 0x12642fe80ff00c6))) (q (q (w 0x1e03185df0bfa 0x17f400382a905f5 0xf44003c0630bbe 0x8400e828a80c7) (w 0x1c30a85808133 0x3fe12082fe81a3 0xe0a0f5c0070c2d 0x1c17a4267832a)) (q (w 0xb9e11a8576850b 0xbd62cc83b70b29 0xd5e2bd83b70aed 0x46c10b83b90b01) (w 0x16421c1c0070902 0x17721e8c593076e 0x99413143dd854e 0x996003848e84c7))))) (q (q (q (q (w 0xafa1f7c0070c81 0xafe0038209083a 0x98e32882630c71 0xbca13ec00704f9) (w 0x1c16142f3800e 0xbc600382f08587 0xa0a140c0070501 0x1c13f4283800e)) (q (w 0xb1600382c484ff 0x8a2113c007044d 0x1c1154229800e 0x107600385ac8457) (w 0x16fa201c0070805 0x1c1c74429800e 0xed600383b4871f 0x16f2226c0070919))) (q (q (w 0x1c248446f800e 0x35600380d488ef 0x1ea202c0070809 0x1c016407b800e) (w 0x11fe00385b0805b 0xb02243c0070ab1 0x1c2d942c1800e 0xa7e003829e891b)) (q (w 0x10b223dc00708f5 0x1c1b3442d800e 0x1206003848086cf 0xd8a1fec00707f9) (w 0x1c2864363800e 0xfa600383e8891f 0x57a0dac0070369 0x1c33c415f800e)))) (q (q (q (w 0x79600381e48923 0x35a22cc00708b1 0x1c1d340d7800e 0x1e0038620874f) (w 0x12661dd836b0b35 0x9fa24dc42f0501 0x159a1e6c3b1079a 0x157a172c20905ca)) (q (w 0x12278c57305d2 0x46c1b34005803a 0x2b410a43678412 0x6b40dd40ad82b6) (w 0x141e16c82fc8a07 0x150a286c2d905f5 0xeb41b7451780f2 0x33e15b80ce875b))) (q (q (w 0x167a28fc11b0809 0xf8a24cc3b90932 0x9441f7411f823e 0xb1612882c487c7) (w 0xe1229ac1650a81 0xe161d880fb02ca 0x682197c32f0395 0xbf2093c12d024e)) (q (w 0x5941e641a185aa 0x151e30682fc879b 0x15222acc0ff0661 0x17441984549850e) (w 0x9e0e580268abb 0x102c29e83e90a31 0xfa612882828397 0xa0a2b2c3cb08ed)))))) (q (q (q (q (q (w 0xb941134283885e 0x1426284844c85cb 0x174a2b5c42108ed 0x128c07384db0652) (w 0xca60cc856106f2 0x173c01c86070001 0x39c26d85ef0652 0x6642b083790946)) (q (w 0x178c066818e8653 0x36c06f801b0002 0xde426d83290126 0x664251856101ce) (w 0x38c0d684da8037 0x66425185f5097e 0x6340de810b0036 0x112a00dc0010c6a))) (q (q (w 0x11da049c0950742 0x62c2ee40cd877e 0xb34161410b8cea 0x51602881448317) (w 0x13ba0c6c189071d 0x1484294818f84a2 0xca603c85188333 0xa4614882970829)) (q (w 0xb0a183c56b060d 0x3040c543798182 0x78424d846e8317 0x126e02a84928897) (w 0xd0a251c21300b5 0x195c1da40cd819a 0x136e0b28404897f 0x15fa201c2350805)))) (q (q (q (w 0x199407a44ef8bf6 0x7841f440f58742 0x15862b2836087d3 0x160a2b2c5a50ae9) (w 0x176c2c143c5878a 0x134428541a98352 0x142e0a981bc89a3 0x85c1c183b90a71)) (q (w 0x15ae11c82288707 0xa6c2b6c0890501 0x28615280a08b4b 0x19422d4c1b30b71) (w 0xa1c0bf45ab850e 0xd9e03c836682ff 0x98a157c1c3055d 0xedc0f24263850e))) (q (q (w 0x1e1dd800683cb 0x12aa143c0c109bd 0x13c22d6c4af076e 0x12541cd42e585ca) (w 0xfec11683e50be2 0xd403e43fb86ce 0x13a41db84e480fb 0x15041db8544892b)) (q (w 0x89c1a585da89e3 0x100e0c484028697 0x1b22d8c1e104f9 0x5f4000402b8056) (w 0x149c04484c680db 0x15022d9c5b104fe 0x90407a45b7846a 0xac2ee40f585ae))))) (q (q (q (q (w 0xb4416c81930c96 0x5340da402b85aa 0x82411341b58096 0xb6426c85dc8483) (w 0x16f629985dc8b73 0x18922dfc11b02bd 0xfc2c845c1835a 0x15a42cd85770b2a)) (q (w 0x157c11e85728b8b 0xb0211ec57b0aea 0xb0612882730856 0x10ae29f83010a79) (w 0xbf22afc11b0b51 0xe8c0af43a18742 0x1e429e45cf87fa 0x8dc074847e8ba3))) (q (q (w 0x16340f685628ba7 0x7b618783090ae2 0xc0a184c42f04fd 0x44418d43038772) (w 0xf3612883cc861f 0x158e11c804b0481 0x2741fa80e908cd 0xaa417f45718136)) (q (w 0x106e20d85ca8bab 0xed2129c10104a5 0x4440d745db8a2e 0x6ac1fd4111837a) (w 0x304088814902b6 0x12642c285c109ce 0x14542cb85790a86 0x5d40ab81aa87f7)))) (q (q (q (w 0x3040ca84650712 0x165c0d281ad09ce 0x167c28a85430af2 0xd6c1fd859b076e) (w 0xfec2cd83b70b3e 0x49c224833882eb 0x10140b180f10786 0x11402380dd0172)) (q (w 0x123c2af813501f2 0x14b42c6855b09fa 0xf3c1f6811b02fa 0x145c23b83bf0bb6) (w 0x3e40248138824f 0xd8c2df80c301e2 0x5240a581bb034a 0x145c2c6855b024e))) (q (q (w 0xfb408d817d0a5a 0x6b427340498bb6 0x6ec0d285bf0182 0x15e402484ad02ae) (w 0x1cc21440498a86 0x4dc1d185cf01e3 0x49e1da83ed026a 0x6940c285cf02f1)) (q (w 0x49c0a481bb037a 0x165a093c3b507f2 0x12628a81750092 0x5e209bc0450481) (w 0x53c02441638312 0x6ae14e856c82eb 0x1260ba84890091 0x15aa0bac34f0c31))))))) (q (q (q (q (q (q (w 0x1f406e43398836 0x584127837a80fb 0x117c23083bd081e 0x4ac1ac834d00b6) (w 0x123c0f98031002a 0xed41f681050272 0x1134304847708a2 0xc618080cd0426)) (q (w 0x11dc0ed84210449 0x16e1db82390cc2 0x7bc02d82ed0995 0x133430d863f092e) (w 0x130420484c90552 0x33615384bd0bba 0xcfa02dc1ef00b5 0x10541e38349022e))) (q (q (w 0xdfc1df865d03be 0x11ec23b844f02da 0x12e403c826501ae 0xedc19280490602) (w 0x131425d84b30996 0x12f430d820f051e 0x133406684c70992 0x5d430d40cd8552)) (q (w 0x12f415280cd0c3a 0x33425e855c819b 0x45e066826681af 0x4ae10d81fd0489) (w 0x33425e81d50661 0x170c321831e82c3 0x9120b6c1f703fe 0x584306816d0c5e)))) (q (q (q (w 0x1240b283b507f2 0x12e420480cd097a 0x12dc08b84cd076e 0x35e06b84cb02fa) (w 0xbec06b81fd04c5 0x33606682ff019a 0x35e165822f05e1 0xeec266836b0995)) (q (w 0x3c424841178772 0x102425b804902ca 0x2e404084b902fa 0x188c02680dd01be) (w 0x3c602784c3022e 0x12d424382090991 0x26c25c80df00a2 0x45c25882cd01e2))) (q (q (w 0x148a078c4c10986 0x130a0b0c52b0776 0x2242954117822e 0xeec242416d8996) (w 0x12041c1836b060a 0x7561dd830282eb 0xbb20efc36b0b29 0xf320f9c55d07ba)) (q (w 0xa3c0f980010112 0x7542c085550aba 0x15d40be85290312 0x177421a420f8092) (w 0x83c26480950aba 0x4bc29f81df042e 0x16540ea85810aaa 0xc7c1548024812b))))) (q (q (q (q (w 0x1740bd402586e2 0xf240b283b10a1e 0x3ec1f383eb07aa 0x124012858f0816) (w 0x40c08684a90096 0x14a423281bd02ae 0xbd41c6822d02fa 0x7542c0855506a6)) (q (w 0xbd429f84c9032a 0xbea012c09506a6 0xbd401282b70056 0x7542c0809506a6) (w 0x4bc0ba40258aaa 0xfdc1b480488057 0x12c0448241083e 0x90c158849f0972))) (q (q (w 0x157417e82a1045a 0x14dc0be81f30002 0x7402b405d8a66 0x5f406d80dd0a26) (w 0xf6c03880a2803b 0xe0be801d0006 0xc077815b0759 0x177417c864b0402)) (q (w 0x157402e82d505b2 0x4bc10b84f103e6 0x46c299817d062e 0x94415f401d804a) (w 0xcc02580490002 0x14dc30681f7093e 0xb1c16885dd05f2 0x9ca02ec22d0a66)))) (q (q (q (w 0x12429b82410bca 0x12c00084b90112 0x127c14782a9056e 0x8b402e811505f6) (w 0xc5c299801d071a 0xac012811b02fa 0x14ac1db852e803b 0x7542c0402582fa)) (q (w 0x16a42d382b28057 0x143a038c63100bb 0x17841e485a90d02 0x5940ce840107fe) (w 0x32406e409581f6 0x40e0ac81108147 0x4462a083bb0a71 0x1c208ac04b0b59))) (q (q (w 0xc541c2818506fa 0xd0c19f81c106aa 0x1741f2830b08b6 0x1761c385a90602) (w 0x1c62bf83bb0b21 0x8b402583670a41 0x4a424e814d071a 0x584294852b0a32)) (q (w 0x566081817d0a3a 0xbec15b82a90005 0xc0cb839e82c3 0x177409582f903fe) (w 0xe340d681610756 0xe3128103025e 0x1174086831b0aa5 0x14cc0ca8389012a)))))) (q (q (q (q (q (w 0x5640d2801d0006 0xe31281ef0092 0x4404180470621 0x4e41bb814b030e) (w 0xdf4099850f02f6 0xcd418d839901ee 0x6540b2801d0762 0x52c0c384a28023)) (q (w 0x17418a8343067e 0x12ac00880710602 0x7427d858b0aae 0x11e01583870206) (w 0x129c02e801100e1 0x4bc02383bb0b42 0x460158103003a 0x74038867100b9))) (q (q (w 0x9a015c02b0206 0x197c19a82b9055a 0x11cc00881170056 0xffc2f083bf0792) (w 0x4440b2819d0802 0x7402481ef0006 0x56431281a50206 0x55c08a40038726)) (q (w 0xf241d48185037a 0x2e404081a307fe 0x7402280dd01be 0x9402484f102ca) (w 0x6f2008c1030006 0x3ec0a483d1061e 0x178409c813501ee 0x9400e83b10802)))) (q (q (q (w 0x44081800303de 0x68c06083568023 0x59400e84950022 0xc012804909e2) (w 0xc2c3826b0206 0x18cc05140038206 0x73c15485aa8023 0x53c016401d8392)) (q (w 0x4240de83b10006 0xe1d88003005a 0x8e40da40258896 0xae0748622804f) (w 0x1582023c00308dd 0x1a14113405d8006 0x59409884be80e3 0x25600181b309b6))) (q (q (w 0x37406f80b90102 0xc17940a3808a 0x44600183908207 0xd7208ac00306bd) (w 0xc17841178006 0x4c60018360825f 0x10a2099c0030839 0xc03141358006)) (q (w 0x4e6001838e80c7 0x9920a5c0030769 0xc22641598006 0x5d6001847682c3) (w 0x6fa0c3c00308d9 0xc0f541a38006 0x6d6001847e8367 0xa7a0dfc0030919))))) (q (q (q (q (w 0xc2e541c18006 0x75600182848393 0xd8a0efc00307f9 0xc24741eb8006) (w 0x57e001815e83ff 0xe9a100c0030921 0xc1f7420f8006 0x85e00183e28427)) (q (w 0x136a0e5c0030395 0xc18342278006 0x90e0018508845f 0x632127c0030a3d) (w 0xc2df418d8006 0x34600180d084c7 0x174a093c003024d 0xc19c42658006))) (q (q (w 0xc60018030850b 0x138a001c00301ad 0xa2c03640d783d2 0xc6c08681b6853f) (w 0x7bc017848b034a 0x1e40a583cf0aea 0x14dc024852102ca 0x53c01d41b781ee)) (q (w 0x61407b81b7005a 0x14840b2813502f6 0x1e4024814b07f2 0x2040be82a78a6e) (w 0xdec0ae82a6855b 0xa2c036827704f6 0x79432e828f03b6 0x7bc18785730602)))) (q (q (q (w 0x5d422885770aea 0x1242bd81610c12 0x614156853700f2 0x416192810482bb) (w 0x143c13bc17d0a41 0xfe40c2815d01ee 0x14dc03c80490296 0xac6334824e82bb)) (q (w 0x59415880fd0059 0x4142b9817d0a42 0x11442bb857501ee 0x1e4024857b02ea) (w 0xb207ec2ad0a6e 0xc6c08682b10076 0x15d40f781050ae6 0x15ec0ba84510aee))) (q (q (w 0x604290816500f2 0x1240ae82ad01fa 0x76c14f41058a6e 0x19741bd828f04f2) (w 0x9e6024830103ca 0x43408381b70901 0x5cc13c85730636 0x14841538165020a)) (q (w 0xab40ae80fd0302 0x5d40b084510c12 0x15d402481ef0af6 0x3f629b80790aee) (w 0xea082c0810561 0x1e401680f70292 0xa14252415d8a6e 0x2e412b80e100a2)))))))) (q (q (q (q (q (q (q (w 0x1e401681db0102 0xcb2070c5770a6e 0x97c0b780690576 0xcec08e837706f6) (w 0x45c07082270402 0xc84191810502ba 0x5dc07b80170636 0x13cc2a581ef0a1e)) (q (w 0x3f41c385770aea 0xf2c0a583f902ca 0x1240b0860902ea 0x189a00bc53700f2) (w 0x95c127406983de 0x5cc03484810c16 0x52c1f681650aea 0x1a629b80790092))) (q (q (w 0x1a40bd80f70ca9 0x59407e81ef002e 0x1e4024814b07f2 0x43408340178a6e) (w 0xc8c159802d00d3 0x114407e85750732 0x15cc2b2837d02ea 0x5843048165002e)) (q (w 0x386024853700f2 0x143c24581090059 0xfe400b80e1030a 0x1e402481710296) (w 0x146200bc2770a6e 0x38629f853d0566 0x14e207ec04f0821 0x93a082c541000e)))) (q (q (q (w 0xe6c294410782ca 0xb1c05c80470876 0x85a086c3290a42 0x173425b41178182) (w 0xf74291813301ca 0xa3c163851d021a 0x436269832904ea 0x6420aec2cd0a41)) (q (w 0x14a400b80a500b6 0xa8417e852b045a 0x14bc1528329051e 0x127428c82a90366) (w 0x147430d810d0c7e 0xa3c0ae8132814b 0x29429180e50652 0x854295410d89a6))) (q (q (w 0x39c24e8193046a 0x10fc0ae8103025e 0x148c08684b70366 0x134c1478519014a) (w 0x14640608198814b 0x134c29080470876 0x29605280010652 0x14a4290805b04b1)) (q (w 0xadc29782ab0002 0x18a424e80930a56 0x11c21183a1045a 0x29428e82b50652) (w 0x76410f864480b7 0xd402f80408127 0xb1201ac0d301b2 0x21401a80b90d06))))) (q (q (q (q (w 0x9f413f80190102 0x11c128842f0876 0x974152826d0002 0xa3c276852503ae) (w 0x16c29084b70652 0x56200cc0a505fa 0x401ac27307ee 0x149a020c081013a)) (q (w 0x40d1805d0432 0x84016814d000a 0x8b406f8055003e 0xa842958547093a) (w 0xe5402082fd0032 0x294194851d0a42 0xbf400c8093051e 0x16c052851d0c6e))) (q (q (w 0x51200cc0a505b2 0x7dc145401f82a2 0x8604b851d0526 0x9c4058810f0165) (w 0xa4c04b802103b2 0x148a010c21b0a3a 0xd042ee84d301ca 0x6b418e40418a3a)) (q (w 0x39424e84d300ab 0x294024405b81d2 0x38c24e80ff00bb 0x16c29182d909a6) (w 0x122020c4b70082 0x146429080c1042e 0x16e00082c70652 0x39c29182d503a5)))) (q (q (q (w 0x16c20b849d0042 0x102010c0410a3a 0x8601084d3049a 0x394291805d0ab1) (w 0x105c25b851d09a6 0x17417d404180aa 0x170426980e70a46 0x860108041093a)) (q (w 0x147416980190091 0x10b411685068033 0x148419480470846 0xb8401183948083) (w 0x12c27f80df01ba 0x6424e8041008a 0x8e2ff81308033 0x10629c80bd03a9))) (q (q (w 0x4d2025c2870add 0x102426082170872 0x840c284b902ca 0x14da02ac17d03d2) (w 0x16e09a803502ca 0xc642da83b30a71 0x14e202ec17d00f2 0x1a5c02d83a90536)) (q (w 0x22402e814b07f2 0x1540be81ad0042 0x15616382d90036 0x7e202ec0ab0069) (w 0x175c0b281350102 0x96c16e8605009e 0x1d40c282db088a 0x15c42a8405f83d2)))))) (q (q (q (q (q (w 0x21624980df00eb 0x2140fc848300e9 0x111412d82dd05b2 0x5f4010805f05b6) (w 0x31c03e405f80aa 0x6b402a844500be 0x17e04d845280ab 0xbdc02885130085)) (q (w 0x85c21c80348087 0x186c021801b0632 0x15643068203051e 0x5f402a82c70bba) (w 0xb0203ac2d505a2 0x304044823f0156 0x2840c481348127 0xc642f580330102))) (q (q (w 0x3242f94033838e 0xce006800b0066 0xb1c00d80930b79 0x16f2055c17d0042) (w 0xb440be803302ca 0x12f405581cf05aa 0x15403a81cf09b2 0x16a019c17d0042)) (q (w 0x6c0c483190112 0xa3c30d857b0086 0x156430681290406 0xcc2a684c10bba) (w 0xb440be802100aa 0x38c260403385aa 0x127a021c4a509ba 0x5f4010801b0126)))) (q (q (q (w 0x7f40e9405b81c6 0x12842ee805b00eb 0x10c16a82c701c6 0xb5403a405b80aa) (w 0x16c2dc805509b2 0x22402e813480eb 0x6c26a807902ca 0x5f4010805b00ea)) (q (w 0x16e02a80330086 0x12c400d81170971 0x10c02d8409019a 0xce02a82c70066) (w 0x83a021c1850269 0x49c0d280a701de 0x11402884d103be 0x37c03c81650172))) (q (q (w 0x138404d84d501b6 0x6f202dc0e509ae 0xdc0ab8061021e 0x110402ec04d01ba) (w 0x5f4010804f00b6 0x55c329405b81ca 0x9cc21883f90752 0x6c1eb808909aa)) (q (w 0xb1c07284dd00b6 0x154019817d0042 0x55c02181bc80b7 0x14e4021c07902ca) (w 0x5f4010801b0112 0x342030c03300b6 0x36c05c853900f2 0x49a03ac56f00be))))) (q (q (q (q (w 0x5f401084d1012a 0x24e03c854f0afa 0x20404981530285 0x37c05c803d0a72) (w 0x18403a804d01ba 0x15401982c700b6 0x13042048116807b 0x12c4078801b0972)) (q (w 0x15401982c7007a 0x130c07184de807b 0xcc01e832b094e 0x39c24f403380aa) (w 0x8dc0da403d89aa 0x16e239815880ab 0x18629c83d30209 0x11a03ac0450b8d))) (q (q (w 0xfb40cf40938506 0xb4253811b0296 0x16040a4815502b6 0x19f204ac53900f2) (w 0x2ec0f583bd034e 0x3e40838165017e 0x15f42a784f50092 0x1e4016817d0a46)) (q (w 0x2ae0448162814f 0x2c60d280b904c5 0x59428785af03d5 0xb42c080a70092) (w 0x148c03c81590792 0x140c26f40a782fa 0x25429c8109014e 0xd2a04ac095037a)))) (q (q (q (w 0x108c02280510a02 0x14e403c8581008e 0x3dc2878048814f 0x1e40ac83c908d6) (w 0x2ce0be85230a72 0x2cc053c0a70b05 0x25405340b3812a 0x29e10580b301ba)) (q (w 0x814110808d0501 0xbbc11982130586 0x236023843b085e 0x17b2038c0710451) (w 0x1e402d81c3038a 0x146a02dc0490a62 0x78a02dc05b02fa 0x90c09a803506fa))) (q (q (w 0x2ee31f861a8167 0x4cc0da82cd05cd 0x5f42828318817f 0x5f4337831881a3) (w 0x5f40a7831881a7 0x174207cc38901b3 0x624044826f0c92 0x151420684b90866)) (q (w 0xc6400080d901f2 0x34c28c80d10a82 0x14e203cc17d00f2 0xe7427b40d187a6) (w 0x11a069c0ed01e6 0x1e40a540d980f2 0x3ce03c806281db 0x18f207cc0790369))))))) (q (q (q (q (q (q (w 0x1e409a40ff80b6 0x160c1e282648213 0x108c038410d8996 0x19dc038c079008e) (w 0xbf4155822d0ad2 0x16ec167858305f6 0x162c27d8065058e 0x31427280910aee)) (q (w 0xe6c2ca410f8bd2 0x2e42bb80470876 0x43e03c810f0bd2 0x40e2dd83a50205) (w 0xd3209ac583078a 0x23c231815f025a 0x165418284130186 0xc12481dd01fe))) (q (q (w 0x160c1e2819b0b4a 0x10fc265858b09f6 0xefc023842f00c6 0x1e402d856902ea) (w 0x76c33983648007 0x6240d581110156 0xc07a859d053a 0x19400685f3005a)) (q (w 0x18c23e80c50996 0x11c217814b07f2 0x43c22285690aee 0x1e4086400380f2) (w 0x4741ef811e811f 0x165411880ff0bce 0x940ee824900e2 0x13ec139828104fe)))) (q (q (q (w 0xefc023842f0b16 0x1e402d857702ea 0x1c411682d68187 0x30c14e82950b3a) (w 0x12ac04780dd008a 0x11142b4816d0006 0x162c27d8065001a 0x3142bb810f0996)) (q (w 0x6c4295400382e2 0x10dc16f40038006 0x15dc2c181350206 0x8b40d0408f89ca) (w 0xa3430d81db0452 0x4403b80450512 0x26c023842301b6 0x1e40018009001a))) (q (q (w 0xbfc1168070818b 0x12ac061828f052a 0x114093802d00a2 0x3142b4816d0022) (w 0x162c27d80650012 0x1394060810f0996 0x5f429585770006 0x2fa008c05b00f2)) (q (w 0xb603c8583078a 0x11c21f843b011d 0xb404d807900c6 0x13940088583074a) (w 0xe2a0810f0006 0x4603c80fb0155 0x5e2016c1a103a5 0x1e40bd404780f2))))) (q (q (q (q (w 0x19603c813280c7 0xb8a038c0790271 0x1e40ac408f80f2 0x2fe03c81608157) (w 0x732060c079030d 0x16c20940c380b6 0x3d602d85e6818b 0xef207fc05b0829)) (q (w 0x16c06a410380b6 0x43603c81a281ab 0x702087c079037d 0x1e40ff411180f2) (w 0x47e03c81e4823b 0x92003c079000d 0x16c148402580f2 0x4b603c822e824f))) (q (q (w 0x992099c0790319 0x1e4018413580f2 0x1e402a403180b6 0x16e03c806080ab) (w 0xd2030c0790125 0x1e4082403580f2 0x41603c81168127 0x10208bc0790c15)) (q (w 0x1e4046404180f2 0x1e603c80b2811b 0x49a004c00900f9 0x22c13d80d500f6) (w 0x79c062845680fb 0x22e0988115068e 0x42406c83730611 0x2ce0c480890266)))) (q (q (q (w 0xf02015c02b08cd 0x69409d40c58206 0x59405c819d01ba 0x14aa08ac113044e) (w 0x69410041278a6a 0x49408c80c48263 0x2e42408201044e 0x20c06f80db00a2)) (q (w 0x13541d48081010e 0x3b403883f90702 0x133c27084e90312 0x1242e0832b0306) (w 0x1c60be802101ca 0x422062c50b0901 0x1ce0b2820100e6 0x1152038c39300e1))) (q (q (w 0xb842b84109849e 0x6b4004412581be 0x1114002802b0072 0xae038832b024a) (w 0x170417580f10655 0x334261402b8056 0x33622280fc80e3 0x6b406d800900bd)) (q (w 0x154400280848013 0xac0668445018e 0x129a002c02b0012 0x1426f80e300ba) (w 0x1602004c02b00e2 0x1442408049020e 0x12c004805f01be 0x137c07184a70a72)))))) (q (q (q (q (w 0x1c40be8021000a 0xf7405d40058056 0x32400680098ab2 0x21c0418102801b) (w 0x12411380730232 0x1764075840707b2 0x2e400680cb088a 0xac038817d0042)) (q (w 0x360278059000a 0x175c04080430091 0x3406d809b009e 0x22006c17d0042) (w 0x36002800d0016 0x10e24f80e309a9 0x138a025c189023d 0x694024816503d6))) (q (q (w 0x10c0be80210c4a 0x1660158071001a 0x1240b281eb0951 0x1640718625034a) (w 0x34021817d0042 0x1362006c02b00e2 0x3202cc4a101c6 0x38c257400d8b82)) (q (w 0x2842a4405d89d2 0x16202fc1d104ea 0x54c03340598b82 0x164033c00b0246) (w 0x34240802b00e2 0x111424d800e80b3 0xcc024400f80a6 0xb2019c00505f6)))) (q (q (w 0xeba029c00500b2 0x4cc1be80490262 0x12404083a88107 0x3b405c83f901b6) (w 0x20e0c4828f0106 0x1740298293043a 0x10c01982a90c36 0x1c40be8021001e)) (w 0x3424080050056 0x1402c800900b2 0xb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362787926),(1,16107331696),(2,14429650977),(3,62128917250080),(4,123709488119953),(8,93696215596118192817561625),(11,1966170),(12,123707273224246),(13,14362001441),(14,1121522766153703619),(15,11745411217),(16,12214255649),(17,111230362855973273595412528),(18,56630755123222),(19,4169428079252425007121),(20,101165539991687),(22,123709488234690),(23,11585037196439035723823),(24,19109863487005265641663488428377161762),(26,517963990832963606),(29,11812593830),(30,702640713217032225),(31,111829881547431942942285874),(32,1008892083807141920),(35,1396146674501730326),(36,114),(37,4464621029226359218201),(39,14429593735),(42,53332219789329),(45,8855446079355060961312),(47,123709488128120),(48,47834259308566),(49,1396146124410372118),(50,53332488683552),(51,13087662225),(52,1908911),(53,916177787583101432530488442964),(54,1753174),(56,118207701319704),(57,517946396431826966),(58,14429659151),(60,616528899539132577154924429334),(61,183624683593798),(62,55497297305169081291358455222612803607),(63,127008090284167),(65,71334740902003197063127065),(69,61146921975065359761782829085018882096),(70,16617317566374689351397733644493922330),(71,62128917282904),(73,1080987061777285152),(74,16175071328),(76,118761685377159),(79,11437814574651831443511),(81,517946396431998991),(82,977381185167450166),(83,15033819232),(84,1433753),(85,420),(86,8892019777293851410572),(87,828759648484114580),(88,851265548905308207),(89,4464630028179209642009),(90,1080963972637270070),(91,1261583),(94,123155772055610),(95,416),(96,58830046847058),(97,1805998431794724936),(98,12349218862),(103,16711950489),(104,1008923974476439610),(105,196828017123363),(106,123624987840963526472687634),(107,12348899356),(108,428),(112,108207347177501578609770543),(118,432),(119,16174776465),(121,413),(122,1747451636638908488),(124,53332220182560),(127,1837523629186318408),(130,4243165518152532975645),(131,4243233054552609906714),(132,44130884320813097729515546),(133,123708078497937),(134,517970588104065111),(135,517972787932479526),(136,63779392733266),(138,11585343502240350429239),(139,11142315338119445266446),(142,26391433527334),(144,1425579),(147,1080963973845483571),(148,136904298741905),(149,1080985421033906320),(150,481941791085092944),(151,1585320401323098192),(152,851243555451494426),(154,53332219731985),(155,1504280897804525648),(158,1040455773099180166),(159,12416573582),(160,1035946121862725766),(179,972895727415115923),(180,112443752355270242096283730),(181,1974425),(190,183),(191,1049465171511795922),(197,12765583798203610259485),(199,12765664871794137030682),(212,131956428898385),(215,1974504),(228,1657386792259026961),(229,11142869348493644128270),(244,1507485),(246,24832032869),(247,227),(249,132506252402882),(250,79170944720912),(253,1008923974476578905),(254,14430118089),(264,1630361895557636173),(268,127006881923177),(274,1504261105521393734),(276,183623811121166),(277,183623408467982),(285,16711549081),(286,108208011476515440831635546),(288,1504261105521393678),(294,1286297),(297,127005338452103),(307,2040024),(308,13355960682153648021546),(309,16644841629),(343,2332724718724998253256490438705158),(350,118761684885575),(354,12765664862997775466522),(356,10268844167),(370,1504328733740892174),(372,1504258906229702670),(379,11745280145),(407,136905372786883),(411,16712081624),(424,1117015867252219962),(437,2040049),(438,1116976276981882938),(442,15503581354),(444,12765561280205473407005),(453,1585329197751697440),(454,136904298856642),(457,2039953),(458,819741454247182390),(468,11437499272096421175318),(487,3547451),(489,963853889651286074),(496,11745312907),(500,12618090917005437362198),(502,3547439),(504,85772310036623),(505,34156102444244243623182365),(506,118207634554904),(508,3547447),(513,36574175471427282517884953),(518,1441945),(523,1253521),(524,118761685926041),(529,3514703),(530,3187027),(531,1035908187906162790),(533,126451555524666),(534,12323244746403310125070),(535,3514711),(537,1117010365533331514),(541,3514715),(542,1080944184179867760),(545,3514721),(547,1116972981198831736),(551,3449191),(554,80273610948714),(556,12618608837559453409302),(557,3416427),(565,96218408771726),(568,12765628834750780629021),(569,3449203),(572,12322934004627232448526),(576,1425454),(580,1441967),(589,14429839495),(629,11812593834),(631,1035951067315855456),(642,1974447),(646,15101264029),(647,11437499272096421175334),(648,1035886192102858791),(684,123709555228817),(686,132506252411074),(689,12322934006825852723217),(693,1504264402646474766),(721,8486511180284925698087),(725,1035946675981140168),(728,1540287703315832914),(729,103371643899063401802555474),(731,131947905556538),(732,123709890822172),(736,157),(738,13651671604913836523570),(739,14429659278),(740,14429667481),(746,136904298914000),(747,80273610948666),(748,86322065752122),(750,123709890822338),(760,3416411),(763,1657386792527921249),(772,3416435),(776,13208332681418425950255),(783,16712106200),(787,136904701657263),(795,15101296841),(806,13355929156955920621615),(807,1507473),(819,12322934004627232448586),(822,1228939),(835,1666466560019808338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2260485,get4 s2260485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2260485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2ba006c443025d 0x3e037840d0326 0x15c0c981e90051 0xa62e485c70072) (w 0xae00280a9000a 0x175c02481650211 0xbdc0278481001e 0x25c0be80210056)) (q (w 0x172405c85c70072 0x5240e54005800a 0xce001843c8057 0x10e2b581f50455) (w 0x1652027c0b90261 0xd40244053811e 0x5f429480890aea 0xbac00281fb0036))) (q (q (w 0x132202bc4170992 0x15c25480e9049a 0x15d4166805280af 0xdc056805709c6) (w 0x12a402680dd01be 0x138c07284c901ce 0x234006403780ae 0x24406d80b901b2)) (q (w 0x13e4164803708aa 0x5f4294801b0b12 0x13242ba82cd000a 0x138c07384a901ca) (w 0xe4c2cc400d80ae 0x39c254800d0532 0x1400d805709c6 0x105c2548055001b)))) (q (q (q (w 0x8ec0a48022806f 0x1dc22a4023832e 0x10642e480990072 0x166414c85670b8e) (w 0xde01b828f04ce 0xe2c14783370b29 0x3cc21f800d00ca 0xe416680d68073)) (q (w 0x138a01cc575032a 0xb34032404d8b82 0x1664151800d0aea 0xdc264804d0072) (w 0x4c00a810e801b 0x5600385908027 0x2fc30481270b89 0x35419380fe806f))) (q (q (w 0xc4c12a824b040e 0x16c422c8667046a 0x10bc21180d303c2 0xc04055844f01b2) (w 0x1361a880928073 0x4b2029c2af00c1 0x16742c98599046a 0x1140a340558af6)) (q (w 0x16615e822480af 0x176185830d0bed 0x1a1a030c17f072d 0x1962d5861f048e) (w 0x912037c0b30971 0x160203bc2fd0c6e 0xfa429b400d801a 0x9c24f40858a7a))))) (q (q (q (q (w 0x12c2a240278a7a 0x12e29e85410972 0x69406d809f0371 0x594083802f0172) (w 0xc60188610805f 0x36a043c16701b5 0x61404081b9009e 0x13e0b2850f00c6)) (q (w 0x52406e80b10375 0xfb408b811d008a 0x24a031c11b01da 0x1d4120408d86da) (w 0x1d629b85b7011a 0x109c223840307e9 0x26c043408d8282 0x126c003828f011a))) (q (q (w 0x1ca019c49b0066 0x19b41f080810172 0xbc2408033010f 0xfe406c842300ea) (w 0xce00680ed079e 0x15414c80390029 0xcc036803703da 0x2ac239800d02fa)) (q (w 0xce0178480802b 0xe1c030824702d1 0x44402c806a8073 0x109423a803906fa) (w 0x1940f880f50186 0xe2c14782610422 0x150421580930b6e 0x36422184230a76)))) (q (q (q (w 0x2fc22d80ab08e6 0xa3c133403984ea 0x21c21e4055800e 0x120424d80550006) (w 0xf3c1fc8039005e 0xe006801501da 0x1ec106801300a5 0x11e41c5829700fa)) (q (w 0x24c2db81e10cce 0x108c29d853d0a82 0x113c06980d90886 0xba404540138156) (w 0x6f406e8149008a 0xea403981850172 0xe2c130829700fa 0x108c003823500ba))) (q (q (w 0x3b41fc80d90886 0x4c01b80f308d2 0xe1c001806d01a6 0x113c006817d002a) (w 0xc432640038156 0x13bc24085a30236 0x14e427a80a70afe 0x113c006817d0afa)) (q (w 0xc05f845b0156 0x1e03a804c8007 0x120407b80690635 0xfe40f7802f009e) (w 0xc00380ed079e 0x1e00680d90846 0x10412085d9016d 0x364211807f0a6e)))))) (q (q (q (q (q (w 0x4c011805a8027 0x150404985b7051e 0x4e0798469001a 0x8a4022846b01b9) (w 0xc8400f81db0352 0xbc027848101ee 0x36421181ef001a 0x4c07683cf07f2)) (q (w 0xca001c003000e 0xf3c0018539014e 0xe00680ed07f2 0x13aa003c5050901) (w 0x3bc014401382aa 0x3e4020836d035a 0xac1b74015812a 0xc8c00a822d0446))) (q (q (w 0x4c24080e10c22 0x9a419e8113068a 0x340be85370412 0x2ac22780ed07da) (w 0x10ac29e80bf08b6 0xd440868536802b 0x5629e801500da 0x120407b81550075)) (q (w 0x3400a802f009e 0xdac07683cf07f2 0x5419981ae802b 0x18a001c0490006) (w 0x7e240801581f6 0x8e2e483f10b8d 0xe54162809d00d9 0x11406e80df0172)))) (q (q (q (w 0xfcc104842d09a6 0x364211843b0a42 0x2d4295800d0a32 0x4d2014c17d0a46) (w 0x3bc25b849d0546 0x134c0f481ad0326 0x10ec29082090316 0xa41b5852f01b2)) (q (w 0xc00685230a32 0x3a001c04902fa 0x3e01185c9012e 0x14cc2a0810b004d) (w 0xbc288804e8047 0xa607683cf07f2 0xa40114027804e 0x3c03680a90902))) (q (q (w 0x7f42ee402384d6 0x4dc2cc402b805a 0x45404180f7028e 0x8740258017009e) (w 0x108c17d8077051e 0x3b41e783f901b2 0x24175802300e2 0x5e015802d045a)) (q (w 0x14f42a2832501c1 0x113c0be80290a82 0xde42dc402b8156 0x19c03b8209058e) (w 0x744299854d0aaa 0x304271402d839e 0xbec28682c7020a 0x9442d9828f0866))))) (q (q (q (q (w 0x5c0368037047a 0x8c0158481005a 0x113c06c843b085e 0x5e024817d0156) (w 0x4ac17d40238006 0x175415480090063 0x224042401d803a 0x15c17240338972)) (q (w 0xcc027811501ee 0x1b401b80270902 0xe34067801d045a 0x10bc211817d0252) (w 0x3b41e783f901b2 0xfc036401d8092 0x153402f855502ca 0x12400e85330aa6))) (q (q (w 0x8c1c380ab08e6 0x6242a240238006 0x1752013c04f008e 0x12e2018c2a90062) (w 0x96012816b0112 0x5ac2cc80110991 0x3b41fc8025002a 0x122008c5050902)) (q (w 0x1204008853d0052 0x7cc147806d0a0a 0x9601180030aba 0x48c009801f0aa9) (w 0x9400585330aa6 0x7e011836b0046 0x1b4219806f0a89 0x9608a81208047)))) (q (q (q (w 0x1202014c1010901 0x1442404033829e 0xe609f8480806f 0x120201dc6270901) (w 0x1224240403f84a6 0x11e23584808083 0x1202025c3750901 0xb424040138026)) (q (w 0x2e0058122805b 0x1e200dc0050035 0xe4062404d84a2 0x5ac0114037806e) (w 0xfe4017802b0073 0xae02480ed079e 0x63a019c0330081 0xd404080db0172))) (q (q (w 0xd4401ac01b0a6e 0xfe41e785f1005e 0x3400280ed017e 0x10602480030066) (w 0xbc01a819701a1 0x34002804903d2 0x17c407683cf07f2 0xc0198041017e)) (q (w 0x23c0cb83d2806b 0x150401e80bd0c9e 0x1041b580050a72 0x12201ac0350006) (w 0xfe41e78035005e 0x36019800d01da 0x5f400680210005 0x3605984c88007))))))) (q (q (q (q (w 0x163a00bc0170005 0xa3c00880070056 0x1400180170aba 0xb2002c01f0036) (w 0x15542a980150026 0x10ec002800b0a66 0x12e2002c00301b2 0x9c2ec8001001e)) (q (w 0x20407b8029058a 0x37406f80470172 0x127c11c8241008a 0x36421d8423006e) (w 0x140be80ed07f2 0x3e29f85370412 0x127c08580090045 0x364211800f0ac6))) (q (q (w 0x12429b853f0006 0x12c002400f8a82 0x7240ed82188023 0x5e2548043029a) (w 0xa3c26480b30001 0x5c2ac810b0012 0xbc2cc85950aea 0x9407b80110146)) (q (w 0x108c0798469009e 0x3b41e783f901b2 0x3c001800502fa 0xe402440058092) (w 0x26002800303e6 0xbc2cc816b0019 0x1574000828f0012 0x14003804903e6)))) (q (q (q (w 0x5f407683cf07f2 0xbc00840058006 0x2c29985550092 0x3b41e783f9000a) (w 0x14dc2b1803a800b 0x7bc29f8541093e 0x4a400e80d90846 0x132003c003000a)) (q (w 0x262ba84c90112 0x24017803f0279 0x594027802501ee 0x41fc83cf000e) (w 0x1240f7803101da 0x5f4094801d019e 0xba000c0050006 0x1e07683f9079e))) (q (q (w 0x6002836b0001 0x14cc02480070059 0x406c843b0aaa 0x5400940078006) (w 0x1554003832f0aa6 0x14000800b0a66 0xb1c23885208003 0x6426980a505f6)) (q (w 0x10ec024817d0a52 0x40be851901b2 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h55 h59 h61 h79 h80 h84 h95 h96 h123 h125 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2260485 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1839 98),Z3594,(R (R u1 Z18 1) u2 2)⟩,⟨Z512,(R Z2195 u59 59),Z3861,Z512⟩,⟨Z962,Z2499,(R Z4018 u93 93),Z962⟩,⟨(R (R Z1392 u95 95) u123 123),Z2969,(R Z4136 u117 117),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z127 65),(R u39 Z1959 39),Z3684,(R u65 Z127 65)⟩,⟨Z558,Z2240,Z3905,Z558⟩,⟨(R (R (R Z1070 u81 81) u86 86) u93 93),(R (R Z2646 u119 119) u123 123),(R Z4040 u109 109),(R (R (R Z1070 u81 81) u86 86) u93 93)⟩,⟨(R Z1471 u61 61),(R u126 (R u125 Z3208 125) 126),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2055,Z3760,(R (R Z296 u66 66) u86 86)⟩,⟨Z628,(R Z2299 u61 61),(R Z3930 u109 109),Z628⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R Z4061 u93 93),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3323,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R Z400 u80 80),(R u34 Z2128 34),Z3813,(R Z400 u80 80)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u63 Z2388 63),Z3953,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1245,(R Z2884 u55 55),Z4115,Z1245⟩,⟨(R u39 Z1763 39),Z3496,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u39 Z1866 39),Z3620,(R u65 Z28 65)⟩,⟨Z522,(R (R Z2219 u111 111) u123 123),Z3880,Z522⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u34 (R u18 Z2551 18) 34),(R Z4024 u109 109),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1404,Z3085,(R Z4143 u117 117),Z1404⟩⟩,⟨⟨(R u84 Z175 84),(R (R u39 Z1983 39) u55 55),Z3716,(R u84 Z175 84)⟩,⟨Z573,Z2255,(R Z3913 u117 117),Z573⟩,⟨(R u18 Z1087 18),(R Z2670 u20 20),(R Z4045 u117 117),(R u18 Z1087 18)⟩,⟨Z1508,(R u126 (R u125 Z3212 125) 126),Z1508,Z1508⟩⟩,⟨⟨Z306,Z2065,Z3773,Z306⟩,⟨(R (R Z669 u93 93) u109 109),Z2330,(R Z3935 u117 117),(R (R Z669 u93 93) u109 109)⟩,⟨Z1182,Z2757,Z4082,Z1182⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3333,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2154 98),Z3826,(R u1 Z421 1)⟩,⟨Z795,(R u63 (R u39 Z2399 39) 63),Z3959,Z795⟩,⟨(R u18 Z1297 18),(R (R Z2907 u119 119) u128 128),Z4120,(R u18 Z1297 18)⟩,⟨Z1780,Z3540,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1910 34),Z3637,(R u1 Z99 1)⟩,⟨(R u79 Z539 79),Z2224,Z3884,(R u79 Z539 79)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2597,(R Z4029 u117 117),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u96 Z1427 96),(R Z3096 u59 59),Z4154,(R u96 Z1427 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u39 Z2015 39),Z3724,(R u1 Z207 1)⟩,⟨(R Z613 u80 80),Z2262,Z3918,(R Z613 u80 80)⟩,⟨Z1141,Z2679,(R Z4051 u93 93),Z1141⟩,⟨(R u63 Z1568 63),(R u63 Z3236 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z334 79),Z2076,Z3789,(R u79 Z334 79)⟩,⟨(R Z718 u80 80),(R u126 Z2367 126),Z3943,(R Z718 u80 80)⟩,⟨(R u84 Z1214 84),(R (R (R Z2802 u86 86) u114 114) u117 117),Z4086,(R u84 Z1214 84)⟩,⟨(R u98 Z1731 98),Z3341,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2161 98),Z3835,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2456,Z3995,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1341,Z2920,(R Z4125 u109 109),Z1341⟩,⟨Z1799,Z3574,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1922 34),Z3651,(R u1 Z103 1)⟩,⟨(R u79 Z550 79),Z2229,Z3896,(R u79 Z550 79)⟩,⟨Z1037,(R (R Z2641 u119 119) u123 123),(R Z4034 u93 93),Z1037⟩,⟨Z1453,(R (R Z3119 u123 123) u128 128),(R Z4160 u117 117),Z1453⟩⟩,⟨⟨(R u65 Z231 65),(R u39 Z2021 39),Z3738,(R u65 Z231 65)⟩,⟨Z618,Z2269,(R Z3924 u93 93),Z618⟩,⟨(R Z1155 u55 55),(R u84 Z2693 84),(R Z4056 u93 93),(R Z1155 u55 55)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z3270 63),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z353,Z2086,Z3800,Z353⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u126 Z2371 126),Z3948,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2872,Z4096,(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3469,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨(R u65 Z452 65),Z2174,Z3849,(R u65 Z452 65)⟩,⟨Z934,Z2472,(R Z4007 u117 117),Z934⟩,⟨(R Z1366 u59 59),(R (R Z2935 u59 59) u61 61),(R (R Z4130 u109 109) u121 121),(R Z1366 u59 59)⟩,⟨(R u98 Z1827 98),Z3579,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1840 98),Z3596,(R u65 Z24 65)⟩,⟨Z515,(R Z2196 u59 59),Z3866,Z515⟩,⟨(R u84 (R u82 Z997 82) 84),Z2511,Z4020,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2991 u62 62),Z4137,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),(R u39 Z1965 39),Z3686,(R u65 Z128 65)⟩,⟨Z562,Z2242,Z3907,Z562⟩,⟨(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117),Z2647,Z4041,(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117)⟩,⟨(R Z1473 u61 61),(R u126 (R u125 Z3209 125) 126),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z2057,Z3762,(R (R Z298 u66 66) u86 86)⟩,⟨Z638,(R Z2300 u61 61),Z3931,Z638⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R (R Z4062 u93 93) u121 121),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3325,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z2145 98),Z3816,(R Z401 u80 80)⟩,⟨Z788,(R u63 (R u39 Z2390 39) 63),(R Z3956 u117 117),Z788⟩,⟨Z1247,Z2901,Z4116,Z1247⟩,⟨(R u39 Z1764 39),Z3521,(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u39 Z1867 39),Z3632,(R u65 Z30 65)⟩,⟨Z528,(R (R Z2221 u111 111) u123 123),Z3881,Z528⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u34 (R u18 Z2557 18) 34),Z4025,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1420 u20 20) u32 32),Z3086,Z4145,(R (R Z1420 u20 20) u32 32)⟩⟩,⟨⟨(R u84 Z187 84),(R (R u39 Z1984 39) u55 55),Z3718,(R u84 Z187 84)⟩,⟨Z584,Z2256,Z3914,Z584⟩,⟨(R u18 Z1089 18),(R Z2671 u20 20),Z4046,(R u18 Z1089 18)⟩,⟨(R (R Z1526 u32 32) u62 62),(R u126 Z3222 126),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩⟩,⟨⟨(R u39 Z310 39),Z2067,Z3774,(R u39 Z310 39)⟩,⟨Z671,Z2331,Z3936,Z671⟩,⟨Z1185,(R Z2778 u62 62),(R Z4083 u109 109),Z1185⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3335,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2157 98),Z3829,(R u1 Z426 1)⟩,⟨(R (R Z801 u15 15) u32 32),Z2435,Z3981,(R (R Z801 u15 15) u32 32)⟩,⟨(R u18 Z1299 18),(R (R Z2909 u119 119) u128 128),(R Z4121 u121 121),(R u18 Z1299 18)⟩,⟨Z1792,Z3542,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1911 34),Z3639,(R u1 Z100 1)⟩,⟨(R u79 Z543 79),Z2226,Z3885,(R u79 Z543 79)⟩,⟨Z1023,(R (R Z2615 u55 55) u59 59),Z4030,Z1023⟩,⟨(R u96 (R u84 Z1437 84) 96),Z3113,Z4156,(R u96 (R u84 Z1437 84) 96)⟩⟩,⟨⟨(R u1 Z211 1),(R u39 Z2016 39),Z3733,(R u1 Z211 1)⟩,⟨(R Z614 u80 80),Z2266,Z3920,(R Z614 u80 80)⟩,⟨(R Z1151 u55 55),(R u84 Z2680 84),(R Z4052 u93 93),(R Z1151 u55 55)⟩,⟨(R u63 Z1571 63),(R u63 Z3246 63),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z340 79),Z2077,Z3794,(R u79 Z340 79)⟩,⟨(R Z719 u80 80),Z2368,Z3944,(R Z719 u80 80)⟩,⟨(R u96 Z1216 96),Z2859,Z4092,(R u96 Z1216 96)⟩,⟨(R u98 Z1735 98),Z3395,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2166,Z3837,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2458,(R Z3997 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1349,Z2922,(R Z4127 u109 109),Z1349⟩,⟨(R u34 Z1802 34),Z3575,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1942 98),Z3680,(R u65 Z115 65)⟩,⟨(R u79 Z551 79),Z2230,Z3900,(R u79 Z551 79)⟩,⟨Z1038,(R (R Z2642 u119 119) u123 123),Z4036,Z1038⟩,⟨Z1464,(R (R Z3120 u123 123) u128 128),(R Z4162 u121 121),Z1464⟩⟩,⟨⟨(R u65 Z232 65),Z2051,Z3739,(R u65 Z232 65)⟩,⟨Z624,Z2273,Z3926,Z624⟩,⟨Z1158,Z2707,(R Z4057 u93 93),Z1158⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z3272 63),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z377,(R (R Z2115 u109 109) u121 121),Z3803,Z377⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u126 Z2374 126),Z3950,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1228 96),(R Z2880 u55 55),(R Z4097 u121 121),(R u96 Z1228 96)⟩,⟨Z1746,Z3488,Z1746,Z1746⟩⟩,⟨⟨Z492,Z2179,Z3854,Z492⟩,⟨Z935,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4009,Z935⟩,⟨(R Z1367 u59 59),(R (R Z2938 u59 59) u61 61),(R Z4131 u109 109),(R Z1367 u59 59)⟩,⟨(R u98 Z1828 98),Z3585,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u39 Z1854 39),Z3602,(R u65 Z25 65)⟩,⟨Z516,Z2205,Z3868,Z516⟩,⟨(R u84 (R u82 Z998 82) 84),Z2512,Z4021,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1394,(R (R (R Z3015 u90 90) u114 114) u121 121),(R Z4138 u121 121),Z1394⟩⟩,⟨⟨(R u65 Z129 65),(R (R u39 Z1979 39) u55 55),Z3697,(R u65 Z129 65)⟩,⟨Z571,Z2250,(R Z3908 u109 109),Z571⟩,⟨(R u18 Z1081 18),Z2652,Z4042,(R u18 Z1081 18)⟩,⟨Z1500,(R u126 (R u125 Z3210 125) 126),Z1500,Z1500⟩⟩,⟨⟨Z300,(R Z2060 u103 103),Z3763,Z300⟩,⟨(R u79 Z645 79),(R Z2302 u61 61),Z3932,(R u79 Z645 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2753,(R Z4063 u93 93),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3327,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z406,(R u98 Z2148 98),Z3817,Z406⟩,⟨Z790,(R u63 Z2394 63),Z3957,Z790⟩,⟨Z1248,Z2904,Z4118,Z1248⟩,⟨(R u39 Z1765 39),Z3538,(R u39 Z1765 39),(R u39 Z1765 39)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u39 Z1868 39),Z3633,(R u65 Z32 65)⟩,⟨Z532,(R (R Z2222 u111 111) u123 123),Z3882,Z532⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u34 (R u18 Z2560 18) 34),Z4026,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z3092 u59 59),(R Z4147 u121 121),(R u96 (R u84 Z1425 84) 96)⟩⟩,⟨⟨(R u1 Z205 1),Z2011,Z3719,(R u1 Z205 1)⟩,⟨Z599,Z2259,(R Z3915 u121 121),Z599⟩,⟨(R u18 Z1094 18),(R Z2673 u20 20),(R Z4047 u121 121),(R u18 Z1094 18)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R u126 Z3223 126),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩⟩,⟨⟨(R u79 Z328 79),Z2070,Z3784,(R u79 Z328 79)⟩,⟨Z703,Z2333,Z3938,Z703⟩,⟨Z1192,(R Z2779 u62 62),(R Z4084 u109 109),Z1192⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3337,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2158 98),Z3830,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2446,Z3983,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1303 18),(R (R Z2910 u119 119) u128 128),Z4122,(R u18 Z1303 18)⟩,⟨(R Z1794 u103 103),Z3543,(R Z1794 u103 103),(R Z1794 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z1916 34),Z3641,(R u1 Z101 1)⟩,⟨(R u79 Z544 79),Z2227,Z3886,(R u79 Z544 79)⟩,⟨Z1025,(R (R Z2616 u55 55) u59 59),(R Z4031 u121 121),Z1025⟩,⟨(R u96 (R u84 Z1438 84) 96),Z3117,(R Z4158 u117 117),(R u96 (R u84 Z1438 84) 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u39 Z2019 39),Z3735,(R u65 Z221 65)⟩,⟨(R Z616 u80 80),Z2267,Z3922,(R Z616 u80 80)⟩,⟨(R Z1153 u55 55),(R u84 Z2682 84),(R Z4054 u93 93),(R Z1153 u55 55)⟩,⟨(R u96 Z1643 96),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u79 Z343 79),Z2080,Z3795,(R u79 Z343 79)⟩,⟨(R Z720 u80 80),(R u126 Z2369 126),(R Z3945 u93 93),(R Z720 u80 80)⟩,⟨(R u96 Z1217 96),Z2870,(R Z4094 u117 117),(R u96 Z1217 96)⟩,⟨(R u98 Z1736 98),Z3397,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2170,Z3847,(R u65 Z449 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2459,Z3999,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R Z1363 u59 59),(R (R Z2933 u59 59) u61 61),(R (R Z4128 u109 109) u117 117),(R Z1363 u59 59)⟩,⟨(R u34 Z1811 34),Z3577,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1943 98),Z3682,(R u65 Z125 65)⟩,⟨(R u79 Z556 79),Z2233,Z3901,(R u79 Z556 79)⟩,⟨Z1043,(R Z2643 u119 119),Z4037,Z1043⟩,⟨(R Z1469 u61 61),(R (R Z3122 u123 123) u128 128),Z4163,(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z237 65),Z2052,Z3756,(R u65 Z237 65)⟩,⟨Z625,Z2281,Z3927,Z625⟩,⟨Z1161,(R (R Z2721 u55 55) u61 61),(R Z4059 u93 93),Z1161⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3317,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z378,Z2117,Z3806,Z378⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u126 Z2375 126),(R Z3951 u109 109),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1235,(R Z2881 u55 55),Z4100,Z1235⟩,⟨(R u39 Z1751 39),Z3493,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z2191 u59 59),Z3858,(R (R Z509 u66 66) u90 90)⟩,⟨(R u84 Z950 84),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4011 u121 121),(R u84 Z950 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2965,Z4133,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3591,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u39 Z1855 39),Z3613,(R u65 Z27 65)⟩,⟨Z520,(R (R Z2217 u111 111) u123 123),Z3875,Z520⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R (R Z2539 u81 81) u114 114) u117 117) u121 121),Z4023,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1397,Z3071,Z4139,Z1397⟩⟩,⟨⟨(R u65 Z130 65),(R (R u39 Z1982 39) u55 55),Z3704,(R u65 Z130 65)⟩,⟨Z572,Z2254,Z3909,Z572⟩,⟨(R u18 Z1083 18),Z2653,Z4044,(R u18 Z1083 18)⟩,⟨Z1506,(R u126 (R u125 Z3211 125) 126),Z1506,Z1506⟩⟩,⟨⟨Z303,Z2064,Z3765,Z303⟩,⟨(R u79 Z646 79),Z2329,Z3934,(R u79 Z646 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2756,Z4081,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3328,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z2152 98),Z3823,(R u1 Z417 1)⟩,⟨Z792,(R u63 (R u39 Z2396 39) 63),(R Z3958 u121 121),Z792⟩,⟨(R (R (R (R Z1286 u81 81) u90 90) u93 93) u121 121),(R (R Z2906 u119 119) u128 128),(R Z4119 u117 117),(R (R (R (R Z1286 u81 81) u90 90) u93 93) u121 121)⟩,⟨Z1770,Z3539,Z1770,Z1770⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1905,Z3635,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z534 u15 15),Z2223,Z3883,(R Z534 u15 15)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u34 (R u18 Z2561 18) 34),Z4028,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u96 Z1426 96),(R Z3094 u59 59),(R Z4153 u117 117),(R u96 Z1426 96)⟩⟩,⟨⟨(R u1 Z206 1),(R u39 Z2013 39),Z3722,(R u1 Z206 1)⟩,⟨(R Z612 u80 80),Z2261,Z3916,(R Z612 u80 80)⟩,⟨Z1129,Z2678,Z4048,Z1129⟩,⟨(R u63 Z1566 63),(R (R u126 Z3229 126) u128 128),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u79 Z331 79),Z2074,Z3787,(R u79 Z331 79)⟩,⟨Z716,Z2336,Z3941,Z716⟩,⟨(R u96 (R u84 Z1213 84) 96),(R u126 Z2793 126),Z4085,(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u98 Z1730 98),Z3339,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2160 98),Z3833,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2450,Z3990,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1306 18),(R Z2911 u128 128),(R Z4124 u109 109),(R u18 Z1306 18)⟩,⟨(R Z1795 u103 103),Z3572,(R Z1795 u103 103),(R Z1795 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1917 34),Z3644,(R u1 Z102 1)⟩,⟨(R u79 Z545 79),Z2228,Z3895,(R u79 Z545 79)⟩,⟨Z1032,(R (R Z2620 u55 55) u59 59),Z4032,Z1032⟩,⟨(R u96 Z1439 96),(R (R Z3118 u123 123) u128 128),(R (R Z4159 u117 117) u121 121),(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z225 65),(R u39 Z2020 39),Z3737,(R u65 Z225 65)⟩,⟨(R Z617 u80 80),Z2268,Z3923,(R Z617 u80 80)⟩,⟨(R Z1154 u55 55),(R u84 Z2691 84),(R (R Z4055 u93 93) u109 109),(R Z1154 u55 55)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z3269 63),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R Z349 u103 103),Z2083,Z3799,(R Z349 u103 103)⟩,⟨(R Z721 u80 80),Z2370,Z3947,(R Z721 u80 80)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2871,Z4095,(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u98 Z1739 98),Z3427,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2172,Z3848,(R u65 Z450 65)⟩,⟨Z917,Z2460,Z4005,Z917⟩,⟨(R Z1364 u59 59),(R (R Z2934 u59 59) u61 61),(R Z4129 u109 109),(R Z1364 u59 59)⟩,⟨(R u98 Z1826 98),Z3578,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1944 98),Z3683,(R u65 Z126 65)⟩,⟨(R u79 Z557 79),Z2235,(R Z3902 u93 93),(R u79 Z557 79)⟩,⟨Z1044,(R (R Z2645 u119 119) u123 123),Z4039,Z1044⟩,⟨(R Z1470 u61 61),(R Z3123 u128 128),(R Z4165 u121 121),(R Z1470 u61 61)⟩⟩,⟨⟨Z261,Z2054,Z3758,Z261⟩,⟨Z626,(R Z2297 u61 61),Z3929,Z626⟩,⟨(R Z1176 u95 95),(R (R Z2722 u55 55) u61 61),(R (R Z4060 u93 93) u117 117),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3318,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z383,(R u34 Z2125 34),Z3810,Z383⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u63 Z2385 63),Z3952,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1236,(R Z2883 u55 55),(R Z4114 u109 109),Z1236⟩,⟨(R u39 Z1752 39),Z3495,(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z2193 u59 59),Z3860,(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z952 84),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4017,(R u84 Z952 84)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2968,Z4135,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3593,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

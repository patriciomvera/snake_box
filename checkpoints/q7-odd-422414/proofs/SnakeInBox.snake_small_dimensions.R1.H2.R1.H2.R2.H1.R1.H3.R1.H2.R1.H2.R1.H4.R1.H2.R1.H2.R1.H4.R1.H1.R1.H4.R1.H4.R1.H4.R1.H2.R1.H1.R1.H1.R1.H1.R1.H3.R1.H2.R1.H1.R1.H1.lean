import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2545691 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 139100906021037) (lf 68727329415221) (lf 141838208024582)) (node (lf 14429642887) (lf 52232104501263) (lf 3547567) (lf 14429642887)) (node (lf 10994520702001000833034) (lf 990912328639266970) (lf 3441009) (lf 10994520702001000833034)) (node (lf 4094074931) (lf 1630362445917274154) (lf 136354877866086) (lf 4094074931))) (node (node (lf 13422895238) (lf 1630279) (lf 70926621122665) (lf 13422895238)) (node (lf 14698111115) (lf 133605092909203) (lf 3408183) (lf 14698111115)) (node (lf 15906250925) (lf 6376054863) (lf 3539321) (lf 15906250925)) (node (lf 11437260579116744491030) (lf 68727060930637) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 11745222795) (lf 7047028807) (lf 136904768684216) (lf 11745222795)) (node (lf 30239724216359) (lf 14832803989) (lf 3440975) (lf 30239724216359)) (node (lf 792729753094504590) (lf 128108608643271) (lf 131953073193006) (lf 792729753094504590)) (node (lf 12416639157) (lf 1925327) (lf 12416639157) (lf 12416639157))) (node (node (lf 12013756563) (lf 129207314768011) (lf 139104597278908) (lf 12013756563)) (node (lf 7046832169) (lf 8120901717) (lf 3514795) (lf 7046832169)) (node (lf 63225878470707) (lf 136904835915977) (lf 126457662455886) (lf 63225878470707)) (node (lf 846779546229620890) (lf 1666395641519816786) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 9799024774) (lf 4228341815) (lf 139104933028083) (lf 9799024774)) (node (lf 1261038683465875464) (lf 13893165199) (lf 3391773) (lf 1261038683465875464)) (node (lf 129205167055019) (lf 1810525) (lf 3359091) (lf 129205167055019)) (node (lf 12416622771) (lf 15906726059) (lf 138554169589866) (lf 12416622771))) (node (node (lf 11476787339) (lf 12027664488512367419398) (lf 13872528070710125199416) (lf 11476787339)) (node (lf 981886983751221386) (lf 1089990970819895442) (lf 3522871) (lf 981886983751221386)) (node (lf 8707709976289488486540) (lf 133606435250403) (lf 3391869) (lf 8707709976289488486540)) (node (lf 100617327796375) (lf 139104127639757) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13892968591) (lf 15638012103) (lf 68727329366077) (lf 13892968591)) (node (lf 100617059377319) (lf 12617996333166656798742) (lf 3424599) (lf 100617059377319)) (node (lf 7583703085) (lf 15504007335) (lf 1490998) (lf 7583703085)) (node (lf 136901614297257) (lf 1695919) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 172051) (lf 6241755211) (lf 778303) (lf 172051)) (node (lf 15637749927) (lf 136354006204616) (lf 3457383) (lf 15637749927)) (node (lf 133602945179827) (lf 136905372803241) (lf 1785946) (lf 133602945179827)) (node (lf 846779546229620890) (lf 134706483716275) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 11208351879) (lf 1548465) (lf 139104664576181) (lf 11208351879)) (node (lf 1269787) (lf 925769) (lf 3162411) (lf 1269787)) (node (lf 1053937981860438154) (lf 139103053766869) (lf 3506547) (lf 1053937981860438154)) (node (lf 12416622741) (lf 15772442795) (lf 136355683172466) (lf 12416622741))) (node (node (lf 13624500363) (lf 127008023109831) (lf 136905641238745) (lf 13624500363)) (node (lf 1237135) (lf 7852499029) (lf 3473723) (lf 1237135)) (node (lf 11142112670088899674126) (lf 1892455) (lf 3383707) (lf 11142112670088899674126)) (node (lf 101167352037526) (lf 1080994218401956012) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1543675923) (lf 58829174317131) (lf 14020102025498287898684) (lf 1543675923)) (node (lf 127005875298439) (lf 119311441649815) (lf 3359067) (lf 127005875298439)) (node (lf 16174686381) (lf 62129454243913) (lf 1523770) (lf 16174686381)) (node (lf 1531963) (lf 7584161841) (lf 1531963) (lf 1531963))) (node (node (lf 14228553877) (lf 14832738507) (lf 8658034801) (lf 14228553877)) (node (lf 12416524425) (lf 12765570287955624935450) (lf 3359083) (lf 12416524425)) (node (lf 133603213631667) (lf 1117020816129196200) (lf 1917034) (lf 133603213631667)) (node (lf 4094124077) (lf 134156727763122) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 13356032135) (lf 1679561) (lf 1117027414004367540) (lf 13356032135)) (node (lf 6107389979) (lf 133605092925651) (lf 3457327) (lf 6107389979)) (node (lf 11879686315) (lf 138553297944780) (lf 3408249) (lf 11879686315)) (node (lf 1499191) (lf 62129722712141) (lf 1499191) (lf 1499191))) (node (node (lf 1171471) (lf 963883583378350214) (lf 136905574121688) (lf 1171471)) (node (lf 1482921) (lf 14832836821) (lf 3178821) (lf 1482921)) (node (lf 11879702699) (lf 1612345848116297766) (lf 3506559) (lf 11879702699)) (node (lf 3825655849) (lf 1974503) (lf 3825655849) (lf 3825655849))) (node (node (lf 14161191059) (lf 129207314784459) (lf 139104664395965) (lf 14161191059)) (node (lf 1035927981531652230) (lf 118761685827734) (lf 3490139) (lf 1035927981531652230)) (node (lf 32439284441139) (lf 66528037642313) (lf 133053390143546) (lf 32439284441139)) (node (lf 11584834533905444192282) (lf 16175145137) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 5838921751) (lf 1695823) (lf 3416479) (lf 5838921751)) (node (lf 58827026571307) (lf 121510733439131) (lf 3539307) (lf 58827026571307)) (node (lf 1089973376620331187) (lf 59930564976683) (lf 2064508) (lf 1089973376620331187)) (node (lf 12685107381) (lf 2007157) (lf 12685107381) (lf 12685107381))))) (node (node (node (node (lf 1138823) (lf 16980091061) (lf 68727597867093) (lf 1138823)) (node (lf 14429905047) (lf 12322848423038629232654) (lf 3383707) (lf 14429905047)) (node (lf 102816082665643) (lf 120960977617050) (lf 3457393) (lf 102816082665643)) (node (lf 4094107701) (lf 1630361895557480490) (lf 138553901154406) (lf 4094107701))) (node (node (lf 13423149193) (lf 56630151028807) (lf 70926621122649) (lf 13423149193)) (node (lf 14698373275) (lf 133605361344659) (lf 3424567) (lf 14698373275)) (node (lf 12684992653) (lf 1576312102422495310) (lf 3187075) (lf 12684992653)) (node (lf 101717107957927) (lf 68727060930605) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13892706443) (lf 729161) (lf 1121530463204868280) (lf 13892706443)) (node (lf 56628003282983) (lf 1761367) (lf 3457359) (lf 56628003282983)) (node (lf 1450033) (lf 15638257863) (lf 136351119769646) (lf 1450033)) (node (lf 136901614297269) (lf 1925295) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 14161240211) (lf 1053955576194228362) (lf 139104060407996) (lf 14161240211)) (node (lf 11879653543) (lf 136903762043093) (lf 3359079) (lf 11879653543)) (node (lf 11289920813158069854226) (lf 136904835915945) (lf 131955220676686) (lf 11289920813158069854226)) (node (lf 103366643826858) (lf 1666395641519816754) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1105927) (lf 4228341807) (lf 136905641320661) (lf 1105927)) (node (lf 1261056277933637652) (lf 113813011087502) (lf 3178789) (lf 1261056277933637652)) (node (lf 129205167022219) (lf 8389369947) (lf 3391859) (lf 129205167022219)) (node (lf 12685058227) (lf 130307900334251) (lf 133057014022256) (lf 12685058227))) (node (node (lf 13624270987) (lf 118211393167559) (lf 13872528070710125068344) (lf 13624270987)) (node (lf 1279072875734794252) (lf 1744981) (lf 3359035) (lf 1279072875734794252)) (node (lf 1433647) (lf 15705358563) (lf 3416479) (lf 1433647)) (node (lf 828762948696850582) (lf 139104127639725) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 927837190347636870) (lf 15638143177) (lf 14020102025498824900700) (lf 927837190347636870)) (node (lf 100616656707719) (lf 12617996332616565440534) (lf 3473751) (lf 100616656707719)) (node (lf 11879702701) (lf 1044962122311188646) (lf 126456051843126) (lf 11879702701)) (node (lf 16711622837) (lf 1080992568866095278) (lf 16711622837) (lf 16711622837))) (node (node (lf 434197) (lf 7315497035) (lf 210015311609918) (lf 434197)) (node (lf 12416589993) (lf 1794139) (lf 3539303) (lf 12416589993)) (node (lf 102816485367955) (lf 132506789159081) (lf 131956025983066) (lf 102816485367955)) (node (lf 102816283967642) (lf 134706483585203) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 13355835527) (lf 1515697) (lf 139104933028053) (lf 13355835527)) (node (lf 6107127827) (lf 1728595) (lf 3359023) (lf 6107127827)) (node (lf 1053944579064422538) (lf 139103053766861) (lf 3539315) (lf 1053944579064422538)) (node (lf 16443187381) (lf 1062978719843958954) (lf 138554706460786) (lf 16443187381))) (node (node (lf 7453250302387237781643) (lf 118211393151111) (lf 136905641238713) (lf 7453250302387237781643)) (node (lf 10335993998) (lf 14564368595) (lf 3506491) (lf 10335993998)) (node (lf 11142112670088899641358) (lf 57731273482279) (lf 3408255) (lf 11142112670088899641358)) (node (lf 100617260679318) (lf 1135037413930401964) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3422773267) (lf 58829979639883) (lf 14020088509751603462204) (lf 3422773267)) (node (lf 819750800968704134) (lf 118211661586583) (lf 3391835) (lf 819750800968704134)) (node (lf 16174686377) (lf 62129454243881) (lf 126456320278586) (lf 16174686377)) (node (lf 11584834534455804051498) (lf 13577380161132188991536) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 1237015) (lf 15906480331) (lf 3162371) (lf 1237015)) (node (lf 15637881001) (lf 12765561280206010400794) (lf 3391851) (lf 15637881001)) (node (lf 133602945163411) (lf 1117024664621220008) (lf 1966192) (lf 133602945163411)) (node (lf 8389107771) (lf 1099011914909499570) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 7305658333200028598407) (lf 1745097) (lf 1135041812513849524) (lf 7305658333200028598407)) (node (lf 12550627475) (lf 133605361361107) (lf 3522863) (lf 12550627475)) (node (lf 12684992683) (lf 138553297895628) (lf 3424633) (lf 12684992683)) (node (lf 11437260579666835947558) (lf 62129722712109) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 3154239499) (lf 1035941177416278150) (lf 136905574121656) (lf 3154239499)) (node (lf 1482925) (lf 16443449557) (lf 3195205) (lf 1482925)) (node (lf 11879702695) (lf 1612345848116068390) (lf 3539327) (lf 11879702695)) (node (lf 8120639543) (lf 1974479) (lf 8120639543) (lf 8120639543))) (node (node (lf 10403111059) (lf 120410282221707) (lf 139104127525053) (lf 10403111059)) (node (lf 1384489) (lf 118211594469526) (lf 3539291) (lf 1384489)) (node (lf 63225610018867) (lf 66528037642281) (lf 136351925076026) (lf 63225610018867)) (node (lf 103916399648939) (lf 132506990739632) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 12282159251) (lf 5302214727) (lf 3449251) (lf 12282159251)) (node (lf 58827831877675) (lf 121510733373595) (lf 3342701) (lf 58827831877675)) (node (lf 1089971177462849682) (lf 58830516477995) (lf 128658296356966) (lf 1089971177462849682)) (node (lf 12685107373) (lf 68727597867123) (lf 12685107373) (lf 12685107373))))) (node (node (node (node (lf 1204359) (lf 16980091053) (lf 68727597867061) (lf 1204359)) (node (lf 118209782145159) (lf 113813078204559) (lf 3424537) (lf 118209782145159)) (node (lf 102815948431499) (lf 120960977551514) (lf 3482023) (lf 102815948431499)) (node (lf 7852204085) (lf 15906726115) (lf 131957099724906) (lf 7852204085))) (node (node (lf 5033517067) (lf 56630687948871) (lf 70926621024345) (lf 5033517067)) (node (lf 120409073868947) (lf 981902380739747986) (lf 3473719) (lf 120409073868947)) (node (lf 15906349229) (lf 1859683) (lf 3219847) (lf 15906349229)) (node (lf 101717107957911) (lf 13429788193594314162220) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 11745222791) (lf 7047159881) (lf 2072701) (lf 11745222791)) (node (lf 30239724199943) (lf 12617996333166656897094) (lf 3359063) (lf 30239724199943)) (node (lf 3288719401) (lf 15638257831) (lf 102266795671606) (lf 3288719401)) (node (lf 12416639145) (lf 1892559) (lf 12416639145) (lf 12416639145))) (node (node (lf 14161436819) (lf 1053962173263995018) (lf 1056863) (lf 14161436819)) (node (lf 12416524455) (lf 136903762043081) (lf 3408231) (lf 12416524455)) (node (lf 102816619602099) (lf 128108608430249) (lf 136353267253326) (lf 102816619602099)) (node (lf 103366643826842) (lf 1666395641519685682) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 10134560903) (lf 4228309039) (lf 136905641320629) (lf 10134560903)) (node (lf 1261056277933637640) (lf 925775) (lf 3309861) (lf 1261056277933637640)) (node (lf 837765199746654346) (lf 8389369941) (lf 3424627) (lf 837765199746654346)) (node (lf 16443154611) (lf 130307900137643) (lf 136355548954736) (lf 16443154611))) (node (node (lf 11476885643) (lf 127008023060679) (lf 13872496542763149099064) (lf 11476885643)) (node (lf 1269911) (lf 6241820755) (lf 3391803) (lf 1269911)) (node (lf 34637770743847) (lf 16242229475) (lf 3539325) (lf 34637770743847)) (node (lf 101167352135846) (lf 139104396091597) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1006739465) (lf 1044953874296258696) (lf 14020102025498824900668) (lf 1006739465)) (node (lf 127005875314855) (lf 119311441748167) (lf 3490135) (lf 127005875314855)) (node (lf 11879702697) (lf 1908841) (lf 131953610063926) (lf 11879702697)) (node (lf 16711622825) (lf 1974385) (lf 16711622825) (lf 16711622825))) (node (node (lf 696341) (lf 761933) (lf 8658067577) (lf 696341)) (node (lf 11879653513) (lf 12765570287955625001034) (lf 3211625) (lf 11879653513)) (node (lf 133603213615283) (lf 136904835670185) (lf 136354072559706) (lf 133603213615283)) (node (lf 1548349) (lf 134156727894226) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208417415) (lf 12617973936) (lf 139104933028021) (lf 11208417415)) (node (lf 3959644171) (lf 63228026216531) (lf 3408175) (lf 3959644171)) (node (lf 1417261) (lf 121510666338508) (lf 3309941) (lf 1417261)) (node (lf 16443220149) (lf 1941613) (lf 138555109113976) (lf 16443220149))) (node (node (lf 13691363466) (lf 127008023044231) (lf 136905641107641) (lf 13691363466)) (node (lf 160532187676712) (lf 14832804051) (lf 3522875) (lf 160532187676712)) (node (lf 11142112669538808283150) (lf 56631493189671) (lf 3441023) (lf 11142112669538808283150)) (node (lf 1515577) (lf 1135039063399170220) (lf 1515577) (lf 1515577))) (node (node (lf 5570256915) (lf 120410416455883) (lf 139104664527069) (lf 5570256915)) (node (lf 1035927981531660455) (lf 118761685926086) (lf 3440987) (lf 1035927981531660455)) (node (lf 1080961229026328744) (lf 66527500755017) (lf 128655343566906) (lf 1080961229026328744)) (node (lf 11584834534455804051482) (lf 16175177961) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 3691175955) (lf 15906611405) (lf 3293443) (lf 3691175955)) (node (lf 8560118009301034123400) (lf 12765570287405265141786) (lf 3441003) (lf 8560118009301034123400)) (node (lf 133603213598867) (lf 1925227) (lf 1982578) (lf 133603213598867)) (node (lf 8389107765) (lf 1099011914909499570) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 73735) (lf 1745101) (lf 1135043461982617780) (lf 73735)) (node (lf 14698111123) (lf 133605361377491) (lf 3162419) (lf 14698111123)) (node (lf 15906218155) (lf 6376087639) (lf 3449251) (lf 15906218155)) (node (lf 11437260579666835947542) (lf 68726792478797) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 3154239495) (lf 1035945575462789254) (lf 136905573990584) (lf 3154239495)) (node (lf 12081004712) (lf 14564368533) (lf 3293509) (lf 12081004712)) (node (lf 11745452199) (lf 1612345298024710182) (lf 102266258800686) (lf 11745452199)) (node (lf 8120639541) (lf 1974447) (lf 8120639541) (lf 8120639541))) (node (node (lf 12013723795) (lf 129207314800843) (lf 139104597410012) (lf 12013723795)) (node (lf 3288670247) (lf 1777753) (lf 3318163) (lf 3288670247)) (node (lf 63225878454323) (lf 13282196226605859799080) (lf 138550948364346) (lf 63225878454323)) (node (lf 103916399648923) (lf 1990771) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 14429642899) (lf 52232104534087) (lf 3482023) (lf 14429642899)) (node (lf 58827831894059) (lf 120410684874907) (lf 3375473) (lf 58827831894059)) (node (lf 1089973376486105234) (lf 1630362445917470794) (lf 131956831289446) (lf 1089973376486105234)) (node (lf 16980091067) (lf 66528306159701) (lf 16980091067) (lf 16980091067))))) (node (node (node (node (lf 1204363) (lf 1135011022429913260) (lf 13724936101522781667380) (lf 1204363)) (node (lf 963870385950048390) (lf 13893197967) (lf 3522841) (lf 963870385950048390)) (node (lf 129205167038635) (lf 120410617757850) (lf 3539313) (lf 129205167038635)) (node (lf 7852236853) (lf 15906726091) (lf 136355146301546) (lf 7852236853))) (node (node (lf 9597722763) (lf 56630687883271) (lf 13872528070710125199448) (lf 9597722763)) (node (lf 120409073868939) (lf 1089988771796639890) (lf 3506487) (lf 120409073868939)) (node (lf 15906218125) (lf 63229100089443) (lf 3375485) (lf 15906218125)) (node (lf 101717107859607) (lf 139104396091627) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13892706439) (lf 14564270279) (lf 70926889492541) (lf 13892706439)) (node (lf 56628540203047) (lf 12617996333166656897046) (lf 3408215) (lf 56628540203047)) (node (lf 7583703087) (lf 15504007367) (lf 113261912113206) (lf 7583703087)) (node (lf 16711622839) (lf 1892527) (lf 16711622839) (lf 16711622839))) (node (node (lf 7748434236364146507923) (lf 1679437) (lf 1056831) (lf 7748434236364146507923)) (node (lf 11342766217) (lf 119311374647496) (lf 3424615) (lf 11342766217)) (node (lf 100617462112403) (lf 136905372803273) (lf 1753174) (lf 100617462112403)) (node (lf 103366643761306) (lf 1666395090623021106) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 10134610055) (lf 1548473) (lf 139104664576213) (lf 10134610055)) (node (lf 1261056277933621256) (lf 925773) (lf 3326245) (lf 1261056277933621256)) (node (lf 1053944579064430763) (lf 8389369933) (lf 3473779) (lf 1053944579064430763)) (node (lf 12685090997) (lf 15772442827) (lf 138554572243056) (lf 12685090997))) (node (node (lf 13624369291) (lf 118210990497927) (lf 13872528070709319761976) (lf 13624369291)) (node (lf 1269903) (lf 7852433491) (lf 3440955) (lf 1269903)) (node (lf 11142112670088899674150) (lf 16242262243) (lf 3359103) (lf 11142112670088899674150)) (node (lf 101167352135830) (lf 139104396091565) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 122889) (lf 1663051) (lf 14020102025498824769596) (lf 122889)) (node (lf 100617059360903) (lf 119311441748119) (lf 3539287) (lf 100617059360903)) (node (lf 16174686383) (lf 66528037642343) (lf 113262180548666) (lf 16174686383)) (node (lf 1116994424628740264) (lf 70926084186217) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 14228299922) (lf 7315628109) (lf 8658067569) (lf 14228299922)) (node (lf 15637815465) (lf 12765570287955625000986) (lf 3309929) (lf 15637815465)) (node (lf 102816619585683) (lf 1080992019110232232) (lf 1884262) (lf 102816619585683)) (node (lf 4094124085) (lf 134156727894194) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 13355901063) (lf 178126521466952) (lf 1135043461982863540) (lf 13355901063)) (node (lf 6107127819) (lf 120410953392339) (lf 3440943) (lf 6107127819)) (node (lf 7315234859) (lf 138553297944788) (lf 3375481) (lf 7315234859)) (node (lf 9002857885867424759956) (lf 68727060930667) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13691617421) (lf 1035945575865450695) (lf 136904835801273) (lf 13691617421)) (node (lf 1417385) (lf 16443416787) (lf 3547567) (lf 1417385)) (node (lf 97318524510375) (lf 1612345848116297798) (lf 3473791) (lf 97318524510375)) (node (lf 3825655861) (lf 1974507) (lf 3825655861) (lf 3825655861))) (node (node (lf 10403094675) (lf 113813212455051) (lf 139104664527037) (lf 10403094675)) (node (lf 1035923583082487942) (lf 118761685926038) (lf 3473755) (lf 1035923583082487942)) (node (lf 1466419) (lf 66527500754985) (lf 131953878499386) (lf 1466419)) (node (lf 11584834534455803985946) (lf 16175177905) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 3691175943) (lf 14832738445) (lf 3350935) (lf 3691175943)) (node (lf 1400875) (lf 121510733439179) (lf 3457387) (lf 1400875)) (node (lf 837769598330101906) (lf 59930565173291) (lf 2031736) (lf 837769598330101906)) (node (lf 8389107757) (lf 133605831098546) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 598025) (lf 14228750536) (lf 2039929) (lf 598025)) (node (lf 12550627467) (lf 120410953375891) (lf 3359031) (lf 12550627467)) (node (lf 12685025453) (lf 6376087631) (lf 3473785) (lf 12685025453)) (node (lf 11437260579666835849238) (lf 68726792478765) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 5301985295) (lf 598087) (lf 1121530463204868280) (lf 5301985295)) (node (lf 1368103) (lf 16443482325) (lf 3211591) (lf 1368103)) (node (lf 11745419407) (lf 15638257891) (lf 1425454) (lf 11745419407)) (node (lf 8120639529) (lf 1925351) (lf 8120639529) (lf 8120639529))) (node (node (lf 14161207443) (lf 120410416439435) (lf 139104597409980) (lf 14161207443)) (node (lf 7046766631) (lf 8120901719) (lf 3342687) (lf 7046766631)) (node (lf 32439284424723) (lf 136905372803303) (lf 1687630) (lf 32439284424723)) (node (lf 102816351084699) (lf 64329148555315) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12282159239) (lf 52232104534031) (lf 3514795) (lf 12282159239)) (node (lf 58827026554891) (lf 120960977617098) (lf 3408241) (lf 58827026554891)) (node (lf 3825639475) (lf 1630362445917470762) (lf 133056342933606) (lf 3825639475)) (node (lf 139100906021045) (lf 68727329415253) (lf 139100906021045) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa2cbc29d05a9 0x14c42714599828e 0x166e28e849689c7 0xd3c2bb459d89ce) (w 0x147428d459f8ade 0x146c28e85008b43 0x124e29884928a03 0x11aa28dc34f084d)) (q (w 0x145a2d1c4830a5e 0x14c429745a58a62 0x169e29884aa8a5f 0x2d425e84dd0919) (w 0x11f427445a9842e 0x6ba2d6c33d0b57 0x14bc28b45af81ca 0x146c2d8c46b0a5f))) (q (q (w 0x16962d2849e8b67 0x11aa2dac0c7025d 0xc742b445398a72 0x3f409845b78ace) (w 0x16ee0ba80088b73 0x58c24585230939 0x20c0594163816a 0x16f60c9841c893b)) (q (w 0x16fe217850107a5 0x117a2e0c18902ed 0xfc22e1c11b023a 0x120c29345c58812) (w 0x130e28284c28b8f 0x13422e4c47b0945 0x11fc25944d18a62 0x172e29584ac88ff)))) (q (q (q (w 0x11aa23fc47f09b1 0x95418245358a6a 0x11f424c45cd8626 0x24021855e8b9f) (w 0x174e19085668ba3 0x124c29345d58ba2 0x2412f80328baf 0x28400445d98abe)) (q (w 0x14c424f45db813a 0x132628e84c88bbb 0x14da262c5310989 0x126623584990a0a) (w 0x120424d45df8266 0x178626484c08937 0x14a22f1c313043d 0x3a405e45e58a56))) (q (q (w 0x17a60a580bc8bcf 0x11de05a8477091d 0x78a247c4090879 0x17ae0fd82150232) (w 0x10f4220840d0bcd 0x17b60fe81e48bcf 0x17be04f809b0011 0x12820a7c14f0429)) (q (w 0x10241f745f18b96 0x17d629584d28be7 0x15da2fbc4090871 0x11c42bb45f988da) (w 0x17f62d584ca8bf7 0x10f22cdc59b0945 0x97c17f45ff836a 0x180e1a7833a8c03))))) (q (q (q (q (w 0x15ca302c3270ae1 0x5940f145fb8bf6 0x11f4281460783f2 0x15e418585688a07) (w 0x182e1fd842a8c13 0x75a278c53109e1 0x73a306c1f301fa 0xc1a307c0b70176)) (q (w 0x1432308c24f0526 0x14c428446138a3a 0x185624085128a63 0x87a06ac0e501a9) (w 0x14ac2504617852e 0x142230dc50b0c33 0x145c21745098b8e 0x6240c781e48b8f))) (q (q (w 0x14662f285188c3b 0x166c0cd461f8896 0x166c09a4621826a 0x58407e86208c47) (w 0xc7c2b4462588d2 0x148c23946278abe 0x2d4000848b08e7 0x3fe07c80ff0c53)) (q (w 0x66a315c52b0a15 0x14c428b462d8b4a 0x4d2318c3e30c5f 0x186c0d0463381fa) (w 0x139231ac46907c6 0x15da31bc50b0a56 0x172c27246398376 0x13fe2f284fe8c77)))) (q (q (q (w 0x10ba31ec3f90899 0x12522d2c19f0b4a 0x1906256863f8a56 0x54c321c2070429) (w 0x150a322c0b70172 0x67a2a1c55b01fa 0x5840ec4647818e 0x31c09a464988d2)) (q (w 0x120624084b48c97 0x2ca25ac3fb089d 0x11c2ea464d80e6 0x1946063833c8c9f) (w 0x1292329c5a70a4d 0x7ac2a8465588fa 0xf9232bc15702c2 0x15ca32cc19b0c36))) (q (q (w 0xd3c2e3465b851a 0x19761a7842e8b8f 0x178a32fc59f07a5 0x174c2af43118622) (w 0x192e234864a8bc7 0x1892330c2bb0831 0x18fc2854625818e 0x198e17c81e68a17)) (q (w 0x13da332c0a50605 0x199e25885058a0a 0x192232ac65509d1 0x31c07e833d0c76) (w 0x3f41c04669864e 0xe0433381d68cd7 0x19b629584f28ccf 0xadc153466f8942)))))) (q (q (q (q (q (w 0x19ce0e282148ce3 0xdf4286851d09e9 0x12040e9450d87c2 0x18fe31f84f28ceb) (w 0x19de13c80470ba1 0x26c2a846798c4e 0x19f615f84628cf7 0x118233fc25d060d)) (q (w 0x119432e468183fa 0x1142341c2df0cbb 0x55c0d74685872e 0x11c00a80b28d0f) (w 0x64415e80708d13 0x9f419e406780ce 0x11ec27984e70706 0x4d424a849708f2))) (q (q (w 0x1c6234832701fa 0x139a0c8c29d060d 0x16bc06b427d8a3a 0x5400c82da857b) (w 0x13ce15c821e89cf 0x16be00880190515 0xc9c254861507cd 0x39c12646158342)) (q (w 0x1a2e28583e681cf 0x2ca346c24705ad 0xddc1e9409d813a 0xb6a1bbc12f0672) (w 0x166c097468f8466 0x134a349c19f0d23 0x9c418144d38c32 0x10ac31783e48c33)))) (q (q (q (w 0x106a34ac3fb0c5f 0x1a5e21c84410326 0xf4c097833306fd 0x11f427e849509ee) (w 0x12b4258848308f2 0x7cc1cb81d70956 0x11e607e846908ca 0x7aa255c2d30515)) (q (w 0xfe421c44ad82ae 0xf4c225834d09ef 0x1a6623284fd0a4e 0x13f424b84e906ed) (w 0x1294241847b08fa 0xd3c0cf849f0946 0x31c23484650376 0x95e12b828a86ef))) (q (q (w 0x10e421e80f306dd 0xaf615e81b288f7 0x85c00084730971 0x1b4034801f003a) (w 0xcaa00ec08b011a 0x18a200fc3c70786 0x1072036c15902be 0x6ca046c459032a)) (q (w 0xd3421d415982e2 0x11ce0b881ea82bf 0x2e40e080d70359 0x120e0fd81e688fb) (w 0x31c23486910341 0xe5c1858450893f 0x91c11c44a388ca 0xc5c10e83188473))))) (q (q (q (q (w 0xc4c12c8304862f 0x12e615f83ec8633 0x10f2274c29b0606 0xb6a348c43901e6) (w 0x1864183468d8d1a 0x1a6e0b883f68c33 0x14be235852f0855 0x17d4299469d87f6)) (q (w 0x1a8623582ed0d3f 0xc0c17f802f04c5 0x6341f584188d47 0x1a9e13a83b28d4b) (w 0x78a354c0a303c9 0xb6a355c18d032a 0x5c41f742318462 0x1abe08584728d5b))) (q (q (w 0x11aa358c0e301ad 0x14a429585338a66 0x2ca359c44b0a53 0xda421d46b58086) (w 0x133627084cc8d6f 0x1142010c02101e9 0x12dc25446538ca6 0x11ac0ce853b0953)) (q (w 0x1aee03c81bb0d73 0x1af616a801705ad 0xb5235fc1530429 0x35a360c6bd0476) (w 0x1b0e0d681af002a 0x6b2362c34f066d 0x102422e46c7838a 0x1b2e074836e8d93)))) (q (q (q (w 0x107225ec4bd042d 0x1b361f683f7031a 0xd7229bc53708d5 0x37e19b833d01be) (w 0xbfa26cc4e109b1 0x29c18344e18572 0x14f6104853c8d9f 0x1a7e235869f05dd)) (q (w 0x3cc10a46d18132 0x1b5605f83388da7 0x23236bc1c70879 0x11c428d408d857e) (w 0x623a80008a37 0x2d223ac48b0169 0x12ec10b40b5891a 0xc8e26f8322842f))) (q (q (w 0x1222235c53b08d5 0x147424244898a56 0x121e25b8486890b 0x85a245c5230921) (w 0x137400042178a4a 0x123626e84bc8003 0x1832248c2b70d49 0x17f419b44b78416)) (q (w 0x12f60d285c08977 0x1a8226ec5f50a65 0x1941f744df84a6 0xd5c2d4451d854a) (w 0x1fc358435586aa 0x4421abc1af035a 0x17c15e4523805a 0x46c0884525800a))))))) (q (q (q (q (q (q (w 0x14ee0f581e50a57 0xa2a2fec00700c6 0x96c182460d8442 0x17862f082828d43) (w 0xfda25cc2b50971 0xa92352c3ef056e 0xa408846d980be 0x13fe27f844c8db7)) (q (w 0x1b760b9807b035d 0xb6a36fc1fd08c5 0x179427246e1846a 0x13be24684ee8dc7) (w 0x16a2372c62b07c1 0x11721d0c3a30742 0xa4c16b46e78826 0x6d41fc843c8dd3))) (q (q (w 0x1bb603285248dd7 0xb6a377c1950831 0x1bbc23146f18442 0x11dc27d46ef88ba) (w 0xb5402f82a889f7 0x61420346f385b2 0xa641f64407885e 0x101c21346f5881e)) (q (w 0x1bde20883ee880f 0xb62370c0850dc1 0x9a41be46f98442 0x984182426984de) (w 0xfe41f7426f814e 0x1bf60fe81e68df7 0x5ea37fc23505b1 0x7ac0f387018316)))) (q (q (q (w 0x1c1611282c48e07 0x148a383c0650bf9 0xc12384c1e50232 0xa9c003806304c6) (w 0x5c40d6470b8d46 0x1bee19286fa8e1b 0x5f2387c1c70429 0x1c460d981b10312)) (q (w 0xb8e17282e3043d 0x5407281a701a5 0x69e22082d90696 0x1c4e1d5820108c5) (w 0x1c5620a81ff08c1 0x78c0f3806102f5 0x11d424581008e2f 0x14d430983e08203))) (q (q (w 0x122e0ca841a88eb 0xd8c38cc1c90881 0x1c1614a87048e37 0x1c7613a827305fd) (w 0xb8a38fc3130d91 0x79238ec29d0e3a 0x1c7438f472182e2 0xebc22f471d85c6)) (q (w 0x147628e83ec8e3f 0x1b0a391c1fb0429 0x84c1ed472582e2 0x1ca6077836e8e4f) (w 0x11ea395c3f90875 0x35a396c21b0826 0x117a397c36906be 0x1b9c10f47318756))))) (q (q (q (q (w 0x8ac37946e78622 0x85c25f47338436 0x1cd610d8314897f 0xf4a0b1c17f02c5) (w 0x10ec10a834d0286 0x1ce613884f28e6f 0x1cee14c840b07d9 0x5da39ec2a105ad)) (q (w 0x16c4217473f8316 0x145624685148e83 0x8c23a1c2b30551 0x1442118c06300b6) (w 0xeb43774745899a 0x8741d84747843a 0x1d2e14a82c68e93 0x75a2e3c5a30b8d))) (q (q (w 0x55c0d6447f88fe 0x1d3e13a845e8e9b 0x131a3a8c41108bd 0x12040eb44c78dca) (w 0x1d4e0e684408dcb 0x106a3aac12108bd 0x1d6621d87578576 0x5f23adc1950875)) (q (w 0x1d760d681b100f6 0x1d7e05c80bb02a9 0x1d8600a805f0011 0xa7c16d8285060d) (w 0x1d8e0f98450850b 0xd661ac835b0741 0xc1a1adc10b03d5 0x62c0f547658146)))) (q (q (q (w 0xacc1f6476783ce 0x62c23047698576 0x1b6615986d88ed7 0x178611285e10e09) (w 0x101a382c16d03c5 0x27c08844078a2a 0x1840f1451583c6 0x26425b476d83ce)) (q (w 0x3c607880228edf 0xf823b8c3110605 0x6340bd46378c6e 0xf8430d819e8ee7) (w 0x10e422083f9036a 0xb543b082d88c37 0x1dde15c83028eeb 0x1de602e806105ae))) (q (q (w 0x4c232ac6550679 0x1ddc10f477b8936 0x27603e809c8eef 0x189c18881f30af1) (w 0x1dfe31383050efb 0x1a3c3c0c74305b1 0x20400447838466 0x1e1e02e80088f0b)) (q (w 0xfdc1f6818d02ed 0x1e2e123823a8f13 0x157a3c6c2db05ae 0x1e462b9878f851a) (w 0xfda3c9c3c9077a 0x6341fb4795853a 0xfda3cbc29d07da 0x1e6614e879702ee)))))) (q (q (q (q (q (w 0x10d43cdc22f05d1 0xfb416d82d70576 0x6cc0d8817d053a 0x176c313479d8102) (w 0x1dde30c87768f3f 0x11942bb86390c15 0x6c40c4879c8c17 0x121c29047a18366)) (q (w 0xc9c32a81a08f47 0x1e9607e85708cab 0xb623d3c3c10ae1 0x1ea6119868f0566) (w 0x1542349c4690d25 0x6cc2a447ab8f4a 0x74a3d6c15702c2 0x1ebe09886418c82))) (q (q (w 0x6ba3d8c36f0875 0x35c05c80e502fa 0x1d3c23040e58e22 0xcec05f81b1041e) (w 0xb341f5847b0b3e 0x8841988573015a 0x102428d8576859b 0xb5c1f682dd07f2)) (q (w 0x2b437a821f059a 0x7cc25142cd8ae6 0xa2c11582cc8e9f 0x16ac19883750656) (w 0x76425785a10962 0x14fc07e846902ae 0x1d3c2bc80910f26 0x55c0ec85a70a4e)))) (q (q (q (w 0x24423480e5057a 0xcc42b98569005e 0x27c2a8853f01fa 0x1e4c05685db0012) (w 0xb363c985988457 0x15dc31c859f0851 0x11941f783f90812 0x15d423c85790e9f)) (q (w 0x16840ec81570c92 0x4bc24a84970b96 0xcac1158549018e 0x244234837501fa) (w 0x2404f85510a7e 0xcc42b982cd0f26 0x7cc329422b8f4e 0x11e6232876f0616))) (q (q (w 0xf142b783bb0455 0x19261fb85748457 0x15bc1ba86690656 0x15243d387930a7e) (w 0x8843c982bd0122 0x18403180ad05b6 0x8ae11582310cf6 0x118422f82750629)) (q (w 0x194e1f781dd0463 0xc05482fd0515 0x2b4119868f000a 0x9c436f46698456) (w 0xf4c1ca828b04ca 0x167c28d851f0a06 0x194c1fc84090aee 0x28c166856f08ca))))) (q (q (q (q (w 0x1a40da808e8ca7 0x4cc07f843b009e 0xd4c19981f507f2 0xe04251844b069a) (w 0x141429383d306fa 0xba424d84870a06 0x86426d84d709a2 0x1194127826505e6)) (q (w 0xa2c1cb82dd08d2 0x15a432985790c12 0xb3433480a30552 0x15c419585730ade) (w 0x14fc1e083bb078a 0x1a3c16c829305ba 0x1400582330f52 0x244056822b0006))) (q (q (w 0x3dc256400b8f26 0x124c2ee812f0342 0x11e42bb85510d32 0xf042b8839706ee) (w 0x14fc06382cd08d2 0xddc3d340698f26 0x1e4c29f82cd0aee 0xb4412b82e283eb)) (q (w 0x15240fa80690457 0x1a600580730106 0x220fac24f0515 0x15a403e808100d2) (w 0x15e400586090166 0x95e00580b280d3 0xd341fc84ff07a5 0xc1a179c441087a)))) (q (q (q (w 0x7dc1d182f3059e 0x97c0dc81b708ee 0x95c03e80810012 0x2c23281b50c72) (w 0xbac1918579059a 0xc6a0fbc2c304f2 0xc1c2ec829704ee 0x1a4c12f80f7060a)) (q (w 0x27403980810012 0x9e406381f70166 0xb343c9853f0016 0x2c24e854900d2) (w 0xf425f822880d3 0x8a61a6833883ef 0x95e12f84ab060d 0xbae005849d0a91))) (q (q (w 0x95a191c62b07c9 0xddc2bb42578016 0xc542304333859a 0x11ec21e8219041e) (w 0x4ba1bbc72d0812 0x13ac07b83a38936 0xc9c31a833d0cae 0x1cc00584690aea)) (q (w 0x1bcc11082eb018e 0x11ec1fc80690e5a 0xddc19883cd0e66 0xcc41e683330456) (w 0xbac039814700d2 0x1e4c29f87a704ae 0x1a603e80810012 0x2ca115c1610335)))))))) (q (q (q (q (q (q (q (w 0x117a005c00b00d2 0x1e4c29f4069831a 0xbae1e2856e84af 0x544391400b8016) (w 0x2c1dd857286ef 0x92c12482d88017 0x11de005878e8897 0x1c423cc7990ae9)) (q (w 0x15c42b7832b018e 0x14fc31383b70772 0x6642af85510f26 0x28c3c9853f007e) (w 0x15c2249c55f0c4e 0x12b607e84a3876e 0x2cc23b84930ae5 0x12b429f44778016))) (q (q (w 0x189c05185510f26 0xe0c33684e48927 0xc9c140827f067a 0x139c14e857500e2) (w 0x1e4c29f8627017e 0x15c419587a100e3 0x124c1dc856f076e 0x1e7c051855f0aa2)) (q (w 0xe3c270427f8c4e 0x8bc19581c705d2 0xb6c16b86e10f3a 0x6cc0d8829d02d2) (w 0x140c32f422f8e22 0x75436584b10876 0xe541da81f30432 0x43423083930af2)))) (q (q (q (w 0x68c05d818b031a 0x11a4232815702fa 0x15cc16685510f26 0xfc099410d865a) (w 0x15dc32e85210936 0x157c3c9853f08d2 0x6bc0e381b5059a 0x15bc05f8573021a)) (q (w 0xa7400c877505ba 0x189c11780d109ce 0x15c407e8070821b 0x15bc17e82f9021a) (w 0x9fc11780d109ce 0x15442af84770a92 0x1e7c04887930a7e 0x189c05980a10146))) (q (q (w 0x1e4c1e540718016 0x7561dc856e821b 0x15dc31c862d0cb9 0x274038422f88d2) (w 0x165a038c00b0c4e 0x10ac10f82dd045a 0x55c1f883f9057e 0x11942bb8639033a)) (q (w 0x20c2a4807308d2 0x2c31386190606 0x10fa13fc071015a 0x87c15f83f10b82) (w 0xb8c2cb8341045a 0x13d425485a104fe 0xc94195838309f2 0x186418180830f32))))) (q (q (q (q (w 0x14fc07e81d1049e 0xc1c13085710f26 0x1f40408009015a 0x9fe005862700e2) (w 0x12842e581f303a5 0x15e415f85ff033a 0x11a41168771043e 0x3f405680730c4e)) (q (w 0x15d40b087930a7e 0xb5403880830a92 0x1952140c00b05c6 0x884140856f018e) (w 0x14fc23482e305aa 0x15d40b080730f26 0xa0603880830a92 0x182c1fc845f0af1))) (q (q (w 0x8b416a82dd0856 0xc9c0f6856f0efa 0xe041c181d3072a 0x177428285cb0a2e) (w 0x18e40ce84a50942 0x15d40b082810aee 0x11a423280fd04fe 0x152403987930a7e)) (q (w 0x93c30c83030106 0x2b418382610ae2 0x1c403e80810012 0xcaa13fc00b0c4e) (w 0xae425c8597068e 0x62c0bd81fd0636 0x9fc2a881eb03ce 0xc0c30c82610062)))) (q (q (q (w 0x20c0568627060e 0x1c403e80810012 0xfec191427f8016 0x117c0ce85790942) (w 0xd841d885770c72 0x1cc234834b0772 0xb4c14980830a92 0xa74197857500e2)) (q (w 0x189c13f8297043e 0x31c30a42818016 0x10f41b942fd88d2 0xd2c14083b90432) (w 0x15c419782fd0ade 0x63406981e70216 0x2e405d818b0312 0x1e4c29f815702f6))) (q (q (w 0x20c2a480ad00e6 0xa4c03e80810012 0x15d403882d3059e 0x2c313827f053a) (w 0x7f425a857881a7 0x7b423284a10bca 0x7fc1b280bc8503 0x146421443238622)) (q (w 0xc8c2bc83fb096a 0x67c05f834b069a 0x11942bb86390502 0xc240f6862708d2) (w 0xd96107843c8647 0x15ba1c7c4590915 0x18e419182810c8e 0x1e4c29f84690aee)))))) (q (q (q (q (q (w 0xc141c783650612 0x42c0188105065e 0x1cc06981eb03ca 0x240418549015a) (w 0xb4c167807d0102 0xa742ba829700e2 0x34e005862704fe 0xcc1898205006d)) (q (w 0x74c25a80f70af2 0x67425085cb0bca 0xe3c1b285770c72 0x11a4232830905ee) (w 0x15d40b081ed0c4e 0xfe41b242818a92 0x184c0ce83e50c72 0x3f40e984af0b92))) (q (q (w 0xa0418282610ae2 0x14fc313846903da 0x15d40b082930f26 0xd840d342818a92) (w 0x11243778578834f 0xe040e983e5072a 0x128428285cb0c56 0x69c31c819d094a)) (q (w 0xcbc07e82fd0ade 0x96c130821f0ae2 0x14fc2348305049e 0x2405680730f26) (w 0xb3c149807d0102 0x15440b0829705a6 0x9fc14e857501a6 0x1c404185490c4e)))) (q (q (q (w 0x49c01941a78016 0xbf40ea4127823a 0x1e4c29f85710762 0xf941fd85790626) (w 0x18e40ce84a10c56 0x584149846900e6 0x20c2a480d30aa2 0x49c14e85750aee)) (q (w 0x189c13f81a705ee 0x1f400580810012 0xca17ec071015a 0x49c17e8389006e) (w 0xb3c14b828108be 0x2b403e80810012 0x15e418983f905ee 0x128431583e507f6))) (q (q (w 0x11a40398639033a 0x34c2a881610526 0x15dc03880830a92 0x189c13f829d0aea) (w 0xf9217ec1a70016 0x1724309819d0dd6 0x1dfc0e9432388d2 0x86413b803301ee)) (q (w 0x15ba13bc4690636 0x6d4063844106c2 0x14fc234819d0342 0x72c05e43658f26) (w 0x1a4422f8127076b 0x18ac1f283f9087a 0x9dc18883650942 0xbdc17e8323095e))))) (q (q (q (q (w 0x15440b08281034e 0xa7414b857501a6 0x189c13f8293059e 0x20c2a480ad00e6) (w 0x1c403e80810012 0x10dc1ed400b8016 0x15cc16b80718aee 0xe5c14983fb0362)) (q (w 0xf8c0a180bf072a 0x4c409a837f07ce 0x12bc2e785050c26 0xe423481d30962) (w 0x14fc07e800b0162 0xaf2069c1f30f26 0x34c0ab87ad0022 0xc9c00580b10f26))) (q (q (w 0x58432040d38ade 0x7cc06985490c96 0x2c01c846901fa 0x34e2b787930a7e) (w 0x18ac1c1861107cd 0xc9c32584950cda 0x1de430c831a834f 0x62c0bd829f0cca)) (q (w 0x69c07b81eb03ce 0x2c05780390a92 0x189c2ba87930a7e 0xb5c009878a84ef) (w 0x1adc05e427f85b6 0x15dc2b981fb041e 0xc1418484b50d0a 0x2bc23280090056)))) (q (q (q (w 0x15e406985510016 0x6c2140c1ed0c4e 0x122c1408011041e 0x7ac0f3816f02ca) (w 0x9dc3138297015e 0x149c2bc80d30aa2 0x9fc14983e70a62 0x15bc193800b0162)) (q (w 0x71c2bb42818aea 0xc8e23284b505fb 0xc8c224842b00e1 0xb640da830905ba) (w 0x4c0d883050ae6 0x46405f824f072e 0xe0c1bf8009023a 0x3dc0148111026a))) (q (q (w 0x141428b85270502 0x144c28785310936 0x11a4232827707ce 0x1e4c29f80af0072) (w 0x2c413f829f0526 0x15bc19383750016 0x15e42ba80d30aa2 0xa429540718c4e)) (q (w 0x1c40ab81eb03ca 0x1e4c2ba80d30aa2 0xdd42bc800b015e 0xf7c114843a80e3) (w 0xc14184844f041e 0x9f430582e304b2 0x125424b85e50b42 0x152416e80c70c96))))))) (q (q (q (q (q (q (w 0x4400981b305b2 0xa40f6848b0012 0x55c0f581e501ee 0x14fc057803908ca) (w 0xa7c14b856f0f26 0x1c42b885790aea 0x2c058827f053a 0x8fc19d40d38c4e)) (q (w 0xc2422883a106a2 0x9642b983050372 0xffc20082e3076e 0x9f41f2860b0336) (w 0x18ac2f285a10b92 0x31c3258495092e 0x7940d981ed0a92 0x2bc01c846908ca))) (q (q (w 0xa4c2b787930a7e 0x1c42b885790aea 0x4407b80d3053a 0x2400982d905ba) (w 0x189c13f829f0052 0x1ec2114c00b0162 0x168430582e5076e 0x2e40c4818d092e)) (q (w 0xe42a4817b0c96 0xa7c2b787930a7e 0x1c42b885790aea 0x2c058827f053a) (w 0x15da11fc2dd0c4e 0x6d405e81c90d2a 0x8a411f81b102ca 0x4400982d905ba)))) (q (q (q (w 0x3dc01481070012 0x15d414f829308ca 0xa7403885710af2 0x189c00580b104fe) (w 0xb7428d422981a6 0xedc009857305b2 0x12d4184826f0012 0xf9429885170a4e)) (q (w 0xa4c2b7846507f6 0x34c2bc8575053e 0x15c411481e703da 0x2c413f829d00e2) (w 0x34e00580af0c4e 0x96418282750725 0xb8c2258696847f 0x15dc11fc23f043e))) (q (q (w 0xa5c057822901a6 0xa740388571065a 0x189c00580b104fe 0x1c411f857081a7) (w 0xa5c057829d065a 0x2c058862704fe 0x58431c865880e3 0x1e4c29f8469018e)) (q (w 0x39400887108453 0x15dc1fd822881cb 0x8fe32081348453 0x584114807101ee) (w 0x7cc0728549018e 0x11a42bc80d30aa2 0x15bc3c9853f0072 0xa742ba829f0526))))) (q (q (q (q (w 0x189c00580b104fe 0x34e16e86f880e3 0x15cc1a7822f0676 0x15c425285ab076e) (w 0x15dc31c86250336 0x15bc063803908d2 0x3942a481610a7e 0xa742ba8793053e)) (q (w 0x189c00580b104fe 0x112c27b42298aa2 0x18ac10f82e307ca 0x66c2b884a10632) (w 0x2bc01c84690c4a 0x15bc06382970526 0x3942a481610a7e 0xa742ba8793053e))) (q (q (w 0x189c00580b104fe 0x8be03882290aa2 0x87c171844b0881 0x15c407e81a684b3) (w 0x8bc0da82590632 0x3942a481610452 0x14fc05780390aa2 0xa7c14b856f0f26)) (q (w 0x2c413f829d0aea 0x39631380710016 0x189c18983ad0dbd 0xc141c781e6834f) (w 0x4c004802b0052 0xb8c22582d90872 0xa7c14b80af043e 0x2c058827f053a)))) (q (q (q (w 0xf2a114c0e50c4e 0x1e4c1148319034e 0x189c038800b015e 0x124422f41a781ca) (w 0x8a60f381e50712 0x1c4057810d03fa 0x2c413f81a701ca 0x12442e1410d8016)) (q (w 0x79c0f280290222 0x69c08683b703fa 0x1e4c13f807101ca 0x1c600580b1015e) (w 0x8b43bb40e58772 0x1742086c2db05ae 0x2c0018007051a 0x1eba0d3c0e50ae6))) (q (q (w 0xefc2b8422d88d2 0x1eb411680fd045f 0xa742ba803903e6 0xa7c00481470022) (w 0x2bc0588071021a 0x15cc00581a70c4e 0x9663c9853f01ca 0x5ec1fd82fd0361)) (q (w 0x79c0ab818b07ca 0x14c409880f703d6 0xf4c28384fd0936 0xcbc1cb834b069a) (w 0x9642a883bf0ae2 0xe423484650af2 0x4414e85750526 0xa7c00481470026)))))) (q (q (q (q (q (w 0x2bc0588071021a 0x15cc00581a70c4e 0x3963c9853f01ca 0x9cc377843108b9) (w 0x112c10f8311060a 0x4c008832f0696 0x2407283bf0dfe 0x43414e8297053e)) (q (w 0x2bc3138071034e 0x4ca038c00b0162 0x154406381610d16 0xaf42fe83270a92) (w 0xa8403281470aea 0x15cc33c85710ade 0xe43c9846904ae 0xa4c1e283bb008e))) (q (q (w 0x2c4038828905b6 0xa1400440e58016 0x2c405783c101ca 0x2c03880470086) (w 0x1c617482d68017 0x22072c40907d9 0x69e03f810d80f6 0xc1c03283c50a49)) (q (w 0x2c1e085e284b3 0xa9c15a830484df 0x1c04342738d9e 0x14400042778006) (w 0x13c05a801d011e 0xf401d80c30732 0x140c098812f07a6 0x148428f849b090e)))) (q (q (q (w 0xd3c23484650cba 0x117c1fc851a8003 0x55424b81210b42 0xf3405f80e3025e) (w 0x117c09383b0803b 0x97c183849100a3 0x1fc03d85cd0012 0x6c40d680b1015a)) (q (w 0x18e410a8549003a 0x107c16f8001036a 0xf3412b879308d2 0xf042b88567059a) (w 0x178c2db83c50ade 0x102402840018016 0xc1c18282b5054e 0x1ec2e6800904be))) (q (q (w 0x6c405880ad00fe 0x10240be401d8782 0x1403f845f035e 0x55406b80bb0242) (w 0x71c10a801d01c6 0x1d3c2ba401d878a 0x125c0ab81610b42 0x31c03c812f093e)) (q (w 0x42bb801d0a92 0x15c4195856f01fa 0x7c42bc83c1078a 0x11a40f681f303de) (w 0x95c2db85e30f26 0x2c2b382cd079a 0x17cc2ba405183a2 0xccc24f815702c2))))) (q (q (q (q (w 0x15c4195856f01fa 0x95c2f183c1078a 0x2c2b38079059a 0x4bc2eb844c8503) (w 0x15bc1f780c707f2 0x11a423283c50656 0x15c41cb82cd04ae 0xa7e00585e30782)) (q (w 0x178c175c49f05d5 0x3f416682fd8016 0xa7c2ba431984ae 0x3f418c815702c2) (w 0x95c2f183c10ae2 0x2c2b3807900a2 0x15c2140c2810af2 0xc6607e829f84de))) (q (q (w 0x1752140c2810a91 0x1e4c057804704b2 0x96600585b70bc6 0x96218cc31904ad) (w 0x96600585e3050e 0x15dc191c2df0a35 0x15e41f783f90812 0x15bc1958685054e)) (q (w 0xc1c1e28309056a 0x1ec004825f060a 0x9bc059857100fe 0x16840eb809104b2) (w 0x125424b85cb0bca 0x1194116813102ae 0x95c2db85e308d2 0x1440058567059a)))) (q (q (q (w 0x222116c3190502 0x122424280ab009a 0x22a026c495092e 0x167c16f84270f46) (w 0x2fc0d681c70aee 0x1ac0bf804d025e 0xb3412b846908ca 0xa04028800b0ace)) (q (w 0x1360ab822d0632 0x2f42bb81150001 0x83c0e281c70b7a 0x85422c82068003) (w 0x6b406b80b701c6 0xfbc1fc804d0002 0x7443c9815708fa 0xf1419583190502))) (q (q (w 0xc2400585e30782 0x43c01b85d88003 0x2c2db85d30f26 0x15dc1fc8322806f) (w 0x814093801d08be 0x1a142bc85cd006e 0x12bc2d385a10a4e 0xad4153800103a6)) (q (w 0xc1418380090612 0x1cc056807f00f6 0x16dc3c9846908ca 0x1440e88567079a) (w 0x8b401c83190502 0xf142b783c10ae2 0x15da000c00b0bc6 0x6c40da81c70d06))))))))) (q (q (q (q (q (q (q (q (w 0x173c2d0812f017e 0x2440eb84b1095e 0xf142b780010166 0xb3412b85e308d2) (w 0xa04028800b0ace 0x611680390632 0x4bc0e980bf0e99 0x1e1a00ec49b0902)) (q (w 0xde0d881ad00fe 0x2440d786890219 0x172c0e981d702ae 0xdc05f812f092a) (w 0x144166825708d2 0x412f83190502 0x13600585e30b6e 0x13c314806b011d))) (q (q (w 0xe0406180530736 0x13c409781d303ae 0x145c24d84870902 0x15dc16f865d0a42) (w 0x15bc02681b5038e 0x93c12e8571078a 0x8b401e803b0002 0x16dc2f184690632)) (q (w 0x2c2b382cd04ae 0x1132000c28100a2 0x1940d7404d8a32 0xdc34487610012) (w 0x178c182830304be 0x16dc00085510146 0x6a4059404f8016 0x4cc07b803903d6)))) (q (q (q (w 0xa9a028c0bf025e 0x5c412f86cf056a 0x6c40d6803700f6 0x8541e286b080d7) (w 0x1a1414f408983fa 0x1e4c23280890af2 0x12542f286890612 0x178c027806b00a2)) (q (w 0x42a885b70146 0x11a412b82cd0016 0x6a42e880b280a3 0x1440f681e502de) (w 0x174c027806b0d12 0x42a880a30bc6 0x2ca027c00b0b6e 0x178c0b781a50c9e))) (q (q (w 0x14600585b70146 0x13c028820f03c9 0x16dc00085510146 0x3dc17e404f8016) (w 0x83c0f281e702ae 0xb3412b80b300e6 0x16dc00085510146 0x14602785490016)) (q (w 0x1ae0328287060d 0x42a880a303ca 0x178c02385d10b6e 0x83c044c00b0ba6) (w 0x28c035405180a2 0x17442db80010aa2 0x2c2e985e3008e 0x46c1e0811080d7))))) (q (q (q (q (w 0x10c044806b03d6 0x154405185e30f26 0x10e00585b70002 0x7ac08d82770221) (w 0xbca035c0a30166 0x3d41cb836d05ce 0x2f42bc833309d2 0x7f4108856f0656)) (q (w 0x5400683c50906 0x62c0bd82770f0e 0x7b4035805d03b6 0x95c2f1879308ca) (w 0x1440278549059a 0x2cc039826f0ae2 0x42a880a30086 0xbaa028c00b0b6e))) (q (q (w 0x7940f3815701ee 0x10c059807300a2 0x1544051804f0a92 0x16dc2f182cd0002) (w 0x62b982570016 0x1dc2021c0c70add 0x190a027c21f0536 0x35c05c80b701c6)) (q (w 0x1460d781ad00fe 0x2c2f183bb0001 0x2e09480bc8003 0x8f2035c3970899) (w 0xc9c1f14089848e 0x23e20486ac8117 0x62c1c981db02ed 0xea422e845f04e2)))) (q (q (q (w 0xbdc0ed83928157 0x198a07ac45d08be 0x774182410d88b6 0xe1c1c4810d08c2) (w 0x147421d85c101ea 0x2ac10f82e30496 0x10241f783ed00ca 0x80422f40ab8ed2)) (q (w 0x17040c480bd0756 0x194055843d0d22 0x2ae20483ef07da 0x4d207ac2370035) (w 0x31c2ef410d8932 0x10e0218548821f 0x79a093c20d0a91 0x19d4235417f8146))) (q (q (w 0x8de0a685e8845b 0xaa211ec20d0a79 0x106212cc2f9056a 0x10a212ec45f057e) (w 0x134214426f8c62 0x1361cb834f08ce 0xa061f786a50b79 0x1c4a143c18f03c5)) (q (w 0x97610083ab04ba 0xa9214dc2010e2d 0x19f420c429f856a 0x9d41de83b0859b) (w 0x170c230845f0222 0xec41de811085d7 0x87415f8463023a 0x62414342fd85d6)))))) (q (q (q (q (q (w 0xb361668416850f 0x82c18cc5ef0aa1 0xdc2191c7930a7e 0x4fc0d9432d8896) (w 0x24024827f00ca 0xc8c24e80830082 0x4fe146854e8093 0x14fa024c3c70091)) (q (w 0x124191c5510416 0xb6c15d879a8093 0x7c14e83ed05ae 0xc02280b30152) (w 0x1544105853f000a 0x12400280830e22 0x1140678322808b 0xb9407840458092))) (q (q (w 0x112024c2d90036 0x8242a44045838e 0xf2409f40f1808a 0x151411e83bd0aae) (w 0x1e02022c0f1008a 0xb5a078c4e70032 0x1864131406780ce 0xf243c8413f860e)) (q (w 0xa400980088413 0x2427381b2847b 0x8f424e809f03be 0x19a11ec08305b6) (w 0x20c11e809b02de 0x49e093853e80cf 0x14fa11ec793038e 0x4c0594263841a)))) (q (q (q (w 0xcce0bd81e48647 0xd963c3804b0165 0x1e12191c0810645 0xaa4038437580fa) (w 0x79a038c219043a 0x114004809f020a 0x18741994387841e 0x7140e080bc8667)) (q (w 0x1e4c1c38127071f 0x26c0b781e4870f 0x1e4c0228387024e 0xe441954387841e) (w 0x78c14080d10727 0x18ba1d4c17102b2 0xb640ab829305ba 0x5fc19181e500ce))) (q (q (w 0xfec0da84670146 0x1e4c09383a90aea 0x11410783870102 0xf7e2bc823d0aee) (w 0x55c26a861307c9 0x6404881b305de 0xaa415982d90646 0x20400284690526)) (q (w 0x10ac1ca861e882f 0x1af403382dd0252 0x15a43048035082e 0x15d41fd83df00e2) (w 0x7140e083a9017a 0x119c2bb8579024e 0x8f43c98045036a 0x14001820f0426))))) (q (q (q (q (w 0x1182033c3870102 0x91c33082e90572 0x139c35e82db02b2 0x2f408e86de80e3) (w 0x5c410c81e3062a 0x1415982a905d2 0x96424884608753 0xc8c00c81590366)) (q (w 0x70403883a905b2 0x49c0408005038a 0xe1c107823d0f26 0xbaa038c04500ce) (w 0x79416d82290922 0x1c4051817f0646 0xe1c001808100ce 0x11611e8045041e))) (q (q (w 0x19e1db83b90655 0xec2038c40908bd 0x8a622f846104ea 0x10ec21e824b0d95) (w 0x86c3658440847b 0xbae11e841b0576 0x852191c34f07a5 0xd9c1ed438783fa)) (q (w 0xf6c1dc837086cf 0xea60e6838686e3 0xbc21efc153070d 0x18dc19b441784a6) (w 0x3cc12583728857 0x3f41bf40f3886e 0x10de0e3872286e7 0x6b221fc5f90af1)))) (q (q (q (w 0xf141b74449838e 0x16b429b444b8776 0x71c220444f864e 0x11a616f857688cb) (w 0x159a23bc06502f9 0x6340d6447d88d2 0x121e284844c890b 0x122616a82490d81)) (q (w 0x852245c6e30671 0xf9a249c14b040a 0x127e14a874b0e8a 0x1b62256c5ef0939) (w 0x18c12c44bf859e 0x135616f856684b3 0x1a1225ac46d0969 0xc743a544db88de))) (q (q (w 0x97605d825c89c3 0x1a72272c4710b65 0x11bc17944e788da 0x76105801c85e7) (w 0x178226fc31f09bd 0x4741d844e98642 0x64e0c982148763 0x99227ac60f0e45)) (q (w 0xfba17dc02f05f6 0x193227bc6a5083a 0xc9c19c44ff8072 0x144e30782148a13) (w 0x85228cc3bd0a7d 0x146228ec1c10406 0x70410a45218416 0x14ae112833a8a4b))))))) (q (q (q (q (q (q (w 0x35a298c06102f9 0xb6229ec17d000a 0x3c0d845458476 0x6bc0c685308a9f) (w 0x82429f45318166 0x82e290820b0413 0x14862c1834f0b29 0x13e02783110d41)) (q (w 0x10ea2d3c35f0875 0x33c00445ad87b2 0x6340d745b3806e 0x13842b345b78876) (w 0xe0a270c5750ad2 0x1140d745cd84a6 0x175615b82d68ba7 0x79221bc151086d))) (q (q (w 0x148c0f2405b80b6 0x148e0fc80bb0c0e 0xa022ebc1530ce5 0x33419545d982e2) (w 0xb3438f45dd89ee 0xd341ed45df875e 0xc9c245844c8bc3 0xe82245c467072e)) (q (w 0x38c38643a18522 0xd409445e38e4a 0x5040d181e2806b 0x17a6148848c8253) (w 0x1c8a2fcc1650179 0xfec2c545fd8296 0xc2c2b645ff8b1e 0x181c09b82148adb)))) (q (q (q (w 0xd3c214460783f2 0x184614e83ec8c17 0x78a30ac29d0d79 0x540d7461d82e2) (w 0x6ba30fc1710e1a 0x189600a80cb0bf2 0x9ba313c2cd08bd 0x91c279426f88ce)) (q (w 0x972279c2d705b6 0x9760fd81070c3a 0x1062316c2f90549 0x18be11486270e92) (w 0x106a008c0110a9d 0x122a20dc17102ca 0x189a245c3fb069e 0xf8a2a7c62f0242))) (q (q (w 0x3342fc46318e56 0x85231ac1af0362 0x14a425a463783b6 0x1d64232446d88da) (w 0x1102294c369096b 0xd8c320c43b0eae 0x1e42d24643839a 0x10ea16fc1bb05be)) (q (w 0x121c1f145a5839a 0x10ec2d283b4890f 0x70c0e480bc876b 0x191e1c481108b4b) (w 0x642325c1ff03c9 0x2f2327c02d0062 0x31c2a34653838a 0x20c17345478ac2))))) (q (q (q (q (w 0xf8c285812e8ac3 0x10ec20a80bc8a17 0x1afc10a815107b2 0x80c10280bc8cab) (w 0xf6a32cc6550caf 0x19541b4843b08ae 0x10ea32ac65902a6 0x3f433346598812)) (q (w 0x94c2b4465d8416 0x83c32a465f8abe 0x1c9c219845e8cc7 0x66a331c6550cc6) (w 0x199606383730cde 0x7340e583af0179 0xc9c33246558caa 0x78a332c161041a))) (q (q (w 0xabc277466783fa 0x904070835d04d6 0xcf41c183e707c6 0x3f4332812f0672) (w 0x14142d585cf064e 0x66c250862b094a 0x38610680c702c2 0xd2120c1fd08bd)) (q (w 0x195433140358226 0x8ae105822a8227 0x11aa135c5c90981 0x13cc181435d8746) (w 0x165a1d1c29d0c32 0x1222124c2490496 0xd0402e800904be 0x12e430a859707e2)))) (q (q (q (w 0x92410f8739057e 0xc0c30c83a30322 0x11bc29b4191853a 0x5b437b42498416) (w 0x1286083861c8913 0x2e01480270015 0x9e0fd81050c39 0xbc2260c17107e1)) (q (w 0x16c4214447f88fe 0x16c62fc81ac89df 0x168a30ac50506fd 0x185412446558416) (w 0x1b942354663872e 0x19a61aa83388ccb 0x19be1fb86a50549 0xde6228837905e1))) (q (q (w 0x19ce20681cb0879 0x19d6000847d0a5d 0x66a33cc40908c1 0x1bec22644d389a6) (w 0x3f4116467b86e6 0x19f60ab822d8416 0xed2194c3290155 0x3f40e943b586c6)) (q (w 0x74c02981628d07 0x198a029c20b03ae 0x6341754163864e 0x92c39442eb847a) (w 0x1bda331c48f0cb2 0x13ec1d2468582d2 0x62c0c781ac874b 0x88e111833689f7)))))) (q (q (q (q (q (w 0x1d72335c2530cd5 0x89432846898192 0x1a2e23785728ca3 0x10ec15c824b05cd) (w 0x894227468f887a 0xd7c220444f818e 0x1a562fc86c28d27 0x1a5e05e85f90c95)) (q (w 0x8ea2a1c5430b0d 0x80425046998006 0x188e31181a08d3b 0x15c220dc41b0879) (w 0x2fc1ae46a18cbe 0x14ae063852a8d5b 0x10ea35bc40d0875 0xc5423143e987d2))) (q (q (w 0x1b2e06385088d7f 0x7f431781530179 0x1b3e10285de8c5f 0x154c2ab860b0ab5) (w 0x2ec10182288c17 0x1b860ca83ee8db3 0x1b8e2ab80fd0b09 0xe1a11fc0fd047d)) (q (w 0x54410a46e581de 0x13ee27d875c8dd7 0x1964247824b0895 0x1da41b682e68897) (w 0x19e21b6c659091e 0x1bbe204868f0cae 0x1282367c0bb0d9d 0x643c646f383f6)))) (q (q (q (w 0xfda37cc1b105b6 0xfa237dc4490692 0xd0c2cb43e9867e 0xb441a5434388ca) (w 0x18441a184310352 0xb4614e86fb07d2 0x1a8a1a1c7690d99 0xfa62de821d057e)) (q (w 0x10c605c85dd0d8d 0x17642cbc3490655 0x5c40d78159038e 0xc0612783008b7b) (w 0x161c2a181630b19 0x156c2ca85910b02 0x71c21b869482c7 0x1b0c1bb85f88a87))) (q (q (w 0x1a560b285228bbb 0x71c34a83450969 0x3cc1a546cd877e 0x41400482350dfe) (w 0x7940f3816f0346 0x71405c852881e7 0x14a610286ea8347 0x1bae1d7815107b5)) (q (w 0xcb40338685017a 0xf7a196c3b90226 0xb4425f43df838a 0xcfc37781b107da) (w 0x19642478363068a 0x1d5411442d18812 0x123c25f83ec8df7 0x81439846ff8812))))) (q (q (q (q (w 0xb6c12382e88e27 0x102411e472785ae 0x86413285ae8e53 0xc119877505d2) (w 0x9960d982bd0467 0x6b436180e30429 0xeac1668712857b 0x175420c42cd840a)) (q (w 0x187c00443ab8cc2 0x1a6c05e86ed038a 0xf2c37983910d0a 0x18740b881e5005a) (w 0x38c2fc441983fa 0x16be1c381af0362 0x1ab22eac1a30a85 0x4840aa466181fa))) (q (q (w 0x19b40ab867a82ab 0x168c299822d0a4e 0x1ab61af84648cf7 0x6563af81950e1d) (w 0x1d7206bc01901ad 0x22a29ec6c30a7a 0x22e2c585850bfe 0x15fc2bd83fb00d5)) (q (w 0x2f2035c57d0b06 0x5c41df85eb0d2a 0x1aca2bdc70d019a 0xd2427b457f872e) (w 0xefc0b8870d0d2a 0x2401380bc8d67 0x5c41df84310a46 0x148e0c685ac804f)))) (q (q (q (w 0x65625a81950875 0x16b600480d1006d 0xf6a395c0470795 0x1cb617382190766) (w 0x11242f183690bce 0x20c0e38543086e 0x19c2de84f70d4a 0x5c41dc83b70d2a)) (q (w 0x17561dc85d48e63 0x174a138c27105f5 0x82c0eb42fb8106 0x76610581d883af) (w 0x16e20e9c20b03a5 0x44c36745b98416 0xb3605d82cc8ba7 0x16a2dbc1c30b6d))) (q (q (w 0x2e4321405b80ba 0xc8e23883228c87 0x177a0d1c1130345 0x82c23f45df8176) (w 0x43e106810e88ff 0x113a332c20b0cc9 0x83431143218642 0x12d60e384b4889f)) (q (w 0x1a0a18fc31f082d 0x70430344178416 0xc7618e849e8c0f 0x9ca190c20d0641) (w 0x9d41ed449f8056 0xa5e14b83050636 0x1abc018828b0795 0x102c17382470012)))))))) (q (q (q (q (q (q (q (w 0x187c2f3857b047a 0x7940fd81eb0e1a 0xe4c27b424782e2 0x7ac0fc82470d66) (w 0x1b7405880ad03ca 0x16f2123c171035e 0x83c25081e5015a 0x91e0b88247071e)) (q (w 0xc1639181190905 0xe4e32186cd0b61 0x22e2c6808b0af9 0x1c9404f86af0861) (w 0x187c0b880270012 0x3c425640278dba 0x3c604180af0146 0x5bc079872b0011))) (q (q (w 0x79c0f286db0052 0x1afa079c49d0106 0x42c01883b1060e 0x104c1738219006e) (w 0x3bc21d84410ce2 0xc1405e816f01c6 0xe1c0fe86fd03ca 0x47405e410b8226)) (q (w 0x12863af854e8763 0x15ee22f818d0d85 0x16c6101875f0a49 0x6cc33783910b2d) (w 0x79405680a30136 0x6ce0fe81710c3a 0xdb436483850655 0xb4420486ef0d1e)))) (q (q (q (w 0xdb608c811085a3 0x9d4079825909e5 0x189c1978461042a 0x16c404183ab0942) (w 0x8cc1e540f383fa 0x28c04d800901a2 0x18740f2802d05fa 0x7f4079817102b2)) (q (w 0x194c2d742338106 0x2dc19685de85fb 0xedc0fe869505fa 0x6bc23b86f885fb) (w 0x1a21c8c653070b 0x80c29281af07ae 0xeec2e983910382 0x3c4182406985fa))) (q (q (w 0x6c40d785af02de 0xe5c2b840f18106 0x157c19183c10757 0x109c28f828d0a06) (w 0x1e3a23bc59f0ade 0xd6422644f3878a 0x16842f2830d084e 0x14d4299846d037a)) (q (w 0xfec10581f309ce 0x13cc23b857686b3 0x15e41fd812b0b32 0x159c23485750aee) (w 0x6fc1d044778ae6 0x10bc1e984050806 0xe5c33d43a1884e 0x8bc202c20b03e6))))) (q (q (q (q (w 0x140c2d083a10b3e 0x154410582490a6a 0x15cc2cc8477048e 0x159c23485770256) (w 0x9cc32f422f8af2 0x132c2618283049e 0x157c01f82250592 0x1ec00485670776)) (q (w 0x15c403980ad00fe 0x197c274442f876e 0xb1223bc55f0ad2 0x1c24f44cb898e) (w 0x2cc2658293027e 0xfc11284770146 0xc9c2b383bb0abe 0xedc21785750ae2))) (q (q (w 0x45c0e9442f8ade 0x1914361835502ae 0xc3c1868427089a 0x149c0da81bd0902) (w 0x139c235846d0a2e 0x154410581f30caa 0xfec095856f085e 0x15dc1dc85790aea)) (q (w 0x45e117856708d2 0xee4033828100a1 0x15440f9822d02ae 0x45c1db87310ae2) (w 0x45e0958579045e 0xe242d780ad03cd 0x189c1c384a10242 0x167a117c5b103fa)))) (q (q (q (w 0x8bc0da85bf09e6 0x15dc0fe8627072a 0x15cc2cc85b108d2 0x15c41cd80b4845f) (w 0x6fc1fe83c1091a 0x157c1478291037a 0xf4c1468741084e 0x14dc28185350b42)) (q (w 0xfc1e2855e837b 0x167c1df85710b72 0x82c235849b037a 0x15cc2cc822f0aa2) (w 0x15d423485770256 0x8be0e28386837b 0x177c34a83df0179 0x50c2f0428183fa))) (q (q (w 0xfc11285b9066e 0xa461dd855e851f 0xc9c1bf8395051e 0x11ac24d80fd0ace) (w 0x14cc336853504fa 0x15d41db85710416 0xedc140855103aa 0x45c2b3812b037a)) (q (w 0x117c0f68052837b 0x1d041fc83950736 0x167c27280c30646 0xfc2af83c50ade) (w 0x13f42e784810b72 0xd742d1853708d6 0x14e105857701fa 0x15c4061c3c10f1d)))))) (q (q (q (q (q (w 0x14e095859900a6 0xfb40da83f90ce9 0x2fc03982930362 0x132409a82c9058a) (w 0x89429b85350b9e 0x157c2b780fd007e 0xeec1dc80670ae2 0x82c0298573076e)) (q (w 0x6f41ee81b30aa2 0x15dc2b38469022e 0x18bc11740538332 0x189c37e83b1023a) (w 0xefc2b7411783fa 0x4b419c41bd8ae2 0xc12096c32706fe 0xd141c98037013e))) (q (q (w 0x168c096856f038e 0xf4c27e84e309e2 0x6541cb8599069a 0x15e40e385d50ae6) (w 0x6562b8812b0aea 0x166402883b90ae5 0x11ac116801d02ae 0x154410581f301fa)) (q (w 0x15e402981c7032a 0x1e420cac5710256 0xa061db822f8782 0x9c41454195832a) (w 0x48400c83cb0dbe 0x27c2d781b10b5a 0x2b405783190136 0x71c1c381d10216)))) (q (q (q (w 0x82c33040198226 0x15c400c85510eba 0x15cc2cc85b1038e 0x4ac02981950226) (w 0x65408985730186 0x1cc4123401980a6 0x55c1dc80508187 0x4ac202822d0ae6)) (q (w 0x15442bc81f3038e 0x6406182810ae2 0x64168812b00a6 0x1b8a00cc053038e) (w 0x4b42d14051828e 0xc8c27e84e309e2 0x18242364053872e 0x30e2bb85750af2))) (q (q (w 0x42e05c80ef0969 0x4b62b8822d0aa1 0x65626a859f0e81 0x502123c14d0a7d) (w 0x6b40d881db0162 0x2e429f80c90eba 0x71400c8247042a 0x2fc3a68486848f)) (q (w 0x122c1fd8397064e 0xc8c280851a851f 0xc36105855085a3 0x15bc1cb83fb05a1) (w 0x15e42ba85730ae2 0x15dc10a847d0286 0x55c08181e285a3 0xc9c105826f0aa2))))) (q (q (q (q (w 0x15bc1fd84e70b3e 0x15e42ba85730ae2 0x11f40e081b5017a 0x14fc12382d10aee) (w 0x6429f83c70032 0xb4600c853f0786 0xc3e0fc81fb0179 0x15d42b983590aa1)) (q (w 0x15dc23e830f0af2 0x6428c82d1048e 0x13dc303870c848f 0x14fc00f85d905a3) (w 0x8dc29f434582e2 0x5a409d81ac86ab 0x64123853f06aa 0x6542b943558426))) (q (q (w 0x6d42a8820b0aee 0xd5400c8345042a 0xd141864355848e 0x17a2123c2470032) (w 0x136c0a480b504da 0x13f42b883a1037e 0x100c2d185170a4e 0x65427281850af2)) (q (w 0x15dc23e81ed069e 0xf0c12385730ade 0xf1c1aa80190a7e 0x1b0a05ac0190a7e) (w 0x5c42ec83bd0862 0x14620a4c3b70656 0x14a05ac0b50032 0x15dc2bc85710b3e)))) (q (q (q (w 0x14e2ba85730ade 0x15ca0c2c6d50359 0x14fc02981958b32 0x13ba0dfc22f00a7) (w 0x15dc2bc83fb0b3e 0x13da123c5750ae6 0x9b60b8832b0d2a 0x9a1a2c1470af9)) (q (w 0x6fc13686f3071e 0x33c02084ac804f 0x1140b781b10b66 0x2f2020c08305f6) (w 0x6bc0d881650192 0x6d412340cf8bfa 0x2d40208083019e 0x5c41684041804e))) (q (q (w 0xf0c19580410bb2 0x38c29e4027804e 0x4ec38840418eba 0x8dc05a81670106) (w 0x20c0d7413b804e 0x2d4029813b02cf 0x6fe1e485648277 0x155c2aa828f0aa5)) (q (w 0xcea136c20b0ab2 0x2fc0d480650de2 0x5f60c5875d02fa 0x14d413e834f02ce) (w 0x19a20b3c1ed04da 0x11d40d682ad017e 0xe7c193815702ba 0x155c236844d073a))))))) (q (q (q (q (w 0x162c2ff85850116 0x18ac13e806b02ce 0x168c29985350a4e 0x612035c1ed04da) (w 0x82c29a827d02fa 0x160c290855d064e 0x22e2c9858f0b12 0xce41a983510b51)) (q (w 0x9a407d84fb017e 0x11441bf840107fe 0x149c2d58505089a 0x19541248397064e) (w 0x16342c0855b0b0e 0x7b4045806b0b22 0x4ec05a8027042a 0x374012810080d7))) (q (q (w 0xce41be837f0646 0x60427184f10a06 0x182c13785170a3e 0xe5c193804d022a) (w 0x154c05e83fb069e 0x15742ac85570aaa 0x14c09582470416 0x6d401381c1038a)) (q (w 0x10042d4402580d6 0x1d8c22682690562 0xe5c1a9835103e6 0x19542938115064e) (w 0x6fa026c2490a0a 0xdf4026833704f6 0xe5c19385ab0a0a 0x161c0b180bd0492)))) (q (q (w 0x16542c685810ab6 0x7040e280250b22 0xc32012c02700d6 0x182426d404d804e) (w 0x11341fc861103da 0xc8c0a1821503da 0x15e42b880b5072e 0x1342d184fd0a4e)) (w 0x1362b780250656 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95),(5,71333560143779537324466315),(8,101167351849095),(12,963870934161932335),(14,1072111691360620170398830813226),(15,1859759),(16,70125077064037075755778182),(18,5111781311528574073260271868051550),(19,623996742056120851669489549406),(26,4787228084062333391904306187575434),(27,101167352037514),(32,599232499111769452597506089134),(33,126456051392551),(34,14429921343),(36,616559126632667573607482900615),(38,343045836792533033897951935915495481286750),(39,9335146996416430424203),(40,8855491099951259574315),(45,103366643605651),(51,1974499),(52,5132063721132262619149721692127382),(54,17833685210871661313736710),(56,1139547611231781052),(68,1035947225669755014),(70,136355885326525),(71,9335174031210079281335),(78,120410952851598),(85,9335174031210683580598),(90,9298276023517228040286),(97,76171477310773160843919420),(103,842274297670394006),(105,118207567044679),(106,1035929631336022183),(107,1035937327380496551),(111,891425031574052344718489616454),(112,2434173912501107104681488659439663),(114,1139547611231699154),(115,8560262138234951508135),(120,9335142490616907628727),(121,5132063721132225743675973051015342),(122,4665484109443757495728421985124487),(127,32340684347767820887670790),(133,9298280542510018601129),(134,38689094494803009225408526),(135,38689426680315922522431502),(137,16980582641),(139,626472622208496602912635912346),(147,12215238719),(148,465521978879489530049099808910),(150,70729023212763660050382895),(159,8634062630277010899082),(164,76171477315289413982838967),(167,132503769120943),(170,1080994214576505000),(172,1094477526070509718),(175,136905573728361),(191,120409141239978),(200,1094502817254269082),(201,134702792351920),(202,16107552817),(209,1121529364296949929),(211,12282159242),(217,1139544310750339255),(222,868454),(233,1414163272303001642),(234,1974374),(235,1414163272302936090),(236,1414162721943142426),(250,113812742193227),(251,212951077077331703152872120335),(260,1966126),(261,516155),(267,216059672625224),(273,13208337187768711635017),(276,9335151511563211866284),(277,11437499272096421175334),(278,38689574254271261716135983),(279,1966315),(280,1139544860774793404),(281,626472622134709642011228954798),(283,12081045679),(284,977398780709625990),(286,9187577558973266985127),(287,264937908971150434294726705166),(288,139104597409979),(299,46),(300,133055739748507),(302,9335169523209788121261),(305,11677458487),(306,337598992569941680229547826355862196568214),(309,2744631),(312,128657693171867),(313,599229175598864247485581377675),(315,117659959222411),(318,3449191),(319,8486470663288824971407),(320,235),(322,66196621656182437750923407),(323,102816753819818),(328,1974350),(331,5111763977344934680069917537337498),(333,76473487157030168680571050),(335,995415378779332754),(350,8486349051803691532462),(358,1139547061408850093),(367,38690090808156165465628710),(369,136903762043084),(373,623997044361407791257462661287),(377,616559428347343398083389521968),(382,626472622171517546372296720534),(384,990912328638873675),(386,102816686645402),(390,1523775),(391,12685107368),(392,139103053766856),(395,16913244378),(396,10402971706),(398,34760233285634986286137366),(399,12765628834750780792858),(400,316947410622438421332469669935),(401,13577348635934797389872),(404,9335174031210683621558),(406,76473524293730838120824982),(409,73146948904731627220058258),(417,9298276039463033053394),(418,1080990361251618863),(427,8486331036855090684078),(429,1058448728715903115),(430,38689094494803559316799526),(434,7600864798369482096774),(435,1121528814205739184),(438,1053939631262097546),(440,9150670557825929183400),(441,13355929156955920621615),(442,14429642890),(443,132503702012077),(444,517286689427102108695301729244003095109658),(450,4908912641489139218137072927146134),(451,139100771778736),(456,4908912641489139218136522969940118),(465,1094495120403939478),(466,37480832969660159670714408),(468,1139547607473193129),(469,128651249983597),(472,130304208887976),(474,1121530463137398953),(500,623996742240606324399093170361),(515,62476312257366017395436919340032163912),(523,11585037196439035723823),(524,626471110977417104378448765102),(525,623997043402050974995499638963),(533,35063091988392191936053318),(539,1121528810917257389),(543,16913465473),(548,136901480038566),(549,9335174031208804188328),(551,16624574905800796888285198),(562,136904768684215),(565,237503102304318),(566,37783396492988639789695036),(569,1094477526070542490),(570,38689906390261073732845630),(572,68312389450507019835555954),(573,9187577558973267247304),(574,16644751449),(575,232760536037143348928926007322),(576,3547451),(577,102815948423322),(578,1103483076057931942),(580,1139544311555645621),(583,1139547611231617208),(584,136355885244595),(585,139100570378413),(588,166584602312766),(589,3547439),(590,118209782169742),(593,1974378),(596,3547447),(597,7933050325029493072014),(598,968376736503939206),(602,9298280542513306984628),(603,11585118287070851620890),(604,133605831188693),(605,1544791853705740358),(606,837771247530205330),(607,119861331779735),(608,1099011913835569335),(609,3481935),(610,3383639),(611,1544798451580813394),(612,3449175),(614,3514711),(616,3383643),(617,12802319641121342767142),(620,3514715),(621,14020088508102268911676),(622,190773858123838),(623,38689574245281106435366974),(624,12618662937388286410774),(626,36574286196931022201487422),(632,3383659),(633,1892465),(634,1116995524140335277),(635,9298276039463032750258),(637,8929075414271926919334),(639,10334953487),(641,3481969),(642,3481963),(644,13208386729564038815782),(645,2353044269853599608671035514503206),(646,35063092006408789468790858),(649,1116996073896149165),(650,70729097265498520043225243),(652,1974318),(654,139100503318704),(657,9187564017384770920625),(658,103366375415984),(660,139104395657389),(661,108202698242195238399959087),(663,38690090862203211029659704),(664,74055635513298410416554126),(665,228707009282110),(666,230906032537662),(667,233105055793214),(668,235304079048766),(669,8633918497494601515146),(670,599232499111769452597506064552),(673,75264524637584925044097192),(674,69521204589668203077222534),(675,8486430115490425069607),(679,626472622208523650349258932401),(688,977397680795213975),(694,1117012562744901725),(701,5132034006942586749124248197251240),(703,316950433269073898224575283262),(716,11677868081),(717,2548015),(718,2941231),(719,136354877808745),(721,227057741840446),(722,136901614297260),(723,1121530463808970936),(725,3481959),(727,9334894775594703487126),(728,1139542659402473646),(730,91277699689437103546294314),(731,1121523862846480534),(732,11142315338119512449038),(733,1094477525801844870),(736,837771247731761298),(737,139104596893867),(738,1139547611231568050),(739,316949224232528776009641082936),(740,3449143),(741,3416379),(742,13355924648408021327914),(743,3481903),(744,80273946493006),(745,139104463233197),(747,132503769112745),(749,14698111110),(750,72846266976329611840176296),(751,9335169527061702738093),(753,73450729886136926427553966),(754,3416445),(757,102816686686381),(758,139100771729562),(759,12550627462),(760,2580791),(761,1139547611231699122),(762,3416411),(763,1139547611231748312),(764,842273747646120104),(765,16644964481),(766,102816686661805),(768,990912328639307915),(769,13208413754460270542886),(770,128650578813027),(771,842273747780362407),(772,16913219677),(774,113813010628679),(775,136351858475181),(776,1099011914909573335),(777,3449203),(778,1914089222441812010),(779,986406530055766216),(780,120410617782426),(781,41376927422658410936198717563786805270),(782,1094478076094898346),(784,153521491862228812826698629134),(786,6899911046515666509959),(787,9335169527061367193780),(788,1918659564040838266886),(789,3416435),(790,8154424767462272884882),(792,111834825837838182355058738),(793,91277847263391892178780174),(794,8523238036351483216022),(795,842274297401966763),(796,16643465271),(797,2941243),(798,14020628948305098670140),(799,2973999),(800,9298280542513306992820),(803,1067448780742549642),(804,124258908258418),(805,1139513522210095258),(806,10335928343),(807,1094495120404078731),(808,108202661326189092844003375),(809,101717107966124),(811,16980091048),(812,1139547611231748280),(813,1966159),(814,32644945066126123295170586),(815,119860592730187),(817,76473745663680668939780273),(818,4722789854223926640666),(819,139100771729578),(821,109411771653779054783848495),(822,3416427),(823,8966135553199758000274),(825,136905506881717),(827,13892731023),(828,1139547611231649980),(830,54104153276174366415478831),(831,1058466323049865370),(832,139104597278907),(834,1139544311555612853),(835,101167351906355),(836,73146875104243433854066857),(837,16107184253),(838,118211594494102),(840,136905573990569),(841,1121528813870317752),(842,1053945129424298158),(843,9334894775044209442970),(844,1035941177416278155),(845,1094498968359362743),(846,9335147005211651268781),(847,38689094629935189986885658),(848,128657491869771),(849,8634067138824709456076),(850,133605831123122),(851,1135037413930541228),(852,120409141239986),(853,134702725243050),(854,1121528813870317751),(856,1035925232752582790),(858,113809789468811),(859,1121529913448792245),(860,38689094494807957900247062),(861,38690090763120169191923762),(862,118761685926023),(864,8486475169637500305608),(865,8486331036855090659496),(866,13208413754460270772294),(867,100617260703910),(868,1139547611231781084),(869,108203104088588605979025455),(872,38689094629935189986885691),(873,128105722544297),(875,136905573990583),(876,1139544862251368629),(879,139104060407995),(880,1094498966950027442),(882,1139538811380236457),(883,9335174027361318961352),(884,118761685434451),(885,139104396050605),(886,1035943925054292115),(890,1139544311555875029),(891,1139544311555596466),(892,69521167673662056447795350),(893,9335151511563211866289),(894,139100771664026),(895,76473745663672971553079447),(896,1089975025887764626),(897,8929066404872709161106),(898,1094478076094881962),(899,1053958323832209555),(900,70729097265498520244568235),(901,599233709292125307270466224332),(903,136901815623856),(905,139104597401773),(906,1139547609687875765),(907,8929070911221921120426),(908,1121523865061089449),(909,1121523315305275561),(910,9335174031209609765079),(911,1139544862318100653),(912,1094478076094898330),(915,1117010919316668566),(916,76473745663680668939780263),(918,5111763977949877214231997766303916),(919,9187564044322335940742),(922,121510666272969),(923,911199133549168778855748345964),(925,1121529913046393045),(926,1094493471136465043),(927,851282596369686674),(929,1089990971155439762),(931,9335169527061703000269),(936,1139544312226742453),(937,136904768684201),(939,1135041812513890484),(940,76171514204269013099806900),(941,1121523863249158325),(942,8929061902373466046630),(943,131953543487662),(945,14020102025498287898683),(946,120410617757883),(947,102816485294234),(948,133605831155925),(949,1139544860908757171),(950,103366643761299),(951,11585118287072999202863),(953,1103514961828012178),(957,15975159617400802197518),(961,73148055835488931839885447),(963,98416425255046),(964,8966135548799832473746),(966,8486470663288824971398),(967,1687665),(968,1966286),(969,175),(970,1094498968963571890),(971,1094498968963571893),(978,128646820257835),(981,128655343083563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2545691,get4 s2545691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2545691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ca029c3f90c21 0x9c2a8404d809a 0xe5c304876280d7 0x149c21483f90c22) (w 0x1ac10585a30a2e 0x6d4012832b016a 0x15e42b8834f009a 0xf241f4406b8ade)) (q (w 0x15aa045c611053a 0x8b43b781570f2a 0xde433240dd83e6 0x22c2b5830b0132) (w 0x163c0f980dd0a82 0x149c23584810b0a 0x82c29985f50b46 0x2d4026806b0aae))) (q (q (w 0x13601280270656 0x1d8c22680530ad9 0x2d42d1852703e6 0x161c1cb855b0416) (w 0x9402685950b1a 0x9611780270656 0x1a22013c75f0081 0x13cc01240418172)) (q (w 0x7cc06140258ae6 0x92026c5790aa2 0x197c17640538776 0xa5c26c86090ad2) (w 0xc641f0802b0a22 0xa4c3838009095a 0x1be4312815301d2 0x7441bb81b10bba)))) (q (q (q (w 0xedc2b883270106 0xb74374402b8ade 0x6d4022852f08ea 0xfec19380530056) (w 0xedc2b785750ae2 0x15e405a8083004a 0x24414983008057 0x3f425b84750706)) (q (w 0x19b42358481064e 0xc24251820b0a66 0xfec0f9804d08da 0x15e42b785750416) (w 0xac012853f0aa2 0xae01283b90aee 0x15a2026c6870259 0x19940ab80990f2a))) (q (q (w 0x15c40f980fd045a 0x14fc19585510af2 0x940a480b5076e 0xae01283b90056) (w 0xaa020c1c50081 0x14fa012c025077a 0x84c078402b8032 0x194a029c0250056)) (q (w 0xb3402983870a4a 0x940fe802b01e6 0xf0411981b280a7 0x14e01280530832) (w 0x2f4035c3b70d29 0x22e0fe85d70bbe 0x2403f82fd0365 0x7941fb802d0dda))))) (q (q (q (q (w 0xedc0b8861d0656 0x940fe80530116 0xec4057812880a7 0x14940e28627022e) (w 0x6aa045c1fd070e 0x17e43258607015a 0x84c0a5814d0a9e 0x14c01281fd0116)) (q (w 0x2f2045c0530786 0x1bdc09e81030d8e 0xf0c0b8861d0656 0x7f402983bd0116) (w 0x84c0134053804a 0x1b12045c053004f 0xe6412182e103ee 0x171c19385b9051a))) (q (q (w 0x15bc2bb85710646 0x6542a885730aea 0x126c13e85030a7e 0x11423585350a6e) (w 0x641618215036a 0x22e04580530a7e 0x15bc2b8859f0a11 0x2fc13e85730aea)) (q (w 0x83c18684fb0a6a 0xe42045c0530116 0x9c29280b58106 0x6404583c1059a) (w 0x9e01280530a7e 0x22c1e082cd0169 0x80c029853f0032 0x8c2013c025004e)))) (q (q (q (w 0x1c9c14e826507d6 0xf2c19586f50106 0x94013853f0032 0x20c0264027845e) (w 0x83c117853f0032 0x9e029802703da 0x15cc01383c90f1d 0x13604c831e804f)) (q (w 0x175c0d781ed0cf9 0x20c034832d038a 0x641db85710aa2 0x14c29f8027004a) (w 0xaa00cc027077a 0x9400c83bf0466 0x65401f85b8804b 0xf142af846b0936))) (q (q (w 0x6f429f85510416 0xf1c00c8331004a 0x6600c83b90032 0x960f382010d2d) (w 0x9601281050d2d 0xfda013c29907e1 0x1512015c1730546 0x1e34154821b0566)) (q (w 0x1c130827280a7 0x22e0c6876a80d3 0x2d6030806307ed 0x1ad2061c0050f05) (w 0x103c01340dd8142 0x1c0538272804f 0x3c612d82fe814f 0x3ce27c848103ad)))))) (q (q (q (q (q (w 0x29a078c0f10d45 0x1f439e40a784be 0x4060ad862881f7 0xc7a081c0010b45) (w 0x3c16c411789ba 0x127416c823b0026 0x7cc23f400f8106 0x3f412980010132)) (q (w 0x4063810c8027 0x157c08b8570821b 0xa840bb41178002 0x4b602e84bc8253) (w 0x4ee21c834107d9 0xfb41f781cb0251 0xb52094c6d7087a 0xeac2b9413b8276))) (q (q (w 0xb5c0418788827b 0x82c36840fb81f6 0x1a6416c41498002 0x3e00780830152) (w 0x132054c4df0ae1 0x410585330bea 0x53610c87348297 0x8c4101800f02ed)) (q (w 0xfb415083ef0dea 0xc5c0e883b90656 0x52c2af400f829a 0x3ea0a5c5fb0ae2) (w 0x15a207dc2d5068e 0x3e00783090296 0xdc40a5c6d307b5 0x54c0a880bc82b7)))) (q (q (q (w 0x11540a6815b82b6 0xc5c0078411011a 0x23607d86c0801f 0xa4c2af80a90ad1) (w 0xc242fd808d0153 0x53400781d10416 0x2363d2853e801f 0xa4c2b485fb0291)) (q (w 0xedc0a683bf0d82 0xb52007c00f0612 0xd841a0821f056a 0x1c4c038832b04ea) (w 0x4a40e580bd0cae 0x102424784390d22 0x3e18b81d1001e 0x17d42b8804d0abd))) (q (q (w 0x410583090a66 0x2f40a88370809b 0x104433583a501b6 0x7bc26b82310a0a) (w 0x11fc18f81ed03e2 0x197c13382750132 0x15c40a68315011a 0xc241de853f0abe)) (q (w 0xc5c00782b9088a 0x13207dc001079a 0x88a026c0fb0bf6 0x9f41f68407064a) (w 0x14d41fc82af0a2e 0x99c14984e50b46 0xc540a4856f0b3e 0x82c1ee8309077e))))) (q (q (q (q (w 0x15dc15c82dd088a 0x157c1db85730bf6 0x418b800f009a 0x44c3c8400f8ad2) (w 0x150a007c00f062e 0x1262026c46506d2 0x16ec29d40fb8002 0x34404281588253)) (q (w 0x34609e8578810b 0x5c42d280cd0359 0xad415c86c0827b 0x15f4063854c8293) (w 0x576345857882b3 0x14d20b1c00f0aa1 0x2a436041678002 0xef40a485fb05d2))) (q (q (w 0x1e42054c309078e 0x1bec27a41738772 0x56a0bbc1fd0452 0xf2c244831504ea) (w 0xc5c0fe832b0292 0x58c05481730293 0x434f40a9829a 0x5f61db879082b7)) (q (w 0x4e41c340a98152 0x1b041f580450cce 0x5dc37a814d05d2 0x2a41e383bd003e) (w 0x2a4093831702c6 0x3ac331401f82fa 0x11ec15a813a808b 0x9d4171814d0462)))) (q (q (q (w 0x58c08981fd0482 0x7e18b801f0812 0xb6390802d0c39 0xee41de814d0291) (w 0x7c0b180190bf6 0xefc20c40a98002 0x5c43338109076e 0x7c18b81630152)) (q (w 0x80409e80bc8153 0x214004802d03fe 0xb620484c10542 0x169424784bf035d) (w 0x1304016832b0d3a 0x1544204808f02e2 0x3c18b801f0152 0x7e00082c4801f))) (q (q (w 0xbba016c00105e1 0x417640858002 0x2a600082c8811f 0xb1a084c0010595) (w 0x417a41398002 0x4f600082828277 0x1aea0a4c0010d71 0x429741638002)) (q (w 0x606000846a82ef 0x14e20c2c0010a65 0x429b41ab8002 0x6f6000847e8367) (w 0xd720dfc0010459 0x408741ef8002 0x7de00085c6821f 0x62111c0010afd))))))) (q (q (q (q (q (q (w 0xda43a940018002 0xda40e687590033 0x7a116c1130172 0x8c00d42338976) (w 0x8e0b480bc8037 0x1a4211dc0c7089d 0x2640de42438816 0x74c2238372837b)) (q (w 0x16e424a85cb0cda 0x1c5a123c32701fa 0x9261c381fd0396 0xd8c38d82390695) (w 0x70c24285a68473 0x96e04f835a8387 0x8e2130c1030a4d 0xf041384239819a))) (q (q (w 0x1c7424742658516 0xa540ad42678dfe 0x9a6143871682b7 0x119c06381610a15) (w 0x9be263801e84db 0x1a8a138c33f0655 0x37a139c3ad074e 0x143c10b85ab09da)) (q (w 0xf84212824504a2 0x894215826f0a1a 0x93c09e40df864e 0x9604f8024842f) (w 0x9161f1861302cd 0x1132128c4cd0211 0x63c3ad426184c2 0x9ee0e586b684df)))) (q (q (q (w 0x90a141c1cb0429 0x11bc13042438ed2 0x5ea130c3f9072e 0x1054114428780ca) (w 0x1aac22f428d8176 0x1d5c34941ff83fe 0x14540f2428f8b4e 0xfdc05a862c852f)) (q (w 0x18c152429983ca 0xa5a031c2b505f2 0x2ec1db80670dc2 0x14409a416d82da) (w 0x17ec00040518266 0x49422d86a68547 0x10fc2e985fa8553 0x2f40fc8524855b))) (q (q (w 0x82c0938551019a 0xac607e81ee855f 0x1c0528707027d 0xb0e15c8230814b) (w 0xdbc10d824b0835 0xb160b281710c82 0x150a163c6130c61 0x18142b741a38346)) (q (w 0x159c18e85688593 0x18dc0a042cb8aea 0xef40d14141846e 0x5c40d28165051e) (w 0xc414542378226 0x15d416482ca8517 0x20c0b8807302ae 0x963728024851f))))) (q (q (q (q (w 0x3440f6859905e5 0x42c10a85730af2 0x5c42328025058a 0x8dc0d383c9034a) (w 0x961e2828f05ba 0x6940b283050179 0xf2a147c1a7013e 0x6940b280b10282)) (q (w 0xa3c11c82370352 0x5c419781a70006 0x8bc01281418106 0x1a40a04025846e) (w 0x5c404180a7013e 0x1902012c1a7004a 0xbaa034c1c906d2 0x72403481b10c6a))) (q (q (w 0x940b28171017a 0x15440df857080d3 0x15c401f823e814f 0x4c2af41418aa2) (w 0x15442b485710af2 0x2342a840138c12 0x69e1e4855e82cb 0x136404241bf84c6)) (q (w 0xf9c23185110612 0xb242b382950242 0x8540d1857505d6 0xf1406186250ad2) (w 0xf0405181dd02e2 0x55c2af85510632 0x71c10581af0362 0x2b404884670002)))) (q (q (q (w 0x11cc044828a810b 0x2f407486410882 0x7f40fd81f9055e 0x119c00081c70422) (w 0x2c42af800903ca 0x20c2a88025035a 0x71c105807f00f6 0x1fe04284670002)) (q (w 0x442a8816f0ba1 0x21403f80b3035e 0x119c1058001038e 0x157c1e481bf0a92) (w 0x1b7c008826480ff 0x38c09086b101ae 0xac42b84011860a 0x14fc2a885730b32))) (q (q (w 0x1bea042c0bf0782 0x18f439b40898812 0x7cc00e85070a5a 0x15c407e857901a2) (w 0x50c0e385510ae6 0x1d741e080890e1e 0x40e3870f0ebe 0x29a06bc53f010a)) (q (w 0x55c06b81ed0782 0x14fc04280010892 0x21603f81a70abe 0x15442b88039047d) (w 0x6bc0ab80bf0a62 0x157a053c1b10a7e 0x1ca40f680a70782 0x38c0668215047a)))))) (q (q (q (q (q (w 0x71403f81b10192 0x7426784e0814f 0x2b407e82a70606 0x15442b8807b0106) (w 0xb742af83c10b32 0x1c640f684590826 0x14fc10a823d0e52 0x32407180cd01d2)) (q (w 0x760538073038a 0xcac133824305cd 0x123c12583630782 0x743ae855f0cb2) (w 0x15cc0e280b9014e 0x740ae8084803b 0x21200ec0850bf6 0x112c29e407b8bf6))) (q (q (w 0x157c0e385b1078a 0x1b62053c07b003a 0x71c24980bd082a 0x1ec00e80a70786) (w 0x1b0a00ec08502ba 0x10fc000407b8772 0x157c1dd801c810b 0xfe41648244803b)) (q (w 0xd5c37d857502ae 0x157c1e283c10bc6 0x7f400081c70e1e 0x29e03f81a7003a) (w 0x940d880110b5d 0x71c2af83c506ae 0x17ec00e81fd0e1e 0xb12008c1a7014e)))) (q (q (q (w 0x1c3c15e85e30216 0x98411e40a7838e 0x7b40fd8069035a 0x2140e383c5014e) (w 0x15e41e085710ae6 0x74008807f0abe 0x4dc05681e0814f 0x32405e81f90a4a)) (q (w 0x17f40678069035a 0x4404281c7014e 0x940d84011803a 0xa44008401d8892) (w 0xa6417c800e8023 0x8041d784630e42 0x960b886a50d36 0x1d1c35182b70e15))) (q (q (w 0x32605d829a814f 0xc443a386170d45 0x11e02380b2819b 0x5b2067c05b0165) (w 0xc4c3a340d7877a 0x42e10685b481d3 0x3c209bc20b047d 0x1ab402640f18c02)) (q (w 0x5b62378222809b 0x4320b7c47103ed 0x18fc09a410d841a 0xdac1ed41718702) (w 0x108421182328347 0x1174155839501be 0x15c4053870b0592 0x15bc1128279079a))))) (q (q (q (q (w 0x15d421f80e90ace 0x8440d180bc814f 0x2f206fc463040a 0xebc22b81a78bae) (w 0x13c04881d6837f 0x42426780df0902 0x6bc03980cb0012 0x81410780bd035a)) (q (w 0xfac0df846303da 0xee42b782250526 0x11f400f404f8022 0x7b40e984b3099a) (w 0x13c1f7846102ae 0x1a1401583bd02ca 0x8941498551014e 0xcac00885670ade))) (q (q (w 0xee4000843f076e 0xe5404c865c8057 0x118422e855103da 0xcd409e404f8d02) (w 0x14142e6803f026a 0x75c25885cf0986 0x7b42a881650132 0x13c0df84630dbe)) (q (w 0x15c429f86850cbe 0x9e41db83bd00ce 0x21400084670022 0x13e2b483b90ade) (w 0x23404c80f30b99 0x7f405e85510082 0x15c400881ed0406 0x2360a783568083)))) (q (q (q (w 0x2f40e085250116 0xedc16480410bae 0x15a402785d30aea 0x1492020c3b9010a) (w 0x6fc24881c1011a 0x9e4231846104e6 0x39a027c3b90022 0x13ec1b582cf05a6)) (q (w 0x1a8c01580cd070a 0xee4008827901d2 0x81405e820f03fa 0x22e2fd804f0406) (w 0xda015c29d0055 0xc0c07885db0196 0x83c0fe808b0056 0x13c1018205017a))) (q (q (w 0x42fd83b70bf6 0x1042fd402b810a 0x92015c02b0002 0x9e42ef825d0656) (w 0x15ea012c1fd0022 0xc9c3368373072a 0x1a140988575092a 0xedc19581650ae2)) (q (w 0x2e41dc856f03a2 0xfc0a182030382 0x14fc00880850a3a 0xa8c0008467077a) (w 0x10403585508083 0x69a020c2a3077a 0xee404281fd004a 0x1baa012c0410546)))))))) (q (q (q (q (q (q (q (w 0x131428b842d069a 0x159c23e8225003e 0xfe41fb87950526 0x2ca027c2050e3e) (w 0x69401a800b0142 0x15bc0088313009e 0xab410283af02a2 0xedc01583b90656)) (q (w 0x14a40da83bd004a 0x1042bb8001017a 0xdc2000c2a3010a 0xebc000800b829a) (w 0x10401580bd02a2 0x615180850aee 0xd62b4865f0379 0xaa401a81a30621))) (q (q (w 0x42eb815303da 0xedc2a881650ae2 0xa8c04283bd004a 0x9e42bb802b0612) (w 0x196c00840018022 0xecc1ab83da804b 0x44c0e382190772 0x92015c001004a)) (q (w 0xaec2b04035877a 0x134397843b0056 0xedc03481af006a 0x71c00e84370c4a) (w 0x7601280010226 0xfda01ac3b70049 0xac19582e7059e 0x1ec25a80b70772)))) (q (q (q (w 0x10ec232826f0576 0x44c0d780150e5e 0x40e3870f004a 0x540ab8140802b) (w 0x1c3c0f6812b0022 0x2fc2a8820b0002 0xd5a00ac035003a 0x9400081c70772)) (q (w 0x15bc16483388057 0x16dc2ba85a7069a 0xac0d48023031a 0x4cc24b827d006a) (w 0x71c2a8820b007e 0x2fc008812b003a 0x5440a980bd0286 0x560008015004a))) (q (q (w 0x940a881530045 0xcc11282168047 0xee408d81230ade 0x20c05882070ace) (w 0x12c42618037015a 0x8c38781ed082e 0x6c4224815702d2 0xfc00e8551038e)) (q (w 0x5400080250226 0x91c07d40238022 0x70c0a1856f0b72 0x13ec3ae8575042a) (w 0x11240ab81c70046 0xfc00e85510416 0x401281130af2 0x942518011002a))))) (q (q (q (q (w 0xfda000c0250a32 0x1b22008c2a102ea 0x7a00ac679024a 0x11f409c401d844a) (w 0x1e42a5401f899a 0x4f2011c01d0272 0x102434840258986 0xce26181b28057)) (q (w 0x123c015818f0179 0x134c016402b8cf2 0x1a842a485690086 0x4a016c1570122) (w 0x494304802d03ce 0x72c1d881b5017a 0x7ec0f1402d839a 0xec40168013017a))) (q (q (w 0x18a2016c1cd0396 0x66c0d081b700ee 0x3dc07c81eb02ae 0x36c04880970126) (w 0x1344278831f0702 0x10c32f80bd0952 0x15242b885690abe 0x114c103852d0a4e)) (q (w 0x7b4137812507f2 0x182401682150876 0xf2c1ea83d7072a 0xbe418a402d8256) (w 0xd623083ed056a 0x59c1bd827d0ca1 0x894019813d021a 0xae00a802a8067)))) (q (q (q (w 0xea201bc1f90e09 0x10601b80bd008a 0x1af2022c4cd0271 0x4093404d8686) (w 0x152416f8576809f 0x1ae3ca857480d3 0x18e03183eb0d01 0x152403c823b0add)) (q (w 0x14fc05983c50072 0x55c02d87910002 0x3dc2b385ed0666 0x7f408c82150ba6) (w 0x1de3c980010192 0x186a03dc5d30f21 0x10c1648079052a 0xf1400085490ad2))) (q (q (w 0x9e403f853f0146 0x159c2ba807700f6 0x10d421981070f26 0x2ec08e86270b86) (w 0x40648119042a 0x1024289407783fa 0x7f400085c30232 0x15dc0b1854880f7)) (q (w 0x48403885fb024e 0x42b383870a52 0x1ec0f181570f26 0x6a041c1fd00ee) (w 0x53400483470692 0x5fc04f80af015a 0xcac241876d016e 0x19e420480e50e26)))))) (q (q (q (q (q (w 0x78c0318083039e 0x2dc03b807b0906 0x6e0fe80010176 0xca4055838b0081) (w 0x420480710452 0x106089801b03fa 0x15e160805700dd 0x110a031c1cb032d)) (q (w 0xea407580ef0572 0x15c03180bd0462 0x15e0fe81e50d52 0xe3422187650585) (w 0xa1c1d480eb01de 0x90400080bd0e2e 0x1de08981fd0452 0x2e40c48155070d))) (q (q (w 0x44c120805700ee 0x1de33f836480af 0x1dc0a682e70881 0x77c00280070222) (w 0x1de15f8773050e 0xefc1e080f50011 0x26c05780ad029a 0x79414b86a904b6)) (q (w 0x3bc07180ed00ee 0x2f438b83a901d6 0x7f40008057082a 0x15e020801b0f26) (w 0x1e4c00d8389052d 0x15c38a87170dbe 0x1de0fe80410002 0x1dc3b980070c8d)))) (q (q (q (w 0x1a0436f87150e2e 0x7f4000804100ae 0x1a200dc01b0f26 0x10c2b78573069e) (w 0x1532020c5fb0aee 0x10429f405780f2 0x42b3801b0f26 0x1063c98001024e)) (q (w 0x159c034c0790a91 0x89414840778002 0x67c25384cd0152 0x10c2b785490376) (w 0x104027853f0aee 0x42b3801b08fa 0xee400dc0770f26 0x13e1e287908083))) (q (q (w 0x7fa00dc0410036 0xf5c05e829703be 0x1060fe8153076e 0xb8c01a82710bed) (w 0x1024038867904ea 0x6c37e828d0e2e 0x40ae85fb03fa 0x1de3d580f7006b)) (q (w 0x1522041c0c703a9 0x54402040858002 0x10fc37e812b00ee 0x1c9a020c7ab01ee) (w 0x3c37a86810922 0xe1c13483bb00ce 0x1bf40bf80ad0082 0x10fc0fe801b0cce))))) (q (q (q (q (w 0x1eac03b80f70002 0x129411080248083 0x354004819b0092 0x2b404f8215036a) (w 0x423381dd015e 0x9fc059402582ae 0x20406c80208093 0x10ec17283eb0092)) (q (w 0x2f410783690032 0xee4000848303ce 0x92010c3bb006e 0xfc01080a30d42) (w 0xeec2b7855f018e 0x3dc04283b902ea 0x10403b87ab0256 0x7741348214804b))) (q (q (w 0x120c05e408b8002 0x8b4045808d8ece 0x1043d580f7004a 0xaec396402580ee) (w 0x83c1b480190876 0x44c0f38483011a 0x66c135813c8117 0x157c063803f044a)) (q (w 0xeec35081b50ade 0x77405182150772 0x55c01285670116 0x1eac07b808508ce) (w 0xf6a012c0770082 0x42338579005a 0x2f41b480a30772 0xeec01b81e303f6)))) (q (q (q (w 0x1eac07b802503d6 0xb603b80410226 0x2f201bc4ff0341 0x9410981510a46) (w 0x78a046c0770082 0x232049c7ab01ee 0x9603b802502a6 0x844187802d0459)) (q (w 0xb602080770f56 0x9601680250125 0xb6085859d0d95 0xf6413d404182be) (w 0x15bc04280410aea 0x2f40e5818d0b4e 0x5440a98143087e 0x172431c819a8083))) (q (q (w 0x50c233812f092e 0x20c00081130a92 0x15c4020854902ae 0x1a2020c001004a) (w 0x1040ae40698002 0x1dcc003836c80ef 0x437d828d0e2e 0x1d7c0bc408d8112)) (q (w 0x42fd8089011a 0x10603b80410256 0x173c03bc03f0269 0x157c063819b094a) (w 0x119c1dc83bb0ade 0x55c01280010a92 0x2360208215036a 0x1e42b382e305ad))))))) (q (q (q (q (q (q (w 0xdfc27c84a9033a 0x170403280e5064a 0xe541d88035025a 0x119c33c807104ea) (w 0x15c40c481b502ae 0x17ec0e680010a92 0x170c21a82d6806b 0x6c12480bd00b6)) (q (w 0xd40bc817b050e 0x404685fb039a 0x10410a8189004a 0x16e11081f4806b) (w 0xfc2af83bb02b9 0x119c310408d806a 0x574042808d0106 0x55c0128215036a))) (q (q (w 0x2f201ac0350082 0x1024072832b076a 0x81439f817900ca 0x42fd815d03fa) (w 0xdc09b40418316 0xee42b780c7006f 0x1840e984af0b92 0x7f439f85490aa2)) (q (w 0x7b40ab800108ce 0x17c4233803680cb 0x1cfc2a8806103a6 0x2140f681570002) (w 0x8b4010808a806f 0x76c0ee830f02a6 0xee42b780c7006e 0x104032843f010a)))) (q (q (q (w 0x9409580350ae2 0x1a8404785688043 0x8c2b387950c12 0x125424b85f50992) (w 0xb7401f8293026a 0x8b400c855f07ee 0x9400084670776 0x214063843f0042)) (q (w 0x4a00cc3310656 0x4e01087950776 0x6e4113809500d9 0x13240eb819f0212) (w 0x125424b85cb0b92 0x31c2338137026a 0xfc148402380f2 0x4c2b38023006b))) (q (q (w 0xa4c20680bd022a 0x8401283f707de 0xcc419580850ae2 0x7b421f85510032) (w 0x4da011c019061e 0x8c2ba8161006a 0x21406381ed0ae2 0x75400c830f0aa2)) (q (w 0xde1dd86a08047 0xfe413685510d52 0xc9c1c180210876 0x19b42b8827b0aea) (w 0xee42b7810b092a 0x10fc0e582150286 0x10601280850046 0xfcc159805900dd))))) (q (q (q (q (w 0x15d4206867300c6 0x15bc020834d005a 0x8540a183b90656 0x15c401080250396) (w 0x1060118085087e 0x40202cc02107dd 0xee01e803b00ea 0x12a409a819f0336)) (q (w 0x1b2c0a284eb0936 0x10cc02c8575005a 0x4540a88215036a 0xcac2b780bd018e) (w 0x119c1a6835f06d2 0x21421f8571004a 0xe0a02cc0410046 0xea01bc571006e))) (q (q (w 0x4d40cf819b028a 0x13e424d84a90216 0x3842a886a9006e 0x31c1938215036a) (w 0x2f42b7811502a2 0x119c1ee822d0772 0x15c41e68021004a 0x8c21f841f010a)) (q (w 0xec41ed40378082 0x54402c802103c6 0x8c0208019017a 0x1e400985668077) (w 0xd409a4013810a 0x4c0cf84a50b9e 0x54410a81b50076 0x31c00c832b017a)))) (q (q (q (w 0x21401284670662 0xdc2ba80410046 0x18ec0e9401383aa 0xa5a00cc1610a12) (w 0x174c14b402383fa 0xee0a9814a806f 0x159c0c880990ad1 0x9f40eb852b0122)) (q (w 0x152424a84970b96 0xf6c03b834d0002 0x15bc063815308ce 0x7b400085490772) (w 0xa4401d81fd0aa2 0x4da020c013004a 0x15240638161007e 0x1042ba40598002))) (q (q (w 0x7b41dc856f00b2 0x15c401d81fd0aa2 0x7201dc0130522 0x159c1fb829308fa) (w 0x94c26485690f2a 0xfc09a8171092e 0xa44010802508ce 0x31c01d83950ae2)) (q (w 0x400981130a92 0x760ea83310656 0xc9c09a863f06fd 0x754020c467018e) (w 0xe5400e8575007e 0x15c414880250076 0x42200ec0010a92 0x10441fa829300d2)))))) (q (q (q (q (q (w 0x14ac1a686eb017a 0x15a43ca8567044a 0x125c12984c904fa 0x10409a81710aea) (w 0x119c195856f018e 0x15c41488021004a 0x4c00e80010a92 0x9b42a8403b8772)) (q (w 0xc9c22f83f9052e 0x8409583b90ade 0x50c00085490ae2 0x2f43a88575004a) (w 0xfc01d839502a2 0x4c00e86570522 0x117c0c980bc8083 0x1661ee86570ba6))) (q (q (w 0x2f4031c60f0a51 0x10402c85750ea2 0x195c01f803b072a 0x4c0898001003a) (w 0x13c02140138522 0x8c200ec0010026 0x9c20485c5053a 0x1e4013c5750ace)) (q (w 0x172400e819f0456 0x15442cc8131092e 0x84012812b08ce 0x4c2fd80010a92) (w 0x9a00ec215036a 0x119c0cf822b00ae 0x9e00085490bf6 0x4c000804f02b1)))) (q (q (q (w 0x1442cd80268077 0x119c00e85570076 0x85400981b50042 0x96405682d6803b) (w 0x170c03d8463086a 0x199c2f68297023a 0x8542fd801d0036 0x7600980210256)) (q (w 0x1e42013c7090ccd 0x19342b382db0512 0x42a4807300f2 0x2540f886288077) (w 0x67406080c50306 0x152424b85c90342 0x172c0e981d90002 0x942338131092a))) (q (q (w 0x104048803a8083 0x7641f2829300aa 0x2242ba855102c2 0xfe400085fb0a92) (w 0x18ac2e580130df6 0x119c0a18131092a 0x8400e8027004a 0x4c0ae401d8256)) (q (w 0x196200ec01d004f 0xd1201dc5f304e2 0x31c2e78131009e 0x5840e981370962) (w 0x2f40e6803b0aea 0x119c2b885490aa2 0x4c01080250002 0x80c10281fd03da))))) (q (q (q (q (w 0x17ea00ec01d004e 0x7600e80278026 0x1aa42f780ad0185 0x3842ab801b0bda) (w 0xcac2be85f30aea 0x107c01f8563078a 0x19b41e7837e8077 0x15d424a82c9005a)) (q (w 0xcac2b785f30216 0x166401f855f078a 0x7401080250256 0x57400085490ae2) (w 0xea016c013004e 0x740108215036a 0xb400085490ae2 0xee009802702ba))) (q (q (w 0x74c1a682c7095d 0x83c2a881610032 0x9401d81ed03fa 0xc9c00081590a92) (w 0x8419585f30aea 0x158c1e2857d0ae2 0x74013815d007e 0xcf200cc02d0026)) (q (w 0x19b413e838300b6 0x50c0978495092e 0x17cc2ba83270032 0xf1419581590afa) (w 0x574016803f0ac6 0x7401c80270ae2 0x84012800108ce 0x62410a40138026)))) (q (q (q (w 0x7614980448033 0x4a010c3b70025 0x824009c021045e 0x4e009853f077a) (w 0x157a010c03f0a8d 0xa742ba4025807e 0xb61f88574804f 0x15d201dc3dd02f5)) (q (w 0xf7415340418812 0x1461f58574808b 0x52202ac01307a5 0x1bd42ba40578026) (w 0x16e009810280b3 0x602032c01302ed 0x4c0b340698026 0x1be009818480db))) (q (q (w 0x6ca03bc0130355 0x4c26f407b8026 0x21625c85748107 0x15d2044c73b0ae9) (w 0xf74381408b8f2e 0x23e27b8574811b 0x15d2049c6110ae9 0x193c2ba407180e2)) (q (w 0x25e1d18574812b 0x7ba04fc66f0ae9 0x4c08740a78026 0x2ae00983208153) (w 0x30a056c3dd0ba5 0xf7402940af87ba 0x2c605a857480a7 0x1c02007c00f0ae9))))))))) (q (q (q (q (q (q (q (w 0x4a42ba40b587ba 0x2fe1ee822c8173 0x15d2060c01302b5 0xf743a140c381ae) (w 0x5600a8574818b 0x45a008c0110ae9 0x4c01940c98026 0xae01585748027)) (q (w 0xda019c04d0ae9 0x9c09f403787ba 0x1ec1938614809b 0xb60ab802c8197) (w 0x1b9a031c19900c5 0x1c4189811f06ce 0x2b41d78063002a 0x2dc0058462802b))) (q (q (w 0x8140a88113075e 0x17404b400b802a 0x5623c806b0162 0x1da016c3f90059) (w 0x1794037405d84a2 0x17c33b406389b6 0x9e403f807680d7 0x1c602181a080df)) (q (w 0xa9204bc2f7053d 0x7a058c21d04aa 0xeec1e2807708f6 0x1fc10d82b3056e) (w 0x159c149807304f2 0x4e4266806e803f 0x159c149807308fa 0xd34068805480df)))) (q (q (q (w 0x15cc015824d028e 0x133427e813905ba 0xf2429f807700b6 0x1141dd821f00de) (w 0x5c00683c1003e 0x159c04380970162 0xa4c039827900fe 0x22006c00100be)) (q (w 0x5e040805f04be 0x15a42a880990275 0x7e03b84d903d6 0x172400f815700e1) (w 0xf2429f854900da 0xc41e2827900fe 0xa4c0398375005e 0x3400b824f0002))) (q (q (w 0x17200bc4ab001b 0x159c13c807f0c1a 0x341498073002e 0x843bd400d80d6) (w 0x10a00bc0a700d2 0x7e29f80010772 0x15c400f80350c65 0x82c034849b0a7e)) (q (w 0x1a8a00fc551077a 0x20402340218636 0x41de81268057 0xbc32d807e805f) (w 0x1a2018c077005f 0xbc02d4035805e 0x15e0178056808b 0x4ca02dc02f0181))))) (q (q (q (q (w 0xbc098405d805e 0x1a6017813480bf 0x66a035c02f033d 0xbc0d0406f805e) (w 0x196017806480e3 0x1ea036c02f00d9 0xbc0414077805e 0x1fe01780a680f7)) (q (w 0x5b2041c02f02dd 0xbc0644087805e 0x4e0178012812f 0x18a00bc02f002d) (w 0xbc0654063805e 0x1940168056805f 0x196000808c805b 0xc1a01bc1fd006d))) (q (q (w 0x28412f80dd001a 0x460088014801b 0x5604180d30c05 0x1c2033c067011d) (w 0x31c1a240838952 0x10c0418034811f 0x266039806a8107 0x1fa00ac0c7002a)) (q (w 0x31416d40a18086 0x1a3410f40a785b2 0xc400e802c8163 0xb604b8568803b) (w 0x15c407e804f0141 0x1e4c29f81950aa2 0x7a018c001045e 0x12a00fc031076e)))) (q (q (q (w 0x4ac08840318256 0x25e09583ca8097 0x2e2050c12b0a75 0x4ac14b40b78256) (w 0x29609580a48173 0x8a01bc12b006d 0x4ac0ca40238256 0x15bc068802e8183)) (q (w 0x5ac00f402f8ae2 0x3260fc801e818b 0x7a051c0a3003d 0x26c00f40cb83be) (w 0x3360f3801e8137 0x7a069c1e9003d 0x7f400f40d583ca 0x3660fd801e81af))) (q (q (w 0x7a06dc105003d 0x17ac00f40dd8bde 0x38636f801e81bf 0x7a032c065003d) (w 0x5fc00f40e38dfa 0x39e1c3801e81cb 0x7a050c0a1003d 0x7fc00f40b7816e)) (q (w 0x2e605c801e81d3 0x7a052c0a5003d 0x33c00f40c38186 0x236046801e819f) (w 0x7a075c5ed003d 0xdc00f401b8036 0x7e011801e806f 0x9c00880330011)))))) (q (q (q (q (q (w 0x107404280f08023 0x22c04980270022 0x2d400c803a8023 0x8e06c80cc8033) (w 0xce0f680f70199 0xec1db80070095 0x21607180eb015a 0x2ec00f818d0db1)) (q (w 0x1fe063807e803f 0x17e03b85cf00bd 0x17a03bc0c90505 0xf5c074408b8072) (w 0x184065803b0032 0x36406a4037806e 0x50c03b8019017a 0x29403280f700be))) (q (q (w 0x17e11a80a68033 0x33406780f70115 0xec05d804a80c3 0x14025c0a1011a) (w 0x23605585708117 0x272052c081015d 0x2342b7409d850a 0x282046c55f0a92)) (q (w 0x29e12b800d0f0e 0x20404d80a300bd 0x7c01d80ea80bf 0x9400c401f8002) (w 0x1da00cc00104ae 0x36c05e80170286 0x152200bc00101ee 0x32406981570106)))) (q (q (q (w 0x2400b8023017a 0x2fc00c805300e6 0x5cc000817d0f22 0x18e404c401784ae) (w 0xa405985490086 0xd425480650012 0x5cc00b82570002 0x1f401880b2802f)) (q (w 0x1e12b8017000e 0x159c3c883b90119 0x5f412b8001000e 0x140be804a800f) (w 0x412b80070006 0x25a002c0dd0007 0xb2003c001006e 0x17c0be80070c12))) (q (q (w 0xc051809104ae 0x16c2b44005800a 0x6c2b380078c12 0xc04880a3000a) (w 0x7a002c3c10007 0x23c2a440178776 0x31401c808500d2 0x3dc00b80cf00c2)) (q (w 0xc06b80e301d6 0x412b80350936 0x29c04e8008802f 0x136a004c02b001a) (w 0x15e401785730066 0x15c430480450a4e 0x141e280170012 0xeec00140178006))))) (q (q (q (q (w 0xf443654017802e 0x1524021805d068a 0x9f401a849b0ae6 0x2cc01c83bb00da) (w 0x28c05280dc8033 0x1ad200bc003002e 0xa00fc00104ee 0x1e1c00c4023878a)) (q (w 0x15c4001801f0142 0x400b800504ae 0x1400f808b0046 0x5c001800104ae) (w 0x24405180068007 0x5c00d85670006 0x9c30c80208007 0x25402640058146))) (q (q (w 0x2c2003c0a301ca 0x55c028805700e6 0x118c23080b9075a 0xc12b800b00b2) (w 0x6d406f80b88017 0x95c038806b02ae 0x15dc0dd8014802f 0x661dc804e802b)) (q (w 0x35c02080930461 0x24002401b8112 0x20a002c0030146 0x1924004c07302ae) (w 0x1ec04882930092 0x42af8569005a 0x1430482570ae2 0x64195801b0112)))) (q (q (q (w 0x3fa010c0030502 0x5c01e835300ea 0x172403f80a900aa 0x30427e81ed030e) (w 0x114031808700da 0x15e4021856f01a2 0x182401083bb0ae6 0x4044801b000a)) (q (w 0xcac00182570ae2 0x4a002c2810032 0x95c2b7855f007e 0x142b382810ae2) (w 0x2402340138032 0x34004c0b70142 0xa0400c80010146 0x36001801304ae))) (q (q (w 0xc12b801f0011 0x1e403840098002 0x26c04f81570086 0x1724009800d0012) (w 0xcac002856700da 0xa0400080030032 0x35c008400584ae 0x1e0008003000e)) (q (w 0x2c1eb81b501cd 0x1ba004c0d701c2 0x55c02185770376 0x1c007800900ce) (w 0x172400087910186 0x64195825700da 0x1e0018281000a 0xeec2b980150add))))))) (q (w 0x9f42e48019000e 0x1e12b800500da 0x15dc03c81bb0039 0x1c23e85670006) (w 0x8549000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h48 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u8 := (R (R (R Z3909 u48 48) u72 72) u112 112)
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u14 := (R (R (R Z3952 u48 48) u78 78) u112 112)
  have good : Claims4 f s2545691 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1535,Z2972,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z556 79),Z1976,Z3339,(R u79 Z556 79)⟩,⟨(R Z1044 u17 17),(R Z2324 u111 111),Z3828,(R Z1044 u17 17)⟩,⟨(R u18 Z1293 18),(R (R Z2724 u55 55) u61 61),Z4156,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1746,Z3082,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R u79 Z659 79),Z2106,Z3574,(R u79 Z659 79)⟩,⟨(R u82 Z1115 82),(R u63 Z2399 63),Z3864,(R u82 Z1115 82)⟩,⟨(R Z1367 u59 59),Z2767,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1802 34),(R (R Z3122 u123 123) u128 128),(R u79 Z340 79)⟩,⟨Z922,(R u98 Z2161 98),Z3683,Z922⟩,⟨(R Z1176 u95 95),Z2623,Z4030,(R Z1176 u95 95)⟩,⟨(R u96 Z1421 96),(R u127 (R u119 Z2846 119) 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u65 Z449 65),Z1898,(R (R Z3226 u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R u18 Z983 18),(R u12 Z2239 12),Z3763,(R u18 Z983 18)⟩,⟨Z1248,Z2681,Z4108,Z1248⟩,⟨(R Z1494 u95 95),(R (R Z2933 u59 59) u61 61),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u63 Z1566 63),Z2992,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R u12 Z586 12) u16 16),(R u119 Z2003 119),Z3452,(R (R u12 Z586 12) u16 16)⟩,⟨Z1064,Z2329,Z3833,Z1064⟩,⟨(R u82 Z1316 82),(R u119 Z2730 119),Z4161,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1768 u33 33),(R Z3093 u59 59),(R u65 Z232 65)⟩,⟨(R Z669 u78 78),(R Z2115 u97 97),Z3579,(R Z669 u78 78)⟩,⟨Z1126,Z2525,Z3874,Z1126⟩,⟨Z1381,Z2787,Z1381,Z1381⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1828 98),Z3195,(R u79 Z346 79)⟩,⟨Z948,(R Z2195 u59 59),Z3719,Z948⟩,⟨(R u8 Z1198 8),(R u119 Z2633 119),(R (R Z4041 u48 48) u112 112),(R u8 Z1198 8)⟩,⟨Z1429,(R u127 (R u119 Z2852 119) 127),Z1429,Z1429⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u34 Z1910 34),(R u63 Z3246 63),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u82 Z1000 82),(R (R Z2275 u76 76) u112 112),Z3789,(R u82 Z1000 82)⟩,⟨Z1265,Z2691,(R (R Z4124 u48 48) u112 112),Z1265⟩,⟨(R Z1498 u125 125),Z2947,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u80 Z1646 80) 96),Z2998,(R u65 Z126 65)⟩,⟨Z618,(R u40 (R u8 Z2030 8) 40),Z3517,Z618⟩,⟨(R Z1072 u81 81),Z2361,Z3840,(R Z1072 u81 81)⟩,⟨(R u82 Z1328 82),(R u119 Z2739 119),Z4165,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1789,Z3111,(R u65 Z239 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z2134 34),Z3594,(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1153 u55 55),Z2594,Z3881,(R Z1153 u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2802 u114 114),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),Z1855,(R Z3201 u61 61),(R u1 Z408 1)⟩,⟨Z963,Z2205,Z3733,Z963⟩,⟨(R u96 Z1223 96),Z2653,(R (R Z4056 u48 48) u112 112),(R u96 Z1223 96)⟩,⟨Z1447,(R u40 Z2878 40),Z1447,Z1447⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u98 Z1936 98),(R u63 Z3269 63),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1010 82),(R Z2300 u61 61),Z3801,(R u82 Z1010 82)⟩,⟨Z1274,(R Z2697 u114 114),(R (R Z4136 u48 48) u112 112),Z1274⟩,⟨(R u14 Z1508 14),(R (R Z2961 u123 123) u125 125),(R u14 Z1508 14),(R u14 Z1508 14)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1735 98),(R Z3015 u114 114),(R u65 Z130 65)⟩,⟨(R u14 Z628 14),Z2093,Z3540,(R u14 Z628 14)⟩,⟨(R u82 Z1103 82),(R (R Z2379 u78 78) u112 112),Z3859,(R u82 Z1103 82)⟩,⟨Z1341,Z2756,Z1341,Z1341⟩⟩,⟨⟨Z300,(R Z1794 u97 97),(R (R Z3118 u123 123) u128 128),Z300⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3632,(R u82 Z907 82)⟩,⟨(R u119 Z1159 119),(R (R Z2616 u55 55) u59 59),Z3885,(R u119 Z1159 119)⟩,⟨(R u12 Z1402 12),(R u127 (R u119 Z2837 119) 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩⟩,⟨⟨(R u65 Z441 65),Z1886,Z3222,(R u65 Z441 65)⟩,⟨(R Z969 u81 81),(R (R Z2221 u111 111) u123 123),Z3739,(R Z969 u81 81)⟩,⟨Z1236,Z2664,Z4062,Z1236⟩,⟨(R Z1473 u61 61),(R u119 Z2892 119),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u12 Z522 12),Z1958,Z3331,(R u12 Z522 12)⟩,⟨Z1027,Z2309,Z3809,Z1027⟩,⟨(R Z1283 u81 81),Z2710,(R (R Z4140 u48 48) u112 112),(R Z1283 u81 81)⟩,⟨(R u96 Z1527 96),Z2965,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1539 96),Z2977,(R u65 Z24 65)⟩,⟨(R u79 Z557 79),(R Z1984 u55 55),Z3341,(R u79 Z557 79)⟩,⟨Z1051,(R (R Z2325 u111 111) u125 125),Z3829,Z1051⟩,⟨(R u18 Z1299 18),(R (R Z2726 u55 55) u61 61),Z4157,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1752,Z3083,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u79 Z660 79),Z2109,Z3575,(R u79 Z660 79)⟩,⟨(R u82 Z1119 82),(R (R Z2404 u15 15) u48 48),Z3866,(R u82 Z1119 82)⟩,⟨Z1369,Z2768,Z1369,Z1369⟩⟩,⟨⟨(R u79 Z341 79),(R u40 (R u34 Z1810 34) 40),(R Z3123 u128 128),(R u79 Z341 79)⟩,⟨Z924,Z2170,Z3684,Z924⟩,⟨Z1182,(R u119 Z2626 119),Z4032,Z1182⟩,⟨Z1424,(R u127 (R u119 Z2847 119) 127),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z450 65),(R Z1901 u97 97),(R (R Z3227 u125 125) u128 128),(R u65 Z450 65)⟩,⟨(R u82 Z997 82),Z2252,Z3784,(R u82 Z997 82)⟩,⟨(R Z1259 u17 17),Z2682,Z4110,(R Z1259 u17 17)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z1568 63),Z2994,Z88⟩,⟨(R (R u12 Z588 12) u16 16),(R (R Z2006 u104 104) u111 111),Z3488,(R (R u12 Z588 12) u16 16)⟩,⟨Z1069,(R u14 Z2339 14),Z3835,Z1069⟩,⟨(R u82 Z1319 82),Z2733,Z4162,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1777,(R Z3094 u59 59),(R u65 Z233 65)⟩,⟨(R (R u14 Z697 14) u16 16),Z2117,Z3589,(R (R u14 Z697 14) u16 16)⟩,⟨Z1129,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3875,Z1129⟩,⟨(R Z1388 u95 95),Z2788,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1839 98),(R Z3198 u61 61),(R Z349 u72 72)⟩,⟨Z951,(R Z2196 u59 59),Z3721,Z951⟩,⟨(R u96 Z1210 96),(R Z2644 u123 123),Z4044,(R u96 Z1210 96)⟩,⟨(R u96 Z1433 96),(R u119 Z2855 119),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u34 Z1911 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u82 Z1007 82),Z2276,Z3792,(R u82 Z1007 82)⟩,⟨Z1267,Z2692,Z4129,Z1267⟩,⟨(R (R Z1499 u95 95) u125 125),Z2948,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 (R u80 Z1649 80) 96),Z3003,(R u65 Z127 65)⟩,⟨(R u14 Z625 14),Z2064,Z3536,(R u14 Z625 14)⟩,⟨(R Z1075 u81 81),Z2363,Z3841,(R Z1075 u81 81)⟩,⟨(R u82 Z1329 82),(R Z2751 u125 125),Z4166,(R u82 Z1329 82)⟩⟩,⟨⟨Z244,Z1790,Z3112,Z244⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2145 98),Z3595,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1154 u55 55),Z2598,Z3882,(R Z1154 u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2804 u114 114),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),Z1866,(R Z3202 u61 61),(R u1 Z423 1)⟩,⟨(R Z964 u81 81),Z2211,Z3735,(R Z964 u81 81)⟩,⟨(R u96 Z1226 96),Z2654,Z4059,(R u96 Z1226 96)⟩,⟨(R Z1469 u61 61),(R Z2881 u55 55),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z512,(R u98 Z1937 98),Z3317,Z512⟩,⟨(R u82 Z1011 82),(R Z2301 u61 61),Z3803,(R u82 Z1011 82)⟩,⟨Z1277,(R Z2699 u114 114),(R (R Z4137 u48 48) u112 112),Z1277⟩,⟨(R u14 Z1510 14),(R Z2962 u123 123),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1736 98),(R Z3016 u114 114),Z139⟩,⟨(R u79 Z656 79),Z2096,Z3543,(R u79 Z656 79)⟩,⟨(R u82 Z1107 82),(R (R Z2381 u78 78) u112 112),Z3860,(R u82 Z1107 82)⟩,⟨(R Z1363 u59 59),Z2757,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u8 Z303 8),(R Z1795 u97 97),(R (R Z3119 u123 123) u128 128),(R u8 Z303 8)⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3633,(R u82 Z910 82)⟩,⟨(R u119 Z1162 119),(R (R Z2619 u55 55) u59 59),Z3886,(R u119 Z1162 119)⟩,⟨(R u12 Z1404 12),(R u127 (R u119 Z2840 119) 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R u65 Z443 65),Z1887,Z3223,(R u65 Z443 65)⟩,⟨Z970,(R (R Z2222 u111 111) u123 123),Z3741,Z970⟩,⟨Z1239,Z2665,Z4063,Z1239⟩,⟨Z1478,(R (R Z2911 u104 104) u128 128),Z1478,Z1478⟩⟩,⟨⟨(R u79 Z550 79),(R u40 Z1959 40),Z3333,(R u79 Z550 79)⟩,⟨Z1032,Z2311,Z3817,Z1032⟩,⟨(R Z1285 u81 81),Z2719,Z4153,(R Z1285 u81 81)⟩,⟨(R u96 Z1528 96),Z2966,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1541 96),Z2978,(R u65 Z25 65)⟩,⟨Z558,Z1997,Z3434,Z558⟩,⟨Z1057,(R (R Z2326 u111 111) u125 125),Z3830,Z1057⟩,⟨(R u18 Z1303 18),(R u119 Z2727 119),Z4158,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1763,Z3088,(R u1 Z213 1)⟩,⟨Z663,(R Z2112 u97 97),Z3577,Z663⟩,⟨(R u82 Z1120 82),Z2488,Z3868,(R u82 Z1120 82)⟩,⟨Z1370,(R Z2779 u50 50),Z1370,Z1370⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1813 34),Z3177,(R u79 Z343 79)⟩,⟨Z934,(R Z2191 u59 59),Z3716,Z934⟩,⟨(R u8 Z1188 8),(R u119 Z2627 119),Z4034,(R u8 Z1188 8)⟩,⟨(R u96 Z1425 96),(R u127 (R u119 Z2849 119) 127),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1903 u97 97),(R u63 Z3235 63),(R u65 Z452 65)⟩,⟨(R u82 Z998 82),Z2257,Z3786,(R u82 Z998 82)⟩,⟨Z1262,Z2683,Z4112,Z1262⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z1571 63),Z2995,(R u65 Z116 65)⟩,⟨(R (R u12 Z590 12) u16 16),(R u40 (R u8 Z2021 8) 40),Z3495,(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1070 u81 81),(R u14 Z2348 14),Z3837,(R Z1070 u81 81)⟩,⟨(R u82 Z1323 82),Z2736,Z4163,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1780,(R Z3095 u59 59),(R u65 Z237 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z2122 34),Z3591,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1140,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3879,Z1140⟩,⟨(R (R Z1389 u95 95) u123 123),Z2793,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u8 Z354 8),(R Z1850 u104 104),(R Z3199 u61 61),(R u8 Z354 8)⟩,⟨Z952,Z2198,Z3722,Z952⟩,⟨(R u96 Z1213 96),Z2647,Z4046,(R u96 Z1213 96)⟩,⟨(R u96 Z1438 96),Z2859,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u40 (R u34 Z1916 34) 40),(R u63 Z3265 63),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u82 Z1008 82),(R Z2297 u61 61),Z3794,(R u82 Z1008 82)⟩,⟨Z1268,Z2693,Z4131,Z1268⟩,⟨Z1500,(R (R Z2959 u123 123) u125 125),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3004,(R u65 Z128 65)⟩,⟨(R u14 Z626 14),Z2076,Z3538,(R u14 Z626 14)⟩,⟨Z1076,(R (R Z2377 u78 78) u112 112),Z3848,Z1076⟩,⟨(R u82 Z1332 82),Z2753,Z4167,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1792,Z3113,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2148 98),Z3596,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1155 u55 55),Z2610,Z3883,(R Z1155 u55 55)⟩,⟨Z1394,(R Z2805 u114 114),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z424 1),Z1880,Z3220,(R u1 Z424 1)⟩,⟨(R Z965 u81 81),(R (R Z2217 u111 111) u123 123),Z3737,(R Z965 u81 81)⟩,⟨(R Z1231 u72 72),Z2655,Z4060,(R Z1231 u72 72)⟩,⟨(R Z1470 u61 61),(R u119 Z2886 119),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u12 Z515 12),(R u98 Z1948 98),Z3325,(R u12 Z515 12)⟩,⟨Z1021,(R Z2302 u61 61),Z3805,Z1021⟩,⟨Z1280,Z2700,(R (R Z4138 u48 48) u112 112),Z1280⟩,⟨(R u14 Z1519 14),(R Z2963 u125 125),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R u98 Z1739 98),(R Z3017 u114 114),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u79 Z657 79),Z2102,Z3553,(R u79 Z657 79)⟩,⟨(R u82 Z1109 82),(R u63 Z2394 63),Z3861,(R u82 Z1109 82)⟩,⟨(R Z1364 u59 59),Z2761,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u8 Z306 8),(R Z1796 u97 97),(R (R Z3120 u123 123) u128 128),(R u8 Z306 8)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2158 98),Z3639,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u119 Z1168 119),(R (R Z2620 u55 55) u59 59),Z4018,(R u119 Z1168 119)⟩,⟨(R u12 Z1410 12),(R u127 (R u119 Z2841 119) 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩⟩,⟨⟨(R u65 Z446 65),Z1892,(R (R Z3224 u125 125) u128 128),(R u65 Z446 65)⟩,⟨(R u18 Z971 18),Z2223,Z3756,(R u18 Z971 18)⟩,⟨Z1242,(R Z2673 u50 50),Z4064,Z1242⟩,⟨Z1479,Z2912,Z1479,Z1479⟩⟩,⟨⟨(R u79 Z551 79),Z1969,Z3335,(R u79 Z551 79)⟩,⟨Z1038,Z2320,Z3826,Z1038⟩,⟨(R Z1286 u81 81),(R (R Z2721 u55 55) u61 61),Z4154,(R Z1286 u81 81)⟩,⟨(R u96 Z1530 96),Z2968,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1551 u78 78),(R Z2990 u50 50),(R u65 Z28 65)⟩,⟨(R Z562 u76 76),(R u119 Z2000 119),Z3439,(R Z562 u76 76)⟩,⟨Z1058,(R (R Z2328 u111 111) u125 125),Z3832,Z1058⟩,⟨(R u18 Z1306 18),(R u119 Z2729 119),Z4160,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1766,(R Z3092 u59 59),(R u65 Z221 65)⟩,⟨Z664,(R Z2114 u97 97),Z3578,Z664⟩,⟨(R u82 Z1121 82),Z2499,Z3873,(R u82 Z1121 82)⟩,⟨Z1375,Z2781,Z1375,Z1375⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1827 98),Z3192,(R u79 Z344 79)⟩,⟨Z935,(R Z2193 u59 59),Z3718,Z935⟩,⟨(R u8 Z1192 8),(R u119 Z2632 119),Z4038,(R u8 Z1192 8)⟩,⟨(R u96 Z1427 96),(R u127 (R u119 Z2850 119) 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z455,Z1905,(R u63 Z3236 63),Z455⟩,⟨(R u82 Z999 82),(R (R Z2271 u76 76) u112 112),Z3787,(R u82 Z999 82)⟩,⟨Z1264,Z2690,(R (R Z4115 u48 48) u112 112),Z1264⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u80 Z1644 80) 96),Z2997,(R u65 Z125 65)⟩,⟨(R (R u12 Z591 12) u16 16),(R u40 (R u8 Z2027 8) 40),Z3496,(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1071 u81 81),(R u14 Z2349 14),Z3839,(R Z1071 u81 81)⟩,⟨(R u82 Z1325 82),(R u119 Z2738 119),Z4164,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1781,(R Z3096 u59 59),(R u65 Z238 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 Z2125 34),Z3593,(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1151 u55 55),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3880,(R Z1151 u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2794,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z1852,(R Z3200 u61 61),(R u40 (R u8 Z360 8) 40)⟩,⟨Z960,Z2200,Z3724,Z960⟩,⟨(R u96 Z1217 96),Z2652,Z4053,(R u96 Z1217 96)⟩,⟨(R Z1444 u76 76),Z2870,(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u34 Z1922 34),(R u63 Z3266 63),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1009 82),(R Z2299 u61 61),Z3799,(R u82 Z1009 82)⟩,⟨Z1273,(R Z2696 u114 114),(R (R Z4135 u48 48) u112 112),Z1273⟩,⟨(R u14 Z1506 14),(R (R Z2960 u123 123) u125 125),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3013 u114 114),(R u65 Z129 65)⟩,⟨(R u14 Z627 14),Z2091,Z3539,(R u14 Z627 14)⟩,⟨(R u18 Z1083 18),(R (R Z2378 u78 78) u112 112),Z3858,(R u18 Z1083 18)⟩,⟨Z1337,Z2755,Z1337,Z1337⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R Z1793 u97 97),Z3117,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3620,(R u82 Z906 82)⟩,⟨Z1156,(R (R Z2615 u55 55) u59 59),Z3884,Z1156⟩,⟨(R u12 Z1397 12),(R u127 (R u119 Z2834 119) 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩⟩,⟨⟨(R u65 Z437 65),Z1882,Z3221,(R u65 Z437 65)⟩,⟨(R Z966 u81 81),(R (R Z2219 u111 111) u123 123),Z3738,(R Z966 u81 81)⟩,⟨Z1235,Z2656,Z4061,Z1235⟩,⟨(R Z1471 u61 61),(R u119 Z2889 119),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u12 Z520 12),(R u98 Z1949 98),Z3328,(R u12 Z520 12)⟩,⟨Z1023,Z2307,Z3806,Z1023⟩,⟨(R Z1282 u81 81),Z2707,(R (R Z4139 u48 48) u112 112),(R Z1282 u81 81)⟩,⟨(R u14 Z1520 14),(R (R Z2964 u123 123) u125 125),(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u79 Z658 79),Z2103,Z3572,(R u79 Z658 79)⟩,⟨(R u82 Z1113 82),(R u63 Z2396 63),Z3862,(R u82 Z1113 82)⟩,⟨(R Z1366 u59 59),Z2762,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u8 Z310 8),(R u40 (R u34 Z1800 34) 40),(R Z3121 u123 123),(R u8 Z310 8)⟩,⟨Z917,(R u98 Z2160 98),Z3644,Z917⟩,⟨(R u119 Z1174 119),(R u119 Z2621 119),(R (R Z4025 u48 48) u112 112),(R u119 Z1174 119)⟩,⟨(R u12 Z1414 12),(R u127 (R u119 Z2843 119) 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩⟩,⟨⟨(R u65 Z447 65),Z1893,(R (R Z3225 u125 125) u128 128),(R u65 Z447 65)⟩,⟨(R u18 Z974 18),(R u12 Z2233 12),Z3757,(R u18 Z974 18)⟩,⟨Z1247,Z2678,(R (R Z4105 u48 48) u112 112),Z1247⟩,⟨Z1490,Z2921,Z1490,Z1490⟩⟩,⟨⟨(R u79 Z555 79),Z1973,Z3337,(R u79 Z555 79)⟩,⟨Z1039,(R (R Z2323 u111 111) u125 125),Z3827,Z1039⟩,⟨(R u18 Z1290 18),(R (R Z2722 u55 55) u61 61),Z4155,(R u18 Z1290 18)⟩,⟨Z1533,Z2971,Z1533,Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

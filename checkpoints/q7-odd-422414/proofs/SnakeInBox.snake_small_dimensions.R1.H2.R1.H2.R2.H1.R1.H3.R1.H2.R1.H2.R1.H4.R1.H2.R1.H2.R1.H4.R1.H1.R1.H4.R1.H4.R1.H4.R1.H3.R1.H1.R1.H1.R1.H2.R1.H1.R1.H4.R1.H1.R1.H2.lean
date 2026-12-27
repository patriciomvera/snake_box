import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 90119) (lf 30239992635415) (lf 6241869909) (lf 3473761)) (node (lf 7600770206283894702214) (lf 113812943986823) (lf 66527500754985) (lf 10604478494)) (node (lf 120407194820747) (lf 43435743043599) (lf 134706483716307) (lf 1523779)) (node (lf 3288670247) (lf 1089990970954121427) (lf 3260709) (lf 3288670247))) (node (node (lf 4764917767) (lf 1515577) (lf 6510338139) (lf 3359083)) (node (lf 12013723795) (lf 7047159881) (lf 1925227) (lf 11678236702)) (node (lf 1302679) (lf 53331750412305) (lf 136905641074869) (lf 126457662455886)) (node (lf 129204227498123) (lf 1761367) (lf 3473719) (lf 129204227498123))) (node (node (lf 5033287691) (lf 102816283967642) (lf 1585320401323098192) (lf 3277173)) (node (lf 47830836371463) (lf 99740291233316286277107722) (lf 7315742797) (lf 12214255651)) (node (lf 123155906789528) (lf 132505178595473) (lf 7852630109) (lf 123155906789528)) (node (lf 11745452175) (lf 66526426882133) (lf 3162439) (lf 11745452175))) (node (node (lf 17043571204103) (lf 11953940565911115726914) (lf 1892455) (lf 3408255)) (node (lf 10330573028832560988168) (lf 6241755211) (lf 1657386792259289136) (lf 14631157850)) (node (lf 1482925) (lf 50033618214931) (lf 3514795) (lf 1482925)) (node (lf 1378131176212152338) (lf 50033349713947) (lf 3359063) (lf 1378131176212152338)))) (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 123709890978005) (lf 3162467)) (node (lf 1204243) (lf 118211393151111) (lf 108807751456828358694338600) (lf 1523868)) (node (lf 10537361557) (lf 12322848423038629232654) (lf 134156727894226) (lf 15033909344)) (node (lf 3288670217) (lf 1089990970954113170) (lf 3260711) (lf 3288670217))) (node (node (lf 13355786375) (lf 66524279136297) (lf 6376087639) (lf 3309933)) (node (lf 14161436819) (lf 13490512009) (lf 1630361895557480490) (lf 113260301500446)) (node (lf 10671546511) (lf 62128917192777) (lf 66528306077785) (lf 14630559834)) (node (lf 6862972516324592599178) (lf 47834326425623) (lf 3375425) (lf 6862972516324592599178))) (node (node (lf 9597722763) (lf 1499311) (lf 63229100089443) (lf 3375481)) (node (lf 118208171548823) (lf 129207314784459) (lf 132507057873069) (lf 13825064995)) (node (lf 417827) (lf 132506252353737) (lf 3129438) (lf 417827)) (node (lf 3288670225) (lf 66526426882121) (lf 3424585) (lf 3288670225))) (node (node (lf 43432789794823) (lf 14228750536) (lf 1612345298024710182) (lf 3539327)) (node (lf 1269787) (lf 14027432139) (lf 132506990739632) (lf 15704899690)) (node (lf 56628540137479) (lf 102158438002440724053245970) (lf 3244303) (lf 56628540137479)) (node (lf 133602810945683) (lf 12765570287405265141786) (lf 3490135) (lf 133602810945683)))) (node (node (node (lf 1335443) (lf 12416639143) (lf 121510733389981) (lf 3359079)) (node (lf 5570224147) (lf 1035941177416278150) (lf 132506789404841) (lf 14631010394)) (node (lf 17044242358287) (lf 114363102445710) (lf 2007157) (lf 16107651184)) (node (lf 12416524455) (lf 6241853525) (lf 3211569) (lf 12416524455))) (node (node (lf 11208417415) (lf 136901614297241) (lf 6376054815) (lf 3441009)) (node (lf 47830433718291) (lf 50033081294923) (lf 129207851638955) (lf 10604027934)) (node (lf 10671562897) (lf 123709085573325) (lf 1693419988130267192) (lf 126458870415456)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 3522881) (lf 15906250925))) (node (node (lf 13624270987) (lf 466993) (lf 133606435250403) (lf 3187075)) (node (lf 118208171532423) (lf 120410416439435) (lf 131957301805228) (lf 15033720928)) (node (lf 1466531) (lf 8265082710607389065360) (lf 3227907) (lf 1466531)) (node (lf 132503030849709) (lf 53332287332377) (lf 3342667) (lf 132503030849709))) (node (node (lf 113810124972175) (lf 56630687948871) (lf 127558852821158) (lf 100065222246416)) (node (lf 1270064574753816586) (lf 15906513101) (lf 1990771) (lf 12483739702)) (node (lf 127005875314855) (lf 118211795902611) (lf 3408159) (lf 127005875314855)) (node (lf 6863008549520194945170) (lf 990912328639266970) (lf 3391835) (lf 6863008549520194945170)))) (node (node (node (lf 1543626759) (lf 12282388631) (lf 1008927827197329564) (lf 3178857)) (node (lf 10134659219) (lf 5973286983) (lf 136905372803241) (lf 15704752234)) (node (lf 1288081172555022350) (lf 62127843434573) (lf 13724918087124272316500) (lf 15704342595)) (node (lf 15637881001) (lf 14295916693) (lf 3326259) (lf 15637881001))) (node (node (lf 756688309946753158) (lf 12550824107) (lf 12986944728738600517712) (lf 3359091)) (node (lf 30238650327059) (lf 50033081278475) (lf 129758144315562) (lf 133051511095326)) (node (lf 15100780697) (lf 132505178595529) (lf 136905574121656) (lf 15100780697)) (node (lf 97318524510351) (lf 14430126230) (lf 3227973) (lf 97318524510351))) (node (node (lf 112711552966797) (lf 680003) (lf 827491) (lf 3416479)) (node (lf 7896026205551489900690) (lf 1053955576194228362) (lf 62129454063665) (lf 1523886)) (node (lf 1417379) (lf 50033618231379) (lf 3326211) (lf 1417379)) (node (lf 797232803100295312) (lf 66526426767385) (lf 3260753) (lf 797232803100295312))) (node (node (lf 113810124955783) (lf 98531217785703672605851654) (lf 66528037642343) (lf 11678187544)) (node (lf 102814874558603) (lf 1695823) (lf 1666395641519816786) (lf 12214640694)) (node (lf 127005875298439) (lf 133605361377491) (lf 3522847) (lf 127005875298439)) (node (lf 1499191) (lf 1810525) (lf 3318163) (lf 1499191))))) (node (node (node (node (lf 155655) (lf 1396146674501828646) (lf 6241869901) (lf 3490145)) (node (lf 9731956873) (lf 127008023060679) (lf 66528037642313) (lf 1277987)) (node (lf 120409073868939) (lf 12322848423588720623686) (lf 134706483716275) (lf 13825949774)) (node (lf 2751782921) (lf 981902380739747986) (lf 3309861) (lf 2751782921))) (node (node (lf 9597689991) (lf 3825655849) (lf 6510338135) (lf 3391851)) (node (lf 14161207443) (lf 99135754527527676485877768) (lf 59930565173323) (lf 100066161770526)) (node (lf 1302671) (lf 62127843434513) (lf 134706416484532) (lf 119861129461846)) (node (lf 129205167055019) (lf 48934106587207) (lf 3506487) (lf 129205167055019))) (node (node (lf 2885902347) (lf 1532087) (lf 15101305041) (lf 3309941)) (node (lf 47832447049751) (lf 120410416455883) (lf 7584194637) (lf 12215148598)) (node (lf 123155906756752) (lf 132506252353741) (lf 958573) (lf 123155906756752)) (node (lf 11745419407) (lf 53332287348809) (lf 3211591) (lf 11745419407))) (node (node (lf 43431850270727) (lf 1679561) (lf 1612345848116297798) (lf 3441023)) (node (lf 12416393367) (lf 6241787981) (lf 132507057856721) (lf 15033811040)) (node (lf 98967590600866) (lf 63227757748243) (lf 3547567) (lf 98967590600866)) (node (lf 1378164161560985618) (lf 12765570287955625001034) (lf 3408215) (lf 1378164161560985618)))) (node (node (node (lf 1335431) (lf 12416639155) (lf 123709890977997) (lf 3228003)) (node (lf 1812111379) (lf 127007486173319) (lf 108807751488355205353373736) (lf 1278019)) (node (lf 14832345243) (lf 114912858300615) (lf 134156727894194) (lf 1523813)) (node (lf 7046832169) (lf 1744981) (lf 3309863) (lf 7046832169))) (node (node (lf 10134610055) (lf 66524279136281) (lf 6376087631) (lf 3285391)) (node (lf 117108525703317) (lf 15638077641) (lf 130307900334283) (lf 117658348077086)) (node (lf 10671595673) (lf 53331750363153) (lf 66528305946681) (lf 131956025983066)) (node (lf 8633913990596238000266) (lf 12617996333166656897094) (lf 3440961) (lf 8633913990596238000266))) (node (node (lf 13624254603) (lf 1499295) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 118207768879239) (lf 120410282221707) (lf 130307900154029) (lf 14630469667)) (node (lf 811043) (lf 123709085524113) (lf 3162371) (lf 811043)) (node (lf 7583703081) (lf 48934106505241) (lf 3162443) (lf 7583703081))) (node (node (lf 9961593089371192508422) (lf 1630279) (lf 128108608643271) (lf 10470162448)) (node (lf 50029859659795) (lf 14832738507) (lf 132506990543024) (lf 16107552880)) (node (lf 10846928731713944436742) (lf 102158438020455122562727954) (lf 3522841) (lf 10846928731713944436742)) (node (lf 133603213631667) (lf 121510733439179) (lf 3539287) (lf 133603213631667)))) (node (node (node (lf 89070240874630) (lf 12416639127) (lf 123709890928797) (lf 3424615)) (node (lf 3422773267) (lf 1035945575462789254) (lf 136904835915977) (lf 15033663584)) (node (lf 10551960965571011592206) (lf 113813011087502) (lf 8121131123) (lf 16241868914)) (node (lf 15637749927) (lf 7852466261) (lf 3162419) (lf 15637749927))) (node (node (lf 13355901063) (lf 136901614280857) (lf 6375989279) (lf 3457393)) (node (lf 30238650343447) (lf 58829174317131) (lf 129758144512202) (lf 126454441230366)) (node (lf 15100797081) (lf 132505178595533) (lf 1693419988130136120) (lf 128657893703776)) (node (lf 15906218125) (lf 118211661586583) (lf 3547567) (lf 15906218125))) (node (node (lf 11476885643) (lf 21475295280) (lf 128658297348258) (lf 3219847)) (node (lf 118209782210711) (lf 129206509461643) (lf 1974385) (lf 15435874339)) (node (lf 1859747) (lf 8855378520966094717072) (lf 3260675) (lf 1859747)) (node (lf 132503030849705) (lf 66526426865689) (lf 3359055) (lf 132503030849705))) (node (node (lf 113811198713999) (lf 47834057990151) (lf 127558852591782) (lf 12483428368)) (node (lf 120407194837147) (lf 15906611405) (lf 64329148555347) (lf 12214362166)) (node (lf 127004935774343) (lf 133605361361107) (lf 3440927) (lf 127004935774343)) (node (lf 12416622771) (lf 120960977617050) (lf 3473755) (lf 12416622771)))) (node (node (node (lf 2617368583) (lf 100617327796375) (lf 1008927827197264028) (lf 3211625)) (node (lf 12013707411) (lf 7047028807) (lf 1080992019110232232) (lf 16107405424)) (node (lf 10551960965571011592206) (lf 53331750412361) (lf 136905641320661) (lf 117661569302606)) (node (lf 163830118498314) (lf 16443482325) (lf 3359031) (lf 163830118498314))) (node (node (lf 1138699) (lf 12550824091) (lf 1585320401457348696) (lf 3391859)) (node (lf 47830836371475) (lf 58829174300683) (lf 129207784521898) (lf 136350046027806)) (node (lf 15100780689) (lf 114912858284177) (lf 16712106168) (lf 15100780689)) (node (lf 11879702695) (lf 14430027926) (lf 3260741) (lf 11879702695))) (node (node (lf 918828891648401546) (lf 811075) (lf 860261) (lf 3506557)) (node (lf 7896026205551489900678) (lf 1053962173263995018) (lf 1657386792527921232) (lf 1425475)) (node (lf 1482915) (lf 63227757764691) (lf 3350935) (lf 1482915)) (node (lf 1080961228892078224) (lf 103972048106303450790821912) (lf 3162451) (lf 1080961228892078224))) (node (node (lf 113811198697607) (lf 98531217821732469624815622) (lf 62129454243913) (lf 100065759117336)) (node (lf 120407060603019) (lf 44535523139655) (lf 1666395641519816754) (lf 126456051843126)) (node (lf 6715398561535624495238) (lf 120410953375891) (lf 3178789) (lf 6715398561535624495238)) (node (lf 31339772796967) (lf 53332555817045) (lf 3375457) (lf 31339772796967))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828630) (lf 6510321749) (lf 3514795)) (node (lf 14026940557) (lf 127007083520135) (lf 66528037642281) (lf 1425564)) (node (lf 6862900449933387776138) (lf 12322848423588720623630) (lf 134706483585203) (lf 14362820694)) (node (lf 7046766631) (lf 1089988771796639890) (lf 3326245) (lf 7046766631))) (node (node (lf 10134560903) (lf 3825655833) (lf 6510338127) (lf 3457387)) (node (lf 12013756563) (lf 14027399367) (lf 1630362445917470794) (lf 12483543070)) (node (lf 10671579287) (lf 62128917192781) (lf 136355885252788) (lf 123159664394326)) (node (lf 129204361715851) (lf 48934106587159) (lf 3522871) (lf 129204361715851))) (node (node (lf 5033385995) (lf 1532079) (lf 15101296848) (lf 3342709)) (node (lf 47832446984199) (lf 129206509478091) (lf 13429734148749317144652) (lf 1523747)) (node (lf 319523) (lf 123709085556881) (lf 958557) (lf 319523)) (node (lf 792729753094504590) (lf 66526963769431) (lf 3293511) (lf 792729753094504590))) (node (node (lf 43432789811215) (lf 1745097) (lf 1612345848116297766) (lf 3473791)) (node (lf 12416393353) (lf 7315529805) (lf 132506789224625) (lf 1425509)) (node (lf 1368103) (lf 63228026183699) (lf 3383707) (lf 1368103)) (node (lf 133602945179827) (lf 12765570287955625000986) (lf 3424599) (lf 133602945179827)))) (node (node (node (lf 1204363) (lf 101717107957927) (lf 123709890977949) (lf 3309923)) (node (lf 1812127763) (lf 127008023044231) (lf 136905372803303) (lf 13825704014)) (node (lf 990878240020267148) (lf 114363102478534) (lf 134156727763122) (lf 15436562534)) (node (lf 7046897705) (lf 5973385299) (lf 3162411) (lf 7046897705))) (node (node (lf 11208351879) (lf 8120639529) (lf 6376087583) (lf 3375473)) (node (lf 1237015) (lf 1044949476249747592) (lf 130307900334251) (lf 119857371365406)) (node (lf 10671595665) (lf 62128917192721) (lf 66527500640313) (lf 136354072559706)) (node (lf 11879686315) (lf 12617996333166656897046) (lf 3473729) (lf 11879686315))) (node (node (lf 10403045515) (lf 1433759) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 118209782161559) (lf 129206375243915) (lf 132507057627309) (lf 14631067738)) (node (lf 1368227) (lf 132505178546321) (lf 3187075) (lf 1368227)) (node (lf 7583703057) (lf 66526426882073) (lf 3195211) (lf 7583703057))) (node (node (lf 113809185431691) (lf 47834058006599) (lf 128108608413863) (lf 86871082516496)) (node (lf 50029859659787) (lf 15906480331) (lf 132506722107568) (lf 16241770610)) (node (lf 10847144904496058220550) (lf 120410953392339) (lf 3244315) (lf 10847144904496058220550)) (node (lf 133602945163411) (lf 120410684874907) (lf 3211609) (lf 133602945163411)))) (node (node (node (lf 1105927) (lf 101717107859607) (lf 123709890863261) (lf 3457383)) (node (lf 5570256915) (lf 1646665) (lf 136904835915945) (lf 1278053)) (node (lf 1288081172555055126) (lf 1712209) (lf 7852679253) (lf 16644522104)) (node (lf 12416589993) (lf 14832804051) (lf 3277107) (lf 12416589993))) (node (node (lf 13356032135) (lf 136901614182553) (lf 1843297) (lf 3482023)) (node (lf 47830836387863) (lf 58829979623499) (lf 129758144512170) (lf 128653464518686)) (node (lf 15100797073) (lf 114912858316945) (lf 1693419987324829752) (lf 133055940280416)) (node (lf 97318524510375) (lf 14430126278) (lf 3178821) (lf 97318524510375))) (node (node (lf 13624369291) (lf 581699) (lf 133056343859362) (lf 3375485)) (node (lf 118209782145159) (lf 129207314768011) (lf 62129722695761) (lf 16644333688)) (node (lf 160535408869410) (lf 8855446076609772716176) (lf 3285391) (lf 160535408869410)) (node (lf 132503030849681) (lf 66526963769417) (lf 3457359) (lf 132503030849681))) (node (node (lf 113810124955787) (lf 56630151012359) (lf 127008761233574) (lf 10470227992)) (node (lf 102814874558611) (lf 15906480269) (lf 64329148424243) (lf 113261912113206)) (node (lf 127005875364007) (lf 120410819158163) (lf 3473695) (lf 127005875364007)) (node (lf 16443154611) (lf 120960977551514) (lf 3490139) (lf 16443154611)))) (node (node (node (lf 4764852231) (lf 12282290327) (lf 995415378645057692) (lf 3309929)) (node (lf 14161191059) (lf 5973352521) (lf 1117020816129196200) (lf 16644276344)) (node (lf 10671579287) (lf 62127843434569) (lf 136905641320629) (lf 123159127523406)) (node (lf 129204361732267) (lf 16443416725) (lf 3408183) (lf 129204361732267))) (node (node (lf 1812062219) (lf 12550758555) (lf 1585320401457348688) (lf 3424627)) (node (lf 47832446984211) (lf 99739700883462732043010058) (lf 1941613) (lf 1425443)) (node (lf 15100747921) (lf 132506252353743) (lf 136905574121656) (lf 15100747921)) (node (lf 11879702671) (lf 118211594469526) (lf 3293509) (lf 11879702671))) (node (node (lf 1171471) (lf 630857) (lf 893029) (lf 3359103)) (node (lf 7896026205551422750854) (lf 1679437) (lf 1657386792527921200) (lf 13825851470)) (node (lf 1417385) (lf 63228026200147) (lf 3449251) (lf 1417385)) (node (lf 1466419) (lf 1794139) (lf 3277139) (lf 1466419))) (node (node (lf 113811198828687) (lf 118211393167559) (lf 62129454243881) (lf 12483493912)) (node (lf 120409073885339) (lf 44535523139599) (lf 1666395641519685682) (lf 128655075131446)) (node (lf 8486285992611741450374) (lf 133605092909203) (lf 3195173) (lf 8486285992611741450374)) (node (lf 31339772796951) (lf 53332555817037) (lf 3408225) (lf 31339772796951))))) (node (node (node (node (lf 1138823) (lf 1396146674501730326) (lf 6510321741) (lf 3539297)) (node (lf 7674638247921714299016) (lf 127008023109831) (lf 108807456308923179341512744) (lf 12215091254)) (node (lf 8043618172539877081226) (lf 12322848423588720590862) (lf 133605898215603) (lf 14631256154)) (node (lf 3825606697) (lf 1089990970819895442) (lf 3162407) (lf 3825606697))) (node (node (lf 11208302727) (lf 8120639543) (lf 6510338079) (lf 3244397)) (node (lf 14161240211) (lf 15638012103) (lf 1630362445917470762) (lf 10603749406)) (node (lf 10671579279) (lf 53331750395921) (lf 2039929) (lf 123159932829786)) (node (lf 129205167022219) (lf 48934106488855) (lf 3350935) (lf 129205167022219))) (node (node (lf 5033517067) (lf 1532063) (lf 1859683) (lf 3252619)) (node (lf 118207768879251) (lf 113813212455051) (lf 132507057873101) (lf 1523875)) (node (lf 352291) (lf 132505178579089) (lf 208914994790492) (lf 352291)) (node (lf 1450033) (lf 53332287348761) (lf 3342663) (lf 1450033))) (node (node (lf 43432789794827) (lf 1745101) (lf 1612345848116068390) (lf 3506559)) (node (lf 828746454143238280) (lf 7315628109) (lf 132506990739664) (lf 15436464230)) (node (lf 56628540153895) (lf 102157552558725185994768402) (lf 3211535) (lf 56628540153895)) (node (lf 133603213615283) (lf 12765570287955624935450) (lf 3473751) (lf 133603213615283)))) (node (node (node (lf 1335435) (lf 101717107957911) (lf 121510733455517) (lf 3342691)) (node (lf 3422740499) (lf 963883583378350214) (lf 132506789404873) (lf 14362574934)) (node (lf 1302559) (lf 114363102478478) (lf 133605831098546) (lf 15704997994)) (node (lf 11879653543) (lf 6241820755) (lf 3309867) (lf 11879653543))) (node (node (lf 13355835527) (lf 8120639513) (lf 6376054863) (lf 3408241)) (node (lf 17044108140563) (lf 1663051) (lf 130307900137643) (lf 123155906297886)) (node (lf 15100797085) (lf 101553901283135817486237712) (lf 1693419988130267224) (lf 15033213024)) (node (lf 15906218155) (lf 12617996333166656798742) (lf 3506497) (lf 15906218155))) (node (node (lf 11476787339) (lf 102266796621982) (lf 106994141370980030466244642) (lf 3506553)) (node (lf 118208171532435) (lf 129207314800843) (lf 130307833036972) (lf 15033172003)) (node (lf 1400995) (lf 132506252353681) (lf 3195139) (lf 1400995)) (node (lf 1369155862660448272) (lf 66526963769429) (lf 3244363) (lf 1369155862660448272))) (node (node (lf 113809185431687) (lf 56630151028807) (lf 127558852821190) (lf 11678122000)) (node (lf 1270031589404983306) (lf 14832771277) (lf 1085497268139327664) (lf 16644423800)) (node (lf 127005338443943) (lf 133605092925651) (lf 3359007) (lf 127005338443943)) (node (lf 133603213598867) (lf 120960977617098) (lf 3359067) (lf 133603213598867)))) (node (node (node (lf 1006706695) (lf 12282388647) (lf 1008927827197329612) (lf 3506535)) (node (lf 5570453523) (lf 5436416071) (lf 136905372803273) (lf 15436316774)) (node (lf 1288081172555055118) (lf 53331750412365) (lf 8121131093) (lf 15033172035)) (node (lf 15637815465) (lf 16443416787) (lf 3309875) (lf 15637815465))) (node (node (lf 110511187370119) (lf 833265998702641304) (lf 53332555800657) (lf 3506545)) (node (lf 47832447000599) (lf 58829979639883) (lf 1062978719843958954) (lf 131951999451166)) (node (lf 10537345169) (lf 123709085573321) (lf 16712106216) (lf 136354475212896)) (node (lf 11879702699) (lf 118211594469526) (lf 3195205) (lf 11879702699))) (node (node (lf 13624500363) (lf 614467) (lf 133056612294818) (lf 3391869)) (node (lf 6715326495144419672198) (lf 981897982156300426) (lf 62129722695729) (lf 12215238710)) (node (lf 1384611) (lf 1728595) (lf 3293443) (lf 1384611)) (node (lf 132503030833297) (lf 66526963769369) (lf 3490127) (lf 132503030833297))) (node (node (lf 113811198697611) (lf 56630687883271) (lf 1908841) (lf 86871619387416)) (node (lf 120407060603027) (lf 8707854109071898132620) (lf 63228563054643) (lf 119858981978166)) (node (lf 127005338427527) (lf 133604958691475) (lf 3490079) (lf 127005338427527)) (node (lf 16443187381) (lf 120410617757850) (lf 3539291) (lf 16443187381)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 1008927826794610844) (lf 3342697)) (node (lf 10403111059) (lf 7047094345) (lf 1117024664621220008) (lf 10940039198)) (node (lf 1302683) (lf 62128917192783) (lf 134706483601589) (lf 13825253454)) (node (lf 129205167038635) (lf 1098999269653364884) (lf 3424567) (lf 129205167038635))) (node (node (lf 2885804043) (lf 102816351084699) (lf 1585320401457315920) (lf 3506547)) (node (lf 30238650327047) (lf 99740291179273090748661770) (lf 7584194667) (lf 1425571)) (node (lf 86871888822416) (lf 123709085573265) (lf 16712007864) (lf 86871888822416)) (node (lf 11745452199) (lf 53332287348821) (lf 3342661) (lf 11745452199))) (node (node (lf 17043571204107) (lf 696393) (lf 958565) (lf 3383707)) (node (lf 10330573028832560988180) (lf 5436448843) (lf 1657386792527724592) (lf 14362722390)) (node (lf 1482921) (lf 63228026216531) (lf 3482023) (lf 1482921)) (node (lf 63225610002451) (lf 51133398212635) (lf 3342675) (lf 63225610002451))) (node (node (lf 6420178585566483398790) (lf 127007486189767) (lf 66527500755017) (lf 136349643374616)) (node (lf 120407194820755) (lf 44535523106831) (lf 1666395090623021106) (lf 136351656640566)) (node (lf 8486322021408760414342) (lf 133605361344659) (lf 3227941) (lf 8486322021408760414342)) (node (lf 31339772698647) (lf 6510321755) (lf 3440993) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba39cc3790769 0x1094181473b839a 0xa94187473d863e 0x1cec270473f8626) (w 0x1d0e32f86108e83 0x1fa2b7c65f0add 0xcd41874745809e 0x158c2d8474780e6)) (q (w 0x94c2b085ae8b63 0x193432547498aee 0x192c32686308e97 0x1d3e0e682528e9b) (w 0x17fa3a8c45108dd 0x192e32587538c9a 0x109c21f4755887e 0x1d6623c852e8eaf))) (q (q (w 0x4643adc56f0bf5 0x1d7e33385488ebb 0x4643b0c5770ac2 0x159432e85488ec7) (w 0x19223b3c6490ecb 0x197c2fd47698cbe 0x17ec32f865c8ed7 0x1dbe21f876d8a92)) (q (w 0x1d6423187430c91 0x17e42c1474388f2 0x1dc613081550b7a 0x18523b9c7670a65) (w 0x1dde23487758abe 0x1d623bcc1ed0025 0x1da42cd477b8ece 0x1dfe16783ee8efb)))) (q (q (q (w 0xfba3c0c193093d 0xac188478386f2 0x1e1e32f862c8f0b 0x1e2619a833b04d1) (w 0xc542b285fb087d 0x15e23c5c30f0bc2 0x9ac18945638ac6 0x1e3e13583aa8f1b)) (q (w 0x1e4635081a30d49 0x1d023c9c0cb0775 0x109c356474188f2 0x10b435747958842) (w 0x1dba3cac7950e4e 0x1c143848715078a 0x1e6629684e08f2f 0x17ec3168253087e))) (q (q (w 0x7bc009479b8b52 0x19442c9479d82a2 0x1e7e11382028b27 0x18423d0c1f70a49) (w 0x9a23c3c4db0f0e 0x1e8e15282910666 0x7c23d2c0b30231 0x19642fe47a783e6)) (q (w 0x180a3d4c43d0cae 0x16be2d787ab8c0a 0x175a3d6c6350ba9 0x15742cf47af8c0a) (w 0x167e3ad843c8abb 0x4a3d8c4290d59 0x17ba3d9c0f701f6 0x1ede2fd87b58cbe))))) (q (q (q (q (w 0x1ee636387b30e0d 0x3e4366c6cd0025 0x3d63dc80fd01ea 0x4a07cc6d10025) (w 0xcdc13446c78d8e 0x1eee143830c8f73 0x15223dcc40b0f71 0x108c37147bd8cc6)) (q (w 0xcc413447bf8dbe 0x1aa4218871a8f83 0x10cc21786aa8e37 0x197c2cd471b8e36) (w 0x17923e1c2070b52 0x1f1e2b987c58c9a 0x197c2f047c9875e 0x15ca3e6c6490f97))) (q (q (w 0x1d942d447cf8aba 0x1b0e36180128fa3 0xebc3e9c7cb0bf5 0x196432b47d5887a) (w 0x15862b085768faf 0x16040f185550b29 0x15de2da82608aab 0x156e0aa855b0b09)) (q (w 0x1aba2c2c0a307e5 0x10f23ecc4310846 0x108c38247db8eda 0x68c25c47dd8e12) (w 0x1f8605280128fbf 0x12d23f1c0530025 0x108c21e47e588a2 0x1fa632f85d28fcf)))) (q (q (q (w 0x19642f847eb8bf6 0xc423f7c5e30fdb 0x1eb42ba47f184fa 0x1b7408c8575860e) (w 0x10c436f47f38d42 0x14403f47f58d42 0x4623fbc311061a 0x1f2635086df0f92)) (q (w 0x1fe636e84330d41 0x1c8a3d8c7b10d55 0x1c8e3d88431085a 0x119a3d8c2d107dd) (w 0x1d2408c47fb88f2 0x1ff635f80128e93 0x1f6439284270d55 0x1ffe22486b48fb3))) (q (q (w 0x112439948018d72 0x200640084270e6a 0x1b4636884270d3d 0xb140ce84cb096d) (w 0x20161b883b89007 0x13b20bec14d02f9 0x1272403c18f0326 0x202627584e90556)) (q (w 0x18ca333c6050ccd 0xf14377480b8abe 0xbc4268480d8dbe 0x9941338354901f) (w 0x188632f86209023 0x18e231ec64d0c79 0x6540ec46398cbe 0x205631c862c9027)))))) (q (q (q (q (q (w 0x167631d86590b39 0xc42220c64b0881 0x19442a5464b862a 0x554002857b102f) (w 0x206e1eb85329033 0x18ea40ec5130d75 0x152c002463b8cb2 0x1f5c317454b8a9a)) (q (w 0x18be01983108a9b 0x14d240fc51309f9 0x19fa3bec2070efa 0x1b5a33fc225044e) (w 0xce41344821844e 0xac04f80129047 0x1104115881a904b 0x54c22a444187ae))) (q (q (w 0x14c02a84ba88ab 0x209e16783129037 0x20a602780510975 0x1aa22afc55f0b59) (w 0x1aba415c425084e 0x20ae415871d0866 0x18ca416c795059e 0x4a2afc2530abe)) (q (w 0x31c1db46d18da2 0x1b8c21386a0905f 0x1ccc21386b49063 0x189631a86248e67) (w 0xe12311c6590c45 0xce41884833872e 0x20de25e84e6906b 0x16d42edc6510bb5)))) (q (q (q (w 0x172e32885ca9073 0xaf613082bd0b6a 0x11123dcc4090f71 0x1f43fe483b867a) (w 0xb3c1fb407980f2 0x20fe39d86ea907b 0x137a420c7cb0c59 0x9f41dd4843897e)) (q (w 0x211e1bc83f6908b 0xc3a424c64d0c25 0x102c134484b809a 0x213e20583ee909b) (w 0x14ca428c27d0619 0x1da42e948538a26 0x215617583f28ed3 0x76a42bc2ab0889))) (q (q (w 0x65c24e485982c2 0xef224ec4e709d6 0xe54134485b8512 0x14fc0fb852290bb) (w 0x1024426485f8a6e 0xbbc42e83b8909b 0xed2430c27d07ea 0x11dc29f48638616)) (q (w 0x66424d48658442 0x1f02433c5370a76 0xcf418647c1866e 0x159431684de90d3) (w 0x1440b85b48acb 0x55c00945b584c2 0x205e1a4826882af 0x10be36e842f0dbd))))) (q (q (q (q (w 0x21ae36f84290dc1 0x21b636b82250cf1 0x21be36e84250dc5 0x106620c82670835) (w 0xee220dc6050c6d 0xe6c284463786f2 0x21ce1b983f310e3 0x14ea43ac2cf0619)) (q (w 0x5520ccc5370332 0x21541fb45558aaa 0x21de289877290ab 0x198243cc76d0875) (w 0x15241f1887b8fda 0x21fe21083ff10fb 0x220615882b90b69 0xfcc1f7805505b1))) (q (q (w 0x8143e7811885b3 0x111409d83528f9f 0x133a1a9c26704ca 0xecc1cf488385e6) (w 0x221e25f84a4910b 0x16d2444c48d09d9 0xeac05d888b86b2 0xd84445488d875e)) (q (w 0x223e33285489117 0x224e30a88918c6a 0x71c44ac47709d9 0x225e11782530a6a) (w 0x220a40bc343102d 0x220e27684e70362 0xc8408b875b087d 0xdb416b489980ca)))) (q (q (q (w 0xffc1f3489b84d2 0x212e02a884a913b 0x17d427c86050c7d 0x227e39d82528c7f) (w 0xafc2ac85a70ba1 0x106c30145d1800a 0x11f40e584dc8837 0x16f42fc858302aa)) (q (w 0x19542a3839304c2 0xca426d48a18c5a 0x132424f48a388f6 0x229628f851b02c6) (w 0x229e21f87eb0605 0x58a3b0c7610229 0x219c0f988a98992 0x10ea455c53b0332))) (q (q (w 0x4623a9c5e50ea6 0x11c2456c3ad0f8e 0x22c60b888af8922 0x21e2459c31b087d) (w 0x113c23148b587fe 0x43434248b78c1a 0x152433385e89173 0x10ea45dc3af0ccf)) (q (w 0x151c32b86590bfa 0x19842a448bd87fe 0x230628888bc917f 0x106e21d841b09b5) (w 0x152432b86590cc1 0x14441ff86578a8e 0x16fe2df82609187 0x197c2fd83ff0875))))))) (q (q (q (q (q (q (w 0x231e0748114918b 0x2326371880d1181 0x58c2688173115d 0x11bc01a8470915f) (w 0x147c457815d114a 0x232e13384510a12 0x118a466c2430db1 0x233e23c88939126)) (q (w 0x22a443348d18dd6 0x1e9c29d48a98332 0x2356071823691a7 0x235e46981e71151) (w 0x146c28683b90142 0x12f421088c291b3 0x136c18a84449187 0x118c308865f0c5a))) (q (q (w 0x11e40d784bb088e 0x1b8c41d86eb09a2 0xe6c1da826b1186 0x18463738267097a) (w 0x81421d876b0b35 0x230e46886e68ed7 0xffc36b88210ed5 0xee405681dd0842)) (q (w 0x234618a843c8ed7 0x17432f830f0bf6 0x208410287cf0b36 0x32435083ff0dae) (w 0x2b43b583d70cf2 0x14340ee84210772 0x1afc46c86ef0c22 0x8123b5c6e1119a)))) (q (q (q (w 0x185431a85a11042 0x1b5c375847908c6 0x20843e746158dce 0x185419e830f00ba) (w 0x2b436b86a1085a 0x1e1e3c384628c2b 0xc5419e86eb08f2 0x4c30a8075061e)) (q (w 0xee41da80a104d6 0x111c0ee876b0dc6 0x1bbc30885090a1a 0x12f435f88cd11b2) (w 0x14da308c6e10dce 0x146c433861589c6 0x1b623b5c293061a 0x236635087cf848e))) (q (q (w 0x1dac46dc80d1169 0x237e061811891bb 0x136c448c8910c65 0x21a4375847911c3) (w 0x1dac37788dd0dc6 0x21ac149830d062a 0x1b8437384bd0c22 0x1dae21588b48c23)) (q (w 0x197432f85fb0879 0x23761ff87da90d3 0x184c23184770a6d 0x238e2a486630c9a) (w 0x1afc28d88ab0a19 0x11e418f878691cb 0x17a630285e88f0f 0x236445dc0c31175))))) (q (q (q (q (w 0x9c421586d711cf 0x23ae0f586d891d3 0x10ac460850d11d2 0x69c3ce48e9897a) (w 0x1b7c40688e891db 0x23be097868491d3 0x1b74138842b11cd 0x1432473c6e70dae)) (q (w 0x233447348f191d6 0x184414883b50dbe 0x111c44948f38dc2 0x11e40d784bb11eb) (w 0x23de13386eb09a2 0x19e447cc1390d09 0x1bbc47988fb879a 0x1b7c47288e90dc6))) (q (q (w 0x184436e8291076a 0x6a2308c6e70dc2 0xc0a472c1f1001a 0x30c3f948e9862a) (w 0xc5433786a100ca 0x1b74222813d0266 0x151c29484628fe7 0x197c32686550c26)) (q (w 0x1a82479c65d0cc6 0x1ecc34248fd8266 0x184630883f70d7e 0xa4405082d30025) (w 0x23023d9c3b50772 0x12ac28488ff897a 0x240e3bd86ea9203 0x222a482c6e71076)))) (q (q (q (w 0xc2423f84030032 0x14bc2a383af0756 0x192432a85e50baa 0x199432f864d0c6a) (w 0x1524138865d0cc6 0x241436e82d70076 0x1af436d89010dc6 0xabc13384bd0dca)) (q (w 0x146c377839b0a22 0x12ac28486e10dce 0x24160d988b89203 0x20ec00984d1014a) (w 0x22e2483c6bf05a6 0xb5c45cc04b00aa 0x240440686e3120e 0xe74287826710d6))) (q (q (w 0x12ac284851b0736 0x1f841f949018dbe 0xe6c3d9890105aa 0x12ac35f85090a1e) (w 0x1d3426d46118c22 0x1b9c37584790eb2 0x16962d985a48e9b 0x24062a482050cd2)) (q (w 0x1fa483c0b70456 0xcc1dc4909827a 0xc54186490b876a 0x20ec47b874d04d6) (w 0xe6c28886e7097a 0xc1a3a6c51b0dde 0x19bc30280650bae 0xc541a7875f0d42)))))) (q (q (q (q (q (w 0x9c447b84450496 0x23fc371874d0dba 0x1b9c28d839b0dde 0x242c36f886b11e2) (w 0xc322ebc6110dc2 0x10e23a6c30f005e 0x23fe18a88f78eda 0x152441f85650cb9)) (q (w 0xc5419e833f0dd6 0x239c2b2c4bd0e9a 0x21ac2eb88b50dc6 0x1844370890b0dbe) (w 0x146c35f88d68baf 0x239c118853a91cf 0xf1c28d86790a1a 0x242c36f8009101a))) (q (q (w 0x23ec37748e78c22 0x23cc2a4490d8a36 0x19e43f983f911e7 0x9c446b86ef079a) (w 0x143422385650dba 0x1afc36b890d0a12 0x242c36f8009097a 0x239c37186e70c22)) (q (w 0x159448688f08acb 0x21ac2eb88e70dc6 0x1596308890b0dbe 0x1a8441080c31201) (w 0x1afc0f886d7048e 0x1b7c43588eb03ba 0x147c28d890b0dde 0x159425585090a1e)))) (q (q (q (w 0x4122b2c6110012 0x24003823b0f9e 0xfbc207839b0a1a 0x175e2b2861107ee) (w 0x143c439823b0db1 0x15962b285d70956 0x7c22ebc23f0351 0x23b426881631162)) (q (w 0x12ea308c451035e 0x28400986111172 0x1afc46582670772 0x143c1cd839d0a3e) (w 0x18462b284510a12 0xa3c0bd82d30ef1 0x229425d846f08e2 0x1de6228815d035e))) (q (q (w 0x11bc147883b1191 0x1de426881630922 0x12f4370861110d6 0x147c35f88cb04ce) (w 0x142428d850f0736 0x1f82308c56508a2 0x184443983ef00aa 0x232c284850f0736)) (q (w 0x159635f856508a2 0x184648582910769 0x195a3bcc31f0879 0x1fce28487e18a22) (w 0x9ac43388cf0ddd 0x229637386eb061a 0x1bbc3c3826b0769 0x1bac45286dd10ce))))) (q (q (q (q (w 0x1d3414948a58dce 0x219c37748b1861a 0x22c436e82710f0e 0x1b9c37588a50dbe) (w 0x1e1e22384210a06 0x1fcc3c387e10a19 0x131c17882ed097a 0x159413483ff0842)) (q (w 0x13c47681a88f0f 0x1a1409786a08fe7 0x1e1c22286e2914b 0x159413482f305e2) (w 0xbc417984448f0f 0x175a464c2691173 0xfbc37045d780a6 0x9a417982ed0f0e))) (q (q (w 0x23b447247878aca 0x11bc238803502e2 0x7d40b18525092a 0x1144284850f0976) (w 0x9a417684cb0f0e 0x219a2b2c6bf0aca 0x151a3c3c4bd0fc2 0x1e1a3d4c5110f52)) (q (w 0x219a3c3c42107fe 0x106a3f0c269072e 0x19bc223832d11e6 0x4c0d3806d0976) (w 0x22c4135837d0db2 0x1afc186830f0e9a 0xffc1788421097a 0x232e2b286e708f2)))) (q (q (q (w 0x18cc31a86010879 0x232c36e831f09b6 0x1bbc23c8421097a 0x1b8c3c383ff0dce) (w 0x21041d548cb8dd6 0x210618f827109b6 0x18cc31a8601087d 0x1b74458831509b6)) (q (w 0xdbc36f880d1082 0x1bbc23c88cb04d2 0xd5c25e86eb0f0e 0x1b8c21086e70aca) (w 0x19e41e3876a8c03 0x22a445882330dba 0x1b7c35f86150a76 0xeb406188d88ed7))) (q (q (w 0x17ec36b865f0bc2 0x108418a8439119a 0x23142f0478787fe 0x22c436e82710756) (w 0x1b7c3b5880d0f0e 0x131c134836f072e 0x1b9c2b283570c02 0x10ea300c6e30842)) (q (w 0x197c2fd88ab101a 0x142c1ff83e30bde 0xbb4134836f072e 0x108430082af0956) (w 0x1b8c2b283570d7e 0x1dae07e86848c03 0x140425d80530352 0x132c17983f50d7e)))))))) (q (q (q (q (q (q (q (w 0x1b841b9826905da 0x452454c5650c02 0x22a443348ab8186 0x1b841b98269098e) (w 0x1b72454c5650c02 0x203423c88411162 0xbc437588a90dde 0x9a421182ed098e)) (q (w 0x1b841bc83730dbe 0xd5c25e86e30c02 0x2322300c6e70aca 0x22e43f0484186de) (w 0x1112454c5650c02 0x9a41cb83950c2a 0x18042b288a9098e 0x22e645c86009153))) (q (q (w 0x22e413483950889 0x2382462c5650c02 0x12f43758479062a 0xdcc1b7886b118a) (w 0x1bbc2b288b904d2 0x19e245cc6e71152 0xc1c1e6806511fa 0x18d42f285d50756)) (q (w 0x152433186650c9a 0xc541a782710cde 0x1b7c41d84450dba 0xdcc1b7839510d6) (w 0x1bbc45c84c704d2 0x15941ab86011152 0x17e432146018dce 0x22e623c84629153)))) (q (q (q (w 0x2204184811107d1 0x17541d880c10176 0x193431a85f10bca 0x198433186650cb2) (w 0x14f410687a6918b 0x233e105853a9197 0x125423881910a7d 0x14ec11c87a691af)) (q (w 0x235c0b1851d0a16 0x58a472c6bf119a 0xe5c28e82690996 0x114446b853b11cf) (w 0x23c60d484ba91d7 0xe0c17684cb001a 0x82c28548f384d2 0x12540b8847091fb))) (q (q (w 0x22f621088bc921b 0x1b841bf87e307e9 0x11c425d8173117a 0x9a424a82ed05e6) (w 0x1afc288839711ce 0x18042288565097a 0xa3447688ca8fc7 0x106c23b846f08e2)) (q (w 0x1eec25d86dd063e 0x9a41c182ed05e2 0x142c05484bd0d7e 0x159430084510fc6) (w 0x146445485c48837 0xc7c194802104f2 0x10e42a383ab075a 0x19642fd86550bc6))))) (q (q (q (q (w 0xf8c2f785f10cbe 0x1b7c0d784bb055e 0x99c1c5836f09a2 0xf7421083ff0836) (w 0x12f427886e50db6 0x1144230856506ae 0x106e29386eb0c02 0x132c25d85d707e9)) (q (w 0xdcc13482ed05e6 0x142c37085c588a2 0x180422887e30836 0x1f2220dc6bf0aca) (w 0x9ac18780c300ba 0x11bc36b828f0d42 0xbb41788009048e 0xe0c4798495121a))) (q (q (w 0x1afc1cb88e704d2 0x10a41ee860108a2 0x175e2b288410dbe 0x58410588f9046d) (w 0x99c26888d711d6 0x175c28580a90706 0x180435f845107ba 0x159420d86e31082)) (q (w 0x14c11e81a88837 0xbcc26584bb07ea 0x1b841b9826905da 0x11442b286bf0836) (w 0x16e4130441b8c02 0x114446b88e68b73 0x175e35f85650c02 0xbb426588e50975)))) (q (q (q (w 0x2a4300845104d2 0xc9421e45e38aca 0x190431585bb04c2 0x17ec32a85470a32) (w 0xabc1f185ef0cbe 0x1b7c0d783c30976 0x99c1c5836f09a2 0xffc2eb850b0bc6)) (q (w 0x13c437286db0842 0x18042288357097a 0x159420d85270dd6 0xe5411d89048837) (w 0xe0c0f881630732 0x142c054820b03e6 0x210446b88eb11ce 0x11441ee841b0dc6))) (q (q (w 0x106e35f85650c02 0x14c23881730025 0x239c25d83f5092a 0x9a428582ed05e6) (w 0x1b841b9837f0b8a 0x11442b286bf0836 0x144445e441b8c02 0x178e2fd843a8baf)) (q (w 0x1b743e4c31f11ed 0x142c05483830f76 0x114421083dd0bae 0x15342a345d787fe) (w 0xa340bd454d89b6 0x58c237847103ca 0x8e40f847e3893e 0x7c2454c6bf119a)))))) (q (q (q (q (q (w 0x22a245ec17111da 0x1ea428587e302be 0xdf43dd86dd063e 0x12ec1ff85d7101a) (w 0x9a417682f10996 0x11442b284bd0d7e 0x108420d86eb0c02 0x4c169828e8baf)) (q (w 0x12ec2378471006a 0x1ea60ae81af093e 0x11c40f2828b02f5 0x1f8e24f816308de) (w 0x11bc238828b1179 0xa3a454c15f08a2 0x11bc45ec471006a 0x11d2472c4771197))) (q (q (w 0x4c0b988e78516 0x1fcc3c5417385a6 0x11d4135828b0756 0x114425d88a90326) (w 0x5ce22887e302e6 0x9ac31a85e70755 0x64c26d84750c66 0xc7c4658477093e)) (q (w 0x142c3d481730dba 0xdbc1cb86df101a 0x12f435f85d706ee 0x1804228856506ae) (w 0x5ce210841b0dd6 0x175e237878108e9 0x4c297874d11c9 0xfd428580530a22)))) (q (q (q (w 0xbcc1bf83790b8a 0x9a417684bb05e2 0x197c324845106e6 0x203421183ab0bc2) (w 0x5cc37083790dbe 0x1bbc2b283570d7e 0x114420d85d704d6 0x21042b241738c02)) (q (w 0x5cc46486e28b8b 0xddc3d484d08bcf 0x159435f85e704ce 0x11440b986e30b8a) (w 0x14da0b9c41b0c02 0x1fcc187441b891a 0x114400982d30976 0x11d401683108b8b))) (q (q (w 0x171622885c50516 0x11d22f3c2d711e1 0x179c003828f02f6 0x12440b181e503ce) (w 0x1e1a2f3c4511196 0x20ec2e286e3101a 0x179c36f84c90d7e 0xe54370850b0836)) (q (w 0xddc1b9836f072e 0x5cc26484c704d2 0x11442b283570d7e 0x108445a41738c02) (w 0x1c43b186a08acb 0xcb4187866f00ba 0x197c2fd843d062a 0x10841ff85490cba))))) (q (q (q (q (w 0x1bac1dc80ad058a 0xee2038c2690c22 0x1afc187884b104a 0xb241f782ef0c22) (w 0x9a403886e110aa 0x1b84216876280e3 0x174091840b0d42 0x1f04162830f088a)) (q (w 0x1b8c1dc8611015a 0x1f9a038c26900e2 0x171632e865f0bf6 0xb144588549062a) (w 0xec22f3c6df0846 0x5a44458881017a 0x17e4306844f08d2 0xefc15c82610b7a))) (q (q (w 0x175421c873d0786 0x18d42fd85e50c26 0x198c332865f0c9a 0xc7c13884230cba) (w 0x1b6c2f386dd0a92 0xb7425086e50d7a 0x1b5c37386eb04d2 0x179e1ff86df0846)) (q (w 0x1b7418f85c50a91 0xfbc1fc82ef1162 0x108c2f386e10592 0x171636f86eb04d2) (w 0x1f042f3c2c51161 0x1054342460184d2 0xc543c0c4450c67 0xec41f081148f0f)))) (q (q (q (w 0x9c418188a50186 0x179433485b30af2 0x18d42ea86630c9a 0x1e1c37385490cca) (w 0x1b7436b86df04d2 0x17143718601085e 0x213a3c3c07109e2 0x1e1c370878b8592)) (q (w 0x9a427885c50dc6 0x17e445b407180e2 0x14445855708f6 0xebc15c83610032) (w 0x178439e83070756 0x181432f86170ba6 0x108c21c86030bf6 0xf9a23dc31f04e2))) (q (q (w 0x304446888101da 0xeac1d7836106b2 0x179433086590be2 0x19ba2e2c6630c9a) (w 0x1c22f8c3230276 0x111c2314071919a 0x19862de82608cb3 0x14223c3c42d0a91)) (q (w 0x7d429247a9888e 0x14d23f1c5090a1e 0x9c444947678ece 0x147428647e78dba) (w 0x12640d681630fe6 0xc3c3a684e709d6 0x1fce16283330972 0x10e418d85c511b1))))))) (q (q (q (q (q (q (w 0x10ac37286bd0db6 0x197432f85fb07fe 0x11a40c2848a8b8b 0x1874227882588c6) (w 0x9842de85f90c1a 0x184c2e283c3077e 0x9c42a486630c9a 0x1af436d86110dbe)) (q (w 0xb7425084f10dca 0x10ac373852709a6 0x9a403887f30dba 0x6a22dec6bf02e6) (w 0x12d411c82cd035a 0x9c447a850f0966 0x13ac23b86110dbe 0x16f4371834309ce))) (q (q (w 0x1afc3f986dd0856 0x1c413486e702e6 0xee406386788b7b 0xccc24e45c587ae) (w 0x16f4038826902e6 0x210647f849c8fe7 0xffc3f98611101a 0x1c40b986e30842)) (q (w 0xd0c24e47f38b7a 0x5cc2de87f3109f 0x10f22dec07104d2 0xc8403283050fd6) (w 0xd841ac88808fd7 0xc0c1d5847f003e 0x174c2f0846308d2 0x17ec302865f0c2e)))) (q (q (q (w 0x9c421c87d50c06 0x6a40d684ea8ba7 0xfbc11e805305de 0xb2425c86bf10aa) (w 0x185e41c82608bc3 0x1c42de85e10dc1 0x234a038c17304d2 0x4c25c81a70432)) (q (w 0xee448580a10f66 0x146c43345bd8d7e 0x8141d283e28bc3 0x16a432f859b0bde) (w 0x88410586d704a6 0x71c15788b50a76 0x77428d84eb1162 0xf7443586df0bc2))) (q (q (w 0x1b622cdc3ff02e6 0x81436b47d58472 0xe9429d82210416 0x12e415783e3116a) (w 0x197c2d185ef0faa 0x10f430185fb0c0a 0x77428d859b062a 0x5cc1ee886b0dbe)) (q (w 0x23a427343a587fe 0x118c25c8477055e 0x18d430985d50faa 0x152433186650c9a) (w 0x17841d286dd04e2 0xf7443586e70dbe 0x18142fa43a582e6 0xe961d286e28b37))))) (q (q (q (q (w 0x20ec2d1c4130d09 0x14dc43384770fce 0x16f436f886b074a 0x111c373817307ba) (w 0x1c428d850d0a12 0x234c08183f6874b 0x28410987b30026 0x16f61dc890b0a76)) (q (w 0x8e405288cf11a5 0x238a2f0c4b907ee 0xb3c36e8271085e 0x1afc2de86df0bc2) (w 0x8fc36c45bd8dce 0x1b822f0c4b907ee 0x14340b983a50b7a 0x1c428d8509088e))) (q (q (w 0x16f60618204874b 0x17be48587b30965 0x5740d688091205 0x12d416982390352) (w 0x1b9c37786bf0966 0xffc261847a8beb 0x11ec42086ea88f7 0x20342fa86dd1182)) (q (w 0x1b6c28185ef0dbe 0x13c437286bf0d7a 0x1b9c1d281730942 0x43223dc3ff0a22) (w 0x67c0d3868500b6 0x15e408a86d901d2 0xffc21e86070b66 0x1b5c22086788a07)))) (q (q (q (w 0x140c350824b0192 0xc5418583410972 0x2b413588c3093a 0xffc37783b9076a) (w 0x210448186e68883 0x99c0b98441101a 0xe7428883a50dde 0x111c03883ff0736)) (q (w 0x1baa220c47b0a1e 0x174c3a18315093a 0x184436f880d04e2 0x143c22384410dba) (w 0x1af436d83ff08f6 0x1bbc37381730dca 0x1d62220c511074a 0x229a23dc73d0ed2))) (q (q (w 0x1bac281c49d062a 0x1b7c406827108f6 0xabc16786dd0c22 0x5cc22086e107de) (w 0x144437383a50dde 0x230a220c0710736 0xc2c41d84b3088e 0x11141da861104d6)) (q (w 0x197c316874088f7 0x1bac37385490cba 0x20ec2e9c33f0af3 0xd4c34245ef862a) (w 0xc1c03288a48beb 0x152433286350baa 0x9c42fa834f0cde 0x11ec36f85ef0dba)))))) (q (q (q (q (q (w 0x11043718445062a 0x1b9c1d286ef02e6 0xfca220c0710736 0x108441886e1024a) (w 0x10b43704125886a 0x48418586a107de 0x184409286e3088a 0x10ba092c3b9076a)) (q (w 0x1104092886b0efe 0x1b5a092c0710736 0x11ee4838441919a 0x1a1420980ab073d) (w 0x14340ee847b0cf2 0xe9409286ef00e2 0x2ac46d86e28157 0x762055c6df074a))) (q (q (w 0x57c46188090682 0x13c0d081f1061e 0x1ecc00984b9034e 0x1844050821904d6) (w 0x2ac1dc83b51216 0xe9437781730d7e 0x49428484470a1a 0x47c11d81048157)) (q (w 0xfcc04d82d50212 0x26e204839f07de 0x178415785031185 0x1b7c37386ef04e2) (w 0x26e04d86e3101a 0x6a4125816103e1 0x8e402980a5020a 0xb3c20784b907ee)))) (q (q (q (w 0x184404d41098efe 0x2ac37081090dba 0xe9403881730d7e 0x49428484470a1a) (w 0x2ae308842e8137 0xe7e370842d11b1 0x143404d80ab0212 0x1c40b986bf024a)) (q (w 0x26e43c86e280e3 0x12d4259805705ad 0x1b9c45c86ea8157 0xffc43487868213) (w 0xe961fc87da824b 0x11ee2a4887b07c9 0x1cf2281c2710605 0xba422245e184e2))) (q (q (w 0xed2301c2eb0bdf 0x1f543f24605850e 0x1c40b984510a1e 0x197624684e680e3) (w 0xc1a32fc065022d 0x18d41dd85d504d6 0x15243b18665015a 0x45a31ac0650bab)) (q (w 0x19ba2bac0650aea 0xd3c183866580ca 0x1f5425a46bf862a 0x1d0e03881730a0e) (w 0x118c15088c511b1 0x19342f286130756 0x1b6c13885490cc6 0x179637386e50d7a))))) (q (q (q (q (w 0x20ec22283150ba5 0xc5419f87408c27 0x1f8430986ee8cc7 0xd5c2f286dd1076) (w 0xe541c5886b0dbe 0x142c370844704d2 0x1c413483970e86 0x114e0a984528bcb)) (q (w 0x115a0bdc14d02f5 0x53c0d4445782a6 0x6ae0a781aa8353 0x7c20bfc14d02fd) (w 0x5443d341f182a2 0x1d603a80788c27 0x9ea03cc45b090d 0x95c160427b84aa))) (q (q (w 0xafe12b82be8583 0x122a243c45b0911 0x117c28c448988b6 0x78e0a481e288bf) (w 0x5aa0f0c14903c1 0x1174262416b828a 0xdae12c836a8917 0xda21b3c25906cd)) (q (w 0x51c0cd436984b2 0x5b60a2816c8337 0x113212ac25504f1 0x52c22542798296) (w 0x11360a5844e8897 0x2012227c4270f49 0x108444e44c5818e 0xd4e20983528a33)))) (q (q (q (w 0x22022e8c2570ba1 0x10cc44c474184ae 0x1d6612c888a8e87 0x4922bac4330ae9) (w 0x109c4634125884e 0x1e1e00588ae8ed3 0x122abc5570009 0x153c00245598ab2)) (q (w 0x15462a880048a9f 0x552002c5530009 0x15f40aa45538af6 0x15f62bf81548af7) (w 0x5522bfc58102a9 0x16dc13041558b06 0x9862dd82608b03 0x1522151c5c90545))) (q (q (w 0x193415145498cd2 0x15ae2d9856a8547 0x17022c1c6510c11 0x19442c345b38ca2) (w 0x1636328858c8b0f 0x153a2dbc6530b99 0x194c2bd454f8ca6 0x160632985808af7)) (q (w 0x15422ddc6470c15 0x191c2be45518c8e 0x16e632385b88afb 0x17622c4c62b0b11) (w 0x18ac00245c18c56 0x15fe315857e800b 0x155a130c62b04c1 0x17e433045578bf2))))))))) (q (q (q (q (q (q (q (q (w 0x16662d385988b93 0x4a2acc5a70ab1 0x56c009414d829a 0x54e0a9801282b7) (w 0x4a0a7c14f0025 0x564009415182a2 0x169e34f801282b3 0x58a009c6d50025)) (q (w 0x3c0b1400b8016 0x460088162801f 0x112a0b1c25b04f1 0x96c226427984b6) (w 0x58e22c816284b7 0x96a13cc45904f1 0x10c4455425b88b2 0x113621888ba8897))) (q (q (w 0x179222cc7dd0f2d 0x1c4134836f06e6 0x1bbc42781088b9b 0x212423184770a6e) (w 0x5cc28584470f7a 0x12ca084c6e70b9a 0x5cc08485010c06 0x1722084c0710b9a)) (q (w 0x4222ecc3c90782 0x180405486dd04e2 0x1c443586df0706 0x4262e682670dce) (w 0xd14337863511b1 0x17963198445062a 0x179422283310db9 0x1ff22f2c5cd0c66)))) (q (q (q (w 0xc3a2fcc30f009e 0x1a8419882c500ea 0x1806215842d0dba 0x1792304c26b0619) (w 0x1734038837d0c02 0xc22084c6e10212 0x1eb41f483b10222 0x1ef444787ed0f8a)) (q (w 0x8f436c45e5917e 0xb2425c840b07ea 0x4262e681730212 0x14ec0bc82390c25) (w 0x20ec14585d708ea 0xe5c16b814f0a16 0x9a41b9839506ee 0x1c43f2860300ae))) (q (q (w 0x4240b984510966 0x54414683828213 0xadc28145cd8152 0x136a300c6dd0a07) (w 0x1ba423c860b897e 0x1bac3f086ef0212 0xc5419e86008c57 0x191e10786128c03)) (q (w 0x193608484530a11 0x1eb430085d30be9 0x1b8436f886b111e 0x174e22283150dce) (w 0x14c435080d31041 0x18c43b2874b085a 0x11e425f84db0c5a 0xee4308883b0dd6))))) (q (q (q (q (w 0x1bbc22283150ba6 0x1934288851b0736 0x1ba437082690dce 0x94429840d38212) (w 0x1d94405864909ba 0x180431545d3911e 0x1ba444787ad1016 0x9a41b786df0212)) (q (w 0x1b8422283150dce 0x34c1b7886b072a 0x47c3fa40d384d2 0x111418a833f0af2) (w 0x1bbc0a8890b1076 0xfbc16c851b05a2 0x10242878509014a 0x9a4069837310e6))) (q (q (w 0x542069c10908a6 0x21f22bcc00f0016 0x2a42854601856e 0xbcc275462b8706) (w 0x193614e87708c63 0x1dc2328c22f04a5 0x137a329c47f0902 0x12fc215873b1122)) (q (w 0xd0c19886eb0dba 0x18cc2228315068a 0x42437486e101a6 0x19a612586d68cc3) (w 0xfba34fc5570b2d 0xeb236ac40b0bde 0x22c23cbc5330f9a 0x15d435047a58586)))) (q (q (q (w 0x1b740748271023e 0xba4198866f07ea 0x1b9c2228315068a 0x1b541bc86df0816) (w 0x21c2069c0d30cc2 0xe5c2874575872a 0x45c35046618a16 0xc3402882da8dab)) (q (w 0x163c0cd47a78622 0x19446c47b38b92 0x1eb41a783050cde 0xc5417c888f0bea) (w 0xb6437082b7088a 0x9a42d186e905f2 0x73426f45f58212 0x18b43eac4bf0f9b))) (q (q (w 0x1bac3eec66f0eca 0x111441d8315067e 0x133a3f0c1090dd2 0x1f9e27384ed0362) (w 0x1b7413485a30fc1 0x189444745f58bea 0x1f8637486eb110e 0x1eca3e6c62d0f99)) (q (w 0xf8c01f826d05ce 0xc1418184a50952 0x1d7c3d686250b36 0xadc36d86e5111e) (w 0x111418a87d485cf 0x1ba43b2862d0dd6 0x155c07588a48f67 0xfa43068273007a)))))) (q (q (q (q (q (w 0x166c0b183050606 0x223c3af82e70f5a 0x1b7415b86bd0db6 0xe2c23086e909e2) (w 0x168c22283150dbe 0xcfc3d9866e85cf 0x1b8422282e71076 0x17d41ab837306de)) (q (w 0x42406982690b46 0xdbc16c86e085cf 0x17d636e842f0856 0x21ac3fa811f07e5) (w 0xdbc43547b38c0a 0xb9c2fa87b306e6 0x9a406981090b46 0xcfc39d84de85cf))) (q (q (w 0x2ec2ac45f5862a 0x1fce08c87d58182 0x2382402c51b0835 0x1994182480988ee) (w 0x1ea2332c315069e 0x1fa43e647a986ae 0x23bc3508065060a 0xd0c33786eb097e)) (q (w 0x18cc2228315068a 0x42437482e7056e 0x1e0619887808f9b 0x8bc3e8c7d104a5) (w 0x1b72410c6790e76 0x1e0617387cd0f02 0x1f423e6c5f10d09 0xd5c3c7483990da)))) (q (q (q (w 0x21062ac85de8f1f 0x3c008800b0ff9 0x21a62468882909f 0x1ba2438c4bf0dd5) (w 0xd0c37581090fba 0x4261738315068a 0x3fc1de828d0ff9 0x102c222411d823a)) (q (w 0x42417387810dc2 0x1e0607e86d88213 0xd5c1f947dd8d0a 0x33c1be83bc90f7) (w 0xcc4143831100ea 0x10ac21686dd0d42 0x10ba1dec6e110d6 0xba419883ef06f2))) (q (q (w 0xdfc03a43318816 0x10bc161830f07de 0x4743fc487d8fea 0x21541f782cb0586) (w 0x102c198887d06f2 0x34c1738109077a 0x4261b2874081a7 0x151a08ec0ad0ec1)) (q (w 0x168c13442e7897a 0xef605b87968663 0xc422d1c7ad0611 0x1e5e02880070526) (w 0x1a1243ec4bd0a99 0x1a821a9c26906a6 0x4e44104881822a 0xd4c19f88218d0a))))) (q (q (q (q (w 0x1bac3778331088a 0x22360d784d09117 0x224e25988918976 0xeea44cc13b0e75) (w 0x2dc1d6489d815a 0x8ae11583bc914f 0x18721dec26d0e81 0x8bc43b48a98b92)) (q (w 0x22ae47d88f90cf2 0x22be24585c90c51 0x1e245ac0650231 0x229245bc57b0c36) (w 0xd3c33783150c6a 0x1b7445586df088a 0x34c37683311076 0x1ff2445c6ef1116))) (q (q (w 0x27c3fe405180a2 0x154452c3b91216 0xdb4455c3ef07e6 0x212c3a687fc9173) (w 0x1ebc33243ed87da 0x8bc2af46658ebe 0x4d433c86630e76 0x10b435084450266)) (q (w 0x10ac36e883b0dd6 0xa1c09083ba8abf 0x1b74435855f0dce 0x1b8421686a10856) (w 0x212e45c842e8abf 0xedc41780cb0ff9 0x1b9a1dbc1330fea 0x16b440586630f66)))) (q (q (q (w 0xedc33c822f0e9e 0xcfc18586eb0cde 0xfcc02a884b1076 0xede222855f07de) (w 0x1d3c2d5874b10a5 0x19bc375822f079a 0x4cc09a883b0cf2 0xdb436f87f5085e)) (q (w 0x222c376855f076e 0x1bbc198826901a6 0xede2618770826b 0x3fe08080ff0ff9) (w 0xe9c3a080eb0235 0x1ebc35f827304da 0x15243af86650ac6 0x19bc03286bd0dca))) (q (q (w 0x2ec1de411b869e 0x1d8c3e283ab0042 0x1b943de86650236 0xd3c33780650d7a) (w 0x1bb41c586df06be 0x1b841a986dd01a6 0x17541348331088a 0xc5436e86a100ca)) (q (w 0x11141a9834f0cde 0x1d8a08dc7cf0662 0x219427043bd816a 0x16a4316873b04a6) (w 0x171c12a442f8eca 0x10bc375455f8ab2 0x20ec222833f062a 0x46e09a83310236))))))) (q (q (q (q (q (q (w 0xfd209ac0e907e5 0x199432f82af01d2 0x15242b1834f0cde 0x46c222835311b2) (w 0xfd21a9c6dd0662 0x17d2217c2cf0fba 0x1ba43b2862d097e 0xd4c41d86eb085e)) (q (w 0x46e198811b088a 0xee21a9c2cf1125 0x144429d442f86ae 0x85610a83b88b57) (w 0x1fd22d6c5110a99 0xe7c13488b90f9e 0x18cc08dc3310236 0x1cec32886788663))) (q (q (w 0x2084375439f8272 0x1bbc08d83450686 0xe7a198c331088a 0x18fc1f1439f8276) (w 0x17d623b84e68bab 0x10e2319c61706d1 0x1eac1d583e305f6 0x22fc3af87c50fda)) (q (w 0x7413d463f8f7a 0x194603485b484f7 0x14bc03cc18d00f1 0x18fa331c7730cbf) (w 0xd5c1f1463f86be 0x12cc15783e28ccb 0x1c422883570d7f 0x1dce0eb884e8e9f)))) (q (q (q (w 0xc1418185c304f5 0x1ece1ea84370b02 0x195a3e7c7d70a8d 0x12f40b986ed0a26) (w 0x208625f85468fbb 0xeec1da80a3070d 0x212e2458546905f 0x19bc429c1370d09)) (q (w 0x122a432c43d0642 0x123c237448b8c4e 0x219433c46278506 0x1bbc3af87ab07ae) (w 0x4ac342486b90f2 0x224e066817a9117 0x11ba45dc3ff10d5 0xc7c3ed48c18506))) (q (q (w 0x231613180aa9187 0x13a2463c4510c4d 0xc0a469c4eb0556 0x94a13dc30504f6) (w 0xa343c948db838e 0x1144462874e91c7 0x11443f1474f87ba 0xebc00c8308918b)) (q (w 0x1144259427384e6 0x23ae09b867891cb 0x5aa478c0cd0775 0x14d40c1801703fe) (w 0x11fc151830708ce 0x1b942c482610636 0x60e3a588490db6 0x14bc0c6847f0ee1))))) (q (q (q (q (w 0x17741b5851310ee 0x1b6c37284070306 0x1d7c3d7874b0d7a 0xeac1d78091071e) (w 0x60e13887bd0f8a 0xa8e17182e10605 0xc0c02080190ab1 0x60c3774589860e)) (q (w 0x60e40686df1176 0x1f9c462878f0ea1 0x1dc61318265091e 0xeac1d7809106d5) (w 0x1ba425282fb0f1f 0x1bb40b1877102e6 0x1dc618a84bd0dce 0x1dc4289865f10ed))) (q (q (w 0x15dc30d860d0bb6 0xc5c20285810b92 0x1bbc36d86e50636 0x134c40686df1176) (w 0x1ef43a587c50306 0x177a0c1c8bf0c46 0xebc048836b0b12 0x123c3a845df8756)) (q (w 0x60c21f465f82e6 0x60e3af87ab101a 0xbec32f84a50dd1 0x176c0b1878f04d6) (w 0xc6c2e485770c1a 0x12f437386db0dca 0x9b42ef41638dda 0x1514297465f8636)))) (q (q (q (w 0x1d2c18a84e708ee 0x1d2c33145458f7a 0x151421f46638f7a 0x198a2a2c75f0f56) (w 0x1bba331c5810c36 0x60e0c1880d0a8a 0x9822a2c6170f1d 0xd5c2ee8071052a)) (q (w 0x1b6c37283ab0f1e 0xdcc03847718dda 0x1e429948f384d2 0x1e62c0861b0a5e) (w 0x142247ac0f70ff9 0x111c23748f786ae 0xc7c3b748f989f2 0x20340c186eb11f7))) (q (q (w 0x13e404b83668307 0xb54452436789f6 0x12ca481c3ef07e6 0x1ff2482c4c70592) (w 0xfbc1fa837b01f6 0x1af43728154920f 0xc0c02082c0921f 0x17244874041860e)) (q (w 0x144c297848108fe 0x1ef43a586db0dca 0x23aa160c405080e 0x4540338559015e) (w 0x1b9418d85bf022e 0x101420386bd0db6 0x19bc21f80150d0a 0x3dc35087fd0e86)))))) (q (q (q (q (q (w 0xfcc07480f300aa 0x1a141fc837907de 0xc7c16086628e87 0x101c36d86e50636) (w 0x1bb421f8513080a 0x22ec37086ef0e86 0x1eac2a485630306 0xc7c21f42c18ebe)) (q (w 0xabc47189068cc7 0x1b6c37286e70f66 0xf5c33c83cf0742 0xdec3fe474387f2) (w 0xb5448187930f67 0x1e4c06589068f27 0x1ba4020826b0776 0x173c21b87430892))) (q (q (w 0xf3c36d86e50b72 0xfe41eb867907aa 0xd9c34284070dc2 0x1ef43af863d0f5e) (w 0x101c28985770bb6 0xf541d086db0dca 0x32444045db879e 0x176c0c140c9815a)) (q (w 0xb0637782c11176 0x1bb22edc3791155 0xfe40c185db0582 0x187a0c1c8bb0dc2) (w 0xb2447942c18ab6 0x22063a983aa8e87 0x107e42380fb083d 0x1c2455c2830769)))) (q (q (q (w 0x1c245dc8c504ca 0x185c1b348e39156 0x98c132841e91d7 0x107e1bc807105aa) (w 0x13ec1b380971081 0xec294816909f2 0x1ff436b846308d2 0xed448580cd04d6)) (q (w 0x1af436d85c50772 0xf5c33c83cf078a 0x208628988209207 0x13420c1c18310d5) (w 0x12ec0b981af04c6 0x11c2435c45111ca 0x118a487c475054e 0x19c2da45f58bea))) (q (q (w 0x239417580aa9223 0xa341dd491388a2 0x167e2cf8114922b 0x1ff248bc5a904a5) (w 0xe1248cc0cb018e 0x1e2c1c2c3f5014e 0x246e133840b0592 0x199248ec8170889)) (q (w 0x341c14665855e 0x12f4277491f85ae 0x248e20686849243 0xeaa492c0c10e81) (w 0x3ac492492784e2 0x24961f283b107c6 0x1b9a494c9230889 0xe7c342492b8ea2))))) (q (q (q (q (w 0xc6426184da873f 0x24b622384f88633 0x1bac2a485b1073d 0xd241a1811a925f) (w 0xe7c3754931888a 0x1b8c2a485b11262 0x248c1cfc6ef0306 0x20ba499c1830dc6)) (q (w 0x248249ac2650506 0x14c42a381c708ee 0x16c43a587d704a6 0x8bc2a487bd117e) (w 0x99420e81390cf2 0x1b8c221833104c6 0x1bbc37685130306 0x24cc1cf892f07f2))) (q (q (w 0xcc60c186e30dde 0x24863b180b30881 0x24be131848f0fcd 0x2482217c0ad085d) (w 0x19bc33c86a100ca 0x107409d8139025e 0x34c13282631266 0x60c371839f0662)) (q (w 0xcc605687628307 0xf921cfc6350d41 0x103c1344921885e 0xbcc44644118822) (w 0x14e2446c4b30976 0x172c2bb45398a22 0xf0c13882e10082 0xe461c8831f0bc2)))) (q (q (q (w 0x101c2f0c8a9090d 0x10fc0c582a1080a 0x1eac26d84df087a 0x22a6447875f1016) (w 0x11c4237803502f5 0x24de071853a9267 0xc5418f88690dd5 0x24ee14183ba9273)) (q (w 0x217a49ec22104a5 0x24fe246841b072e 0x235c29f82111265 0x1dcc1a8421188e2) (w 0x250627484e7032a 0x99c29083ef0956 0x217c29f893f04ca 0xbe424682110836))) (q (q (w 0x77c36b49438306 0xd8c3fe84ff02f2 0x160c2a582790112 0x11d436f826d0aee) (w 0x74033838b1172 0x1cf4182826904d6 0x12cc15782c905aa 0x124c26d8319097a)) (q (w 0x1b6c372821108ee 0xc7c23084a10d7a 0x152c05d876882f3 0x74033838b0aee) (w 0x1cf4182826904da 0xed415782c90dbe 0x1b6c37283ef07e6 0x10f23b4c31f0d7a)))))))) (q (q (q (q (q (q (q (w 0x1da41ab84f90a82 0x124c23584db0632 0x1ef431e818308ee 0x1584447880b0f5a) (w 0x111c18f875f0f56 0x1da420387c8928b 0xabc39e826b0746 0xe5c36f84f907de)) (q (w 0x14dc13288b90a22 0x5e4223894510be 0x1ef431e86ed0306 0x1584447880b0f5a) (w 0x1b8c4a186eb0ebe 0xd8c05d83b082f3 0x101428a884a86c7 0x155c2a586290aee))) (q (q (w 0xc5c033806906c6 0x9c418183090636 0xabc16a88a50dbe 0x1b6c37283ef07e6) (w 0x87a314c4a10d7a 0x12640fa800902fa 0x14fc1cb85231066 0x19e436b82310a76)) (q (w 0xec41e380ad0186 0x1b9c36f82710756 0x131c259417d86ae 0x212e24b82688ed3) (w 0x18a40be88b910be 0x241426986e70dda 0xc5c488462988aa 0xc0c184835b0636)))) (q (q (q (w 0x9c413983630756 0x10fc1c8843c84e7 0x1eac44787ad0942 0x152a452c31f0ebe) (w 0x1b5c2bb84fd03be 0x10f406a83d10a82 0xd5c1bd87fd087e 0x1e4c1da83bb0cf2)) (q (w 0x9ac13a826f00ce 0xabc16a873d060a 0x136c18c84bd0966 0x1b9445c885f08ee) (w 0xc7c37686bd0db6 0x18a437588a50dbe 0x1eac0bc86e708aa 0x18f43eb87ad1016))) (q (q (w 0x22fc447875f0f8a 0x60c36d86e50f7a 0x35637088d90dc6 0x132c0bcc0530351) (w 0x13e2314c4b30976 0x124c23747938746 0x230624988c0914b 0x244620283bf0871)) (q (w 0x19424a1c5b11279 0x9cc18483bf00ce 0xc5c18d827106c6 0x1a14207885e84e7) (w 0x217a207c183091a 0x123420d86518736 0x24f60e3893c928b 0xfdc264823d02f1))))) (q (q (q (q (w 0x9cc15784b30976 0x1b6c37286df02fa 0x115437386ed0d7a 0x99424b885e82f3) (w 0x5f442e861082fb 0x115448282f902f2 0x1eb43de87c50306 0xfe421e840f111e)) (q (w 0x139a0bcc75f0f56 0xc7c1d2440f898e 0x35437181790dd6 0x213a06ac6e111b2) (w 0xe141f74179832a 0x88446d88d2870b 0x24cc1b68214874b 0x217c465853f08e2))) (q (q (w 0x856246817d11ae 0x149c36d86e51151 0x1ecc1da48a988c2 0x17860c585e08f67) (w 0xdec469c0f707e5 0xb2e48382cb0ffa 0xc7c46dc4bf1151 0x60c17c82150dd6)) (q (w 0xb624a3c6e908ae 0x217c29b8267072e 0x24c033854a9293 0x15dc4a5c7630ec2) (w 0x13fc16e8515129b 0xd5c13480ad09f2 0x1b7c1da88b90776 0x9ac138827504de)))) (q (q (q (w 0x5f44a4847708c6 0xbe435e86db0dca 0x18f442484490306 0x1b8c4a386e70f7a) (w 0x156a4a4c6e90dda 0x151a4a7c6bd0dca 0x253c2df84050a2a 0xacc45184db08fa)) (q (w 0x1bac3f0831f097e 0x18b422486db0dca 0x253e37487650caa 0x1bb44a386e71292) (w 0x35446c86e30dc2 0x25262468210928f 0x17a43d782730605 0x77410f427384e2))) (q (q (w 0x5ac2ab858a843f 0xaec0c2801f02d7 0x11a41b1844d075e 0x1b94138827308c6) (w 0x17a422486bd0db6 0x85446d86ea830b 0x115c0c182f91272 0x187441242158dd2)) (q (w 0xacc1e183bf0b92 0x1b941388273030a 0x61622486bd0db6 0x9d41dd80ad1295) (w 0xc6c231857704d6 0x10f428a847705ba 0x13e427f885f04d2 0x5f43088357072a)))))) (q (q (q (q (q (w 0x212431e81850dbe 0x1d7c3de84d30bf6 0x1b9c224894f0eca 0x1af436d86e5042a) (w 0x1bb40c1852705f2 0x3544a383f90dd2 0x35646c86e30dc2 0x11dc24b84db0dd5)) (q (w 0x994155885e830b 0xd1431a866e842b 0xc5410a811b1236 0x1b8447786a1088a) (w 0x217a139c18301aa 0x85408d82671012 0x12fc0c18445062a 0x24c437582730dd2))) (q (q (w 0x354370892301aa 0x154c2c6819a81ab 0x1ef431e84f884e7 0xd1603287488567) (w 0x19e43b285fb10c9 0x3541ff863f078e 0x1baa2c5c6e30dda 0xb9c4a0458d8ef2)) (q (w 0x14fc288852104ce 0x1634246841b10be 0x19542fd82f9126a 0xffc2c586df0eca) (w 0x60c06a83dd0dc6 0x5418d874085cf 0x14541b887fd024a 0x131c0d3854704d2)))) (q (q (q (w 0x12cc25d86d9097a 0x21fc1f282af01d6 0x1b940be861106ae 0x60c1ff82f90d7a) (w 0x1d7c2cd87650caa 0x18d622a86ed01aa 0x18d4375831f11b9 0x162c36f88d905ce)) (q (w 0x452173c0d50dc6 0x6b40ec458b9242 0x13ac342813b096a 0x217c246849908aa) (w 0x46c13384c70686 0x7660c182e702fa 0x18d613282670235 0x9b41d8808f0b11))) (q (q (w 0x18fe306860f0b92 0x7c10082b902d5 0x119c181808f0302 0x18fc13c82710762) (w 0x136c2a084f909fa 0x100434285f109c2 0xd7c35e86db0dca 0x1f3426d416b8632)) (q (w 0x1d9431684bd0403 0xbec49288d88803 0xf8c35e86e5063a 0x64183431d86be) (w 0xedc2a5826d0762 0x138426d81cb0aa6 0x13fc28a8093063a 0x1b94259844709f2))))) (q (q (q (q (w 0xf9402286bd0db6 0x10041af83e3055e 0x212431e816b0b36 0x1d7c3d785e90f7a) (w 0x217c23b87650c5a 0x60c0ec86eb0c6a 0x1bb406a84a105ce 0xbac22a84b28033)) (q (w 0x46c498848d098e 0x1004259416b854e 0x180c0b586eb08ee 0x217c153811b08d6) (w 0x1b7c31a83dd105e 0x35417381830032 0x126c0af852283b3 0x5ac0ec826d90ce))) (q (q (w 0x1b7c42f882f054e 0x60c06a83dd0032 0x153200cc2e70c6a 0x1f8418f84bf09e6) (w 0xffc30082b70dd6 0x5ae37486ed01aa 0x9bc02184c10b69 0x118c25484a504ea)) (q (w 0x5ac24686e70892 0x166c42486230a32 0x1ef445f835d06ca 0x1b6c37286010ebe) (w 0xadc37681830d7a 0x11dc06a83ff0dd2 0x12fc4a086ea82d7 0x14442908547097a)))) (q (q (q (w 0x14dc29f826504ce 0xbe43b2865510be 0x3541ff86e90306 0x5ae00c86e302d6) (w 0x5ac3b2862d0401 0x6437486eb097e 0x60c42f8477091a 0x1b7a0ecc16b0c6a)) (q (w 0x17d41358271105e 0x188c40b84a5097a 0x1ef445f87e11092 0xf740ec86e70892) (w 0x6437482b70dda 0x660b5863501aa 0x249a06ac35d0211 0x1594371410986be))) (q (q (w 0x76640b840e82d7 0xed2084c6670211 0x19ba100c071054e 0xc5419084eb03ae) (w 0x9d646b893284df 0x21aa100c3790401 0x213a173c4930e86 0x97c243431d899a)) (q (w 0x8ec0f8425f88be 0x82e0f980a50416 0xd9617982ed07dd 0x1bac28484bf0b59) (w 0x184449c848d08d6 0x1ba417c8477054e 0x9a2200c3b507f2 0xa0c434840f85de))))))) (q (q (w 0x19e41e3843e8937 0xc7c30544f38462 0x17a420285de8a2b 0x9c43af87c90f5e) (w 0x197c2f0454d863e 0x1f2448884df080e 0xc7c25f85150a9a 0x1ebc3b2862d0bf6)) (q (w 0x20da2d6c75f0bd2 0x195421c8547062a 0x1d942f0c3ff0bf6 0x1bac246841b0a22) (w 0x1b8c1ff81830f92 0xbe3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(12,133052584673359),(32,6775141880085588885621298107613254),(40,914326391666892934),(56,1094503916161794222),(58,113810124980367),(60,511804786775564539325184919369362346410050),(77,1008901980351594584),(85,8707921672962785788108),(100,86446128986108139034886170),(105,133605763907758),(106,2332724719933924086383570313297926),(122,86322065752154),(124,1008886590141939808),(127,986383986577334406),(132,34760417766588171598618703),(141,123708749971630),(142,83019436384282),(146,53332421509151),(154,120960977616923),(166,91819019944070),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,222108060024866),(171,92918531571846),(172,95117554827398),(173,99515601338502),(177,18180583259938992494884435251912248526217659813596875088060492),(181,123156979998808),(182,1324114368224616454),(185,1094505017351143598),(188,833264898989736108),(189,819750800968704134),(190,136905439977673),(191,1035927981128999046),(193,136351119556687),(194,111230362932543817203417168),(204,16712106153),(205,19998793738),(212,837765199746654346),(213,1053944578930204810),(236,8892389116998885998797),(240,168228903346194),(241,168232929878034),(248,837769598330101906),(256,8966176093843077390510),(261,12416606363),(264,1121523866068074670),(266,136905439715529),(271,828762947891413043),(277,299616551824215101230518034457),(298,12027736546106405347334),(301,194621209395299),(303,921136196979833802676576763944),(304,14794739153262386675778),(310,75264561576134360658772168),(311,72846488278705648112902223),(313,450383604921679882),(314,9187523510829667762350),(316,194620672491619),(317,6775131975356348764950071230414920),(337,12322848430735546228806),(345,522480785271013458),(350,2028463814962558657141726528421898),(351,12175328513094859710474),(352,198468560027682),(357,66499000721095520897179782),(364,8634067138824709456076),(371,616567590663156595023752683694),(396,1657386792259280973),(398,8892398109351713554600),(408,83019436384270),(418,28412671598735401207119889),(425,8855495625552529318092),(433,103367400751573946060759059),(434,130306826453197),(435,916177787583101432530488442964),(436,12470512451469814947858),(437,12470512453668838203410),(450,8929215044004330766538),(456,30510106815683154811114206097345949617165221617730),(463,64986182982844392604819473),(466,1441284387749044409),(475,279807395796807597469670375458),(478,423386195809214478),(502,66196474086762586370695314),(512,41377150573765560369023804695410122831),(519,121510263660744),(520,121510733349021),(524,123160135155868),(525,136905574195431),(527,601709891749733934015469437067),(535,14429085719),(544,1425462),(549,1288077325875011610),(550,396364600662482975),(551,10551974489564368805902),(553,15705358563),(554,16242229475),(555,16242262243),(556,1117015867253014608),(559,1675405039932162132),(573,423388948615282714),(579,13282196222757367775272),(580,13282196226605859799080),(581,1783487032405606476),(589,616566985978867837827997663431),(590,9150670557827942711496),(610,118211795427475),(633,7140024730544523557793577027952720),(641,826976288808761382545797021775),(650,13577312603838975057999),(652,1558298803491651610),(668,136904768422005),(674,3813582614325309221811945441273082303073534018),(676,3539038),(677,14351864145614343323654),(678,155187536750716779232824575945164668289058),(679,14499438098204019736582),(680,14647012050793696149510),(681,213311967002658),(682,4206308036808745959442),(683,14942159955973048975366),(684,15089733908562725388294),(685,224856839094306),(686,3449143),(687,2068998919981883390543564107759622),(688,3514655),(689,3547423),(690,6510305368),(693,3547417),(695,3383583),(698,133605831188693),(699,14315123807345938333762),(700,810746350761476242),(701,216060746072098),(702,218259769327650),(703,220458792583202),(704,14499591248083033849922),(705,3187043),(706,990912324880752787),(707,3186983),(708,67963555842068352477073370509482319890),(709,856740953314108936859907514394),(710,106394327346922415744319567),(713,3186995),(716,3350835),(717,3514715),(718,3039543),(719,29319919527915763146113046),(721,15680155844453767626766),(722,3547447),(723,711649014735487006),(725,16711614581),(726,10962533576283498433235661662425051992325966282786),(727,2892097),(728,3547457),(729,3187015),(730,2028448957264014187361744988487686),(731,3219787),(732,14647165200672710262850),(733,3252579),(734,11437373169657520209951),(735,15052993570294320398402),(736,3285329),(738,64987511220504433540210777),(740,14942313105852063088706),(741,3187019),(742,69823509818040105039192202),(744,262466865186225991416331452422),(745,4464634545524142047326),(746,287236849347507371761057022026),(747,9150666051479267770566),(748,122408203798455938494070850),(749,1094495670428688558),(751,31243321877580584061201579937868077580969868541986),(752,1020135438711596849015284260952),(753,1855536379099578456),(754,232760233658150531925342208031),(755,71032878368518053767520456),(756,3514711),(759,123709823754443),(760,69823731007767875035005007),(764,62871780481830026556358790),(768,3948026620722459328591),(770,127008023134415),(772,114363102478407),(773,1657386792460812368),(776,1035946125889749192),(777,837771247731761298),(778,1121530463809020113),(779,12507342888122402275394),(784,3383659),(785,3416427),(786,3481963),(787,1085494518957662409),(788,71032730754029767500349595),(789,73753441132045579415355603),(791,936862532081139847),(792,1085489020191482032),(793,2312442308819152052944432278290450),(794,15101239470),(795,133605361377430),(796,3383667),(797,3416435),(798,3449203),(803,837771247530205330),(805,113812742193233),(806,247614909555980318217855107106),(808,1121531013631901917),(809,299613227610306595872917962786),(811,63778922938460),(812,1612413468148555846),(814,1121528814205984976),(816,133605831123122),(817,12987016787982040105039),(818,12766097270135124099163),(820,11678244918),(831,136349642858551),(847,11326598117525976858630),(863,856725842479827993193997885522),(865,819735405792378934),(867,102264380407942),(870,981864992377716826),(872,8264852994036614611039),(874,10552321323364753031182),(909,117661569892447),(913,119861130018911),(921,1053965468711075935),(924,133605361377478),(925,95667176218673),(926,12322934001327489499206),(927,113813011112078),(928,2028466290842674116885172300431366),(930,6420237140058287759494),(931,932357836364963985),(932,3468240113826888073230),(933,3449209),(934,114363102478471),(935,57494040027610030316928122996459798619),(936,1094503917638443206),(937,1544788004811014232),(938,1697910392141578320),(939,1585320401054597151),(940,2028466291749516060052333485178886),(941,2892063),(942,1589822347588845582),(943,3506270),(944,51679127093270),(945,51679127060494),(946,3383390),(947,544992735825428536),(948,1085496717980836042),(949,120409074024603),(950,2891870),(951,53332622901328),(952,465545327549641549699088304010208299548742),(953,8892141388779387945105),(954,3481959),(955,1914086473058533414),(956,12987016787982040137807),(957,4464634545523806421080),(958,36573843362457421347078166),(959,1058466873409683663),(960,120408201470107),(961,1094495670428688586),(962,936862535235330183),(963,71637378225854510466957447),(964,116562259992721),(965,1058469622188753101),(966,113813010628679),(967,6937420966373282454330931436748870),(968,129204093173790),(969,111829918476946138467065927),(970,123159933337695),(971,69521130771167260804972683),(972,111225640025567413313937456),(973,124523824041332733221929008),(974,1094477525801844870),(975,1396182408629731366),(976,136355885252793),(977,8892366588004559020166),(978,69521315265630145689002184),(979,8634058125577939419334),(980,134156726853715),(981,3514721),(982,3481935),(983,3514703),(984,990912328639307915),(985,8080642287067997487238),(986,3383643),(987,2892123),(988,1013431426891784399),(989,1040449725382910154),(990,3440734),(991,123159665033311),(992,123709286916303),(993,1445686270402805782),(994,3449175),(995,2810143),(996,4169401061505434845263),(997,3383639),(998,1013405581253943375),(999,229255959904348),(1000,6308692016),(1001,2892119),(1002,123615875086320927760375818),(1003,3416445),(1004,123159664902239),(1005,53332622934096),(1006,71637525682697013197258844),(1007,1062978718233223343),(1008,8855491093357478527050),(1009,1117026313418997970),(1010,1094504467595583658),(1011,1085496168627699916),(1012,3383631),(1013,29319919527915216276021265),(1014,3416411),(1015,2842967),(1016,968388282987126926),(1017,8296213658008971232580548327227402),(1018,117659422408799),(1019,62871780463815627174445190),(1020,113261375897695),(1021,13208413754460270542886),(1022,95667310641286),(1023,8633787858466026315806),(1024,73148646171804746002489439),(1025,8670987641972487217325),(1026,1121529914053157077),(1027,132505111175335),(1029,3481969),(1030,1117010367009792089),(1031,131957301846188),(1032,1080987070167130256),(1033,833263249520951440),(1034,3039601),(1035,132506252378321),(1036,30225580640746137029001222),(1037,129207784136843),(1038,1116979576859156510),(1039,1666398390298755122),(1040,14020070494803673833564),(1041,1085484072456282316),(1042,7302553858654636807934968194465862),(1043,1058466322848465038),(1044,129207784038539),(1045,123159128031327),(1046,1058469071358771295),(1047,1089990971021230278),(1048,123156980547679),(1049,1103514963975757970),(1050,1085481323140268174),(1052,819750799894364208),(1053,132506252443855),(1054,1058466323049865370),(1055,131953073455153),(1056,12507189738243388162054),(1057,1657386792460615728),(1058,118211393167510),(1059,1094495120404332698),(1060,3449191),(1061,1121528814004502732),(1062,123709890977992),(1063,98967724851368),(1064,968388282987135177),(1065,11678195857),(1066,120410617782426),(1067,128108205932745),(1068,1080963428250878096),(1069,968389382498336903),(1070,121510196510920),(1071,136905439903956),(1072,542282724681472225721445466262),(1073,968389382633021643),(1075,1121530463741853896),(1076,9187564044875917402320),(1077,8966198612941531070638),(1078,100067236315193),(1079,123159128162399),(1080,131953073168491),(1081,1094498968963555482),(1082,1058466322915647686),(1083,544998783139381304),(1084,53332622934104),(1085,120960977158227),(1086,8744279170624489488464),(1087,53332421525578),(1088,29319919527920164951179334),(1089,1085496168627806416),(1090,73752592532275843088703636),(1091,1630365194696540234),(1092,1121528813870252208),(1093,11678245017),(1094,1080993118353596618),(1095,3473502),(1096,8855504637700056121546),(1097,64986183027920525952475270),(1098,132505111232617),(1099,113650834045464184061886489),(1100,1013405584206995505),(1101,64987548258139110620332170),(1102,14430027799),(1103,1441247547934777400),(1104,560804118221902332793359405582657866186786),(1105,13577312604388663763017),(1106,1121523315976511686),(1107,103366625961301253300871193),(1108,616563961450178025523558203472),(1109,127008023134409),(1110,28413003779759008125206542),(1111,277331515939669829996165791810),(1112,8486466158589753508040),(1113,12986944728738332008521),(1114,10551960991959626203153),(1115,33853797224887238302957602),(1116,990912328974901422),(1117,9150679564477508763822),(1118,70126220951341723301773511),(1119,3407966),(1120,1121523315976626377),(1121,508960090515800143),(1122,9150679564477508780242),(1123,8966203116541158547657),(1124,130307229122760),(1125,8560329705974331457736),(1126,1499310),(1127,136905573720243),(1128,1585381974309847132),(1129,990912328638898323),(1130,833265998702641303),(1131,136904701657257),(1132,1425438),(1134,53332622925904),(1135,10551960996359283400718),(1136,508966138500857936),(1137,8966176092743297286318),(1138,1094504467595583690),(1139,1040455772629418119),(1140,12323366345242449625158),(1141,503637179181652529255754080857739783372866),(1142,8966176068551625236614),(1144,118210789040281),(1145,8966176086145489240238),(1146,8080457616942011859078),(1147,134156727894099),(1148,111834198644043773251575890),(1149,508960090515767375),(1150,1099011914909294775),(1151,941305654743367768),(1152,423369154989801494),(1153,4126125181804858188639876288527372633315688537),(1154,1085496717980950733),(1155,66499000721093871629738118),(1156,68008497531913405362946182),(1157,14430126215),(1158,1121523315976364201),(1159,127008761258150),(1160,12986944728738264948816),(1161,73450951463264434129682638),(1162,127008022642823),(1163,27649310768),(1164,968369587665166474),(1166,132506252443860),(1167,65894353330339971014951115),(1169,123709890977966),(1172,123709756670126),(1173,8966176093291911954534),(1174,1666456664482406482),(1175,1085496168560591049),(1176,132506252443822),(1177,8560329705972183711912),(1178,1089998118048161993),(1179,136905573474455),(1181,127008023060630),(1182,21476352177),(1183,1121529364297343187),(1185,29059653680),(1186,1121529364297343197),(1188,1121528813870399662),(1190,1115165220054989884228002361269063500188270598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c37484bd0e9d 0x18b42cd831f0a2a 0x12343b2875f0dd6 0x640c182f908ee) (w 0x16322fac6e307fe 0xa6418146038836 0xe3404a86330636 0xadc30084c10a32)) (q (w 0x151c25e874f0dd2 0x1ebc2cd86030a22 0x1d943af85fb0caa 0x13c417c86db0dca) (w 0x1b8c1ff81830032 0x23dc30045f18be2 0x1b5a301c6e908a6 0x1632107c20f1202))) (q (q (w 0x1d942fd86e307fe 0x118c17d843c8c7f 0xf8c15784b3088e 0x180c038817306ae) (w 0x60c00c863f092e 0x1d942fd86e307fe 0x1ef4424875f0b36 0xbee23b85f10dce)) (q (w 0x1c41ab85010d7d 0x18cc18d88dc8be3 0x180428c838d012a 0xb742f886e9056e) (w 0x1de4375849704d2 0x144428d8547097a 0x13c436d86e505f6 0x1b8c1ff81830032)))) (q (q (q (w 0x166c3b286550bf6 0x1de20b5c16b0ebe 0x1d9437183ff0bf6 0xffc1d285f085f7) (w 0xa6431943a58032 0x180e21c8303071a 0x13bc33781950ee5 0x180c277c3150642)) (q (w 0x18042608519012a 0x1bac1d286e9056e 0x14742a384bd05f6 0x5ac29b853f0a22) (w 0x17ec32a87af0b36 0x1b943b2875f0b52 0x60c00c84f10db6 0x17220b5c6e307fe))) (q (q (w 0xf8c1e183bf0562 0x142430683570756 0x111c27884a104b6 0xf400d85b48563) (w 0xd641b0831b062e 0x180428185190612 0x166c3d783ff056e 0x17c217dc2710ebe)) (q (w 0x151c25e858d092e 0xbec37482b10a22 0x2124138846308ce 0x17ec32a85e90b36) (w 0x1d943af87bd0dce 0x1b6c37284770bea 0xffc0c180190d7a 0x14dc0c142b18dc6))))) (q (q (q (q (w 0x118c23e83b685f7 0xf0c2e4860d04b6 0xc7c3e484c31222 0x1b9429f83a50dd6) (w 0x60c27886bd0db6 0x1ef442485fb0b52 0x1d3c37382710942 0x14442a384bd0032)) (q (w 0x1d9432a82b105f6 0x1d7c2cd86e307fe 0xe8c474435985f2 0x151c25e85e109ce) (w 0x12fc37583ff0caa 0xd6437482b70c02 0x1ebc17d85110a8e 0xffc3b2875f0caa))) (q (q (w 0x5ae0b582b10dc6 0xde42ed82010801 0xf440b4894c8403 0x81410383170d42) (w 0x10ec21e80cf0cf2 0x246414a86e70dae 0x1c447188cd0ffa 0x1af436d86e5083e)) (q (w 0x242c2ed87bd0aba 0x8841bc83b9015a 0x5ac37082010a7e 0x6437187650bf6) (w 0x77410742b18306 0x1bac24d84530a1e 0x151c15886e9097e 0x14fc288851b0442)))) (q (q (q (w 0xee405682010a6e 0x60c2ed8379076a 0x640b586e10dc6 0x2412100c7650caa) (w 0x1b9c47982710cb2 0x83e23b848d092e 0x10413882e70dcd 0x24441e185b90b9e)) (q (w 0x1bac18f87c90632 0x1b6c37284a1041e 0x5ac37086e30306 0x1d9431685fb0032) (w 0x1ef4424875f0f5e 0xac623b82010dbe 0x8c436b81670ab5 0xf1c16e85bf0cf2))) (q (q (w 0xeac13483c3077e 0x14ec284835706e6 0x60c35e86db0dca 0x640b586e10dc6) (w 0x9bc18142fb84e2 0x151c42784bd0946 0x119c17d85110a3a 0x1b9c229827108c6)) (q (w 0x1bac2468499092e 0x11dc15886e90a2a 0x18b437180190306 0x17a43d787650caa) (w 0x1b7c3de88490ebe 0x9c449542018402 0x1de4371426f84d6 0x10f2158c7650bf6)))))) (q (q (q (q (q (w 0x14742a384bd09de 0x1bac29b853f0a22 0x17ec32a82010562 0x1b8c0c180190eca) (w 0x1b9c1c8854c8403 0x134c28a86e905ce 0x13c435e86db0dca 0x1ebc3b2862d0dc6)) (q (w 0xfe42ed86df0ebe 0x5ac37081830402 0x1a82158c4770032 0xd1c33780651116) (w 0xf1c157867905ee 0x1b6c2ef8303060e 0x16420284f10d7a 0x213c26686e30d0a))) (q (q (w 0xbec28d82690a3a 0x114c23b827108ce 0x1b9c3de8849041e 0x176c36f8499091a) (w 0x1ebc2f4820107f2 0x640b586e10ebe 0x60c15886eb092e 0xc6c21b854480b3)) (q (w 0x1234373827100b2 0x1b6c37282b10dd6 0x10143af85e909e2 0x176c36f86e3080e) (w 0x1b840c1820107f2 0x16e202cc01902d6 0x1043b885cf0786 0x1b6c37284a104de)))) (q (q (q (w 0x62c2ad420f89e2 0x16b415084df0b7e 0x83c3748515097e 0x1af436d86e5063e) (w 0x1d9431684f10a4e 0x10143af85e90f5e 0x176c36f86e3080e 0x1b840c1820107f2)) (q (w 0x83e02c801902d6 0x80c10380bd03c5 0x1664129855b0302 0x1b5c21f83c30b7e) (w 0x1af436d86e509e6 0x1d942fd85a909e2 0x14fc11087bd0aba 0xfe42ed86df00b2))) (q (q (w 0x1b841008405080e 0x64371816b0306 0x9c40b184e6817b 0x10dc13085dd0f1e) (w 0x1bac05e83150636 0x176c36f8059041e 0x188c1fc8405080e 0x1d7c45f82010bd2)) (q (w 0x1b8c27886db0dca 0x16600c816b0dc2 0x5e205ec8530e75 0x58e27384ed0992) (w 0x5ae22288990839 0x13820bcc62b0a11 0xf743b2862d02d6 0xaac23b82630c6a))))) (q (q (q (q (w 0x5ae00c805901a6 0xaac0b589290dc1 0x5ae00c805901a6 0x806222813b0839) (w 0x5ae02c87cd02d5 0x2aa107c4511181 0x98c17c83b50a02 0x19542a384bd01a6)) (q (w 0x16400c85110eca 0x19bc097839e84c3 0xa942228201083a 0x1ba4131863504c2) (w 0x1d9432a8547097e 0x34c0b585370a22 0x8060c180590032 0x18341d880b10aad))) (q (q (w 0x6c12d86790eb2 0x13842338463017a 0xa5435e86db0dca 0x2c426b82528163) (w 0x9bc18183070572 0x1d3c37382010dbe 0x12f426184bf0dd2 0x17a42cd88490a8e)) (q (w 0x16a431686550f5e 0x1b843b2875f0f7a 0x14dc28884f105f2 0x34c0b5853f0442) (w 0x2c60c1801900b2 0x15f205ec9230bb5 0x1b9c12d846308fa 0xabc2e7886b0b76)))) (q (q (q (w 0x1b7c13783030082 0x130c25f86e9017a 0x19543d788490a8e 0xf743b2875f0f7a) (w 0x13c435e86e50162 0x5ac29b851109a6 0x1f340c1801900b2 0x114410840b180b2)) (q (w 0x14740b187e6817b 0x205c24b85370a7e 0x98c31a80b10dd6 0x60c02c801901a6) (w 0x6442b80d28163 0xd2c44f416b80b2 0x8843b285a9088a 0x2c41fc816b0a7e))) (q (q (w 0x60c00c805901a6 0x2c41fc89310dd6 0xabc304401980b2 0x1f2c3da83ab07c6) (w 0x99c1c240598bc6 0x11ac058c353111a 0xb3c458830d091a 0x3a409386d482d7)) (q (w 0x1f2c1d5835707ee 0x10ec30385fb0ac6 0xc34187826b00ba 0x11ba093c0190dba) (w 0x11c15e4183850e 0x17403a86d48403 0x98616282688423 0x17442e3825d04a9))))))) (q (q (q (q (q (q (w 0x84022808d0ab2 0xeb41d583e307ca 0x10e42fd87cb0f6a 0x3a407f86d48043) (w 0x1741d5835707ee 0xc34187874d04d6 0x9760d781a881ff 0x9ac373844908c5)) (q (w 0xac618687bb04df 0xd5c302826f0769 0xac4157887f04df 0x69c26287fc8573) (w 0x9a422784bb0cf2 0x1eec13e805d08aa 0x69e186830f0e9a 0x81c0b381691031))) (q (q (w 0x1b9c056891910da 0xf8c1ab86050772 0x3ac0d382af05a6 0x1b5c350858b01da) (w 0x16943da8243048e 0x181c2fd86d90ac6 0x1af436d86e50876 0x1baa15ec0190dba)) (q (w 0x12cc25e84c71142 0x69c373845505ba 0x1af436d86e50f76 0x21b427b8900834f) (w 0x9ac056891908c6 0x18141da83b90dce 0xabc169887f06ae 0x1b6412186d7034e)))) (q (q (q (w 0x1ba446c843d053a 0x11dc00c86dd0572 0x15843b285fb0aca 0x1bb43de88490ebe) (w 0x73c2bd8590834f 0xa243c283ba839f 0x240427b84628573 0xabc36b84d510fe)) (q (w 0x23642598213024a 0x139c37584bf0dd2 0x1154373853f0442 0x9ac00c86dd0c0a) (w 0xe5c1dc80ad076a 0x12f43de884910be 0x1bb43b286550a8e 0x4960d385370a22))) (q (q (w 0xac4157826f07c5 0x84e0368312834f 0x494137c3150fb5 0x1b43fe41258dc6) (w 0x1d43a2406d80de 0xabc18984b70056 0xeec1ab837107c6 0xc2c25942e7876a)) (q (w 0x10f42fd87b505ce 0xbde18a80190dba 0xbdc2fe84bd0f9d 0xafa17bc315087a) (w 0x10f217dc5770b96 0x1b9425082fb05be 0x19a21a5c0450db6 0x234350854b018a))))) (q (q (q (q (w 0x9ac02e83b10fe6 0x1af436d830d061e 0x1baa062c0190dba 0xd6623b848d0c16) (w 0xd6429f84f304e9 0x11dc13b846286b3 0x144404985370a96 0xe4622484f909fe)) (q (w 0xc541c883590dcd 0xad42bb85bf018a 0x1b941a586e908ae 0xf0c00c86bd0db6) (w 0x1d9431685fb077e 0x18f442485e90ac2 0x11415788790f7a 0x1d7c2cd83e307ca))) (q (q (w 0x49436f86ed06be 0x1d7421e40c58dc6 0xc5402e81290d42 0x1b74167830d0626) (w 0xac2092c0ad0032 0x17ec42482c311a2 0x1d943de826908ee 0x1ba422b88c10306)) (q (w 0xa1c1b683bb024a 0x1b7437686df0c0a 0xe5c3bf42b58032 0x14dc42f834b8736) (w 0xb3c186827f02d6 0x1dfc208868482d7 0xe7e1e388a68723 0x4641d8805d0f19)))) (q (q (q (w 0xe441ab88d90186 0x1b7416788cd0dae 0x1f2c30385630032 0xe840b582150bf6) (w 0x1b8c00c86dd056a 0xc5421e80c50dc2 0xe8400c86dd02d6 0x1b8c06286e1056a)) (q (w 0x14fc118827482d7 0xe960e5855a8723 0xc9426e83d18b7e 0x11dc24686eb097e) (w 0xefc1e386790722 0x1af436d86e50786 0x1d942fd862d06b2 0x5ac22b88790dd2))) (q (q (w 0x31437086e3056a 0xdec11e83f682d7 0xc3c02787fd0352 0xe6c45c423d8572) (w 0x203c10a861504d2 0x12ec0d7823d05e2 0x21c215ac2cf0966 0x144413385470fce)) (q (w 0xd66374853710be 0x118c168826b0f65 0xac615c84490562 0x1ba4158847706b1) (w 0x212421e83150dda 0x1d943de85fb0caa 0x6436e86df056a 0xa9c42f42b58dc2)))))) (q (q (q (q (q (w 0xb3c458830d04ca 0x9a41a586148723 0xe441788215101e 0xb3c25984bb035e) (w 0x150c3c9439188aa 0xc3415784a510f2 0xd6423b846304d6 0x195422480190dba)) (q (w 0x1ef431e88490eca 0x1bb437488bf0c46 0x115415a83a10722 0x6436e86e10dce) (w 0x5ac3b285fb11a2 0xc42062c6e3018a 0xa1c3dd82b900a2 0xad6302837b02d7))) (q (q (w 0x2c21acc1190d41 0x10441fa40b1859e 0x1661af80588723 0xa1c0b580a30775) (w 0x203402c416b8c0a 0x314371816b0dbe 0x16637680190dba 0x174056812906b1)) (q (w 0xabc28985d48253 0xdc4223806d0626 0xd5c41785d71022 0x1bbc3028287126a) (w 0x821acc6e10dda 0xd6436f880d06be 0x1b6c2308059062a 0x1b8c00c86dd0d7a)))) (q (q (q (w 0x1bb437084a1018a 0x12cc13e87dc8043 0x6436e830d00b3 0xd5c2e2887886b3) (w 0xabc16983e30ffa 0x6436e82b906b2 0x1eac468875f0b36 0x203443c43598ebe)) (q (w 0x8422a83590803 0x1b8406286ef0dc6 0x18f449682e68043 0x1d7c3de87dd0b36) (w 0xd0428980190dba 0x24d40b5882f06ae 0x6436e82870c0a 0x20ba173c6ed0dc2))) (q (q (w 0xc3a1acc26504fa 0xb4c25d804f809e 0xdc42e282bc883f 0x131c134841f0ffa) (w 0x1b7437782b9093a 0xbda15ec4550032 0xd0419982690a26 0xb9c22a8359057a)) (q (w 0x1b8400c86dd0dde 0x1b8c01084010dda 0x115402c4021818a 0x1b7416782b5061a) (w 0x4941dd40598032 0x49600c86dd050e 0x115423c887d0965 0x16418a81250dce))))) (q (q (q (q (w 0xb3c37786ed0a26 0x16637580190dba 0x1b7a15ac27f0619 0xb3c40688ff024e) (w 0x314093c0190dba 0x31437180590dc6 0x49437140598042 0x2344167823c824b)) (q (w 0x144c2a3865b0f56 0x12cc25d84bd0992 0x1bbc371812508aa 0x8416786ed018a) (w 0x49c02c80190dba 0x8606286e30042 0xf5c1dd89190cf1 0x496162876880b3))) (q (q (w 0x1dfc1fa80a707d9 0x8443c64127859e 0xd5c07480a70756 0x846167877f07ea) (w 0x8f600c816b0db9 0x60c23b85130a5d 0x17fc3a580190dba 0x1bb437786e30872)) (q (w 0x115c11e80c5062a 0x1c449423d8042 0xf5c02c83bb0cf2 0x11d40c9823d00b3) (w 0x1bbc37182870306 0x1b740108457018a 0x31437184010032 0x195441086ea847b)))) (q (q (q (w 0xee215ec6ed0eca 0x12941ab83e10192 0x127429484bd09f2 0xd6433c82bd034e) (w 0x1b74370887907ae 0x166c2b084490032 0x1ef431e88490ebe 0x1bbc37388bf0c46)) (q (w 0x14a415840c98dda 0x21e4481835709f2 0x6436e80c907ba 0x1ef431e88490892) (w 0x234437686ef0dce 0x1ba420087650bf6 0x3143718021047a 0x12040b384648043))) (q (q (w 0xeac13588f8818b 0x69e13e80708193 0x1c411ec37704d1 0xac6145827f0ffa) (w 0x156c30f864504bd 0x97e26d84df0316 0xaf62e4864308bd 0x21aa173c01d04a9)) (q (w 0x23440b542f7859e 0x97c19282bc86e3 0xd5c43f425f8a8e 0x1d44249807107c3) (w 0xb1416986e10562 0xac643582f7055e 0x1d94316865504bd 0x1b9415886e9097e)))))))) (q (q (q (q (q (q (q (w 0x1bac27886bd0db6 0x1b7c1df83c308c2 0x1b74377876d06e2 0xe4c15e425f8032) (w 0x1ff4169830e8563 0xcb415c866f00da 0x142215ec43d062a 0xdc61b782f78a36)) (q (w 0xed2158c2b10a8d 0xdf415e41a7834e 0x6436e86df034e 0xaf637580210dc6) (w 0xb3c1f6c87f0dc1 0x9ac1d1830d055e 0x1354306825b08c6 0xc5419282b10b92))) (q (q (w 0xf0c25086db0dca 0x1954424843d077e 0x1bac27887650f7a 0xaf400c86dd0dce) (w 0x8404d825f0eda 0x11f42bf444f8dc6 0xc9422f84db0c82 0x228c2a382b10726)) (q (w 0x12fc3b2862d0caa 0x97c373844f0dd2 0x1b8c35e86db0dca 0x26c375802109e2) (w 0x2034137816a84bf 0x9be00c86dd0a4e 0x97c1e2876d0579 0x228215ec6e30136)))) (q (q (q (w 0x1d9431684db064a 0x1b9415e86e9097e 0x11e41ea86bd0db6 0x1b8c04d826f0dce) (w 0x208a12fc25f0dd6 0x14040c1426f8666 0xaf6246841b0c0a 0x9a419c84970fcd)) (q (w 0xccc15c85f8889f 0xdbc0b982690972 0x214223ec1a706fa 0x123405e449b8672) (w 0x12de13185e6817b 0x14dc29f851d02c5 0x14740ca831c82c7 0x14fc27384ed0fce))) (q (q (w 0x142218ec48d0836 0x22c43cb82db06e6 0x135e22782650a36 0x1ff424b82d308f9) (w 0x69c1be82b902c6 0x13be0d3836f04de 0x128c1ab837907d9 0x9ac09484630772)) (q (w 0x18ca094c30d061e 0x1ff41f18089071a 0xabc16182c70dc2 0x12f427384770252) (w 0x1b9421e829d0562 0xae41d084f10db6 0x15843b286550bf6 0x1ef4424875f0b36))))) (q (q (q (q (w 0x13bc37482bd0dce 0xb7400c86dd0dde 0xfb61b8844e8253 0xaf427784530252) (w 0x4a600c86dd0dde 0x114c094833307d9 0x6436e82bd09de 0x250c2fb41298dde)) (q (w 0xabc0e383e30a76 0xd5c27586e10a36 0x5cc47982691162 0x12dc0b1849700e2) (w 0x2f600c86dd017a 0x1b5c07681690ab1 0x11dc23388cd11b2 0xf9c27383610746))) (q (q (w 0x1b8415782ed07c6 0xb743d288b10b7e 0x1af436d86e504c6 0x1b9c36f83bf0786) (w 0x1ef42cd884909ae 0x2f418e84530ebe 0x6436e86ef0252 0x58e049854a817b)) (q (w 0x81401e80610aa6 0x30c22581190392 0x169436b88d904a6 0x88411885b10ac6) (w 0x146c21e853b0c0e 0xccc19c866f04d2 0x19e405e83150682 0x26c09486df078e)))) (q (q (q (w 0x1b8c35e86db0dca 0x1bbc00c86dd0042 0x654276409b84be 0x9a41b78070817b) (w 0x5ac1b7826e80e3 0xb1403841298c0a 0x144186407188fa 0xce413e82b90622)) (q (w 0x1460d3837d00e2 0x2e401d82dd0b69 0x8143fe8269003e 0x774054836f0406) (w 0x233428585090dae 0x23642a385110a56 0x1b6c372849d097a 0x1ef42ae85270d7a))) (q (q (w 0xc5415c88bf0fae 0x10ec21e83d5079e 0x1443b285fb08a6 0xee00c86dd0252) (w 0xce413e87390f4d 0x1b74028803b04c6 0x149c200403b8032 0x97c01086e30076)) (q (w 0xbac42e40218136 0x1462ca81e08077 0x802038c333089d 0x188c40584a71146) (w 0x112445f888f0fc2 0x12fc00c86db0dca 0x1d8a04dc6e90dd6 0x1ef43e283af05ce)))))) (q (q (q (q (q (w 0x16fc2bb85b30faa 0x101c20284370652 0x5ce24681828253 0xb0c23184770fcd) (w 0x656188830f04d6 0x69e29783150ea9 0x60c23a849100b1 0x18a41a94059850e)) (q (w 0xc4c015891508aa 0xfd448380fd0512 0xb2c1344201859e 0xeec23a82ab0062) (w 0xa1c0c188b902d6 0x80422b809b0dce 0x1a14203840507f2 0x1b8c01083ff0dc2))) (q (q (w 0x80637680190dba 0x1b4118c28b0625 0x29c07d88110ffa 0x2c41fa838508aa) (w 0x1b6093877f059e 0x1b641d5876b10f5 0x15dc00085b304aa 0x1b9421f83290252)) (q (w 0x10141fc86bd0db6 0x841ff86e1080e 0x1d942fd80190dc6 0x2032000c75f0bd2) (w 0x1b9c00084371152 0x1b4374809b097e 0x1b7437582010dbe 0x101c20283f90032)))) (q (q (q (w 0x8434283ff0dc2 0x842000c6ed0dc6 0x181c2fd85630f96 0x49c18a86e3087e) (w 0x6436e802107f2 0x12ec26481a880db 0x203420d84550966 0xdb41a586df00da)) (q (w 0xfd413480fd01f6 0x1dfc16783330672 0x1b8434283f9024e 0x1b74371802107fe) (w 0x144c0d3406d8032 0x5cc23b86ef02d6 0xdb4227409b8306 0x3a41fa83f30586))) (q (q (w 0x2c60ca805d022e 0x14bc1b3829f0c2d 0xc5405886ef0a26 0x158431d8849087e) (w 0x22fc3de85fb0c92 0x1b9c22487650ebe 0xfe436d86e50136 0xffc3708407080a)) (q (w 0x1b7c37486e30042 0x1bba04dc0190dba 0x1c202cc17300b2 0x23aa038c0b11172) (w 0x1c4377851307aa 0x1ef42b0863b1092 0x1b9c224875f117e 0x1b9436f809b00b2))))) (q (q (q (q (w 0x101c20283f90db6 0x1b8c01083ff0dc2 0x16637480190dba 0x1e2038c4571291) (w 0x192421f852f053e 0x23d41f940798bf6 0x32414583570f62 0x26e297847708de)) (q (w 0x1ff4074837507e5 0x1740168269022e 0x11bc1888475091e 0x1ff41ab88d28163) (w 0x2c4135828b0756 0xc5407f82d10586 0x26c32787ab087e 0xffc370868507f2))) (q (q (w 0x1f2c2b780190dba 0x118428980790c72 0x84202840709a6 0x1bbc37286db0dc6) (w 0x1b422b805900e2 0x15da038c6ed0002 0xfc231854b053e 0x1d8408b80c10752)) (q (w 0x25c1ab83f301d2 0x12942a084fb09f2 0xc5407f82af0952 0x188c31d8849087e) (w 0x1ef42fd85610bd2 0x11243b2875f117e 0x1b6c37280710dce 0x101c20283f90d7a)))) (q (q (q (w 0x1b8c01083ff0dc2 0x16437480190dba 0x1bb4000806d08ae 0x1d8401e8162807f) (w 0xe9c13b84ff0ec6 0x18ec42488250746 0x1b9c22488bf0f7a 0x15dc2e4861d1292)) (q (w 0xfc1e2880d0786 0x1ba422b80590742 0x1b9400084d300da 0x101c20286bd0db6) (w 0x236437686e30042 0x1ff408e885a8003 0x3a407980f70d42 0xfe41bc87b107e6))) (q (q (w 0x400c86dd0d0a 0x1b8c01083ff0dc2 0x1661bf88d2807f 0x1d435080c30881) (w 0xeb41d5826b0622 0xd5c3c083f280db 0x17a421f831500da 0x1b7c3b2875f0bf6)) (q (w 0x1b740008059007e 0xffc37086850032 0x1b601083f90dc6 0x137c156833b0e75) (w 0x1d9425f862d030a 0x9a43758281006e 0xdcc37487fd089e 0xfcc16782d10586))))))) (q (q (q (q (q (q (w 0x1e0400c86dd07ea 0x10dc40683c70cf2 0xfc36f805900da 0xffc37086850002) (w 0x601083f90dc6 0xa1c1dd80a30c09 0xde0c784728043 0x14fa01fc6490a5d)) (q (w 0x229202cc495046a 0x1364129406d84fe 0x1d2c2d4843f0a6a 0x1d7c3de87650f56) (w 0x1d61af83ac80e3 0x22b203cc13b0001 0x1b7a04dc0b506be 0x1f0422240b1877a))) (q (q (w 0x1b7400086350193 0x1fbc1d840fd8032 0x20fc41c40ff87c6 0x12bc3ce8240823b) (w 0x4743f384e705a6 0x3fc1af86ed0486 0xa0436f80b50db2 0xabc135827d054e)) (q (w 0x18d43e0830f0622 0x408d80190dba 0xae43fb40b58cf2 0x2d402e80b104fa) (w 0x4bc09c86a10cf2 0x103408d86e10216 0x1f0407e83f9082a 0x6436e80010c6a)))) (q (q (q (w 0x5f2000c68500f2 0xe6c134401989e2 0x2c622885d680f3 0x2d6292816109a1) (w 0x3f601880a30299 0x12ea07fc22f0dfd 0x12141db410b88a2 0xf5c43c411b8906)) (q (w 0x3ac0768556823b 0x10542098268824f 0x1d1a0b1c4450253 0x3c361416b858a) (w 0xc4a0b9c00b0022 0x1f4c3ab417d80ee 0xfd405383ee830b 0x69e0b78470832b))) (q (q (w 0x5fa100c2e905b5 0x1144448417f8326 0x1ea4443421191ca 0x9de04f83b884bf) (w 0xa24189807b1061 0x1a0214fc82b0fb2 0xdb41f782bd8822 0x218c3ec879504d2)) (q (w 0x1f64134836d1056 0x20ac19a833b0f2a 0xb9e1fb87948597 0xc3c18ec0731061) (w 0xc4219ac2cb1056 0x502037c28900de 0x9f413484c501ee 0x1bc36882c30622))))) (q (q (q (q (w 0xcd416887d90596 0xfca19dc82b0f2a 0xc4413e833b057a 0xb2c03786d106f6) (w 0x1f64415833505a2 0x1be415831d0f2a 0x1f62165c4770559 0x27c1fb431d876a)) (q (w 0xa243ca86d10772 0xcd63ec882b063a 0x1a9219dc6510a6d 0xcd43ca82e70206) (w 0xaf613e82bc8207 0x20ac3ec831d0f2a 0x9de13b83f285cf 0x40c16886d105ce))) (q (q (w 0x1f6418e82890f2a 0x9b442f41039056 0x13e440a84da84db 0xb9e35d881d08f2) (w 0xc3c18ec0771061 0x1b443d18269058e 0xdec230828904fa 0x1f643ca810306da)) (q (w 0xae436842c79056 0x1e543ec830d05a2 0x20ac163826f1056 0x1e54081836d06f6) (w 0x85413442c78fb2 0xcd4131826c866b 0x1f643ca837906da 0x20ac161830c866b)))) (q (q (q (w 0xabc186434b8f2a 0x136c3168621110e 0x1bc336832d1056 0x1b421b3c4bf0d5e) (w 0xb2c012830d05a2 0xd2c13483bb06ce 0xdec230882b066a 0x19b419682e706da)) (q (w 0x1ccc25f86af00de 0x1ae440082c70d6e 0xd5c3ec879506f2 0x9f413640258206) (w 0xcb425f82e7004a 0x1ae440082c70d6e 0x40c1ab837906da 0x1e5441587d90e66))) (q (q (w 0x1184037866d0d5e 0x1be178841e804b 0xa2413e86d104d2 0x20b441584b30fb2) (w 0x203c24d82688207 0x6bc081887505e2 0xdb422a84b30976 0x20ac3ec837b06f2)) (q (w 0xed2081c82d0f2a 0x20ac3bf87d9057a 0x118401281030f2a 0x13e42ce8206804b) (w 0x14dc29f85110442 0xed407e83ba8207 0xa1c22b8475057b 0x20b43ec80250d66)))))) (q (q (q (q (q (w 0x1ce4415879505a2 0x9435982870f2a 0x1b42163c7d91056 0xa1c1da829f06f6) (w 0xb1c01286b31056 0xc4c18e87d90f2a 0x1acc3ec8287058e 0x1df2012c82b004a)) (q (w 0x11bc23a847702ca 0x1c241228830853f 0xd42012c025084e 0x1f0c12942c785d2) (w 0xb9e05081508597 0xfdc1fa8395081d 0x7c219ac2a5063b 0x143c284834b83ea))) (q (q (w 0x806100831086cf 0x143a1bac3790a1d 0xe8e1bc850903ea 0xde41d181f10a1d) (w 0xea612680248747 0x5ea165c2250595 0xef623784750326 0x97625d825d0965)) (q (w 0xc3a1f6c28708e9 0x9a219ac313066a 0x47c01243f78506 0x10060908024823f) (w 0x103e18788610625 0x13f221bc2ef06a9 0x108437044418c76 0xeea227c3a90dc6)))) (q (q (q (w 0x2114134447d850e 0x12761dc836d0937 0x100424e82c3081d 0xeea08fc11f089e) (w 0xea44374401854e 0x960128123023e 0xb6016802f08e9 0x9601283a90f7d)) (q (w 0x11c208fc2811069 0xc5444a4123891a 0x12d417684ba8503 0x103e3fc80008753) (w 0x12d2227c0c30759 0x202c26d449d8992 0x128e34382030b42 0xb5c003828f0779))) (q (q (w 0x774251869a896f 0xb4188831508ee 0x544145847502ca 0x8ec08684b705a6) (w 0x15d41b98399048a 0x884433826906e2 0x12f425d83a9093a 0x184c0cf84b50366)) (q (w 0x66429d81f30af2 0x142c28480a90a6e 0x91c122840e82a3 0x2a4309817906a6) (w 0x10020d9c50b0a12 0x54413281b311aa 0x184c0cf849d0752 0x66429d81f30af2))))) (q (q (q (q (w 0x142c28480a90a6e 0x66c2ab858e82a3 0x3c00586c68333 0x3c2d3419b8022) (w 0x133a0d9c0110016 0x13a427681dd85e2 0x8ee228847483e7 0xe0a1b8c45108e1)) (q (w 0x205c276440f872a 0x9ac2d185f28947 0x1d4c03a44b787c6 0x135e22486fa899f) (w 0x136613182650839 0x6ca26fc4bf0d69 0xb8c32644ef835e 0x13742a384db030e))) (q (q (w 0xb5407d83f4830f 0x13de133835089e7 0x137227ec5750889 0x205c49744dd88f2) (w 0x1234274450384ca 0x146602a81048a2b 0x10d621a802510f1 0xf9a05ec4990179)) (q (w 0xd341344541856e 0x20bc00482908a8b 0x12fc4704387870e 0x544467850a8a9b) (w 0x23f40a8457b8956 0xffc356457f88a2 0x7c4006825c8b17 0x6cc0b8c17102de)))) (q (q (q (w 0x1424287851d11da 0x235c0d9458d88a2 0x1646228851d0b1f 0xb4c472845100dd) (w 0x2a42d382d30422 0x11442c8850b0836 0xb1411e406f8516 0x6bc0d088e50b4e)) (q (w 0x1be13f828b00de 0xb4c13483770b4d 0x114403784bb0752 0x11c2037c27f0516) (w 0x16340d9823d892a 0xea416288e50996 0x142428d851d04d2 0x9fc145845100de))) (q (q (w 0x132e086868080df 0x107c2d3458d814e 0x107c04e858c883f 0xbcc17a82f10fc6) (w 0x114413382c511ca 0xffc1e28880883f 0xb4c108883b0d5e 0xddc35687230b4e)) (q (w 0x15d4355835706e6 0x5c4238458d88a2 0x6bc47681b30922 0x114447284bb0422) (w 0x16463ce86a482e3 0x142428f817105a6 0x107c13486610b1a 0xa2c13f806f0d76))))))))) (q (q (q (q (q (q (q (q (w 0x1be1358451050e 0x1f8a145c3b9051d 0x107e16b82670b9a 0x1144164887304d1) (w 0x1e7411f8285083e 0x15c03784510d4a 0xa3c0048382847f 0xa341be85a6883f)) (q (w 0x9a4164841e8b1b 0x2ac1bf85a68b3b 0x16342ce8263050a 0x15c11f850f0cc2) (w 0x8fe0378451095e 0x247c1bf82d50b4d 0xa0c14287e30b43 0x8fc1d4806f04ca))) (q (q (w 0x28414545a388a2 0x127424f428b8012 0xa343c388cb02ba 0x142428f828b0b4e) (w 0x12d403782d506e6 0xea42d182690cc2 0x132a145c451047e 0xa3c1b78509073a)) (q (w 0xb5c003804b00aa 0x168c13485750516 0x1bc228823f0752 0x142428f81708097) (w 0x1144133866106de 0x5c60d286a080ab 0x8fe228804b0976 0xa342c680550fc5)))) (q (q (q (w 0x1f8a02ac04b08a2 0x1a92145c451083e 0x6bc3c381e783ce 0x198413384bb11ca) (w 0x154147828b08a2 0xa2e025806f047e 0xdcc284851f0f0d 0xf242dc441f84ce)) (q (w 0x1041d585cf0782 0x136c31687e90f96 0xd5c043866d0646 0x1adc24f87e3032e) (w 0xb7448282f505e2 0xb4014841f04d2 0x1c6c465828f08ee 0x128435886a70d56))) (q (q (w 0x1aec03786a904d6 0x12ec47281af097a 0xa2c1ee84510096 0x211c02980548053) (w 0x12c25d828b0052 0xdfc3f1402988a2 0x1561e6822a805b 0x1a8c0ba824304b9)) (q (w 0x39c33b83cd0456 0x1e841ab80fd013a 0xb40bc85110fc6 0x1aac38d823f0b4e) (w 0xa0c14282a9121e 0x1aec025802904ca 0x163a014c06f08a2 0x168447284bb035e))))) (q (q (q (q (w 0x1bc2288263050a 0xb6014851d0a36 0xea4472849509dd 0xb4134859d1196) (w 0x146c03784510b1a 0x6a2016c0290a3a 0x11c401a816f11da 0xa422881b3092a)) (q (w 0x12c0cf86a48097 0x147428d82690752 0x12e228850f0052 0x143c02582850b21) (w 0x542016c451005a 0x1144025c50b03ca 0x2a446781f0810f 0x27622885090a16))) (q (q (w 0x21c04e81eb02a1 0xa4228802d0a16 0x12d42bd84ba805b 0x1144014802d0342) (w 0x243c106853e810f 0x21c28d82690926 0x24340d981a10752 0x1144014802d03ca)) (q (w 0x2761228274810f 0x23b41d482690926 0x114428d851d03e2 0xa4016800d000e) (w 0x11440438151010e 0xa0c2d040298052 0x1bc25d83a904d2 0x1984287802d000e)))) (q (q (q (w 0xb40b884510052 0x131c24782688053 0x5d412281f0805b 0x149428586a102c2) (w 0x11d40c9849f04ca 0x13440b080290ea2 0x11443c884b50752 0x9a428d815080df)) (q (w 0xea401487510926 0x1a92043c4510f22 0x9a4330808703d6 0xa43a8806f0926) (w 0x1be22887910752 0xb40d981e70cc1 0x11d40c9806f093a 0x1e4425a80290ea2))) (q (q (w 0x7a4330406f88a2 0x64c24e802d0366 0x12d4014875108ea 0xb603784510f22) (w 0x21e132851b0161 0x1f8c073c49304d1 0x1d440548509010e 0x11443c883a90052)) (q (w 0x2d2037c02d00de 0x142c33082690926 0x12d41d4802d00de 0x114401487510f22) (w 0xb610e83ba8053 0x1be19f8073061d 0x21e2248777111d 0x2d638a83cd0cf9)))))) (q (q (q (q (q (w 0xd2a0b8c2ab093d 0xee428480a10432 0x15e20cfc66106de 0x10c422741a18022) (w 0x1d621480748367 0x237a0f2c43106c5 0x109c3af41e78862 0x86612b82fa83d7)) (q (w 0x662084c42b0211 0x11741db4199828e 0x46e22d811a843b 0x194a04dc42d0135) (w 0x10cc2f2422b88b6 0x95e2128662847f 0x36606c800901b5 0x1de206dc423073d))) (q (q (w 0x10943e44275884a 0xa2e2158600850b 0xaa62a8856900d5 0xb7633085250a15) (w 0xbd600380090209 0x22f217dc3f907e5 0x1192191c75108a2 0xb3c19a434b8892)) (q (w 0xd4236817e86c7 0x11c4487849e82ff 0xb06160848686ff 0xe7e03d80770b4d) (w 0xeae25a83a909a1 0x2c00780110025 0x1c9c03a87248027 0x27c06b43b78e6a)))) (q (q (q (w 0x3c00881528783 0x440a6441f8016 0x10a61cb85228847 0x8c2227c4790a61) (w 0xde4284423180f6 0x11c61bc890a88db 0x12d2155c2ab0a7d 0xbea265c3ab0362)) (q (w 0xb3c45842fb86ae 0x1ae401486b489b7 0xed41f5830c8053 0x2c0a743eb84fa) (w 0x47433e44ef8022 0x13b208ec0250e12 0x30c103451f8682 0x149617383b88a47))) (q (q (w 0x15a606380cb029d 0x1f420f8c00d03e1 0x10142e44579844e 0x101c20285be8af7) (w 0x163e16a84ba8b1b 0x15ea2c8c3d51165 0x5dc473457b880e 0x7e00f816c8b3b)) (q (w 0xc422d0c08f03c5 0x189425345a380ba 0x16b61ff843c894f 0x3f22d9c2cf0329) (w 0xb3c3a645b985a2 0xda61c683688b77 0x8f6228816f0479 0xcc2245c57d0915))))) (q (q (q (q (w 0x6bc0f9433180ca 0xb1425c41f38a2a 0xb2425c457d898e 0x19841c145c5898e) (w 0xcb42d645cb8a1e 0x173605f854a8b5b 0x128a1e8c32507a1 0x10dc18745cf892e)) (q (w 0xa6c24444378e7e 0x173214dc46508d2 0xcf427644898172 0x20a402983348b9b) (w 0x17b41ed40538976 0x6c425c43db8b02 0x133442545d1835a 0x1512266c4eb09da))) (q (q (w 0x15162668347868e 0xd36247834d09d9 0x118e23182990a5d 0x3c22eac69f03c5) (w 0x1752078c5510ada 0x94a2eac1490126 0x176e11181c98392 0x177e033806901e1)) (q (w 0x1416282850702a1 0x19ea24ac49508e5 0x13ba07fc67f01fe 0x170c12a44ef801e) (w 0x141e246853e84ab 0x22ba2e1c0eb0b69 0x16322f0c54705ca 0x7d40d045e38ab6)))) (q (q (q (w 0x15442b680ee83eb 0x3541f240ef812a 0x147429d40d587ce 0xf1429a45518466) (w 0x9c42344535844e 0x5cc113801288d3 0x142c05486128027 0xb1c32e40a98a12)) (q (w 0x65c0d684ee82e7 0x68400885ca835b 0x1c442278714858f 0x6842e5450b8e1a) (w 0x1c52008c011083e 0x9720d0c67d07ae 0xbbc20b425d859e 0x84e169821287af))) (q (q (w 0x181449a85b90f75 0xa1c0c185d702e2 0x2c211456d86fe 0xcb4421400b801e) (w 0x108e25f8656801f 0xe122dcc14f0975 0x175e13382c9111a 0xf1e33e83c70e09)) (q (w 0xe7a08ec11d0e29 0x10942c8407d80fa 0x109621085ac873f 0x9ca160c45b0581) (w 0x11742454147828e 0x117613285ce84e7 0x133a213c4270b3d 0x10ac2a044218842))))))) (q (q (q (q (q (q (w 0x133e0eb85448917 0x3522a0c9050bad 0x99427b40d58856 0x13de0d784ee8857) (w 0x151638283c50e11 0x2272028c00500a1 0x6e4187459184d6 0x8740c341b98972)) (q (w 0x11f40c9856c830f 0x9a20c1c18307da 0x151438a456d9156 0x167e0a783aa8a8b) (w 0x163a2d6c2490001 0x52c27f458f834a 0x15c02745cf8292 0x72611681c8809f))) (q (q (w 0x143a2ebc24d0001 0x105a052c0a5014e 0x111401240a78aea 0x1b8421686a08bcb) (w 0x17b61b783b88bcf 0x17c60f6837d0a1d 0x18422f9c86307dd 0xbb41c245f586da)) (q (w 0x103434442ed84ce 0x17de09d87f6870b 0x8415e815307d9 0x10cc3524021850e) (w 0xb541f742bd8e06 0xdb43e0443385b2 0x1c1421886a48bf3 0xaf412287f88bfb)))) (q (q (q (w 0xa340188474857b 0x17cc2f24601922a 0x942f285f9057a 0x9143fa45e5857a) (w 0x1a922f2c5e50bfa 0x179c1228707085a 0x5ea2f2c5e5085b 0xab440381bb004e)) (q (w 0x9e24784ed08e6 0x102420583eb04d1 0x110c01285e5057a 0x1a0215ec5e5004a) (w 0x94206868f0862 0xaf621682bd0bca 0xb66133837305b1 0x1a221f5c1590b3d))) (q (q (w 0x9415e812f825e 0xfaa012c2bd048e 0xfdc39c424782a6 0xfae1b78610857b) (w 0x123429082370a7d 0xc4a205c41b11ae 0xa941da440d85b6 0x10c60e68672885b)) (q (w 0x12ca16cc84d05b1 0x8941a2444385e2 0x19f433981cd0166 0xd1601281390276) (w 0x4ec20083310ce5 0x1a9420988171106 0x1d7a198c0250252 0x4b42184401804a))))) (q (q (q (q (w 0x10c601285d6825b 0x167e1318265082d 0x29a2ebc51d0835 0x29e489845105e6) (w 0xf5a2f2c2ef0c61 0x15321ebc869100a 0xc7c14284230a52 0x19941084285804a)) (q (w 0x81a294c025118a 0x191a114c22902ce 0x11ac28445e78142 0x137c35b45f38a6e) (w 0x17f601287da89bf 0x143a301c0250ec9 0x18261dc83670142 0x94a1a6c1d50699))) (q (q (w 0x9421d460d81fe 0x1a2412280d28877 0x97a069c4d90832 0x108c14586230a22) (w 0x184212fc2b7117e 0x9412f428b872a 0xe56122868884bf 0x9a220cc025117d)) (q (w 0x136620984150a06 0x1faa309c0250001 0x1a943398709056e 0xfe412287030e1e) (w 0x91408e4615804a 0x13641fc8615026e 0x1c1a08ec43101a6 0xf5c08e8137848a)))) (q (q (q (w 0x9400080d309b2 0xf403180ee823b 0x1ed418283e30916 0xc8421e85fb0fd2) (w 0x1faa031c025056e 0xd5c25b40ef804a 0xf5e01283b90776 0x18a198c24d0661)) (q (w 0x17940ea867301de 0xadc19884170e12 0x1b14381870f0e02 0x114c2ba80d307f2) (w 0x940008245023a 0x1c1c12286e080c7 0x184a031c06301df 0x914000411d848a))) (q (q (w 0x5be0b784948663 0xa36146817708e9 0x1c0c38783f904bd 0x9403183310e22) (w 0x18c370813700c7 0x158405988b480c7 0x4ec3af867d0ce6 0x92435286f10272)) (q (w 0x4de0128703049a 0x94c12d818108c9 0x16fc29585830ab6 0xf3c11585e10aee) (w 0x1f6c1cf8879062e 0x1f5c3d585a91092 0x22fc3af87650f7a 0x4dc05387090e1a)))))) (q (q (q (q (q (w 0x128406984f107f2 0x1c2c38186c500c6 0x9426987150e02 0xe9418c85be826f) (w 0x145c2a1847909ba 0x1924294850b0e1a 0x22fc3b287ed0c5a 0x1c2c36286f1044e)) (q (w 0x9438887150e02 0x105409482950492 0x18c06983f90826 0x1c2212dc703026e) (w 0x1c441fc825b1186 0x40128703026e 0xbac3ef4137804a 0x91409b425b85e6))) (q (q (w 0x14fa09bc0250002 0x97e24b845d127a 0x1a9412f83450e21 0x15242d88001049a) (w 0x4a401286f10e06 0x4dc012833101a6 0x1c42069c0250b5a 0x12e40db85e504ea)) (q (w 0x417582f307f2 0x17ec01287090e06 0x29c14584170eca 0x94069859f00c6) (w 0x412d86128003 0x167c053828b082e 0xb2a000c06301a6 0x942d640638166)))) (q (q (q (w 0x600080ee814f 0x15e2069c0250f79 0x91436b40ef804a 0x936012847a826f) (w 0x4308828b070d 0x1740b281c484b7 0x94c08c8207038e 0x942d885630b4a)) (q (w 0x456012811484bf 0x10fa08cc0250231 0x9408b428b804a 0x44e0128112822f) (w 0xf92165c02507cd 0x941f14319804a 0xf8e012843c8663 0xeba1f2c0250871))) (q (q (w 0x941d843af804a 0xeb601283ac8763 0x1e6a1f3c02507d1 0x9418243e9804a) (w 0xc1e0128306860b 0xc22181c0250605 0x943b14309804a 0x105601287488827)) (q (w 0x240220bc02510ed 0x942e94439804a 0x10fe0128548887b 0x10222ec025111d) (w 0x9413d4041804a 0x156012805484f7 0x1d82232c0250b11 0x94151447b804a))))) (q (q (q (q (w 0x122e012876e8547 0x21a24ac0250a99 0x941594087804a 0x12de012877a8567) (w 0x108a26cc0250cad 0x943b34423804a 0x142e01288fa89bb 0x96a012c02500e1)) (q (w 0x17a41d74071909a 0x5e428e82c684b7 0x13242e884ea858f 0x14a63e383b08a2f) (w 0xd0e1a184e30155 0xc662b887ed0631 0x1eea271c0650231 0x714309452b8586))) (q (q (w 0xc1e2c883068a87 0x8da2a4c75b07c5 0xff41f1454d83ee 0x2542da4571862e) (w 0x6c4444438f871e 0x132428a41b18cba 0xb060c682c08af3 0x2bc06f808b0229)) (q (w 0x2be2b1843e8117 0xeba06fc2010625 0x8cc27742018fa6 0x2f429f4235846a) (w 0xe061c38380817b 0x13b21c3c48d1195 0x180c48b4583892e 0x16461af83b08b13)))) (q (q (q (w 0x2aa206c0070819 0x11ba2cfc4b305d2 0x1e622d6c8cb054a 0x16d622e85891016) (w 0x10622e8c5e90761 0xc041d844418882 0x1172089c3e70226 0xd0427543018f5a)) (q (w 0x17961ff843a8ba7 0x14fa30ac46b0a6d 0x11722a6c5370a9a 0x1dd422e46178c4a) (w 0x188619683e28c3b 0x80c103808f0aa9 0x162421f81cb0b4a 0x3e0e6800e811f))) (q (q (w 0x1922312c18b116d 0x91436f46298c06 0xbac186462b8e0a 0xefc1e185be85d7) (w 0x16a432488968c63 0x96e12d84008c67 0x5c40c463584e2 0x384129808b0312)) (q (w 0x144c26c40178232 0x3861a4884c8117 0x6261f7851907e5 0xe2038c0710889) (w 0x644041802301ca 0x14fc15684730622 0x12a2011c49304fe 0x89c38a40398c2e)))))))) (q (q (q (q (q (q (q (w 0x6bc25781aa8107 0xc440bf81c5009e 0x1cc28f85d3061e 0x3961a0824903aa) (w 0x5fe16981a50975 0x1612029c2cf00a5 0xb3c39f41ab813e 0x8940598414855b)) (q (w 0x30c29481e68693 0x10d417d83ac882b 0x164217dc0d30f8a 0x68c25a44d984e2) (w 0x12d640284ce8347 0xc42267c0b7075d 0x762174c31305d2 0xcdc01141d984ce))) (q (q (w 0xbb617982ec8047 0x1892179c7b10865 0x9641c7443388b6 0xd0e19e834284b3) (w 0xe3e078803d03cd 0x145444484b503b9 0x4c6098867283bb 0xed222dc2270d45)) (q (w 0xa2c1db44b58a02 0xede20085e90f56 0x17ca280c5e70a19 0x6b427345198a36) (w 0xea4263859f09d6 0x19f41178714835b 0x7c60f881a889cf 0x7be1be81ef0a1d)))) (q (q (q (w 0x202026c04d020d 0x16d2004c009001a 0x116c35d4081839a 0x147e04186f088b7) (w 0x14a635b81cd0cd9 0x126024804d0219 0x12ea026c2df0431 0x111210cc4b309ee)) (q (w 0x76420d802300f2 0x862011c48d067a 0x12a03cc45111ae 0x54c287404b8a3a) (w 0xee41f982e7013e 0x1e0c1bc890b05aa 0x866025821883b3 0x10ec145831b0b19))) (q (q (w 0x4ce09986a485ab 0x18ca18cc3190229 0x12dc34b443b879a 0x19d227bc69b0d3a) (w 0xb94252422f845e 0xbc444442df85be 0x9bc2c142e58a2a 0x82c29d42f184d2)) (q (w 0xc7428d83730a1a 0x82e167833904de 0x1982052c4510149 0x6b218ec36f0a4a) (w 0x2a429d41ad920a 0x1c3c224870c8153 0x135e26b86fc8673 0x5f220ac05d0829))))) (q (q (q (q (w 0xf14245450d85a6 0xbd4208877e8a3b 0xbd6132836306e6 0x12e2292c02b0c5d) (w 0x2162027c2d3009e 0x9ac20a415f82be 0x160e1e28024882b 0x61a1a0c3410a49)) (q (w 0x22a0c3c22d0a5a 0x180c2fd83e509aa 0x63424185e287cb 0x1a2c34186950a5e) (w 0x135630186490a26 0x195426a83d5030d 0x1a0c34a86030c5a 0x135620285130d16))) (q (q (w 0x156a296c4170d39 0x180c3248531090a 0x135429683d50b1a 0x144c34586830d2a) (w 0x14c2242c6930d3a 0x19540c385130236 0x1a54301808b0c5a 0x1356289868b0d06)) (q (w 0xf3c1ea86030c92 0x14b624286930d3a 0x14b430183e5007d 0x1a742898693090a) (w 0x1a3c3c5856c807f 0xd5c1ae835b0d22 0xe2c30782790566 0x1a54045811b0ab6)))) (q (q (q (w 0x108c34c868b0d06 0x14cc297818d0a26 0x13dc3148513096e 0x1a74289803f09a6) (w 0x14c412884e08237 0x1a120c6c483053a 0xacc22386890346 0x12f40c684d5071a)) (q (w 0x180c045862d0c92 0x144c21186990236 0x90c343411b8d3a 0x734077818d8d12) (w 0x1a7401f813d0cd6 0xb8413d868c8347 0x19ac2e385bf067e 0x7e43068081074a))) (q (q (w 0x16a434586830d2a 0xf641e984010f5e 0x144c3018649089e 0x19d41e68445062a) (w 0x8bc20b811b07f2 0x63401f869d0346 0xa9425a8626807f 0x9a410787e704d2)) (q (w 0x123417288050836 0x2c20f81228103 0xee4280853a8017 0x6a208dc36f0a36) (w 0x131c28b84eb0372 0x636199857d058a 0xfaa05ec4990179 0x10b430841a384ca)))))) (q (q (q (q (q (w 0x33c0808152841f 0xde431b885501a2 0x3463db8330819f 0x14f2080c6150769) (w 0x33c0c4422f8a02 0xed2067c3790746 0x18220c4c2690a32 0x7ba128c3b508d6)) (q (w 0x9461da825108d6 0x97213cc2450e25 0x2441f3405380a6 0x10042cd80eb08f6) (w 0x97613c86ec8123 0x133a100c26b0401 0x2ec0894279879a 0x12342d6411386c2))) (q (q (w 0x12340f9427b8362 0x17241e7843483e7 0xcac19381550af6 0x72630185a90392) (w 0xb3c144807b0625 0xde0cb803680f7 0x123444485cd0b59 0xa261c78114832f)) (q (w 0x19e20dec1bd0c25 0xdbc107432b848a 0x83e41d8445123a 0x138a195c32b0cf9) (w 0x972183c065060e 0xff42bb423b8476 0x46c134435b87f6 0xd861ba825c86bb)))) (q (q (q (w 0xdd633880650de9 0x972195c0b30655 0xb6412e438f8a1e 0xf36489825c85b3) (w 0x1622054c0a904b9 0x2a1f2c45b0a52 0xc8a1f5c1b10bae 0x44a1fdc4510686)) (q (w 0x1f9412e411381d6 0x107e228804a87fb 0x9721bcc37904b9 0x142412e41e983d2) (w 0x113e228825c885b 0x972228c4f108ad 0xdcc12e436f86de 0xdde1bb825c86e7))) (q (q (w 0x9721c4c4f10711 0x146c12e437d86fa 0x7b60f6825c88af 0x20ca22dc84704b9) (w 0x13c422a448389e2 0x1216278885e88ab 0x97224cc87304b9 0x201412e44b5918a)) (q (w 0x1356463825c899f 0x97227bc75104b9 0x15d412e45019176 0x143e330825c8a13) (w 0x97228bc4f11289 0x1ce412e451991ca 0x85627882148a37 0xd620bcc17904b9))))) (q (q (q (q (w 0x2c412e435989e2 0xe8e1d1825c8163 0x9720a8c15104b9 0x13c413642118422) (w 0xcee278833a84db 0x972294c57f04b9 0xb7412e44fd89fa 0xc8e191825c85bb)) (q (w 0x972238c47104b9 0x67c12e446d88da 0xd9e1b3825c833f 0x972296c63704b9) (w 0x42c12e452f8b96 0x8f611e825c8217 0x15020c1c4f10305 0x17c412e454189e2))) (q (q (w 0xbb627882ec8adb 0x972000c00104b9 0xaf412e45758f06 0x1416282825c857b) (w 0x9722bec4f1127d 0x13c41c040118022 0xb1e163825c8703 0x972214c4f10851)) (q (w 0x77412e437186e2 0xbde17b825c83bb 0x9720ecc1d904b9 0x12c12e407980f2) (w 0x82e105825c8097 0x9720f7c1ef04b9 0x33c12e42198432 0x296052825c819f)))) (q (q (q (w 0x9720c4c18904b9 0x46c12e422f845e 0xc7618e825c8237 0x9722bfc5ed04b9) (w 0x68c12e40818102 0xbd617a825c8347 0x9721dbc4f1076d 0x83c12e425184a2)) (q (w 0xd761ae825c841f 0x9721f5c3eb04b9 0xfec12e44f18aa2 0x97620f825c87f7) (w 0x129a20fc1cd0b11 0x192a224c45d0892 0xca41e8445d80ba 0x1c24285870287a3))) (q (q (w 0x1f1406944a78e22 0x4dc378455180ea 0x16161228932826f 0x10d22c8c3ff0bf9) (w 0x7c10145c7878a 0x284296401f840a 0xb92050c3a306c2 0x144c02a436183aa)) (q (w 0xe8e119819a80ab 0x2a145c7d30515 0x744283841b03ee 0x174420041d383a6) (w 0xe1e00c83868b93 0x14c225fc4bf0891 0x16bc12945cb8902 0x160e11385828b5f))))))) (q (q (q (w 0x104a068c0d107c5 0x5f430945a38b46 0x4e41ca86128ba3 0x3622e9c0a701b2) (w 0x29c0518483126e 0x36407182aa8907 0xba4241837304d2 0x37401580330a4a)) (q (w 0x1162155c0a70146 0x149418a8613048a 0xaac05380a301ba 0xa2c1d642ab8ba6) (w 0xd54292428b878a 0x99405380dd0ba6 0x28c155838304ce 0xa2e145871488b3))) (q (w 0x2a427284b10389 0xc54384828b0a6e 0x2b412285250626 0x184c01580330062) (w 0x116441d862b06ae 0xe242078383072e 0x29c05180dd0556 0x153))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(2,14794586003383372562438),(4,927828394523099279),(5,9187564043223227007144),(7,1657386792460754961),(8,8043744285425212391538),(9,9150404814659709632569),(11,3568508561317665567577733999289327069268459530),(12,136905372541043),(15,93702598165047054264844328),(16,1040449725315235974),(17,9187564045425673248975),(18,544997683829080120),(19,8892371089404626256054),(20,1040418382992457758),(22,118210789040295),(27,127006882013353),(28,58830449360938),(29,121510196502728),(31,136349911769201),(32,827043686533867342118183862342),(36,4462669910881376409422315299922059),(37,1121525514999603314),(38,262473514573408822846990909450),(39,1062978718636040331),(40,19949268501703615915835398),(41,8670987648569691291822),(42,4464630027629118283801),(44,136904701190297),(49,247724370334834713),(54,1121523315976560841),(55,1013423729169260689),(56,8486515702034012422344),(58,12618090910408166268950),(60,9187537021626939244658),(61,8670956121173276352647),(62,932341339932188702),(64,9187564043225575850098),(65,136351924559927),(67,517972787932479526),(69,66528171884636),(71,34458555273568342591717410),(72,50032745373715),(77,34759975017706601956188174),(78,9187523510829667803318),(80,8338914727845095194738),(82,1058472916428152946),(83,183),(84,71032288059196343135166608),(85,8707921672962785788108),(87,287),(88,74962256311735308865028210),(90,1116994972370542679),(94,136905372598441),(98,13208413748962376736809),(100,123709823811791),(103,4462672395527901296954936875171954),(104,3579082731498653745226),(105,420),(106,57491443542417847953778846112267059206),(108,963870386419859607),(109,12618009843415447429145),(111,8634058125027579117706),(112,1085491220087267537),(114,1085481322133446801),(115,1121524415823773900),(119,8120623152),(120,27203266064684118037315590),(122,86322065752154),(124,1008886590141939808),(126,116009685147786),(127,136351656902713),(128,9187577554025263587538),(129,616564261504849560192244039702),(132,4243215057748501389391),(133,1058472919582457970),(137,856757880895007686586643243027),(138,157232243359766),(139,157232243359758),(140,157232243326990),(141,1121514519010951282),(142,187),(143,1085481323139809415),(145,1121528813870399654),(146,1085496717980852429),(147,122407096840658888262115334),(148,123709890822301),(150,837756952402337841),(151,15101018271),(152,102265252945936),(153,123707541626910),(154,120960977616923),(155,1490998),(163,54978467397642),(166,91819019944070),(167,94018043199622),(168,9187577556224219463794),(169,124804368777350),(170,222108060024866),(171,92918531571846),(172,95117554827398),(173,99515601338502),(175,131953543487632),(177,123709018407069),(181,1058459725644292241),(182,1324114368224616454),(183,1121523314097250473),(184,1117024664621293736),(185,5050916749743348250800121921994896),(188,9003029041347177382002),(189,819750800968704134),(190,932356186829086859),(191,1058470171138973835),(193,74962256293718162583183475),(194,1544788004408262687),(195,4237642503471852493875556038549682849250222114),(196,75264155635162102235725938),(198,8892389103253648261258),(202,120960977551507),(203,75264524642109967967109296),(204,297261216114491398),(205,102266662387880),(207,1017931727581429874),(208,1116994972370608217),(209,1035946126091075698),(211,1044962122311000233),(212,837765199746654346),(213,120960977133715),(214,8892389113699075989684),(216,1121528813870252205),(217,12617969311018801094687),(220,71335294263840300300902575),(222,1450127),(228,36573695829050972950511633),(231,4132521059414396125200),(233,1121528813869998255),(236,1058466873409724530),(238,75264524655623512339390578),(240,168228903346194),(241,168232929878034),(242,12618090908207934595091),(243,1288077325875011598),(244,99517816004722),(245,28723388447),(246,100617327632498),(247,1017931725836279922),(248,56221766037669437796352171),(249,9187564044875917033643),(250,134702188298408),(256,1589880075775041558),(261,75264524660120517112094834),(263,8892366595152122929266),(264,8855495628300301713522),(265,1058459725174284427),(266,136903225057395),(268,9187537018878160076914),(270,34156176172663298414936098),(271,828762947891413043),(276,11437526317883373985814),(277,36573880323514957749043234),(279,75264635327069211141005426),(280,1040445326933483655),(282,1121498023584948377),(285,1058472919313989746),(286,9187537021625127215218),(287,27506272499040244306853919),(291,1080993112984207494),(294,50583642456090),(296,70428452356703584060072050),(298,14462706763836066160646),(299,1585329197751664719),(300,2028471242300489109506482273075206),(301,48384350666774),(302,1121525515335147634),(303,130872677099352133174812694),(304,1058462474557808840),(310,9187559539075991535731),(311,132505379938511),(313,4132561623149539819554),(314,1585329197751697487),(315,990912328974876819),(316,12618117929805699014681),(317,75264524642109967228846253),(320,132502963167313),(322,4464621031425986756687),(324,47521726481596587247624054410756374534),(326,1040455773166362759),(333,891425031574052344718489354278),(335,571996609764109550677930729494),(337,1504253408134668358),(340,193138594659002634868287946758),(341,8080637790617410453655),(342,1058466322848489614),(344,63140763971218915807341201539184787522),(345,63779392733266),(346,1040445877025063113),(348,118211460325511),(350,8523382168583935721586),(351,12175328513094859710474),(352,4427691511731091611682),(355,616562451916671906465533198450),(357,1558296054712582170),(362,123323420558933362301591618),(364,70730462468694406227099762),(366,1117016964482875506),(367,1630361895557537869),(370,1121528813870227632),(371,98416425255046),(372,113813212414094),(373,995409880751382726),(374,1067473522573025395),(376,9187564032779678744752),(377,990912328639283339),(378,4766908538978287230469930816168050),(379,1121520566325100658),(381,8080367511959618904086),(384,335),(385,1504246261309063238),(386,1504246261309063182),(387,100955858443749603603111953),(388,1504245711217672206),(396,3394610782210705539094),(398,8338896712343852466290),(401,71032952232058840738758770),(405,83566574952471),(408,1558296054712647754),(410,986402131404865678),(412,1053968769125081187),(413,136904768725107),(416,1085481319784390791),(417,72846451650959024357851345),(418,68008940249245580236611615),(419,132505379938449),(420,247724369865023502),(421,13208386729564038815782),(422,1085494517279613073),(425,8855495625552529318092),(428,981902930159935603),(429,117269494288334069109948482),(430,9187446934790850691186),(432,9187564043224904753297),(433,1058466322848104590),(434,130306826453197),(435,8338874179505261527154),(436,12470512453119216607250),(437,12470512453668838203410),(439,118211795902578),(440,1058473471284396146),(441,120410819158130),(442,7600878292668978028559),(443,117112149532786),(444,120410953375858),(446,118211661160562),(447,9150666051479267508390),(448,69521278363136448215449715),(450,123709890977978),(451,75264524642109967228846195),(452,981902380672106611),(455,124258908258418),(456,986399382491603098),(458,1433756),(463,1585333595798102089),(465,9187316319954417287321),(466,1842034376712790050),(468,129207784546474),(469,1080993118353195178),(470,1540279456911474710),(471,1540279456911376406),(472,1540278906820018198),(475,67707889642668919230169110),(478,8523413684433464967302),(480,6715326496793754263686),(483,963872585040011353),(486,71335294367430789385797746),(488,279804675603033005059572375586),(491,64985297241889629805297678),(493,2434136767347830231678982132613144),(496,116004987035722),(497,193520556802128),(498,9150666024536669028382),(499,1558295504352788506),(500,15200662114420499546160),(501,9187564043225106022514),(502,1040455773166624934),(507,1040449725651321031),(509,40047760311273757084720126559883165810),(510,1062978720179241074),(512,428),(517,75264524642109967161540760),(518,70730204160229230425260167),(520,121510733349021),(521,2080555022),(522,7342448203917374709791),(523,66528171720760),(524,416),(525,136905574195431),(527,7583760401),(528,34760196396652087829258262),(529,63779258589276),(530,1585329197751689233),(531,3579082725447916797974),(532,134704335847539),(533,1008923428546789520),(534,134155586912370),(535,14429085719),(536,159),(537,4132543606551738720290),(538,6510313560),(539,72543814313632103021019278),(540,30790016974870),(541,15201202598604196995097),(542,544999334170427496),(543,432),(544,63779392602162),(545,1058470171273437386),(548,517973337956999210),(549,1288077325875011610),(550,396364600662482975),(551,129208120270962),(552,15705333875),(553,15705358563),(554,15436898419),(555,136905641074802),(557,986406529451376754),(558,113812741693455),(559,1675405039932162132),(561,931039112868096016611281748041),(562,8296332496021207130562548075782162),(564,13208332681419566997542),(566,1099002568590942322),(568,120410952753266),(573,2080587798),(574,127008023109782),(578,136904768651379),(579,13282196222757367775272),(580,117570471175457090184601610),(581,6510280784),(586,62129588469840),(588,1017933926604423282),(589,968390482010407062),(590,1085496717980573866),(593,1085495068646342832),(595,1080987069697179736),(602,9150643533480191475826),(603,544999334170386520),(607,517976086736068650),(610,118211795427475),(613,1080993118353236138),(614,9187564032779745624237),(615,1121528813870293106),(618,8892389116448459006066),(619,8634112154473641828406),(620,103367400792108542871592982),(621,71032878391039350506381512),(622,66527433523256),(623,1080992564033462302),(625,1288072926217814033),(627,136351925338169),(631,98967590625448),(632,136901345615986),(633,1058466873409249419),(635,1058473471284658290),(638,1017937225139748978),(640,9150643533480056963186),(641,1085496168560730313),(642,9187537010630480781426),(643,136905372786872),(644,124259646742642),(645,62128917250127),(646,1058459725174530187),(647,124259109585010),(650,1121528814205984944),(651,1121528813870358643),(652,1062978720179503218),(653,120410953269362),(654,66526963753040),(655,136351925583929),(657,11437373169657520111647),(658,114363102060679),(660,9187577556224555032690),(661,8523382168583667310797),(662,120410952876146),(663,8338910223695174844530),(666,13872496536165609562167),(668,136904768422005),(672,8670987648570161209459),(673,96768433111182),(674,1117015867253014617),(676,157786428899408),(677,14351864145614343323654),(678,1121523862779265176),(679,14499438098204019736582),(680,517963990832963606),(681,213311967002658),(682,4206308036808745959442),(683,14942159955973048975366),(684,15089733908562725388294),(685,224856839094306),(686,3449143),(687,2068998919981883390543564107759622),(688,3514655),(689,3547423),(690,6510305368),(692,968367938397724810),(693,3547417),(694,1017931725567844466),(695,3383583),(696,1585320401255915597),(698,990912328974811250),(699,14315123807345938333762),(700,9187564045425672847533),(701,14942313113000029519938),(702,1121528813870276723),(703,118211795402866),(704,14499591248083033849922),(705,544997683829071927),(706,8560329705972519321768),(707,3186983),(708,458800),(709,981871586695684126),(710,15052993577442286829634),(711,1058470171944280203),(712,6510305360),(713,3186995),(716,3350835),(717,3514715),(718,1040455772629491847),(719,8707921672962785812686),(720,168232929878039),(721,936862535234347030),(722,3547447),(723,711649014735487006),(725,16711614581),(726,8560329705974331482318),(727,23689887792),(728,3547457),(729,1058466873409659027),(730,544997683292143664),(731,3219787),(732,8670987639219748421766),(733,1058466322915647623),(734,11437373169657520209951),(735,15052993570294320398402),(736,3285329),(737,136128068440738034159215693611858126782470),(738,1085496717511073962),(739,66526963794007),(740,47834259308566),(741,13872496542763081728041),(742,1085495068646301872),(743,203417369329699),(744,113813011087499),(746,4206154914420542750726),(748,122408203798455938494070850),(749,175925551767569),(751,222853085791429195569276534799),(752,63140682836628136580608174587552268354),(753,30226724577590381214236706),(754,193520556793944),(756,3514711),(759,123709823754443),(762,8486488680436583743688),(763,557135889458884939331780452486),(764,8302021239699354034383),(766,6510313552),(768,127008761372807),(769,413),(770,127008023134415),(773,1657386792460812368),(776,1035946125889749192),(777,174),(782,359),(784,1585329197751697425),(785,3416427),(789,1753174),(792,123314123386405015691821122),(794,463919145969901590),(797,3416435),(798,3449203),(814,1121528814205984976),(865,819735405792378934),(867,102264380407942),(870,981864992377716826),(926,12322934001327489499206),(928,2028466290842674116885172300431366),(933,3449209),(941,2892063),(959,1058466873409683663),(964,116562259992721),(975,1396182408629731366),(979,8634058125577939419334),(981,3514721),(983,3514703),(988,1013431426891784399),(992,123709286916303),(994,3449175),(997,3383639),(1014,3416411),(1016,968388282987126926),(1021,13208413754460270542886),(1023,8633787858466026315806),(1025,8670987641972487217325),(1031,131957301846188),(1033,833263249520951440),(1035,132506252378321),(1037,129207784136843),(1039,1666398390298755122),(1043,1058466322848465038),(1053,132506252443855),(1054,1058466323049865370),(1056,12507189738243388162054),(1060,3449191),(1062,123709890977992),(1066,120410617782426),(1067,128108205932745),(1075,1121530463741853896),(1082,1058466322915647686),(1087,53332421525578),(1089,1085496168627806416),(1090,73752592532275843088703636),(1091,1630365194696540234),(1092,1121528813870252208),(1094,1080993118353596618),(1101,64987548258139110620332170),(1120,1121523315976626377),(1124,130307229122760),(1131,136904701657257),(1144,118210789040281),(1154,1085496717980950733),(1156,68008497531913405362946182),(1157,14430126215),(1159,127008761258150),(1162,127008022642823),(1166,132506252443860),(1177,8560329705972183711912),(1181,127008023060630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2e01580330819 0xc4c18a82af01a1 0x34601580330a4a 0x29c06e80a90515) (w 0x28c155838304ce 0x1abc43f86ac8153 0xf140c283ac8517 0x170a0c2c72d0e4e)) (q (w 0xf9c1e4840301da 0x17a42cd83ad0662 0x1b3c38b872f0802 0x6121e4c7270e6e) (w 0xf2431580ad10fe 0x3420c2c62b015a 0x219c0c240d187fe 0xabc16d823b0516))) (q (q (w 0xd5c2928313062a 0xcc0188015000e 0x99c13283890056 0xd041c183970716) (w 0x36415580a9027a 0xc605380a301ba 0x1c1a019c0770c25 0x1b1a054c5fd07fe)) (q (w 0x36608e86130a1a 0x1f602e841300f9 0x28c0a180cb01b1 0x1b1a06cc0310766) (w 0xffc18c80e90482 0x169c17380f90d9a 0xd5c05680cb0ad2 0x1c1a06ec0310146)))) (q (q (q (w 0x35c08e870901a2 0xd5c05180a701ba 0xc41d980d90426 0x366286861281a3) (w 0x3640a781530975 0x34441382cf0056 0x34601883b30146 0x17401581190b4d)) (q (w 0xc4c06cc0a3015a 0xc41d984010ac2 0x37601883b30ba2 0x13fc01e809300a1) (w 0x135c00a841308f6 0x18f436086f30d86 0x914380405181a6 0x616254819901f3))) (q (q (w 0x77c0c2871901e1 0x34c31e84ff0292 0xce20a4c4190c46 0x11ec01e8149048a) (w 0xfb405680150826 0x76c0e2414988a2 0x5240a7815702b2 0x158406c861300a2)) (q (w 0x28c1ab80ad0802 0x3f41f682af07ba 0x34422880dd05a2 0x1460188379014e) (w 0x2b4028826f0b45 0x146018836d0766 0x10042b080d90621 0xdb41d980510f12))))) (q (q (q (q (w 0x14601880dd05a2 0x188c08f84df0949 0x1acc20c802b0ffe 0xfb402886b50b4e) (w 0xb0c168826901fa 0xdb422880dd055e 0x34401880a306f2 0x169c01580de80a3)) (q (w 0xc402883b30146 0xabc18940d181a2 0xecc1ab858b0662 0x10042cd86ad0d5e) (w 0x344019803100a2 0x147c12f843e8067 0x2b42d140d18de2 0xc54054870881b3))) (q (q (w 0x14408e80d901bb 0xce01883b30066 0x14605180ad00f9 0x1f606f85f90621) (w 0xcc01883b300a2 0xac48480d680a3 0x29c051805100fa 0x14601980310766)) (q (w 0x4f403f82450d8d 0xcc01580a701ae 0x4c12f402b8146 0x1b0c433843f0c26) (w 0x55c0ac815b0042 0x28c05685a7029e 0xe5c19b833d014e 0xac01983110f82)))) (q (q (q (w 0x712009c0310766 0x4fa010c4550996 0x840ce805b021a 0xcdc01d833d067e) (w 0x863e0836f0732 0xdc11b853b02e1 0xfb425881c502be 0x914083802108e6)) (q (w 0xcfc1748313104e 0xc443e08397067a 0xac00980cb0c26 0x29c05180fd00a2) (w 0x4e01980310766 0x14ec1f2824501a1 0x1f0419e839701c6 0x5f41888057067e))) (q (q (w 0x1c06b861300ee 0xc41d980330026 0x48405180ad014e 0x8609281ac8027) (w 0xdaa015c2ef1105 0x17241c680951082 0xf403482710c6a 0x11f2018c41308f6)) (q (w 0x762019c6050026 0x241423682690736 0x1b6a01bc44f09aa 0xc04184405181f2) (w 0x113c12280a080af 0xb2444d83f280b7 0x14141a180b080fb 0x113c132850f09fa)))))) (q (q (q (q (q (w 0x5dc309407f89ee 0x215a051c23b012b 0xea401982690002 0x8ec12281bf033e) (w 0x28c22783bd09ee 0x32e1bb82f68163 0xc443e0834302e2 0x3460c9814d05ae)) (q (w 0x341b3807f0705 0x70c08583a901a2 0x13dc11d8245037e 0x2c4051844f077a) (w 0x113c10b838e80ff 0x85c28740b18476 0x34603f823b089e 0x2c4068802d0705))) (q (q (w 0xb6006807f0476 0x6a40f6816105b9 0x28c2278243029a 0xb411d807f02ea) (w 0x9a401d85ee8163 0x124c10c8217071e 0x8ec0588193089e 0x53201dc07f09ee)) (q (w 0x1072058c50f03da 0x1f04064824b0bee 0xec08583a905ae 0x1fc0ba802d0162) (w 0xb6227823b0146 0x243c106853f0969 0xee22783a904d2 0xec1b3809d0969)))) (q (q (q (w 0xb5c006852f0706 0x9a413f82a70506 0xb422783a90216 0x115c294853a8077) (w 0xb4c191407f8076 0xdfc24f8035029a 0x27622784d102ba 0x20ec16b8007051d)) (q (w 0xff41bb836f013a 0x99401683a90216 0x1fc227803b0a12 0x12440d38500800f) (w 0xec287849d03ea 0x1fc003844f085a 0x86c2c283668147 0x5741dc837f093e))) (q (q (w 0xff405184d1013a 0x99401683a90216 0x1fc227803b0a1e 0xc2c27e4007800e) (w 0x42c003800d05ae 0x113c01d802d0752 0xee3e0859e800f 0x111203fc27f04c1)) (q (w 0x113c01d807f079a 0x111201dc519005a 0x99c28480ab0616 0xb422785190076) (w 0x1fe22784fc8077 0x1fc1fd8239033d 0x143c28482111076 0x12bc227826504ce))))) (q (q (q (q (w 0xea03fc0070076 0x6a204ec07f1192 0x24cc2978243001a 0x5e40c781b503ea) (w 0xa9c14182110946 0xb42278263121e 0x1c01d81af095e 0x45a003c09d00fe)) (q (w 0x1792016c06701da 0xd1c275403b8eb6 0xb3c22185ba80cf 0xb3c22d407f86a6) (w 0x28e12c83ac813b 0x18aa055c5af0c41 0x2c61358287089a 0x12d2064c93b04d1))) (q (q (w 0x113c006837d063a 0x3262bf80c881a3 0x3440a781a50c25 0x113c06483a9122a) (w 0xb34025807881a3 0x12e068844f0192 0x6fc0bd815d03e1 0x9441c7837103d2)) (q (w 0x53c1be81ef0ada 0x3241d489150096 0x742af404b889e 0x17241e1803d01d6) (w 0xd7c2a8841308f6 0x11fc231407980a2 0x52c23486d28193 0x12241ad40d1828a)))) (q (q (q (w 0x10d42b0831b005a 0x35e02884010916 0x11ea06cc38d0661 0x47438840df8186) (w 0x96c17f848a81f3 0xd8c20a887481fb 0x158c2b58016820f 0x26c2f5805f0b62)) (q (w 0x112a00bc05100ea 0x1442ec403b8076 0x16028800480eb 0x156204dc0510aad) (w 0x1442bb410b80a2 0x48602885be823f 0x152a0a2c0510b01 0x1442a7414980a2))) (q (q (w 0x55e02884648297 0x8720acc0510561 0x144093415b80a2 0x576028822a824f) (w 0x16320afc0510af5 0x144244416180a2 0x3c602880f082e3 0x17520bac0510bc1)) (q (w 0x1442ef417780a2 0x5ee02883da82f3 0xaa20bec0510c61 0x1441e8418580a2) (w 0x64e02882d4831f 0x7220c3c051030d 0x144144419980a2 0x67e02885e2833b))))))) (q (q (q (q (q (q (w 0xc20d2c05106b5 0x1684103403180a2 0x39612280e480a3 0xe52006c00d0091) (w 0x1dc168833501f6 0x145c2be83ee8093 0x126024861280ef 0x41c0f383150a91)) (q (w 0x1242d985b881f7 0x41e0ca804902a6 0x13742c4831b0865 0xde41f941a78a3a) (w 0x6b60a4811e8353 0x6320d7c61d0695 0x13e19984c7009e 0x9620c6c2a302f9))) (q (q (w 0x8120dac29705c6 0x70e113853309ea 0x5e20e2c1390cf9 0x72626c827103ca) (w 0x10820edc44f06cd 0xefc3a041e987fe 0xd7c089823f0786 0x17a42b082710212)) (q (w 0x15a084c4010b36 0xa84160405784e2 0x16a42fd825304ae 0x141c0fb841a83db) (w 0x7c6219853083df 0xc5c18282e10bf9 0x3520fac4010f5e 0x138206ac11700d2)))) (q (q (q (w 0x75430941ed83da 0xa640a481a4841b 0xf7c1818305003a 0x47a108c02d01d6) (w 0xb40b880d7079e 0x20f206bc4010ac2 0x1a6a07bc37b01ee 0x4c1da403f807e)) (q (w 0x1ce0398612823f 0x84e23d842f0499 0xbea10bc10b02f9 0xa0426e421b81d2) (w 0x99415e421d8916 0x6c00e80868457 0x10c0228038810f 0x2ec1d381568073))) (q (q (w 0x2ee0e886128087 0x104a0abc16f0c25 0x70c1d640fd81fa 0x5be3a5855d0f8a) (w 0x28a01cc039022d 0xa5c00e803d05c6 0x11ec20984350bd2 0xedc393840104b6)) (q (w 0x28e2a886cb0e52 0x122c38f86c90369 0xf400e80fd086a 0x17a41d6847b0826) (w 0x70e12d81b58802 0x17a438e81b5075d 0x1cc20dac4010c6a 0x3f60da872101fa))))) (q (q (q (q (w 0x22220dac1e90e0d 0x1c220f4c315038e 0xd7c38341b5836a 0x694310423789f2) (w 0x9d20d2c149030a 0x18620c6c043031a 0x52c12a41498292 0x30c03c87088297)) (q (w 0x106431d85cf0de2 0x13aa11cc62b06be 0x30c37841d183a2 0x8fe1ba84128477) (w 0x122c3d7804302f9 0xdd419081eb03ea 0x30c36086f90ce2 0x4a624b81288087))) (q (q (w 0x7d62fe82fd0595 0x104c1e780690359 0xe7c0e380d7043a 0x1b1428f87150b12) (w 0x3ac37885710e16 0x158401687ab0e12 0xffc0fa40d78802 0x1c242008561022e)) (q (w 0x45c12480d6822f 0x1c1c30984190fda 0x14c41ec843281af 0x19f42738589082e) (w 0x144c30186490d8a 0x4e434441178e2a 0x134c2308117035b 0x1a40bb411781ae)))) (q (q (q (w 0xcac209847b0872 0x4e427382490de2 0x10042b0802d0d12 0x1c1c06b81170c26) (w 0x30c025870481af 0xcc3824117815a 0x1c5428f841683eb 0x90609c80b4843b)) (q (w 0xd7c09b81b30d12 0x1c0c01987050472 0x118405384010bd2 0xa0c01341b381ae) (w 0x17c0308176804f 0x90e209847b0872 0x1c0a122c2eb0f4d 0x15142f240d781ae))) (q (q (w 0xcc06b424b8e12 0x92c100829e849b 0x1c14003844f0a8a 0x62c2aa42018e2a) (w 0x1d2c12985bd0a6a 0x17fc07585b10b4a 0x1514125803b0c0e 0x1b1438587050e12)) (q (w 0x91441d403b8e2a 0x1f2c13c418b867a 0x1a2409c867d0876 0xec19e818b04d6) (w 0x1bc428f80c30402 0x1c1406b81b30e2a 0xee383824d014e 0x1c24388831f0b21)))))) (q (q (q (q (q (w 0x35e383803b0e06 0x62e339813b0d11 0x147c38881b3883e 0x35e06b803b014e) (w 0x8060e6832d07d1 0x1c42122c0330a89 0x94384424b8076 0x8e2126c7150a3e)) (q (w 0x35c17c84610066 0x9141264251814e 0x1bdc2c181f4848b 0x944396872b0e4e) (w 0x94605380d70076 0x944125851f0365 0x30c0fa41b3814e 0x92e122871083eb))) (q (q (w 0x24438285550b79 0x19cc03782af0066 0x107c30985a50396 0x1c44122843f01de) (w 0x1b1438a86f10a3e 0x35c0d9803b0e16 0xf8a01dc707014e 0xc1a037c317080e)) (q (w 0x10fc20085630f5e 0x6ce077871481af 0x87432483d503e1 0x144c28f86c50c06) (w 0x1bc438481b30e2a 0x6ce05384d308c2 0x1f6279807d0721 0xf542da83a502c1)))) (q (q (q (w 0x1c2418f850b0bfa 0x1b1438187150e22 0x69a0b0c1b30e16 0x1c142a280a70a3e) (w 0xec23084d3006e 0x1c2438a86c502c2 0x16c2a2848a806f 0x1c4418f86130492)) (q (w 0x58401d8709006e 0x30c0b740378e06 0xcc2e3870480b7 0x8c4309416f87f2) (w 0x5bc118c10703e3 0xdc38a8709059e 0x9c42640378076 0x4e4082402781c2))) (q (q (w 0xee417981ab0782 0x99c1b683f31216 0x112a013c027123a 0x1542b98357026a) (w 0x4e405a867d00b6 0xe1438286f10d12 0x43c05380270e2a 0x1a22013c03b006e)) (q (w 0x1c443788055868a 0x9c01b805b8e06 0x77c0bc4027814e 0x243c0dd84a2816b) (w 0x3864268409091e 0x12641b980a503b5 0x38412740a5889e 0x16c052844f123a))))) (q (q (q (q (w 0x43c01d8027014e 0x1ee415a4027806e 0x16e1678231109a 0x9e01d8037004e) (w 0x64a01bc32101ad 0x1bc1cf8121079e 0x6cc053824a81af 0x1443cf40e182c2)) (q (w 0x73c06b81810b32 0x34c01b87ab0aba 0x1c2c26980ef03d6 0x14637887030d8a) (w 0x1443828545034d 0x118436287030a3e 0x134c07080a70e2a 0x41605f811880a3))) (q (q (w 0x1c22090c52d0e09 0xf540cf405180a2 0x3bc14280250302 0x1bc428f8711011e) (w 0x1c2c36287030e1e 0x144053871501c2 0x11ea012c709004e 0xf1411d80518436)) (q (w 0x1c5401d80330e0a 0x9638480a7004a 0x11ec36280b50e05 0x3fc19584390826) (w 0xf7434481370272 0x2d605380250076 0x140c42682d91239 0xec05a8025004e)))) (q (q (q (w 0x5b400181e281c3 0x154c2c38593003e 0x147c077808f0396 0x1c2c36287150de2) (w 0x34c2ae80b508c2 0xe05380e10e22 0x1c1200fc0ad0a59 0x213441d40b58352)) (q (w 0x9c01d80e18a06 0x1bc2077c003004a 0x90410e40ff814e 0xc0c18705004a) (w 0x29c077803f08a2 0x24c0c2403f804e 0x90c21c801b007a 0x1c44047841308f6))) (q (q (w 0x30c17c870b0d8a 0x3fc01987050106 0x9c01d803f01c2 0xafa001c003004a) (w 0x1ac04885670b6e 0x7340554025830a 0x115412480528077 0x147c2e5855a807f)) (q (w 0x1c0c28980d7014e 0x1c2c36287150e1a 0xc30186490bf6 0xf540ba40538e12) (w 0xffc2c88565079e 0x67a035c6030caa 0xf54298808b0902 0x12cc10e851f097a)))))))) (q (q (q (q (q (q (q (w 0x1ac38382cf007e 0x1c2c362870d0a26 0x180c32484a108aa 0x134c38480030e2a) (w 0x1ec363403f80a6 0x14c2029c04901ee 0x19541e783d5030e 0x180c25b862d0c92)) (q (w 0x1c4438684790a26 0x1ae38586c50e2a 0xfe384803f0006 0x17f42608199065d) (w 0x17040af80d70116 0x1ee2ca85970b32 0xf3c0ae82df0bf9 0x31410e8531033e))) (q (q (w 0x1ec0f081f9044e 0x188c06484fb012e 0x1eac32488490c7a 0x180c069841909a6) (w 0x1ac28984010566 0x1c54387870d0672 0xfc001870b0d8a 0xb84182403f8e12)) (q (w 0x1c0c25e80650116 0x17342748673062a 0x11dc0ae813b09da 0x14c434481c707a6) (w 0x139c33e8589082e 0x10043d78649007e 0x1c3436286030a26 0xfc38a81ad0006)))) (q (q (q (w 0x207c0b2821e807f 0xee413583570ff6 0x1d438280cd11e2 0x139c11684c302aa) (w 0x14c421e82210a3e 0x11e432488490c7a 0x1c4425b860301a6 0x144c38586c50e1a)) (q (w 0xfe001803f0e2a 0x19618f821104e9 0xc2035c1670f3d 0x9a202bc0570222) (w 0x76203ac7890fe2 0x5da03dc27507f2 0x148c2de80ed02d2 0x1c1c378851f0896))) (q (q (w 0x20e01f80030e1a 0x22e11485550409 0x5c40bb806b0aa5 0x3b4075808b017e) (w 0x22e1ff821280d7 0x19f404581390e11 0x1a24035847b0166 0x1c3438386f10a3e)) (q (w 0x157438586c50e2a 0xfc053800301a6 0x1ac041870480d7 0x100406985610aba) (w 0x304078406b814e 0x15c0188045011a 0x24c0bc404587ba 0x1b1402bc4390826))))) (q (q (q (q (w 0x27438180ad0de2 0xc050852d08a6 0x147c01f806b07ba 0x1552041c0e9014e) (w 0x10e42ae80930452 0x20c38280c301a6 0x1c54362870b007e 0x147c37880030e1a)) (q (w 0x7c23d8003814e 0x1c1200fc06b007e 0x1bc4001801f01be 0x1741b14003814e) (w 0x7e22581e701d2 0xf7401880a70475 0x1ae2158484807f 0x88429f4083891a))) (q (q (w 0x20c44481c70b12 0x2222041c003091a 0x214086408d841a 0xe7423d868901d2) (w 0x15f41dc841b015a 0x2160018517068e 0x18f420d8511046d 0x1c142d6844701a6)) (q (w 0x1234041808d010a 0x74c40940838006 0x16b413d88890a0e 0x2f41f54085891a) (w 0x184a047c003011b 0x374047409383a6 0x72c12940838106 0x1c4418f8702811f)))) (q (q (q (w 0x1c2404ec0a9012f 0x102041c0830157 0x51414c82a10c16 0x88c04740418b6e) (w 0x1a60348104811f 0x1c1417e83e10c21 0x17a42c884d90826 0x543a040b38802)) (q (w 0xf5c1c082910716 0x42200ac6110776 0x44400a87050182 0x6407580b3015a) (w 0x15842cd831b01aa 0x1c0c1ff84010b22 0x5638586c50e1a 0x13b4263849706b9))) (q (q (w 0x1c1a059c34709d6 0x20c001809d002a 0x2ce0ea80b2802b 0x1c0c0d180370ce6) (w 0x44c10b80fc8183 0x1a406087050186 0x17a42cd8571005a 0x180c20085fb0ac2)) (q (w 0x1b1438387030de2 0x20c087824f0e16 0x27400a8003014e 0x15941b4887e818b) (w 0x5f41d740c98742 0x32438282710186 0x1a4002810b0bba 0x17a40488571005a)))))) (q (q (q (q (q (w 0x100415b85fb0ac2 0x1c0c378870f0c06 0x1c1c38586c50e1a 0x20c0628015000b) (w 0xfca00ac709014e 0xee2016c5170afa 0x141a041c41b0852 0x22341fa40918442)) (q (w 0x326131822a818b 0x9c4018818d0a15 0x1c2c3868711012e 0x10043d786030bf6) (w 0xc6069884901a2 0x884056805708f5 0x1b1428381ef0106 0xb202bc6f10e06))) (q (q (w 0x15c382844b01d2 0xf7437884010ac2 0x72422540578006 0x1c0c37880c303ce) (w 0x17a42b086c50e1a 0x59c0a340cd8802 0x112425281af0576 0x19c27684bd08ee)) (q (w 0x184c1a3870b03aa 0x2414339870f0672 0x1c0c3788269006e 0x642fa84550e1a) (w 0x19e0668704806f 0x15c20c8623006e 0xde05380150006 0x15e301862d03d9)))) (q (q (q (w 0x2b40b283570205 0xa0c49d8473076a 0xbcc0a940cd8926 0xee4485839b0356) (w 0x1212068c36d0202 0x502068c0d101ce 0x27c06383f30822 0x163c123837b0772)) (q (w 0x2b448a40c7821e 0x1f407480f508f6 0x9d434483f9019a 0x180c2fd83dd0e22) (w 0x1f63818451088e 0x1c3c24a82a1090d 0x104460861b018e 0x9d43098405051a))) (q (q (w 0x1c4404b806f011e 0xf74293870b094e 0x18b42fd85a908c2 0x1f420087af0c06) (w 0x3fc0018015006e 0xe940be40418e06 0x1c4404b806f00ae 0x180c2fd870b0d8a)) (q (w 0x1c0c06181c300df 0x10438286f100fb 0x29c001852708c2 0x17d41364041806e) (w 0x23c13a819f052a 0x16a438586c50e22 0x1c0c37886030bf6 0xc01b804100ce))))) (q (q (q (q (w 0x5ca020c0a7002a 0x93c1b2857506c2 0xde424681890056 0xae050844f0192) (w 0x27c21383f9019d 0xaf442a80e901ea 0x2b4235822f08ae 0xf7429684710a36)) (q (w 0xac04b80a106f2 0x1040538015021e 0xc8c0ee402b8006 0x19e24681d5069a) (w 0x10e37a8043047d 0x74c11081f304bd 0x113c061843f0a0e 0x93c03380850086))) (q (q (w 0xc02080a7021e 0x1c0a021c02b0e0a 0x1bc4061805100de 0x118401587050086) (w 0xc05380150a4e 0xeec1b683f68057 0x117424540438772 0x14ea028c0b10826)) (q (w 0xb9c1c7406788ae 0x15f43bf40138026 0xbd4149406f8a2e 0x216156882704d2) (w 0x27e1ab83f901f5 0xfe438380310169 0x1c0c285827500ca 0x180c2fd86c50e16)))) (q (q (q (w 0x1c4420087af0ac2 0x284002403181d2 0x114c37880c30e0a 0x9f408f849a80cb) (w 0x8ec09040b184d2 0x136438140b5815a 0x19ca063c70d0e0e 0x10042b0870309c6)) (q (w 0x3361af887e8193 0x1c1c33984250e21 0x3561bd8276819f 0x35e33e80b7018d) (w 0x184a06ec1bf0c25 0x6dc30940df8382 0x39e401861281c3 0x184a077c16b0c25))) (q (q (w 0x6e430940f1847a 0x3ee2c7861281ef 0x184a07ec17f0c25 0x167430940e581ca) (w 0x4060e8861281ff 0x184a060c0c10c25 0x14c30940b38166 0x40e00186a480a7)) (q (w 0x41610081310341 0x692081c4310205 0x3ac1af85c9003a 0xd8c05187070786) (w 0x30c074803d00ba 0x1c24388844b03ce 0x17ec362870b0d4a 0xbe421f85630c06))))))) (q (q (q (q (q (q (w 0x10c435240a38c56 0x1d41c5818e8213 0x14c07780730152 0x162420f86890ce6) (w 0x92085c70b0d8a 0x2a4383832d064a 0x174074803d06c6 0x7fc0b4841308f6)) (q (w 0xbe438686c50942 0x110423b8538804b 0xee4135835708ce 0x169410480ad0776) (w 0x4360698849087e 0x1d42b2838b02f5 0x1c1c194832501de 0x3a41b180a9019e))) (q (q (w 0x7f4209847b00ba 0x8841128025021a 0x10405183a10216 0x1c2438585270d4a) (w 0x1c3408184010f56 0x4b434440258e22 0x1a22051c58900eb 0x28c112867d0256)) (q (w 0x41a012c711004a 0x1fe167807f111a 0x19cc33e8225083d 0x28e344813b0272) (w 0x1a22012c711004a 0x7c315405380a6 0x7e200856100a6 0x5640ad82af01b1)))) (q (q (q (w 0xc541948325061e 0x1cc2c8856507fe 0x149c00f80cf0e0e 0x166c38586c5004a) (w 0x23c32a84010f56 0x1c4408186030b52 0x112c03d862a81b3 0x3643818031013a)) (q (w 0x1a9420085610f56 0x9601287090e22 0x20f41fa805d013d 0x1a22018c2cf06c6) (w 0x1c4202ec225038a 0x10c4012807b8146 0x112c0748030804b 0xc4029862a8063))) (q (q (w 0x50a029c43f0ac6 0x9a436380e5098a 0xd6415c812501fa 0x1a9402980a9062a) (w 0x276012870908aa 0xefc43f80ed0099 0x274315835f0896 0x1c1c0548565053a)) (q (w 0x1c2c38486a500a6 0x10fc2b182f90942 0x7c352404d8862 0xc9c1398158803f) (w 0xffc2c88565053a 0x19cc2ed801f0e0e 0x134c29384a101ca 0x1b1430186550b52))))) (q (q (q (q (w 0x10c401281030e16 0x2c200fc04d0e12 0x3dc275404d8236 0x14e2638333058a) (w 0x6d204ec4c90201 0x18ac33e83c7016e 0x994178409f8e12 0x82c04284db037a)) (q (w 0x1c1a027c431009e 0x1a22042c709019a 0x7c19e801902c6 0x1532051c103004a) (w 0x42058c13f0252 0x13c05884f1013a 0x28c218804d01ca 0x7e402980bd1076))) (q (q (w 0x9400f833d0206 0x1c2401b86a48023 0x10c40128011003f 0x30401f862a806f) (w 0x1c2438687030d4a 0xdc00884310d8a 0x1a9201bc103004a 0x10c40088037002a)) (q (w 0xde09786a4802b 0xc541a78673060e 0x66381801900e2 0x30c03481e50339) (w 0x10042f4843f0ac6 0xfe01b83dd0d8a 0x31c06b80c30265 0x643158271007e)))) (q (q (q (w 0x44012870d0e06 0x1ebc21f8563002a 0x6608184010bd2 0x2cc00080b50191) (w 0x62a000c1a3041e 0x431580c309c6 0x1c0c0fc84310d4a 0x64008843f0ac6)) (q (w 0x60818025002a 0x10c400080270d49 0x5607983908023 0x66069863d046d) (w 0x1184352807d0e11 0x9600885270002 0x1044384873d0d19 0x91c04c888501f2))) (q (q (w 0x9431586010086 0x9a413580fb00fe 0x148420087af0002 0x13bc23a890f04d2) (w 0x10c446b80dd055e 0x441d584d10966 0x206c0a640278002 0xd428b802d01aa)) (q (w 0x48c037846f070e 0x40088027091a 0x206c300814e804f 0x1504062888d032a) (w 0x9c48282c90752 0x10435240278002 0xc4352402d8e12 0x158c21880318e12)))))) (q (q (q (q (q (w 0x10c40124035887e 0x9c068862b006a 0xd42012c0110002 0x197428a8215041a) (w 0xd42558076806b 0x4008802500de 0x37c21b4025804e 0x12e407781f1020e)) (q (w 0x9e00080250592 0x9c01680150d11 0x5601282c904c6 0x203c29584310059) (w 0x94000801505da 0x171407082e4802b 0x40088025002a 0xc4c0398354802b))) (q (q (w 0x14f4249846b061a 0x111c11a80190a22 0x36c25984b90cfa 0x1c1c042835f055e) (w 0x5420085e90e12 0x4019862b09a2 0x5405540198022 0x18409340198032)) (q (w 0x1a940fa84270232 0x19f4344812b02aa 0x181c11282230ac6 0xffc067832d0076) (w 0x1c4438487070ce6 0x3bc00086c50e16 0x5405580150032 0x141c02c83a28033)))) (q (q (q (w 0x640198015013e 0x5601680010022 0x2a418a80931111 0x5621880148033) (w 0x141c02c82330015 0x18ac0578030804b 0x9e00080330862 0x10c401982390d49)) (q (w 0x423081f90e0e 0x15a013c02705f2 0x1c0c04b802d00ea 0x149c36287110e12) (w 0x4008802708c2 0x15e40eb806a8063 0x9c018848d0362 0x5600a80010022))) (q (q (w 0x4541d880eb0295 0x17c2d4856f0f96 0xf2c1a482530036 0x19f40e6801700c6) (w 0x1a2409d81390ce6 0xbe423080c300ba 0x1c1c1af870b0d8a 0x54019862b00b6)) (q (w 0x5438880370002 0x5400880010046 0x1c0c02a86a4802f 0x10c400b80150e22) (w 0x3400486c68047 0x12ac1f78543005e 0x6440ab813f095a 0x1454005802511ae))))) (q (q (q (q (w 0xd3c28380930af2 0x7dc242839d088a 0xcec2be841b0a0e 0x5c011848d002a) (w 0x5409780010022 0xb1c07382688013 0x91c009804b0196 0x1fc07880ff01fa)) (q (w 0x24008844f00da 0xac384400b8002 0x2425080290016 0x322005c4310002) (w 0x10c409e8029022e 0xb2413484930a9a 0x29403f88d70432 0x113c250800b000e))) (q (q (w 0x240fc80010022 0x9a4152808c800f 0x54427b802108ae 0x113c003848d04ba) (w 0x7e400080110012 0x221c02381468003 0x1c3c388808f097e 0x16a4385870d0672)) (q (w 0x420c86230c06 0x1c019802c800f 0x13d40cf84228013 0x6c00e82090b92) (w 0x1243638089030a 0x14401e87070786 0x30c0f3844b00f2 0xbe407f80090c56)))) (q (q (q (w 0x1144384802d001e 0x16942b1862d08c2 0x1c3c38586c5087e 0x180c2d48711011e) (w 0x1ec00386a50002 0x41435240078862 0x1c240018715049a 0xe4c22f40098c06)) (q (w 0x1252005c423086a 0x67c194848b0542 0x149c2ad86450016 0x1c2c36287090012) (w 0x180c2d4808f00f6 0x1c000870f0e22 0x7a42c4400783f2 0x17c01c40098916))) (q (q (w 0x10e2005c43f0ac6 0x5a404d817103be 0x5542a9861f0536 0x3606988490ab6) (w 0x34c31e85ab09f5 0xa6c0438148801f 0x77c0fe81fb0232 0x2c0068221001e)) (q (w 0x7c07286730bb6 0x180c2d484d30d4a 0x34c424843f0ac6 0x1b1400381030a4e) (w 0x419c870f0e16 0x32007c4310e1a 0x4ec33985db0016 0x16a400384d30d12))))))))) (q (q (q (q (w 0x1c3c38586c50c06 0x17400185270002 0x1a9400083390e1a 0x2e007812f001e) (w 0x55438381270115 0x2fc31581810142 0x7e421c85bd0406 0x1b1421f85a508a6)) (q (w 0x42c4800b0e16 0x90c05c8554801b 0x3e30185a90bb6 0x3940b38065040d) (w 0x340078673039e 0x2c26981f90b12 0x1b14000843f0b4a 0x36003870d0e16))) (q (q (w 0x66a007c0bb0999 0x9bc05e800f09e2 0x884112867d00ce 0x1c0058709001a) (w 0x11431540038006 0x14381847b0142 0x114c0fc800300ca 0x1c34362800b0002)) (q (w 0x19ca001c1090e12 0x4e409d832b0486 0xdc02e800b0d12 0xc2c2d640038006) (w 0x2224172804307e2 0x2b42be851701ea 0x16241038689038e 0x10fc2d2848d08de)))) (q (q (q (w 0x4228812302ca 0xf740818003000e 0x25438480190122 0x1c00084510246) (w 0x67a002c0030206 0x12f42a383c30bb6 0x1454288862b0ce6 0x71c20d808103ba)) (q (w 0xc00380090b12 0x180c32a85a90206 0x24438586c50002 0x1c00181030e12) (w 0x38c0414005800a 0x141c25181ef0816 0x1144049848d032e 0xc002810303f2))) (w 0x232000c0070002 0x40c00084cf102e 0x1bc400280070006 0x11d014e))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h23 h30 h32 h55 h59 h61 h62 h80 h95 h97 h108 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1355,(R u62 Z2335 62),Z3761⟩,⟨Z348,Z1779,Z2656,(R Z3940 u14 14)⟩,⟨Z659,Z1971,Z2946,(R Z4051 u29 29)⟩,⟨(R u18 Z971 18),(R Z2111 u97 97),Z3493,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z103 1),Z1394,(R u63 Z2385 63),Z3801⟩,⟨(R u65 Z446 65),(R u34 Z1813 34),Z2700,(R Z3963 u23 23)⟩,⟨(R u95 (R u80 Z756 80) 95),Z2020,Z3007,Z4108⟩,⟨Z1059,Z2170,Z3577,Z1059⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1498 u94 94) u125 125),(R (R Z2461 u16 16) u64 64),Z3847⟩,⟨Z530,Z1877,(R u62 Z2761 62),Z3983⟩,⟨(R (R u80 Z826 80) u96 96),Z2047,(R u62 Z3194 62),(R (R u80 Z826 80) u96 96)⟩,⟨(R u95 Z1169 95),Z2226,Z3642,(R u95 Z1169 95)⟩⟩,⟨⟨Z305,(R u34 (R Z1729 u2 2) 34),Z2594,Z3882⟩,⟨(R Z590 u16 16),(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64),(R Z4024 u23 23)⟩,⟨(R u82 Z910 82),Z2077,Z3337,(R u82 Z910 82)⟩,⟨(R (R Z1256 u26 26) u29 29),Z2294,Z3716,(R (R Z1256 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u31 31) u59 59),Z2356,Z3765⟩,⟨Z406,Z1790,Z2671,(R (R Z3945 u14 14) u29 29)⟩,⟨(R u80 Z698 80),(R Z1984 u55 55),(R (R Z2959 u123 123) u125 125),(R Z4056 u29 29)⟩,⟨(R u18 Z982 18),(R Z2116 u97 97),Z3503,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1403,(R u63 Z2394 63),Z3816⟩,⟨(R u65 Z452 65),(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3969⟩,⟨(R u95 Z767 95),Z2028,Z3085,Z4125⟩,⟨Z1070,Z2185,Z3614,Z1070⟩⟩,⟨⟨(R u65 Z221 65),(R u127 (R u95 Z1597 95) 127),Z2499,Z3858⟩,⟨Z545,Z1886,Z2783,Z3993⟩,⟨(R u18 (R u1 Z838 1) 18),Z2054,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1199 32),Z2231,Z3654,(R u32 Z1199 32)⟩⟩,⟨⟨Z318,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨Z618,(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),(R Z4029 u23 23)⟩,⟨Z937,Z2088,Z3385,Z937⟩,⟨Z1271,(R Z2302 u61 61),Z3722,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1372 95),Z2364,Z3784⟩,⟨(R u1 Z421 1),(R Z1795 u97 97),Z2680,(R Z3951 u14 14)⟩,⟨Z735,(R (R Z2009 u111 111) u119 119),Z2965,(R Z4061 u29 29)⟩,⟨(R u82 Z998 82),(R u34 Z2128 34),Z3546,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1430,(R u63 Z2401 63),Z3828⟩,⟨Z516,Z1854,Z2745,Z3973⟩,⟨(R u80 Z808 80),Z2039,(R (R Z3093 u59 59) u64 64),Z4135⟩,⟨(R u82 Z1115 82),(R Z2196 u59 59),Z3619,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R u30 Z1617 30) 32),Z2525,Z3866⟩,⟨Z556,Z1893,(R (R Z2805 u114 114) u126 126),Z4000⟩,⟨(R u82 (R u65 Z864 65) 82),Z2059,Z3321,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1212,Z2236,Z3670,Z1212⟩⟩,⟨⟨Z335,Z1763,(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨(R (R Z643 u14 14) u29 29),(R u98 Z1943 98),Z2912,(R Z4034 u29 29)⟩,⟨Z952,Z2094,Z3462,Z952⟩,⟨Z1282,(R Z2324 u111 111),Z3735,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 Z1379 95),(R Z2378 u126 126),Z3793⟩,⟨(R u65 Z434 65),(R u34 Z1801 34),Z2691,(R Z3956 u14 14)⟩,⟨(R (R Z749 u16 16) u31 31),Z2014,(R Z2989 u26 26),Z4093⟩,⟨(R u82 Z1011 82),(R u98 Z2152 98),Z3561,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u95 Z1484 95),(R Z2456 u64 64),Z3833⟩,⟨Z524,Z1867,(R (R Z2750 u119 119) u125 125),Z3978⟩,⟨(R u80 Z816 80),Z2043,(R (R Z3119 u123 123) u128 128),(R u80 Z816 80)⟩,⟨Z1158,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3635,Z1158⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z561,(R Z1901 u97 97),Z2878,(R (R Z4018 u23 23) u29 29)⟩,⟨(R u82 Z902 82),Z2065,Z3327,(R u82 Z902 82)⟩,⟨(R Z1229 u96 96),Z2243,Z3692,(R Z1229 u96 96)⟩⟩,⟨⟨Z344,Z1769,Z2652,(R Z3922 u23 23)⟩,⟨Z652,Z1958,(R (R Z2933 u59 59) u61 61),Z4042⟩,⟨Z963,Z2102,Z3467,Z963⟩,⟨Z1341,Z2329,Z3756,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1363 u31 31) u59 59),(R u62 Z2337 62),Z3762⟩,⟨(R u80 Z384 80),Z1780,Z2664,(R Z3941 u14 14)⟩,⟨Z664,(R Z1979 u55 55),Z2947,(R Z4053 u29 29)⟩,⟨(R u18 Z973 18),(R Z2112 u97 97),Z3495,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1399 32),(R u63 Z2388 63),Z3803⟩,⟨(R u65 Z447 65),Z1824,Z2706,Z3964⟩,⟨(R u95 (R u80 Z758 80) 95),Z2021,(R (R Z3016 u114 114) u126 126),Z4114⟩,⟨Z1064,Z2172,Z3578,Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R u127 (R u95 Z1592 95) 127),(R u80 Z2476 80),Z3848⟩,⟨Z531,Z1880,(R u62 Z2767 62),Z3984⟩,⟨(R (R u80 Z828 80) u96 96),Z2051,(R u62 (R u30 Z3195 30) 62),(R (R u80 Z828 80) u96 96)⟩,⟨(R u95 Z1172 95),Z2228,Z3644,(R u95 Z1172 95)⟩⟩,⟨⟨Z307,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R u80 Z597 80),(R u34 Z1916 34),Z2897,(R Z4025 u23 23)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2080,Z3339,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1260 u26 26) u29 29),(R Z2297 u61 61),Z3718,(R (R Z1260 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u95 Z1368 95),Z2357,Z3769⟩,⟨(R u1 Z411 1),Z1791,Z2673,(R Z3947 u14 14)⟩,⟨(R u80 Z701 80),Z1985,(R (R Z2960 u123 123) u125 125),(R Z4057 u29 29)⟩,⟨(R u18 Z983 18),Z2117,Z3505,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1404,(R u63 Z2396 63),Z3823⟩,⟨Z498,(R u98 Z1837 98),Z2732,Z3970⟩,⟨(R u80 Z804 80),Z2029,Z3087,Z4129⟩,⟨Z1074,(R Z2191 u59 59),Z3616,Z1074⟩⟩,⟨⟨(R u65 Z227 65),(R u127 (R u95 Z1598 95) 127),Z2511,Z3860⟩,⟨Z547,Z1887,Z2789,Z3997⟩,⟨(R u18 (R u1 Z840 1) 18),Z2055,Z3317,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1200 32),Z2232,Z3661,(R u32 Z1200 32)⟩⟩,⟨⟨(R Z323 u23 23),Z1746,Z2623,(R Z3896 u14 14)⟩,⟨Z631,(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),(R Z4030 u23 23)⟩,⟨(R Z938 u23 23),Z2089,Z3439,(R Z938 u23 23)⟩,⟨Z1274,Z2307,Z3724,Z1274⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 Z1373 95),Z2368,Z3787⟩,⟨(R u1 Z423 1),(R Z1796 u97 97),Z2681,(R Z3952 u14 14)⟩,⟨(R Z746 u16 16),(R (R Z2010 u111 111) u119 119),(R u62 Z2966 62),(R Z4062 u29 29)⟩,⟨(R u82 Z1000 82),(R u34 Z2131 34),Z3553,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1436,(R u63 Z2402 63),Z3829⟩,⟨Z518,Z1855,(R (R Z2747 u119 119) u125 125),Z3975⟩,⟨(R u80 Z810 80),Z2040,(R (R Z3094 u59 59) u64 64),Z4136⟩,⟨(R u82 Z1121 82),Z2211,Z3620,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2537 u97 97) u114 114),Z3868⟩,⟨Z557,Z1894,Z2859,Z4005⟩,⟨(R u82 (R u65 Z866 65) 82),Z2060,Z3323,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,Z2239,Z3680,Z1215⟩⟩,⟨⟨Z336,Z1764,(R (R Z2645 u119 119) u123 123),(R Z3902 u29 29)⟩,⟨Z648,(R u98 Z1948 98),Z2920,Z4036⟩,⟨Z953,Z2096,Z3463,Z953⟩,⟨(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3738,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1381,(R Z2379 u126 126),Z3794⟩,⟨(R u65 Z440 65),(R u34 Z1802 34),(R Z2696 u114 114),(R Z3957 u14 14)⟩,⟨(R Z750 u31 31),Z2016,Z2994,Z4103⟩,⟨(R (R (R Z1044 u22 22) u23 23) u29 29),(R u98 Z2160 98),Z3572,(R (R (R Z1044 u22 22) u23 23) u29 29)⟩⟩,⟨⟨Z194,(R u95 Z1485 95),(R (R Z2458 u16 16) u64 64),Z3835⟩,⟨Z525,Z1868,(R (R Z2752 u119 119) u125 125),Z3979⟩,⟨(R u80 Z818 80),Z2044,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u80 Z818 80)⟩,⟨(R u95 Z1160 95),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3637,(R u95 Z1160 95)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨Z563,(R Z1903 u97 97),(R (R Z2880 u55 55) u64 64),(R Z4020 u23 23)⟩,⟨(R u82 Z903 82),Z2067,Z3328,(R u82 Z903 82)⟩,⟨(R Z1234 u96 96),Z2247,Z3697,(R Z1234 u96 96)⟩⟩,⟨⟨Z345,Z1770,Z2653,Z3923⟩,⟨Z653,Z1959,(R (R Z2934 u59 59) u61 61),Z4044⟩,⟨Z964,Z2103,Z3488,Z964⟩,⟨Z1343,Z2330,Z3758,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u31 31) u59 59),(R u62 Z2341 62),Z3763⟩,⟨(R u80 Z394 80),Z1782,Z2665,(R (R Z3943 u14 14) u23 23)⟩,⟨Z665,(R Z1982 u55 55),Z2948,(R Z4054 u29 29)⟩,⟨(R u18 Z974 18),(R Z2114 u97 97),Z3496,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1400 32),(R u63 Z2390 63),Z3806⟩,⟨(R u65 Z449 65),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),(R Z3965 u29 29)⟩,⟨(R u95 Z762 95),Z2025,(R (R Z3017 u114 114) u126 126),Z4115⟩,⟨Z1065,Z2174,Z3579,Z1065⟩⟩,⟨⟨(R u1 Z212 1),(R u127 (R u95 Z1594 95) 127),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3849⟩,⟨Z532,Z1881,(R Z2776 u22 22),(R Z3985 u29 29)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,(R u62 (R u30 Z3196 30) 62),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1178 u119 119),Z2229,Z3649,(R Z1178 u119 119)⟩⟩,⟨⟨Z309,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u80 Z608 80),(R u34 Z1917 34),Z2904,(R Z4026 u23 23)⟩,⟨Z917,Z2083,Z3341,Z917⟩,⟨Z1265,(R Z2299 u61 61),Z3719,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1369,Z2359,Z3773⟩,⟨(R u1 Z417 1),Z1792,Z2678,(R Z3949 u14 14)⟩,⟨(R Z722 u94 94),(R (R Z2005 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),(R Z4059 u29 29)⟩,⟨(R u18 Z985 18),(R u34 Z2119 34),Z3517,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1412 32),(R u63 Z2398 63),Z3826⟩,⟨Z512,(R Z1850 u108 108),Z2733,Z3971⟩,⟨(R u80 Z805 80),Z2031,Z3091,Z4131⟩,⟨(R u82 Z1103 82),(R Z2193 u59 59),Z3617,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u127 (R u95 Z1599 95) 127),Z2512,Z3861⟩,⟨Z548,Z1888,Z2795,Z3998⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3318,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1202 32),Z2233,Z3663,(R u32 Z1202 32)⟩⟩,⟨⟨Z330,Z1751,Z2630,Z3897⟩,⟨Z633,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),(R Z4031 u23 23)⟩,⟨(R Z940 u23 23),Z2091,Z3445,(R Z940 u23 23)⟩,⟨Z1277,Z2320,Z3726,Z1277⟩⟩⟩,⟨⟨⟨Z88,Z1375,Z2370,Z3789⟩,⟨(R u1 Z424 1),Z1799,Z2682,(R Z3953 u14 14)⟩,⟨(R (R Z747 u16 16) u31 31),Z2011,(R u62 Z2971 62),(R Z4063 u29 29)⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3559,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1440,Z2435,Z3830⟩,⟨Z519,Z1860,(R (R Z2748 u119 119) u125 125),Z3976⟩,⟨(R u80 Z812 80),Z2041,(R (R Z3096 u59 59) u64 64),Z4138⟩,⟨Z1156,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3632,Z1156⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u97 97) u114 114),Z3873⟩,⟨Z558,Z1898,Z2871,Z4014⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),Z2063,Z3324,(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26)⟩,⟨Z1218,Z2240,Z3684,Z1218⟩⟩,⟨⟨Z341,Z1765,(R (R Z2646 u119 119) u123 123),(R Z3918 u14 14)⟩,⟨Z650,(R u98 Z1950 98),Z2922,Z4038⟩,⟨Z961,Z2097,Z3464,Z961⟩,⟨(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3739,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u95 Z1384 95),(R Z2380 u126 126),Z3799⟩,⟨(R u65 Z441 65),(R u34 Z1810 34),(R Z2697 u114 114),(R Z3959 u14 14)⟩,⟨(R u80 Z751 80),Z2017,Z2995,Z4105⟩,⟨Z1053,(R u98 Z2163 98),Z3574,Z1053⟩⟩,⟨⟨(R u1 Z205 1),(R u95 Z1487 95),(R (R Z2459 u16 16) u64 64),Z3837⟩,⟨Z528,Z1874,Z2753,(R Z3981 u23 23)⟩,⟨(R u80 Z821 80),Z2045,(R (R Z3121 u108 108) u123 123),(R u80 Z821 80)⟩,⟨(R u95 Z1163 95),(R (R Z2222 u111 111) u123 123),Z3639,(R u95 Z1163 95)⟩⟩,⟨⟨Z300,(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨Z564,Z1905,(R (R Z2881 u55 55) u64 64),(R Z4022 u23 23)⟩,⟨(R u82 Z906 82),Z2070,Z3333,(R u82 Z906 82)⟩,⟨Z1235,Z2276,Z3703,Z1235⟩⟩,⟨⟨Z346,Z1777,Z2654,(R Z3924 u29 29)⟩,⟨Z654,Z1962,(R (R Z2935 u59 59) u61 61),Z4045⟩,⟨Z966,Z2106,Z3489,Z966⟩,⟨Z1344,Z2331,Z3759,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u59 59),(R u62 Z2343 62),Z3764⟩,⟨Z402,Z1789,Z2670,(R Z3944 u14 14)⟩,⟨Z670,(R Z1983 u55 55),Z2958,(R Z4055 u29 29)⟩,⟨(R u18 Z981 18),(R Z2115 u97 97),Z3498,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1401 32),(R u63 Z2392 63),Z3813⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3967⟩,⟨(R u95 Z764 95),Z2026,Z3071,Z4124⟩,⟨Z1069,Z2179,Z3613,Z1069⟩⟩,⟨⟨(R u1 Z213 1),(R u127 (R u95 Z1595 95) 127),Z2488,Z3854⟩,⟨Z542,Z1882,Z2782,(R Z3986 u29 29)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2053,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,Z2230,Z3651,Z1182⟩⟩,⟨⟨Z315,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R Z615 u108 108),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),(R Z4028 u23 23)⟩,⟨Z926,Z2086,Z3384,Z926⟩,⟨Z1268,(R Z2300 u61 61),Z3721,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1370,Z2362,Z3774⟩,⟨(R u1 Z420 1),(R Z1794 u97 97),Z2679,(R Z3950 u14 14)⟩,⟨Z724,(R (R Z2008 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),(R Z4060 u29 29)⟩,⟨(R u82 Z997 82),(R u34 Z2122 34),Z3524,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1413 32),(R u63 Z2399 63),Z3827⟩,⟨Z513,Z1852,Z2736,Z3972⟩,⟨(R u80 Z807 80),Z2034,(R (R Z3092 u59 59) u64 64),Z4133⟩,⟨(R u82 Z1109 82),(R Z2195 u59 59),Z3618,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u95 Z1600 95) u96 96),Z2513,Z3863⟩,⟨Z551,Z1892,(R (R Z2804 u114 114) u126 126),Z3999⟩,⟨(R u82 (R u65 Z862 65) 82),Z2057,Z3319,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1205 u22 22) u23 23),Z2235,Z3665,(R (R Z1205 u22 22) u23 23)⟩⟩,⟨⟨Z333,Z1752,(R (R Z2641 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨(R (R Z639 u14 14) u29 29),(R u98 Z1942 98),(R Z2911 u128 128),(R Z4032 u23 23)⟩,⟨Z950,Z2093,Z3460,Z950⟩,⟨Z1280,(R (R Z2323 u111 111) u125 125),Z3733,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 Z1378 95),(R Z2376 u126 126),Z3791⟩,⟨(R u1 Z426 1),(R u34 Z1800 34),Z2690,(R Z3955 u14 14)⟩,⟨(R (R Z748 u16 16) u31 31),Z2013,(R u62 Z2977 62),Z4085⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3560,(R u82 Z1009 82)⟩⟩,⟨⟨Z176,(R Z1441 u96 96),Z2446,Z3831⟩,⟨Z522,Z1866,(R Z2749 u119 119),Z3977⟩,⟨(R u80 Z814 80),Z2042,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4139⟩,⟨(R u95 Z1157 95),(R (R Z2218 u108 108) u111 111),Z3633,(R u95 Z1157 95)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2539 u97 97) u114 114),Z3874⟩,⟨Z559,(R Z1900 u97 97),Z2872,(R Z4017 u23 23)⟩,⟨(R u82 Z901 82),Z2064,Z3325,(R u82 Z901 82)⟩,⟨Z1224,Z2242,Z3686,Z1224⟩⟩,⟨⟨Z342,Z1766,Z2647,Z3919⟩,⟨Z651,Z1955,Z2932,Z4040⟩,⟨Z962,Z2100,Z3465,Z962⟩,⟨(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3741,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1391 u123 123),(R Z2381 u126 126),Z3800⟩,⟨(R u65 Z443 65),(R u34 Z1811 34),(R Z2699 u114 114),Z3962⟩,⟨(R u95 (R u80 Z753 80) 95),Z2019,Z3001,Z4106⟩,⟨Z1058,(R Z2166 u108 108),Z3575,Z1058⟩⟩,⟨⟨(R u1 Z206 1),Z1490,(R (R Z2460 u16 16) u64 64),Z3840⟩,⟨Z529,Z1875,(R u62 Z2755 62),(R Z3982 u23 23)⟩,⟨(R (R u80 Z824 80) u96 96),Z2046,(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R u80 Z824 80) u96 96)⟩,⟨(R u95 Z1166 95),Z2224,Z3641,(R u95 Z1166 95)⟩⟩,⟨⟨Z302,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R Z588 u16 16),(R u34 Z1906 34),(R (R Z2883 u55 55) u64 64),(R Z4023 u23 23)⟩,⟨(R u82 Z907 82),Z2076,Z3335,(R u82 Z907 82)⟩,⟨Z1251,Z2285,Z3706,Z1251⟩⟩,⟨⟨Z347,Z1778,Z2655,Z3938⟩,⟨Z657,Z1965,(R (R Z2938 u59 59) u61 61),Z4048⟩,⟨Z967,Z2109,Z3491,Z967⟩,⟨Z1349,(R u62 Z2332 62),Z3760,Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

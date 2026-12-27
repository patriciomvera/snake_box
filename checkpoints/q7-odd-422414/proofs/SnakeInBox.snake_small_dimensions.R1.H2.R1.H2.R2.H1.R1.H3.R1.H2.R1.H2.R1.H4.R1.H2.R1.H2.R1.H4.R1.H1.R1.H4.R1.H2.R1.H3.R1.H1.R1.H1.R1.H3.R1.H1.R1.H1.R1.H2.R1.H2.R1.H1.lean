import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2456401 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12482723870) (lf 155659) (lf 155659)) (lf 15906349229) (lf 101553901283135817486237712) (lf 1085497268139327664)) (node (node (lf 7674638256168252850316) (lf 133053121708086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772698647) (lf 47834326425623) (lf 3277083)) (node (node (lf 119857237680266) (lf 16241279077) (lf 119857237680266) (lf 119857237680266)) (lf 103915929829532) (lf 53332555702301) (lf 3244369)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 127008828350631) (lf 3539325))) (node (node (node (lf 109962438246537) (lf 12215148598) (lf 109962438246537) (lf 109962438246537)) (lf 7583703057) (lf 132506252353681) (lf 133605831098546)) (node (node (lf 1237015) (lf 14630469699) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 53332287348809) (lf 3309863)) (node (lf 8117414155484147122316) (lf 1679561) (lf 6510338135) (lf 3244381)) (node (lf 1035927981531652258) (lf 5436448843) (lf 1925227) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 15704809578) (lf 13624270987) (lf 13624270987)) (lf 63225878470707) (lf 102158438020455122562727954) (lf 7852499005)) (node (node (lf 14362542231) (lf 131955220676686) (lf 14362542231) (lf 14362542231)) (lf 32439015923739) (lf 136903762026649) (lf 3391803)) (node (lf 53328528793625) (lf 118211393167559) (lf 12986944728738600452128) (lf 3211625)) (node (lf 15637881001) (lf 15906480269) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 43432789794823) (lf 15436464230) (lf 43432789794823) (lf 43432789794823)) (lf 7852204085) (lf 7852499029) (lf 3285391)) (node (node (lf 32437673631771) (lf 131956025983066) (lf 32437673631771) (lf 32437673631771)) (lf 4094124085) (lf 990912328639266970) (lf 3162439)) (node (lf 123156108083344) (lf 14564270279) (lf 827491) (lf 3424627)) (node (lf 8633859947400709554314) (lf 114363102445710) (lf 1974385) (lf 102265050841116)))) (node (node (node (node (lf 1327242) (lf 14630469662) (lf 1327242) (lf 1327242)) (lf 96218744414351) (lf 123709085573321) (lf 64329148424243)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 3408159)) (node (node (lf 33537319477261) (lf 131956831289446) (lf 33537319477261) (lf 33537319477261)) (lf 3825606689) (lf 123709890977997) (lf 3359063)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 127008761233574) (lf 3441023))) (node (node (node (lf 1812062219) (lf 13825064995) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 8855446076609906933904) (lf 13724904574675183108148)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 101717107974297) (lf 12691760790363645214744) (lf 3326251)) (node (lf 18144022421519) (lf 1876181) (lf 6376087631) (lf 3408225)) (node (lf 7046766631) (lf 7315529805) (lf 1630362445917470794) (lf 123154966773776))) (node (node (node (lf 7453250302387237781643) (lf 16241680498) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 208914994659388)) (node (node (lf 84628054252200188107210760) (lf 123159664394326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1414163272302936090) (lf 9150593986187708924056) (lf 3375425)) (node (lf 2214830105) (lf 117661570236615) (lf 15101304993) (lf 3391851)) (node (lf 10994520700901422022666) (lf 44535523106831) (lf 62129722712109) (lf 119856968712216))) (node (node (node (lf 113811198713999) (lf 2031790) (lf 113811198713999) (lf 113811198713999)) (lf 12685058227) (lf 16443416787) (lf 3449251)) (node (node (lf 50029859659795) (lf 15369764960) (lf 50029859659795) (lf 50029859659795)) (lf 4094124085) (lf 120410617757850) (lf 3424585)) (node (lf 417827) (lf 15638077641) (lf 1876195) (lf 3277173)) (node (lf 4094009387) (lf 62127843434573) (lf 62129454063665) (lf 119857237147676)))) (node (node (node (node (lf 4764852231) (lf 15435874334) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 123709085573265) (lf 1666395641519685682)) (node (node (lf 3422773267) (lf 15369453626) (lf 3422773267) (lf 3422773267)) (lf 100617327796375) (lf 118211661586583) (lf 3522847)) (node (node (lf 121508719730843) (lf 133056611369066) (lf 121508719730843) (lf 121508719730843)) (lf 175925618933792) (lf 123709890928797) (lf 3490135)) (node (lf 10847144904496058220550) (lf 120410416439435) (lf 13282128667113555558440) (lf 83572547584016))) (node (node (node (lf 5033385995) (lf 14630469667) (lf 5033385995) (lf 5033385995)) (lf 132503030800529) (lf 63227757764691) (lf 1103514964915290292)) (node (node (lf 47832446984211) (lf 2031683) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 119311441764505) (lf 3277107)) (node (lf 10551960966121102950414) (lf 56630151028807) (lf 6375989279) (lf 3539297)) (node (lf 7046897705) (lf 14027432139) (lf 130307900334283) (lf 131951059927056))) (node (node (node (lf 112710479126669) (lf 12483674170) (lf 112710479126669) (lf 112710479126669)) (lf 133603213631667) (lf 133055538446547) (lf 2040033)) (node (node (lf 119307817394327) (lf 131955757547606) (lf 119307817394327) (lf 119307817394327)) (lf 102816351084699) (lf 12765570287955625001034) (lf 3522881)) (node (lf 2214797329) (lf 5436416071) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 129204361732267) (lf 12322848423588720590862) (lf 7584194605) (lf 128653061865496))) (node (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 12416622741) (lf 16443482325) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 133055940280416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4094009373) (lf 6510321755) (lf 3342667)) (node (lf 1466531) (lf 58829174317131) (lf 1892455) (lf 3449251)) (node (lf 7315267629) (lf 53331750412305) (lf 1657386792259289136) (lf 128653330300956)))) (node (node (node (node (lf 9740061028098951421958) (lf 2031646) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 3288702993) (lf 132505178579089) (lf 133605898215603)) (node (node (lf 117108525703317) (lf 133053390143546) (lf 117108525703317) (lf 117108525703317)) (lf 100617260679318) (lf 118761685827734) (lf 3260709)) (node (node (lf 6936696433977169445004) (lf 16644980850) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 811075) (lf 1008927827197264028) (lf 3359067)) (node (lf 127005875364007) (lf 981897982156300426) (lf 136904835915977) (lf 10939924496))) (node (node (node (lf 11476770955) (lf 1876003) (lf 11476770955) (lf 11476770955)) (lf 32439284441139) (lf 63227757748243) (lf 16712016089)) (node (node (lf 47832446984199) (lf 13825253454) (lf 47832446984199) (lf 47832446984199)) (lf 1116994424494424216) (lf 136903762043081) (lf 3506487)) (node (lf 18144022470673) (lf 47834057990151) (lf 53332555735073) (lf 3359079)) (node (lf 15637749927) (lf 14832771277) (lf 129758144512170) (lf 10200793112))) (node (node (node (lf 17043571204103) (lf 14631157850) (lf 17043571204103) (lf 17043571204103)) (lf 3825639475) (lf 7852433491) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 14630559834) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366643761306) (lf 121510733439179) (lf 3227973)) (node (lf 123705863938201) (lf 7047094345) (lf 1053968771944571042) (lf 3506545)) (node (lf 129205167055019) (lf 113813078204559) (lf 1080994218402152652) (lf 10469269532))) (node (node (node (lf 114910844690577) (lf 15369420854) (lf 114910844690577) (lf 114910844690577)) (lf 9002857885867424759956) (lf 1761367) (lf 3211543)) (node (node (lf 120407060603019) (lf 15704342629) (lf 120407060603019) (lf 120407060603019)) (lf 103916399599773) (lf 6241869853) (lf 3440975)) (node (lf 1417379) (lf 58829174300683) (lf 1612345848116068390) (lf 3391869)) (node (lf 15906218155) (lf 62128917192777) (lf 132507057660081) (lf 286750))))) (node (node (node (node (node (lf 548875) (lf 548894) (lf 548875) (lf 548875)) (lf 15906218125) (lf 123709085573325) (lf 1990771)) (node (node (lf 7674638256168252850312) (lf 16644489270) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146674501828646) (lf 12617996333166656897094) (lf 3391773)) (node (node (lf 119859250954395) (lf 2031717) (lf 119859250954395) (lf 119859250954395)) (lf 4094107697) (lf 6510321693) (lf 3162451)) (node (lf 1482925) (lf 120410416455883) (lf 127558852821190) (lf 3359103))) (node (node (node (lf 109962438312073) (lf 12482723875) (lf 109962438312073) (lf 109962438312073)) (lf 11216124826914660876304) (lf 8855446076609906966728) (lf 2007157)) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (lf 3825639449) (lf 53332287348761) (lf 3162411)) (node (lf 8117414157133615890572) (lf 1745097) (lf 6510338127) (lf 3342685)) (node (lf 1384489) (lf 6241755211) (lf 59930565173323) (lf 113259361976336))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 120410953392339) (lf 7315628093)) (node (node (lf 14362787991) (lf 133054732320846) (lf 14362787991) (lf 14362787991)) (lf 11584825526706189451290) (lf 123709622395033) (lf 3506491)) (node (lf 2214846481) (lf 127007486189767) (lf 12986944728738332016672) (lf 3309929)) (node (lf 1400875) (lf 8707854109071898132620) (lf 1941613) (lf 10201096216))) (node (node (node (lf 9961593089371192508422) (lf 15704899690) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4094074901) (lf 7852433429) (lf 3293443)) (node (node (lf 50029859676187) (lf 133055537627226) (lf 50029859676187) (lf 50029859676187)) (lf 4094124077) (lf 120960977617050) (lf 3211591)) (node (lf 1335331) (lf 15638012103) (lf 860261) (lf 3473779)) (node (lf 8633913990596238000266) (lf 113813011087502) (lf 62129722695761) (lf 10469531676)))) (node (node (node (node (lf 1006706695) (lf 15033171998) (lf 1006706695) (lf 1006706695)) (lf 792729753094504590) (lf 132505178595529) (lf 63228563054643)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 101717107957927) (lf 119311441748167) (lf 3440927)) (node (node (lf 85837127663781805736280084) (lf 133056342933606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 175925887434800) (lf 123709890977949) (lf 3408215)) (node (lf 1368103) (lf 120410282221707) (lf 1908841) (lf 3473791))) (node (node (node (lf 2885804043) (lf 13825761358) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 8855446076609772716176) (lf 136905641320661)) (node (node (lf 47832447000599) (lf 15704342595) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 12691792317210304249880) (lf 3178801)) (node (lf 17044242358287) (lf 125358554317000) (lf 6376087583) (lf 3473761)) (node (lf 3825606697) (lf 5436448781) (lf 1630362445917470762) (lf 9664503824))) (node (node (node (lf 86321394720907) (lf 2031651) (lf 86321394720907) (lf 86321394720907)) (lf 102816619602099) (lf 119861130461395) (lf 208914457788476)) (node (node (lf 84122774184073) (lf 14362124374) (lf 84122774184073) (lf 84122774184073)) (lf 1414162721943142426) (lf 1794139) (lf 3408193)) (node (lf 53328528777241) (lf 126457663258823) (lf 1013430876934635680) (lf 3457387)) (node (lf 10994736873683535806474) (lf 43435743043599) (lf 7315742797) (lf 123155503644696))) (node (node (node (lf 113811198697611) (lf 102266795671606) (lf 113811198697611) (lf 113811198697611)) (lf 12148170901) (lf 14295916693) (lf 3482023)) (node (node (lf 32437673615371) (lf 126458870415456) (lf 32437673615371) (lf 32437673615371)) (lf 4094124077) (lf 1810525) (lf 3162443)) (node (lf 811043) (lf 15638143177) (lf 1908965) (lf 3309941)) (node (lf 7315234859) (lf 53331750412361) (lf 1657386792527921232) (lf 123155772080156)))) (node (node (node (node (lf 2617434119) (lf 15704342558) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 132505178595473) (lf 1666395090623021106)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 101167352135846) (lf 118761685926086) (lf 3178789)) (node (node (lf 121508719763613) (lf 16644915306) (lf 121508719763613) (lf 121508719763613)) (lf 581699) (lf 123709890863261) (lf 3539287)) (node (lf 100617059377319) (lf 129206509461643) (lf 13282160193960214593576) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (lf 1080961229026328744) (lf 63228026200147) (lf 1117027413064843444)) (node (node (lf 30238650327047) (lf 117661569302606) (lf 30238650327047) (lf 30238650327047)) (lf 136901614280857) (lf 123709622509769) (lf 3326259)) (node (lf 10551960965571011592206) (lf 56630687899719) (lf 1843297) (lf 3162467)) (node (lf 11879653543) (lf 14832738507) (lf 130307900334251) (lf 133050571571216))) (node (node (node (lf 918828892453707914) (lf 1425475) (lf 918828892453707914) (lf 918828892453707914)) (lf 837769598330101922) (lf 1744981) (lf 1974497)) (node (node (lf 101715094462601) (lf 133055269191766) (lf 101715094462601) (lf 101715094462601)) (lf 846779546229620890) (lf 12765570287955625000986) (lf 3547567)) (node (lf 6509830169) (lf 5973286983) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 102815948431499) (lf 12322848423038629232654) (lf 132507057873101) (lf 131951596797976))) (node (node (node (lf 26940249612303) (lf 119858981978166) (lf 26940249612303) (lf 26940249612303)) (lf 16443187381) (lf 14832803989) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 16644833376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 499757) (lf 53332555816989) (lf 3375437)) (node (lf 1859747) (lf 58829979623499) (lf 57731273482311) (lf 3187075)) (node (lf 7315365933) (lf 62127843434513) (lf 16175177961) (lf 131951865233436)))) (node (node (node (node (lf 92919001391241) (lf 1425443) (lf 92919001391241) (lf 92919001391241)) (lf 7583703085) (lf 132506252353737) (lf 134156727894226)) (node (node (lf 117110136316053) (lf 16644522042) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 118211594469526) (lf 3309861)) (node (lf 8117288054694580748428) (lf 630857) (lf 995415378645057692) (lf 3391835)) (node (lf 819750800968704162) (lf 1053955576194228362) (lf 136904835915945) (lf 11678122000))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 63225610018867) (lf 63228026183699) (lf 16712016057)) (node (node (lf 84023517546404981246148614) (lf 15369617486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1531963) (lf 119311441666201) (lf 3522871)) (node (lf 2214846493) (lf 56630151012359) (lf 53332287299617) (lf 3424615)) (node (lf 12416589993) (lf 15906513101) (lf 1062978719843958954) (lf 10939990040))) (node (node (node (lf 43431850270727) (lf 15033811040) (lf 43431850270727) (lf 43431850270727)) (lf 7852171315) (lf 6241853525) (lf 3195139)) (node (node (lf 7969822190145161576584) (lf 15369715802) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846779546229620890) (lf 121510733373595) (lf 3260741)) (node (lf 123705863938193) (lf 7047159881) (lf 1089997568963535010) (lf 3539313)) (node (lf 129204361715851) (lf 114363102478534) (lf 1080994218402152620) (lf 10940022812))) (node (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 48934106587207) (lf 3277079)) (node (node (lf 120409073885339) (lf 15705350250) (lf 120409073885339) (lf 120409073885339)) (lf 103916332548268) (lf 6510321749) (lf 3457359)) (node (lf 1482915) (lf 58829979607051) (lf 1612345298024710182) (lf 3416479)) (node (lf 12685025453) (lf 53331750363153) (lf 16175145137) (lf 1335326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825064990) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510351) (lf 132505178595533) (lf 64329148555347)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501828630) (lf 12617996333166656897046) (lf 3490077)) (node (node (lf 119859250946186) (lf 2031845) (lf 119859250946186) (lf 119859250946186)) (lf 4094107681) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 1876141) (lf 129206509478091) (lf 127558852821158) (lf 3383707))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (lf 97318524526737) (lf 8855378520966094717072) (lf 7852679253)) (node (node (lf 17044108140551) (lf 827459) (lf 17044108140551) (lf 17044108140551)) (lf 3825541145) (lf 53332287332377) (lf 3244331)) (node (lf 18144022454295) (lf 1745101) (lf 6510338079) (lf 3318163)) (node (lf 3288670247) (lf 7315497035) (lf 59930564976683) (lf 117657408552976))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 92484965266054652776169490) (lf 133605092925651) (lf 208914994790492)) (node (node (lf 1253401) (lf 16644685902) (lf 1253401) (lf 1253401)) (lf 1414163272303001642) (lf 136903761928345) (lf 3522875)) (node (lf 53328528793617) (lf 127008023060679) (lf 15101305049) (lf 3342697)) (node (lf 58827831877675) (lf 1695823) (lf 7584194667) (lf 113259898847256))) (node (node (node (lf 96216999387275) (lf 16107552880) (lf 96216999387275) (lf 96216999387275)) (lf 7852236853) (lf 14564368595) (lf 3326211)) (node (node (lf 50031738724379) (lf 16644784218) (lf 50031738724379) (lf 50031738724379)) (lf 4094124061) (lf 120960977551514) (lf 3293511)) (node (lf 319523) (lf 13490512009) (lf 893029) (lf 3506547)) (node (lf 1417261) (lf 1712209) (lf 62129722695729) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 827422) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 114912858284177) (lf 1666395641519816786)) (node (node (lf 3422740499) (lf 123157785346106) (lf 3422740499) (lf 3422740499)) (lf 101717107957911) (lf 119311441748119) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 16644882534) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 175925887434784) (lf 121510733455517) (lf 3424599)) (node (lf 56628540137479) (lf 129206375243915) (lf 62129454243913) (lf 3506559))) (node (node (node (lf 5033287691) (lf 14362001443) (lf 5033287691) (lf 5033287691)) (lf 132503030849681) (lf 1728595) (lf 136905641320629)) (node (node (lf 30238650327059) (lf 16107044931) (lf 30238650327059) (lf 30238650327059)) (lf 101717107875993) (lf 123709622509781) (lf 3211569)) (node (lf 10551960966121102983190) (lf 1630279) (lf 6376054863) (lf 3490145)) (node (lf 3288670217) (lf 7315628109) (lf 1630362445917274154) (lf 126453501706256))) (node (node (node (lf 112709673787531) (lf 2031779) (lf 112709673787531) (lf 112709673787531)) (lf 133602945179827) (lf 133055269994707) (lf 3129438)) (node (node (lf 119307280507029) (lf 15369683030) (lf 119307280507029) (lf 119307280507029)) (lf 103916399648939) (lf 51133398278219) (lf 3473729)) (node (lf 2214830097) (lf 126458200129735) (lf 1859683) (lf 3506539)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 7315742765) (lf 15369175064))) (node (node (node (lf 95667176464522) (lf 12214362166) (lf 95667176464522) (lf 95667176464522)) (lf 16443154611) (lf 14832836821) (lf 3514795)) (node (node (lf 50029859659787) (lf 128657893703776) (lf 50029859659787) (lf 50029859659787)) (lf 4094124061) (lf 53332555817045) (lf 3195211)) (node (lf 1368227) (lf 1663051) (lf 1941733) (lf 3342709)) (node (lf 4094042157) (lf 62127843434569) (lf 1657386792527921200) (lf 15369207836)))) (node (node (node (node (lf 4764917767) (lf 16107044894) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 132506252353741) (lf 134706483716307)) (node (node (lf 5570453523) (lf 128655343566906) (lf 5570453523) (lf 5570453523)) (lf 101167352135830) (lf 118761685926038) (lf 3195173)) (node (node (lf 121506572181645) (lf 133057014022256) (lf 121506572181645) (lf 121506572181645)) (lf 614467) (lf 1008927827197329612) (lf 3211609)) (node (lf 127005338443943) (lf 129207314768011) (lf 132506789404873) (lf 9663922192))) (node (node (node (lf 9597722763) (lf 15033172003) (lf 9597722763) (lf 9597722763)) (lf 1080961228892078224) (lf 63228026216531) (lf 16712114393)) (node (node (lf 47830836371463) (lf 119860592590926) (lf 47830836371463) (lf 47830836371463)) (lf 136901614182553) (lf 136904298930391) (lf 3359031)) (node (lf 1318945) (lf 56629748359175) (lf 53332555800657) (lf 3309923)) (node (lf 12416524455) (lf 15906480331) (lf 130307900137643) (lf 16644177936))) (node (node (node (lf 1171471) (lf 13825851470) (lf 1171471) (lf 1171471)) (lf 1089971177462849698) (lf 5973385299) (lf 16644964576)) (node (node (lf 119307280490633) (lf 16644751446) (lf 119307280490633) (lf 119307280490633)) (lf 103366643826858) (lf 12765570287955624935450) (lf 3178821)) (node (lf 6509830161) (lf 7047028807) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 129204227498123) (lf 114912858300615) (lf 132507057873069) (lf 16644243480))) (node (node (node (lf 114908697043081) (lf 123157516910646) (lf 114908697043081) (lf 114908697043081)) (lf 12685058197) (lf 16443416725) (lf 3211535)) (node (node (lf 85232590957988797898440714) (lf 15435874405) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 499741) (lf 6241869909) (lf 3359055)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 1612345848116297798) (lf 3219847)) (node (lf 11879686315) (lf 62128917192781) (lf 16175177937) (lf 133051376877596)))) (node (node (node (node (lf 110511187435657) (lf 1425571) (lf 110511187435657) (lf 110511187435657)) (lf 3288670225) (lf 123709085524113) (lf 134156727894194)) (node (node (lf 116560313385109) (lf 13825065027) (lf 116560313385109) (lf 116560313385109)) (lf 3825655861) (lf 1777753) (lf 3326245)) (node (lf 8117414157133615939732) (lf 696393) (lf 1008927826794610844) (lf 3490139)) (node (lf 1035923583082487970) (lf 1053962173263995018) (lf 8855486620552901755048) (lf 100065222246416))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 63225878454323) (lf 102157552558725185994768402) (lf 1121530463204868280)) (node (node (lf 118209782161559) (lf 126457662455886) (lf 118209782161559) (lf 118209782161559)) (lf 33539064487963) (lf 136903762043033) (lf 3211577)) (node (lf 53328528793629) (lf 98530627489893313900199942) (lf 12986944728738600517712) (lf 3457383)) (node (lf 11879653513) (lf 15906611405) (lf 129758144315562) (lf 11678187544))) (node (node (node (lf 43432789811215) (lf 1425509) (lf 43432789811215) (lf 43432789811215)) (lf 4094107701) (lf 7852466261) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 126458467762266) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 102816283967642) (lf 120410684874907) (lf 3293509)) (node (lf 123705863905425) (lf 99135754527527676485877768) (lf 1089999767986790562) (lf 3359091)) (node (lf 129205167022219) (lf 936862535504150670) (lf 1067481769849749676) (lf 11678220316))) (node (node (node (lf 7674566190327676371080) (lf 128655075131446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 31339772796967) (lf 48934106587159) (lf 3522841)) (node (node (lf 120409073868939) (lf 16107044965) (lf 120409073868939) (lf 120409073868939)) (lf 103916332548252) (lf 53332555767837) (lf 3490127)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 128108608643271) (lf 3473789)) (node (lf 15906250925) (lf 62127843385361) (lf 132506789224625) (lf 1425438))))) (node (node (node (node (node (lf 1335435) (lf 14362001438) (lf 1335435) (lf 1335435)) (lf 97318524477583) (lf 114912858316945) (lf 64329148555315)) (node (node (lf 1543675923) (lf 113262180548666) (lf 1543675923) (lf 1543675923)) (lf 1396146674501730326) (lf 12617996333166656798742) (lf 3359007)) (node (node (lf 1286173) (lf 128658296356966) (lf 1286173) (lf 1286173)) (lf 4094042145) (lf 123709890978005) (lf 3342675)) (node (lf 1876149) (lf 113813212455051) (lf 127558852591782) (lf 3408255))) (node (node (node (lf 1006739467) (lf 1335363) (lf 1006739467) (lf 1006739467)) (lf 132503030849709) (lf 8855446076609906966672) (lf 7852679221)) (node (node (lf 30238650343447) (lf 1876035) (lf 30238650343447) (lf 30238650343447)) (lf 11511025036863824265240) (lf 53332287234073) (lf 3309867)) (node (lf 18144022454287) (lf 1876173) (lf 6376087639) (lf 3375457)) (node (lf 3825541159) (lf 6241787981) (lf 58830516477995) (lf 119856431841296))) (node (node (node (lf 13624500363) (lf 16241279011) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 133605361361107) (lf 208914994790460)) (node (node (lf 84628054252200188107210772) (lf 119861129461846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272303001626) (lf 8265118743802991411352) (lf 3350935)) (node (lf 6509830175) (lf 127008023109831) (lf 15101305041) (lf 3359083)) (node (lf 58827831861259) (lf 44535523139599) (lf 62129722712141) (lf 117657945423896))) (node (node (node (lf 113809185431691) (lf 16241770610) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 14832804051) (lf 3350935)) (node (node (lf 32437673615379) (lf 15033213024) (lf 32437673615379) (lf 32437673615379)) (lf 499771) (lf 990912328639266970) (lf 3342663)) (node (lf 352291) (lf 14564335817) (lf 958565) (lf 3539315)) (node (lf 3288703019) (lf 53331750412365) (lf 62129722499121) (lf 117658213859356)))) (node (node (node (node (lf 2617368583) (lf 1875998) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 132506252353743) (lf 1666395641519816754)) (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 101717107859607) (lf 119311441649815) (lf 3490079)) (node (node (lf 103914386186381) (lf 131957099724906) (lf 103914386186381) (lf 103914386186381)) (lf 175925887369248) (lf 121510733389981) (lf 3473751)) (node (lf 10846928731713944436742) (lf 129207314800843) (lf 62129454243881) (lf 3539327))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 50033618231379) (lf 134706483601589)) (node (node (lf 47830836371475) (lf 16241279043) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297257) (lf 136903762043093) (lf 3162419)) (node (lf 10551960966121102983182) (lf 47834058006599) (lf 6376054815) (lf 3514795)) (node (lf 7046832169) (lf 100344827939109294114947084) (lf 1630361895557480490) (lf 128652524994576))) (node (node (node (lf 112710479093899) (lf 12215238710) (lf 112710479093899) (lf 112710479093899)) (lf 133603213615283) (lf 133055538430163) (lf 2040049)) (node (node (lf 101715631349911) (lf 128657222615126) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648923) (lf 51133398212635) (lf 3506497)) (node (lf 6509830173) (lf 1646665) (lf 63229100089443) (lf 3285391)) (node (lf 96218878664843) (lf 12322848423588720623630) (lf 7584194637) (lf 126454038577176))) (node (node (node (lf 113259362508938) (lf 113261912113206) (lf 113259362508938) (lf 113259362508938)) (lf 12685090997) (lf 16443449557) (lf 3547567)) (node (node (lf 50031738740763) (lf 131956428636256) (lf 50031738740763) (lf 50031738740763)) (lf 499765) (lf 53332555817037) (lf 3244363)) (node (lf 1400995) (lf 50033081294923) (lf 2007269) (lf 3252619)) (node (lf 3288702989) (lf 62128917192783) (lf 1657386792527724592) (lf 126454307012636)))) (node (node (node (node (lf 4765048839) (lf 16241279006) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 123709085556881) (lf 134706483716275)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 101167352037526) (lf 972895731106496662) (lf 3227941)) (node (node (lf 121508719730837) (lf 16644964464) (lf 121508719730837) (lf 121508719730837)) (lf 680003) (lf 1008927827197329564) (lf 3342681)) (node (lf 127005875314855) (lf 1053962173398221003) (lf 132506789404841) (lf 9663963152))) (node (node (node (lf 10403029131) (lf 15033720928) (lf 10403029131) (lf 10403029131)) (lf 1466419) (lf 50033618214931) (lf 16712114361)) (node (node (lf 47832447049751) (lf 123159127523406) (lf 47832447049751) (lf 47832447049751)) (lf 833265998702641304) (lf 123709622509721) (lf 3424567)) (node (lf 18144022470681) (lf 56630687948871) (lf 53332555800609) (lf 3342691)) (node (lf 11342766217) (lf 13758980237) (lf 129758144512202) (lf 85772107743256))) (node (node (node (lf 17043571204107) (lf 14362722390) (lf 17043571204107) (lf 17043571204107)) (lf 1089973376486105250) (lf 6241820755) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 123159932829786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366643826842) (lf 12765570287405265141786) (lf 3195205)) (node (lf 88521223381137) (lf 5973352521) (lf 133606435250403) (lf 3482023)) (node (lf 102816082649227) (lf 114912858267791) (lf 130307900154029) (lf 10469228572))) (node (node (node (lf 114910844559497) (lf 12214640694) (lf 114910844559497) (lf 114910844559497)) (lf 16443220149) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 102814874558603) (lf 15436914790) (lf 102814874558603) (lf 102814874558603)) (lf 103916399665309) (lf 6241869901) (lf 3408207)) (node (lf 1384611) (lf 50033081278475) (lf 1612345848116297766) (lf 3375485)) (node (lf 12684992683) (lf 53331750395921) (lf 16175177905) (lf 16644276252)))) (node (node (node (node (lf 110512261243017) (lf 12214255651) (lf 110512261243017) (lf 110512261243017)) (lf 7583703081) (lf 132505178546321) (lf 134156727763122)) (node (node (lf 116560313417877) (lf 14362001475) (lf 116560313417877) (lf 116560313417877)) (lf 3825655849) (lf 53332287348821) (lf 3162407)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 6510338139) (lf 3539291)) (node (lf 1035927981128999074) (lf 1679437) (lf 9150666052578913616040) (lf 102264245534736))) (node (node (node (lf 11476787339) (lf 15704342563) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 102158438002440724053245970) (lf 7852630109)) (node (node (lf 12215058583) (lf 128656685744206) (lf 12215058583) (lf 12215058583)) (lf 33539064422427) (lf 123709622493337) (lf 3359035)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 12986944728738600517664) (lf 3178857)) (node (lf 15637815465) (lf 14832738445) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 43432789794827) (lf 1876142) (lf 43432789794827) (lf 43432789794827)) (lf 3825639445) (lf 5973385237) (lf 3260675)) (node (node (lf 1269787) (lf 128657491050586) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 120960977617098) (lf 3342661)) (node (lf 123156108116112) (lf 14027399367) (lf 1876069) (lf 3391859)) (node (lf 6862972516324592599178) (lf 114363102478478) (lf 1080994217999302828) (lf 100066027552796))) (node (node (node (lf 7674638247921714299016) (lf 131953610063926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796951) (lf 48934106488855) (lf 3244315)) (node (node (lf 102265051635850) (lf 16108003440) (lf 102265051635850) (lf 102265051635850)) (lf 103916332482716) (lf 6510321741) (lf 3539279)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 128108608413863) (lf 3506557)) (node (lf 12684992653) (lf 62128917192721) (lf 16174948529) (lf 12214255646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6a48dc4490925 0x148c1e6491d8442 0xd9c195491f87de 0xf8c1af83de9243) (w 0x24961c980089247 0x1a1a493c7850e71 0x24ae36489298f0a 0x1e14364492d825a)) (q (w 0x24c6077812c925f 0x206444d851f028e 0x101c1ef493391ca 0x1b4249bc069126b) (w 0x24e618886d18cde 0x1a3c188866d0d9d 0x24f611083109277 0x160a49fc0ef1119))) (q (q (w 0x12ec19549418aae 0x51c29285429287 0x23740778892928b 0x25264948726928f) (w 0x19b44a5c78d0c99 0x253e098894d8d1e 0x254633887830c99 0x1e0a4a9c7850e4d)) (q (w 0x255e39389558f0a 0x256e2a189598c9a 0x1e524aec7850d7d 0x1a6a4afc81507fe) (w 0x25860ba86dd0e4a 0x19ac39e4963863e 0x137a4b2c57b0e7b 0xa6c14a4967871e)))) (q (q (q (w 0x25ae0dc859e92d3 0x24824b6c44909bd 0x25c61f0896f8762 0xcaa4b9c7850ea1) (w 0xcaa4bac407081a 0x248c1a64977870e 0x19bc348497987c6 0x25f60ec821492f7)) (q (w 0xa524bfc25105a9 0x62c14c49818142 0x3bc09749838af6 0xf8a4c3c147130b) (w 0xf4272497192e2 0x20224c4c39107c6 0x202a4c5c51f0a4a 0x262e4c588d70a56))) (q (q (w 0x26360a381430f51 0xf824c7c1710011 0x1dcc35749918822 0x5d412386930d5f) (w 0x26561c383da9327 0x18ca185c2e70615 0xd9c24c427384e6 0x25cc39c499786be)) (q (w 0x101419547398bd6 0x16f24ccc35f0696 0x4c24cdc2110082 0x94a4cec141014e) (w 0x2574364499f84ce 0x25be232896e9343 0xc7c390876f0db1 0x6642c247218a0a))))) (q (q (q (q (w 0xc3c49581309347 0x1de43bd8728934b 0x26a64178008934f 0x1b3c4d5c72f0e59) (w 0x1bea4d7c541135b 0x1cbc37e49b18eae 0x19a633486b68dfb 0x1b2a35bc9490a81)) (q (w 0x20224d9c7790ef6 0x3e400449b58a4e 0x26e63c28718936f 0x19b436149bb8e4e) (w 0x26fe3bd86c0937b 0x26f438e49c18d12 0x20944db888a937b 0x20ce41980089387))) (q (q (w 0x270e4e180fb01ee 0x224e2c9b90eed 0x209400449c7906e 0xc7c33386de904b) (w 0x102419549c98d3a 0x27361a383da9397 0x19324e5c5091395 0x12c44a149cf8f12)) (q (w 0x2746201832a9287 0x274e402852f1165 0x274c298852d100d 0x1b243c286b493a7) (w 0x275611b82c68d6b 0xa1c35cc66d0d71 0x1dc438642878d1e 0xa224ecc68b13af)))) (q (q (q (w 0x2235cc68f0d72 0x73c10848219042 0x27760cc829893b7 0x1a3a4efc77b0ef1) (w 0x1dd434a466d8cda 0x1ac2347c1750d7a 0x92634c82490cc2 0x1986466882f0311)) (q (w 0x1a72358c6d5063d 0x2582333c1750cce 0x85212fc31f04be 0x85234ec1d700d6) (w 0xb541458009007a 0x202a417c1cd05b2 0x18724b0c52f0a42 0x278e2b489e18ade))) (q (q (w 0xb524f2c49107c5 0x27a616b89e78086 0xa624d6c9ad061d 0x16f24f5c16d02e2) (w 0x10c00449ed83b2 0x27c62ab85b893df 0x1bd24f9c5210a81 0x27de39389f58f0a)) (q (w 0x1dec38d49f987a2 0xf824fec70b13f7 0x182c2bd49ff8682 0x280e4d8868c9403) (w 0x9d42398117013d 0x1ff42978856940b 0x203c29788cc940f 0x215429887fc9413)))))) (q (q (q (q (q (w 0x26d64da88069417 0x26d4297852b118d 0x28361c884de936b 0x1e0a507c1990429) (w 0x2846326830f125e 0x1a740044a1385ea 0xbd43ee469d9002 0x285e17a87f0942b)) (q (w 0x286640c852b11c9 0x286e40c85311189 0x287640c852f11a9 0xa9a50fc93b0261) (w 0x22347c9030d1e 0x27ac0044a21903a 0x20ae415800893d7 0x25844648525100d))) (q (q (w 0x23ac292881092c3 0x28962a788129447 0x153c4764a27902e 0x289c29288f11453) (w 0x203c29288e8944f 0x20dc29287fa9457 0x1fac07188d6906f 0x15a42b7861a945b)) (q (w 0x28c60eb8210945f 0x5b40ce4a3380d6 0x28d6397878c833b 0x157251bc66b0ea9) (w 0x235a51cc0450b7a 0x177a51dc7eb09f2 0x10aa51ec56d0776 0x1d1a51fc323064a)))) (q (q (q (w 0x1dc43b04a418f0a 0x290e1d8839c8ec3 0x291601c803f00f5 0xe6a3aec7850eb9) (w 0x291e27184e90766 0x16a4524ca410eed 0x17762b685dc9497 0x2936133826f05ad)) (q (w 0x293e18689a1058d 0x1a4c528c7730cad 0x1d7a529c175000a 0x62c2bd475f8ef6) (w 0x196432b800494ab 0x19c43a385aa8caf 0x1d1e4ef87528cb3 0x14723a9c1f503c5))) (q (q (w 0xa843ea4a5788ce 0x26864d082c894b3 0x1b1252dc40b0655 0x15a42ad466f8cde) (w 0x25743bb455b82e6 0x170252fc2c714bb 0x1702530c043008a 0x1bd2531c03f0082)) (q (w 0x19ac36646f592e6 0x148c29288048cd7 0x22dc298880a92e7 0x262c1c7897392e6) (w 0x19ae335875494cb 0x22533c2410c25 0x14943fe4837906e 0x1ac535c85b14d3))))) (q (q (q (q (w 0x23b4292881294db 0x1d2e3ab874a94df 0x29c60fb81fb0421 0xb1a539c1b30421) (w 0x1dec3a44a758482 0x29de2a785ae8e93 0x1c0a53cc66f0589 0x1dcc37547038ee6)) (q (w 0x272e28389ca8dd7 0x192a48ec91d10c9 0x12b41954a7b8b8a 0x29f624d84950682) (w 0x126c24a83610695 0x12cc1a0849894ff 0x2a0e22484e89503 0x1cea542c5c50bdd))) (q (q (w 0xd1c1f14a878ee2 0x2a2e01e83de9513 0x137a546c5090655 0x11b41954a8f8a12) (w 0xee44cb84951523 0x2a561a083da9527 0x138a54bc0470011 0x60c11a4a998766)) (q (w 0x25be4b784989537 0x2a7625684b30655 0xcaa54fc2370531 0x141c5464aa188ce) (w 0x2a961ea84929547 0x2742525ca4b0c95 0x6d40ce49d18812 0x1eee3dd8008954f)))) (q (q (q (w 0x19c633887770c95 0xc7c0028a510da9 0x8e411f8a528dab 0x2aa613b863294a3) (w 0xa620bbc1770011 0x94416e4aab84a2 0x215c2938858955b 0x15662b48558955f)) (q (w 0x2ac642a852310b5 0x14fa559c3610691 0xc9428c4ab5935a 0xffc2a145178a2e) (w 0x2ade02283e28a33 0x12523acc72f0eb1 0x11c430d4ab98892 0x2af622384e31577))) (q (q (w 0x5d255fc38f07b5 0x84448e42498492 0x2a64274491d842e 0x2b0612886209533) (w 0x1a22561c5810ab5 0x256429f4ac58ef6 0x2b264fd8786958f 0x13c4565c64d09a2)) (q (w 0xddc36a4acd8a3e 0x1141cd4acf86de 0xc32568c4e309be 0xb043094ad385ea) (w 0x19c438c4ad58b5e 0x123c23b467189a2 0x17142d44ad78922 0x2b6e1b2802295b3))))))) (q (q (q (q (q (q (w 0x24c4562cac50e35 0x1b5256ec0ef09aa 0x63a56fc437085e 0x63e2bd85750b1e) (w 0x12fe26184bf0655 0x2b861ba80e309a9 0x2b8e136827705a9 0x4b2572c9490a85)) (q (w 0xee42724ae781c2 0x1ac10883df0086 0x110c1cc4ae98722 0x8c0424aeb8656) (w 0x2bbe1a3849a95db 0x852578c4f109a9 0x1145454a7394e6 0x134c4dd853e9517))) (q (q (w 0x199436386f095e7 0x1cb257ac00506fe 0x87c2f647598eb2 0x1c9434d81750b1e) (w 0x994179831f0dba 0x1ddc322864b08ba 0x94430e4af78ea2 0x2bee130830c95f3)) (q (w 0xc1c3254afd85de 0x2bf43234aff8a82 0xfe42f54afd85de 0x6c41884b018b1a) (w 0x1d44364821f0bda 0x5d422e89c89607 0x206c4298b030a7e 0xfe41fa872710ba)))) (q (q (q (w 0x2c0e0a387fc9393 0x29a43bb89c90c89 0x2724177864a9393 0x1ddc3938a690a82) (w 0x29a616f82d89393 0x17aa572cae50259 0x12c0244b0587de 0x2c260ee8aac960f)) (q (w 0x2c2e0cb85970b09 0x1f72586c4f1158d 0x191c27c82df0242 0x28d43884b0f8c8a) (w 0x2c462438a358c9a 0x1932589c94d1261 0x140c5634b158f0e 0x1de43bd8786962f))) (q (q (w 0x191458dc64d1633 0x1b7e36f831e963b 0x167258fc7770c8d 0x18f432785df02fa) (w 0x12bc30f8495051a 0x217c43483250c56 0x18f4327859c9643 0x2c8e129899f02fe)) (q (w 0x10ac06780d300f5 0x2a2c01e82b70ca2 0x80c2ce82d90c7a 0x177c0be81fd0402) (w 0x24591824f0c9e 0x186c30f84950b66 0x33e192862b095e 0x193215bc9b30c95))))) (q (q (q (q (w 0x2c963ab85b38f16 0xf7c39383e50a81 0x1ce639c8574964f 0x207459080cf10d1) (w 0x193c21540cf90be 0x2074328800900ce 0xd341ed83e3064a 0x1d5659287549643)) (q (w 0x2c844344b298bd6 0x25544e440cf819e 0x51c27881e50c9a 0x170c42f87fd0bbe) (w 0x17ba4aac865064a 0x1c9c3a8877715fe 0x2bfe32687830f0a 0x170c43283ef09e2))) (q (q (w 0x14f2590c64f0a52 0x1934278878312a6 0x2cae1f7852912a7 0x2c84596c65110b5) (w 0x1c4639787109643 0x192a588c0b71621 0x263a58cc64d1632 0x2c844344b2f83ba)) (q (w 0x33e42c80cf10aa 0x1934165866f0f1d 0x2cc652e864a9643 0x2144599c2ed058e) (w 0x37c11b800901fa 0x187c40e89b70fba 0x13a426f84eb08e2 0xd2a067c5c3019e)))) (q (q (q (w 0x24924dbc493124a 0x1dec58a4b35903a 0x11458d8b0e966f 0x2abc59a83990076) (w 0x188c19285c310b2 0x16c430d847108ea 0x2c3c1ca8008961f 0x207430d846f136e)) (q (w 0x1aea067c0cf0b62 0xa143c785b18da6 0xf941ed46bb8c9a 0x2ce60a98ac6961f) (w 0x255259dc2b10c79 0x5742a549558c9e 0x1cbc3bf864a967b 0x1d6429e477f8e5a))) (q (q (w 0xb440ef4b3f8bd6 0x2d0e16a88509683 0x17042c189250691 0x186c3158868924b) (w 0x124a067c0cf0aae 0x2043cd4b458696 0x1540398135042e 0x1e6c033800880e7)) (q (w 0x1e14393853d07fe 0x2d1e40e864d0f06 0x1d445a4cb0115ed 0x19345a387830f0a) (w 0x219442e881b10a6 0x14f25a3c3df10c2 0x1e1439387511692 0x206c429864d0f06)))))) (q (q (q (q (q (w 0xfbc430886510ba 0x21945a3cb4710aa 0x2d2e1a683da9693 0x5142a08949025d) (w 0x1ff43cd80ef07fe 0xf7c02a800900ce 0x2d36428851f103a 0x170c278851f1691)) (q (w 0x174c1dd83b5073e 0x2d2642f80cf0656 0x77e01f8b2f03bd 0x21a25a7c52b0ff9) (w 0x2d2442d8b518ca2 0x2d060218b409693 0xed45a484df10b1 0x217c067832b077a))) (q (q (w 0x65c59782529693 0x624319859b0b0a 0x186c31085c104da 0xed42eb8b490aae) (w 0x217c40e80cf0656 0x21942e18b46819f 0xb9c59882c4968f 0x2d2658185409663)) (q (w 0x2d0e16f82e71685 0xe7c1dd84f1168d 0x2d0c58c4b538a3e 0x13c40fc85c10c32) (w 0x170c42f8b530bbe 0x2d0e42d851f019e 0x2d0c5a9c64f10d1 0x21a428f89549687)))) (q (q (q (w 0x2d0c42f83b50656 0x1cc1e8495590b6 0x1d4437c85430bde 0x1c343c287710e4e) (w 0xfbc29084830e12 0x18544f785c080e7 0xed41de84e5103a 0x216442f84470656)) (q (w 0x4b230ac0cf12aa 0x1a443fe8709816e 0x193429b878f0da6 0x37c290884f168e) (w 0xcdc03983bd09ca 0xed41cf8b4b10aa 0x21841dd83c110ca 0x10b442d844910ae))) (q (q (w 0x111c19585d30b86 0x217c067895510b2 0x1ef424e86151676 0x155439c858b0946) (w 0xc7c36e87250e6a 0x10b403984a1093e 0x206c30185a110a6 0x21541f7833710ba)) (q (w 0xeec1cf83c11696 0x174c432885b076a 0x215c42f84470656 0x33c4aa88590892) (w 0x194443485c310c2 0x18561a5849880e7 0x1daa039c07310d1 0x6ec14b46918e4a))))) (q (q (q (q (w 0x18f4145899e92ab 0xcac2eb81888517 0x161259dc4690c5a 0x2d1e2cd8b43832e) (w 0x2d56316824d0c39 0xffc09a80850f35 0x1dec394853d0a7e 0x147c27886450ef2)) (q (w 0x27be4f784e48ef3 0x6dc0d9877910b2 0xeec1e085850b82 0xcac2cd83b5077a) (w 0x207431184691676 0x155c06785c310be 0x2cbc14541b780e6 0x162c2c185850916))) (q (q (w 0x170442a83ef167e 0x112c1da83bb139a 0x170c42f881d0656 0x1cc2ab81b70c3a) (w 0x1a44372428b819e 0x99400a833f0c52 0x120c24283ef07f2 0x1ddc385853d0c8a)) (q (w 0x1c6c3c2877b0e4e 0xdb426886710e32 0x177c42b81f90b82 0xa2c1928453088a) (w 0x214c265851f09e2 0x170c301885f10ba 0x155c2b880cf085a 0x1392145c86500e6)))) (q (q (q (w 0xef42eb85c11682 0x155c223832b076a 0x6dc145861d10b2 0x33c43280730aae) (w 0x6de596881d10be 0x2bfa145c6d9063d 0xeec4e6885507de 0x170c195844b076a)) (q (w 0x13c428f84cb00e6 0x1f722ebc0cf10be 0x150408481350246 0x1b6c18f83f5075e) (w 0x99431487690e9e 0x1bcc39387770c8a 0x134433887190f0a 0x80c25085c106da))) (q (q (w 0x177c42b81f90402 0x114c222846b08ce 0x147c27885d7064a 0x170c301885d10a6) (w 0x21940398557085a 0x2cb442f80cf036e 0xef44f785c08213 0x2164223832b076a)) (q (w 0x217c40e8109036f 0x4260398557019e 0x5f40fc859f1249 0x175e1a48582875f) (w 0x1a462c1896b0b11 0x1b0236cc58b0bd5 0x1b9616486c1966e 0x21443fe82e701de)))))))) (q (q (q (q (q (q (q (w 0x14a42e081c303ba 0xcac42a8009076a 0x217c40e8445068e 0xb5a379c557019e) (w 0x112c067470b84ee 0x155c34886f30996 0x1de6084807310be 0x1de419283af0bbd)) (q (w 0x155c34886f3103a 0x6dc084807310be 0x155c067885f103a 0x77c1ef410980e6) (w 0x155c00483930b82 0xd240cd8588836f 0x175c2cb8189049a 0x17d40db41df8aae))) (q (q (w 0x18740ef85d5103a 0x174c195844508d2 0x217c40e81090baa 0x1ce0398557019e) (w 0x254a067c2e70589 0x147c01f83df07ca 0x207400483850b7a 0x6de39385408213)) (q (w 0x24c4343878509e2 0x1544a787fc83bf 0xebe1f2853b07be 0x101c2fac1550f35) (w 0x150451081dd169a 0x1e0c3c28727075e 0xe1428f84f10c9a 0x42424e84950142)))) (q (q (q (w 0x219403983850b7a 0xebe4ac853c8213 0x12744328b2b10a9 0x217c1958109168a) (w 0x207454580088213 0x14cc558864c8d0f 0x14f4396872f0f1a 0x2ac45a283ef093a)) (q (w 0x13ac1dc868710aa 0x216454c838909be 0x217c19585330212 0x27ca084cb2d10ca) (w 0x1e6c3c281550e4e 0x19341f284070f06 0x215c29083851696 0x2b3c05884888d0f))) (q (q (w 0x15542bd818d15be 0xc7c36e87250e6a 0x247c250849f06ee 0x1c3439d86fb0a7a) (w 0x1e143b887570e4e 0x14843c187890f16 0x1bce32683ef066e 0x206c429868710aa)) (q (w 0xcac1cf85a110ba 0x213c430886510be 0x1c3627888570a42 0x1c9c4f9813d0ff9) (w 0xfbc32687830f0a 0xee43ee8b4b10aa 0xe2426f84eb0a1e 0xcac290870d10b2))))) (q (q (q (q (w 0x2cb442b886510be 0x2a3a386c1090c06 0x3c2bd472d8712 0x1cd43508555031e) (w 0x127c18f86dd0e4a 0x1bec29e83d10942 0x1dc43ab87270e76 0x1e0c3c4878b0f0a)) (q (w 0x148442e881b10a6 0x16720c7c3ef066e 0x63c32647798372 0x1684301868710aa) (w 0x9ec4308865073e 0x1a1e27888570a42 0x63c42b85210c99 0x13ac1dc8b4b10aa))) (q (q (w 0x1a1c42c838909be 0xcac1cf85a10c06 0x2194084885710be 0x426386827b10c2) (w 0x63e316824d0c3d 0x213a084c1091659 0x217440d88530de6 0x1bce2a685748d0f)) (q (w 0xc7a386c0ef09a9 0xe2426f46dd8dba 0x2496295864c8f1b 0x18ca4a9c54d0c35) (w 0x25ae30d862104da 0x164a084c10910d1 0x6a62ba857b0352 0x2b1a084c64f0211)))) (q (q (q (w 0x27ce24e89ef9606 0x1502084c10910d1 0x2a3e02e83cf13ee 0x6da4fcc9f90a85) (w 0x1afc27881410f0a 0x3bc32882cb10b6 0xf943fe87bd0a56 0x214459183df017a)) (q (w 0x16f40ee803f0386 0x12545a289b70012 0x8dc42f881d095e 0x1afe397871c836f) (w 0x1e0c3c287271691 0xf94278871d8c9a 0x216c2658aaf1696 0x247c1b786869563))) (q (q (w 0x9445588855066e 0x16f40e180cf10a2 0x8dc03985a10c06 0x1b1442d84f110ca) (w 0x1d5c37d878f0da6 0x218442b864d0f16 0x33e2658aaf0c9e 0xfd42ba85e315ed)) (q (w 0x2b1c2a084a108f6 0x1cec3c187850e4e 0x2c0c32687890ee2 0x1c6c067836d09a2) (w 0x13c432687870ef6 0x214c42d864f10ca 0x132c557885d1036 0x6dc328886110ae)))))) (q (q (q (q (q (w 0x187c30d854d00e6 0x13a2067c1090c56 0x10c27441b781fa 0x12bc4db80090b7a) (w 0xb4459088508d0f 0x16f427481c301be 0x2c9437d42d1846e 0xe3c42a8337123e)) (q (w 0x18ac30f82d106da 0x219434388570a42 0x2164328864f10b6 0x2184039881d019e) (w 0x24bc38c40cf8212 0xb4605b82848213 0x2d1223bc09908ed 0x33c4344687895a))) (q (q (w 0x16dc0238398819f 0x1b0416346c58b72 0x1c6e5a788588e33 0x13c449289570a81) (w 0x1e0e06f84d28e77 0x1e163268ac909a5 0x247a3c3c3370799 0x207454b4789866e)) (q (w 0x27c42ab85b7103b 0x124a067c073019e 0x1740974925868e 0x1bec19683d0925f) (w 0x1e2c05087570932 0x156237dc64d129e 0x5c412b455982e6 0x66e0b6819a84af)))) (q (q (q (w 0x18c20d0c16d0341 0x5cc2ae46318ade 0x9560b882548abb 0x7820f1c16f03c5) (w 0x5b40cf41e182de 0x94e0b88252833f 0x18ca139c56f04e5 0x15ac2ce46338ade)) (q (w 0x167e2b5859e8b3b 0x17622efc56d0bbd 0x15b42ed45d98ada 0x5c60b8899e8bb7) (w 0x2aa23a9c16f0ea5 0x59c0e5475788e2 0xe0618a83808397 0xdf21bfc31506fd))) (q (q (w 0x158c2c8437d862a 0x164e2b185928b23 0x91a314c5670c51 0x5a4122424782d2) (w 0x110618b8440848b 0x10fa21ec3170879 0x59c0e4443f862e 0x6460b281908393)) (q (w 0xcf219fc313067d 0x5ac2a9433d8626 0x15460b585508aa7 0x26722aac16b0aa9) (w 0x14ac498478b8a4a 0x255e28f8af09263 0x264a4c3c525130d 0x212c347499382d2))))) (q (q (q (q (w 0x267618a8af48d1f 0x28e234ec7fb0d39 0xc54567499f82e6 0x28e628f8b0c936f) (w 0x2b9254bc31715bd 0x147c5794aa98a4a 0x20be0bc882e955f 0x1239dc5250e75)) (q (w 0x199400246638cc6 0x196e32d80048ccb 0x1232ec65d0009 0x1a4c0ba40058cbe) (w 0x1a4e34a81748cbf 0x5d234ac69702e9 0x1a6c0ba46978d32 0x1a6636b831e82eb))) (q (q (w 0xd7218fc6db063d 0x1e3c326435d8dd2 0x1a0e3bd86828c9b 0x1a121aec77106b9) (w 0x1b4c33e46858e5e 0x1a6e3b987328cfb 0x1a7a369c7730dc1 0x1dcc351469f8ee6)) (q (w 0x1b5e3ba86ec8d47 0x1a4a32dc7750cb5 0x1dd434c46938eea 0x19763b7865c8d33) (w 0xa2a34ac76f0d29 0x1d3c002428b8ede 0x1a5e3a78696800b 0x198a18fc74f063d)))) (q (q (q (w 0x1c9436e46638e4a 0x1aa636386a88db7 0x1992359c6c70d65 0x5b400446658d8e) (w 0x5ee0bd800882db 0x220b9c1730011 0x5bc004416382c6 0x5e60bc800882df)) (q (w 0x22363c8270011 0x20f400446dd8ff6 0x1ba642480088dc3 0x22376c8450011) (w 0x213400447258fb6 0x1cce42080088e5f 0x622004c7990011 0xc642a94007800e))) (q (q (w 0x154618c85508313 0x6222a9c3190aa9 0x15842a841898ac2 0x154e2b085528aa3) (w 0x1d5a2aac5690ab9 0x14bc384455d8ade 0x1d3e2958adc8e13 0x2c423abc043133d)) (q (w 0xcb41ed476f8a5e 0x122409583d28ee3 0x27ec4eb89b109ae 0x1dce58a89cf0b66) (w 0x17aa3bac3750f0d 0xa340b8477b8b8a 0x1e1e52e864682e3 0xc323c7c007131d))))))) (q (q (q (q (q (q (w 0xd5c4b1479985ca 0x1fee4a886c88fb7 0x17ba3aac7550bdd 0xe0c5a548278cd6) (w 0x21062338aba907b 0x211630e84690c41 0xf4c424ca03025d 0x267e020839c909b)) (q (w 0x16ca52ec3e107b6 0x218c4328ad90e96 0x2d405786649563 0xbcc3334abb8262) (w 0x192c4e284d49593 0x271617684f901ca 0x2b3e19c832f0da9 0x2b76173866b061d))) (q (q (w 0xc3a4a9c42d12a5 0x9d404e4adf856e 0xf40b64275823e 0x209e413830e95cb) (w 0x2bc649486c9061d 0x17c03083ed152d 0x2bd610b830e95e7 0x187a57fc6650e0d)) (q (w 0x21241e74b0d885a 0x258a424c05d07e6 0x171458c4b11838a 0x2c8e43188651633) (w 0x1d524b4c23712d1 0xcc1be47558b8a 0xb9c07d8850964b 0x2146569830d0fba)))) (q (q (q (w 0x121406f842d09c5 0x252c336812c9657 0x2cde21d89b6965b 0xc3259dcb1b0c91) (w 0x26cc5694b3f8da2 0x17141ba86709683 0x2d3e3fd830c969b 0x177a5abc6090c91)) (q (w 0x2d6e2e08b5983f2 0xf542ad8b5d8b6e 0x12621eac493124a 0x2ac2424b5f8142) (w 0x2d8e11b898096c3 0x26de19c832f136d 0x28823a1c6db0e85 0x3e45104b658082))) (q (q (w 0x2da612b829296cf 0x137c27180451441 0x28825b6c44316d7 0x173c4b14b6f8722) (w 0x1b9c19f45d18ba2 0x37c27246e78cca 0xe3c5ae4b7186da 0x2dce216849496bb)) (q (w 0x2dd607184f909a5 0xeba565c3751595 0x54c18643af87de 0x2de62e2864496ef) (w 0x124a5bdc3ef1691 0x247c268832d085a 0x2dfe227849296fb 0x2e061a285950b05))))) (q (q (q (q (w 0x1c725c1c3450b05 0x2e025c2c86507de 0x155c4b54b878aae 0x2e2e2ab85b69713) (w 0x12625c6c3450931 0xe8c1e64b8f817a 0x343324b91874e 0x2e4e1e883cd005a)) (q (w 0x120c243808f0881 0x11045c98706972b 0x2e5e2418487011e 0x13925ccc3eb065e) (w 0xc7a5cdc0f9072a 0x10b438280cf069e 0x214c42e8483172a 0x111c067431f90ce))) (q (q (w 0x2882382c85f0656 0x25421e4b95872a 0x16da5cec60f0c1a 0x13925cfc5d30712) (w 0xb41c04ba196ce 0x2daa5d1c3d1079a 0xcb424c4b6b8892 0xeb41d185a8974b)) (q (w 0x2ea63338744974f 0x1472382c3890e09 0x124a5d5ca8301f2 0x269c29f4bad868a) (w 0x33a5d7c649134f 0x2ec642f8b890646 0x2e562e18b950b6d 0xe5419083231755)))) (q (q (q (w 0x2bfa5d5c449019e 0x18343078b9d012a 0x2ed607c8a829767 0x1cc0fc83210bbd) (w 0x2ede2ab8b8b0b82 0x2ee62c483630b09 0x1b125ddc2770c65 0x2ef62ab8b8b0766)) (q (w 0xb7416c826904a9 0x1ade35b812c977f 0xb725e0c2370509 0x3dc16c4bc3931e) (w 0xc425e3c1dd178b 0xb9c5084bc98d92 0x2f3619b84829797 0x2dfa5e7c94110c1))) (q (q (w 0x27a25e8c323068a 0x2845b94bd384a2 0xe6e1cd84e497ab 0xa4a5ebc44d15a1) (w 0x27c06e4bd984a2 0x143c286832a813f 0x17041de8b5897b7 0x1a940e54b598b6e)) (q (w 0x25642a046958d2a 0x2e8c37586b08d4b 0x128419b83a317bb 0x2f7e22d83ef0f12) (w 0x13fc3a1c7430b21 0x150c0d7835b09f6 0x26ac2f585ef0a82 0x2f862d9894b146e)))))) (q (q (q (q (q (w 0x15025f1c48b09c1 0x1dfe28182ed0efe 0x16125f2c64f10c9 0x99c12b4be78336) (w 0x12225f4c299052e 0x16da5f5c439015e 0x12bc1954bed8ba6 0x11ec3064bef8972)) (q (w 0x1a6c37585511746 0x127c250863f0d62 0x26ac2e789450a82 0x252c5f087611362) (w 0x51c1f789cf0b66 0x2fc62cc85828d37 0xe2448f832b065a 0x2eca5f9c5b706da))) (q (q (w 0x13ec31f8bf30a9a 0x170c02f80610a82 0x1bec3b089b11356 0x273c2d9894b17c2) (w 0x2e0a37dc3ef0ae2 0x2db437d4b838b32 0x206c429885d10be 0x21a442c87fd10ce)) (q (w 0xc3a37dc85710b6 0x2e840ba8a150436 0x28c052805f0cc6 0x4b409782a50546) (w 0x1b444bd80df10a2 0xe243de873109ca 0x12745f784bd128a 0x51c34d88570df6)))) (q (q (q (w 0x217c327886507de 0x219c40d885310ba 0x21642d087fd10b6 0x14f234dc8690ae2) (w 0xcaa37dc4fb093e 0x199a262c4c50982 0x17bc36f858f0436 0x21745808afd0bd6)) (q (w 0x2e543dec81b10a6 0x51c2a084fb09fe 0x16cc51b8b1513be 0x1934368894b1356) (w 0x21a4327886507de 0x156c42c87fd10b6 0x248234dc69b10c2 0x1a92428c46d0772))) (q (q (w 0x21941f784eb028e 0x1ff434d885b16a6 0x248622684de8d37 0x214c42e814717c1) (w 0xb9c1864a158ae2 0x1d0e0d7874295fb 0x2db62f585ef06b6 0x21941f785c51429)) (q (w 0xc3a50ac8690c9e 0x28544314b9585ce 0x189c11e860e942b 0x217435486670392) (w 0x18943224ba19036 0x163c5d086df09f6 0x16ac2f585ef03ce 0x17141bc83711602))))) (q (q (q (q (w 0x21744328ab107de 0x1ddc3a8854f10a6 0x1d244e7876112a2 0x21843278863162a) (w 0x216c4338869142a 0xb5234dc69b0ffa 0x179c3254a1584aa 0x18433286f09563)) (q (w 0x2fac1e88ba300be 0x1a8c0e44ba1866e 0x1d843064bb38cbe 0x162c2c14be1939e) (w 0x21a4328869a97e7 0x21a43278b848d37 0x216c34d8b8589e2 0x2fd600d80da8d37))) (q (q (w 0x135a56ecadd0be1 0x194434d4bf786da 0x10cc59b469b90d2 0x2ad61738ab4966f) (w 0x28d651a84351799 0x1c162cc8705176d 0x2df64fa89b916f9 0xc76314831d0b21)) (q (w 0x2f361de83b509bd 0xb5a5fcc3b90655 0xfbc3bd4bfb84a2 0x1c4427d8b9697fb) (w 0xcdc4a583af0dfa 0x93c30f4bff87de 0x2e643a14c018c5a 0xebc37d85ef09fe)))) (q (q (q (w 0xfbc2e28bfd17fe 0x1bf44a887510e4e 0x21923a1c94b0e22 0x216a5bdc64f16f6) (w 0x2dec4344b85970a 0x2dee4a8872710b6 0x2e661968337179d 0x1c144308bdf17fd)) (q (w 0x21742f08bfd10c6 0x216c301881b10a6 0x252c37e89510ea2 0x2dec2758b6b10ae) (w 0x1a6c5c2885910d2 0x1c164348be50b16 0xc7c37784a10515 0x21742d08b991746))) (q (q (w 0x1ef218fc60310a6 0x17143a18b6d0a6e 0x21741f7831f10c6 0x1b24301881b10a6) (w 0x1bf44a887770ea2 0x13fc27d894b0e22 0x13ac5b5885710b6 0x1a6c5c2885916f6)) (q (w 0xc7e4348be50e0a 0x2e0a34dc44b0c35 0x194418f47058aae 0xdb43b8431f90d2) (w 0x1d0e21a8acd0906 0x2d745ac83251241 0x1ef609287fc8ee3 0x1c4429e83e50e85))))))))) (q (q (q (q (q (q (q (q (w 0x1d0e4a8894b0e4e 0x259a5b5c3470b05 0xe0c4904b6d88ca 0x27ce4f9885a96f7) (w 0x1ab611186930d59 0x28825c2c06707c5 0x2cd41f14b9980ce 0x2dfc3278a3f1732)) (q (w 0xdfa5e7c4cb068e 0x12225efc6b10dd6 0x1ef61ed832d0f7a 0x2f96238846912cd) (w 0xf7a5b0c4a316c1 0xc945bd4bff9732 0x2d965b283e096f7 0x1b62601c347139a))) (q (q (w 0x1cac2e28b6b146e 0x2f3c2a088630aaa 0x216442d8c0307ca 0x16dc40e85b88db3) (w 0x2bdc2e185c510c6 0x1c9c2a083f907ea 0x21842ad8a3912a2 0x214c42e8b030db2)) (q (w 0x216c18f88551036 0x2164327886513e6 0x15041fa8bde8db3 0xdb426987bd0062) (w 0x27ec250849f0e4e 0x1d0c4a88acd13ae 0x214c42e89cf162a 0x1cae21a831f10aa)))) (q (q (q (w 0x188c3a1c29b0c79 0x21942d0872a8f7b 0x2c0c4e4472b8c9e 0x2c8c2e2895105e6) (w 0x2194395881d90c6 0xf9438e472b8c9e 0x216436c88570e56 0x1a9236cc86710b6)) (q (w 0x2ffc3cd472b87ca 0x2544393854107fe 0x1dc24e4c31f10aa 0x2c0c4e44771871e) (w 0x219418f8855071e 0x207443249c98c9e 0x2c0c39589c8903b 0x216c32786d9103a))) (q (q (w 0x1cae5ed84e48db3 0x12142418015067d 0x207601f83de867f 0x2db24e4c3930b82) (w 0xf945a449f388da 0x2c0e1c28bec95ef 0xf6a5a4c42d0935 0x1a643714b6596ca)) (q (w 0x1b6636c886896db 0x2f3e10d821f0ccd 0x264a5f6c0b70261 0xdb41ef4bff84b2) (w 0x10b45668b99180b 0x2d965b28341019e 0xf7a067c341019d 0x27bc42d4c07966a))))) (q (q (q (q (w 0x1d143b6831c93df 0x17bc0d781ed0cce 0x18a218ec2650bd6 0x2a423b5c6db0ed6) (w 0x2eac5104c098766 0x1daa5d5c44912ce 0x191418e826507ea 0x2bde57b8c02863b)) (q (w 0xc7259acb35176d 0x2c8c4a887510eee 0x217459a88630b8a 0x2194301881b10a6) (w 0x215c24f84a10ae2 0xc7c42a895915ee 0x99422e876a863b 0x2cd607e8b0895ef))) (q (q (w 0x301a5dbc39307bd 0xf941ff879b1732 0x300e315861a8f37 0x2bdc3224c07888a) (w 0x33c2494af78c96 0x217c4ba8b64819f 0x11143cd85410bea 0x215c5d58859019e)) (q (w 0x1b6442d831f10aa 0x33e4f7849d10ca 0xdb41c78acd10b1 0x15d4196847b07b6) (w 0x1b6c2f187350aa6 0x21741f283f515ee 0x127c25085a110a6 0x273c3bb8a870e3a)))) (q (q (q (w 0x2184432860312a2 0x2564067831f10aa 0x216c36c89ef063a 0x163c0f68696819f) (w 0x18a42f585ef0ed2 0x2bdc22e826507ea 0x1d443bb8b010c8a 0x218c2e289511646)) (q (w 0x217418e8861019e 0x180c42d881b10a6 0x33e4f788650db2 0x296a18ec3851269) (w 0x102c54a447b880a 0x33e5a980ce8817 0xf822f1c9390e61 0x17d61a389cd133e))) (q (q (w 0x2972322c0b71261 0xecc55046978682 0x2d9c5b784e48db3 0x140c3ee831f10aa) (w 0x13ac42d84f110b2 0x119422740cf819e 0x160c1b58690863f 0x1cd61a18bf08e3b)) (q (w 0xcaa3b4c1b30335 0x10d4242479b8776 0x206e21a84828fbb 0xb5a067cb51019d) (w 0x26f41644855931e 0x21761a0891a90b7 0x1e2242fc2370525 0x70c2d5486186da)))))) (q (q (q (q (q (w 0x24d62ab869090c7 0x24e631981830bbd 0x25662de85f70421 0x16f24cfc4f11569) (w 0x13ac32449bd83b6 0xeac22f825e93df 0x43408581ab03de 0x127419689f883df)) (q (w 0x97e29184950936 0x5ba22fc1d905b9 0x26bc5ca49f98086 0x155c2e049af89e2) (w 0x2a56176864a94b7 0x2e52550c215109d 0x19ac54242b7856e 0x2ad603583de8cd7))) (q (q (w 0x2c8e17c82f7000d 0x2d4e07380eb0cc9 0xbbc18682610c91 0xb9c4d08b9496cb) (w 0x3a407686629343 0x144c288832a96cf 0xb84151830c96df 0xe161c289369757)) (q (w 0x2fc616c826905b9 0x1da2605c64f10fd 0x15345f94769840e 0x11bc232861a97e7) (w 0x3036116821088df 0x842607c1d905b1 0x155c23745f98bf2 0x3046113821088df)))) (q (q (q (w 0x842609c06b07c5 0x67c10a4c158bfe 0xb44ce4c1794e6 0x306e3018ac29833) (w 0x852546c46d1519 0x84a3a9c2130ea6 0x6542c24c1d845a 0x135c4fe8482983f)) (q (w 0x16e41da839893fb 0x6f456d4c218b82 0x67a56dc07d0102 0x155c5ad4c238372) (w 0x18b430e4b5b9716 0x254c56c4c25849e 0x309e0ca820c92a7 0x30a6071852b025d))) (q (q (w 0x20da615c3430655 0x12442748c2d807a 0x25cc1ec89611316 0x30c65368836985f) (w 0xa8447984bd0f95 0x30d61c888369867 0xf8a61bc98b12e6 0x25cc4b08347185a)) (q (w 0x192c11b8a5e985b 0xf542e18a5f8c3e 0x85c10743d58b7a 0x15ec5428a6b0316) (w 0x1df45138927146e 0x156453d88410eee 0x200417683d514de 0xcb41eb80fd0086))))) (q (q (q (q (w 0x124c3eb8a23106e 0x11c45ed80df185a 0x137c27484eb08da 0xcac221881507ca) (w 0x28ac4b089731316 0x104c4c58973186a 0xf564b98407081a 0xf544b9806707bd)) (q (w 0x262c4b98c35106e 0x214401e84e087ab 0x20dc1c883db07c6 0x262c4b98a2b185b) (w 0xf7a61cc9610926 0x13a44c54a6d94da 0x17fc1088a6a9877 0x10c01e83b90856))) (q (q (w 0xd041ea8c3b1516 0x20dc4b089731872 0x262c4b98837141a 0x30ee4b9898b186a) (w 0x714313862512c5 0x29043ae85ab0c1a 0x30fe61883de987b 0x2664195838714d9)) (q (w 0x15c45158341106e 0x25844c58c3b0886 0x30d41ed499992e6 0x11ec4b9898b14db) (w 0x110c4b98a2b1332 0x26664b0898b1876 0x1832620c6230c79 0x1b443ae893d0f7a)))) (q (q (q (w 0x884542875b0ea2 0xcac5f7836902aa 0x262441b475b87fe 0x1d6c1dc898b12e6) (w 0xf543ca880b1456 0x112440b8443085a 0x29b440a89611316 0x2664537881912e6)) (q (w 0x25844c58449144e 0x62c34e475b9876 0x1d444938c3d0af6 0xe7c1108a8514d6) (w 0x1ce4195858f0b1a 0x17143ad832d0682 0x289c4cc881507fe 0x10b42248443102e))) (q (q (w 0x25845158a6f1876 0x200c3fc898b12e6 0xf543ca880b101a 0xcac1dd89c887ab) (w 0x25845158341106e 0x1a7653289730b6e 0xeec51e840b0655 0x17040fc869d157e)) (q (w 0x1124221855b0b6e 0x262c4b989611456 0x2144249475b94ca 0x297a3aec967157e) (w 0x20042ad85c305da 0x10c07e85c10b7a 0xee4195883717ca 0x299427480df09d6))))))) (q (q (q (q (q (q (w 0x1d741a08bdb0fae 0x262c4b9896712c2 0x2a2c41b475d9456 0x1d6c274875d127b) (w 0x262c4b983d514ca 0x30c41f143d58ae2 0x20da3aec9730eb7 0x30dc3ad4989941a)) (q (w 0xf544088961068e 0x30b449243d592e6 0x2584515898b068e 0xee449e499992e6) (w 0x24f61c18a9909be 0x2cca52fc98b12e6 0x3f42de888d0b86 0x1fac11b88370086))) (q (q (w 0x13ac286861f01be 0x29944b38be51506 0xd0452f832b1316 0x28ac4b089731872) (w 0x2622536c3d50a4a 0xcac53685591082 0x26644c58a2b14be 0x25844b98c390682)) (q (w 0x297e23684e29313 0x29b631e84711419 0xf7c47783e50ef5 0x249c3a88c2f0c9e) (w 0xcb4536858b0aea 0x288c4c48a2714de 0x30e441b83911332 0xf54292898b12e6)))) (q (q (q (w 0x249e4b084af092a 0x1fac53d813b1681 0x23bc275850d05ce 0x262c4b9864f141a) (w 0x249c14d83d50a4a 0x22344798a6f106e 0x262c41b8391036e 0x249e1ea852512e6)) (q (w 0x17042748043106d 0x156c4c5892714ca 0xcaa493c9991312 0x30e41a08927127a) (w 0x25cc4c58a2b12c2 0x2ba43648af4924f 0x163c2c68a6b187a 0x25cc2e282ed0e72))) (q (q (w 0x10b441a88e71146 0x262c493844911e2 0xe7c1ea852512c2 0x22343f581391446) (w 0x289c27280fd01f2 0x156c41b869d14de 0x1d7419683471446 0x101420388ef0f52)) (q (w 0xcac224897307ca 0x262c4b089270886 0x30fc1ea85251456 0xd043ad43d592e6) (w 0x25844b983d50d3b 0xf564c58973186a 0xf5426c8c3f12e5 0xcaa39cc98b124e))))) (q (q (q (q (w 0x136439c83b90d3a 0x262c493844307aa 0xf56515896112e6 0xd8454c8a5f0655) (w 0xc0234ec49b092a 0x263a39cc1fb04d2 0x1d6e16c82d703ae 0x13a4272846717f1)) (q (w 0x9b4129475d86be 0xa5241bc6210c36 0x290c1f049278562 0x25864b783e0927b) (w 0x18824b7c5cd0c8d 0x9b431049738892 0x18824c4c4490c36 0x262e224898904a6))) (q (q (w 0x2e524ccc1d7177d 0xffc335c2210cd6 0x289e0cc82969447 0x852515c49109d1) (w 0x305a521c16f02da 0xf841ef8347008e 0x16240dc819a94bf 0x30cc43a419b8b06)) (q (w 0x29ae1de85de94cb 0x15ea536c3470b11 0x1d741ef4a6f865a 0xd14195475d87c6) (w 0x2cce1a3819a95d3 0xa525a0c42d0c25 0x6740bf81b504ae 0x170c2de419d97d2)))) (q (q (q (w 0xc4c5b6833c97cb 0x2fe61dc842a96db 0xa0a308c75f0c21 0x2dac47b4c2d8482) (w 0x2bba617c5690ad6 0x25861a38a8912c2 0x122e232848b12e1 0x177a2cec59d0c79)) (q (w 0x12745d24c318402 0xc844cb86969867 0x113423384e48d2f 0xf946024c35836e) (w 0x30e64c78292986f 0xb1261dc4670899 0x2a7a61ec23905d2 0x153c3074a9f8316))) (q (q (w 0x16e41da85c0987f 0x282e50580ce9887 0x17c2622c33707a1 0x2dc2424c4787e6) (w 0x312e17a87ea9893 0x225c40a80e10fe5 0x17562ea85b8989b 0xb62627c3ef079d)) (q (w 0x30c662185b91862 0x29e61738a790c99 0x31460e486630d4d 0x1c0b7816d0419) (w 0x844572820c98a7 0x31560eb816e95cb 0x73462bcae505b1 0x20ba62cc80f18a6)))))) (q (q (q (q (q (w 0x1c36e482f83f6 0x21141394c5b901e 0x67c10642738c3a 0x317e5dc834898bb) (w 0x1612630c5570b11 0x9bc16a4c638aae 0x6ec0da820c98cb 0x31a6196858898cf)) (q (w 0xb62635c4670895 0x3192636c1cd14e2 0xffc4604c6584ce 0xdd41e64c6f87e2) (w 0x13c428187e898e3 0x31d62a7887a98e7 0x308263bc0411505 0x7642e04c2183b2))) (q (q (w 0x2c363118b0c98f3 0x31ee19083230a35 0x204a51dcc731475 0x2fc24a4c7d8b8a) (w 0x834032816c98ff 0x1b72640cc550422 0x10741954c8380ca 0x60c62c4c85882e)) (q (w 0x316610081fd02fa 0x1392643c1d10ba9 0x2e6c3eb4c8981f2 0x13ac27885031012) (w 0x16e402385b69917 0x109c1908428991b 0x10a61f78540884f 0x78e109803f03c5)))) (q (q (q (w 0xdd44a586fd079d 0x1541084c8f8a52 0x324e02280fe9923 0x16aa64ac7610c25) (w 0x135264bcb150e92 0x107c1954c9986ea 0x326e07d84e2883f 0x2ca264ec34b16fd)) (q (w 0xf544cf4b298b8a 0x13c4404499f8a66 0xdac1b08940993f 0x328e0cb82529943) (w 0x32962c281950ff9 0x1ff2653c59b0b09 0x32ae2e08ca983b6 0x32b62ab86dd0726))) (q (q (w 0x80c10081210fad 0x27162e185df138a 0x1b72657c59f17cd 0xe5436e4cb1808e) (w 0x25ac65ac44b1967 0x155c4078323068a 0x31641288be6996f 0x17542cf89c51002)) (q (w 0x211442085b918b6 0x155c4078c430656 0x177c2cb8ca4938b 0x18bc23a89c502fa) (w 0x1141a484450c36 0x32cc40483990a52 0x16e46218cb70656 0x155c407836d1962))))) (q (q (q (q (w 0x155c6558cad100a 0xa5c12944758dba 0x298c10887fc8c5f 0x1b740ea85b903fa) (w 0x2cc440049c58aae 0x310c64581c3165e 0x32342ef880b0b86 0x8dc4e2864f0ca2)) (q (w 0x11d623a86dd0aae 0x310c19583451969 0x2114310880f0b82 0x1b74654855708ea) (w 0x174c2ca832a88eb 0x167c1908b5a938b 0x1874422862d138a 0x2e2c0cd8c5b049a))) (q (q (w 0x203c02381db03aa 0x25042ab85890372 0x94a0eac6dd08ea 0x1ff40c1819918b2) (w 0xc8c319861d0ffb 0x25042c481b90b3e 0x310c2ef818308ea 0x2cbe2ab81d50b72)) (q (w 0x166419587fd1089 0x250440785df165e 0x310c2dc84750b12 0x25042f9855703aa) (w 0x155c0ea85b908ea 0x11d6022810483ab 0xf7a2f9c38f07bd 0xbfa3fec41100d2)))) (q (q (q (w 0x16ca17ec2fd0306 0x167a17fc54f12ca 0x5b461c496586d2 0x1f1425188b2965f) (w 0x124c1b18b449663 0x322e01f820c98b3 0x266a52fc06b14bd 0x322c109499b83b6)) (q (w 0x32960ea88169917 0x32a60df81b90425 0x305654580431829 0x32ae190839d1245) (w 0x32b627584e31475 0x202a658c3650041 0x26364c6879502aa 0x32ce43f83ef10dd))) (q (q (w 0x2a3265ac09701b9 0x15ac3bc44b38966 0x2a360348b988ef3 0x3122386c52b0e19) (w 0x149c3ee4b998a5e 0x31260e88c108fbb 0x2b823abc5690ead 0x14a43ba4ae18a52)) (q (w 0x2dd62958b748eeb 0x1bea497c531125d 0x14ac4c246fb8a42 0x2fae2978bea930b) (w 0x252a5f6c52f17d9 0x15b44e24cb78a4a 0x25ae517896a938b 0x2f7a3b5c5670ed5)))))))) (q (q (q (q (q (q (q (w 0x14a451a4bdf862a 0x31460b38c50946b 0x212241ec3211079 0x15942e848498a62) (w 0x26be28f89ae8ba3 0x2aea4fec52713f9 0x14c43b94abb8a5e 0x2e862988ba08ee7)) (q (w 0x206a290c52116c1 0x148c62745278a4e 0x10a629184289037 0x2b2a1d7c523075d) (w 0x19dc0314acb8a52 0x18cc30e4b618cba 0x13ac2714c4f908a 0x32ee1a489409973))) (q (q (w 0x1d7265ec54f0aed 0x15fc6114cbf871e 0xbf617e82789847 0x1b12660c3b10731) (w 0x277c53d4cc38ada 0x32ac1a64cc58e52 0x3326021898e998f 0xf7c196836d13f9)) (q (w 0x332e0218ae493fb 0x33362c28bb90b3d 0xf82667c6190ab5 0x2ea42c84cd180d2) (w 0x1ea41f988b69753 0x335603586dc99a7 0x177a66bc24d0aa9 0x1cba66cc5b91886)))) (q (q (q (w 0x162266dc905000e 0xe4c4bc4c5f98be 0x155430c84e899bb 0x235c3ee88c899bf) (w 0xdd42d74ce191e2 0x33960ec8c5699c7 0x1ba2eec3b50bb9 0x2f414a4ce7807a)) (q (w 0x33ae128827299d3 0x2a72676c4350c19 0x1c0b94cef8a26 0x92c3c74cf18ad2) (w 0x33d6003816c99e7 0x238a318c4690c61 0x2eca67bc7f509f2 0x33ee0198cf983d2))) (q (q (w 0x33f616c80450201 0x10a267fc4490c35 0x2943324cc5998a 0x340e07d84e49a03) (w 0xb72682c2f514f5 0xe540db4d079516 0x342e53585bc9a13 0x1d1e53d87471509)) (q (w 0xb7416c82f919e5 0xbdc12582d29a1b 0xae606282b89a1f 0x1b72688cbcf0dbd) (w 0xd845484d13807a 0x29c2548c4950936 0x343a68ac2dd007a 0x345416a4d0f81ee))))) (q (q (q (q (w 0x33640fe85b89a2b 0x34660df8ccc9a2f 0x2f6268dc1990525 0x10b465c4d1d82da) (w 0x134c58686489973 0x254435f8777161b 0xcdc4024d1f9296 0x2e5e19b8b969a43)) (q (w 0xa120eac1d51025 0x319c6784d238482 0xabc6784c6598ca 0x70461c4d258556) (w 0x2be2693c1970b0a 0x11c541470b8e16 0x13641ed4d298086 0x13642494d2b8926))) (q (q (w 0x34be32883d49a5b 0x34c647d80070e65 0x34ce45d80071055 0x235a69ac0e10fd1) (w 0x34d269bc8b706ea 0xdd43a74d3581de 0x5e40cf8c8a9a73 0x2dc05387c69a77)) (q (w 0x34f600389c68f8f 0x39607280ef0fad 0x34fe294852b1009 0x1f1c3df80a910e1) (w 0x21c63a485ac8f8f 0x1b8269ec8e91a79 0x16b247bc8f7000e 0x112434e4d4186da)))) (q (q (q (w 0xd8c1b5891a8d3b 0xd7c1b3891a86d7 0x263c1c88c589a87 0x210448d861f0afa) (w 0xdac1958c0908e2 0x11242718a991506 0x2136298884c86d7 0x7742e08ccf05b9)) (q (w 0x2be262cc1b701fa 0xc32667cceb0c6e 0x345a6a2c2a1027e 0x72a2fbc5b90bee) (w 0x345e16282c7005e 0x5d21e0c3c10bbd 0x351e2b381a704c2 0x352615982ab017d))) (q (q (w 0x1db2670c71119c1 0x96c12386290d66 0x1ace128861e848f 0x135261ccc8b1871) (w 0x7f4040485b90b6 0x13ac08f4d4b8406 0x168c2db88ce9a9b 0x168e1b6854d0b86)) (q (w 0xfbc459883d16b9 0x201a6a7c8d107ca 0x13ec36d4d51828e 0x2b261778ac89aa7) (w 0x22240ec85f718ad 0x315a6aac2df05ce 0x16e466c85f70402 0x356642b8d5783b2)))))) (q (q (q (q (q (w 0x35026adc1c30b59 0x1a410883df0386 0x35765e7876c9a83 0x2b8a6afcd510621) (w 0xf543264d618086 0x358e36888d50ca2 0x2e526b2cd591111 0x358c6b28d679aa2)) (q (w 0x235432786511192 0x1a926b2c54d119e 0x2ac64a887771562 0xd4c53c823d0ba1) (w 0x168c2dc891f0386 0x1534416889f0b86 0xf542d989b11192 0x235432788d10ca2))) (q (q (w 0x2c042b98bdc8b47 0x1dc445985a30bd6 0x28dc465889f11a6 0x23441ea85b31362) (w 0x232446788c71a9e 0x15c446a864f0ca2 0x96468b45738a9a 0x154c39b86a9179e)) (q (w 0x353c4ad85730c06 0x13c427f84fb118e 0x232c326866f1562 0x86c1ea8571105a) (w 0xc346ab8889043e 0x19444648d511ac6 0x23446b288571aaa 0x153446788d50c9e)))) (q (q (q (w 0x2e5429c8a7a8ae7 0x2a143bb86c905ce 0x8a433045a38ea2 0x309442b8d41044a) (w 0x22cc3d285a31112 0x2a141f283ef07fe 0x25442d987510e96 0x194446483d50a9a)) (q (w 0x235432788d10b8a 0x353e2b9854f11a6 0x13fc27d82610ed5 0x171453d8647061a) (w 0x13fc27d86de9aab 0xfd422e876a9ad3 0x35a43528b1d158e 0x2c046aa82ef179e))) (q (q (w 0x254436487510eee 0xf946a04d558b8a 0x35743144d419166 0x35446aa4d5d84c2) (w 0x227c2b9854f1a9e 0x23241ea882d1196 0x235432788d10ca2 0x353e0e18cd88ae7)) (q (w 0x17026aac65111a9 0x13fc6a94d6b872a 0x359c1ea87fa9aa7 0x23523fdcd551192) (w 0x2f1c4d44d678c9e 0xc3c16f82f50fce 0x1b0468b4bc79aa2 0x2f3c6a8830d04b2))))) (q (q (q (q (w 0xf5446488d10436 0x20b446586510c9e 0x2354360c2e70d52 0x154439b8d651ac6) (w 0x66461c45518ae6 0x22246b38d589873 0x1546467854d0aa2 0x25426acc60316d1)) (q (w 0x23546b2c65107aa 0x35942d188c89adb 0x168e2a888d50ca2 0xfe4594835b12b5) (w 0xc341308bcf1ad2 0x1ddc6a88a7b0c8e 0x19446b283d51192 0x171441688cb113e))) (q (q (w 0x23442d188d51adf 0x22241738d630aa2 0x35bc18745a39ace 0x193c46488d11aa2) (w 0x322c6934d718ca2 0x2352693c199199a 0x35ce2a88d631ae2 0x17b41fc81b11751)) (q (w 0x20b44658d5f150a 0x35042a04d758b8a 0x340c4634d418852 0xdb46a084eb09e2) (w 0x1e9462b81c30b5a 0x35d410b822110ae 0x35442e285b30e96 0x232446887270ea2)))) (q (q (q (w 0x19443278d6507aa 0x268c0cc8d189a83 0x350446a4d199a4e 0xbbc17982f50fce) (w 0x358c2d18d7305be 0x6422a8c5510ae6 0x75c68a40138026 0x168e0e18c3c8ae7)) (q (w 0x1b6c15384a5158d 0x1a4c0ba86bd1aa6 0xfd40d882ef05e6 0x17bc6af830f06b2) (w 0x254451b86c90bda 0x20b4465889f0b66 0x19444648d5107aa 0x2c7422e8ac68d27))) (q (q (w 0xfe40ba8d530db6 0xa7c14e82f307ea 0x35446af8d71150a 0xf5446486c90ea2) (w 0x232c44f86511aca 0xcaa3f3c5c5105a 0x1a42f94d15888e 0xfbc1ff88b30f4a)) (q (w 0x75c0b945f387ca 0x350602a83e09a4f 0x35544678bc71191 0x1fec4448d6d0d92) (w 0x2f1e0338bb68ff7 0x23542e287e70d25 0x345446946938ff6 0x22cc5ce838512ce))))))) (q (q (q (q (q (q (w 0xd4c2f58ba30c7e 0x17cc1a7895b06b6 0x231c36f86f10e0e 0x13c427f84fb0d82) (w 0x26c4368875f09d6 0x193458a8ab1146e 0x232c44f82e70b66 0x8843d28551119a)) (q (w 0x19444648d5107aa 0x17ce467869310ae 0x76410880651351 0x215c10b85f31112) (w 0x233c34982210f4a 0x1b061d385ea8be7 0x8422f9c5f311a9 0xb9c67d47a583b6))) (q (q (w 0x35bc56c85ab05de 0x35942d986c90e96 0x232c32883d50b8a 0x1a4c10f8551105a) (w 0x28c22a8c8d50be6 0x1944ed45f380ca 0x1f9e3a585aa8d27 0x8423fdc4f10a81)) (q (w 0xe5462c482d80d6 0x66414d885e90af 0x23261c8816c90bf 0x15462a88d6711a1) (w 0x329a466c0eb0cad 0x171464b49db832a 0x14940a38b4e9463 0x2e761a985749563)))) (q (q (q (w 0x316631088450895 0x2c3264bc3f10d49 0x20f2586c9df13f6 0x62c105483d8806) (w 0x1fee1ff87fa994f 0x83a67dc0b30cad 0xd5c36a420f8386 0x9c2318087001a)) (q (w 0x14fc2a086490756 0x434085812f025a 0x1a1433689ab0eee 0x140c16386c312ba) (w 0x9e29282ed01c2 0x3442043c52503bd 0x62c106410b87ea 0x77e34f865e821b))) (q (q (w 0xeae4918bf907bd 0x164a231c94d125d 0x164e2bb857b06aa 0x197c34fc0e71199) (w 0x25360568cfa919b 0x201a5fcc5530aed 0x3bc5864cfb8f8e 0x9cc14a4d1189e2)) (q (w 0x3bc4ea8d109a2b 0x35461ba870c9a23 0x355634c87150951 0x357e0fa81fd0b79) (w 0x2ffa20cc419083d 0x107e16482c50122 0xe0419883eb0799 0x283a6b1c6f10dbe))))) (q (q (q (q (w 0x8f468b4d658386 0x35b63548bcf1acf 0x25744988b63058d 0x3bc18786c91252) (w 0x35c62a786129adf 0x2d0a6b9c4eb0d49 0x1d242d74b438382 0x164a6bac54f162a)) (q (w 0x9bc14947458e8a 0xcc42ba426984d2 0x35e60c98b689aef 0x2f126bdc4f111c9) (w 0xfc44624bc583ae 0x19fc07a4d7d8a82 0xc5c24440f58cba 0x8741884d7f8626))) (q (q (w 0x1ac5394d81853e 0x361627886489b07 0x197a6c3c2f50fc9 0x18407a4d89853a) (w 0x35f43da4d8b80be 0x35f428187f69afb 0x1e8c1f787b09b1b 0x166c2c34d8f98de)) (q (w 0x364e02e894e9b23 0x84259dc4f11675 0x365e0e68d95844a 0x3d26ccca591105) (w 0x2ac3dc40f59062 0x84a055c4790f8e 0x5ba6cdc2290326 0x11f42694d9d800e)))) (q (q (q (w 0x1c080447d8d7e 0x8bc118878e9b3f 0x252c23e8b2c845f 0xe542de4231958e) (w 0x10a43ac8b0488fb 0x368e27887a69b43 0x4026d2c2f50fe5 0x38c4704da7807a)) (q (w 0x367416e4da98fe6 0xfc439d4dab8f1e 0x140427e86de9b5b 0x1406077823089fb) (w 0x2da26d7c2370e31 0xdd43d74b69832e 0x231c05b88729b63 0x36ce07486d4918f))) (q (q (w 0x1a944fd83a109a9 0x2126dac4ef162a 0x2b246b44db787ca 0x36ee136878e9b73) (w 0x46a6dec0ef10d5 0x11d41e14dbf80a2 0x143404c811a88eb 0x239427885009b83)) (q (w 0x2fd61568bf49b87 0x1daa33cc6790175 0x3dc4e34dc586b2 0x3726025807c9b8f) (w 0x47a6e5c5df0b79 0x90438c447588ea 0x197433f80f09b9b 0x2cdc26940f18126)))))) (q (q (q (q (q (w 0xcdc2bd467f89aa 0xbe417b8c5a966f 0x22fc2e288c09b9f 0x374e00386ec9ba3) (w 0x375612084350c25 0x210c47e88ad12c5 0x375e02a808092c7 0x46a6ecc4f111bd)) (q (w 0x139a0ffc2fb03fe 0x376e1b684e789d6 0x2b826eec4310da9 0xdec26b4ddf89e6) (w 0x7d46ce4de181da 0xdd407188489bc7 0x37963c78c589093 0x2f026f3c13d15cd))) (q (q (w 0x28e44394bc1816e 0x37ae0a987d29bd3 0x37b60a381530f71 0x1eda6f7c0071065) (w 0x1f5a6f8c141027a 0x52e6f887b90296 0x226a6e9c8ff1ba5 0x37ce4728df181de)) (q (w 0x2e2a6f7c8db1bdd 0x1f926faca5b03f2 0x140c3f94df78a06 0x35f62788d7c9bf3) (w 0x2caa6fdcdd10c95 0x2a44e78b2d13ae 0x37f6545872e9657 0x50456384eb1655)))) (q (q (q (w 0xfbc4ad4b2b8946 0x35f66be88e49bff 0x1322700c3b30091 0x3e42704e03864a) (w 0x2e161c98b849c0b 0x25945e888c91399 0x30bc5b5871d0d22 0x1a466668571068e)) (q (w 0x160a464c17f16d1 0x28f42de49658ad6 0x381e1a3849896d3 0x125424d83610991) (w 0x382613682568993 0x2c72705c3ff1509 0x1c9c6c64e0d8b8a 0x5bc2e04d8d92a2))) (q (q (w 0x38461c88b2e9c1f 0x384e3c983ff0fe5 0x222270aca7b11c1 0x352a444c7c10946) (w 0x17662ed85d90776 0xdaa101c2030781 0x5946a3436b8ad6 0x1a4e11286928783)) (q (w 0x3112055c27b0155 0x14a46384c458a5a 0x351e2928de698e3 0x1c2a6f0c52b1bc1) (w 0x147c3fd470b8496 0x2ea62b18ba88ff7 0x33e25d9c1671765 0x228407a4cf982ce))))) (q (q (q (q (w 0x4e609c884881eb 0x9a292c5250d6d 0x5a45284027827a 0x21260be8d3a8d6f) (w 0x3442231c53108c5 0x155c30d4a518a3e 0x30560358c149a23 0x2cea64cc5291931)) (q (w 0x14a433f451f8a3e 0x148e2918d628a53 0xf3a296c52d172d 0x10461a467f87e2) (w 0x119c192839a9677 0x36721cdca47089a 0x17144764b9783f2 0x348669088109a77))) (q (q (w 0x324e2718c9309bd 0x227a6b1c3f31889 0x80466c4d7f9afe 0x385e0cc8ccc9bcf) (w 0x2db270cc06b19b9 0x1faa00bc577002e 0xcb45af4137826e 0x2db60e182c896bf)) (q (w 0x35e2102c20507bd 0x6e43484d7982fe 0xb1a348cb6b14da 0xcaa70dc2ed01c2) (w 0x21044b54bad975a 0x83270ec4491926 0x2a7c2bd41e383c6 0x1264216832d0c26)))) (q (q (q (w 0x51428c4a9f892a 0x38860e68d9c9c3f 0x2da61c98b69176d 0x842711ca8d07c1) (w 0x25244c24e25808e 0x64c64549498ff6 0x8445728c769c4f 0x1943d24c779a52)) (q (w 0x38a60b78cd88f4b 0x38ae0bc817b0601 0x38b62ac870b189d 0x28f2717c2511612) (w 0x8442de83df03fa 0x38c60ed839300d6 0x1742719c2df05a5 0x27aa71ac83f1156))) (q (q (w 0x33ac5974e37817a 0xb9c44c4e3982e6 0x19c66e4e3b861a 0x38fe29986549c7b) (w 0x1f5a720c2910429 0x11645ef4e4381ee 0x322a5efc4d509a6 0x3142644e45842e)) (q (w 0x19ec21f80bb08a6 0x23c33280050e0e 0x25ec4988985001a 0x14fc5578731085a) (w 0x35aa05dc0ef0a66 0x85c572443f83b6 0x14ce71b87ba8993 0xae233dc1570231)))))))))) (q (q (q (q (q (w 0x14cc597817702f6 0x53c0a387d68573 0x2abe0a386dc8a67 0x20426b5c1471009) (w 0x7403e4e37828e 0x39260a388149c8f 0x284398897b1265 0x22c442580bb0a7e)) (q (w 0x2ee40c88e51136 0xcac4dc8387164d 0x10b4222834109a6 0x1492499c4950932) (w 0x24cc050874f186e 0x9448280bb093a 0x239444d881901de 0x24ce1c789788177))) (q (q (w 0x2ac438c80a112d1 0x8c446a4b27965a 0x392e0a388188463 0x113c19184650c29) (w 0x5ac309461594fe 0x11c40e4e4d82d2 0x393e0328c0c903b 0x394653185f70421)) (q (w 0x2f0a6b8c4351ae1 0x7647164bc383b2 0x16ea716c25105ba 0xe4c03583df0bf2) (w 0x2b2c40945bb83b6 0x8ac71345f9900a 0x39460ed8e509c4f 0x5cc0bd898f189d)))) (q (q (q (w 0x2c3e1b68b0e9ca7 0x395611581930419 0x25e41ef844308f5 0x1e7c02e867e9caf) (w 0x85c5e58801110e 0x11c1c88c0d0422 0x38e272cc36d0082 0x11ec1ed4e2f9c5e)) (q (w 0x397614d8ab09cb7 0x397e022803d12f1 0x2562730c4eb09bd 0x2566022803d0086) (w 0x398e4098c991009 0x399629980f7155d 0x338a733c413178d 0x210428a4e698a9e))) (q (q (w 0x39b60a3880e9cd7 0x29426eec4391bb9 0x38ca737c9bf05ce 0x85c1138a1119e6) (w 0x75c71389051466 0x38cc6d688c49c67 0x51c0eb8e4f0f6a 0x10d45fb4e7191ca)) (q (w 0xbfa5fbc8d512f2 0x122c0c5849b065a 0x1d845fb8a9f17d2 0x273c05086bf150e) (w 0x244c2a78b131296 0x243448285bb00d6 0x3bc48c855b0e5e 0x39a4489448b9136))))) (q (q (q (w 0x8b472787a50386 0x19b43a4892f0f6a 0x122c462894b162a 0x2394738889b01de) (w 0x1cbc40c8147121a 0x122e48c8e3f10d2 0x38cc6868e4f1b19 0x16ee713890503ae)) (q (w 0x395c1f28d7309c1 0x2a7e1c8806b07be 0x164c19d869f0e7d 0x6ac645818b05fe) (w 0x2f2c5588b27042e 0x226c54f88c505ce 0x153c4e78a870b76 0x2464245843f1226))) (w 0x22c442585e10ab6 0x20640a3890d120a 0x122e71f88690e5e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(3,1026919682631073931),(4,9664806928),(9,1324114368224616471),(11,487301631484064890391735115939970007236679),(19,247617326743437667335059791901),(57,1094505017351143598),(67,29319808793396580555415574),(79,534854176828936409132123234440),(85,83568722632727),(93,1520417430642029329636053024983567423834303704150021947424),(103,1425502),(114,85768014356507),(120,1683603422718953213516427619811334),(122,539769060099315557196938428422),(132,2842945),(133,18777373921608059924081185396179214370),(134,96768768688167),(155,8264843959342521901081),(156,34156102417216046910119953),(165,85772108308513),(177,1130531),(182,1368202),(183,1400970),(184,102266997989527),(185,1859722),(186,14905419600110310195234),(187,1384586),(188,1417354),(189,1482890),(196,194621209362531),(199,1121529911972389045),(200,1324114368224616454),(205,1040455772025569454),(206,8929260061856581927062),(207,126456052383911),(208,126456052433063),(212,891425031278863905493223014470),(219,986403780672577675),(228,1342104577746755594),(229,1342130966025822218),(234,133606165790750),(239,10884029392041627942946),(240,1053937981860438154),(241,8633913992795529773222),(247,212523165492200682788326650029407069528578917757329434),(255,544750745893543643508466991252),(257,16108069005),(258,7674777890848593273003),(263,792729752825872427),(279,8892357563211104788625),(280,5030567449362347935818385671315482),(290,11289668611578937106450),(291,4317051569788667977746),(292,2312442300355490579888528234397714),(297,102266796671155),(298,133053122248883),(299,133053390684339),(303,532377691032703401500782886926),(308,103916131229862),(313,1117026313418776754),(314,544757696257672149703024877708),(323,1292563883072208918),(325,14647165200672710262850),(347,3984911084076289884192),(348,136353871749258),(360,11437373169657520209951),(382,73751338014049648795418772),(383,4243233078744483151910),(389,175925820325936),(398,1058459725644046478),(399,133055538471123),(414,12027664488512367419398),(415,6937391252185562137352696987500616),(430,127243279833567804797796360),(437,1094502817254269082),(446,12175256455500821782538),(447,12175328513094859710474),(448,12175328519691929477130),(450,1058459725644292241),(461,73148646149317541103878282),(469,72543814313632103021019278),(471,508960090381549647),(480,1819518574713471015),(490,1835103),(517,1085485721589465289),(524,1085492868750647441),(527,52174511276858908223245567086349860904),(531,1080987069898670224),(532,12987016787981905813536),(542,12470404365078758055954),(543,1058470171944280203),(544,12470512453668838203410),(559,1058448728716075162),(561,355801964828901393),(567,1094503917571219669),(570,39216688545572550453213186462837874828),(571,73752592536779443454320793),(573,1085492868750647503),(574,1062978719373934731),(581,74962330076167214199480414),(601,8412728729038447386839),(607,1026944424662892697),(610,1121521666105114777),(612,96218677207089),(627,986403780672307293),(638,123314123386407213708361757),(640,240188780772735502077399400479),(651,123160135155868),(652,106389641527148872540094481),(655,63778184716348),(656,12618009843415447429145),(657,4549806655356813774617112663118893514687528970),(658,29319845686869884500394006),(659,12618090910408166268998),(660,57491443542417847953778846112267059206),(662,3813882065134531181969828853543102339344777250),(665,10469777441),(680,1753174),(681,194621209395299),(682,16242262243),(684,15705358563),(685,16242229475),(686,136355885326525),(697,842270998598623371),(712,1621353597059530792),(718,616567892894588971334980010152),(719,1117024664621220008),(721,1414224295198384181),(728,3547447),(729,3473502),(744,279807395206457740615961870370),(746,1085496717980573866),(747,8560329705974331457736),(748,8855504637145870639246),(749,131957302050988),(750,130307833028780),(751,131957301805228),(753,194067560792096),(761,842269899086766219),(762,70730683825120790760251596),(763,129207784317098),(764,8634004018602950934558),(776,1878064824006098994),(778,8929260079450915717270),(788,1675403390463148084),(791,6863017556719449718934),(792,134706416476340),(793,136355885252788),(802,86441553801713007995387935),(806,3539038),(811,14351864145614343323654),(812,1860046026913366058),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(816,963869287847886934),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,3449143),(821,4169446089802912104465),(822,3514655),(823,3547451),(824,32644465531862044113453116),(828,118477903405421912725274630),(829,56825306493165181198278796),(830,3547417),(831,100948885029553636389298190),(833,3416349),(834,3514653),(835,69521536631065378811396296),(839,74955503988154381854113816),(840,74962330121229603585056975),(841,96218878451851),(842,262473513392650549699564290058),(843,8634058129426230091926),(844,14499591248083033849922),(845,9003105606939157643476),(846,8966144560948835467414),(847,117570471193471488694116358),(849,3186987),(850,436900847076114464),(852,3350827),(854,277328793864097631546246447120),(855,3186995),(856,14315123807345938333762),(857,1099011913835569335),(858,2629943),(859,2028404386284037923462673126735878),(860,1292563332980850710),(861,423369154989801494),(863,3514715),(864,13577312604388730839117),(866,8707921672962785788108),(867,1130563),(872,3547457),(873,3187015),(874,2028448957264014187361744988487686),(875,3219787),(876,1026942225236975816),(877,14942313105852063088706),(878,1130526),(879,15052993570294320398402),(880,15436169318),(882,423371354281426970),(883,2068998919981883390543564107759622),(884,16241475698),(885,3187019),(886,16107257968),(889,1612413468148555846),(890,3023183),(893,1585320400987529296),(894,3514703),(897,3187027),(898,9187573052624927908041),(900,10551929453568162258970),(901,8966135536155247419546),(902,12765561280205473407007),(904,3514711),(908,423371354281492506),(909,14631157855),(910,74962256293719262833090758),(912,2028478672963555933725056765018140),(914,10470113308),(917,8412701696994047139994),(918,1058469622188753101),(919,2031754),(921,15704604778),(922,1121523315976560841),(924,103915862761628),(925,436899197002973215),(926,3481959),(929,1121530463204868153),(930,123323641973908741550309414),(931,4169446096401391386672),(932,3416427),(933,3481963),(935,27808651491856696322809878),(937,8633913992245169733770),(938,508965588073840688),(939,1090000867430719627),(940,3023201),(941,103366643802266),(942,8412701699742960402574),(943,3416435),(944,3449203),(948,100067437764751),(949,35365286459720864111280180),(951,396364600662482975),(952,73148867582310617599099087),(953,27506272499040244306853919),(954,100949254004974105169363023),(956,1080992019110232231),(957,1657386792460812368),(959,32644576221327636767703069),(961,12765845008632473411666),(962,423388948615282714),(963,173180866887740),(964,100949475365906288218857546),(965,10551974489564368805902),(966,1058466873409683661),(967,1026919683100868776),(972,1441184320109936669),(973,1067478470241165512),(978,1058442681200550027),(989,10201677848),(990,1121523865060548665),(995,963870386016215063),(1005,16617155289764583561958767352223170594),(1006,12618090910408166268950),(1011,1914089222441812010),(1021,12987016787981838319633),(1022,1013423729169260689),(1037,12322934001327489499150),(1038,114363102224523),(1040,12214943798),(1042,12483379258),(1043,4169450593402606714912),(1045,13825556558),(1046,932341891634380939),(1047,6899915550115629490349),(1049,14630862938),(1051,1094498968359354550),(1054,8486515704233438339277),(1056,133605831188693),(1058,133605831123122),(1060,1035927981665935533),(1062,23879015370781403396653070),(1064,125359158403281),(1066,103366643630218),(1067,1058472370967634059),(1069,232760536037143348928926007322),(1070,8966104026902922125513),(1071,1040432130981044275),(1072,100952795824878851417890895),(1073,1630397080600928354),(1080,1878060425422651434),(1092,7896044216647773003834),(1123,8043744286519219970071),(1124,8929264565456276480169),(1126,16616688732437931716369072554770653190),(1147,1035926881885814886),(1165,1094495120471548102),(1166,1080957378722119729),(1167,12322934001327489499206),(1168,8929215044004330766538),(1169,113813011112078),(1170,1040450275608510671),(1171,1121496924475826326),(1172,3383583),(1173,2629919),(1174,11843233051280771596310),(1175,10551893412126692425745),(1176,10551947470165694996502),(1177,8671005662968670707854),(1178,614091710584585833374241325254),(1179,932357836364963985),(1180,9150688574425945243852),(1181,157783677075488),(1182,70730204160228680669446282),(1183,8264979067335235330075),(1184,1094503917638443206),(1185,1026940026482163865),(1186,1585320401054597151),(1187,8486484160886587252763),(1188,279803768687194748272108511246),(1189,3506270),(1190,117570471175457090184601610),(1191,423355959239426062),(1192,3383390),(1193,109416789780668749611425866),(1194,824256049930616982),(1195,1558298803491651610),(1196,1085496714557874315),(1197,436900846807679008),(1198,3383611),(1199,1080943081916342302),(1200,8523422700980246069390),(1201,594245071879327059109264850984),(1202,127008962789574),(1203,1058466873409683663),(1204,100615380738099),(1205,1117026313418997970),(1206,1094495670428688586),(1207,1711431637256339501),(1208,8412692695292820635790),(1209,1094498968963571890),(1210,1026937277300465809),(1211,8412670174545636294795),(1212,1035945575932575886),(1213,3547423),(1214,1058448728514674830),(1215,1094478076094898346),(1216,101167352135703),(1217,108205613165563492789141574),(1218,10551947470165694996494),(1219,10551974509357457203214),(1220,1094498968963571893),(1221,8966135553749580988598),(1222,15033565217),(1223,1466506),(1224,1013423728900579470),(1225,282280554095039643588122443794),(1226,936862535705477259),(1227,118211527385238),(1228,8929066404873044705419),(1229,1062978716488294539),(1230,262466865186225991416331452422),(1231,3579078226248215167008),(1232,265738769112760346),(1233,1044962122311065775),(1234,28411970586423007132172302),(1235,14056855885013754511392),(1236,14362427478),(1237,3514721),(1238,194067829227552),(1239,3579078221850168655904),(1240,3481935),(1241,3121473),(1242,14631485535),(1243,2028466291749552967052931537059858),(1244,3383643),(1245,2892123),(1246,1062978718233125003),(1247,3416379),(1248,2580767),(1249,86322065391674),(1250,8892398125847945208020),(1251,15033516128),(1252,1058470171206344843),(1253,8412728729038447321295),(1254,1040449725382910154),(1255,3440734),(1256,1026944424327389391),(1257,14362984543),(1258,1414228693312036890),(1259,3449175),(1260,2810143),(1261,1121523315976298665),(1262,1040432131183337622),(1263,3416445),(1264,133606032556210),(1265,16309330098),(1266,7933050325029493072014),(1267,846779546229497995),(1268,103366643826827),(1269,12282151050),(1270,1062978718233223343),(1271,208922041286716),(1272,1094504467595583658),(1273,1058466323519676623),(1274,3383631),(1275,2892111),(1276,1400987),(1277,3416411),(1278,4219253764885110406635521900691482),(1279,968388282987126926),(1280,108203104070562660382826534),(1281,2744607),(1282,14832607381),(1283,14362722399),(1284,15369683039),(1285,1687726),(1286,990912328639307915),(1287,1040432130981970062),(1288,51681073430560),(1289,51680267993117),(1290,8929070911221921120426),(1291,128653330300989),(1292,16644784223),(1293,16644685919),(1294,16644751455),(1295,28411823012470417455759374),(1296,1425546),(1297,4169446099148760940561),(1298,1053905541636317214),(1299,1040432681274695830),(1300,8634085096041432768608),(1301,8080642289268698595479),(1302,8265123215508995563547),(1303,16309330130),(1304,508965588342390826),(1305,932347939015483531),(1306,4243215057748501389391),(1307,3481969),(1308,53332421574688),(1309,123159933321309),(1310,131957301846188),(1311,1080987070167130256),(1312,3383659),(1313,11745214602),(1314,6494024117452704669832),(1315,8634062630277010899082),(1316,3121515),(1317,3984978658963636174908),(1318,102816753819802),(1319,2213875032012842336282),(1320,1032536902406401416674587140127),(1321,2028404384168011861222355525255174),(1322,1612380482732572742),(1323,1008927826727501980),(1324,136349642858551),(1325,1094503917571096746),(1326,8634058125577939419334),(1327,7933036814229268979851),(1328,129207784136843),(1329,129207784038539),(1330,8265118744350733107257),(1331,13651108582383788974135),(1332,102815746965565),(1333,131957301944492),(1334,1040455773166624934),(1335,1612398074918617126),(1336,103915594293390),(1337,96218677321870),(1338,11585073225236054728730),(1339,13355960682153647882282),(1340,51681006338090),(1341,1711429987989159996),(1342,68917073721256414755258518),(1343,1035946125889749142),(1344,1013428127551529110),(1345,1094495120404332698),(1346,1657386792460615728),(1347,3449191),(1348,1040449725315760270),(1349,114363102093451),(1350,13892722831),(1351,1967626492089843368627883596832785),(1352,8412710711340798935190),(1353,8412710711340798976150),(1354,1711427238203187229),(1355,2028466291749516060052333485178886),(1356,120410617782426),(1357,1080963428250878096),(1358,1026944424662982860),(1360,819748601811025974),(1361,1026944424931451080),(1362,7969961829225159319755),(1363,126456253759655),(1364,29319698112917294823981078),(1365,1094477526070509718),(1366,1094477526070542490),(1367,9261817889),(1368,53330340937759),(1369,119311374598343),(1370,936862535503962251),(1371,932353984919879819),(1372,1094495120471548054),(1373,8296213655892576140887563882840074),(1374,1094498968963555482),(1375,1058466322915647686),(1376,1094498968359362743),(1377,133056142303399),(1378,2842911),(1379,436900847076180000),(1380,1842027227269890082),(1381,481935743771099215),(1382,53332421525578),(1383,16617114724944771795730637837180223498),(1384,8634067138824709456076),(1385,175925618802717),(1386,7505387856700126030729720984199195),(1387,73752592532275843088703636),(1388,1630365194696540234),(1389,62871485144761566481203340),(1390,4169432579004030124064),(1391,486439341317816352),(1392,104576031414278396255133725),(1393,134702725243050),(1394,96768768688283),(1395,86441664356061815668711446),(1396,8523422700980582056135),(1397,564565645462391544464620978314),(1398,515043509127709532471063355532),(1399,1040449725517127830),(1400,157783945510944),(1401,153824247044126197521193770264095659122703),(1402,175933739204640),(1403,7707597932361278720592461202784322),(1404,1099011914909311159),(1405,1441216206215749664),(1406,175925820325920),(1407,12507189738243388162054),(1408,13577312604388663763017),(1409,1085496717980852429),(1410,13577312604388730871887),(1411,61057026490673648194666635),(1412,8966176068551893532811),(1413,1085494518957400233),(1414,1032515441575013017177448480794),(1415,113812741693515),(1416,145657470096019569166547312004427082432546),(1417,3468397745861227175958),(1418,3407966),(1419,436900846807285789),(1420,508965588073939004),(1421,3121246),(1422,63778922938460),(1423,226507180834876),(1424,423370803921633306),(1425,8412566580756741333131),(1426,12175256455500821782571),(1428,508965588745044048),(1429,8080110805131523776537),(1430,423355959239458838),(1431,12349530250),(1432,7896134288640320413774),(1433,8523413693780991590574),(1434,8966176086144348250251),(1435,13208332681419566997542),(1436,436900847076179993),(1437,73148092724462484783751307),(1438,8302025743848535433361),(1439,238048294404128),(1440,1666447868322136114),(1441,1040455771153162409),(1442,8486475169637500305608),(1443,1121523315976364201),(1444,118210788769875),(1445,8486466158589753508040),(1446,279806791112572900514021892156),(1447,51681073496096),(1448,1843374),(1449,123615100291544634567647238),(1450,1121529913046130869),(1451,14020043460559512240179),(1452,1080993118353596618),(1453,8966198612941531087050),(1454,8855495625552529318092),(1455,118761684787223),(1456,193138594659002634868287946758),(1457,101167351095319),(1458,1711543786435682336),(1459,122407096840658888262115334),(1460,72544220078932086246981771),(1461,1044962122311327951),(1462,1414224295265525786),(1463,1026944424931295389),(1464,120960976511003),(1465,118761685434451),(1466,1558295504352436253),(1467,1441205211099496473),(1468,1711431637659377756),(1469,8929215044004330725581),(1470,68625776815219043325679982822327705674),(1471,8929206035155875692742),(1472,1085494518957662409),(1473,1121523315976626377),(1474,1058459725174284427),(1475,8966203116541158547657),(1476,74962366992199753001500882),(1477,1094504467595583690),(1478,1040450275608436886),(1479,972895730301067417),(1480,12322848430735546228806),(1481,67963555842068352477073370509482319890),(1482,175925820260384),(1483,1067478468093370536),(1484,12617969311018801094687),(1485,1058466873409249419),(1486,13208337187768711716937),(1487,1085496717980950733),(1488,31243321878943707634555287773012210295862385197087),(1489,6775141880085588885621298107613254),(1490,118761685434439),(1491,1630361895557636173),(1492,31738066224962816010682402),(1493,1441184319908610073),(1494,69823878770938177635631308),(1495,35062427860563494133268512),(1496,9150679564477508763822),(1497,30225285546889652440727562),(1498,8966104026352293486731),(1499,1058460275534053515),(1500,127008761258150),(1501,136355885252797),(1502,73450951463264434129682638),(1503,1089973926376063130),(1504,11437787517865735675935),(1505,1058448728514576522),(1506,846779546028187787),(1507,1058460275534078091),(1508,226503153811488),(1509,51681006321696),(1510,130306826453197),(1511,15089945614031377539106),(1512,8929264583050610270409),(1513,1094478076094898315),(1514,118761684885527),(1515,599233709292125307270466224332),(1516,1094477526137757862),(1517,1026942225773822109),(1518,3724368744495445259213762556098501381221564482),(1519,3858188189107816220557616640663655006301536266),(1520,522480785271013458),(1521,66499000730108219589451930),(1522,129206173646957),(1523,8560329705972183711912),(1524,1089973376687325334),(1525,12618090908207934595091),(1526,10551929453568162258958),(1527,1121521666105204940),(1528,102816485294234),(1529,127006881423459),(1530,65288746528717261354746001),(1532,108211921663782136115421222),(1533,1094478076094898330),(1534,13577312603838975057999),(1535,282280554205729115229634494482),(1536,1121529911972421813),(1537,1121529913046376658),(1538,114363101986891),(1539,1121529913046393045),(1540,1026942225639629000),(1541,136901412388918),(1542,1085463728873414798),(1543,1058449279075868826),(1544,1085463729074946190),(1545,932356186829086859),(1546,1085481321395085451),(1547,1035927981598785678),(1548,262466865186225991416331493382),(1549,124807925784691),(1550,1085463728604979342),(1551,1044962122311000233),(1552,71032730812578761746538634),(1553,128106460790951),(1554,1121529913046163637),(1555,1040428282691272873),(1556,10551947455322220896270),(1557,8523422699330979070151),(1558,11437499272096421175334),(1559,125908511481958),(1560,8855495625550381531290),(1561,118207567044679),(1562,73148092724470733335642251),(1563,113808983597131),(1564,1040432681274704047),(1565,133055739773139),(1566,1414162722278776874),(1567,13651113095330943262770),(1568,1121523865061097589),(1569,129207784546474),(1570,12322888959833724805134),(1571,13577312602188029493265),(1572,1085496714558021774),(1573,123155772080189),(1574,1080966175620202523),(1575,1117026313418735794),(1576,19949416044135956002979846),(1577,8412526042313250930856),(1578,12550791339),(1579,846779546095444138),(1580,1094498968896454834),(1581,98967590600734),(1582,8486322025807343861928),(1583,1040455773099507878),(1584,1094503917571063974),(1585,1094503917638443174),(1586,8375664084311025746090),(1587,101716571013289),(1588,127008760971335),(1589,121510666354899),(1590,842269349196808334),(1591,1080977166776803345),(1592,12322906976431257542726),(1593,119857237205085),(1594,8486321992267675230262),(1595,8966104026350548803723),(1596,1058470170803527855),(1597,121510666248348),(1598,128650444644382),(1599,972895731106365592),(1600,102816149790865),(1601,96216999387166),(1602,1026944424327389329),(1603,1085496717980590253),(1604,990912328102027403),(1605,96768768655499),(1606,129758144512139),(1607,481935193277063182),(1608,96768768688143),(1609,990912328639135900),(1610,1896078671618916402),(1611,3579091739247462580241),(1612,12765628834750780792858),(1613,990912328639144093),(1614,599232500292505206097327014088),(1615,119853277749278),(1616,1094503917571219657),(1617,8523233530552564129959),(1618,129208119345182),(1619,792729753094307879),(1620,128104850071694),(1621,8634058125027780444298),(1622,1008921775722152029),(1623,614090803558139179633424580776),(1624,109412682432649),(1625,8855364996965891448886),(1626,65288783476248604570755208),(1627,28723388447),(1628,120406858768467),(1629,73450914556265487358607560),(1630,13208386729564038815782),(1631,8670996655768945770638),(1632,981899631557959818),(1633,8671001163217602461900),(1634,34156102444244794721402912),(1635,579425459663930110100766834826),(1636,12013887643),(1637,96768768565387),(1638,9150666051479267508390),(1639,1094498966815842487),(1640,936862535235526801),(1641,8265069165717538734161),(1642,113811198697502),(1643,1053967119656853683),(1644,1080993118353195178),(1645,136351522848936),(1646,8671005660219421343883),(1647,8634098664021563957402),(1648,1062225701984066208323351543830),(1649,13355924648408021327914),(1650,1058449279075877039),(1651,113260100714639),(1652,968375087236792473),(1653,9150679559526753444023),(1654,13651113095330339184727),(1655,8412728729038313152669),(1656,124806650757288),(1657,8412557571359201657000),(1658,1026919682631073959),(1659,1089990967061004381),(1660,30225396254380090508771338),(1661,963870386016665623),(1662,8043694750228364476572),(1663,1099011914909573335),(1664,1012654900665982928595003260938),(1665,990912328102273181),(1666,1711429987989159965),(1667,7674777882602323132555),(1668,1058466323049701515),(1669,8855495622802609111210),(1670,68915671624569631903293594),(1671,6899906541816393212043),(1672,1099011915513651410),(1673,10403045406),(1674,9150679559526484951190),(1675,94911671576630870917136428),(1676,9150666051479267631279),(1677,1040432681274720431),(1678,1094477526137757834),(1679,73448811005867911578877978),(1680,1035941169831927838),(1681,11437499272096421175318),(1682,1121521114201645228),(1683,124807120543915),(1684,1094495120404078731),(1685,66801232180508277658476742),(1686,8154447287659701821638),(1687,2039903),(1688,1053941280395296874),(1689,927840490828922958),(1690,981870484633411611),(1691,8265123242997524987979),(1692,264946977058585753522872246294),(1693,1053965465691201632),(1694,1008905284121591904),(1695,13825204315),(1696,114363102445583),(1697,1094495120404390089),(1698,1441184869798633497),(1699,10551974491763392094230),(1700,136901614280855),(1701,8744693534779314937998),(1702,6936696433977169379421),(1703,1080993118353195051),(1704,104576031414278396255363103),(1705,14942313113000029519938),(1706,247614909629780805311978291224),(1707,1080993118353318063),(1708,6863017558368784269427),(1709,1630397080600928330),(1710,289712427748052568062283882530),(1711,129206173704365),(1712,1103484725190942859),(1713,100949475365900790123339790),(1714,1040432130981740587),(1715,777516413888008654013172457516),(1716,15052993577442286829634),(1717,113256207859745),(1718,556754126814246795083136765732381461413922),(1719,455617246170844980279215652895),(1720,111829881547431942942285874),(1722,4243233078744483184682),(1723,13208337187768711635017),(1724,8929061902373466005673),(1725,136354072371293),(1726,871584749101432057369765593120),(1727,1540348726613663766),(1728,1441182120080048145),(1729,932341341543014539),(1730,1711431636585504828),(1731,113260167282749),(1732,117269494108169190139822114),(1733,14955417426364607916704153666395979791),(1735,1080977169931051089),(1736,1121523314097201318),(1737,3468343687822224572433),(1738,788225053955334286),(1739,842269349196734606),(1740,136351656902713),(1741,824254950418817166),(1742,1026919682631098536),(1743,68916815309192502525001883),(1744,34156139369260889183739936),(1745,981863890114289680),(1746,131951865233469),(1747,119857237680271),(1748,8855419025868774957083),(1749,8412557569709464420506),(1750,3579078221298600763409),(1751,806196014372839450),(1752,8633724794875492786192),(1753,136128068440738034159215693611858126782470),(1754,3579091738697572548634),(1755,6493974569610130817105),(1756,247617327739620402908436430882),(1757,1103507265045233832),(1758,6863008500583537827867),(1759,66498483964537087903039633),(1760,66196547657538609962229900),(1761,614084149521809350137328435231),(1762,289712427452832603640900894772),(1763,1008909131405549664),(1764,62870046285209169762017416),(1765,8855495613456760275114),(1766,4243174508307478405146),(1767,851283145185796126),(1768,1080992567254687822),(1769,1080962878159519856),(1770,111829881506892948957519927),(1771,7674638256168252833807),(1772,1053962166686457949),(1773,986403777450582091),(1774,19109680895795185690677187267669344262),(1775,104576031436796394391986205),(1776,12765628834200420605963),(1777,1026919682966642856),(1778,601707776203323071159241900200),(1779,8855504637700055998634),(1780,8043600124601765904416),(1781,1080947480969617441),(1782,10201341985),(1783,981883686357368922),(1784,1116994968276426779),(1785,1117012566837813275),(1786,1094503917571096749),(1787,927827291655610446),(1788,1080949679992873053),(1789,114856808354500720858873916),(1790,136353402183835),(1791,4169401061505166336032),(1792,66800715464475091397607563),(1793,9150593986187239162008),(1794,8117553796212875042955),(1795,1040450275608486038),(1796,134706416271539),(1797,13577312603838504894481),(1798,522479686363365468),(1799,129207784521866),(1800,986402131472220343),(1801,8855139796093801996316),(1802,114856808282388700995469372),(1803,74962256293718160435437736),(1804,8671005660219421614219),(1805,1414162721943052317),(1806,74962366951660758412771484),(1807,106389641527148872540086289),(1808,8412557569709665771688),(1809,114363102445713),(1810,914327493124669579),(1811,1085468127255666827),(1812,1080993118353195146),(1813,12684853386),(1814,74962366969657562588635290),(1815,9150679561725776683162),(1816,1080993117078151307),(1818,579390094561829717740479741992),(1819,126450683093025),(1820,1117026310801514634),(1821,11807006180546168946720),(1822,8671005660219421368459),(1823,16644964449),(1824,6752314571529672384654),(1825,842258351797813276),(1826,96218408640561),(1827,62871558931738411075223692),(1828,131948912320545),(1829,16643792929),(1830,203417369329699),(1831,1085463728873414795),(1832,129207784300683),(1833,16644989066),(1834,1085468127255675049),(1836,55500157427013814801625120668008562720),(1837,8892357580805170086086),(1838,101711335620639),(1839,1035945575932190859),(1840,120410617757789),(1841,104580717400684026562592794),(1842,102814739865633),(1843,1085496716705276043),(1844,109412029908202684592807978),(1845,8966135556498762973388),(1846,15368724513),(1847,15385678985515638415391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456401,get4 s2456401 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456401 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20640a3806b0175 0x393c3da40bb8c06 0x216c4bd81c3125e 0x3bc64c83750e3e) (w 0x393c3948d7c8b27 0x164c48981db1cde 0x370c11880bb118a 0x9ec47280ef09e2)) (q (w 0x226c1738819028e 0x2a0c4bc40bb9c7e 0x1a3a118c39100d6 0x2cac3258b6503e2) (w 0x31dc27288d509d6 0x1ddc10b81ab1cb2 0x2f2c55886fd0d92 0x20640a3894b12a2))) (q (q (w 0x38b405d889b05ce 0x9ec39788690916 0x25a416340bb9c7e 0x122e36786c3061a) (w 0x164e409852f119d 0x34fc40485311169 0x1b3e232844c8b77 0x1c7e40785311175)) (q (w 0x84c10a81bb1c41 0x203c29588da90b7 0x1b7472f823092d3 0x8c650385510a5e) (w 0x274a54fc1d705b9 0x19444b542318462 0x384426f8507164f 0x112431083d5051a)))) (q (q (q (w 0x263c2848a0c851b 0x28bc1ea828d14fa 0x20aa146c4490c42 0x2af2298c6dd0a62) (w 0x19444b58e1d01f2 0x14c42248ac107aa 0x60c6e5428d851a 0x34a430f8d2f0c66)) (q (w 0x5cc1ca84df0a0e 0xf5414685590e5a 0x282a595c2310892 0x34a45958291042a) (w 0xcac1a08a83007a 0x5cc1ca84df0a0e 0x1cb454e84951236 0x28bc1ea828d0ab2))) (q (q (w 0x20ca118c2310892 0xf82146c6dd0a56 0x265452e452b8082 0x111424889d11392) (w 0x301c50c472d87aa 0x16ec1ea872d164e 0x8c44da8969051a 0x16ec718871a8e5b)) (q (w 0x8c4146872d0ab2 0xf7c035871a8e5b 0xa34222832b070e 0x1cb41ea8a8112d2) (w 0x18ca4cac231136a 0x125412684b5095a 0xf544ca86210c36 0x265611889b50e5a))))) (q (q (q (q (w 0x100c4e8844514f9 0x16f403580729393 0x15641c9881d07be 0x2724540828d132a) (w 0x8c44da872d12d2 0x1ce11885bb07aa 0x8c64d4852f0db9 0x1cb6468852f1029)) (q (w 0x11324b4c0fd1869 0xf5427484e50a0e 0x1cc4da83911cbe 0x137a4cac9d30462) (w 0x194439749a9954a 0x61411a4a0b87aa 0x2ad43fe8ae513a2 0x10c4f2819d14e6))) (q (q (w 0x139422180fd007a 0x265403983d5141a 0xf6a039ca0b0722 0xf542a38a8b1456) (w 0x1cc5058391132a 0x27963288904833b 0x141c0ce8a810656 0x26541ea80730a12)) (q (w 0x6761c584de80e7 0x26561ea86511435 0x10c2e0407380e6 0x1cc50c4a0b89ca) (w 0x1c6a039c3d50ca2 0xed44904a2b9826 0x194c03943b5864a 0x3f4272407387aa)))) (q (q (q (w 0x2a2c2724a7d8716 0x34645034aa58722 0x26d45528230940f 0x15345034ab593a6) (w 0x14bc3eb82f51496 0xdb42e286510aa2 0xd0c55f83db0b26 0x1424283850b0656)) (q (w 0xf543968ab509d6 0x1cc4e98a09136a 0x1c72297c3d50ca6 0x5cc536459392ca) (w 0xf84020871d82da 0x1cc4e683470e5b 0x674568452f8a5e 0x19442978a1a833b))) (q (q (w 0xe5426f452f87aa 0x141c221853115a2 0x274c38f85bb0656 0xf54207841b082a) (w 0x110c4e844158a5e 0x2a7422189248837 0xf54297840313a2 0x14c60398571185e)) (q (w 0x1a442aa83931455 0x1c7420a83470ca2 0x14c4039899507aa 0x194450e4415932a) (w 0x105620a853187aa 0x274454e84451249 0x100c0398571185e 0x10541ea852f132a)))))) (q (q (q (q (q (w 0x111c506823080e7 0x26d450489d11396 0xf544ca841500e6 0x2d0c46440738a5e) (w 0x10561c18a9c8463 0x26543288aa50e5d 0x241454e452f87aa 0x1c7e1ea84b5896a)) (q (w 0x26a4221890513a1 0x14bc201871f0ca2 0x25a2297c3d5132a 0x14bc50e471f8722) (w 0x194450c83d50ca2 0x263c422452f87aa 0x2ae0558cfa9193 0x1cc38d8a5f0519))) (q (q (w 0xcaa039c9b50b76 0x15146958341120a 0xf5428385090ca2 0x14ba146c52f132a) (w 0x14c414683d50a8e 0x14bc1ea854700e6 0xa362e28e3480e7 0x38a21eacc5505b9)) (q (w 0x5dc666450982f2 0x1422297c17302da 0x2ba448d450982e6 0x225468288968a63) (w 0x75c60b45bb8fc2 0xb740ee816e8e37 0x85c10880ce92cb 0xecc1cb496980e6)))) (q (q (q (w 0x26a670a88de932b 0x1cc4ef89fb09a6 0x50c09d8792936b 0x17e62fc88089397) (w 0x274e03980ef09a5 0x22da503c931158a 0x51c4764a099ad6 0x286e04689929433)) (q (w 0x28760508b731369 0x204a515c1471011 0x26e464c4a4b9432 0x202409d87e8954b) (w 0x1ede09f87b6956b 0x16b464c82bf14f5 0x25443a586bf0eee 0x1cc2e285b31296))) (q (q (w 0x2c9e0398ac695d3 0x2cae4708d511029 0x2d0e0398daf1a3d 0x155c1de88410a35) (w 0x29c4964b73977a 0x330a496c0731a8a 0x27545864bf78ad2 0xc84191851493ab)) (q (w 0x330e51588d6986b 0x2ef42ab83bd1cd5 0x1b2c4ae89d499f7 0x3bc5a149d58d92) (w 0x13ac695c2e71032 0x193c472864f1a5f 0x35161738dfa9a7f 0x2ba25a1c2e71685))))) (q (q (q (q (w 0x8843d74ae986ea 0x205457488129aa3 0x13ac58a89df1a8a 0x2eb2574c0731a7e) (w 0x1cc5a64a2f945e 0x2d0e0778b42969b 0x2752574c4eb15d2 0x1ca421449d580e6)) (q (w 0x34be69788e4975b 0x2dcc67d856d16dd 0x34bc5748bbd0e0a 0x2d0e5a188048e0b) (w 0x96c3b5835b1aed 0x16f42a681c3058a 0xebc28f845d0b6e 0xdb41b783bd05ce))) (q (q (w 0x204440a88031016 0x119c4e984d10a2a 0x2d1403984eb085a 0x2ba43288c351686) (w 0x273c33789fb150e 0x13ac382864d162a 0x1cc6978d3f0c06 0x2ba63288d2e8e0b)) (q (w 0x16a45fe832d17e5 0x27d45208a3718e2 0x17141f787770efa 0x33a23bec37514f6) (w 0x26fc5284b438562 0x20525dec68914a3 0x1cc3524bf398fa 0xfbc2758a2b0d4b)))) (q (q (q (w 0x238445a8ae911ae 0x2df2382cd3f0e0a 0x4ec3db4ae980e6 0x2df62a287048f6f) (w 0x1f146a28153134d 0x23ba4d3c073116e 0xebc3e94c7d9a76 0x192c63e8b399672)) (q (w 0x34be0398b1513be 0x34ac46b8a2b158d 0x5ba695c073093a 0x16f40678d3b83b6) (w 0x34fe03983b3077a 0x2df438284eb1a55 0x269e32789a69a57 0x127427582e71a5d))) (q (q (w 0x12f44d3864f097a 0x1c1424e8b7d1a56 0x266c28449a789d6 0x2e5410b864f019e) (w 0xb9c077813f13aa 0x13ac46b880b0f96 0x12f42368515077a 0x37b456349d580e6)) (q (w 0x34ac25e89a713aa 0x1c145be849d09d6 0xfbc470470580e6 0x1cc59c49a7916a) (w 0x2cae595890e93ab 0x1e8a59cc37515b1 0x244a5bec8050286 0x2ba43934d2b9596))))))) (q (q (q (q (q (q (w 0x4ec4054ae98852 0x4b2299c5330fd6 0x2052143c073050e 0x33a697c80507de) (w 0x2b8440c4d4580e6 0x26e446287f71226 0x13ac6cc83110d92 0x35ae329851695c3)) (q (w 0x25ac6b9c54d1671 0x2d343bb842d1482 0x1f8444b82f50b76 0x2d3a2ddc887112a) (w 0x1f5a5a7c0731b32 0x5263db87b90292 0xdd42e288711629 0x70c6c382f50fe2))) (q (q (w 0xb7c10b80cf18ae 0x1cc5a78ae11b4a 0x15cc13483008f6f 0x38e45a889e90332) (w 0x35ac2dd87b704a2 0x21c628b84eb0e0a 0x2be46278d611c71 0x15643db82511c5e)) (q (w 0x1c146b585bb10e2 0x145a2ddc14909d6 0x2c6c6fd47b78a92 0x2874596487180e6) (w 0x1fc250ec073162a 0x28746d480e31632 0x1fda50ec0731032 0x13ac50eca1d05ea)))) (q (q (q (w 0x35ac2dd8517096e 0x205458d8d048b77 0x2b86039813b1026 0x2b2c3a4862312a5) (w 0x254e1ba8b151c1a 0x2b843f287f10fe6 0x13ac2dd8ae180e6 0x2b8450e45bb9ad6)) (q (w 0x13ac6b585bb095a 0x375c09744ad8a2e 0x118c4bd82170f3e 0x2004071864d1422) (w 0x1cc3f082f5110e 0x16ec09d88008b77 0x1f8428d83b9077e 0x119c34345bb8e0a))) (q (q (w 0x1a1c3db85ba8d0f 0x31ec28b84ad16e6 0x1ede4f68b508b77 0x146c1de83b30b76) (w 0x145c2568b730d0e 0x2c6c4d444ad98f6 0xbd42758d6b0b77 0x1fa603984ad0fd2)) (q (w 0x146c1de83b30f6d 0x222c3f48b730d0e 0x145c63d8705095a 0x146e0398952895b) (w 0x1a1e3f28b751009 0x12b628b86510959 0x145e12781cd0f1d 0x21523dbc3f1151d))))) (q (q (q (q (w 0x16c07847e9978a 0xf3c2688c990052 0x150439389f51372 0x16e039837507e2) (w 0x226a078c0730f6d 0x51c40047b78c9e 0x1ede38287b690ab 0x200c3fc805b0f29)) (q (w 0x36b43da405b9026 0x16e47988c500b6 0x145e16c851705ad 0x194c08384eb00b5) (w 0x16e3278705095a 0x254e07b816f15c9 0x6546138c8b02dd 0xbe417b8cdb143b))) (q (q (w 0x8b432789530fd2 0x12b43db805b151f 0x314c7368d3c80b7 0x1fa417b82f9143a) (w 0x16c4c6822d12a6 0x16e25686530f6e 0x235c2758c970f4d 0x28ac5478073116a)) (q (w 0x194c02d888b11ae 0x16e6a284ad0e0a 0x1ede4bf89f917f5 0x13ac4438acb1129) (w 0x254e56588ec8fd3 0x25ac2168d2b1189 0x13ac02d85591082 0x215642a888c80b7)))) (q (q (q (w 0x239202dc64f00b5 0x1e0a02dc05b0c9e 0xb7c58a82d713f6 0x1864695807310e2) (w 0x2f123c1c42d09d6 0x2ee40b681951646 0x28bc3c1890516de 0x33c28985110a8a)) (q (w 0x2f140b9454580e6 0x226c2a286548f07 0x151638284ad00b6 0x1d4421483071509) (w 0xfbc3a68a411356 0xbc5528750860f 0x1aa45e781c9150a 0x2b642d681890e6e))) (q (q (w 0xfbc17982ef060e 0x22341ba877d0b8a 0x221c44a888f112e 0x2eca183c5711046) (w 0x16ac14e821b01da 0x2904186830f025a 0x1ddc0d186d112f6 0xbe46fd8cf10f02)) (q (w 0x1254050878305be 0x22fc45c854d1802 0x1d3603988c11ba2 0xb743bb81c30cb1) (w 0x1e0c16f81111bf6 0x2824402874d0c32 0x153445f8dd110de 0x13ac3018651060e)))))) (q (q (q (q (q (w 0x2ce45248a7a8cb3 0x5ca3a6c8ed11de 0x3c43d882290be6 0x18f24fccae9102a) (w 0x361402a862310b6 0x1ca44bd89df0262 0x204c48784290e62 0x1cc2b489f906ea)) (q (w 0xad400d80dc90b7 0x1d3442d898d1bda 0x45c17c811319e2 0x1e0c2c0857d05be) (w 0x300424a84930142 0x216e2a6865109d6 0x1e0c0888d2705b9 0x216c32c49f98c32))) (q (q (w 0x180c328830713f2 0xdec5d9465989d6 0x2b642d582f3043e 0x277c5b2830d0622) (w 0x1c9c39486d11482 0x54c150853f0e62 0x3744460886f0f8a 0x1cc45b88b9117e)) (q (w 0x1546c7825e90b7 0x2fc6f680490452 0x444003874d184e 0x5cc16f82f9059a) (w 0xefc30f885b0f06 0x127425e8bef0c6a 0x30042b4854d0cb2 0x180c328830713f2)))) (q (q (q (w 0x18dc5ec42cd89d6 0x27e416686b30332 0x13ac3018651060e 0xefe0ca8d90859b) (w 0x2f144c7816f05a9 0xbe44ed8daa8cb3 0x145419386590222 0xc1c1668841184a)) (q (w 0x2654382860309d6 0x12b42a2865100b6 0xc1e07b8172859b 0x20aa166c2cd1a89) (w 0x1534431454581ee 0x6544ed8a41041a 0x1d1c6f78777042e 0xb7c17b82f91352))) (q (q (w 0xfbc46f85c50cb2 0x194446b885911c2 0xb3445a888b11ca 0x16c256870509d6) (w 0x3c60a280f0859b 0x25ac21686590fd1 0x12b416685591082 0x34ac43846b38e0a)) (q (w 0x25ac21684eb05be 0x33a3a3c5591082 0x16c16687470d66 0xb7c2dd46b380e6) (w 0x21622ddc07309d6 0x1acc44585bb0cb2 0x16ee02d84ad0e0a 0x282456346b38ca2))))) (q (q (q (q (w 0x277c3a88b0115ee 0x230445e8b1512a2 0x22dc45c889d1ba2 0x37ac29f474780e6) (w 0x252c28d89ab11de 0x23b228dc49d00e6 0x127425e851b13aa 0x28641f7873a8a37)) (q (w 0x254c2fc8acb121e 0x30d428d8b45085a 0x210428a839f0e8e 0xb342dd86b30ab2) (w 0x146e275860300b6 0x9443db811107a9 0x277c2c68af687ab 0x228458a83af1652))) (q (q (w 0x1cc1f785c511b2 0x1acc28a88d7073e 0x22d4420860309d6 0x237402d88e111be) (w 0x16e16685590a36 0x315a166c7051135 0x146e186821705be 0x186463f801f01b9)) (q (w 0xb746788c6507aa 0xbdc08b82f91862 0xcac2a486590222 0x144c3298bf7153a) (w 0x16c0ec84ad0a22 0xef41d989ec803f 0x119c2368b44822f 0x33ec08b851507ab)))) (q (q (q (w 0xb3402d801f186a 0x7e3288073019e 0x1452067c1db02e5 0x16c67d83d51a7e) (w 0x1e5200fc01f186a 0xc4202dc7d7029a 0x392c47941178a36 0x21d40a387fe829b)) (q (w 0x11b60398784859b 0x23bc3d481391015 0x4e646b87eb11da 0x327202dc9cb00b5) (w 0x2f42256c01f07aa 0x293a28dcb6f19de 0x289c14c829b046e 0x1cc09645498332))) (q (q (w 0x4c60398130825b 0x150a241c0730905 0x1cc29f454380e6 0x4be039812e8a7f) (w 0x1352099c0730265 0x1cc26944d580e6 0x134603984d089a7 0x14f22a0c0730a81)) (q (w 0x1cc243453d80e6 0x12260398488890f 0x135a242c0730909 0x1cc1e744d780e6) (w 0xf4603983d0879f 0xf4a1e6c0730799 0x1cc4d243d380e6 0x17e6039894e8b77)))))))) (q (q (q (q (q (q (q (w 0x284a359c073143d 0x1cc338470580e6 0x146603985188ce3 0x1aea39dc07315cd) (w 0x1cc4a846bb80e6 0x1936039864c8e8f 0x2c523a6c073139d 0x1cc4a5478380e6)) (q (w 0x16ce03985b28f0b 0x2e4a3dbc0731745 0x1cc59047e980e6 0x216e0398b2c90b3) (w 0x1dfa431c0731721 0x1cc5ee477f80e6 0xcfe039833e90e3 0x256a4a5c0731795))) (q (q (w 0x1cc53c494f80e6 0x254e0398b2892a3 0x2f8217fc07305fd 0x1cc58e495b80e6) (w 0x1c660398718932b 0x28c24d2c0731a3d 0x1cc3aa49a980e6 0x273e0398a108eab)) (q (w 0x35d24eac0731619 0x1cc28049ed80e6 0x27e60398db48a03 0x364a372c0730dc9) (w 0x1cc6e64a1180e6 0x28660398e0c9427 0x2c5a33fc0730cfd 0x1cc6bf4a1d80e6)))) (q (q (q (w 0x28ae0398bae943f 0x2f7a517c0731bfd 0x1cc5894a3180e6 0x29260398e1e9483) (w 0x1e12039c0730175 0x2a8c25640bb8d7e 0x29e61088d44949f 0x1ffa547c711090d)) (q (w 0x3792055c7c70156 0x122254ec69b0c5a 0x84c6a24aa5885a 0x27664ec8488958f) (w 0x2b8634489fb09a5 0x22cc45a84350d0d 0x2b9e02e81308d0f 0x2ba60ec8cfd0b81))) (q (q (w 0xf42586c3831399 0x193c48a4b1396be 0x2c5e025811a962b 0x2c6602e82210b75) (w 0x1b7a28dc50b0a35 0xf42252c4a5094e 0x30e46a24b1b865a 0xc3458ec29b042e)) (q (w 0x1543594b21861e 0xf82591c217141e 0xb7c3384b2980ce 0x15041d685ee8ce3) (w 0xeb61fa87270ea2 0x2cb61f384ef0a81 0xa5424a826d0c61 0x13ac53d426d8c7a))))) (q (q (q (q (w 0x2d3e501881a8c63 0x34325a8c0a30cc9 0x6ec6bc4b5f81f6 0x115c04986d496e7) (w 0x27de4fb85409723 0x4b25c9c1b11751 0x22605180c70112 0x3725d1c147102d)) (q (w 0x1e12428c11b10a2 0x2f2e0998baf8cda 0x37225e8c3bb0b79 0x194448c4bdd80ce) (w 0x2e8e5d188f191e2 0x48a5efc9df0f05 0x2f862ef82030402 0x14408d80d50109))) (q (q (w 0x2fde0ec8a7281ab 0x2afa62bc7230a09 0x263a1b3c36706c2 0x24f41f14abf80d6) (w 0x1bd637a83d0927b 0xa5a318c2df0c61 0x76460b4c7f82da 0x32764fd84d0992f)) (q (w 0x8422c4c1990b11 0x10d42364cef8e72 0x341621a84d699f7 0x135a68fc54f1225) (w 0xecc1cc4ac5958a 0x1bfc4bd812e8733 0x34ae0038a429a4f 0x8140f04c499892)))) (q (q (q (w 0x7860fa881d073a 0x7d615a82b31b39 0x3512102ca0f1a89 0x1ac0244d3f8332) (w 0x35861c88a8b103a 0x35126b5c2151a89 0x8b46a24d7580d6 0x35f64d18d449aef)) (q (w 0x280e1e78a03125d 0x2f22693cd27079d 0x10d42694bc98e8e 0x27064e082c89aff) (w 0x12226c6cc171a89 0x290c5104d91886a 0x1f2c516892c9443 0xec4362492d90ea))) (q (q (w 0x1d843a64a2d8b6e 0x36a627585409b27 0x16ca08bc1d9022d 0x8842f74dab946e) (w 0x275627c89d49b5b 0xf4a6cac1d11b29 0x120637e81330902 0x36ca308c6110f05)) (q (w 0x13dc27a84d71bc2 0x2b2c19c832f13f6 0xcbe1ba87730f06 0xce62b3856112b5) (w 0x36be0b3816b0b5d 0x1dcc19c8313065d 0x1e0c3a48daf086a 0xf2c244432f86ea)))))) (q (q (q (q (q (w 0x193219cc4d70266 0x45c6a243cb967e 0x36be1c784e8967f 0x14fa6d9c5131b7d) (w 0x24ac0964db589e2 0x24ee49d812e9b7f 0x60e0bf81830465 0x2c7a6e1c74b0b65)) (q (w 0x161a58fc5c50e8e 0xe0c61545879636 0x30ae4ba83df07c2 0x150a6e5c3ff0a81) (w 0x8847054dcd87de 0x378637e87849baf 0x1a923b4c76907c1 0xbdc6294de589e2))) (q (q (w 0xdd426b4deb85f2 0x21f4705c4351bff 0x205a706c87310de 0x201440488131c16) (w 0x38765ef864a9c2b 0x18942e685cb0fb5 0x192432586a5164e 0x294a2e5c7470eee)) (q (w 0xb24015800d038a 0x1e14336885b025e 0x1b7a3edc783137e 0x280a70fc49f0942) (w 0x37843ba4a0380ba 0xfb41f486de8eeb 0x38a628186a49c43 0xcdc547ca8f0f09)))) (q (q (q (w 0x38be110894a9c5b 0x2c0f6826314a5 0xc4404480c7035a 0x3872005c1310192) (w 0xfec358408985ce 0xd8460440c787ee 0x1e62064c3df07c2 0x9bc14a41ad8276)) (q (w 0x64c47f8cf31ba6 0x4bc02a8a7084c7 0xa6c56986c91252 0xb3c40a813b052a) (w 0x98c17c87f301be 0x23bc65685ca86c3 0x183c328842d0c4e 0xa5411b89170c26))) (q (q (w 0x15dc18681af0536 0x1c1454387610da2 0x243c2a7874d0c9a 0x62c47e8843115a) (w 0x24543f982df1212 0x1fcc09d88148b97 0x2ab42ad85b90b96 0x8040fb82f906c2)) (q (w 0x1d6c131c19904c6 0xcb45a488d086c3 0x13e417f8cfb08da 0x238457487f3121e) (w 0x62c37680fd01ee 0x24541b080df1212 0x98c4bf81990ab6 0x1e6607b86ec8b97))))) (q (q (q (q (w 0x1bb22e5c1cd0b95 0x23fc2e58cf313ce 0x98e1b082630326 0x7ec6e94361852e) (w 0x98c137820d18ce 0x1d6a1b0c36103ae 0x75c1b08215007a 0xc32131c6ed04c6)) (q (w 0x6ec645400b8016 0x854032823486c3 0x36fc18645cb9916 0x4ec6df830e91a3) (w 0x205416f8ae5042e 0xb743cc87f301be 0x16ea3ccc2630142 0x85c3d888150286))) (q (q (w 0x8344c7805500ca 0xb7c3cc8291042a 0x263a3ccc2630142 0xb641488215007a) (w 0x98e131879905aa 0x1bb23ccc1d71a39 0x1c12131c26303ae 0x2f7452149e78276)) (q (w 0x12fc2a58b6f003a 0x1a469580971b66 0x14c03e4ad38822 0xecc63d801d0722) (w 0xbf616e82fc80a7 0xbf41488a5f0185 0x2ec26842fd81b2 0x15445d18ab5086a)))) (q (q (q (w 0xaa41338a5f0c3e 0x5ec023821505fa 0xcac23884731a56 0x3240298aa30db2) (w 0x1ff41b684eb0766 0x326569841100d2 0x34aa36cc7110f09 0x12fc1c38a5f82f6)) (q (w 0x1ff4064854b15a7 0x1fc2064c41100d2 0x370c2d74b4989f2 0x302625f854a8b5f) (w 0x149c24388c71011 0x1044545817a995b 0x32603480c91a56 0x10440348a8b14bd))) (q (q (w 0x1a456987fc94bf 0x36ce14d8bc895a7 0xcac238847305fa 0x85403e801d16de) (w 0x3241ce81e10076 0x10442a583b314be 0x85c5698d2b0ffa 0x3261148069044a)) (q (w 0x34ac0648bb702f5 0x8a4112841100d2 0x142c0298aa28193 0x10441c184bf0a96) (w 0x1ff403482250192 0x5e40bb823280a7 0x14e0298d448193 0x225a0f0c13b0fed))))))) (q (q (q (q (q (q (w 0x195a17ec8e101de 0x90442c4473805a 0x2b4e1158c2694bf 0x1ad669186b515f9) (w 0xc5418c85a91155 0x122422a8440976f 0x11843144dbf890e 0x1ddc17380890c8e)) (q (w 0x2c3c2924dc38e8e 0x4ba3a7c0ef0e9e 0xa7414f82e3119a 0x2f244e7897b0166) (w 0x197a587c64d0bf2 0x4ac4a682c705c2 0x1aec34f8d889c3b 0x19bc35b8e1d10b6))) (q (q (w 0x76c2e04e1d8c9a 0x18470e4e338726 0x2c3c171829f00be 0x1d1c364830f0622) (w 0x2c6e58d8498961f 0x2fb271ac217158d 0x13a24ecc0b713b2 0x24ba52bc4e514ae)) (q (w 0x2c62578c22115e2 0xb7c4e74b198286 0xa4464582170eb6 0x392e032898d007a) (w 0x83472bc2270f1d 0x392a72cc24b1caa 0xfbc3aa4e4b8ca2 0x22f46b888b29cd7)))) (q (q (q (w 0x39be45a88c3117e 0x37b43e5813f1015 0x28a651488ea9bdb 0x26ce18789b31b09) (w 0x204c4028bfd1029 0x39ce25187909ce3 0x275c5938cb90909 0xcdc6c84cb98e9a)) (q (w 0x98e13188649b23 0x3962432c3b117a1 0x30fc46f4bd183ae 0x17262e48bb2987f) (w 0x202a6d2cda5061d 0x3dc58b4e75993e 0x39de09a8533131a 0xa440eb8e4b0429))) (q (q (w 0x39b44744e4b931e 0x363c66988ee9cdb 0x4d403d898c9b1f 0x392e7258d449cf3) (w 0x39ee07e80f71475 0x261273ec1d90b71 0x13c42804e7f975e 0x3a0e1f983d09d03)) (q (w 0x220a742c3591725 0x29346ce4e878ca2 0x1e646a24a4d836a 0x3a264ee8d448f33) (w 0x17aa745c19918bd 0x397a746c35106aa 0x78a72fc043141e 0xf820f1cc530326))))) (q (q (q (q (w 0x29ea747c3e30762 0x37c08d4e919476 0x274c3048d849d27 0x216c5b1871893a7) (w 0x15fe2bf877896c7 0x23126c2ce4b052d 0x20746834e958c9e 0x17fc5198d449a0f)) (q (w 0x193c1288e391a0e 0x1cf42d945ff9d2a 0x33d42b981789d2b 0x94455388c50556) (w 0xa3c74481b51176 0x13246a24e9784a2 0x4b449486c9061e 0x15143f288050276))) (q (q (w 0x28412882dd01be 0xa5416f87990993 0x20aa3ccc2511d2e 0x9443cc8e9793d2) (w 0x20ac1b08d448f33 0x9bc26481f71a66 0x2aac5ec8e9705be 0x2be21b0c2510f32)) (q (w 0x302264c6371a4a 0x2f6466785591512 0x167c2c2834c8f33 0x1e6415680bd19e2) (w 0x11c1f189230992 0x2f640fb81dd007e 0x2052156cbd304d2 0x1d540ea44c99396)))) (q (q (q (w 0xb7401e8d6a83ab 0x3512156c251055a 0xc3c10b87999996 0xd32555c6c91513) (w 0x13244e5891d03aa 0x14cc0a4841119d2 0x275436541d587ca 0x4b472188091512)) (q (w 0x9440ea8aab1252 0x10c06f8bd305be 0x11449180fd01ee 0x11401e83e3007a) (w 0xa3c05082511a0e 0x124456041d5855a 0x13261f189790ab2 0x1874385856f19e9))) (q (q (w 0xf8c26481970b02 0x2c240fb803f008e 0x94415681d5155a 0x33c44f041d597a6) (w 0x94455681f7149a 0x2a9a0fbc26f036a 0x333c2c08cf10ae6 0x7dc022803d07c6)) (q (w 0xa6414a81b504de 0x6d61288bd303aa 0x6d40b98ccf1a39 0x2fea0dac5ff06c2) (w 0x94414a829903ee 0x75e0eb8d4483ab 0xa4a0fbc0fd0dd1 0x110c56842999b0a)))))) (q (q (q (q (q (w 0x2e5a156cc850822 0x112406043618ada 0xed61de83b48993 0x14a0ceca0d0339) (w 0xc8c1ea405382ba 0xf560b3869482bb 0x2e422b9c03d1cbd 0x55c06a45ff862e)) (q (w 0x1a5623c8cac81ab 0x28c2374c3171bb9 0x3f459d470b8ace 0x1df6278877c923b) (w 0x2a7a4e5c32d0911 0x2d3c09849e181fa 0x248c3cd83de941b 0xbae175896e8f37))) (q (q (w 0x135c26880df1a99 0xd8e1b1857e9247 0xe5a2bfc5c50efd 0x5c430f43978762) (w 0x52c09b87ca92df 0x30845318bf6826f 0x28c621684d28297 0x261e1738bbd130d)) (q (w 0x21ca362c5df0d89 0x48a526c7c9014e 0x40e0828103006e 0x309a091c1ff0239) (w 0x20020ffcc1f037e 0x221a54fc809135e 0x2a9e40288b501de 0x3172555c0ef1bfd)))) (q (q (q (w 0x6cc4aa4b0983a2 0x2cee01e810492ab 0x14ca5a7ce750d49 0x245a5c8c135023e) (w 0x334c5014b97945e 0x202c45b88ef0f52 0x235c45b88ed06ea 0x2ef614e8bce9407)) (q (w 0x1e525ecc2250f49 0x2a7c5fdc8150442 0x32b65a7880a953f 0x1e2a667c221139d) (w 0xbd43f0478b80aa 0x40c08e4cd385ce 0x33a627888b48207 0x120a115c22b1cad))) (q (q (w 0x2afc10a4d07866e 0x2f3c1528310957f 0x355436d86df02ea 0x139461d84e88db7) (w 0xade17382b69877 0x6644c781db157d 0xd842e04d1d9a36 0xe642db43618b6e)) (q (w 0x2772692c54b191a 0x15342ad8613046e 0x2dc4084d4d8c06 0xe545da4d8590f6) (w 0x37761f78896976b 0xe544c781730c41 0x21c26ffc96d0892 0x390e1e683a3062a))))) (q (q (q (q (w 0x35a22e5c1db0b95 0x395e29f854307d6 0x192c5b281f10cbd 0x397e187830d0356) (w 0xb1401781e707a9 0x41ea4e97858e 0xd5c0f740019326 0x11ec295840a83df)) (q (w 0x8a462d440b8682 0x2062295cc81044a 0x2f1436e4c818ca2 0x2f7e5ef8a7a978b) (w 0x14ca74cc17f0a55 0x373c5e24e9b9902 0x35125e2ce9b1d32 0x2fec4e74dcf99aa))) (q (q (w 0x3a765e18d449d33 0xf3a74fc0bb1931 0x369c16c4ea186ea 0xe6602083989b4f) (w 0x222c07180e50fc1 0x2b8409640e59a6a 0x1206336848095c3 0x34d602f8061152d)) (q (w 0x2bc2751c0410785 0x50c3d34af18286 0x36f66de88729d4b 0x15d2396c72d1399) (w 0x2e5c4794017802e 0x7bc29f4b97918a 0x1c9c187830d0a82 0x1a2449486830d92)))) (q (q (q (w 0x128427e468385ca 0x7a27ec541128a 0xea42d449459506 0x69c2bb4ea78742) (w 0x29645bb45778362 0x153c4494a598faa 0x31d443e4ea9912a 0x27cc1b3832a98eb)) (q (w 0x27ce37e83d286cf 0x4ba755c6d90911 0xcec36a4ead975e 0x10ec2198ce3005e) (w 0x32641e98ea706a2 0xdd47508acb0a9e 0x1afc2d9874b1362 0x50c40a443b8f0a))) (q (q (w 0x10242a546d58f62 0xe4c60944c38986 0x3abe38e83471d4f 0x164e2c186390b25) (w 0x11be2378ca10655 0x135a13ac04b04e9 0x328621a863981de 0x23bc4768a2915b1)) (q (w 0x152c36784e29d63 0x18ec14c46cf8a16 0x240467688ca9d67 0x232e2b3856111b2) (w 0x3382676cea51011 0x2062670c785129e 0x24c2752c7d5027e 0x3162495cafd1256))))))))) (q (q (q (q (q (q (q (q (w 0x15cc6a24eb584a2 0x3ae66098d449d6f 0x26f275dce331a89 0x38646a249bd8726) (w 0x1c6e035871a9c33 0x203e407813b0fd9 0x12275ec13b0e49 0x2a2c1c3804d103a)) (q (w 0xec1ef404980ce 0x3af403380530102 0x52429981350822 0x1f943eb880f00b6) (w 0x1a942f38088809b 0x1944299480f9296 0x1f845348a7a9d7f 0x17143a380890eee))) (q (q (w 0x29a651d864f0fe6 0x19c3f883df0722 0x384c5e38a8b103a 0x19443f5864f07ca) (w 0x29a43f84e138e4a 0x11402383930722 0x3a42534c7250ca2 0x332c519875d19a6)) (q (w 0x1ddc6a2879300ca 0x1d543a382170442 0x193c3f986510fda 0x1e4e5348e130e4a) (w 0x1a9427584e518e5 0x357c53c4a339d7e 0x28cc021803d16d2 0x1fac53487930fe2)))) (q (q (q (w 0x384c392864f0ca2 0x28ce29986a48f27 0x1e4c3f283ef0d49 0x19443f5864f0fe6) (w 0x25a43aa4a699d7e 0x29a463983950fe2 0xfbc39280470082 0x193c3f987930fca)) (q (w 0x2a22534c6510fd6 0x139407e853319a6 0x19443f584eb18e6 0x1c94534864d0da2) (w 0x1e4c3f283ef1466 0x193c3f986510fd6 0x1e4e02a85f88e4b 0x2a6a3f2c29b0795))) (q (q (w 0x1c943fb4a3382fe 0x29a638d8d448e4b 0x33322fdc5fb0b09 0x16e20e0c5850382) (w 0x254c40a4a899bce 0x19ae33588149537 0x9fc43b886d0fb5 0x87412c8167011a)) (q (w 0xf2c372871910b6 0xb6210ec2e71296 0x138c41b8cff0aba 0x17f43b4455d8892) (w 0x17f61a38b6b14da 0x2d123b4ce8f0655 0x31ce19184af088a 0x379e39389f50799))))) (q (q (q (q (w 0x1da61a38c2f0ed1 0x1da24ddc9bb09a1 0x18f2709c925088a 0x1124649496f92de) (w 0x3b061268c589d23 0x161a2dfc5c30b7d 0x20fa103c055040e 0x161e0b3816b19c6)) (q (w 0x3b0e4768e9f116d 0x181c6e1c76d1b85 0x30f42d58951179e 0x19bc2d9874b0b8a) (w 0x3b161738b1f0c9a 0xa126e1cbcf1b85 0x8e457e8719024a 0x19342d886d1053a))) (q (q (w 0x3bc2824ec785ce 0x90453a83f91c36 0x2f3c6e187230dbe 0xe9c173864d0cde) (w 0x17b2282cec70112 0x254476286071b8a 0x1d2c51b8c3d0b56 0x1184326866f0b66)) (q (w 0x2241d382e7163e 0xd6458846078b8a 0x17b414f83a70c0e 0x16cc51b830b0eaa) (w 0x2c7c230864d0da2 0xc2e2e2808905ce 0x120c46286910aa1 0x1bf42d38605079a)))) (q (q (q (w 0x121a2d3c6030e22 0x10f433183d1001a 0x2b64266809306fa 0x163448685a70c26) (w 0x212c36f835506b6 0x1c4437e89031162 0x1d7c2d9874b0f0a 0x2c7c23085e10f06)) (q (w 0x71c2e2808905ce 0xd5638386f11136 0xc6c5d3854f1751 0x16cc3a585e906aa) (w 0x17146e18bcf0112 0x212c10d81751136 0x206218dc903043e 0x155418d89530a0a))) (q (q (w 0x370c301824114ea 0x22c4425830b1d8a 0x1184326866f1206 0x171404482e7163e) (w 0x206218dc89b1226 0xc6e44d831b1d8e 0x4c409680590d3d 0xdf65d588cc86ab)) (q (w 0x205c2e1813b15bd 0x1fd467b875705ea 0xb64183817303ee 0xfac36f41f783b2) (w 0x1294593894f09da 0x14163c289ab165a 0x135a08ac11501b9 0x1afc074885b011e)))))) (q (q (q (q (q (w 0x12c1ce45a78f0a 0x13ac4fb83ce8c0b 0x181e27484e306da 0xdb43938da909bd) (w 0x37c0978d271252 0x1a140f746078c0e 0x1e1450e8e290796 0x190c4e741ef8a06)) (q (w 0x1c8e15083ca8d0b 0x9e240bc3ef1c51 0xce2159c0970566 0xf4219cc437015e) (w 0x10de51783ef08fe 0x24f2133c26713b9 0x32aa466c3e3008e 0xd361a68979008e))) (q (q (w 0x12924fbcba31bc9 0x9841e54adf96a2 0x2c465e78ac9163e 0x253c5a8c35b1ad2) (w 0x254c0d788af0d4a 0x24443a38751150a 0x30f642389011746 0x33940ba82e91131)) (q (w 0x179432382df03da 0x219c4808847035e 0x2e8c34285ee83db 0x1daa174c7470ea2) (w 0xba40f6864115f6 0x116c3a387770d92 0x354c27f8c3d129e 0x24045d186a5115e)))) (q (q (q (w 0x7645728c3083db 0x345c61c88990ab6 0xa6c14e82591102 0x1e0c4df8ba30796) (w 0xba65e788670b42 0x17ac2f8864303e2 0x354c6b486a703da 0x1d4448088af108e)) (q (w 0x17845d186a50e8e 0x1c7448541ed987a 0x154c3db85751186 0xba2342c7370de2) (w 0x190c0f886850d52 0xd6c46985eb0be2 0x2e6c0f684a106a6 0x211c71484ff0fea))) (q (q (w 0x1d443a68a871202 0x253c2d989b10e8e 0x17845d186a509d6 0x27dc4718c3d0b42) (w 0x219c08b8e3a83db 0x193c48c41f19746 0x7b60f6891505d3 0x273c32185ef1629)) (q (w 0x1a940f682171232 0x7b63a387511746 0x171448881f71aad 0x22bc48a83ad15ee) (w 0xb7c3bb88671202 0x1b245ca8899139e 0x14d41ab8ba30e8e 0x7de48c864f03da))))) (q (q (q (q (w 0x303c16c8d5b1221 0x190c68180fb06da 0x28e459388e309d6 0x2e543fa889903ee) (w 0x1d1c364886705ea 0x273c16f85b30e96 0x33443d941f79746 0x219c1f783ff1186)) (q (w 0x370c44c45eb87ca 0x7c46ab8881053a 0x16b448589110332 0x62c56181c30af2) (w 0xf7c109821106da 0x230c3d9832d00d2 0xffc2f385e90bd6 0x85c174891507de))) (q (q (w 0x219c480884703ee 0x1d1c364874d150e 0x7b41f285b30e96 0x84c61183e083db) (w 0x2e54084895683e3 0x7b60f688f08213 0x1aea0fbc1fb18c9 0xba642d83cb057a)) (q (w 0xb522f4c7071b7d 0x6641068d1b03ee 0x311c2c5820683ef 0x30e4126822a840f) (w 0x18c416c45eb9a36 0x16ac1b681c309ca 0x102a318c5c515b2 0x3784638440b8646)))) (q (q (q (w 0x8840a1894a8d0b 0x1ece32887d48d4f 0x34623eac54f1671 0x2c4c57347f59ae6) (w 0x31840f6484780ba 0x2206048861290cf 0x13be27684ef0d61 0x101c747805115b5)) (q (w 0x14345f785309133 0x25cc0f648af8a1e 0x234e52881ec9187 0x238e3da805d1189) (w 0x7b2478c56f1b75 0x1adc16246218c42 0x153430586208d6f 0x1746b14901885a))) (q (q (w 0x1cbc0228c129217 0xbc41244911868e 0xa7c14e8435012a 0x1b241448489061e) (w 0x1a2c494866913ae 0xcb405b8709050e 0x8541f188830316 0x23540f088e50fee)) (q (w 0x3dc03580450ae6 0x1cbc488881901fa 0xaec06f884b1206 0x244a124cae5042e) (w 0x7b42ad82ff18f2 0x304c0da818b065a 0x1ac022871b042a 0x924397890d078a))))))) (q (q (q (q (q (q (w 0xa1e6c1872e8493 0x336c0fd882d02f1 0x9241438bf105b2 0x289c4178cda8493) (w 0x26c4103428792aa 0x284098868d146e 0x92c48b83f3050e 0x1540cc890517a2)) (q (w 0x1943da8143042e 0x50c4e742079032 0x83403282170f6a 0x206416c82df042a) (w 0xf2c10c8d888497 0x240c458894d139e 0x50c0d180251096 0x86635c8ae68347))) (q (q (w 0x8dc46281430346 0x206416c82df05ba 0x17cc3da818b1106 0x92c556819f0366) (w 0x323c47241a38492 0x68c4c741b39226 0x8ac64841a385ba 0x1f5431f89170876)) (q (w 0x241442589031162 0x8dc3a687610c1e 0x1d2c2a783750b52 0x31246ab424b8b66) (w 0x92c4898a630296 0x239412488c5120a 0x24340f68bf10ab6 0x2b620a5c72f0346)))) (q (q (q (w 0x294a125ca7b1bb6 0x273c00a808f035e 0x284417f8cbd03ca 0x62c62988190286) (w 0x2f441158e270f6a 0x189c12589171c9e 0x1d2c309860f085a 0x16cc54387610eee)) (q (w 0x244c2a7874d0e8e 0x266416f814b087e 0x1cbc0128bf105b2 0x212c48188b1046e) (w 0x92448688c5120a 0xb740d1855b03da 0x68e0cc82548297 0x2fc45fb8c6d19b5))) (q (q (w 0x27c40d1422b83b2 0x336c0fd8201041a 0xb745f882d90296 0x81c4cc41a383b2) (w 0x6540df8c631786 0xb7411581a3184e 0x76412488c50296 0x68c01e872e8347)) (q (w 0x245c32988f2837f 0x6ce0d983f307e2 0x2062103c0650e5d 0x6da115c7b50286) (w 0x92e224806f0082 0x19b433f8b71125d 0x16cc3c284eb1362 0x266212ac3f10d4a))))) (q (q (q (q (w 0x1554329806f1a32 0x37c02a825511e6 0x92c3c2866d125e 0x2064462822b037e) (w 0x52a125c2070f6a 0x24bc06f824b18aa 0x231440c87850cda 0x92e103822b0f6a)) (q (w 0x24bc06f891d0735 0x231440c87850cda 0x81c11587b5037e 0x37c75642558496) (w 0x2dc0ea8882850f 0x9541438a110142 0x1ed4115824b11aa 0x231440c8055040e))) (q (q (w 0x231402a81b283ab 0x1ed20d9c1d5037e 0x1cba0d9c1b3040e 0x2d5a0d9c1b300d6) (w 0x1d1c38c846d0eee 0x3a6c09d8724837f 0x81e0a187ac83ab 0x1e5440081510cd5)) (q (w 0x4fc3c8424b8f72 0x50c3dc42558f2a 0xb1a0a8c25502a2 0x265212ac0ef05ce) (w 0x1bc43db8863074a 0xf4401680610cca 0xa1e3c286fd079a 0xbc6076837709ad)))) (q (q (q (w 0xf3a19cc0e90671 0xbdc6784377936e 0x90414e8e9687e7 0x194583443b8356) (w 0x15fe09e857e8ae7 0x18fe1c88bdb1c09 0x7b233fc9f103d9 0x180c12b44498892)) (q (w 0x93612681ec84af 0x7b2127c24f03d9 0x18740f6462d8c5a 0x186e30d81ec8c3b) (w 0x7b230fc61f03d9 0x180c2aa45578aae 0x185e30b81ec8aab 0x113a30cc61903d9))) (q (q (w 0x11140f6444f8c06 0x111e22381ec888b 0x1142226c6030899 0x9440f644518c06) (w 0x18ae31581ec84a3 0x7b2345c6030ead 0x180c2ad46b99506 0x1d5e56081ec8ab7)) (q (w 0x7b23dccabd03d9 0x63c0f6482f92d6 0x23565c481ec831f 0x7b2488c60316fd) (w 0x25040f64915970e 0x24765d881ec9233 0x7b2420c84103d9 0x301c0f64845908a)))))) (q (q (q (q (q (w 0x25065c581ec925f 0x2f5a48dc91b03d9 0x180c49049558c06 0x1a6e34d81ec9243) (w 0x7b249ac93503d9 0x180c3b8485d90ba 0x255e4c581ec8ee3 0x2fa24b5c98903d9)) (q (w 0x2d6c0f649738c06 0x262e61281ec9313 0x7b24ccc6031331 0x33ac0f6427384e6) (w 0x27c662781ec936f 0x7b24fbccbb03d9 0x2be40f64a1199fe 0x25fe4bf81ec94a3))) (q (q (w 0x7b2529cc0103d9 0x34a40f64837906e 0x26964d281ec9507 0x7b255ccab903d9) (w 0x350c0f6436b86d6 0x1a7634e81ec957b 0x7b2560cb5503d9 0x296c0f64ac398b2)) (q (w 0x2b6e68a81ec94b7 0x1a4257ccdf503d9 0x34440f646918c06 0x2c1e3018d7895f7) (w 0x7b21dac6030769 0x27240f64b159ca6 0x185630186149393 0x7b25aace3903d9)))) (q (q (q (w 0x180c1184b5798ee 0x1c7e301871e8463 0x7b200fc01f03d9 0x2f4c0f6496d92da) (w 0x145e28b81ec96b7 0x7b2298c53103d9 0x180c5b94aad955a 0xe6e301839a96e3)) (q (w 0x2852136c60304d9 0x2a740f64a158c06 0x2dce63181ec953b 0x2dea5bfc6031c29) (w 0x6d40f64b7b8c06 0x2e1e3018e6e836b 0x2efa4eac9d503d9 0x180c18f4b898c06))) (q (q (w 0x132626481ec863f 0x7b24f1c9e303d9 0x180c61d4b8b9806 0x2ec66ff81ec9747) (w 0x7b24a2c94503d9 0x261c0f64bb5976a 0x2efe74881ec930f 0x7b25e1cec103d9)) (q (w 0x180c465446f88de 0x25be4b781ec9197 0x7b2367c6030d9d 0x23240f64bd19c26) (w 0x2cd659a81ec9193 0x7b25e9c6031c11 0x3ad40f64bd798e6 0x30063018ce097d3))))) (q (q (q (q (w 0x146a2aec55d03d9 0x17ac0f6451b8c06 0x7b645781ec8bd7 0xb8c16181e7061d) (w 0xa7c14e827f0cbe 0x3a7a161c66f0da2 0x1124523460389f2 0x291e24e863c915f)) (q (w 0x300e1148225000d 0x1aea5b6c66f16d9 0x153c3f34c078482 0x22f445f87e78b66) (w 0x202c4af85ee9847 0x41408f4c25902a 0x17bc74285ec820b 0x42e1fc810a9863))) (q (q (w 0x225c4468a2f110d 0x30f603081329877 0x1ffa623c4eb164d 0xc847014c49827a) (w 0x314e517887e989f 0x137e26f84651241 0x127443a8c491439 0x248644186510fbe)) (q (w 0xb5a3eec6d90fb9 0x3ec08e809d04d6 0x32e208ec4651242 0x2fba135c5510f8e) (w 0x27408d8883076e 0x326c232811d05ee 0x248407d88791a06 0x1efc0a0826b188e)))) (q (q (q (w 0x3ec7438875093a 0x12f4441409d9242 0x1194226409d813a 0x127459384eb1936) (w 0x51c4908e8710ea 0x27604e8e8710ea 0x4bc08ec02d1a09 0xd44277865701da)) (q (w 0x2bc05a894f164e 0x1e1435f866d0fba 0x1e143888695028e 0x21b440f88770aa2) (w 0x1ffc7438875093a 0x51c43a414190e6 0x21d424e8a391d0e 0x27443987ff1d0e))) (q (q (w 0x28bc605409d8ffe 0x12fc08a854a84d7 0xb5e0fd82fa822b 0x2dbc02880751811) (w 0x3a1c1664075803a 0x1440dd8114859b 0x45600d807d0106 0x2a1dbc2370c3d)) (q (w 0x366457e400b9b32 0xb9c1e547c7859a 0x302643582cd143b 0x311e49489f5108d) (w 0x25a2624c6a70f39 0x252c3728c598386 0x3e44104c6185ce 0x31ce6ab8be698c7)))))))) (q (q (q (q (q (q (q (w 0x2bda63bc5571aad 0x1ddc3528b2707f2 0x6c46dc4c798e8e 0x17b463c85ef06b2) (w 0x1d444e78bc9075a 0x177430043598e8e 0x1a420983df03e2 0xeb606f8a1283e3)) (q (w 0x31722eec1cf1059 0xa0a300c17d039a 0x22009c2850026 0x220a0a2c9c7028a) (w 0x112454c887917de 0x1e74117807e850b 0x21e41f783f110fe 0x1fc6f3854080ff))) (q (q (w 0x1944417407f859a 0x10401d807f10ea 0x2084196836510de 0x2af4142891b10ba) (w 0x2a6419584eb06da 0x11243dc84e30d72 0x21e42ac88c312d6 0x8be07e882080ff)) (q (w 0xa16224895709c6 0x14c44108d0900fd 0x255c2248a9917de 0x8bc4ab407f90f2) (w 0x2084541855c845f 0xa14117884100fe 0x138c022882080ff 0xeda117c44912da)))) (q (q (q (w 0xbb451582c70c46 0x143c3ef82cd10d6 0x1ffc09680a11522 0x19bc4bd844901be) (w 0x12cc43a853f0e62 0x13ac24e82cd10f2 0x250c3e34285845e 0x21ac1428a9917de)) (q (w 0x14fc39886d10892 0xb3443c84b310ea 0xa1611784eb093a 0x4b409880290015) (w 0x2fbc4a180a10f7e 0x21dc26d83b30d3a 0x25ec368886d103e 0x21d429f87310cfa))) (q (q (w 0x127416688790966 0x2e3ff822f09d6 0xa1400581b702e5 0x2a52005c07f0892) (w 0x1cec2e1868913be 0x21ac3ff87df0b7a 0x20846848bb51506 0x8bc27582cd09b6)) (q (w 0x11240058ab90142 0x1ae41ca8172850b 0x1ffa142c07f050a 0x19243c0897b0e76) (w 0x2ae405084eb059a 0xd145ed87df05da 0x2c48d807f0ab2 0x1ffa176c22f10f2))))) (q (q (q (q (w 0x188c30f8237004e 0x207c43b886b05da 0x2f6c3ef844910da 0x15641a28aa310ea) (w 0x21e4005891b00fe 0x2a82013c285045e 0x20840db8a830082 0xa142ac8581004e)) (q (w 0x2c48d807f0892 0x1bf443188708017 0x127c25087850d4a 0xb344368877129e) (w 0xfbc00585510996 0x193c44140278b42 0x21d2013c02710fe 0x9e013807f9d0e))) (q (q (w 0x21fc1668a2f00fd 0x9c005855108fe 0x23c4643819a80ff 0xcac223884515f6) (w 0x6e403f8b9f0b2a 0x21ec2ab88671232 0x21e4013832d066e 0x2082013c00b0aa2)) (q (w 0x21e419584650c7e 0x2c942d4407f9242 0x21f443d8c750fce 0x1ac443f86eb0b8a) (w 0x21dc1a787350c9e 0x155443e886f10da 0xe9c437836700fe 0x21e43c18749129e)))) (q (q (q (w 0x28e44398b2709f6 0xb3424e8e8710ea 0x1fc1f78c0a80ff 0x21d424e82cd129e) (w 0x11844ad407f9d0e 0x10d419f422f8862 0x1fe03f8882850b 0x9ae43782cd04d5)) (q (w 0x9ac49b83831bd1 0xb3424e8c4f02c2 0x213c03f8e8710ea 0x2dec1f8886e84d7) (w 0x12f40a0850f129e 0x9ac0ab879d1106 0x21d449082cd093a 0x27604e807f1d0e))) (q (q (w 0x1e741168c6301a9 0x13ac51783f110fe 0xb344a783e5164e 0x2d45a940d5893a) (w 0xfec243812f0dbe 0x1e74196805509f6 0xe0c49b83db07be 0x207c43b80d510de)) (q (w 0x213c1cf892110da 0x131c04e886b0ffe 0x2c9c03f83250642 0x1e14336874d13ae) (w 0xb342a8894f07ca 0x3567438875093a 0x2bc35884731a09 0x13b40778351002a)))))) (q (q (q (q (q (w 0x21cc34a87dd1cfe 0x253c4eb89fb01aa 0x1544593874d0f06 0x21b440f8877093a) (w 0xe7c7438875059a 0x27443587ff00fe 0x182c2d7887c802b 0x21bc16584d7063a)) (q (w 0x17c015802d0f3a 0x27ec4df80ef00ae 0xb3473f80550f06 0x14140638b6081ab) (w 0x28c06a86650cae 0x39fc52084ed014a 0x207c43b8b27129e 0x21d424e82cd10da))) (q (q (w 0x21ac3ff807f1d0e 0x5425e87bf013a 0x21cc6318920813b 0xe0c49b40c7813a) (w 0x193c43f8a2f10de 0x2f8c1ed40d5859a 0x1e741f8886f0706 0x253c1f280c701aa)) (q (w 0x5404e88730a1e 0x21d449082cd093a 0x220c427807f1d0e 0x1fe6548d2a802b) (w 0xb344378c5310e9 0x31e59888b6813b 0x363a06ace730f51 0x35ec47941418c9e)))) (q (q (q (w 0xb2e27c8d7e84d7 0x284c67d86410c21 0x1f9a176c241086a 0x194466d431d8b8a) (w 0xe0e2858c9a867f 0x61c0c2864f19b5 0x94c4f1439f8302 0x27947364253830e)) (q (w 0x13c4736880e8767 0x23fc44889e511d2 0xa8443c43b7873e 0x12f412b82950f9a) (w 0xa6c271863d091a 0xecc4078afd09d6 0x61c474856b0ade 0x23fc44887470d92))) (q (q (w 0x95e1cf89e50caa 0xa9463087db1a25 0x1f3447d815316ee 0x90c0e18b4319b2) (w 0x1b9443c8237047a 0x95c06f8a130e32 0x20e42af85690caa 0xb9c4f288e9114e)) (q (w 0x22443a386c9030a 0x54e1db88db073e 0x17145888b011ad1 0x23a445388390abe) (w 0xe7c47f821f13ca 0xd8443088ba8487 0x236c12188fb16ba 0x15a44078b9509e2))))) (q (q (q (q (w 0x22444f288e9064e 0xe7c47f87850dfa 0x95e73681870302 0x1b243a881530cc2) (w 0x6044f288f70e8e 0x25420a9c187030a 0x22441cf83279a9e 0x21e41208569030a)) (q (w 0x15ac2b48d451346 0x150a1dbc1531122 0xecc085829b148e 0x62c120830b0506) (w 0x15a44d1858510f2 0x20e42b5855f0ade 0x1e144d58153114e 0x2c7c31384fb120a))) (q (q (w 0x23ec5ef864d0b62 0x23fc44882e7076e 0x35144f288e9073e 0x268c12b88f682a7) (w 0x284412986611a8a 0x13c4364875111b6 0x15bc2b48bdf0e8e 0x23fc4f288e90ad6)) (q (w 0x61c0c082e7073e 0x94e0a98891030a 0x23ec4f18237064d 0xe7c2b4815304a6) (w 0x2d420a9c891030a 0x28bc2148bfd043e 0x229c41c855f1cd6 0x1d1c3a889e511d2)))) (q (q (q (w 0x2b22129c39f11fe 0x273c5e485ed0362 0x20e42af82431ad2 0x1d1c3a88b01114e) (w 0x23a41cf88ff0b8a 0xfd436d41b193ca 0x15045b282f308ba 0x6c45ef8a19164e)) (q (w 0x94c45d8c2f1602 0x229c41c855f0b8a 0x32dc4d583b308f2 0x6140c3818118b6) (w 0x1d4436489e511d2 0x39f447d87470eee 0x23fc0a9856d0ad2 0x253a0d8cd45073e))) (q (q (w 0x9840858bcf1c3e 0x20e42af83cb139e 0x6c433088ff114e 0x6140c084ff09f6) (w 0xe7c4f288e9030e 0x39f447d8b1f0766 0xe7c47f856d0ad2 0x36b2121cd4502a6)) (q (w 0xc0c5e0425387fe 0x29441ac89e310f2 0xecc62d8c9b089a 0x19342d882430c86) (w 0x13c428188db0fda 0xca42b7856909d6 0x23a445388390abe 0x54c1cf88ff13ca))))))) (q (q (q (q (q (w 0x61c0c281b10cc2 0x42c6d941538302 0x336c24f8b650c7a 0x1a943648777093a) (w 0x157c2b78747164e 0x23a445388390ad6 0x19841cf88ff13ca 0x6040c381850362)) (q (w 0x54e4f28e6d02a6 0x19c0c0caaf138d 0x2fec3aa4185931a 0xf841f2840f102a) (w 0x1c7c22841879026 0x61a0d8c3c5036a 0x1d344eb8489065a 0x284216880719ba))) (q (q (w 0x275c244832d1322 0x10b440386dd0e9a 0x162c54d41878142 0x104c4ba84690c7a) (w 0x12741968b2907ca 0x1d344eb84850912 0x201c2168e3d1026 0x193c51f424382a6)) (q (w 0x95c23d866a84af 0x54c4c6879507ca 0x275c244832d07c2 0x373c66e88130e9a) (w 0x28440c82b10486 0x6c44008807085a 0x373c0c341b18dba 0x272a0c3c0c10362)))) (q (q (q (w 0x11c3a683e313ae 0x1b746a28cd5141e 0x2842168807030e 0x6c61c88eb8830f) (w 0xf8c1c987551025 0x90c1f28b288487 0x90a12bc067102a 0x205412b8dcf12be)) (q (w 0x1b74640880b0922 0x26ec2a04243830e 0xf9408d87d709e6 0xf841b6803b008a) (w 0x10b46e7816107c6 0x37b440586dd0922 0x119c23580bd1902 0x95e0c384431012))) (q (q (w 0x124412b84131651 0x304a12bc1870dba 0x2fec0338d451c4a 0x124412b8243042e) (w 0x396a121c1870dba 0x95e0a9840b12ee 0xa0e0a989751651 0x2ab4141895f0495)) (q (w 0x11c022844f1026 0x320440583910726 0x1b741218257017a 0x1b7475c81870922) (w 0xf720c3c1870922 0xf8a121c06712ea 0xf942f7424b951a 0xa6c10b86b284af))))) (q (q (q (w 0x544141cb2f041a 0x3ae40b6816f00da 0x92c05e80a100aa 0x2b12125c3e3030e) (w 0x1e7c193c93101de 0x1e9c4e782df05a6 0x58423589d08653 0x39427589230242)) (q (w 0x54c21684d709a2 0x1641be41618176 0xc44098812d054a 0xb8c32686d112f6) (w 0x20c446c87c91116 0xb7c16981611142 0x5444e7416182a2 0xca41f0803b02c2))) (q (w 0x84410b82150522 0x290c1c88047008a 0xdb405e81511a8a 0x28421681870496) (w 0x2c3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312457168329756901889176383086632),(2,14794586003383372562438),(3,1026919682631073931),(4,9664806928),(5,986406528108871734),(9,93702598165047054264844328),(10,119309226369078),(11,59485062437019639940397353020015870024),(15,995415378846400626),(19,71032472395981558443851799),(36,936862535705043083),(38,85767141728284),(41,8412728721339046895761),(45,10470162465),(57,1117019163707261025),(58,564568665895151981096003018889),(63,8597209658031483486350),(67,29319808793396580555415574),(68,7248511035),(78,8855446074959027961910),(79,534854176828936409132123234440),(85,117659959230487),(93,347),(99,8265105228602035347534),(100,131953275027594),(103,129207851409579),(106,8264825971336050040848),(114,981886983817388059),(120,3579082724901046706193),(122,539769060099315557196938428422),(129,66498963705999737239085204),(130,544759510679549847462585925770),(132,29319808766374983864942618),(133,2292159902540046377448017102250018),(134,96768768688167),(138,4624946525520637617903571123183758),(139,11806974655902626807840),(142,104576326557677773400432651),(145,66497783078335928956305556),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,1288046537603203086),(155,1008892088638775327),(156,594281949282553203270517260367),(160,1121519466343170129),(162,1008885490629484575),(164,10470228001),(165,9150620991290315456666),(166,16644833313),(168,10201727009),(169,229),(174,1035949424760234190),(176,532377995367542049753011454094),(177,1130531),(182,1368202),(183,1400970),(184,102266997989527),(185,1859722),(186,14905419600110310195234),(187,1384586),(188,1417354),(189,1482890),(192,15033516065),(193,131953543487662),(194,123159195017249),(195,950373333110808606),(196,194621209362531),(199,1121511768218574962),(200,1324114368224616454),(205,1040455772025569454),(206,1053963273782313099),(207,126456052383911),(208,126456052433063),(209,1117021912754938010),(212,891425031278863905493223014470),(214,1441184320109928477),(216,120410416398475),(217,136351992635535),(218,102816619053134),(219,986403780672577675),(223,4243165518150721036314),(224,9150666051479267647654),(228,1342104577746755594),(229,1342130966025822218),(234,1277985),(235,12550758539),(239,10884029392041627942946),(240,136349911097375),(241,579424854020289055635369484460),(246,616563963442912835274760495218),(247,2028481140682278259793357674094618),(248,596757828733772546724802691217),(250,9187505471138766872729),(251,69823841746828046554751146),(255,1040455770481967273),(257,16108069005),(258,127005875323022),(259,1035907085977788447),(263,792729752825872427),(268,195611150781955346336275677201),(270,55010072661427373574668305),(277,16644177953),(279,517967839459205205),(280,8523413677836462268531),(289,68916594069877302636978315),(290,11289668611578937106450),(291,4317051569788667977746),(292,1117006519592149162),(293,64987548262641610400391319),(294,100617462112370),(295,102816485367922),(296,102816619585650),(297,1657386792527863825),(298,1414180314733232159),(299,1657439569421631536),(303,532377691032703401500782886926),(305,131953946189936),(307,8523229028602338467990),(308,103916131229862),(309,136354476015709),(310,616564265231618840321659682931),(313,1117016964818419826),(314,4462655047742850250367179798225035),(321,3712114287867477844847116018696206),(322,6937391256114866212516770131591240),(323,19275956097152655736831734754228559890),(325,14647165200672710262850),(326,70726329902555008782991400),(332,1121499123901980838),(342,4746648415922599919730864003055761),(345,75264635128894884081279129),(347,486439341250707488),(348,136353871749258),(353,71952335094390630085134960507564015639),(357,12765664862997775097882),(358,12214255649),(360,11437373169657520209951),(363,103916332548273),(372,2176968032515577339926),(373,1711431637256331309),(374,4243161012352003268634),(376,12765556771658379026443),(382,8855419042361449373723),(383,517972787932479526),(387,124807120396443),(389,2292177234606626555610944911048738),(397,1117021362931507255),(398,517976086736068650),(399,119861331779699),(403,27506087995559712257204246),(407,4243233072146943696927),(412,856757880895007686586643243027),(414,12027664488512367419398),(415,123707139129512),(422,579425459663930110100767072398),(426,7890565457472423925014783756255249),(430,127243279833567804797796360),(432,1058470170803470504),(433,131957033328807),(435,8670996655769617293516),(437,1049459124130234482),(443,454633859402235799525011484646539853447182),(447,12175328513094859710474),(448,12175328519691929477130),(449,1013430326775996573),(450,1058459725644292241),(459,1053962173599563979),(460,995415378242396303),(461,70730241085243671794761843),(469,72543814313632103021019278),(470,698121168188039223),(471,508960090381549647),(474,1067473522573025395),(479,1121523314097250473),(480,1819518574713471015),(485,4026990624),(486,1504246261309063238),(487,1504246261309063182),(488,1504246261309030414),(489,1504245711217672206),(490,32040223802813787805122570),(505,8375673092609590755485),(522,68917073739274662092333259),(524,1085492868750647441),(525,68917073739273562312286415),(527,52174511276858908223245567086349860904),(531,1080987069898670224),(532,12987016787981905813536),(539,826978101976098343806891646990),(541,6368961373795883989433495803322417),(542,12470404365078758055954),(543,1058470171944280203),(544,12470512453668838203410),(546,118211795902578),(547,120410819158130),(548,120410953375858),(551,119860996235379),(552,119861130453107),(559,1058448728716075162),(561,355801964828901393),(566,50583642456090),(567,8671010171516301705330),(570,39216688545572550453213186462837874828),(571,73752592536779443454320793),(573,1085492868750647503),(574,1062978719373934731),(576,1062178850905948235338357096462),(577,1540279456911474758),(578,1540279456911474710),(579,1540279456911376406),(580,1540278906820018198),(581,129361814882669232803545114),(594,123314123386405014953541657),(598,69521389070625237620080840),(601,8412728729038447386839),(602,123709622509772),(607,1026944424662892697),(609,8302025738900263403673),(610,1121521666105114777),(612,986404327072653426),(616,1558296054712647754),(617,1558296054712647706),(618,1558296054712582170),(619,1558295504352788506),(623,8117553800061971415155),(627,986403780672307293),(631,117269494288334069109948482),(638,67797767440828522424378892325744795677),(640,29319845736439718850330655),(644,16108052618),(651,68915708536074926610923634),(652,12987016787981636993041),(653,69823878811473873017741427),(655,63778184716348),(656,12618009843415447429145),(657,4549806655356813774617112663118893514687528970),(658,29319845686869884500394006),(659,12618090910408166268998),(660,57491443542417847953778846112267059206),(661,842272098110021662),(662,3813882065134531181969828853543102339344777250),(663,136355549864074),(664,571997215002210520882378014834),(665,15033663521),(670,1585320401323098192),(671,1585320401323098144),(672,1585320401323032608),(673,1585320401054597152),(674,927844338112880718),(676,571983612963129055019895357466),(680,1753174),(681,194621209395299),(682,15705333875),(683,129208120270962),(684,15705358563),(685,15436898419),(697,61057211016662830317445259),(699,1612345298024603689),(703,34156102444238196309221405),(707,1630431714076123171),(708,1040455772025577647),(712,1621353597059530792),(713,1080990919330308294),(718,616567892894588971334980010152),(719,1117024664621220008),(721,1414224295198384181),(723,409868250168680467),(727,58830449360938),(728,3547447),(729,424),(733,2213825479221526577166),(735,1058470170803388525),(740,2292182188483658255549408313933834),(741,72544219934816898037104779),(744,279807395206457740615961870370),(746,1085496717980573866),(747,8560329705974331457736),(748,8855504637145870639246),(749,131957302050988),(750,932341891634405515),(751,131957301805228),(753,194067560792096),(756,1010262439420710375717817466898),(757,72846304054465343981478002),(761,842269899086766219),(762,70730683825120790760251596),(763,129207784317098),(764,17594266599438),(765,1085494518957351078),(766,72846304045475188767637681),(767,2028471242300489109506482273075206),(768,8486344547104082747565),(769,481935193209544730),(770,70730204146717879035895949),(771,542281209391555010140188172302),(776,63779392602162),(778,8486484176836486152307),(779,134705409581170),(780,124808731189362),(781,134155586912370),(782,134155586650226),(783,134154512908402),(784,124258908258418),(788,1675403390463148084),(789,136905641074802),(790,136905640812658),(791,6863017556719449718934),(792,940943845724080294948726726754),(793,136355885252788),(796,12765556771658043711519),(802,86441553801713007995387935),(806,432),(811,14351864145614343323654),(812,103366643802269),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,3449143),(822,3514655),(823,3547451),(824,6973355699205608980554),(828,118477903405421912725274630),(829,56825306493165181198278796),(831,1062978720179241074),(833,47688082829932397457917331615655370778),(834,481935193277063238),(835,104580127140965141401460814),(837,1062974317032202355),(839,74955503988154381854113816),(840,74962256293718162583183475),(841,96218878451851),(843,8634058129426230091926),(844,14499591248083033849922),(845,9003029041347177382002),(846,8412701704137785655410),(847,117570471193471488694116358),(849,3186987),(850,53332488618016),(851,62126366646289),(852,3350827),(854,277328793864097631546246447120),(855,3186995),(856,14315123807345938333762),(857,2066251526631850164238),(858,4243016880121228558358),(859,427411269541433626037819477481425268195334),(860,986406529451376754),(861,30790016974870),(863,3514715),(864,13577312604388730839117),(866,72544220164525770350887084),(867,1130563),(871,557139214263188324893569794163),(872,3547457),(873,3187015),(874,131951059927073),(875,3219787),(876,343),(878,1130526),(879,15052993570294320398402),(880,15436169318),(882,32989308600346),(883,2068998919981883390543564107759622),(884,2332724718724998253256490438705158),(886,16107257968),(889,1612413468148555846),(890,1661872248266997774),(893,1585320400987529296),(894,3514703),(897,3187027),(898,3221487645),(900,10551929453568162258970),(901,57491484122092335728539755907505143818),(902,12765561280205473407007),(904,3514711),(908,32989308665882),(909,8486434621845811880075),(910,127008023109770),(912,2028478672963555933725056765018140),(913,32989040082969),(914,1277980),(917,8412701696994047139994),(918,1040449725382910150),(919,2031754),(921,15704604778),(922,1121523315976560841),(924,103915862761628),(926,3481959),(929,1121530463204868153),(930,123323641973908741550309414),(931,413),(932,3416427),(933,3481963),(934,420),(935,4198949041531298524770264944992278),(937,8633913992245169733770),(938,62129588273200),(939,1017928977057505394),(940,3023201),(941,103366643802266),(942,8412701699742960402574),(943,3416435),(944,3449203),(948,69823399137573463825432678),(949,35365286459720864111280180),(951,396364600662482975),(952,72544220164526320643596403),(953,27506272499040244306853919),(954,3948067152569081397327),(956,1080992019110232231),(957,1657386792460812368),(958,69819635528843985748090940),(959,3984933613069542883357),(961,416),(962,428),(963,173180866887740),(964,100949475365906288218857546),(965,10552181678238582693913),(966,1058466873409683661),(967,1026919683100868776),(969,78617229123606),(972,11812429963),(973,8744783628215493673102),(978,1058442681200550027),(985,15100739608),(987,827043686533867342118183862342),(988,1017933926604423282),(989,10201677848),(990,1121523865060548665),(1002,109412029935226482185691215),(1005,1193225992035504769351963476334033625973735442),(1006,517963990832963606),(1010,12415631392),(1011,517973337956999210),(1012,8296332496021207130562548075782162),(1018,60152597441130189938524208224497524815),(1021,12987016787981838319633),(1022,1013423729169260689),(1031,508960090381312032),(1035,508960089508675613),(1037,12322934001327489499150),(1038,114363102224523),(1040,12214943798),(1042,12483379258),(1043,4169450593402606714912),(1045,13825556558),(1046,932341891634380939),(1047,1117016966630621298),(1049,14630862938),(1051,1017928976990388338),(1054,8486515704233438339277),(1056,124259646742642),(1058,124259109585010),(1059,6775032974612055878588697816588305),(1060,1035927981665935533),(1062,23879015370781403396653070),(1064,37887237359087562859652910133361606792),(1066,123157785034785),(1067,1058472370967634059),(1068,32438948806682),(1069,17594266632214),(1070,8080646800015688802418),(1071,1040432130981044275),(1073,1504253408134668358),(1074,129206643695786),(1075,1058472919313989746),(1080,454634856505781752285016908601761049657410),(1088,13651108582383788711955),(1092,7896044216647773003834),(1100,62569475050789542951002254),(1111,70730241089747271422132338),(1121,1017933926738837618),(1123,8043744286519219970071),(1124,124259109257330),(1125,1666451723256750181),(1126,8634058125027579355278),(1128,2213861508018545573910),(1129,126034722989373092901904415),(1130,74962071826278524797993074),(1137,1117005966949474319),(1144,134702188298408),(1147,1035926881885814886),(1152,97863179329587),(1157,100949475365900790123454481),(1160,8043753311868605218931),(1162,8892389116448459006066),(1164,1058473471284658290),(1165,986407080079966322),(1166,9150643533480056963186),(1167,12322934001327489499206),(1170,1040450275608510671),(1171,1121496924475826326),(1172,3383583),(1173,3357573164581626568726),(1174,4543799548086983461980589080707103),(1175,1121520566459342962),(1176,10551947470165694996502),(1177,8671005662968670707854),(1178,614090803705735665615608791154),(1180,9150688574425945243852),(1181,2066251526631850197006),(1182,8634058125027579117706),(1183,8264979067335235330075),(1184,1062978720179503218),(1185,1026940026482163865),(1186,8154429267762761384050),(1187,8486484160886587252763),(1188,279803768687194748272108511246),(1189,3959816224),(1190,117570471175457090184601610),(1191,53332220182560),(1192,3959832618),(1193,62129588469840),(1194,579422437386274564424498511987),(1195,8338914727845095194738),(1196,1085496714557874315),(1197,63779392733266),(1198,3383611),(1199,1080943081916342302),(1200,8523422700980246069390),(1201,594245071879327059109264850984),(1202,129205167079578),(1203,1058466873409683663),(1204,11409670193),(1205,1017933926738862194),(1206,990912328974811250),(1207,616567892599378012461369319538),(1208,8412692695292820635790),(1209,837770147146154099),(1210,1026937277300465809),(1212,1035945575932575886),(1213,3547423),(1214,1058448728514674830),(1215,846779546565165170),(1216,101167352135703),(1217,108205613165563492789141574),(1218,10551947470165694996494),(1219,4206294548001371447310),(1220,8855495628300301713522),(1221,1121520564580032626),(1222,15033565217),(1223,1466506),(1225,282280554095039643588122443794),(1226,7785513052),(1227,118211527385238),(1228,6899902034917157068915),(1229,1062978716488294539),(1230,262466865186225991416331452422),(1231,3579078226248215167008),(1232,265738769112760346),(1233,1044962122311065775),(1234,6567554351181762887706),(1235,8855419053355559501905),(1236,62129588420650),(1237,3514721),(1238,194067829227552),(1239,3579078221850168655904),(1240,3481935),(1241,4280081524296276901920),(1242,1032514536947242088814227193882),(1243,9150602976892477169778),(1244,3383643),(1246,1062978718568669323),(1247,3416379),(1248,1292566082363932698),(1249,86322065391674),(1250,8892398125847945208020),(1251,15033516128),(1252,68917073721255864999002226),(1254,1040449725382910154),(1255,4026925088),(1256,1026944424327389391),(1257,63145347798261896322271409214503411743),(1258,126037084249175721389563930),(1259,3449175),(1260,26297162157928485549760526),(1261,1121523315976298665),(1262,1040432131183337622),(1263,3416445),(1264,986391134678147211),(1267,3221479453),(1268,103366643826827),(1269,12282151050),(1270,517972787932512298),(1271,208922041286716),(1272,1117016964482875506),(1273,1932087675817869326),(1274,3383631),(1275,71032952232058840738758770),(1276,436899196801646618),(1277,3416411),(1278,4219253764885110406635521900691482),(1279,968388282987126926),(1280,108203104070562660382826534),(1281,4868357728522676066372058765066266),(1282,14832607381),(1283,27808651527885493341773846),(1284,123159127375905),(1285,8670987649120252543115),(1286,279803768244540444497489870862),(1287,1040432130981970062),(1288,1099002568590942322),(1289,517946946456313882),(1290,6936818044912748806259),(1291,128653330300989),(1292,63779258589276),(1293,282280554095039643588122443799),(1294,3959881760),(1295,188030850195478),(1296,1163402),(1297,4169446099148760940561),(1298,1053905541636317214),(1299,1040432681274695830),(1300,8634112177563386011744),(1302,8707921672962785812686),(1303,508960090113040416),(1304,1558361475721682970),(1305,131953543487632),(1306,4243215057748501389391),(1307,3481969),(1308,53332421574688),(1309,123159933321309),(1310,131957301846188),(1311,1080987070167130256),(1312,409860003831472150),(1313,11745214602),(1314,6494024117452704669832),(1315,1121530463204606041),(1316,12987016787981636984849),(1317,128657893703713),(1318,8043600154838469697559),(1319,569521335145023207765188395208),(1320,1099002566443196530),(1321,1121511768487010418),(1322,1612380482732572742),(1323,8265127745504016564378),(1324,11807033183451094679607),(1325,1058472919582457970),(1326,8634058125577939419334),(1327,517946396431958042),(1328,129207784136843),(1329,129207784038539),(1330,8265118744350733107257),(1331,13651108582383788974135),(1332,1035941726299537547),(1333,131957301944492),(1334,1040455773166624934),(1335,1612398074918617126),(1336,103915594293390),(1337,96218677321870),(1338,11585073225236054728730),(1339,13355960682153647882282),(1340,11812552846),(1341,1711429987989159996),(1342,990912328303599755),(1343,1035946125889749142),(1344,1013428127551529110),(1345,986406527370879090),(1346,1657386792460615728),(1347,3449191),(1348,1080993118353334442),(1349,114363102093451),(1350,13892722831),(1351,48384350666774),(1352,8412710711340798935190),(1353,8412710711340798976150),(1355,2028466291749516060052333485178886),(1356,120410617782426),(1357,1080922741420982302),(1358,5050884560279532621497785340199026),(1359,594277112176988896339578585118),(1361,1026944424931451080),(1362,1540347076876484630),(1363,981897980947316763),(1364,29319698112917294823981078),(1365,104576031409769848825667615),(1366,842273747041992818),(1367,9261817889),(1368,53330340937759),(1369,119311374598343),(1370,119857237147681),(1371,932353984919879819),(1372,986407080079573106),(1373,8296213655892576140887563882840074),(1374,986406529921523826),(1375,932343540901822630),(1376,1121520564311597170),(1377,1017933376915914866),(1379,11812520078),(1380,1842027227269890082),(1381,481935743771099215),(1382,53332421525578),(1383,16617114724944771795730637837180223498),(1384,8634067138824709456076),(1385,1085494515534741673),(1386,7505387856700126030729720984199195),(1387,73752592532275843088703636),(1388,1630365194696540234),(1389,9150602974692983881842),(1390,4169432579004030124064),(1391,136129065463146919049809389030130734678022),(1392,27808651527870649867649046),(1393,134702725243050),(1394,96768768688283),(1395,10551893412126692392977),(1396,71032730812568866141888668),(1397,564565645462391544464620978314),(1398,515043509127709532471063355532),(1399,1040449725517127830),(1400,4169319978016350355473),(1401,153824247044126197521193770264095659122703),(1402,175933739204640),(1403,7707597932361278720592461202784322),(1404,1058472919582482546),(1406,175925820325920),(1407,12507189738243388162054),(1408,13577312604388663763017),(1409,1085496717980852429),(1410,13577312604388730871887),(1411,6863017558368448749683),(1412,71032878224385271357874344),(1413,1085494518957400233),(1414,8523382168583667310797),(1415,2028436574840827119644608366379039),(1416,1012669108237898796818969673760),(1417,100953275899579284265820174),(1418,16644128882),(1419,66496823744058005491163275),(1420,4169319978016350322705),(1421,100953275899617767240359950),(1422,127005874397233),(1423,63779258589244),(1424,1441278886632980512),(1425,4685689757999338961128292576649238),(1427,53332488683552),(1429,856727051368718100774339076155),(1430,12986944727088460570656),(1431,12349530250),(1433,8523413693780991590574),(1434,8670956105778502656114),(1435,13208332681419566997542),(1436,13355951674954057736271),(1437,119859250946191),(1438,8302025743848535433361),(1439,1441281085924638752),(1440,1666447868322136114),(1441,1121514516997619865),(1442,8486475169637500305608),(1443,1121523315976364201),(1444,1053928081825964123),(1445,8486466158589753508040),(1446,34156102421726247030218812),(1447,8265123183072328810526),(1449,123615100291544634567647238),(1450,1116995524207132786),(1451,8080642274973436698738),(1452,1080993118353596618),(1453,846779546564911218),(1455,68916852234211894783967389),(1456,193138594659002634868287946758),(1457,55617339480852335115362330),(1458,1711543786435682336),(1459,122407096840658888262115334),(1460,72544220078932086246981771),(1461,1044962122311327951),(1462,1950152650922614810),(1463,1026944424931295389),(1464,6863013051470286495859),(1465,1058473471284396146),(1466,1558295504352436253),(1468,1711431637659377756),(1470,113259361976353),(1471,856725237389638826925274415130),(1472,1085494518957662409),(1473,1121523315976626377),(1474,1058459725174284427),(1475,7505070978810781986970028349177906),(1476,842273197286178931),(1477,1121520566325100658),(1478,1040450275608436886),(1479,972895730301067417),(1480,8265132240304329556001),(1481,31738066224965565326655522),(1482,175925820260384),(1483,9150666047629633978400),(1484,12617969311018801094687),(1485,1058466873409249419),(1486,13208337187768711716937),(1487,1085496717980950733),(1488,31243321878943707634555287773012210295862385197087),(1489,986405979695562867),(1490,118761685434439),(1491,1630361895557636173),(1492,31738066224962816010682402),(1493,1441184319908610073),(1494,15348200029416728420384),(1495,287),(1496,1058466873409724530),(1497,30225285546889652440727562),(1498,8670956121169920614514),(1499,199027308986435),(1500,127008761258150),(1501,136355885252797),(1502,123616834470147793982201890),(1503,8117553798960580362354),(1505,8338910223695510675570),(1506,842269347316768798),(1507,1058460275534078091),(1508,3758489632),(1509,17044175241230),(1510,130306826453197),(1511,15089945614031377539106),(1512,571993588077137183757495582822),(1513,134702658117747),(1514,118761684885527),(1515,9187514494833447780466),(1516,1058442131310518411),(1517,1026942225773822109),(1518,62871780292669494613074056),(1519,62129588371516),(1520,72544293924472767756083348),(1522,129206173646957),(1523,8560329705972183711912),(1524,8338910223695779127410),(1525,12618090908207934595091),(1526,10551929453568162258958),(1527,1121521666105204940),(1528,102816485294234),(1529,131957099700254),(1530,65288746528717261354746001),(1531,1058448728514699406),(1532,108211921663782136115421222),(1533,131951059410974),(1534,13577312603838975057999),(1535,282280554205729115229634494482),(1536,554663031952743786333545431062),(1537,8412526042863006523531),(1538,114363101986891),(1539,517946396499173398),(1540,102266795655222),(1542,1085463728873414798),(1543,1058449279075868826),(1544,1085463729074946190),(1545,932356186829086859),(1546,1085481321395085451),(1547,1035927981598785678),(1548,262466865186225991416331493382),(1549,124807925784691),(1550,1085463728604979342),(1551,1044962122311000233),(1552,71032730812578761746538634),(1553,70730646877534465519370282),(1554,111230030850586753274085406),(1555,1040428282691272873),(1556,10551947455322220896270),(1557,69823878784447326914224270),(1558,11437499272096421175334),(1560,7464206541237453734074509424951330),(1561,118207567044679),(1562,123160135155913),(1563,113808983597131),(1564,1040432681274704047),(1565,72543814246066556087255072),(1566,10551893411576601034759),(1567,916146359274931756155043266610),(1568,1121523865061097589),(1569,129207784546474),(1570,12322888959833724805134),(1571,1022603762376443580140264611857),(1572,6715263423302984974367),(1573,123155772080189),(1574,1080966175620202523),(1576,19949416044135956002979846),(1578,12550791339),(1579,123313975794438577060413468),(1580,9529860139),(1582,8486322025807343861928),(1583,1040455773099507878),(1585,986388384489627702),(1586,8375664084311025746090),(1587,101716571013289),(1588,127008760971335),(1589,121510666354899),(1590,842269349196808334),(1591,1080977166776803345),(1592,12322906976431257542726),(1593,594282251809214597388112937128),(1594,8634112154473641828406),(1595,8855495628299160641650),(1597,121510666248348),(1598,1080992568462647392),(1599,101167351906442),(1600,1843230),(1601,96216999387166),(1602,1026944424327389329),(1604,990912328102027403),(1605,96768768655499),(1606,129758144512139),(1609,990912328639135900),(1610,1896078671618916402),(1611,8671005645374336917646),(1612,12765628834750780792858),(1614,1878051628255952970),(1615,119853277749278),(1616,104576326557677776622018591),(1617,8523233530552564129959),(1618,129208119345182),(1619,792729753094307879),(1622,1008926168667389982),(1623,614090803558139179633424580776),(1624,109412682432649),(1625,8855364996965891448886),(1626,65288783476248604570755208),(1628,66194370657973198062354454),(1630,13208386729564038815782),(1631,8670996655768945770638),(1632,981899631557959818),(1633,123159932780577),(1634,34156102444244794721402912),(1635,579425459663930110100766834826),(1636,12013887643),(1637,96768768565387),(1638,9150666051479267508390),(1639,62126433763345),(1641,12483526717),(1642,113811198697502),(1643,1053967119656853683),(1645,136351522848936),(1647,8634098664021563957402),(1649,13355924648408021327914),(1651,113260100714639),(1652,981897974974750798),(1654,119856431841313),(1655,6973675500414187045006),(1656,124806650757288),(1657,8412557571359201657000),(1658,1026919682631073959),(1660,30225396254380090508771338),(1661,517964540790104090),(1662,8043694750228364476572),(1664,1012654900665982928595003260938),(1665,990912328102273181),(1666,12765664862997775466522),(1667,12618036865563303231567),(1669,8855495622802609111210),(1670,68915671624569631903293594),(1671,6899906541816393212043),(1676,9150666051479267631279),(1677,1040432681274720431),(1678,8671010159969214849199),(1679,1117021358166696035),(1680,1035941169831927838),(1681,11437499272096421175318),(1682,4787230566592869173743951543910560),(1685,8412526041763293757582),(1686,8154447287659701821638),(1687,1080977166776803358),(1688,1053941280395296874),(1689,927840490828922958),(1690,16617195862012035674647215643683971087),(1691,8265123242997524987979),(1692,264946977058585753522872246294),(1693,15772016811),(1694,1008905284121591904),(1695,15503646887),(1696,114363102445583),(1698,174),(1699,10551974491763392094230),(1700,136901614280855),(1701,8744693534779314937998),(1702,111834013960417611940257874),(1704,1053921485226065969),(1706,247614909629780805311978291224),(1707,1080993118353318063),(1708,6863017558368784269427),(1710,289712427748052568062283882530),(1711,129206173704365),(1712,8080610766818475344011),(1714,1040432130981740587),(1715,777516413888008654013172457516),(1716,15052993577442286829634),(1717,11409866894),(1718,556754126814246795083136765732381461413922),(1719,455617246170844980279215652895),(1720,111829881547431942942285874),(1722,13892706443),(1723,16174686353),(1725,136354072371293),(1726,127558852821175),(1727,12765664863547799822362),(1728,1441182120080048145),(1730,1035927976699158551),(1731,113260167282749),(1732,117269494108169190139822114),(1733,14955417426364607916704153666395979791),(1734,126456052400270),(1735,1080987069696835665),(1736,103367400792108542871592982),(1737,371),(1738,1058442131310518414),(1739,842269349196734606),(1740,136351656902713),(1741,824254950418817166),(1742,1026919682631098536),(1743,68916815309192502525001883),(1744,34156139369260889183739936),(1745,981863890114289680),(1746,11806997156854105505824),(1747,8043627195683057139855),(1749,369),(1751,1058466323049865370),(1752,8633724794875492786192),(1754,1585320401255989280),(1755,6493974569610130817105),(1756,247617327739620402908436430882),(1758,8043618185727237677083),(1759,846853145309220564801958363154),(1760,66196547657538609962229900),(1761,282284485096417928274269052962),(1763,1008909131405549664),(1764,62870046285209169762017416),(1765,12987016787981905428497),(1766,12987016787981637378080),(1767,13892706334),(1768,1080992567254687822),(1769,1080962878159519856),(1770,111829881506892948957519927),(1771,1657386792460754961),(1772,1053962166686457949),(1774,8855274878243026100282),(1775,104576031436796394391986205),(1776,335),(1777,1026919682966642856),(1778,53332421509152),(1781,68915745429563624255717533),(1782,15033630753),(1783,981883686357368922),(1784,1116994968276426779),(1785,1117012566837813275),(1787,927827291655610446),(1788,1080949679992873053),(1789,114856808354500720858873916),(1790,136353402183835),(1792,66800715464475091397607563),(1795,1040450275608486038),(1797,104576326629737570555781146),(1798,7018293144695921571928420030791706),(1799,129207784521866),(1800,986402131472220343),(1803,74962256293718160435437736),(1804,1058472370632253579),(1805,1414162721943052317),(1806,1115127104275570395223909618900013957127421958),(1807,123314123386405015691821122),(1808,123314603015258981840576578),(1809,114363102445713),(1812,53331682918429),(1813,12684853386),(1814,463919145969901590),(1815,62126366654481),(1816,1080993117078151307),(1817,1058470171138973835),(1818,11141234737),(1819,126450683093025),(1823,16644964449),(1824,6752314571529672384654),(1825,55497419007054343473973257905663180870),(1826,96218408640561),(1827,62871558931738411075223692),(1828,131948912320545),(1829,1121499123834839191),(1830,203417369329699),(1831,1085463728873414795),(1832,129207784300683),(1834,1085468127255675049),(1835,1010265461218782103974638534688),(1836,596756014607177867081553363110),(1838,101711335620639),(1839,960756330244685100811729256480),(1840,120410617757789),(1841,104580717400684026562592794),(1842,102814739865633),(1843,1085496716705276043),(1844,109412029908202684592807978),(1845,508965588275159088),(1848,111230030895656834140217374),(1850,123159932805150),(1851,8265132239754171080737),(1852,8264934056631018258465),(1853,1008909131271200861),(1855,409860003831472142),(1856,3579078225698459222047),(1857,12322933991431280402446),(1859,15100985398),(1860,127005875388566),(1861,8523413693231168676015),(1862,1657386792527667271),(1863,113813212414094),(1865,8117288054694178029595),(1866,359),(1867,6368939089060312379133258705018920),(1868,1080943079432912926),(1870,129205166882954),(1872,12322906976431257542670),(1873,71334740861516985543000203),(1874,16644243489),(1875,1058459725174530187),(1876,8634112156672665083962),(1877,47834259308566),(1879,1058472920455176367),(1880,896341132625904374340834295882),(1881,1121524412870746278),(1883,963884131992952971),(1884,113813011087499),(1885,129207784562827),(1886,85771168260127),(1887,16711385121),(1889,70730425516595134570651674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456401 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b40b7828300d9 0x5440b080550082 0x92c05e81870142 0x1b45468a2080db) (w 0x19c1478d6a82c3 0x584023816100da 0x1cc47941618496 0x35ac10287790c7a)) (q (w 0x104c2068469091a 0x5841f0841112ea 0x114023806d00ce 0x58459781530496) (w 0x35143c98a4280db 0x1b3a0b0c1870142 0x27c41ed845109ba 0x271c00486510822))) (q (q (w 0x5cc4c7817b1d7a 0x58409a81470286 0x46a0b0c06d030e 0x22320c3c03b008a) (w 0x2b0a108c8d7064e 0x283c10a85590522 0x11c1c9806d08a2 0x61a036c1610082)) (q (w 0x1b46a2415982b2 0x90a036c1611d72 0x6c4036424382a6 0x55c58b406d82c2) (w 0x6c62088b3c82c3 0x2842a8842d1d55 0x1b60368491065a 0x205454d83ff1015)))) (q (q (q (w 0x30a125c8130f2a 0x25d4711428380da 0x54c14184450922 0xa9649c861c851f) (w 0xdb434484f11939 0x20cc0a285c10262 0x1ac0b78173138e 0x10b40508d4519aa)) (q (w 0x1422147c055051e 0xf8c1f0839308f6 0xa0c2228491051e 0xd54358428f82a6) (w 0x228441888d91116 0x368c33684f109fe 0x1a943c2894f08b6 0x17dc0bb8c5c864f))) (q (q (w 0x3abc38d8c550ab6 0x13c43a743299a8a 0x351475389c7104a 0x3a9c6a243298652) (w 0xca6194883306b3 0x263419483590db9 0x1244147806d0142 0xdb4338428f8506)) (q (w 0x16e42e082db0b86 0x2b8450380df104a 0x263c4e3883309e2 0x2840b786dd02e6) (w 0xa3c5c28181085a 0x1702147c2830922 0xe3c1ac816f02e6 0xa3e1418491051e))))) (q (q (q (q (w 0x1b744e38aaf0261 0xf8c16dc0a100aa 0xa0c24887850cda 0xca614184911d72) (w 0xb6c6a2816f0429 0xe440b687850cda 0x233410a42db8652 0xdb46e783e28653)) (q (w 0x1244404842d159a 0xd6640582db0506 0x17f403588cd1059 0x305a1bec5551666) (w 0x684035839f919a 0x216a1bec16d06fa 0x2ccc0d043b381ca 0x14cc1d941a19332))) (q (q (w 0xf8c02281610342 0x29741be8a3f00ce 0x1b4050816d017e 0xc94147855506b2) (w 0x1244488846708d6 0x68616d8283091a 0x61e09a81870a65 0x12446a2806b0651)) (q (w 0xa3c14181a105b6 0x1d341208c948653 0x1ccc37088250a9e 0x29b421683291042) (w 0xa3c2aa82830342 0x1541f1432980da 0xe741ac80a10bf2 0x12342488911064a)))) (q (q (q (w 0x60414782db0506 0x684536832914d2 0xa3c141806d0aaa 0xca630c82dc8343) (w 0x2f44023836916d6 0xdf6396857107c6 0x1ac01f83291665 0xf455b432986fa)) (q (w 0x6842468a690652 0xca603682830922 0xdf60508d410bf1 0x17e402a839f1a89) (w 0xd3c1938210873b 0x1ac609876906da 0x25d41ce8571085a 0x35140a9844507ca))) (q (q (w 0xb6c050832906fa 0x12440d08359051e 0x2632108c06d0506 0xa0c0d0844512ea) (w 0xcaa193c1530422 0x90c1c3803b1c8e 0xc9c4c6806780ce 0xa0c24881a1088a)) (q (w 0x1b41088135017e 0x25d403341a182a6 0x15449e406782a6 0x124405081450bf2) (w 0x6841ac828f05b6 0x1a449e41458506 0xb6c0d081451a8a 0x5161418491051e)))))) (q (q (q (q (q (w 0x335400481430bf1 0x686050805500d2 0x68449e841b07c1 0x54c0a282830922) (w 0x194c28441a19a8a 0x6860a281a10423 0x15543288691182d 0x11c4e8840f088a)) (q (w 0x3a9c0358c1307c2 0x12440a281a11a8a 0x1b60a9806d0506 0x31aa0a2c29b0525) (w 0x1d643fd41a189b2 0x25c2121c3ff150a 0xa0e0a9848f0962 0x47a147c44f003d))) (q (q (w 0xa3a027c04f1c02 0xcaa16dc3250a1e 0x54c4a1432782a6 0xcae0a98a928653) (w 0x2baa1acc15313a1 0x54c25f437d82a6 0xe7e0a988d4873b 0x2fba003c153000d)) (q (w 0x54c5ed43b382a6 0xf760a984c4876f 0x25821fdc1531269 0x54c3ae440b82a6) (w 0x106e0a9878e881b 0x11ea226c1531909 0x54c679445182a6 0x11a60a98d0c88cb)))) (q (q (q (w 0x1a72239c1531521 0x54c6cf447b82a6 0x123e0a98d9c891b 0x272225fc1530e55) (w 0x54c20a44c582a6 0x131e0a98516882b 0x2a8a26cc1530a61 0x54c5b744f382a6)) (q (w 0x7d60a981f48a0b 0x34aa20cc1530831 0x54c428450f82a6 0x14c60a98a4e8a2f) (w 0x2d7a2aec1531539 0x54c6f5455f82a6 0x14e0a980528ad3 0x25d22b5c1531bc5))) (q (q (w 0x54c156456d82a6 0x78e0a981e2855b 0x39622b7c15319e9 0x54c3cd45c182a6) (w 0x17de0a98c2a8bdb 0x11ba2fec153197d 0x54c1b3446f82a6 0x7b60a981ec86cf)) (q (w 0x17aa28dc1530a35 0x54c60145eb82a6 0x1d60a980748c17 0x12ca08ac1530229) (w 0x54c03f44b382a6 0x54e04b811880ff 0x11540498aff0881 0x18419b8e2d1d56))))) (q (q (q (q (w 0x24e2fc885b0052 0xf2c4e784611ab9 0xf42220cb1f17be 0x2fec187437786ee) (w 0x19065e2898c8c7f 0x198644f80b7143d 0x19ae492806d1c0d 0x19aa338c64f1161)) (q (w 0x2b34451467d8766 0x45c57e88848d2b 0x155c581846e822f 0xc5c18c8a668d3b) (w 0xc5c18a86388d9f 0xc9c2388bb08c73 0x155c48a8b9f1422 0x221432288a08db7))) (q (q (w 0x15406f897d0bfa 0xc5c18989d9025a 0x28429246eb816e 0x18e4401432b8656) (w 0x1cae32888a28e3f 0x1b3a396c803028e 0xf9471446cf9b26 0x1f8c4518a8b027a)) (q (w 0x36bc1db84f301fe 0x4f6224885d1762 0x228405dc0bb0c71 0x4f6442813d09e7) (w 0x4f431cc71b0d8d 0x18e209ec85304f6 0x13ca39dc85304f6 0x1cec279c88512ae)))) (q (q (q (w 0x4f613d813d0ab2 0x9ec2ac863909e5 0x26f436344f390a6 0x22841b38449179a) (w 0x13cc39d88850176 0x2ee4018853027a 0x4f63c286bf0e3d 0x1bac1b3cad91155)) (q (w 0x22b418c83150e5a 0x62c40188530ce2 0x1cf43a5857b1162 0x1984389870f12f6) (w 0xc4c05d889f1006 0x16ba05dc8a90632 0x355c4558bb70b92 0x15d4309858f0476))) (q (q (w 0x16cc54387610e96 0xc5418982bb0e9a 0xc5c00188a50632 0xe33888ad10a6) (w 0xc11dc6cf1109 0xe45480bb0ab6 0x26c448f872b1161 0x227418a83130b66)) (q (w 0xe33888ad0006 0x228205dc3910819 0x37c36384d701fa 0x117e18b831508be) (w 0x22ac2d9874b15b1 0xc6418a845f09e7 0x1e1435f8671115a 0x364c309445f90a6))))))) (q (q (q (q (q (q (w 0xc6422f82370b93 0x200a11dc23b062e 0x1c7c45089570cc2 0x155c3c286bf0e22) (w 0xc11d8c77110a 0x13cc13d867110a6 0x19c44568319062a 0x8ee1ca8a0a8007)) (q (w 0x247a22fc6511161 0xc5418984f39bc2 0x15bc57c88aa8c73 0xa5c7088ad9032e) (w 0x1f0c49382b1049a 0x28424184a31162 0x1d34755874b13ae 0xc6418a83130b66))) (q (q (w 0x21b422f88a3062e 0xac43e141978006 0x22c40c584a3052e 0x275c050857b0906) (w 0x16cc3a68eab0e7a 0x18e444e81971152 0x21b418b83190626 0x227c22f88a30006)) (q (w 0x18e62238b8a832f 0xd820cbc1971159 0x155c5a386c7072a 0xc4368449031e) (w 0x22146a387e28cc3 0x28459a8bb51006 0x117c4518a7f0d8e 0xd9c001886d0892)))) (q (q (q (w 0x25ec1e281970632 0x247c37b87490dfe 0x22b418a845f1146 0x19841b346718626) (w 0x1d240cb83190ce2 0x117c451891f0dee 0x22c418988ad062a 0x13ac1f2832a86cf)) (q (w 0xcac54586c68657 0x36bc06f8803028e 0x112422f88a312ce 0x19861b3889d032e) (w 0x14cc1958d6110a5 0x37c01b80f91006 0x1b1c1c8819d0d72 0x11241b3889d0cc2))) (q (q (w 0x193c22f88a3032e 0x194c34a41979162 0x65c4508317062a 0x194427988a28657) (w 0x22b418a8313036a 0x22c4001886d0656 0xd9e2ab8d188657 0x2284195813d1109)) (q (w 0xc642e4413d832e 0x214a0cbc13d062e 0x22c43e182b1144e 0x287c24180a10946) (w 0x21b418b8313113e 0xa64442432b8006 0x273c5e482bd0536 0x65c4518803028e))))) (q (q (q (q (w 0x1d34543857b0316 0xc4c18c800310da 0x84c42944839152 0x62c4588483042e) (w 0x216c54380550af6 0xc64189874d0bf2 0x22a44518803028e 0x2a1c4c144838142)) (q (w 0x120c0cb874d046e 0x21b418c83131152 0xdf427144838006 0x2843c9437d8712) (w 0x8dc0e189dd141e 0xc6418a81970b5e 0xc4368803028e 0x65e42984831146))) (q (q (w 0x29b41a38ea702e5 0x8b457387a08947 0x51c5138c390142 0x228c001886d1006) (w 0xa6c08b44f38906 0xc4c48f88ad09e6 0x228c4018147062a 0x45e0cb88ab10a6)) (q (w 0xcac08b84a31139 0x1b444bd89b10e22 0x184c3b387630eca 0x4f418b8319046e) (w 0x120c42981991146 0x65c455800310da 0x76c5918c8a822f 0x346c050829b0d8e)))) (q (q (q (w 0x200c0a3811713ba 0xc43681991146 0x65c455848310a6 0x39440b6400388be) (w 0x45e2ab819b10ce 0x19441fd8323073d 0x186c31088f10baa 0x219c48c81b90aae)) (q (w 0x19442ea83fa827b 0xc8c2228bc30ade 0x219c48c81b90aae 0xa920cbc117027a) (w 0x271424c85990522 0x4f40cb844b064e 0x155c33f8c4308de 0x4f608b891910ce))) (q (q (w 0x27142cf83211311 0xd841268ac1108a 0x155c09e80471282 0x45c43389190372) (w 0x45c0b68866822f 0x112c328839e822f 0x155c6218327068a 0xe4c4fb413d822e)) (q (w 0x5f4666859f02da 0x194c0cbc5570bbe 0x310c52d867f088a 0x19442ab813d0646) (w 0x165c60f891c8337 0x4f442285d511e2 0x19440cd85570c36 0xa4463988368373)))))) (q (q (q (q (q (w 0x5f424a8ccd0b3e 0x19fc0dc85df032e 0xc8c621846f14b6 0x19442ab813d108a) (w 0x5ec4f8413d8336 0x11c2ab8651131e 0x26220cbc13d1282 0x16d4192819b8ca6)) (q (w 0x2f9a0dcc13d032e 0xa962ab817f049a 0x2dcc1528ca306c1 0x5fc31742a58aae) (w 0xa941b1859f0382 0x5fc65741c18aae 0x7740e089f115b6 0xd24248816f1ca2))) (q (q (w 0xc9c2e98651073e 0x65c2da81170aae 0x66a0e0c1b9027a 0x4f40cb85b50642) (w 0x8261048d448337 0x16d40cd81c10bda 0xa960dc813d032e 0xc4e0bf859b0c65)) (q (w 0x1614189855d1999 0x2c0c1a382a50d36 0x6e40cd83270382 0x45c09e819703f2) (w 0x147456841178aae 0x17c076812e827b 0xc0518d00832f 0x66e1f984c68147)))) (q (q (q (w 0x6e657681fb0465 0x4fc0a280a111a1 0x2d0c3dd816d13d6 0xc1c36e8b551586) (w 0x94407b80fb01be 0x2f220a2c97f05be 0x125a0e0c2210286 0x15d4309832d085a)) (q (w 0x8ce285854a83f3 0x1392152c443064d 0x15451040ff81fe 0x31b45f8850e8627) (w 0x11ca0ecc1d917ee 0x2c2218ac51508ce 0x2704096431782fa 0xcae2ff84848633))) (q (q (w 0xfce16f86591895 0x1ea447786a71119 0x257c54f43fb9016 0x117e51c88748897) (w 0x5560aa85e31b95 0x11ce193846f1719 0x11bc23984450929 0x11ce0ed8d4488df)) (q (w 0x11bc621848382de 0x284205446f8aae 0x3a400886e6892f 0x216c75584a10052) (w 0xc21a87dd0bf2 0x5ac59b883a8947 0xd4c34244f382ca 0x1456001853509de))))) (q (q (q (q (w 0x76229ac003159d 0x2fb4384805501be 0x15be2b68bc68abb 0x1a422cbc45509a1) (w 0x1bb22cfc66b097a 0x6ac20f45b581fa 0x1b44337830f061a 0xf040c68662883f)) (q (w 0xc05b82d10512 0x29c09f86b48783 0x153c48745c98542 0x17564938e3e8ba7) (w 0xdda2f1c9ab0915 0xdde1f287850dfa 0x14c04180750101 0x15c20040758822))) (q (q (w 0xa2c4a68701032e 0x100600184ed09de 0x122f6c0030cb9 0xc33140058006) (w 0x197600186648c5f 0xa2a330c0031575 0xc358428b8006 0x199600186de8cc7)) (q (w 0x195a338c0030d31 0xc32d46578006 0x1a4600187e88cb7 0x1daa34ac00315ed) (w 0xc5d046998006 0x1ad600188708d63 0x1742363c0030e41 0xc5b345d18006)))) (q (q (q (w 0x1b7e0018b528d9f 0x14b2373c00318a1 0xc6b4452d8006 0x148e00185228dd7) (w 0x1a7a380c0031299 0xc6c5469f8006 0x129600184a48e1f 0x3872389c0030fb5)) (q (w 0xc587471f8006 0x1cae0018d548e43 0x3882396c0031c3d 0xc5b0473b8006) (w 0x42e001810a8e9f 0x13f23acc0031cad 0xc34144fd8006 0xc2e001830a8d07))) (q (q (w 0xd520f7c00303dd 0xc6dc43558006 0x1ade00186b68ebb 0x2b7a277c00309dd) (w 0xc14347638006 0xe0018092850f 0x2ab2049cc551a89 0x16d423d4145828a)) (q (w 0x2fc43058b568ecb 0x205407887b11a8a 0xdb41c884eb1182 0x1bb427484e31506) (w 0x3c622488ef0b6a 0x35144f08cef0eb5 0x13a43768a830082 0x13a622480f10706)))))))) (q (q (q (q (q (q (q (w 0x4ec27480df10b5 0x112407883830fe6 0x3c63b288150142 0x752274c651122d) (w 0x392447745b58a0a 0x6d453486ec8ecb 0x2b323b3c3c50cd6 0xd2c237890f06ea)) (q (w 0x230447780f111c2 0x13a424c842d0ece 0x7745f2476b892a 0xdb41b7890f0d2a) (w 0x1e0c5668acb13be 0x28e4278842d11fa 0x2384376876b069e 0x1d9c460876511de))) (q (q (w 0x1d9e07884e9092a 0x28e23b5c97d1a89 0x3c44708767093a 0x13a6274876511de) (w 0x1bb23b3cd750dd9 0x35141e281b50e36 0xa0c03586ec8e37 0x1c6c3358d45017e)) (q (w 0xa0e27483c5036a 0x195c27882df1cbd 0x3a403088ef0eb6 0x4b42fc865101be) (w 0x284470884311fa 0x19b414188151182 0x1b443c189df0f0a 0x1bb401280f10c9a)))) (q (q (q (w 0x19443b240f189d2 0x351448b80f10507 0xa3e1478c6a81e3 0x2bba09bc1371259) (w 0x2ea274c66b063e 0x194c4c640bb9aea 0x1d6e10b89ce8e37 0x1de66698d451996)) (q (w 0x52420880530101 0x1de409a853300b6 0x8d201bc03d006e 0xdc05d477996e2) (w 0x2ee035840c806f 0x351401b80f90722 0x3f405d8d44806f 0x21d201bc391006e))) (q (q (w 0x21f443587df0afe 0x202c71487d68177 0x5cc01b8e0e8723 0xf24243440d806e) (w 0x15fe22484e28793 0x35123c7cc3307a1 0x7ac373479b94e2 0x7ae1ba8ce30b52)) (q (w 0x32f23d0c7531a89 0x218c39647b19d2a 0xd441d385fe8f77 0x1f0e0f38bfe8f7f) (w 0x2fac38747c78356 0x260a3e6cd91066e 0x295410a47db8a9a 0x1f8e0ed8e510a9a))))) (q (q (q (q (w 0xb1a3edc7db15b5 0x216a3f4c2c5005e 0x19ea3f6c71904fe 0x154233dc60b012e) (w 0x201e05088038816 0x1032416c6570cbd 0x155c41b440d871e 0xad41ee80dc906f)) (q (w 0x213e15880d89073 0x9e2428c62b0c3d 0x33ea13cc0970552 0xfbc303485389d6) (w 0x21862e28da090bb 0x32d406b84b70185 0x7bc4e740d7812e 0x62c17f41ef85ea))) (q (q (w 0x21b606f812e90cf 0x21c619b89f30f09 0x2e4a23ec1db08f9 0x373412e887986b6) (w 0x1b24393830f0622 0x99e1338a2684bb 0xf9c1e783a30d49 0x195a442c7850dfa)) (q (w 0x184294489181d2 0x7cc12e4529825e 0x1d8a0f9c5f10bde 0xcec1e940a5814a) (w 0x1004294476380c2 0x13ba200c85b025e 0xf3c00883530cae 0x65c07484cf079a)))) (q (q (q (w 0x18432d8678879f 0x14a60cb89851262 0xf9c1f583ef0801 0x10063c286bf0cda) (w 0x1f2a33cc2251319 0x196c371489d8f66 0x1b8e0328d448cb7 0x12fa33cc6791a89)) (q (w 0xe346af489f8716 0x5cc4c789f0871b 0x228e1068d449143 0xf5e1ec83d70785) (w 0x23aa1ecc559105d 0x6ec2b548a59c6e 0x3514453c213042a 0x8a61148d449153))) (q (q (w 0x22ae2998c890301 0x19ea456c5731a89 0x70c52282c505be 0x19343378d450ae6) (w 0x12c42a81350482 0x37b400e85330302 0x1b8c03e4573931a 0x15cc16680bd132e)) (q (w 0xedc00e804b026a 0xdc4a2898d1bda 0x14cc0c080f91156 0x19ee3058d448ae7) (w 0x58408f809705ad 0xd7c69688ab8096 0xc9c00e807d00f6 0x1041c58dc10652)))))) (q (q (q (q (q (w 0x14cc6f681350096 0x6021c5c181131a 0x14cc2b9838b01f2 0x108428482ac8717) (w 0x1ecc25b854b082e 0x1b740a1813f0012 0x3512156c50b026a 0xbec2c180bd1092)) (q (w 0xda41af899705ae 0x113404b8425023e 0x110c0ac83b10076 0x12dc2a5819d09ca) (w 0x194c07c857f0aaa 0xdc2858b9b026a 0x6720acc38b055a 0x12c08d827508d6))) (q (q (w 0x3e45cd815902a2 0xe2c09a850b055a 0x1c9409d881882b3 0x752156c65104eb) (w 0x6f4011415982b2 0x3a92011c07d0102 0x8141a541bd8ca2 0x35a1b4c0bd0932)) (q (w 0x332c17d807704de 0x144404c81610d26 0x10c1b48d45089a 0x2640818161007a) (w 0x10740ac81350a22 0x6f420b84b5089a 0xb9c41240d783aa 0xc240868c2c86d3)))) (q (q (q (w 0x4362f78d45042e 0x170c32885bd0635 0xda416281c3021a 0x19343a885b10cde) (w 0x20941f282410e8e 0xae632882b8821b 0x35c22681731191 0xb3408686ec858b)) (q (w 0x330416284210572 0x2206bc15901ae 0x301a086c6dd0286 0x1ed215cca13060a) (w 0x35c162c1430ca2 0x39d426840d79902 0xdd437b89fb1556 0xc94227430598e2))) (q (q (w 0x2640b0818086d3 0x14cc1b48327062a 0xe2e6f680bd131a 0x60459d80430409) (w 0xc14525846f0716 0x564661885507ca 0xd7c1a5832d1412 0x10b406b8ded017a)) (q (w 0x330c1f28684860b 0x35c1968a0902b2 0x28b42c089728717 0xeec1c58a4b08de) (w 0x2f418284950652 0xd2c06b81591bda 0x106432a430586be 0x26346f684b1097a))))) (q (q (q (q (w 0xeec32784228717 0xfc0658e788763 0xee443281611156 0x28b4345864f0846) (w 0x14cc0258ded026a 0x12440c08837131a 0x564182814d0762 0xc1606b835f0696)) (q (w 0x11bc32783690845 0xd2c0a68305092a 0x35c0ac838b06be 0xc143428a4a860b) (w 0x28240ac8cc307ca 0xe2a182c32d01ae 0x1114249435f81ae 0x119c74982b886d3))) (q (q (w 0x4d424c84930142 0x10641c5c09906d2 0x12c6f68b8f059a 0x32d21d8c98d0a66) (w 0xee630580771a92 0xdd40cf867f1495 0x37c02184d70416 0x32c211811b0776)) (q (w 0xee403d801b003a 0x28246f6813500ca 0x35144c685330096 0x330c3c286bf029a) (w 0x6041d88ded171e 0x2444216849910aa 0x35c1af8493051e 0x12c1c58159060a)))) (q (q (q (w 0x21544c685330302 0xc141af8b8f059a 0x323206bc0d71bda 0x1cac2c683530de6) (w 0x170c5f985cf0a7a 0x1d3404489ab150e 0x327c0c0880d0f0a 0x31423c81471c92)) (q (w 0x37b433588a508a6 0xc1622288508417 0x284c16680bd109d 0xb9c12a8237060a) (w 0x3bc2998099026a 0x5346f68783137e 0x15b4194820b1016 0x215466184070826))) (q (q (w 0xf940ac8ded131a 0x1044162420b81ae 0x204a162c20b01ae 0x2fec3aa8d45137a) (w 0x2f8436a83e5058a 0xd6404c84090a0a 0x434201840f026a 0x35c208815100b6)) (q (w 0x1b424940d78416 0x1414105ca810682 0x16c25b82c58a96 0x54609a8151131a) (w 0x4d42a5820b0b69 0x602182c14d01ae 0x12ec25883270092 0xc1425b80d702a2))))))) (q (q (q (q (q (q (w 0x5fc0be82fa860b 0x12408280690372 0xc8428980511132 0x14425a82c480a3) (w 0xc146f681490ca6 0x35c0ac813502a2 0x1b141cc8d4a80a3 0x4162a58d2516b2)) (q (w 0x67c02587530191 0x20e08a807d0106 0x2f2c41980ef1049 0x1546a28c8300ca) (w 0xf4a041c1050106 0x3264718e831b62 0x324082ce511a89 0x2df436a8c81021a))) (q (q (w 0x28405e808319da 0xcb41b286fd0c2a 0xc8463d89110f0a 0x152c329853102ba) (w 0x35c0ac8135096e 0x5342ad8ea500a2 0x1f459d88aa8107 0x19ec04240c9810a)) (q (w 0x12c04b81158196 0x53425b854a82a3 0x1447528083003e 0x14606b8159026a) (w 0x58416b8b3b0101 0x542041c04b0206 0x12c0644151826a 0x46c0a884988193)))) (q (q (q (w 0x12f40c28b3b0696 0x604064801d0096 0x26346f681590a66 0x4d406b80510ca2) (w 0x8540c1808282a3 0x2e3c24c819f0196 0x22ac54580430696 0x6c00e81510102)) (q (w 0x37b425e81590192 0x14cc0c0804b0c9e 0x35c0288651131a 0x34c2ce4151826a) (w 0xc9c18a801b08e2 0x30d4256804917ba 0x14cc0ac818102a2 0x19446f684bd131a))) (q (q (w 0x144327813501ae 0x7c28d82ac8093 0x35c0ac81350a96 0x3512028c0490cd6) (w 0xd8c4b940d39c9e 0x2f45c782b104da 0x284c0aec2cd02a3 0x7c42a814d0c9e)) (q (w 0x14402481590cd6 0x21541738cc301de 0x247a0bfc05102b2 0x16f4395836d06a6) (w 0x170c2e786fd0c4a 0x1e1428f83af0386 0xb9c12089510112 0x39243be8a4b02ba))))) (q (q (q (q (w 0x2034405814d0c9e 0x215406282e702fe 0x7c2758a091986 0x12423c81590cd6) (w 0x9bc041415d80a2 0x113c04c80d90206 0x56409a80bd092a 0x6044c6853301ae)) (q (w 0x322041c15d00a2 0x26422784950196 0x14cc0c080d7026a 0x5640ae8051131a) (w 0x37c16f8a128193 0xb34064811b0206 0x21540ac81350106 0x263429981810096))) (q (q (w 0xda2041c15d00a2 0x35dc2ec40c995ae 0x36406483270786 0x7ec003827704de) (w 0x20452d801b003a 0x40c59d804300fa 0x35c09a811b030e 0x604025804902b2)) (q (w 0x574028898d0a66 0x4d408a40838106 0x26340c0804b01ae 0x1442998083012e) (w 0x2140dd80da8193 0x3a8c04040858036 0x21400382d70402 0x32424c8345064e)))) (q (q (q (w 0x12c02480d7026a 0x25c0ae898d0302 0x14429980830132 0xc9c0fe84748093) (w 0x20400d801d000e 0x1245c88b3b00fa 0x57404180970132 0x14cc4c681810096)) (q (w 0x35c0ac813500a2 0x14625e814c8093 0x37b2024c049096e 0x3722024c049037a) (w 0x60400e8abd0082 0x3ec2bf86b9076e 0x26342998ded026a 0x7c08f40818092))) (q (q (w 0x4d407b856f0096 0x22b429940838092 0x2fdc6a24085931a 0x1c04280410193) (w 0x20404182f905ee 0x60407b81dd131a 0x342a041c0490a66 0x7c17c83931cce)) (q (w 0x20c04c8e770232 0x2046f6813503ba 0x604025804901ee 0x22b2041c98d0a66) (w 0x1244c6818101ee 0xbdc08c40858a66 0x75c0c04097812e 0x26428b40cb8092)))))) (q (q (q (q (q (w 0x1ec1cb81bb0ada 0xc9a03dc01b00fa 0x7c04c80670682 0xbe408f8119009e) (w 0x214020807b000e 0x12c04180970196 0x4d4040818101ee 0x26342998ded0092)) (q (w 0x3dc0e982d8809f 0x14cc02482f90302 0x1460288dec80cf 0x14cc07b8b89009d) (w 0x2f45fa404f8092 0x26340338007009e 0x25c02881351bda 0x1246f6853301ee))) (q (q (w 0x60402481d7026a 0x1c0258180800f 0xcfa003c533131a 0x5dc0bd800702f2) (w 0x46c235844c809f 0x82c14740518a96 0x144282850b0a22 0x152c04c844c80a3)) (q (w 0xfc5c4406782c2 0x74105807d003e 0x2f403385470a0a 0x12c0288383092a) (w 0x13c024813501ee 0x351201fc007096e 0x1944115404f9332 0x2f146a24051800e)))) (q (q (q (w 0xfc3d9813f00cf 0x754003804900a2 0x216c5ea846c800f 0x17b43778380807f) (w 0x121c1a885428093 0x14627f86eb0e5a 0x1b7a03dc0df1971 0x4417f407d80c2)) (q (w 0xc42d74081801e 0x9041444083805e 0x2bc23f8690810b 0x1afc050848a812f) (w 0x2f66368d448133 0x3512065c2271a89 0xefc6a240d7839a 0x20c400188dc81b3))) (q (q (w 0x4661738722822b 0x3aac08dc2371201 0x5666078d44823f 0xc3a0aec1a31a89) (w 0x15746a2416185c6 0x17e438883c882ff 0x35120c1c94f0f0a 0xbe4263418583b2)) (q (w 0x64c6a241878336 0x20e041812e8337 0xcaa0cfcd1b1a89 0xd440088029074e) (w 0x216c2fc8b270e22 0x300446b8785151e 0x68e3ee883111b2 0x253c45c88290f7d))))) (q (q (q (q (w 0xa40088183164e 0x1c44242885b0bf2 0x6ee54781b98f0a 0x5ca0dec2e71641) (w 0x6546a241cd80ca 0x22dc0dc8486832b 0x6e63c28e2d0e22 0x6e445e818311d5)) (q (w 0x74e008874e8373 0x13ba0ecc75d0e45 0x149c1a882850da6 0x1e14593894f0e22) (w 0x7f67458d4483bb 0x2a3a105c7030cc5 0x3512136c1b91a42 0xc443842779822))) (q (q (w 0x341c374805f025e 0x275c4d8886307d6 0x2c9c4a780b512f6 0x38b4326874d0b66) (w 0x18bc3504285866e 0x10d444541918322 0x24fc46b428f8482 0xb16181843a855b)) (q (w 0x212118c2311c2d 0x218c3584085816e 0xbee21483ef066e 0x195c3a784ef1b95) (w 0x2bc05a865c8607 0x77425189f90e5a 0x207c142886e83bb 0xc1605b8877016e)))) (q (q (q (w 0x128a113c2270c01 0x204441d88dd1b0a 0x22f45178908862b 0x25c3dd84288657) (w 0x9b6182826c867f 0x15d432b85630cc5 0xde4622854f00c2 0xfbc17d886317d6)) (q (w 0x13cc21483370f12 0x1e9c353888a860b 0xb1457e43419012 0x26fc3a386c91296) (w 0x214c2a542c58f06 0x149c755849d024a 0x10d43c28711026a 0xd66282854a86a3))) (q (q (w 0x36f40ee811d1cfd 0x1e1435f887510d6 0x10d43c1875f1c9a 0x1c2425182ac823b) (w 0x232c726811d016e 0x1e143c1866d0ebe 0x383208ec551086a 0x229c51341dd8e12)) (q (w 0xd8e173844086bf 0x239c477837991da 0x89418b4383906a 0x39d41738bde862f) (w 0xe5e73a880e8717 0xe421ccc2b11871 0x238c5f643919a5e 0x15443c2866d1106))))))))) (q (q (q (q (q (q (q (q (w 0xd8c43f43b19032 0x21dc40f886b10fa 0x150400e8db68773 0x760ab84eb076e) (w 0x21ba1ddcdc30615 0x2312013c0b7004e 0xc46243c98852 0x4a201c84b121a)) (q (w 0x25c396401383be 0x154c32e8736812f 0x664133835e83bf 0x1a941e384d484cf) (w 0x15460e88e286bf 0x28402a8266880f 0x1e14336885b025e 0xd7a207cdf10813))) (q (q (w 0x1e14336812f09e2 0x27ec6f888f306bf 0x127442344138f06 0x53420988e4882f) (w 0x11bc0b882728827 0x16245dc83490aae 0x5c62ab81990bd6 0x2842dd8e450e5d)) (q (w 0x9ce0cc8549080e 0x106644182e714e9 0x104a20ec0a10a91 0x217c12a44138ca6) (w 0x24c434489bf1256 0x107607782e7083a 0x28405b846f0aa1 0x322c0b7820c8843)))) (q (q (q (w 0x125a211c22d0332 0x10246a2442580aa 0x107620e8d448877 0x39fa207c40f1a89) (w 0x109644d8a41084a 0x231421286530239 0x10962098571081e 0x3512221c9fd07c1)) (q (w 0x154403444d84ce 0x19b44c289310c8a 0x3bc44184190d86 0x104e20988c488cf) (w 0x5cc03588cd141d 0x1ae1a38d450b12 0x27ec4e384f10e19 0xdb402a89850d12))) (q (q (w 0x17d44e683e1070e 0x2844954387868e 0xca42228d9915de 0x1a741c3840508a2) (w 0x109444d86530cd6 0x23ca194c40f0826 0x3a0443a43879d02 0x15443298386880b)) (q (w 0xca647283291136 0xca619486530299 0x25ca067c0cf141d 0xfbc6f243878332) (w 0x104e443888d112e 0x87c212c7010cbd 0x290417182e10056 0x1c6442c87211cfe))))) (q (q (q (q (w 0x212c44189170482 0xd7a222c0ef1206 0xd7e07787850d7e 0xca42098451918a) (w 0x226a209c8e511e6 0x2314194840f088a 0x1b440de888a888b 0x1114472446b8c9a)) (q (w 0x30e45198d58888b 0x7046a2829b0332 0x6f2238c8970f3e 0x226c23ac64d0da2) (w 0x1216194891688ff 0x11fc22284671135 0x14d4755444591ca 0x15346a6822f0142))) (q (q (w 0x351400385510462 0x25ec462833905e2 0x1e1435f87110c9a 0x10d43c1875f1c9a) (w 0x232c1d180070aa2 0x33ec35f875f09ae 0x10d419487850f06 0x1c2a8889b01de)) (q (w 0xae2178c8e5088a 0x154405b889b01de 0xbc416688e5000e 0x53422242f1888a) (w 0x121e546807488cf 0xd6224bc79f0f82 0x110c1f0849d0686 0x35143da841100d2)))) (q (q (q (w 0x10d4026849701de 0x4ec0a18551026a 0xf142228007027e 0x1f22026c46705e2) (w 0x13455a8ced090e 0x4d409f82f108ce 0x9742f8404d888a 0xd9c6a2413f87de)) (q (w 0xbc6207846a84bb 0x197439b81891671 0x18448983750b4e 0x65c2c3889b1cfe) (w 0x1e0c3a4864d12f6 0x104c08b88e5118a 0x6260268571090a 0x200a1acc41d112d))) (q (q (w 0x290402a80a1016e 0xbc40c488831cfe 0x35120c4c8e51136 0x1d242d4854d1a32) (w 0x22543c183750b8a 0x221c42a8897022e 0xbc60c4804d0652 0xb9c02a8d650dc9)) (q (w 0xdd45558d450902 0x1c2a888c1121e 0xd9e3c286bf01de 0x231448987f51a89) (w 0x3041348152881f 0x99c30580430096 0x6641098753141e 0x1d2420783668097)))))) (q (q (q (q (q (w 0x134178825d0f06 0x34620a9c3290312 0x35140e6c04b039a 0x54c6618ced022e) (w 0x75400381350652 0x23ca0a9c189009a 0x245a109c04d022e 0x84c16682698636)) (q (w 0xca40c4814702a6 0x3514034804a82a7 0x7540038135131a 0x351471981808097) (w 0x54c02681170aae 0x51c479404d8312 0xd0c3028022822f 0x1a41f080751132))) (q (q (w 0x4d411584110ffa 0x54c026811703aa 0x283a011cd450312 0x2842fc80551a76) (w 0x1502026cd45070e 0x1d620a9c3e709fe 0x54c1518667094a 0x8f4109c68f0313)) (q (w 0xa8e38083548457 0x253c4bd86fd082d 0xec4178c64d0f0a 0x1684162432987e2) (w 0x12fa1a1c8831206 0x226a1aacb9b06fa 0x4fa026c04d0686 0x1e94397413f8ea2)))) (q (q (q (w 0x2cba1a1cd450f6a 0xb1444143679736 0x8c46a2437d9206 0x1340b88d448463) (w 0x1b7c0a9872c82e3 0x1d1c42d80610e4e 0x212c0c1c5f90306 0x15440b880271206)) (q (w 0x226c02680230db6 0x5c4026825c82e3 0x17c030871e84bb 0x1c842fc821b043e) (w 0x1b240b0813e8763 0x220c1d88916827f 0x9c0b0c9031096 0x5c412e89570aa2))) (q (q (w 0x226c02685570046 0x29841b5404d91e6 0x230c148898f16e6 0x23120b8c55708de) (w 0x1034011404d809a 0xdc397404d809a 0xdae329804c84bb 0x14221bec37d1135)) (q (w 0x11fc1be440f9736 0x6841cf437d8b42 0x6862ab850716b2 0xdac0d0823b0a11) (w 0x155c011804d02e2 0x58444d41a186fa 0x255c2a880270ca6 0x8c1be81a10aae))))) (q (q (q (q (w 0x8c20688c5009a 0x103a026c14d004f 0x4ec39286530a16 0x9e0268023004e) (w 0x334c4e78b1d0795 0x1fdc0708418809b 0x226c326866f02c3 0x16546be404d809a)) (q (w 0x2dc0c141a18aaa 0x240c425888311e6 0x154444d88c50477 0x9c2aa8b810342) (w 0x23cc1e489168343 0xedc0d087470e4e 0x5342758023009a 0xc8c5c08954809b))) (q (q (w 0x138c44f82a48343 0x12444b940f981f2 0x4c40508386854b 0xdb41e986ff12f6) (w 0xcb420382a509c2 0x9cc2c4819901be 0x155446282e71a8a 0x283c023875284e7)) (q (w 0x8c0268272808f 0x1cb43ac4273804e 0x3ac095866106d7 0x23cc21d818302a6) (w 0x1c9c481884b118a 0xdf63c2866d0e8e 0x9cc6a283490b11 0x9ce013889b0aaa)))) (q (q (q (w 0x8c13983210341 0x68602680270aaa 0xca20b0c1611135 0xa740e286ad00e2) (w 0x1c8457e89510356 0x226c44188f30482 0x23142f089031096 0x9c3a386c91226)) (q (w 0xfc417841a18342 0x9c2aa823084e7 0x3e439742f18342 0x2dc2a88499068a) (w 0x5841d8849d0142 0x226c4418917172e 0x19bc481884b118a 0x159458241618c9a))) (q (q (w 0xbc40b043298ac6 0x45c02680230342 0x45e12e8022809b 0x1320b0c16912a1) (w 0xfc4303404d822e 0x45e46287b511c6 0x112408b84231a89 0x226a0d0c8f30aa2)) (q (w 0x1340a681a106fa 0x8c12e86550046 0xb943f681ac8343 0x6b63a386c901c2) (w 0x15fc457803b0039 0x1fb452c80df0d72 0x112408b82e715fa 0x85c3a387270d92))))))) (q (q (q (q (q (q (w 0x2314481884b0e42 0x154200ec1ad0fee 0x134011801d0476 0x220c479889b029a) (w 0x7601388c50342 0x22432483a90d31 0x1d1c3bb82e70d4a 0x1a6417586668077)) (q (w 0x127c01d84ff00a2 0xa7c14e8cb90942 0x1c9c3bb871101be 0x1d1c3c2885b05d2) (w 0x97400e403b816e 0x2a0c3a9401d8046 0x1546a28199141e 0x13644384490c0e))) (q (q (w 0x216a08bc0b30261 0x17ac6a2407b80f6 0x17e403e885a8343 0x8ee329801c80fb) (w 0x8c601385550462 0x1b242858cd31641 0x2842fc42e58e8e 0x11c30c805513ba)) (q (w 0x346406f84e509c6 0xb946a281990812 0x8c400e80270ca6 0x7343da40238046) (w 0x35140ea8007026a 0x7401186530286 0xc6c7434023804e 0x74013823b122e)))) (q (q (q (w 0x15fc2a8401d8046 0x73603485f68047 0x235a118c41512d9 0x329c6a2423b9d86) (w 0x19d436b837e85cb 0xbc63a780630b4e 0x3bc34f88d90cbd 0x2bc1d18c188637)) (q (w 0xdf60068cfb1942 0x5521bfc05f025d 0x10fc4e341558442 0xdb42d3874e870f) (w 0xf1449e83e3004a 0x1144472439f80aa 0x1cba1d1c8f31136 0xe8c6a2855b087e))) (q (q (w 0x3bc0df43a3803a 0x10340dfc8e51af6 0x197a1e4c89b05ce 0xf2447943f18d3e) (w 0x274c12a43a38746 0x1b2c4ae89b913be 0x20921e4c2e70d92 0xdc2844407806e)) (q (w 0xbac115860e8813 0x16aa115c84b1206 0x1a3a175c1c50b9a 0x240c11581890c4e) (w 0x974462422b9096 0x1d8413d822b081f 0xb9c1e581ab0e9a 0xa8c356422b9296))))) (q (q (q (q (w 0x106414e80eb0cbe 0x6ac175822b1106 0x26ac3bb866f0e92 0x252c0df83cb0cda) (w 0x1d1c2a7864d0f06 0x212c48689130f0a 0x226c17385e11206 0x1baa0dfc01d0746)) (q (w 0x2c442e2822b9602 0x244c48b8a7b0547 0x1d44481884b121a 0x2bf40d587470eee) (w 0x1d1c36482e71296 0xe8c00e889b037e 0x8420dfc65311e6 0xd0a108cd451ca2))) (q (q (w 0x226c4a582170d4e 0x3a342ba4343922e 0x2e9c31286650b1a 0x153c5ef8b1f1622) (w 0x6ac1a189130b8a 0xf2c51b873d0e96 0x245c17385b31296 0x240c425890d1136)) (q (w 0x1c4a0dfc01d037e 0x216c38c808d047a 0xfbc1e784288687 0x21c409580028747) (w 0x15b44ff83268827 0x87c10d871e882b 0x2d8a20bc72100be 0x263c46144198536)))) (q (q (q (w 0x38fc4794423806e 0x18840ce898e8887 0x114621f816e888b 0x119e21484eb1761) (w 0x8b460687a502dd 0x261c02a88e31a8a 0xf14472865311e6 0x86c10f8000845b)) (q (w 0x1b2412a8b9504b2 0xc643448929137e 0x3bc173892b1262 0x11ae336848a8003) (w 0x9bc138815b0205 0x25a45ba8d6f0fee 0x1afc0ed8cdb085a 0x122c1898d9b14fe))) (q (q (w 0x4bc02a8d451b2a 0x1ed400080a108d6 0x8b448b844315e2 0x240c2d0801d04f6) (w 0x226c47280ef05ce 0x7e0df83c5003e 0x40e44187ed0795 0x2bf45ca808d0f8d)) (q (w 0x26fc36482550592 0x3bc17386891252 0x15041f28dfc82b7 0x9ac46980730e52) (w 0x194c116c8e511e6 0x1422137c89b05ce 0x8b426283df0726 0x2840ad812f00aa)))))) (q (q (q (q (q (w 0x231413789170002 0x240c0df85a1003e 0x2394077810304f6 0x600e889b05ce) (w 0xf2c0d580af0f85 0x252c42d86e50e32 0x40c13d80010aa2 0x226c47282e701de)) (q (w 0xf2a000c1bf1206 0x56e173801f8832 0x7c116c0ef11c9 0xfa137c89b05ce) (w 0xfe2788a39093a 0x343a7852910e5 0x1fb40b4808d0056 0x216c38c86e5025e))) (q (q (w 0x3664062822d043a 0x11e444d82e715fa 0x1b2448987850cda 0x613780010e8e) (w 0x1c244398e870809 0x42a8889b045a 0x613787850cda 0xf4c1d080310091)) (q (w 0xe541ec4049988a 0x15fc3fb872f0a1a 0x87606f84490d72 0xcdc09580b50091) (w 0x1e1437e88c50806 0x1cb2116c90d1096 0x22459386a50752 0x139402a84eb0cc2)))) (q (q (q (w 0x1684116838f0bfa 0x39c07580df0996 0x212c48187850cda 0x1984396422d91e6) (w 0x100c0a98d070256 0x19b43a38727118a 0x212c48187850e22 0x10b412e88f3121a)) (q (w 0x8b42ac87b9105e 0x154407580df0996 0x103a116c0e1043a 0x142c272836d0826) (w 0x212c48687f7045a 0x8742a880df0996 0x1594323421d81c2 0x7410e422d8ace))) (q (q (w 0x87644d8001037e 0x9640d581e70425 0x1b2439382c7172a 0xc643448929137e) (w 0x240c173812d11a2 0x28453f42139096 0x112413d83c50426 0x27bc5d84213881e)) (q (w 0x230c30f85590c46 0x26fc4ef82c7046e 0xf1453f426f8892 0x9c411888c484e3) (w 0x4b40508ab90966 0x84c479826f0d12 0x264a109c44905ce 0x2bc12c81e7045a))))) (q (q (q (q (w 0x1c6437281ab0eee 0x252c3a383cb10b6 0xb9c10e82130aa2 0x6fc00e827b1136) (w 0x24438740018002 0x40a048c6bb0bf2 0x444d82e7043a 0x40e341812e8003)) (q (w 0xa5c12681930835 0x5340004193852a 0x24346c888e4829b 0x1c442a88125154e) (w 0xdda0dfc0070f0a 0x28d41a8845b0252 0xcdc67d8d910672 0x212c48688e5118a))) (q (q (w 0x1afc388866d0aa2 0x1d343b088cb0f0a 0x5340df8213800e 0x2d2a0dfc01d0002) (w 0x1044275836d0986 0x23943da8cfb1a0a 0x1afc2a881351d4a 0x6fc6f980070f0a)) (q (w 0x5340008143003a 0x8762e386c0837f 0xf32118c01d1219 0xcdc26b887115e6) (w 0x170c123864684df 0x244c75585bd016e 0x9bc1b68375099a 0x1d1c3bb8339066e)))) (q (q (q (w 0x1afc38886fd0cda 0x13dc42589030f0a 0x1a4434424789ea 0x269412388c500ea) (w 0x95437282370386 0x37cc329891705ce 0x4d444d8ea50f6a 0x6fc0ea81430aa2)) (q (w 0x19343378231029a 0x1a64728001000e 0x17a203ac21d0cc9 0x122402f80950cba) (w 0x1c443368133187a 0x49455284e2812b 0x50e003855101be 0x182439d8b1f050d))) (q (q (w 0x122402f865d0862 0x2fac3368133187a 0x8ca099c7850e22 0x21c41f2836d09be) (w 0x1c640998129188a 0x194c19b89170286 0x78446282e70a16 0x240c425890d1136)) (q (w 0x1a42658551026a 0x1c3c287110dfa 0x4a60a6801d0002 0x28405b87db0599) (w 0x50c38c8237012a 0x231409482e7066e 0x1544425890d1136 0x2a1c3c287110996)))))))) (q (q (q (q (q (q (w 0x142c00e80070e9a 0x534000813b0e4a 0x6034825d00d2 0x1c1c37c89d71b7d) (w 0x49c07386df0092 0x1c2a88337024a 0x256327800080d3 0x230442188fd0801)) (q (w 0x105a092c9a705fa 0x21d41d88e7f001a 0x239c45b88d711de 0x123a093c88d106a) (w 0x36ac194412983a2 0x50e1f783588267 0x33a417383c91641 0x50e4d38143110e))) (q (q (w 0x536446841d11ad 0x4a20dfc21f0621 0x225461c820d0556 0x166c2f8877b042e) (w 0x4c2094c1990b16 0x3ac36f80a300c2 0x3794173888a83c3 0x8363a386c91642)) (q (w 0x9520a1c14d0286 0xfbc33788870482 0x32cc4d381250c9a 0x21fc1738a12824b) (w 0x222a10ec2fd112e 0x26e451842319bca 0x28400a8727092a 0x21c50985510a82)))) (q (q (q (w 0x8ce0778e8109e2 0x86c059829d0635 0x1c841d883cb043e 0x8cc41888731426) (w 0x91e118813305ce 0x91c45a82e70465 0x49c092821d0462 0x221a092c0950286)) (q (w 0x269c20e81279bba 0xd6c3bd87b68287 0x8ce36b867106a6 0x2540a681430419) (w 0x2304674880e8287 0x5364d3812706be 0x45a0dfc29f037d 0x5346f2411780c2))) (q (q (w 0x236441883b0829b 0x237a106c88b11c2 0x20c4106842106c6 0x222c470887311b2) (w 0x254092814d116a 0x10841bc420d8286 0x235c47788751482 0x834446883511ce)) (q (w 0x49604a81250286 0x1220a1c0a10bc5 0x48c07240498dfa 0x49c6f240e581be) (w 0x8361a7834a8247 0xfbc2148143010d 0x48c077803e810f 0x169c0cb8656848f))))) (q (q (q (q (w 0xdd433685150676 0x1e144a786850d4a 0x224c4438127112a 0x91a12ec88f1046) (w 0x1cb42934247812a 0x2bc1be85350cba 0x27e4276802d001a 0x14046508a411cfe)) (q (w 0x1c442d0812301de 0x1d8472687850d7e 0x149a137c4350e9a 0x1994396832b0666) (w 0xb400680af0cba 0x290473f89f909da 0x97407785011942 0x1d844658e4d04de))) (q (q (w 0x1e143a687110d7e 0x4941238551086a 0x1a4403e4247812a 0x624254852306a6) (w 0x86c38a80eb01ce 0x54c119801f043e 0x20c4173894b15fa 0x253c352845b11b2)) (q (w 0xbec2d087850dfa 0x1d4439386c90b42 0x1e1438886fd0e8e 0x162c3de425d9062) (w 0xb9c4a98b1f15fa 0x1544250830484df 0x97413788de84e3 0x1d1c4a786c9093a)))) (q (q (q (w 0x23744d388b511c2 0x409282471116 0x2c4c0984247812a 0x1c9c4fa873112f6) (w 0x14240ed896884bb 0x234c02a86cb172a 0x48c6a282e7130e 0x78a143c247012a)) (q (w 0x34e2164c60b0d26 0x3bc4878b2b0132 0x3bc17384f1010e 0x96450d40878246) (w 0x19bc57e893104aa 0x87c10d86d112f6 0x374453d82b70f02 0x230445c8ce905ce))) (q (q (w 0x48c13d8087117e 0x21e1238095050e 0x85c2e1899b1065 0x1b444ef8b950c96) (w 0xb9c21487310e52 0x1944b48adc8133 0x18f40b9858b03b6 0xa2a091c62d0556)) (q (w 0x26c437783d10662 0x4c4506868d0702 0x36546cd850e83b7 0x48c0ed805504b3) (w 0x168446c8b190f4e 0x2943e4412385ce 0x97430c8dcd0baa 0x48c050812b04be)))))) (q (q (q (q (q (w 0x3ac47088d91062 0x27d40f08522814b 0x1f24398872712f6 0x29424e84bd1b9a) (w 0x238446c883101d6 0x940b940a58b42 0x83435a41238246 0x1264245832d0dfa)) (q (w 0x236446e81230142 0x13ec27f82e70b42 0x2aa2091c8b50132 0x48c24e8dcd0286) (w 0xb9c4d388dd014a 0x238404c84fb09fe 0x39444194099916a 0x4ac02440998132))) (q (q (w 0x7c19b80af016a 0x154408a82e70f0a 0x351444585a10132 0x12646e8831116a) (w 0x236447083631115 0x402488df1062 0x49404a8247010e 0xab40ad888c8093)) (q (w 0x49c11840498092 0x231c20b8b1a810f 0x2cc24e86fd0142 0x23844a787850762) (w 0x23644d388b510e6 0x254043814d1062 0xb0c57e40998092 0x39fc364805f0e02)))) (q (q (q (w 0x21d43a3864d1482 0x239c45b88d7055a 0x12404c888d106a 0x322c6af85ca8093) (w 0xa9441283bf072a 0x442e8d450332 0x11445074099912e 0x26402a8d45019e)) (q (w 0x2660248095110e 0x1624094832d0de9 0x33e6a280a59346 0xa9402184e710c1) (w 0x283c02387530b16 0x35140cc89a30b12 0x22542aa80cf00aa 0x225c44380010132))) (q (q (w 0x2660248095024e 0x334c59781571155 0x351459082b10732 0x1b2406f84eb1112) (w 0x10ec23886a5129e 0x49c00080990e8e 0x5c40264099812a 0x33e2ab81fc809b)) (q (w 0x346c4ee82b10991 0x296052885d0c32 0x317c66f862d04f1 0x10c16482df19a6) (w 0x1d4c3cf88270182 0x99c50780471c6a 0x664052805500ba 0x33c44a85c5110e))))) (q (q (w 0x225c0008127009a 0x12404c8d45012a 0x13608187f28087 0x13202ecb5909c9) (w 0x23f44218c4d1bf2 0x1b240de8042809b 0x1b7c1b540438e8e 0x23f40c18153016a)) (w 0x189c08540999086 0x12e426c40a589f6 0x67c3210646 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,2312449737668424247267662166745110),(2,1805962143481282566),(3,1761313),(4,9664806928),(5,986406528108871734),(9,51509653890049997393332488773183012898),(10,119309226369078),(11,59485062437019639940397353020015870024),(14,136354945515551),(15,6751778579393078878234),(17,990912324880449622),(19,1117021915707818015),(27,14698537099),(29,298106297092147473963351971644373475786783),(31,7932536850888888934426),(33,571996005596640434748028878879),(35,579425761341856577561457639566),(36,8265123243002826063903),(37,70730683852137989001371681),(38,4868238865723254535734253131653134),(39,842273196212314227),(40,8276094731444385803449840840212502),(41,1013423727491358865),(45,10470162465),(46,8855495625552529277082),(51,102814068252702),(52,155186373676203131736270024878639024398342),(53,8634116677871190270135),(54,14161666199),(57,1117019163707261025),(58,8276134276314898048627195379351624),(61,66192267688615845080326166),(62,123615579906890551083130902),(63,1049437680969285774),(64,517972787932028935),(65,86442144147048117584379915),(66,93695994163116321102151711),(67,72543592885137672176615456),(68,7248511035),(72,122514779394514645811241173380281888104470),(73,1532075),(74,16174759967),(75,454633859523935209813773013425043617865751),(76,58490899870169063269809379961299263515),(78,8855446074959027961910),(79,534854176828936409132123234440),(81,15089589791725851959306),(82,2373326683992125266893367876657186),(85,117659959230487),(93,4746638500613856659113568155123743),(94,102815948292238),(99,8265105228602035347534),(100,129205167005838),(101,16174686381),(103,9187519000632232583282),(105,132502560841867),(106,8264825971336050040848),(107,12550774955),(108,136904701427881),(114,544759510605735849569378623515),(120,1080982120619196528),(122,539769060099315557196938428422),(124,8117553798961519894667),(127,8117553791813754781834),(130,15772434571),(132,29319808766374983864942618),(133,279804675603033005058632851490),(134,9664806945),(138,4665493985154719288114523450630166),(139,10551893424771143294983),(140,32439284269081),(141,6644457523),(142,304929226564942226107159912208006857883679),(143,445904196563525654),(147,8855364999164914704442),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,62129185759311),(155,554663030772336848386302378015),(156,594281949282553203270517260367),(158,579423646312085170754906849436),(159,8356632561984554134948547716726816),(160,1121519466343170129),(162,842273747042017394),(164,10470228001),(165,9150620991290315456666),(168,616566683083258070679520747635),(169,1585320400450592800),(170,508960090381287441),(172,129205234262170),(173,824191169549557786),(174,136355213959322),(176,3959767075),(177,1130531),(182,1368202),(183,1400970),(185,1859722),(186,14905419600110310195234),(187,1384586),(188,1417354),(189,1482890),(191,86446866914381592246091807),(192,15033516065),(193,2028481147029839834080958077984790),(194,129205166882958),(195,68613440133636077340803186),(196,58488060295680909584238072413102014489),(199,1121511768218574962),(200,30829084315358019092299782),(201,6789226074075735179378),(202,15503532199),(203,10551947481160811274251),(205,12282306727),(206,1053963273782313099),(207,127005942538418),(208,1085494516138827890),(209,4543799557756877097648252462030870),(212,891425031278863905493223014470),(214,265742616732360733),(216,8302025743848468324497),(217,136351992635535),(218,102816619053134),(219,986403780672577675),(220,569520125517628268653828104214),(221,62263258774868300262531094),(223,1441214006856851488),(224,62126165319697),(228,1342104577746755594),(229,1342130966025822218),(230,8523382166934332498065),(233,23576673073276019672211466),(234,1277985),(235,12550758539),(236,2028481148842970291074770065948697),(238,470998320466051795553780915749505871372314),(239,34458297014635613919461382),(241,70729023460508926341406892),(245,7342497225312352008643820904333318),(246,75264155662188648540119154),(247,3689785682599610654746),(248,596757828733772546724802691217),(249,560846487465677548217850864178905628295200),(250,1121498023584948377),(251,69823841746828046554751146),(252,61484056442545548688442607980019204146),(255,1040455770481967273),(257,16108069005),(258,127005875323022),(259,1035907085977788447),(260,11476983951),(261,1526775254897754184),(263,792729752825872427),(264,15772434657),(265,5030607102133806601609147729567770),(268,195611150781955346336275677201),(270,72543592795063481814351903),(275,8892366574258851537069),(276,11879653521),(277,1010270297401725456251433525341),(278,25502195772),(279,517967839459205205),(280,8043618138999738548256),(281,534985032062125982989581180713570436505676),(285,70730425570698803507068954),(289,34156102444244242884984849),(290,11289668611578937106450),(292,1117006519592149162),(293,8855491120848356311070),(294,100617462112370),(295,102816485367922),(296,102816619585650),(297,1657386792527863825),(298,1414180314733232159),(299,1657439569421631536),(300,8670793972343089799310),(305,131953946189936),(308,1117024664688214071),(309,136354476015709),(310,313097000129772387317707711285432796053535),(311,792356888744416792031225405472),(312,17979777379814286993884975295287106459561081956943662707638303),(313,7932536844291819167761),(314,16644276257),(315,132502762373262),(321,136905304703009),(322,19109741775214669350266416369177460767),(326,70726329902555008782991400),(327,65893319875754501448589363),(332,1121499123901980838),(337,500914421623534753620338289691009459961888),(342,8265123232001669980187),(345,75264635128894884081279129),(347,486439341250707488),(348,4243016879569996300310),(354,4243228573493239406624),(356,70729023460508926274052235),(357,12765664862997775097882),(358,12214255649),(360,11437373169657520209951),(363,103916332548273),(365,8154429270511809306781),(370,96768432914471),(372,2176968032515577339926),(373,1630361895557357613),(374,4243161012352003268634),(376,144294845125146088174376983191501622296582),(382,8855419042361449373723),(383,517972787932479526),(385,32154296149512646684405254918499236385674999447558),(387,124807120396443),(389,279806791333785190817610465314),(393,1130511),(394,4665494005707380626330798604795936),(395,8671005642625088069777),(396,18136064199188913963876374),(398,517976086736068650),(399,119861331779699),(403,14228750536),(404,1657386792058101839),(405,72544035606949261717733408),(407,4243233072146943696927),(412,856757880895007686586643243027),(414,12027664488512367419398),(415,263428181193132162911201778867074000165797877665488919),(416,981886983012753498),(417,19109822904841900322993826641530314778),(422,579425459663930110100767072398),(426,581898317464849825274986209434),(430,127243279833567804797796360),(432,1058470170803470504),(433,34458555305117729507524640),(435,8670960626970383540381),(436,972895731307823218),(444,4746638478850646003157144701255712),(447,10551893412126692425739),(449,72544183261973241689235488),(450,1058459725644292241),(451,8670987651319275577440),(453,8265123191870233993246),(454,1058458624253599883),(456,72543814246050064016605214),(459,67707889187795459314548766),(460,9187518980838405824665),(461,70730241085243671794761843),(462,123709622419609),(463,318540521099832580475024968606526308737030),(465,32156760635029823946020915162649754534525299580955),(469,72543814313632103021019278),(470,698121168188039223),(471,508960090381549647),(472,2292159897098957734867316498489366),(473,136903762043084),(474,1067473522573025395),(475,121510733349021),(476,72544183090873840452419616),(477,2312474501910114107491277431275554),(480,421969577030705656456758333513648002187274),(485,4026990624),(487,30512035821975053840924863109280808301809214152731),(490,32040223802813787805122570),(491,71334740857013389673750668),(494,136903761952921),(504,2028387053007461865898507810070534),(505,1008909132613025853),(509,1080987068354658400),(515,120410416300090),(516,131957167710415),(517,1040449725315334286),(518,15772377295),(522,7933054828629254611086),(523,18777373877034661764033056755624828934),(525,98968060395688),(527,8782565638935489725668479102959648),(529,1017933926739075186),(530,2028377149487147582856308617043978),(531,1080987069898670224),(532,12987016787981905813536),(539,826978101976098343806891646990),(542,12470404365078758055954),(543,1058470171944280203),(544,34458555305117729574633504),(545,16644964576),(546,8634094160972833505394),(547,120410819158130),(548,120410953375858),(549,72543592795042589884809246),(550,127005875159182),(551,119860996235379),(559,8264961050187745640480),(561,355801964828901393),(562,842273747646120104),(563,7139990078500473355283763900833824),(564,6899906535768945041562),(566,50583642456090),(569,15771984011),(570,127005874413600),(571,73752592536779443454320793),(573,986406526230118514),(574,1062978719373975691),(577,1925291),(580,1540278906820018198),(582,8043591158639566749851),(583,98967590625448),(593,19109721485375612037220243545558081558),(594,15052993577442018426905),(616,1558296054712647754),(617,1558296054712647706),(620,69823546729544850863652978),(627,986403780672307293),(628,8523377664983972364403),(633,1612415116274950179),(638,8276094658304262991257186722897949),(644,16108052618),(647,810744151738220686),(650,960673812940915499691307376719),(652,12987016787981636993041),(655,63778184716348),(656,12618009843415447429145),(658,29319845686869884500394006),(661,842272098110021662),(662,465561775529117575924051373723523234783266),(663,136355549864074),(665,15033663521),(671,1585320401323098144),(672,1585320401323032608),(673,1585320401054597152),(674,927844338112880718),(680,1753174),(682,15705333875),(683,129208120270962),(684,15705358563),(685,15436898419),(687,8080516178031825715357),(692,6973711529761297465501),(693,98967926169768),(694,116562259992721),(699,1612345298024603689),(703,990912328974418034),(707,1630431714076123171),(712,1621353597059530792),(713,1080990919330308294),(715,12765561280206480253002),(719,72544072590571531473723507),(721,1414224295198384181),(723,409868250168680467),(727,58830449360938),(728,3547447),(729,424),(735,1058470170803388525),(736,72844680538322124993282214),(740,517946396431867929),(741,72544219934816898037104779),(744,34156176172663297475412002),(745,8855491060922825105507),(747,8560329705974331457736),(749,131957302050988),(750,932341891634405515),(751,131957301805228),(758,1787947744971800582),(761,842269899086766219),(764,17594266599438),(765,1085494518957351078),(766,1058466322848104590),(767,2028471242300489109506482273075206),(769,481935193209544730),(771,542281209391555010140188172302),(776,63779392602162),(778,8486484176836486152307),(779,134705409581170),(780,124808731189362),(781,134155586912370),(782,134155586650226),(783,134154512908402),(784,124258908258418),(788,1675403390463148084),(789,136905641074802),(790,136905640812658),(792,940943845724080294948726726754),(793,136355885252788),(796,1121520566727778418),(799,11806997150253545947166),(800,1008909132612509726),(806,432),(811,1751918947952836614),(812,103366643802269),(813,1472695771055865862),(814,1841990940500246534),(816,1012721393541430119660534218762),(817,1747451636638908488),(818,1837523629186318408),(819,15089887040847405711394),(820,3449143),(821,127008090284239),(822,3514655),(823,3547451),(828,123157181997089),(829,98967925956747),(830,1121523315238363340),(834,481935193277063238),(835,104580127140965141401460814),(837,1062974317032202355),(840,1012735900393213761052850970642),(842,940868888227695156322321924168),(843,8634058129426230091926),(844,4317051569790144544820),(845,9003029041347177382002),(847,14351832620417824284678),(849,3186987),(850,53332488618016),(851,62126366646289),(852,3350827),(855,3186995),(857,2066251526631850164238),(858,55497419007053436558229603100800909382),(859,52174227224088951577941800193437548550),(861,30790016974870),(863,3514715),(867,247617025508246573941046968348),(871,14942272545964605792262),(872,3547457),(876,343),(878,1130526),(879,15089702383366206349318),(880,15436169318),(881,9731956875),(882,32989308600346),(883,2140020494574620327942),(884,2332724718724998253256490438705158),(885,1837523630058872904),(886,16107257968),(893,1585320400987529296),(894,3514703),(896,14351814606019314769930),(898,3221487645),(900,10551929453568162258970),(901,57491484122092335728539755907505143818),(904,3514711),(908,32989308665882),(909,16174415905),(910,127008023109770),(911,136122750940485778154724214206602305159174),(912,247611886318976968973818789919),(914,1277980),(917,30226429398166602210934808),(918,15052993577442018517068),(919,2031754),(921,15704604778),(922,1121523315976560841),(924,103915862761628),(926,3481959),(929,1121530463204868153),(930,123323641973908741550309414),(931,413),(932,3416427),(933,3481963),(934,420),(935,23575307942155871548686342),(938,62129588273200),(939,1017928977057505394),(941,11878760480),(942,30226724577590380878692386),(943,3416435),(944,3449203),(945,12322888955435275247623),(946,131956428636193),(947,131955288039536),(948,69823399137573463825432678),(949,129205166981262),(951,396364600662482975),(952,72544220164526320643596403),(953,27506272499040244306853919),(954,3948067152569081397327),(956,594267440659900176538755268723),(959,3984933613069542883357),(961,416),(962,428),(963,173180866887740),(964,100949475365906288218857546),(965,10552181678238582693913),(966,1058466873409683661),(967,100953238713362108937527310),(969,78617229123606),(972,11812429963),(973,12684992654),(976,1053944578527314058),(984,517972787999858726),(987,827043686533867342118183862342),(998,3813583975953095399874167421898407295639011343),(1002,109412029935226482185691215),(1009,108207531613431964069847110),(1010,12415631392),(1011,517973337956999210),(1012,1414163272303001611),(1014,18136064266755552825303066),(1021,12987016787981838319633),(1022,1013423729169260689),(1031,508960090381312032),(1035,508960089508675613),(1037,12322934001327489499150),(1038,114363102224523),(1040,12214943798),(1042,12483379258),(1043,4169450593402606714912),(1045,13825556558),(1046,247603725516224686323537100806),(1049,14630862938),(1052,75263159303789047847223432),(1054,8486515704233438339277),(1056,124259646742642),(1058,124259109585010),(1062,23879015370781403396653070),(1066,123157785034785),(1067,1058472370967634059),(1069,17594266632214),(1070,542281209981927381692559122446),(1073,1504253408134668358),(1075,752164366870962246),(1078,1288114707726852110),(1080,463918595677175822),(1084,31738066301526758991953954),(1088,13651108582383788711955),(1090,436892599731879950),(1096,117571393418083533951418374),(1102,10201333784),(1104,136351522570354),(1105,11812552870),(1106,126458870415393),(1108,101716906524814),(1111,70730241089747271422132338),(1121,1017933926738837618),(1123,8043744286519219970071),(1125,1666451723256750181),(1126,8634058125027579355278),(1128,2213861508018545573910),(1147,1035926881885814886),(1157,100949475365900790123454481),(1160,8043753311868605218931),(1165,986407080079966322),(1175,1121520566459342962),(1177,8671005662968670707854),(1181,2066251526631850197006),(1182,8634058125027579117706),(1186,8154429267762761384050),(1187,8486484160886587252763),(1188,279803768687194748272108511246),(1189,3959816224),(1191,53332220182560),(1192,3959832618),(1193,62129588469840),(1195,8338914727845095194738),(1196,1085496714557874315),(1197,63779392733266),(1198,3383611),(1201,594245071879327059109264850984),(1202,129205167079578),(1204,11409670193),(1205,1017933926738862194),(1207,616567892599378012461369319538),(1209,837770147146154099),(1212,1035945575932575886),(1213,3547423),(1215,846779546565165170),(1216,101167352135703),(1218,10551947470165694996494),(1221,1121520564580032626),(1222,15033565217),(1223,1466506),(1226,7785513052),(1230,262466865186225991416331452422),(1231,3579078226248215167008),(1232,265738769112760346),(1235,8855419053355559501905),(1236,62129588420650),(1237,3514721),(1238,194067829227552),(1239,3579078221850168655904),(1240,3481935),(1241,4280081524296276901920),(1242,1032514536947242088814227193882),(1243,9150602976892477169778),(1244,3383643),(1247,3416379),(1249,86322065391674),(1251,15033516128),(1255,4026925088),(1258,126037084249175721389563930),(1261,1121523315976298665),(1263,3416445),(1264,986391134678147211),(1267,3221479453),(1268,103366643826827),(1269,12282151050),(1270,517972787932512298),(1276,436899196801646618),(1277,3416411),(1280,108203104070562660382826534),(1281,4868357728522676066372058765066266),(1282,14832607381),(1284,123159127375905),(1288,1099002568590942322),(1289,517946946456313882),(1290,6936818044912748806259),(1291,128653330300989),(1292,63779258589276),(1294,3959881760),(1296,1163402),(1297,4169446099148760940561),(1298,1053905541636317214),(1300,8634112177563386011744),(1303,508960090113040416),(1307,3481969),(1308,53332421574688),(1309,123159933321309),(1310,131957301846188),(1311,1080987070167130256),(1315,1121530463204606041),(1316,12987016787981636984849),(1317,128657893703713),(1318,8043600154838469697559),(1320,1099002566443196530),(1321,1121511768487010418),(1323,8265127745504016564378),(1327,517946396431958042),(1328,129207784136843),(1329,129207784038539),(1330,8265118744350733107257),(1332,1035941726299537547),(1333,131957301944492),(1334,1040455773166624934),(1335,1612398074918617126),(1337,96218677321870),(1339,13355960682153647882282),(1340,11812552846),(1341,1711429987989159996),(1342,990912328303599755),(1343,1035946125889749142),(1345,986406527370879090),(1346,1657386792460615728),(1347,3449191),(1348,1080993118353334442),(1349,114363102093451),(1350,13892722831),(1355,2028466291749516060052333485178886),(1356,120410617782426),(1357,1080922741420982302),(1364,29319698112917294823981078),(1366,842273747041992818),(1367,9261817889),(1368,53330340937759),(1369,119311374598343),(1370,119857237147681),(1372,986407080079573106),(1375,932343540901822630),(1376,1121520564311597170),(1377,1017933376915914866),(1379,11812520078),(1380,1842027227269890082),(1381,481935743771099215),(1382,53332421525578),(1385,1085494515534741673),(1386,7505387856700126030729720984199195),(1388,1630365194696540234),(1393,134702725243050),(1394,96768768688283),(1396,71032730812568866141888668),(1402,175933739204640),(1406,175925820325920),(1408,13577312604388663763017),(1411,6863017558368448749683),(1413,1085494518957400233),(1414,8523382168583667310797),(1416,1012669108237898796818969673760),(1418,16644128882),(1423,63779258589244),(1424,1441278886632980512),(1427,53332488683552),(1430,12986944727088460570656),(1431,12349530250),(1436,13355951674954057736271),(1439,1441281085924638752),(1440,1666447868322136114),(1442,8486475169637500305608),(1443,1121523315976364201),(1444,1053928081825964123),(1446,34156102421726247030218812),(1447,8265123183072328810526),(1451,8080642274973436698738),(1453,846779546564911218),(1458,1711543786435682336),(1460,72544220078932086246981771),(1462,1950152650922614810),(1468,1711431637659377756),(1471,856725237389638826925274415130),(1473,1121523315976626377),(1475,7505070978810781986970028349177906),(1476,842273197286178931),(1480,8265132240304329556001),(1482,175925820260384),(1484,12617969311018801094687),(1485,1058466873409249419),(1486,13208337187768711716937),(1487,1085496717980950733),(1489,986405979695562867),(1490,118761685434439),(1491,1630361895557636173),(1492,31738066224962816010682402),(1493,1441184319908610073),(1494,15348200029416728420384),(1495,287),(1497,30225285546889652440727562),(1498,8670956121169920614514),(1501,136355885252797),(1502,123616834470147793982201890),(1503,8117553798960580362354),(1508,3758489632),(1509,17044175241230),(1510,130306826453197),(1511,15089945614031377539106),(1513,134702658117747),(1515,9187514494833447780466),(1516,1058442131310518411),(1519,62129588371516),(1524,8338910223695779127410),(1525,12618090908207934595091),(1526,10551929453568162258958),(1528,102816485294234),(1529,131957099700254),(1532,108211921663782136115421222),(1533,131951059410974),(1534,13577312603838975057999),(1538,114363101986891),(1540,102266795655222),(1546,1085481321395085451),(1549,124807925784691),(1552,71032730812578761746538634),(1553,70730646877534465519370282),(1554,111230030850586753274085406),(1555,1040428282691272873),(1556,10551947455322220896270),(1558,11437499272096421175334),(1560,7464206541237453734074509424951330),(1563,113808983597131),(1565,72543814246066556087255072),(1566,10551893411576601034759),(1567,916146359274931756155043266610),(1568,1121523865061097589),(1569,129207784546474),(1571,1022603762376443580140264611857),(1572,6715263423302984974367),(1579,123313975794438577060413468),(1580,9529860139),(1583,1040455773099507878),(1585,986388384489627702),(1586,8375664084311025746090),(1587,101716571013289),(1588,127008760971335),(1591,1080977166776803345),(1594,8634112154473641828406),(1598,1080992568462647392),(1599,101167351906442),(1605,96768768655499),(1606,129758144512139),(1609,990912328639135900),(1611,8671005645374336917646),(1612,12765628834750780792858),(1615,119853277749278),(1616,104576326557677776622018591),(1618,129208119345182),(1622,1008926168667389982),(1624,109412682432649),(1625,8855364996965891448886),(1633,123159932780577),(1634,34156102444244794721402912),(1635,579425459663930110100766834826),(1636,12013887643),(1639,62126433763345),(1641,12483526717),(1643,1053967119656853683),(1645,136351522848936),(1647,8634098664021563957402),(1651,113260100714639),(1652,981897974974750798),(1656,124806650757288),(1660,30225396254380090508771338),(1661,517964540790104090),(1662,8043694750228364476572),(1665,990912328102273181),(1666,12765664862997775466522),(1671,6899906541816393212043),(1678,8671010159969214849199),(1679,1117021358166696035),(1681,11437499272096421175318),(1687,1080977166776803358),(1688,1053941280395296874),(1689,927840490828922958),(1690,16617195862012035674647215643683971087),(1691,8265123242997524987979),(1693,15772016811),(1694,1008905284121591904),(1695,15503646887),(1698,174),(1704,1053921485226065969),(1715,777516413888008654013172457516),(1717,11409866894),(1718,556754126814246795083136765732381461413922),(1719,455617246170844980279215652895),(1720,111829881547431942942285874),(1722,13892706443),(1723,16174686353),(1725,136354072371293),(1726,127558852821175),(1727,12765664863547799822362),(1728,1441182120080048145),(1731,113260167282749),(1732,117269494108169190139822114),(1734,126456052400270),(1735,1080987069696835665),(1736,103367400792108542871592982),(1739,842269349196734606),(1741,824254950418817166),(1746,11806997156854105505824),(1747,8043627195683057139855),(1754,1585320401255989280),(1761,282284485096417928274269052962),(1763,1008909131405549664),(1765,12987016787981905428497),(1766,12987016787981637378080),(1767,13892706334),(1768,1080992567254687822),(1769,1080962878159519856),(1770,111829881506892948957519927),(1771,1657386792460754961),(1772,1053962166686457949),(1775,104576031436796394391986205),(1778,53332421509152),(1782,15033630753),(1783,981883686357368922),(1787,927827291655610446),(1789,114856808354500720858873916),(1797,104576326629737570555781146),(1800,986402131472220343),(1804,1058472370632253579),(1805,1414162721943052317),(1812,53331682918429),(1813,12684853386),(1814,463919145969901590),(1815,62126366654481),(1816,1080993117078151307),(1823,16644964449),(1824,6752314571529672384654),(1825,55497419007054343473973257905663180870),(1828,131948912320545),(1829,1121499123834839191),(1830,203417369329699),(1834,1085468127255675049),(1838,101711335620639),(1839,960756330244685100811729256480),(1840,120410617757789),(1841,104580717400684026562592794),(1842,102814739865633),(1844,109412029908202684592807978),(1845,508965588275159088),(1848,111230030895656834140217374),(1850,123159932805150),(1853,1008909131271200861),(1855,409860003831472142),(1859,15100985398),(1860,127005875388566),(1863,113813212414094),(1867,6368939089060312379133258705018920),(1868,1080943079432912926),(1870,129205166882954),(1872,12322906976431257542670),(1876,8634112156672665083962),(1877,47834259308566),(1879,1058472920455176367),(1880,896341132625904374340834295882),(1881,1121524412870746278),(1883,963884131992952971),(1884,113813011087499),(1885,129207784562827),(1887,16711385121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456401 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe54081c64f0a11 0x155c5a38ac106c2 0x60c095801e8247 0x2a1c27988f505ce) (w 0x1cb414241258e9a 0x17fc440865c8253 0x28c098885b00c2 0x22547548ba7094a)) (q (w 0x1f04012843f094e 0x223c2ad8151104a 0x253c24e86a51046 0x1d843c2866d024e) (w 0x2a1c3a482710e9a 0x116c39386fd0e22 0x1e143a687831a8a 0x49c352894f0e8e))) (q (q (w 0x132c0008893112e 0x5361578b068287 0x241c5e78ba900e9 0x1f3c21f8bab094e) (w 0x86c6a281510dc2 0x10a424e845b043e 0x20ec484832b027e 0x1c9c364855b11ea)) (q (w 0xbfa03ac7470ea2 0x2c9c487849d174a 0x55e3a387270852 0xcc40d7826112c5) (w 0x2bf427d82eb0c1a 0x153c17f87b11296 0x1d843a386c9121e 0x1e3c51741718e9a)))) (q (q (q (w 0x62c0ab817107de 0x29fc4b9843f085a 0x22142fc80a113d6 0x55e3c286fd0ab6) (w 0xb9c72f869f003d 0x1b24214884311fa 0x5c63a387770e4e 0x6ac111869f0d55)) (q (w 0x252c57e82eb003e 0x210c487854f05ce 0x1baa0d7c7470d92 0x2eac253894b179e) (w 0x544137883f0fa2 0xfbc5178329093a 0x1d443648273035e 0x14220a8c1710e8e))) (q (q (w 0x1840a88171887e 0x1e0c3a4855b02ae 0x10c04a814300ea 0x1d66a280010092) (w 0x1e1437e84370bf1 0x55e484812502a3 0x2d436f88fd0251 0x22142fc812f02a2)) (q (w 0x4a20d7c7850cda 0x19741738153045a 0x2fac0d7806100be 0x1d1c3bb8727066e) (w 0x13cc0ab87850e22 0x1d42a8874d150e 0x10c02480950286 0xaf43f2829480eb))))) (q (q (q (q (w 0x29fc2168613046e 0x19b42fc812f0142 0x50e3a687610f0a 0x1a9c00f80e70e9d) (w 0x153c0a1808105ce 0x20ac012843f117e 0x20a444388bd0ab6 0x2540248d451182)) (q (w 0x16341fc835c82af 0x1bac00c872d0666 0x1a9c407821f09fe 0x1a7c36f86731296) (w 0x17e409780b50152 0x20a444388b9117a 0x23043c2866d0e9a 0x1440408d6c8033))) (q (q (w 0x3ac073812b0e9e 0x1a9c407801f0436 0x22e400c82e71296 0x22f43a387271052) (w 0x19bc3c28711110e 0x154404a88c10c9a 0x66021807502ae 0x193c3768bb50591)) (q (w 0x1346c78449031e 0x1124327885d0c0e 0x13600080190092 0x390203acbb50625) (w 0x156445788c31506 0x11ec54c851d00ea 0x1542248bd709c6 0x37c3c382c680eb)))) (q (q (q (w 0x186c27182370c46 0x156422241578c42 0x1124214846709d6 0x1d406f801e831f) (w 0x63c44b804d05ce 0x12400c864f0086 0x13600087470e4e 0x218c05786910e59)) (q (w 0xc19f8a2e80eb 0x224c44b8127066e 0x1bf43a38727111e 0x1d3454384f30f0a) (w 0x54404c812e831f 0x1e1433687470e4e 0xc095815a82a3 0x1d3454384f31212))) (q (q (w 0xcdc03a800282b7 0x28bc2148329024a 0x63c0a8815b07de 0x2a1c026855109e6) (w 0x1d3439387510dfa 0x10c26587470f0a 0x402480190c9e 0xa6c1b340439a8a)) (q (w 0x2bf445f84eb1bee 0x2544608363101e 0x221c41487470d92 0x12400c80431172) (w 0x6423a888c8033 0x252c62c831c8087 0x28a40a18055009b 0x35144e3843f11da)))))) (q (q (q (q (q (w 0x156c024864f11de 0x6402188eb111a 0x163436340758002 0x29ec2ba8371045e) (w 0xe1c4768a291d62 0x3514173801f01c2 0x154419b864f11de 0x1e0c543874900ea)) (q (w 0x156c3a387770e9a 0x124265804311d6 0x22dc473888d0002 0x96c70d401f8032) (w 0xfb41f486990d8e 0x322c4e3404388c2 0x2a1410b8d450332 0x28dc53d86470086))) (q (q (w 0x1b2c366895d13be 0x31f41738b210d92 0x48c476864f11de 0x22dc473888d0996) (w 0x14741c68a6a8087 0x2ed45ab847d1926 0x83a03ac449138e 0x107c4c7829100ca)) (q (w 0x88410d8a7f0f52 0x191c15b8781042e 0x230c0ab862309d6 0x1d42ac8c7d1422) (w 0x112447788e704f6 0x351444682e717ae 0x2f641bc40658086 0xac414b819302da)))) (q (q (q (w 0x351448587cb0f52 0xc37e80a10152 0x23bc03285510f0a 0x7c02188eb012a) (w 0x223441a88e7116e 0x12426580010032 0x7e048885a8033 0x197437483e709f9)) (q (w 0x2fac755805f0f9a 0x2fb438481170942 0x21ac1368337016e 0x223c4118893110e) (w 0x1c4433687470e4e 0x23e416240438f0a 0xb9c116818280cb 0x1d63a38777016e))) (q (q (w 0x2d436f837f0cb9 0x54c0c1872d17d6 0x21ec43b826d066e 0x1d1c39384f300ea) (w 0x2a1c3c287110cda 0x7cc4e740918e9a 0x4fa054c7470ea2 0x23f2091c221188e)) (q (w 0x4963a38721027e 0x45c20b86df025d 0x85209fc7850cda 0x124c02a8c1b1a76) (w 0x177a0a1c55510ba 0x5460b9847d17b2 0x16f439880e116d9 0xb6c1de84290fbe))))) (q (q (q (q (w 0x11f2070c86f09d6 0x1f7c07f877f0b86 0xe2407084e518c6 0x1e74173814302a2) (w 0x5443f8cb30246 0x15c4435886f103e 0x3e441040e18aaa 0x2e0c0b880bb076e)) (q (w 0x21fc6598d4501c2 0x400c80950092 0x13ac5cd81728177 0x225c40b84290fc2) (w 0x3862aa87470e4e 0x2842be874305d1 0x398207fc4950926 0x12741d9853f0712))) (q (q (w 0x184c311842d01fe 0x1d1c39382410c1e 0x15542a6874d0ec2 0x3fc070888681ff) (w 0x254c1ad859081c3 0x8cc3a08171112a 0x6fc2148d4509f6 0x30ec44b812702a6)) (q (w 0x1b242b884cb111e 0x1bf43a387510e4e 0x12404a80e10f0a 0xeb207fc0bb0002) (w 0x1fcc1db835505ce 0x48c09982c48247 0x48e0d685a11706 0xa740f380e71059)))) (q (q (q (w 0x254450987e9053e 0x23f409282e715fa 0x19bc3a386c91086 0x1e1433681170c9a) (w 0x9bc03241258482 0x50e1f787470d92 0x59c0b589a9107d 0x28bc24e814282a3)) (q (w 0x15c407f8123024a 0x12404a80bb01c2 0x42c13740e18002 0x13ec3e2829d097a) (w 0xb14407894b15fa 0x221c41488c10b92 0x1d1c36480e11172 0x2ee00080950176))) (q (q (w 0x32cc0c18153012d 0x21dc435881f013a 0x1bf43a3872710de 0x2ef439640978f0a) (w 0x205c0a980a9003e 0x223c4118897024e 0x7e05b87470e4e 0x7c042816500e9)) (q (w 0x2dc0dd874d0cd2 0x333c007874e80eb 0x230404280e705ce 0xa403a88871052) (w 0x19a404b8bed0e12 0x15443c2874d0cda 0x12426585710176 0xd5203ac0950032))))))) (q (q (q (q (q (q (w 0x8f41a7871901be 0x62443e82a70952 0x13ac10d86bd0e2a 0x8cc0d5826f0fbe) (w 0x203c4a5815309f6 0x21fc65982e7102e 0x207c00a809d1812 0x132c437887710d6)) (q (w 0x1d1c3a887270d92 0x27623c87850dfa 0x170c0538b010e55 0x137406f85b710b6) (w 0x1d1c3a88b4506aa 0x1caa054c49d08f2 0x225205dc45b03b2 0xd3c2c689530152))) (q (q (w 0x1f84275845b0176 0x205c0a981bf0852 0x224c61d8897024e 0x1c9c364888f1046) (w 0x156c04e84790e8e 0xa740f383f08153 0x2bf44a88a13053e 0x210c47e872105ce)) (q (w 0x19b408b87470d92 0xb12070c2410f0a 0x12743a386c904de 0xfbc09980ff945e) (w 0x2a604e80a901c2 0xa8a070cb110455 0x48e407894b037e 0x221c41488c1058a)))) (q (q (q (w 0x27405488bd1172 0x2763a387510d92 0x39c1738ccf0e9d 0x20a4460800f0052) (w 0x2440428bed0e12 0x2742a88043012e 0x1e143a6866d0cd2 0x124000809500ea)) (q (w 0x13ac5df40438032 0x2a6406f89c30a4a 0x15f44b7862b09b2 0x132c55c891b0142) (w 0x2aa203ac9570892 0x1f0454c80a701be 0x1d424e84bd0766 0x1d60058449024e))) (q (q (w 0x1fcc0f680f902e5 0xca420b4091819e 0x45c048885d02a2 0x1e140d687510cda) (w 0x2462ab84490e8e 0x20a44608363117d 0x193c03a80911172 0x12400589570aae)) (q (w 0x1d600080430032 0x582048c0970aa1 0x264194841702ce 0x216c2fc8061003e) (w 0x1d1c3a88727016e 0x203c5de8050803f 0x20a446082e91296 0x1c4400f88b9110e))))) (q (q (q (q (w 0x1ec3a387850e4e 0x154404a8091016e 0x124265857100ea 0x193c04b401f8032) (w 0x642030c00b0aa2 0x269a03ac1a702ca 0x1f2a03dc5431b6a 0x127425e8a4d1472)) (q (w 0x39c03a82888123 0x3c03ac2411a46 0x26143e040958052 0x102c25e8055149a) (w 0x2dc05385510cd6 0x12bc3b440978142 0xc9a04cc5710cd6 0x263c31040a9869e))) (q (q (w 0x99434c40cf80da 0x29ec21684e681f3 0xb0415f836d0c26 0x21ec63a831d15b2) (w 0x163c416412581be 0x183c0fc808f04ca 0x1d8454382c70c26 0x284326866f0e9a)) (q (w 0x10f427f820a824f 0xafc22c83c114f6 0xc7461f861305d6 0x19a43bb82410a9e) (w 0x1e0c3a4874d0ec2 0x236441880e701d6 0x1d442e28b0101de 0xfc46e40e78e8e)))) (q (q (q (w 0x2441358b268267 0x183c2b38127093a 0x297c2a781e9038e 0x1d343b08a130482) (w 0x24642d80a70166 0x1bac2148dcb00c5 0x18e2f6865d0cee 0x77a053c36d13d9)) (q (w 0x63c011412782d6 0x10a41d184eb1116 0x208c4478887145e 0x1bf433687470e4e) (w 0x8e06f88970f0a 0x2cc056865b0679 0xc440d4143816e 0x2b32018c05f025e))) (q (q (w 0x1fec44b4157886a 0x20520adc88b0f3e 0x58640487950ff6 0x10a419b83291c85) (w 0x5ae250849f07de 0x15420b8cd2f169d 0x15420b5c46702d6 0x7446a2418392ae)) (q (w 0x63e1128d448313 0x35120c8c1cf1a89 0xe146a2419394e6 0x6be6138d448333) (w 0x35120ddcae51a89 0x30846a241bd98ce 0x73e2958d44838f 0x35120e8c7fd1a89)))))) (q (q (q (q (q (w 0x31946a241d9982a 0x77e2f98d4483b7 0x35120f0cd9b1a89 0x39546a241ed9b2e) (w 0x7e67188d4483e7 0x35120fec9591a89 0x276c6a2420b8cb2 0x83e2878d44841b)) (q (w 0x351210acae91a89 0x2b4c6a242238ad2 0x8be4f08d44844b 0x35120f1c1e31a89) (w 0x34746a242338b82 0x91e55f8d44847b 0x351212ec5cb1a89 0x3abc6a241ff83fe))) (q (q (w 0x7de0fb8d4484bf 0x35120a5c14b1a89 0x9246a241b38366 0x1fe03f8d448493) (w 0x3512113c2271a89 0x17746a241f183e2 0x99e3208d4484c3 0x35120c3c1871a89)) (q (w 0xfcc6a2426b992e 0x9c63bc8d4484db 0x3512139c47d1a89 0xe646a242798fc6) (w 0x96612c8d44850b 0x35120a6c14d1a89 0xc5c6a24047808e 0x7360e68d44850f)))) (q (q (q (w 0x1542145c2c91a89 0x33c462f4291800e 0x15346ea85568547 0xa9e6bf8550854b) (w 0x35aa15ec0011031 0x4418142bf8316 0x128407484351d56 0x1542fe81a31116)) (q (w 0x2fb405b80df0052 0x200444688970e12 0x1d1c3938823111e 0x15441e2864d12f6) (w 0x159c2b0860e8347 0x1054229810a8583 0x101c0cc8a8d0462 0x2f240e082ef0f3e))) (q (q (w 0xb0e44788231562 0x222c1ff83f505e1 0x37c01485fd0462 0x6342fc885b00aa) (w 0x224c41185a10502 0x162c62042c7878a 0xcb421685790c22 0xa240508499092a)) (q (w 0x1d34543864d0b62 0x28e4229872a8593 0xfe41fa8199082a 0x17f4118815b1116) (w 0x17e442d805501be 0x12f416382c904fe 0xb0c14d82a10f82 0x200402181a308f2))))) (q (q (q (q (w 0x1e144d5888d111e 0x68e44b8893057a 0x1d343b082c10589 0x68c161c2410b42) (w 0x70c1b685be8347 0x39d44a88acd0112 0x10d417680ef1016 0xb1612082911986)) (q (w 0x80c04484eb1721 0x37c2dc8a890b86 0xb9c4a88a130386 0x68c2ad88550482) (w 0xaf20d1c2bd0ca2 0xdb42cb42038ca2 0x2d941ef86950ba2 0x13c41f283f907ea))) (q (q (w 0x222c5468de51472 0x208c0d1840702b6 0x1e144d586bf111e 0x1d1c36481bf0eee) (w 0x119c2a842c7912e 0x221c01180870e12 0x1e1433689ab058e 0x68c44688971002)) (q (w 0xb1e00885788047 0x333c6e1874f0bca 0x1fb401482fd128e 0x252c3a68a870bf2) (w 0xa743bb82e7045a 0xb263a386c915fa 0x205416dc3971015 0x9fc11f82c905d3)))) (q (q (q (w 0xa7474b816904fa 0x252c57e822d0356 0x16841e2840905ce 0x1ddc36480230346) (w 0xb26326866f0e8e 0x1d3c2f282c71179 0x2a1c3538dc30762 0x1ddc116894b0e9a)) (q (w 0x1fb407585f9053a 0xb9c3a386c915fa 0x1f40938744858f 0xb1c48488c1022e) (w 0x2a1c4bd87ed01d6 0x9fc13e81690e9a 0x19bc14e8e97047e 0x2bf44a581ab0c9a))) (q (q (w 0x1d1c3bb822d0d92 0x1442a8407d85ce 0x20145e7880f08ce 0x9fc03e88151016) (w 0x6ac14e8e9702d2 0xb9c4a58afd045a 0x1ddc39386c90b42 0x1c44326866f0e8e)) (q (w 0x5c440540518f0a 0x144093c04900fb 0x80c01181a30592 0x263454689328047) (w 0x47c2bd4051800e 0xac3a7818d0022 0x9545e586e5047e 0x20d440580b7055a)))))))) (q (q (q (q (q (q (q (w 0x1d34543864d0cde 0x330c0388aaf05ce 0xa444528855131a 0x1440038e19078a) (w 0x173c35a40518046 0x14b429b84a10112 0x51c7248d2f0df6 0x2a208fc291066e)) (q (w 0x173c27586c70f1a 0x188c31586470c92 0x1a2054c22d0996 0x8dc38c8289031a) (w 0x10b422a80a90c3e 0x202c05b876f1d56 0xb9c116811f11de 0x1ddc39385a10996))) (q (q (w 0x1bf432685b10e8e 0x75408387850e22 0x282427988a5066e 0x1a6148874d150e) (w 0x12842de85a30d31 0x1bec1b6836f0b86 0x147c3c48089075e 0x51c7248c9f1a5e)) (q (w 0x19bc3a387270522 0xb9c3c286fd0c9a 0x1c5c2c684aa8153 0x10bc02f865d0aea) (w 0x3aac5e58c3d0236 0xab412a83390ede 0x2a4477880b016e 0xcdc27980691986)))) (q (q (q (w 0x21546f68a09018a 0x8c14881a3114a 0x1c44326866f12f6 0x1d3454387850d7e) (w 0xaf43288051057a 0xa011c2bd0c9e 0x143404003816e 0x1fa405880b901e6)) (q (w 0x193433786bb0e32 0x6940b28012800b 0x2f2461682e305c2 0xb0432685b10796) (w 0x4e120874d0ec2 0x9e01180271031 0x1d84307828f12b5 0x40c01340518e9a))) (q (q (w 0x9c32785df191a 0x174530816e80bf 0x17c5cf83891886 0x2234021880080bb) (w 0x1a6139850880bf 0xafc14440a98bbe 0x2e642a805e8163 0x2a6013864f0151)) (q (w 0x1d84309824100bd 0x1c586842d0e9a 0x1a41da8a3d179a 0x2a402e854d0046) (w 0x222a02ec0270c9e 0x330a034c88d02ae 0xb0c054c2c5054a 0x3163a687610046))))) (q (q (q (q (w 0xf6c1f18a8d0855 0x188c31e85990afa 0x15341ee81f500a2 0x14842db85bd0f82) (w 0x222c034843506da 0x1e1438880c5111a 0x19f42a885df00ba 0x2232028c0270046)) (q (w 0x174034c2c3010e 0x2a4148408780a2 0x2a6011874d0ec2 0x14404380b900ba) (w 0x4c402c86ce80a3 0x5d440080970a4a 0x1b444bd830f05e6 0x884398829d053e))) (q (q (w 0x13c40ad83ff02aa 0x225c446888b0f3e 0x8c13d8823111e 0x112c4054059804e) (w 0x6641618058810f 0x6644c6805d00a2 0x2a405c405180a2 0x1740288069012f)) (q (w 0x5e2028c0270c9e 0x200202ec051006e 0x1640cc867d023a 0x8c2b8827b1116) (w 0xb0c02e83c5004e 0x1eda02cc0270c9e 0x1a6378866506a6 0x16602c82c300bd)))) (q (q (q (w 0xbc14e829f07a9 0xb9c4a88719000a 0xa442d087f9101a 0x9040a3814f0996) (w 0xb440d38d888153 0x72c40586a3010a 0x20d412082910b42 0x1c6401785b111ce)) (q (w 0x2a417389510c9a 0x1440f280b90482 0x29e2017c05d00b2 0x263433c805d951a) (w 0x14602c80510312 0x144017809700b1 0x1422017c0270ca2 0x1422028c5571d76))) (q (q (w 0x25e2ab8059820a 0x9c327802f0046 0x1e7c5468d8c8047 0x223418e8dd70386) (w 0x9ec4498895112e 0x9e01187470ea2 0x1bb40b181230e65 0x1d4436489c70dc2)) (q (w 0x9c12082c10e8e 0xdc011874d0ec2 0xdb40e28a76804f 0x3c4bc871f00ea) (w 0x1c24042805501d6 0x16c44bd80b717da 0x15443c187490c9a 0x1d343b082410582)))))) (q (q (q (q (q (w 0xdc422b8c56801f 0x3ac4044813f0c26 0x31f447788b71452 0x9ec04e81ad106a) (w 0xb0426587830e92 0x8c3a687610482 0x54c2c680ba805f 0x39c44078a2f037e)) (q (w 0x202c40a87f9100a 0x1b2423c802f1022 0xaf43a387510e4e 0x1d343b082410582) (w 0x22da017c0230172 0x2dc41a88ef0762 0x1d8412082c10086 0x34bc07f40758e9a))) (q (q (w 0x1d44058815100a 0xb04032802f0aa2 0x1d8401380b90482 0x9e15e80230e9a) (w 0xbe56c8a8d186d 0x225c446815b0462 0x1d1c3938ea9112a 0x9c01187830e92)) (q (w 0x9ec073809080eb 0x4ca044c02302a2 0x2260448091928e 0x3a04ec25511ad) (w 0x5440df809d0112 0x1b2413d8065043a 0x8c326866f0e8e 0xba403a8241004e)))) (q (q (q (w 0x9c093802700ea 0xf0407582b8801f 0x16c405b808502ca 0x9e12082910c9a) (w 0xb9c18583090009 0x189c01388150ff2 0x37543c1874905d6 0x184c21c82c10c1e)) (q (w 0x9043a687610a9e 0x215429981070522 0x8c0078a4b114a 0x9e10d8878801f) (w 0x242203ac2ef19f1 0x194400040898ba6 0x2a6173863e813b 0x3a062ce2f0f59))) (q (q (w 0x254384400f8406 0x21604280b717da 0x167c04c878b0f81 0x3c2aa880100be) (w 0x2234011864d12f6 0x7600e8818812b 0x1f4c54685190f21 0x167c04c849d14ca)) (q (w 0x222a04ccb830cd6 0x154405b84a3080e 0x2e41e28735012a 0x208c2b88555111a) (w 0x3c40080010046 0x25640080010ca2 0x109205cc35b0dd5 0xb9c1d8821b0fd2))))) (q (q (q (q (w 0x20d447788b70616 0x1934337800f003e 0x1d343b082410582 0x39c40138dcc81cf) (w 0x1fe440a88051296 0x3c2b880e71016 0x8c3a387510e4e 0x3162013c29f053a)) (q (w 0x2a44a58951151a 0x9c04c8551010a 0x1c9c364855504f6 0x19342d8897b0e8e) (w 0xa8401180650482 0x25400e85710026 0x3c00e8651001e 0x9e04e88008027))) (q (q (w 0x132c1c5406590aa 0xc2c18482d1000a 0x16c41488b1f0c4e 0x1d343b082c10c9a) (w 0x59c1738533020e 0x292c3b2824112a2 0x4e00980650046 0x4c328801d001d)) (q (w 0x2c9c22e8628801f 0xd6c4a940139432 0x4c3ae83f9129e 0x11041778ac90eda) (w 0x9c4478823111a 0x225c3a386c9037e 0x4e0078023112a 0x761a38e8f0cf9)))) (q (q (q (w 0x19aa009c0650025 0x111c23b4027897a 0x734315850d0982 0x63419a857880cb) (w 0x1adc14685e5120e 0x370c1b184fb07aa 0x19bc0a8880f0436 0x252c3a68a870c9a)) (q (w 0xa743bb82e7045a 0x1d1c3648afd053e 0xbf401d8182810b 0x3ac0428843121e) (w 0xb9c57e822d0fda 0x1564009800f04f6 0x8c3a387770d92 0x241c13e8bf8812b))) (q (q (w 0xd8c3f485e50e6e 0x5440428dc3179e 0x1d34543864d0cde 0x1ddc173822d1296) (w 0x1d1c3648afd053a 0x4c0078095102a 0x1a46e840858046 0x1f443d7894f00ca)) (q (w 0x13fc2f38dd90fe2 0xd8c28184fb09e2 0x203c6678dc3179e 0x1e1437e894b02a2) (w 0xb9c3a38777045a 0x1fb401d82fc80cb 0x1ddc11683cb001e 0x210c00982e70e8e))))))) (q (q (q (q (q (q (w 0x154440a8023121e 0xa7403287d3004e 0x195404282e70796 0x8c0098119001e) (w 0x9c00f8814804f 0x4641e5829d00ca 0x21432a8023001e 0x3c1c1801305ce)) (q (w 0x1200fc0230026 0x1d541848dc30472 0x17145ef853909e2 0x8b40a7814702a2) (w 0xa443a3877705ce 0x202a002ca4b1c92 0xeec14e823905a2 0x20d447388ef18fa))) (q (q (w 0x292c32685b1000a 0x3c011801f0522 0x8c13440058026 0x1fe44068362801f) (w 0x3a009c8151026 0x20a002c0050ca2 0x3e326897b00ae 0x1400fc64f0579)) (q (w 0x205416d8800800b 0x21cc278880e8047 0x14435887f10ea 0x39fc1a088e0804f) (w 0x20945108055151a 0x8e0fc84090046 0xb9c09285770685 0x207c3ff80271812)))) (q (q (q (w 0x31d443e887f10ee 0x21ac43d87470eee 0x1d343b08a87000a 0xee01187830e92) (w 0x252c407857701c1 0x2b5468240578b8a 0x1d343b087850d7e 0x19621a87830e92)) (q (w 0x29e41ef821704ad 0x70c1b6879f151a 0x171418e8ad91bae 0x225c449888d1d52) (w 0x1d243a38751112a 0xdc51040838f06 0x243c6ec880e810b 0x238417e803e812b))) (q (q (w 0x25602680948133 0x23b2048c0990122 0x24447788eb009a 0x1360118083010a) (w 0x35d42fc80a113d5 0xee01d804d00aa 0x214470809511b9 0x25e41b68eb11942)) (q (w 0x1e0c3a487850d7e 0xec2a880230106 0x2466a8894a809b 0xb9c407822d0455) (w 0x198406280910b8a 0x1d1c3bb875102a2 0x19344bd812f01d6 0x2a346ba83fb0dda))))) (q (q (q (q (w 0xec2a8804d00aa 0x287201dc0230106 0x202c4098a2500ae 0x205440887f9101a) (w 0x1d4454380830076 0xee01187470e9a 0xec013800b1265 0x1401d83b9000a)) (q (w 0x2c5468c488017 0x14435887f0ffe 0x19ec121879e8017 0x9840f14027842e) (w 0x2234013888a809b 0x1e9a013c895112e 0x1c2a02bc8df1bae 0xadc53d83a506ae))) (q (q (w 0x4244cf89af1366 0x28dc02b84f101de 0x1b2c36689b913be 0xf145ca82e70d92) (w 0xada041c087004a 0x13c408489a10b4a 0x20c48788e105fa 0x28c44e4083810e)) (q (w 0xe9c27a866511a2 0xadc1fe829b0562 0x1ea41738d6f104e 0x239c46b8c7d055a) (w 0x9c04188ef106a 0x13410b867b010e 0x2145608a21004a 0xaf401d80230ab2)))) (q (q (q (w 0x288c004400b8016 0x14243998825138e 0x2c5468d750dda 0x271c4a480088017) (w 0x2a3402a87671066 0x29458f40099aea 0xb9c4a5880f04de 0x103443e87470d92)) (q (w 0x21d443f8877103e 0x4744394023802a 0x543ff866b0046 0xaf41e2800510d6) (w 0x2cba00ac00b0ae2 0x2b1c239856b0556 0x8e69f814d040a 0x88435980a112e5))) (q (q (w 0x9644b88010f3e 0x21a013c1730ee1 0x97c01380098012 0x35d4597829b004a) (w 0x34fc0118055151a 0x8e15e800b002a 0x1dc03c84c101b9 0x9c42b682b10136)) (q (w 0x64440e80c10ad6 0x113410287a1158e 0x34fc2aa8a6d029a 0x35d431d8b2e804b) (w 0x8c2aa8585004a 0xaf400580151a7e 0x5402883b8802b 0x3a22011c0050016)))))) (q (q (q (q (q (w 0xdc0b9898f019e 0xfd424f80f8804b 0x28e42208a1906ae 0x223444584f11bca) (w 0x208c4478895112e 0x4846698318804f 0x25bc06680d101ca 0x83404383ab0c2e)) (q (w 0x106c33d82d700fe 0x304158819f049a 0x70c0c88eb70072 0x1e8402380a100da) (w 0x9c2268205158e 0x144012806b0aa2 0x5400580231a7e 0x2a340044039857a))) (q (q (w 0x1ac2a880270072 0x8c00a8051004a 0x38640c040098016 0x330a005c009000e) (w 0x25e41b680651c22 0x229454682b10a9e 0xa44003898d1bda 0x29e41a6893c802b)) (q (w 0x2b04107867904c2 0x2a340f08015010a 0x292c15e8559131a 0xb3442a80070016) (w 0x8f2005c0050012 0x37b454682590552 0x14166804b131a 0x24f2004c0090016)))) (q (q (q (w 0x80c004400b998e 0x10c43a4009803e 0x5600480050ffe 0x1a433386a91acd) (w 0x116c27f821f0436 0x252c6f289b1137e 0x16cc3c1894f0d4a 0x205440582e707de)) (q (w 0x643fc880d100a 0x542d0800900be 0x403080488047 0x2400287ff10ea) (w 0x26c4393816a8003 0x16cc3a38a2f146e 0x2440284cb0b42 0x5c46528811102a))) (q (q (w 0x400480191016 0x2c4405c40238046 0x20343fc8a2f1536 0x209c40a821f07de) (w 0x17c5f982e7198a 0x202c40283ef1026 0x240118019102a 0x2400c4015802a)) (q (w 0x2002000c0150002 0x5401180010026 0x1b8c13c40018406 0xa4445283370027) (w 0x16cc39e8a090302 0x38b200ac0010012 0x162c0508bd3148e 0x62c2ba82970526))))) (q (q (q (q (w 0x5452582ff0a9e 0x282419b8ded0562 0xa4445285b30e7a 0x416682bd0012) (w 0x4c0c04015800a 0x604560828a8027 0x16cc39e80130ab2 0x22941488a09066e)) (q (w 0x400282cd0012 0xaf432882bd002a 0x56328898c8027 0x335a00cc001057a) (w 0x8a44c782a304ba 0xa140cf8c5f0cf2 0x4c00380091a7e 0xb346f682b10032))) (q (q (w 0x194415e80050002 0xaec000c01f057a 0x2e2443686dc800b 0x3a7400040098002) (w 0x442b85088027 0x7e04980008033 0x1f9a011c31d1219 0x1fba012c8eb18fa)) (q (w 0x9e18e88bd102e 0x94a01ccb890001 0x1ebc4e78dcb0c86 0x1d1c3a887271aa2) (w 0x24240538ba28077 0x9601288ec8087 0x2023c24f0001 0x3f4000404985ee)))) (q (q (q (w 0x13607d80008097 0x2028c2cf0001 0xb54000405f81ee 0x19616c800080c3) (w 0x2034c2dd0001 0x14122406b85a6 0x1e600281c880ef 0x203fc2510001)) (q (w 0x75c000408381ae 0x21e17c8000810b 0x2048c0051385 0x27a400040938eae) (w 0x2665718000812b 0x204dc1b70001 0x13c000409d9316 0x28e00286e6809f))) (q (q (w 0x2052c1c70001 0x2f400040a78ed6 0x2e60e780008153 0x205ec9b70001) (w 0x11a400040c188ca 0x3365288000818b 0x2eca067ccfd0001 0x25fc00040d1800a)) (q (w 0x376529800081af 0x2070c1db0001 0x77c00040e59a1e 0x3ae00280f481cf) (w 0x2077c1ed0001 0x29f400040f39b8e 0x3de732800081eb 0x207cc5450001))))))))) (q (q (q (q (q (q (q (q (w 0xc1c00040fb8416 0x3fe5ad800081fb 0x2081cd030001 0x28540004105955a) (w 0x42610a8000820f 0x208cc1590001 0x157c000411b92ca 0x47e1118000823b)) (q (w 0x2090c2630001 0x2cfc00040c98192 0x4960da80008247 0x2093c22f0001) (w 0x392c000413f8532 0x53e1198000829b 0x20a8ce7b0001 0x369c000406780ce))) (q (q (w 0x55e534800082ab 0x20acceb30001 0x18c4000415b97d2 0x5760ae800082c7) (w 0x20b2c1f70001 0x2fc4000414b8296 0x5ae0d9800082d3 0x20b7c2490001)) (q (w 0x99c0004175844e 0x60e0c380008303 0x20a2c1450001 0x614000418784d6) (w 0x6261368000830b 0x20bfc17f0001 0x140f5400181e2 0x16002807481e3)))) (q (q (q (w 0x10a41b684eb0205 0x9c2e28c230b5a 0x16cc3a587470e4e 0x1d60c9820e804f) (w 0x40e43f8ccf0f39 0x6460f381e9139d 0x2340478c750c25 0x644051408d815a)) (q (w 0x154004402b8056 0xdc326897b1b1a 0x5a405480748013 0x2fb406f8055011f) (w 0x7c00440a98e12 0x1fc440b88be8013 0x2b40158026815b 0x1fac4b489e6804f))) (q (q (w 0x3402a804d004e 0x234326897b025e 0x1d8401c80df10b6 0x7bc3f9400d8e9a) (w 0x9e42188fd11de 0x9c00683911015 0x2401c80df009a 0x58a004c019003e)) (q (w 0x14cc452804d0a9e 0x195400482831496 0x1d1c2d987770e96 0x25ac45040098032) (w 0x9e00f816e801b 0x2e45f989691849 0x2a4410402b9b9e 0x19343a8897b0056))))) (q (q (q (q (w 0x27421185510e8e 0x2400c8559004e 0xb92015c037003e 0x21040ce408d80aa) (w 0x2844224800d0c66 0xd9441c400d92d6 0x21c089891b0836 0x281409e83b3064e)) (q (w 0x11ec2bf8a99017e 0x263a054c44900ca 0x18e405480ad8096 0x1564461896b001a) (w 0xac00f80090032 0x2fb40468288801b 0x2362d8897b016e 0x204a054c2df15e9))) (q (q (w 0x20543fc880d0882 0x21fc220887c8173 0x2e4046881f10ee 0x1a416f82370152) (w 0x7bc3ef408d80ca 0xe42054c81f10ee 0x37c02680a90e12 0x1d1c3648551011a)) (q (w 0x22da046c64d12f6 0x202c47588350006 0x1544265808d10ea 0x6400f802b001a) (w 0xf7406d40038012 0x13ac4c780c301ea 0x106c5ef82b50036 0x19403482df010e)))) (q (q (q (w 0x37b44c68283009a 0x195404e801f03aa 0xc09a80071496 0xe00c85590012) (w 0x26157819b027d 0xdc4c78e2b00c1 0x2cba006c009023a 0x49c16f86dd1cba)) (q (w 0x6e001801f00c2 0x39c39288170f45 0xc3c14d822118fe 0x19416f81fb0796) (w 0x534006811d0242 0x1d1c36480090182 0x110c00d801f015a 0x49c4e3400d8006))) (q (q (w 0x6c05681628037 0x1d1c2d987770e96 0x48400688ed1452 0xc02006c0030032) (w 0x2b04093801b82f2 0x474006807f01ae 0x15642218009003e 0x472006c0030032)) (q (w 0x14cc32a8009003e 0x2432001c003001a 0xb7c3ad400d9a3e 0x7c01c802b8376) (w 0x2364c78060806f 0x7c201bc04b006e 0x7c0a540a99aee 0x2e6001864f015b)))))) (q (q (q (q (q (w 0x1cba073c2df00c1 0xc32780b90096 0x2e6546800a8007 0x1a207ac01f0071) (w 0x2a341ef4113931e 0x4d619488b8823b 0x4f66598de510e5 0x24244708e691181)) (q (w 0x58e53080a4829b 0x40e2fc80b70205 0x216c35f8d05118d 0x2a0c8c5510f0a) (w 0x19344bd8bed00aa 0x27e43968a488327 0x207c43f874f0cba 0xb446380af016a))) (q (q (w 0x6440968709025e 0x1c9c326897b0aa2 0x1d343b088cb0e8e 0x10a42c383ce805b) (w 0x19344bd83ef145e 0x1e1437e87470e4e 0x1d4409a85b30e96 0x38a407540af8e8e)) (q (w 0x1e9c04580b307fe 0x154546812f0bf2 0x2b640e180331b1a 0x237446f854f063a) (w 0x19344bd887311c2 0x156c02c85b30e96 0x2f7c0f480a28067 0x2b34726899d063a)))) (q (q (q (w 0xfd424e8495085a 0x2cc6f28a3909e2 0x1d841e285f90142 0x22e07680e90e9a) (w 0x6345668a010511 0x23e41ef806306da 0xc741f283f9107e 0xcb46c681c31bca)) (q (w 0x22c02a812b127a 0x1c9c32685b102ae 0x1642d9873d0e8e 0xcc07680e90ab6) (w 0xf9408e879c80c7 0x2b646f287fb06da 0x1b84031887d18ea 0x1d2c3a3872702ae))) (q (q (w 0xcc2ad80590b66 0x22e39f81a880c7 0x22a051c7010286 0x20449e8657065a) (w 0xd5c05185f900aa 0x2244878de51472 0x210c47e890910fe 0xf1407480ed00c6)) (q (w 0x1642d9873d02ae 0xcc01f80330ab6 0xdcc357866280c7 0x128424f825b00ee) (w 0x117c6b88ad90c1a 0x3a443f887d18ea 0xb418a84350326 0xcc03185511196))))) (q (q (q (q (w 0x16cc3a58157078a 0x156c02c874d0ec2 0x16a45468c048067 0x2fcc0b08a2507ca) (w 0x1c9c4088cad1026 0x1642d9874b0e8e 0xce00180330ab6 0x25ec09780551b19)) (q (w 0x1f5a031c4830c9a 0x1fe440681ef01fa 0x44c02c80df00c6 0xc9a031c1570906) (w 0x1d424c869707ae 0x21c31a806d0bb6 0x2b0c4228111021e 0x144080861d0c42))) (q (q (w 0x14604e8113011a 0xcc0318559003e 0xce32a800302ae 0x79c33186a300f1) (w 0x171473584fb1602 0x54c2148031063a 0x236447088dd11be 0x1c9c326897b116a)) (q (w 0x1e1437e87470ea2 0x18e6e88c228063 0x18c1f7814d121d 0x3442c7801680db) (w 0x5e0f482650c4a 0x22fc6fd89950a9e 0x2bc1fa88bd1ba2 0x1d442ad8059026a)))) (q (q (q (w 0x16cc39e87470eee 0x1de07684f11bca 0x2304487811701e1 0x3a407680770112) (w 0x156c02c8479007e 0x16cc3a5864d12f6 0x12241e381d280f3 0x2fb407480ed09a2)) (q (w 0x15440ee8435016e 0xd5c036816700f2 0xc46f284f118de 0x1c4435f874b00f6) (w 0x16cc09e897b0e4e 0x16432687470f0a 0x2e72036c55b02e2 0x54c21480bb06b6))) (q (q (w 0x1c9c45a883111ba 0x1b440df85b30e7a 0x1d1c3a881350c9a 0x614371801280f3) (w 0x379401f8d8f01be 0x1d1c393807b00f2 0x423c80590a9a 0xc019806d027a)) (q (w 0x15445d7817e80f3 0xc09e807900f7 0x1540c240798066 0x226096813101be) (w 0x2ff4580858f0175 0x28bc21481530b8a 0x22d441888dd11be 0x1d4409a84790e4e))))))) (q (q (q (q (q (q (w 0x374434a408b8e8e 0xd5c1f7808d87ea 0x22c6da8de509e2 0x1d443938001026a) (w 0x22d2000c7470eee 0x13c4046408b822a 0x1d4409a80af1bca 0x2b2a046c7470eee)) (q (w 0x45c59684f1152e 0x210c47e88c1121e 0xa4250808b011a 0x1c2405b8bed0372) (w 0x25ec39380010aa2 0x1e409e864d0e8e 0xc019806d02e2 0xa654681868003))) (q (q (w 0x602019c1570171 0x1262000c001028e 0x284532828114de 0x5fc04481230aa2) (w 0x16cc368897b0e7a 0x21d402c854d0c9a 0x1b600088eb1016 0x15453d84cf025d)) (q (w 0x70c1bd8d8d000a 0x239c47780251d62 0x624220407991da 0x20d4473880b00f2) (w 0x1ddc4bd88ed11ae 0x6fc2d9874b0e8e 0x1b432686d111de 0x1b600088750006)))) (q (q (q (w 0xa603680291319 0x62c69e82291145 0x1cf4216857b01ba 0x15342ad85b31d56) (w 0xa1c45b833700b2 0x1954241898d0052 0x1b414880b711d6 0xa600088751016)) (q (w 0x34d2019c0070065 0x21c43b9835707d2 0x34dc19b87751c5a 0x23b44c68033116e) (w 0x1b414880b70052 0x23ac473883511ae 0x443a88ef1016 0x120c0b740018006))) (q (q (w 0x23ca014c0010c9e 0x37c01f40338c9e 0x220c03d88e502ba 0x193c47980031032) (w 0x3f4009406d8002 0x14cc4c680d3014a 0xc241802900da 0x30dc2d740138002)) (q (w 0x3448981c31bca 0x4c472816b02de 0x1154332400d8006 0x17341b68667159a) (w 0xd5c1f2869507be 0x37945b283f71b02 0x35ec3da89131472 0x240c425816b11ca))))) (q (q (q (q (w 0x19343a386d10eee 0x4c00081750152 0x193c441800d0006 0x263400080330002) (w 0x4c00081750152 0xfac4488662801b 0x2cb464c8acb08aa 0x28e46f28117032e)) (q (w 0x212c6bd88c51226 0x19344bd88e51206 0x1e1435f87470e4e 0x3400188191106) (w 0x432788f30026 0x1dbc29d80328053 0x28243ba8067066e 0x292c4528cc3131a))) (q (q (w 0x340148291059a 0x600180010026 0x120c0b7816300e5 0x4001855b11e6) (w 0x19540fe8b14801b 0x4241800d020a 0x4e1968866801b 0xa624c831f0935)) (q (w 0xce45f8dd90851 0x336c036c05f02f5 0x1fdc0f9814b04ee 0x244c7348ddf0386) (w 0x5ac48688e5118a 0x1d2c3c286bf1032 0x40018e3f0b66 0x1ce4798027001a)))) (q (q (q (w 0x21143978bbb01fd 0x1564039807f019a 0x162006c001001a 0x4c6b540738c9e) (w 0x2a341b681c307c6 0x153c02b8ad9063a 0x273a009c8dd11be 0x1994085858f1592)) (q (w 0x2b340c584330af2 0xaac1b6832d027e 0xfe410783df07c2 0x2a3407783e507ea) (w 0x376401d86a516ca 0x2441f890711f2 0x1cf43bb864d0da2 0x1d442d9874b0026))) (q (q (w 0x156c03981210e8e 0x38c3ec839e8077 0x17e442d832d0102 0x62c05080e505fe) (w 0x4fc14a8b2f003e 0x3bc10780c10556 0x15e0048071151a 0xdec1b983f9002d)) (q (w 0x379418e8bdf16f2 0x1d1c3bb84f115b2 0x153c2d9874b0e7a 0x159412987aa802f) (w 0xf1423c8057002e 0x1a2038c7470ea2 0x2c06080851d6e 0x1e60048a8d01de)))))) (q (q (q (q (q (w 0x70c16f80df00d5 0x2f7c11b846d00d7 0x35c421a84f1063a 0xf1403888cb002e) (w 0x1d2c009874d0ec2 0x4843a387510b66 0x5e01d855b00e6 0x18940858c311791)) (q (w 0x2f7c5bc8b6505e6 0x23d42788de50b8a 0x4c01d80171076 0x1b443a887770e96) (w 0x48432687470b66 0x3ba009c55b00e6 0xbc2a04017951a 0x20445128161193e))) (q (q (w 0xec00987270e96 0x1cc09087470b66 0x1e44c640138ab6 0x193c009402f800e) (w 0x342ad8073005e 0x4fa009c0030002 0x20c104848f0556 0x15dc002403b8012)) (q (w 0x1cf411081c1139e 0x1cc02b40058b66 0x1401240578ab6 0x28a400788e70242) (w 0x1ea432788eb11da 0x23ac46b88ed00ae 0xc01780131016 0x4006855b00e6)))) (q (q (q (w 0x4a419c8690800b 0xfbc59683371b22 0x241c46f88bf119e 0x1c9c326897b107e) (w 0x1e1435f87110dfa 0x3e3a38751026a 0x18c01f8b0100ed 0x1d1c3a884791ba2)) (q (w 0x16cc3a5854f1672 0x1d1c39380330062 0x22f405781328027 0x4e0b880310026) (w 0x8dc6fd806b1afd 0x22cc5c38ce900c6 0x161c0088656804b 0x10a475085150b4e))) (q (q (w 0x28bc1ba8685032e 0x1d8409a802507de 0x1ddc37e86bf0e96 0xc44bd87270ea2) (w 0x16cc3a68013001e 0x5c432687470f0a 0x1cc00280030242 0x3e000800d0ab6)) (q (w 0xdd42a7876301e1 0x34327800e8023 0x10d41ba8772801f 0x330c5048181066e) (w 0x4e1488a4b114a 0x1bf43a581970021 0x1e142d385b30cda 0x235c4768d37116e))))) (q (q (q (q (w 0x4c007880b11d6 0xc2ad8073000a 0x1544b44005801a 0x2024097830f001f) (w 0x1ca4368897b13aa 0xb7c51d84290e62 0x35c0a2872501be 0x1fc09284830236)) (q (w 0x2eb2008c64f0242 0x37c16f8a3b136a 0x7c08280d7028a 0x442ac8093085a) (w 0x193c09081250006 0x46000800d000a 0x1a24187800f1851 0x37c16f89d50d96))) (q (q (w 0x46c06b81450e4a 0x2d32007c07f0906 0x5e40c4810502a2 0x24c69e842d0106) (w 0x3c2ac88ed013a 0xc008880b11ae 0x193c09081250012 0x3e000800d000a)) (q (w 0x14cc0ad80fd0305 0x24002800f000e 0x60018001001a 0x1872001c1fb0375) (w 0x156c10840059776 0x204418e8812801b 0x237418e88de801f 0x4e32980008023)))) (q (q (q (w 0x2022008c01111c1 0x204440988051cd2 0x3e0078814804b 0x154336812f1031) (w 0x2b406f8d8d0f0a 0x120c0dd402f803e 0x216c05b8e868063 0x15e3848e868067)) (q (w 0x752002c00500c1 0xbc009805901fa 0x8c021401382ba 0x70c01c4023800e) (w 0x8e32989130046 0x2a34376831d040d 0x1c44244832d119a 0x443c280b7086a))) (q (q (w 0xb341488913001e 0x3e32981c302ae 0x401780130046 0xe6546810c8047) (w 0x55c01180439b1a 0x136c0d84023805e 0x52402d839d03a2 0x1c000883d009a)) (q (w 0x1ac007804280d7 0xbc0ab80130046 0x55c58a400f8002 0x13c1cd400f801e) (w 0x4c007802f000e 0x18c19780108047 0x401286531226 0x16cc3a5802f0522)))))))) (q (q (q (q (q (w 0x460118013001e 0x4600881c30295 0x2dfa011c04d03a9 0x4406f80230426) (w 0xa4400087850d7e 0x3e009800f005e 0x2b0c11b8cc90161 0x206405b8bcb00aa)) (q (w 0x754026864d0b62 0x156400780ad01be 0x1c14882cd0026 0x3e0008651005e) (w 0x34c46e987d51a65 0x2d22008cdef11ee 0x4e67d8d0506ea 0x41e2800d0249))) (q (q (w 0x156c531400d801e 0x61408d8105131e 0xc2012c483001e 0x35c0ea82df0eb6) (w 0x640b1855b01fa 0x940068483001e 0x1a2006c0010ca6 0x21c11a4019803e)) (q (w 0x19440564025823e 0xac030402f8002 0xbc011802f003e 0x2a340978e988057) (w 0x273c10b8a7900aa 0x37c07387850cda 0x2a018c01f005e 0xc40038eb70072)))) (q (q (q (w 0xac006800f005e 0x20644c0885a800f 0x1934368830d0536 0x7c01780df01ce) (w 0x5dc008400b801e 0x17c0068049010e 0x4ec3928061005e 0xac003800b1032)) (q (w 0x1e2d9874b003e 0x19b409780551ad5 0x180c467400b8f0a 0x185447286870026) (w 0x263c025805f0e4a 0x1afc06f885b0142 0x2064013802f0f0a 0x84a003c00d000e))) (q (q (w 0x9c40c80070046 0x1e01780df0002 0x1c03f88450009 0x7c0068559001e) (w 0x432880010ca6 0x64042898e8003 0x140b5808e800b 0x1f7c0718602800b)) (q (w 0x1ffc43e886f10e6 0x202427c8cfa800f 0x3e02f8508801b 0x33c1238c1b07c5) (w 0x46084806102aa 0x14240fd803d16d1 0x14bc00040138376 0x32200cc0050096))))) (q (q (w 0x8e0d7822919ce 0x2843af8b410935 0x2fa015c85b0f06 0x113c488849b096e) (w 0x7ec34585df064a 0x2c60d81bb0202 0x58c40c80df0caa 0x1400f800f004e)) (w 0xb8032 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,230),(1,103915460051099),(2,2031770),(3,8634058124476749676598),(4,16711606441),(5,614090803705663586579885482016),(6,8043298377925281423386),(7,131957167202459),(8,71032435615124089746980979),(9,8855495615105155285147),(10,16711286817),(11,13892952209),(12,16644964571),(13,103915929698442),(14,1121523315238363278),(15,171),(17,8671010159418519396507),(18,1080967825693319312),(19,2031823),(20,981902929555538035),(21,532374062963976959557388984346),(22,39881261968734419433389884593618018330),(25,8301854536132383203354),(27,8080493652885856215072),(29,136901479981199),(31,7932536850888888934426),(35,12148170866),(36,12685058205),(37,14698111115),(38,14698127515),(40,5050914273258622275770470217367666),(41,1013423727491358865),(43,86446497956982118374694938),(44,16108052706),(45,10470162465),(46,113811266027665),(47,10537361547),(48,12617924778),(50,12617859226),(51,9731055646),(52,11946770586),(54,12147990683),(58,98967590617230),(62,8855446081557707882526),(63,12282388594),(65,1417387),(66,1400971),(67,12684992669),(71,11409768590),(72,10537361498),(74,12617924747),(75,131957167808626),(76,16443154602),(77,120410617757835),(78,136904365744242),(79,534854176828936409132123234440),(83,15771943054),(85,117659959230487),(94,1117016964818460786),(98,824252201572737178),(99,8265105228602035347534),(101,16174686381),(106,8264825971336050040848),(108,136904701427881),(110,136903292002418),(112,124806986301610),(119,11611021454),(121,123155839672416),(122,12215074931),(123,10402668577),(124,113260235022414),(125,1540253),(126,15234998427),(129,594266230294829136962457427982),(130,100616723710066),(131,846776797584769139),(140,15772123290),(141,15772041370),(147,14698299531),(151,1288047087694594062),(155,554663030772336848386302378015),(156,594281949282553203270517260367),(159,136901547188390),(160,1121519466343170129),(164,10470228001),(167,1085468127524110502),(168,123155705323613),(170,981888084269564047),(172,136904835522726),(177,1058470171877425307),(178,1040456320774717610),(180,12148097178),(182,1368202),(185,1859722),(188,1417354),(189,1482890),(196,15033172029),(199,11879686289),(202,15503532199),(207,127005942538418),(208,1085494516138827890),(221,11812552859),(222,12416532649),(234,1277985),(236,132505043951755),(247,3689785682599610654746),(254,132506922999947),(255,127008761004201),(262,136904701657257),(263,98967590600846),(268,195611150781955346336275677201),(274,132506654687401),(278,25502195772),(285,70730425570698803507068954),(289,34156102444244242884984849),(291,113811467354278),(293,8855491120848356311070),(314,16644276257),(321,136905304703009),(328,704545),(339,12766110732555360362522),(345,75264635128894884081279129),(357,12765664862997775097882),(358,12214255649),(393,1130511),(403,14228750536),(436,972895731307823218),(473,136903762043084),(525,98968060395688),(531,1080987069898670224),(561,355801964828901393),(577,1925291),(582,8043591158639566749851),(583,98967590625448),(617,1558296054712647706),(628,8523377664983972364403),(658,29319845686869884500394006),(663,136355549864074),(665,15033663521),(672,1585320401323032608),(680,1753174),(682,15705333875),(713,1080990919330308294),(719,72544072590571531473723507),(729,424),(747,8560329705974331457736),(749,131957302050988),(765,1085494518957351078),(769,481935193209544730),(779,134705409581170),(780,124808731189362),(783,134154512908402),(790,136905640812658),(806,432),(822,3514655),(845,9003029041347177382002),(850,53332488618016),(863,3514715),(872,3547457),(876,343),(878,1130526),(881,9731956875),(898,3221487645),(900,10551929453568162258970),(909,16174415905),(910,127008023109770),(914,1277980),(921,15704604778),(924,103915862761628),(931,413),(933,3481963),(961,416),(962,428),(969,78617229123606),(972,11812429963),(973,12684992654),(1040,12214943798),(1062,23879015370781403396653070),(1069,17594266632214),(1105,11812552870),(1108,101716906524814),(1123,8043744286519219970071),(1175,1121520566459342962),(1181,2066251526631850197006),(1186,8154429267762761384050),(1223,1466506),(1235,8855419053355559501905),(1238,194067829227552),(1242,1032514536947242088814227193882),(1244,3383643),(1255,4026925088),(1263,3416445),(1267,3221479453),(1277,3416411),(1281,4868357728522676066372058765066266),(1291,128653330300989),(1296,1163402),(1309,123159933321309),(1311,1080987070167130256),(1317,128657893703713),(1323,8265127745504016564378),(1340,11812552846),(1349,114363102093451),(1350,13892722831),(1369,119311374598343),(1370,119857237147681),(1413,1085494518957400233),(1418,16644128882),(1473,1121523315976626377),(1484,12617969311018801094687),(1508,3758489632),(1509,17044175241230),(1533,131951059410974),(1549,124807925784691),(1560,7464206541237453734074509424951330),(1588,127008760971335),(1624,109412682432649),(1634,34156102444244794721402912),(1647,8634098664021563957402),(1651,113260100714639),(1656,124806650757288),(1661,517964540790104090),(1695,15503646887),(1717,11409866894),(1722,13892706443),(1723,16174686353),(1726,127558852821175),(1731,113260167282749),(1735,1080987069696835665),(1746,11806997156854105505824),(1782,15033630753),(1789,114856808354500720858873916),(1797,104576326629737570555781146),(1841,104580717400684026562592794),(1868,1080943079432912926),(1884,113813011087499),(1887,16711385121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456401 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2c2a880330ca9 0x2e00280df1032 0x2064019802b0aa1 0x8dc0538c1b0caa) (w 0x3c005806102aa 0x58c2a6801f01be 0x2e00280270032 0x6600f80370009)) (q (w 0xae000805f0a5d 0x85c01589e70e49 0x37c097805514f2 0x1e14336801f000a) (w 0x180c01587d6805f 0xbc4098809100a 0x37c0058019004e 0x1bc510400b800a))) (q (q (w 0x3f40fe8100805f 0x2c013801902c6 0x7c0dd4031800a 0x180c3fb4033800a) (w 0xde48988e5118a 0x35dc01b805f005d 0xc401380190066 0x2e00280df0016)) (q (w 0x17200cc0f701e5 0x14cc0a4805b00a6 0x2c00f80050056 0x140078274804f) (w 0x382c39940318016 0x37c02f809101f2 0x2f2c0258312806f 0x19c16580b7156a)))) (q (q (q (w 0x37c01b805b0e4a 0xc43c286bf0522 0x2c1668005004e 0x1c6c6bb81ba804f) (w 0x7c002800b004e 0xcc10b87048017 0x9e002802b0e4a 0x14013802b03a9)) (q (w 0x9c0ec8b14804f 0x7ba015c0050016 0x134c11688d71062 0x1b2436589b913be) (w 0xbc0938151061e 0x187c39282df085a 0x11c04c806d00c2 0x35dc0658ce7041e))) (q (q (w 0x89406f8033042e 0x2c00080270ca6 0x2e0158005003e 0x194c005801903a9) (w 0x592002c005004e 0x5ec247400b803e 0x20c04285551616 0x400280270906)) (q (w 0x67c07085fa8057 0xac451814f0196 0x400280271a7e 0x68400580bc8057) (w 0x14013802b00fe 0x331443a40058002 0x2e43f887d10de 0x2fa013c1031d31))))) (q (q (q (q (w 0x5e2015c4e90b3e 0x1e52017c79b1aea 0x202c40988090486 0x9a018c81517f6) (w 0x1a9409c402785be 0x5e43cd86e30282 0x1ddc16f8dfb0602 0xce0028a3b0e8e)) (q (w 0x3d400f8013020d 0x12c00d81068073 0x2dc3c9401b809a 0x208451086dd0aa2) (w 0x1554000805f0056 0x7c07a801b0072 0x1e6c02a80268087 0x15c00687d6804f))) (q (q (w 0x15440138106801b 0x10c24680170056 0xe42aa81ff0036 0x9e07a801f0002) (w 0x4201cc04b02f5 0xe4036801f0026 0x235a008c0f5004e 0x28ec67d8809005a)) (q (w 0x1e14336800d0aa2 0x442aa802b0aa2 0xf14013806d0072 0x3607a80df0002) (w 0x33c2008c0390035 0x16408380230006 0x7c07a800d0002 0xdd4634884c8007)))) (q (q (q (w 0x5b436e87330626 0x402f809101f2 0x1e5c618401381be 0x285c14e84630b8a) (w 0x36944e78bc91b0e 0x15453c80ef042e 0x1e1433681e5025e 0x1d1c3a8864d0da2)) (q (w 0x1f5c27c8e628037 0x1afc00d80239012 0x4c24680070f0a 0x15c4001855503fe) (w 0x4400680df0002 0xa2001c01f01ea 0x4bc02a80a71836 0x1e1442d866d0142))) (q (q (w 0xa9c463401b81be 0x1e0c42d801b13f6 0x28ec02c80df00fa 0xfc4d3401b8ca2) (w 0x194451d823b0d4a 0x8c384855101be 0x1c3c2866d0d7e 0xc036801b01be)) (q (w 0x1407a800d0022 0x2a3403a4003803e 0x1400a8007802e 0xc0078ebe801b) (w 0xdc75f400f800a 0x3c00687850d7e 0x7c001829101ea 0x7c0b4800d800a)))))) (q (q (q (q (q (w 0x3c0368ebe801f 0xe0028003001a 0x2acc1d989450785 0x166c0de86170c7a) (w 0x942ed820d01b2 0xd40208065010e 0x35d432886e3084e 0x40478069131e)) (q (w 0xc9c30c8b82801b 0xecc00083690926 0xd144978326801f 0x25141e1800f0b02) (w 0x86406a400f8002 0x92c5cc80ab018e 0x162c31d86d901b6 0xd242eb80210b26))) (q (q (w 0x10b427583210016 0x337c04d84e514ae 0x30c0198551046e 0x804451818b001e) (w 0x57c180873902fa 0x10401a8427001a 0x19444c78d750dc6 0xb7c0348097000a)) (q (w 0x400f808f00ca 0x3f4028400b8006 0x263c0308301009a 0x3e0028075007a) (w 0x1c72008c08701f5 0x4da00ac01d007a 0x27c05585250312 0x32c434d86350c6e)))) (q (q (q (w 0x3ae41f28a3f0b02 0x11454581510062 0x1840bc82470096 0x440af8015005e) (w 0x1944003800f02fa 0x40018097000a 0x1e00f800b01be 0x35aa007c0fd0025)) (q (w 0x263c20d803d032a 0x4e000830100c2 0x280c2a082f51359 0x363c510804b02a2) (w 0x37c10b818f19ce 0x3c39280130376 0x404b80050ca2 0xc003801f0016))) (q (q (w 0x16ac2a6820c800f 0x3400881c3091e 0x16cc3a580190002 0x75452582830b8a) (w 0x25c0028651000e 0x5ca003c0010006 0x1c04e8169010a 0xc3a005c003000a)) (q (w 0x85c16f89b50d96 0xe43cc809502a2 0x10b4023865102f6 0x1c00580dd01be) (w 0x40018097000a 0x37b402482b28017 0x11c316800b03aa 0x140018651000e))))) (q (q (w 0x1ce2001c0050c9e 0x1e08d8119018a 0x1c2aa81591af9 0xec08280091146) (w 0x34fc09f82ab1152 0x1e0018001000a 0x2602a893b0db9 0xa6c00486511bd9)) (q (w 0xec45182170562 0x22a4003803d01be 0x34fc002813f0556 0x10006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h60 h61 h62 h67 h73 h79 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456401 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3965 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1120 82),Z2034,(R Z2908 u119 119)⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,Z1349,Z2185,Z3446⟩,⟨⟨(R (R Z666 u73 73) u79 79),Z4147,(R (R Z666 u73 73) u79 79),(R (R Z666 u73 73) u79 79)⟩,(R (R Z1552 u96 96) u126 126),Z2344,Z3691⟩,⟨(R u82 Z909 82),Z1877,Z2636,Z3879⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3984,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1202 32),Z2057,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,(R u32 Z1400 32),Z2228,Z3505⟩,⟨Z722,(R u98 Z1735 98),(R u63 Z2388 63),Z3745⟩,⟨(R Z969 u67 67),(R u34 Z1906 34),Z2700,Z3904⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1248,Z2089,(R u62 Z3196 62)⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4110,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,Z1464,Z2265,Z3591⟩,⟨Z784,Z1777,(R Z2459 u64 64),Z3794⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z318,(R Z4028 u23 23),Z318,Z318⟩,(R u18 Z1303 18),(R u34 Z2134 34),Z3324⟩,⟨⟨Z621,Z4129,Z621,Z621⟩,(R u32 Z1501 32),(R Z2324 u111 111),Z3642⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1827 98),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z1072,(R (R Z2009 u111 111) u119 119),Z2859,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R Z3971 u79 79),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,Z1167,Z2042,Z2922⟩,⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1367 u31 31) u59 59),(R Z2196 u59 59),Z3462⟩,⟨⟨Z685,Z4154,Z685,Z685⟩,(R u32 Z1623 32),Z2357,Z3716⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,(R (R Z2646 u119 119) u123 123),Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3993,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,Z2062,(R Z2989 u60 60)⟩,⟨⟨Z519,Z4091,Z519,Z519⟩,Z1423,(R Z2247 u60 60),Z3525⟩,⟨Z729,(R u98 Z1742 98),(R u63 Z2396 63),Z3759⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R (R Z2721 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨Z244,Z4012,Z244,Z244⟩,Z1260,Z2102,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z590,Z4115,Z590,Z590⟩,(R (R Z1471 u31 31) u61 61),Z2275,Z3614⟩,⟨(R u32 Z789 32),(R (R Z1794 u67 67) u97 97),(R u128 Z2477 128),Z3803⟩,⟨(R Z1044 u23 23),Z1965,Z2757,Z3930⟩⟩,⟨⟨⟨Z336,(R (R Z4032 u23 23) u60 60),Z336,Z336⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3333⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,(R u62 Z1507 62),(R (R Z2328 u111 111) u125 125),Z3654⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨(R u18 Z1081 18),Z2014,Z2878,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3975 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),Z2046,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4058,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1381,Z2211,Z3467⟩,⟨⟨Z707,Z4159,Z707,Z707⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2368,Z3722⟩,⟨(R Z940 u23 23),Z1893,(R Z2671 u60 60),Z3895⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3997,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1227,Z2067,(R Z3016 u126 126)⟩,⟨⟨Z528,(R Z4099 u60 60),Z528,Z528⟩,Z1430,Z2253,Z3559⟩,⟨(R Z749 u31 31),Z1752,(R u63 Z2402 63),Z3764⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2732,Z3914⟩⟩,⟨⟨⟨Z288,(R Z4018 u23 23),Z288,Z288⟩,Z1274,(R (R Z2116 u73 73) u97 97),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z598,Z4120,Z598,Z598⟩,Z1490,(R Z2297 u61 61),Z3619⟩,⟨(R u32 Z794 32),(R u34 Z1800 34),Z2511,Z3826⟩,⟨Z1053,(R Z1983 u55 55),(R u62 Z2768 62),Z3935⟩⟩,⟨⟨⟨Z353,Z4039,Z353,Z353⟩,(R u82 Z1328 82),(R u98 Z2160 98),Z3341⟩,⟨⟨Z639,Z4138,Z639,Z639⟩,(R u32 Z1514 32),(R u62 Z2332 62),Z3670⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,Z2594,Z3861⟩,⟨(R u18 Z1089 18),Z2020,(R (R Z2884 u55 55) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R (R Z3979 u60 60) u79 79),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u32 Z1196 32),Z2053,Z2958⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨⟨Z718,(R Z4165 u60 60),Z718,Z718⟩,(R u34 (R u1 Z1669 1) 34),(R Z2379 u126 126),Z3733⟩,⟨Z961,(R Z1900 u97 97),Z2681,Z3899⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4002,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1236,Z2080,(R u128 Z3114 128)⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,(R Z1446 u96 96),Z2257,Z3578⟩,⟨Z779,Z1764,Z2450,Z3784⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z2748 u119 119) u125 125),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z305,(R Z4024 u23 23),Z305,Z305⟩,(R u18 Z1290 18),(R u34 Z2125 34),Z3318⟩,⟨⟨Z614,Z4125,Z614,Z614⟩,(R (R Z1497 u95 95) u125 125),Z2307,Z3635⟩,⟨Z816,(R u34 Z1811 34),(R Z2537 u97 97),Z3831⟩,⟨Z1064,Z1997,(R Z2800 u126 126),Z3941⟩⟩,⟨⟨⟨Z399,Z4043,Z399,Z399⟩,Z1337,Z2170,Z3424⟩,⟨⟨Z653,Z4143,Z653,Z653⟩,Z1534,(R u62 Z2339 62),Z3683⟩,⟨(R u82 Z902 82),Z1868,(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R u82 Z1109 82),Z2028,Z2901,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3967 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1121 82),Z2039,Z2912⟩,⟨⟨Z404,(R Z4048 u60 60),Z404,Z404⟩,(R (R Z1363 u31 31) u59 59),(R Z2191 u59 59),Z3452⟩,⟨⟨(R (R Z667 u73 73) u79 79),(R Z4149 u60 60),(R (R Z667 u73 73) u79 79),(R (R Z667 u73 73) u79 79)⟩,(R u32 Z1617 32),(R u62 Z2345 62),Z3697⟩,⟨(R u82 Z910 82),Z1880,(R (R Z2641 u119 119) u123 123),Z3880⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3985,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1205 u23 23),Z2058,Z2965⟩,⟨⟨Z513,Z4085,Z513,Z513⟩,(R u32 Z1406 32),Z2230,Z3517⟩,⟨Z723,(R u98 Z1736 98),(R u63 Z2390 63),Z3749⟩,⟨Z970,(R u34 Z1910 34),Z2706,Z3906⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,Z2091,(R u62 Z3197 62)⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4111,(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,(R Z1468 u31 31),Z2267,Z3595⟩,⟨(R u32 Z785 32),Z1778,(R Z2460 u64 64),Z3799⟩,⟨Z1023,Z1955,Z2753,Z3926⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4029 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1305 18),(R u34 Z2137 34),Z3325⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,(R u32 Z1502 32),(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z830,(R u98 Z1828 98),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨Z1074,(R (R Z2010 u111 111) u119 119),Z2871,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3972 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1176 u95 95),Z2043,Z2932⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1369,Z2198,Z3463⟩,⟨⟨Z694,Z4155,Z694,Z694⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2359,Z3718⟩,⟨Z917,Z1887,Z2647,Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3994,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,Z2063,Z2994⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,Z1424,(R Z2249 u60 60),Z3545⟩,⟨Z735,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2398 63),Z3761⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),(R (R Z2722 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨Z275,(R Z4013 u60 60),Z275,Z275⟩,Z1262,(R (R Z2112 u73 73) u97 97),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,(R (R Z1473 u31 31) u61 61),Z2276,Z3615⟩,⟨Z790,(R (R Z1795 u67 67) u97 97),(R Z2483 u111 111),Z3806⟩,⟨(R Z1046 u23 23),Z1971,(R u62 Z2761 62),Z3931⟩⟩,⟨⟨⟨Z342,Z4034,Z342,Z342⟩,(R u82 Z1322 82),(R u98 Z2152 98),Z3335⟩,⟨⟨Z632,Z4135,Z632,Z632⟩,(R u62 Z1509 62),Z2329,Z3661⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨(R u18 Z1083 18),Z2016,(R (R Z2880 u55 55) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3976 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),Z2047,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4059,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨⟨Z713,(R Z4160 u60 60),Z713,Z713⟩,(R u34 (R u1 Z1663 1) 34),Z2370,Z3724⟩,⟨Z948,Z1894,(R Z2673 u60 60),Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1230 u96 96),Z2070,(R Z3017 u126 126)⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,Z1436,Z2254,Z3561⟩,⟨(R Z750 u31 31),Z1754,Z2435,Z3765⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2733,Z3915⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4020 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1282 u73 73),Z2117,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,(R Z1494 u95 95),(R Z2299 u61 61),Z3620⟩,⟨(R u32 Z796 32),(R u34 Z1801 34),Z2512,Z3827⟩,⟨Z1057,(R Z1984 u55 55),Z2782,Z3936⟩⟩,⟨⟨⟨Z361,Z4040,Z361,Z361⟩,(R u82 Z1329 82),(R u98 Z2161 98),Z3351⟩,⟨⟨Z640,(R Z4139 u60 60),Z640,Z640⟩,(R u62 (R u32 Z1515 32) 62),Z2333,Z3671⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2597,Z3866⟩,⟨(R u18 Z1094 18),Z2021,(R u128 Z2896 128),Z3957⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z3981 u23 23),Z184,Z184⟩,(R u32 Z1197 32),Z2054,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z501,(R Z4063 u60 60),Z501,Z501⟩,Z1394,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z719,(R u34 Z1719 34),(R Z2380 u126 126),Z3735⟩,⟨(R Z964 u67 67),(R Z1901 u97 97),Z2682,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1239,Z2083,(R u128 Z3115 128)⟩,⟨⟨Z536,Z4107,Z536,Z536⟩,Z1447,Z2258,Z3579⟩,⟨(R u32 Z780 32),Z1765,Z2453,Z3787⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R Z2749 u119 119),Z3921⟩⟩,⟨⟨⟨Z307,(R Z4025 u23 23),Z307,Z307⟩,(R u18 Z1297 18),(R u34 Z2128 34),Z3319⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,(R Z1498 u125 125),Z2311,Z3637⟩,⟨Z818,(R u34 Z1813 34),(R Z2538 u97 97),Z3832⟩,⟨Z1065,(R (R Z2005 u111 111) u119 119),(R Z2801 u126 126),Z3942⟩⟩,⟨⟨⟨Z400,Z4044,Z400,Z400⟩,Z1341,Z2172,Z3427⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,(R (R Z1548 u96 96) u126 126),(R u62 Z2341 62),Z3684⟩,⟨(R u82 Z903 82),Z1872,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R u82 Z1113 82),Z2029,(R u128 Z2903 128),(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3969 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1158,Z2040,Z2920⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,(R (R Z1364 u31 31) u59 59),(R Z2193 u59 59),Z3456⟩,⟨⟨(R (R Z670 u73 73) u79 79),(R Z4150 u60 60),(R (R Z670 u73 73) u79 79),(R (R Z670 u73 73) u79 79)⟩,(R u32 Z1618 32),Z2351,Z3703⟩,⟨(R u82 Z912 82),Z1881,(R (R Z2642 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨Z194,Z3986,Z194,Z194⟩,Z1211,Z2060,(R u62 Z2971 62)⟩,⟨⟨Z517,Z4087,Z517,Z517⟩,(R u32 Z1411 32),Z2236,Z3521⟩,⟨Z725,(R u98 Z1739 98),(R u63 Z2392 63),Z3756⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z2710,Z3907⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1256,Z2093,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z565,(R Z4112 u60 60),Z565,Z565⟩,(R (R Z1469 u31 31) u61 61),Z2269,Z3596⟩,⟨Z786,Z1780,(R u128 Z2473 128),Z3800⟩,⟨Z1032,Z1958,(R u62 Z2755 62),Z3928⟩⟩,⟨⟨⟨Z329,(R Z4030 u23 23),Z329,Z329⟩,(R u18 Z1306 18),(R u98 Z2145 98),Z3327⟩,⟨⟨Z628,(R Z4131 u60 60),Z628,Z628⟩,(R u32 Z1503 32),(R (R Z2326 u111 111) u125 125),Z3649⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨Z1076,Z2011,Z2872,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3973 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1177 u95 95) u119 119),Z2044,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1370,Z2200,Z3464⟩,⟨⟨Z695,(R Z4156 u60 60),Z695,Z695⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2362,Z3719⟩,⟨Z937,Z1888,Z2653,Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3995,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1218,Z2064,Z2995⟩,⟨⟨Z524,Z4095,Z524,Z524⟩,Z1428,Z2250,Z3546⟩,⟨(R Z747 u31 31),Z1746,(R u63 Z2399 63),Z3762⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),(R (R Z2724 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z277,(R Z4014 u60 60),Z277,Z277⟩,Z1265,(R (R Z2114 u73 73) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z595,Z4117,Z595,Z595⟩,Z1478,Z2281,Z3617⟩,⟨(R u32 Z791 32),(R (R Z1796 u67 67) u97 97),Z2488,Z3808⟩,⟨Z1051,(R Z1979 u55 55),(R u62 Z2762 62),Z3933⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u79 79),Z4036,(R (R Z347 u67 67) u79 79),(R (R Z347 u67 67) u79 79)⟩,(R u82 Z1323 82),(R u98 Z2154 98),Z3337⟩,⟨⟨Z633,Z4136,Z633,Z633⟩,(R u62 Z1510 62),Z2330,Z3663⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨(R u18 Z1087 18),Z2017,(R (R Z2881 u55 55) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3977 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),Z2051,Z2946⟩,⟨⟨(R u1 Z426 1),Z4060,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨⟨Z715,Z4162,Z715,Z715⟩,(R u34 (R u1 Z1666 1) 34),(R Z2376 u126 126),Z3726⟩,⟨Z950,Z1898,Z2679,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3999,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1234 u96 96),Z2076,(R u128 Z3109 128)⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,Z1440,Z2255,Z3572⟩,⟨Z777,Z1756,Z2446,Z3773⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z2736,(R Z3916 u60 60)⟩⟩,⟨⟨⟨Z300,(R Z4022 u23 23),Z300,Z300⟩,(R Z1285 u73 73),(R u34 Z2119 34),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨⟨Z606,(R Z4122 u60 60),Z606,Z606⟩,(R (R Z1495 u95 95) u125 125),(R Z2300 u61 61),Z3632⟩,⟨(R u32 Z797 32),(R u34 Z1802 34),Z2513,Z3829⟩,⟨Z1059,Z1985,Z2783,(R Z3938 u60 60)⟩⟩,⟨⟨⟨Z392,Z4041,Z392,Z392⟩,(R u82 Z1331 82),(R u98 Z2163 98),Z3384⟩,⟨⟨Z643,Z4141,Z643,Z643⟩,(R u62 (R u32 Z1516 32) 62),(R u62 Z2335 62),Z3680⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R u82 Z1103 82),Z2025,(R u128 Z2899 128),Z3958⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z3982 u23 23),Z185,Z185⟩,(R u32 Z1199 32),Z2055,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4079,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1395 32),Z2223,Z3496⟩,⟨Z720,(R u34 Z1720 34),(R Z2381 u126 126),Z3739⟩,⟨(R Z966 u67 67),(R Z1903 u97 97),Z2696,Z3901⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1242,Z2086,(R Z3121 u123 123)⟩,⟨⟨Z548,Z4108,Z548,Z548⟩,Z1453,Z2259,Z3582⟩,⟨Z781,Z1768,(R Z2456 u64 64),Z3789⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R (R Z2750 u119 119) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z309,(R Z4026 u23 23),Z309,Z309⟩,(R u18 Z1299 18),(R u34 Z2131 34),Z3321⟩,⟨⟨Z617,Z4127,Z617,Z617⟩,(R (R Z1499 u95 95) u125 125),Z2320,Z3639⟩,⟨Z821,Z1824,(R Z2539 u97 97),Z3833⟩,⟨Z1069,(R Z2006 u111 111),(R Z2804 u126 126),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z401,Z4045,Z401,Z401⟩,Z1343,Z2174,Z3439⟩,⟨⟨Z664,Z4145,Z664,Z664⟩,(R (R Z1549 u96 96) u126 126),Z2342,Z3686⟩,⟨(R u82 Z906 82),Z1874,Z2623,Z3877⟩,⟨(R u82 Z1115 82),Z2030,Z2904,(R (R Z3963 u23 23) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z3970 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1161,Z2041,Z2921⟩,⟨⟨(R u1 Z408 1),Z4053,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1366 u31 31) u59 59),(R Z2195 u59 59),Z3460⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,(R u32 Z1620 32),Z2356,Z3706⟩,⟨(R u82 Z914 82),Z1882,(R (R Z2645 u119 119) u123 123),Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3991,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1212,Z2061,(R u62 Z2972 62)⟩,⟨⟨Z518,Z4088,Z518,Z518⟩,(R Z1418 u60 60),Z2241,Z3524⟩,⟨Z726,(R u98 Z1740 98),(R u63 Z2394 63),Z3758⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z2719,Z3908⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4011,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,Z2096,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z588,Z4114,Z588,Z588⟩,(R (R Z1470 u31 31) u61 61),Z2271,Z3613⟩,⟨(R u32 Z787 32),Z1789,(R u128 Z2475 128),Z3801⟩,⟨Z1043,Z1962,Z2756,Z3929⟩⟩,⟨⟨⟨Z330,(R Z4031 u23 23),Z330,Z330⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3328⟩,⟨⟨Z630,Z4133,Z630,Z630⟩,(R u62 (R u32 Z1504 32) 62),(R Z2327 u125 125),Z3651⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R u18 Z1077 18),Z2013,Z2875,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3974 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1178 u119 119),Z2045,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1375,Z2205,Z3465⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2364,Z3721⟩,⟨(R Z938 u23 23),Z1892,Z2654,Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3996,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,Z2065,Z3001⟩,⟨⟨Z525,Z4097,Z525,Z525⟩,Z1429,Z2252,Z3553⟩,⟨(R Z748 u31 31),Z1751,(R u63 Z2401 63),Z3763⟩,⟨(R u18 Z983 18),Z1929,(R (R Z2726 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z282,(R Z4017 u23 23),Z282,Z282⟩,Z1268,(R (R Z2115 u73 73) u97 97),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z597,Z4119,Z597,Z597⟩,Z1479,Z2285,Z3618⟩,⟨(R u32 Z793 32),Z1799,Z2499,Z3823⟩,⟨Z1052,(R Z1982 u55 55),(R u62 Z2767 62),Z3934⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u79 79),Z4038,(R (R Z348 u67 67) u79 79),(R (R Z348 u67 67) u79 79)⟩,(R u82 Z1325 82),(R u98 Z2157 98),Z3339⟩,⟨⟨Z634,Z4137,Z634,Z634⟩,(R u62 (R u32 Z1513 32) 62),Z2331,Z3665⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R u18 Z1088 18),Z2019,(R (R Z2883 u55 55) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3978 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2052,Z2947⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,(R (R Z1392 u95 95) u123 123),(R Z2220 u123 123),Z3491⟩,⟨⟨Z716,(R Z4163 u60 60),Z716,Z716⟩,(R u34 (R u1 Z1668 1) 34),(R Z2378 u126 126),Z3732⟩,⟨Z952,(R Z1899 u97 97),Z2680,Z3898⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1235,Z2077,(R u128 Z3110 128)⟩,⟨⟨Z531,Z4105,Z531,Z531⟩,(R Z1441 u96 96),Z2256,Z3575⟩,⟨Z778,Z1763,Z2448,Z3774⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),(R (R Z2747 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨Z302,(R Z4023 u23 23),Z302,Z302⟩,(R Z1286 u73 73),(R u34 Z2122 34),Z3317⟩,⟨⟨Z612,Z4124,Z612,Z612⟩,(R (R Z1496 u95 95) u125 125),(R Z2302 u61 61),Z3633⟩,⟨Z814,(R u34 Z1810 34),Z2525,Z3830⟩,⟨Z1063,Z1991,Z2789,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z398,Z4042,Z398,Z398⟩,(R u82 Z1332 82),Z2166,Z3385⟩,⟨⟨Z652,Z4142,Z652,Z652⟩,Z1532,(R u62 Z2337 62),Z3682⟩,⟨(R u82 Z901 82),Z1867,(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R u82 Z1107 82),Z2026,(R u128 Z2900 128),(R Z3959 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3983,Z187,Z187⟩,(R u32 Z1200 32),Z2056,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4081,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u32 Z1399 32),Z2224,Z3498⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),(R u63 Z2385 63),Z3741⟩,⟨(R Z967 u67 67),Z1905,Z2699,Z3902⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4007,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,Z2088,(R u62 Z3194 62)⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4109,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,Z1455,Z2262,Z3589⟩,⟨(R u32 Z783 32),Z1769,(R Z2458 u64 64),Z3793⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R Z2751 u125 125),Z3923⟩⟩,⟨⟨⟨Z315,(R Z4027 u23 23),Z315,Z315⟩,(R u18 Z1302 18),(R u34 Z2132 34),Z3323⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1500,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1826 98),Z2541,Z3835⟩,⟨Z1070,(R (R Z2008 u111 111) u119 119),(R Z2805 u126 126),Z3944⟩⟩,⟨⟨⟨Z402,Z4046,Z402,Z402⟩,Z1344,Z2179,Z3445⟩,⟨⟨(R (R Z665 u73 73) u79 79),Z4146,(R (R Z665 u73 73) u79 79),(R (R Z665 u73 73) u79 79)⟩,(R (R Z1550 u96 96) u126 126),(R u62 Z2343 62),Z3688⟩,⟨(R u82 Z907 82),Z1875,Z2630,Z3878⟩,⟨(R u82 Z1119 82),Z2031,(R u128 Z2905 128),(R Z3964 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

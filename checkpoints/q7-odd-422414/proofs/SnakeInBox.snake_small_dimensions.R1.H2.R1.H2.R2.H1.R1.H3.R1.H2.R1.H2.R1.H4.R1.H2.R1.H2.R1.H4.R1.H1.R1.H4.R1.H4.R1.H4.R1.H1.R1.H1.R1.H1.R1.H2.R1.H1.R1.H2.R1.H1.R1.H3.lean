import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2576210 : Store4 := (node (node (node (node (node (lf 155659) (lf 792729753094504590) (lf 136903762043033) (lf 3375473)) (node (lf 3154239495) (lf 100617327796375) (lf 1044962122311188646) (lf 11678277678)) (node (lf 5972893719) (lf 1679555) (lf 1085498367919390896) (lf 133053792796736)) (node (lf 10773348927599370633250) (lf 1080987069898653896) (lf 3482023) (lf 10773348927599370633250))) (node (node (lf 2617434119) (lf 97318524493969) (lf 1810525) (lf 83572547584016)) (node (lf 114908697043081) (lf 106115288719513) (lf 136904835670185) (lf 16241680498)) (node (lf 3959660571) (lf 1646665) (lf 136905641320661) (lf 16644595832)) (node (lf 127005875314855) (lf 14832804051) (lf 3457327) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 1466419) (lf 15101321431) (lf 138548129792016)) (node (lf 14161207443) (lf 9150449853405433495704) (lf 130857051963562) (lf 102266795671606)) (node (lf 121506572181645) (lf 13758980235) (lf 1693419988130136120) (lf 16912449626)) (node (lf 15637815465) (lf 119311441748167) (lf 3293509) (lf 15637815465))) (node (node (lf 11476885643) (lf 7852204085) (lf 16309346531) (lf 138548666662936)) (node (lf 47832446984211) (lf 12953518256) (lf 16175194287) (lf 12482986042)) (node (lf 794641) (lf 183623811153934) (lf 2072701) (lf 794641)) (node (lf 3288703019) (lf 53332287348809) (lf 3440993) (lf 3288703019)))) (node (node (node (lf 1138823) (lf 1071952929991475342) (lf 136904298930377) (lf 3506545)) (node (lf 96216999387275) (lf 100617260679318) (lf 66528037642343) (lf 12885426211)) (node (lf 101715094462601) (lf 1745101) (lf 134706483716275) (lf 14362894422)) (node (lf 1417385) (lf 1728595) (lf 3440927) (lf 1417385))) (node (node (lf 13355786375) (lf 132504104607917) (lf 139103322218709) (lf 100065222246416)) (node (lf 936845489248256140) (lf 136901614297241) (lf 1117024664621220008) (lf 105564793733166)) (node (lf 6107127819) (lf 13490512009) (lf 134706483601589) (lf 123159664394326)) (node (lf 127005875298439) (lf 16443449557) (lf 3309875) (lf 127005875298439))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 1585320401323098192) (lf 100065759117336)) (node (lf 7748434236364146507923) (lf 3959840795) (lf 16980517101) (lf 117659958689846)) (node (lf 120956816408716) (lf 7315628109) (lf 136905641107641) (lf 136354475212896)) (node (lf 1400875) (lf 122609976631495) (lf 3457359) (lf 1400875))) (node (node (lf 95118293049483) (lf 16443154611) (lf 958565) (lf 102265050841116)) (node (lf 118207768879251) (lf 1597507) (lf 1974385) (lf 131953878499386)) (node (lf 4362313745) (lf 7583965261) (lf 16980541676) (lf 4362313745)) (node (lf 11611234445) (lf 66526426882073) (lf 3162467) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 8265118743802991411352) (lf 3342709)) (node (lf 95667176464518) (lf 66524816023607) (lf 136905372803303) (lf 1335363)) (node (lf 119309428007049) (lf 6912925767) (lf 134156727894194) (lf 15033983072)) (node (lf 1368103) (lf 133605092925651) (lf 3178789) (lf 1368103))) (node (node (lf 11208417415) (lf 132503030800529) (lf 139103322218653) (lf 13087408144)) (node (lf 3422773267) (lf 106115288604825) (lf 15906660523) (lf 11677679662)) (node (lf 102814874558603) (lf 15638143177) (lf 139104664330421) (lf 136353804124246)) (node (lf 8486322021408760414342) (lf 16443416725) (lf 3506487) (lf 8486322021408760414342))) (node (node (lf 5033385995) (lf 133603213631667) (lf 123709890961617) (lf 13087473688)) (node (lf 117108525703317) (lf 12550815914) (lf 16980484269) (lf 131953610063926)) (node (lf 237593) (lf 13758980237) (lf 136905573990584) (lf 138553901154406)) (node (lf 102815948431499) (lf 999917878962176198) (lf 3342675) (lf 102815948431499))) (node (node (lf 112711552966797) (lf 1499191) (lf 1612345848116068390) (lf 10469720092)) (node (lf 118209782145171) (lf 811075) (lf 1657386792259289136) (lf 12885450816)) (node (lf 1335331) (lf 62128917192721) (lf 1949918) (lf 1335331)) (node (lf 15906218125) (lf 123709622509781) (lf 3424615) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 106114751783085) (lf 6241869899) (lf 3449251)) (node (lf 79724190736521) (lf 106115288719541) (lf 136904835915945) (lf 1335386)) (node (lf 7969822186296669536392) (lf 1035945575462789314) (lf 68727597867093) (lf 16107044931)) (node (lf 100617059377319) (lf 963886882651390098) (lf 3326245) (lf 100617059377319))) (node (node (lf 84122371432583) (lf 8855234388183685070992) (lf 1008927826794610844) (lf 126453501706256)) (node (lf 12013707411) (lf 7084382990303170461848) (lf 130857723248842) (lf 131953073193006)) (node (lf 102264984453258) (lf 1663051) (lf 1135043461982617780) (lf 15435874394)) (node (lf 11342766217) (lf 1540279456911474710) (lf 3473729) (lf 11342766217))) (node (node (lf 13624254603) (lf 8929043885775664726162) (lf 123709958062288) (lf 126454038577176)) (node (lf 3691192343) (lf 102816283967642) (lf 139104127393965) (lf 105565599039546)) (node (lf 204817) (lf 15906611405) (lf 1024059) (lf 138555109113976)) (node (lf 12550791339) (lf 999917878962077846) (lf 3490135) (lf 12550791339))) (node (node (lf 3154255887) (lf 1396146124410372118) (lf 128108608413863) (lf 133051376877596)) (node (lf 963870386017198226) (lf 1859779) (lf 132507057660081) (lf 123158187999296)) (node (lf 1368227) (lf 132506252353737) (lf 3293443) (lf 1368227)) (node (lf 1360113478899417102) (lf 136904298930391) (lf 3178861) (lf 1360113478899417102))))) (node (node (node (node (lf 548875) (lf 1071953480082866342) (lf 136904298930389) (lf 3441009)) (node (lf 122887) (lf 101167352135846) (lf 1071984270166769830) (lf 12215148598)) (node (lf 84122774184073) (lf 1745091) (lf 1085498367650955440) (lf 136352327729216)) (node (lf 1384611) (lf 1080978823225868432) (lf 3514795) (lf 1384611))) (node (node (lf 9597689991) (lf 106114751783057) (lf 53332555817045) (lf 85771570872336)) (node (lf 114910844559501) (lf 136902151184567) (lf 1117024664621465768) (lf 16912769148)) (node (lf 6107144219) (lf 14027399367) (lf 136905641320629) (lf 16912449603)) (node (lf 127004935774343) (lf 16443416787) (lf 3506479) (lf 127004935774343))) (node (node (lf 110511187435657) (lf 92487031319405306755432466) (lf 15034212566) (lf 85772107743256)) (node (lf 12013756563) (lf 9150449853405299277976) (lf 1941613) (lf 105565330604086)) (node (lf 86321998758028) (lf 112163810721930) (lf 1693419987324829752) (lf 126458870415456)) (node (lf 12416524425) (lf 119311441748119) (lf 3162443) (lf 12416524425))) (node (node (lf 13624369291) (lf 7852236853) (lf 1089997568896155810) (lf 10940022812)) (node (lf 3691175943) (lf 1581240) (lf 1958119) (lf 123157785346106)) (node (lf 794689) (lf 183623811121166) (lf 68727329366077) (lf 794689)) (node (lf 4094009387) (lf 66526963769431) (lf 3473761) (lf 4094009387)))) (node (node (node (lf 1204359) (lf 1450033) (lf 123709622395033) (lf 3539313)) (node (lf 96216999387271) (lf 1515577) (lf 62129454243913) (lf 12886237248)) (node (lf 119309428007063) (lf 116561924391106) (lf 134706483585203) (lf 737347)) (node (lf 1482921) (lf 50033618231379) (lf 3473695) (lf 1482921))) (node (node (lf 10134610055) (lf 132503030833297) (lf 123709890928797) (lf 102264245534736)) (node (lf 936845489248256136) (lf 106115288703129) (lf 16040960227) (lf 11677491246)) (node (lf 6107389979) (lf 14564335817) (lf 139104933028053) (lf 126458199326806)) (node (lf 6715398561535624495238) (lf 14564368533) (lf 3359031) (lf 6715398561535624495238))) (node (node (lf 900812294652502150) (lf 133603213615283) (lf 123710025212121) (lf 102264782405656)) (node (lf 86321931657363) (lf 3959775259) (lf 16175177933) (lf 12214550582)) (node (lf 990878240020267148) (lf 14027432139) (lf 136904835801273) (lf 138553498501216)) (node (lf 10994520700901422022666) (lf 122609976631447) (lf 3490127) (lf 10994520700901422022666))) (node (node (lf 112710479093899) (lf 12416622741) (lf 1892455) (lf 105563585773596)) (node (lf 100615582834823) (lf 581699) (lf 1657386792527921232) (lf 133053390143546)) (node (lf 6510092317) (lf 7584096337) (lf 16980541660) (lf 6510092317)) (node (lf 15906218155) (lf 66526963769429) (lf 3309923) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 9150562459341049888920) (lf 3252619)) (node (lf 95667109314694) (lf 66524279136297) (lf 132506789404873) (lf 1597603)) (node (lf 828746454143238280) (lf 127008023060679) (lf 134156727763122) (lf 827459)) (node (lf 30239724216359) (lf 118211795902611) (lf 3227941) (lf 30239724216359))) (node (node (lf 13355901063) (lf 132504104607889) (lf 139103053717661) (lf 117657408552976)) (node (lf 5570256915) (lf 136902151184553) (lf 15906463915) (lf 123156980039726)) (node (lf 85772310036618) (lf 14564270217) (lf 1135043461982863540) (lf 138552827412566)) (node (lf 3825606697) (lf 1761367) (lf 3522871) (lf 3825606697))) (node (node (lf 9597722763) (lf 133602945163411) (lf 1013431976714764496) (lf 117657945423896)) (node (lf 954862087250813074) (lf 12550815898) (lf 15906480301) (lf 133053121708086)) (node (lf 237585) (lf 14832771277) (lf 136904768684216) (lf 133057014022256)) (node (lf 12550774955) (lf 8191327264458147414166) (lf 3359063) (lf 12550774955))) (node (node (lf 918828891648401546) (lf 1396146674501828646) (lf 1612345298024710182) (lf 123155772080156)) (node (lf 118209782145159) (lf 1630403) (lf 132507192074449) (lf 13087801408)) (node (lf 352291) (lf 132506252353741) (lf 3162371) (lf 352291)) (node (lf 1062946280693907596) (lf 136903762043093) (lf 3457383) (lf 1062946280693907596)))) (node (node (node (lf 873787397950750854) (lf 97318524526737) (lf 6107586635) (lf 3506553)) (node (lf 97316511015053) (lf 101717107974297) (lf 128108608430249) (lf 15033720928)) (node (lf 972878684850667656) (lf 963880284776317062) (lf 68727597867061) (lf 16107724912)) (node (lf 96218610196615) (lf 1744981) (lf 3162411) (lf 96218610196615))) (node (node (lf 92918464454791) (lf 8855301943827497320592) (lf 1135030266232471708) (lf 131951059927056)) (node (lf 14161191059) (lf 9150449853405433594024) (lf 130857723248810) (lf 133052584837166)) (node (lf 86322065875085) (lf 6107537483) (lf 2039929) (lf 16107044954)) (node (lf 15637749927) (lf 1540279456911376406) (lf 3547567) (lf 15637749927))) (node (node (lf 10403045515) (lf 8929061900174174208146) (lf 123709823844560) (lf 131951596797976)) (node (lf 5838675991) (lf 1581121) (lf 1135039063399170220) (lf 12482797626)) (node (lf 532505) (lf 14832738445) (lf 942171) (lf 532505)) (node (lf 11745452171) (lf 999917328870719638) (lf 3539287) (lf 11745452171))) (node (node (lf 139279) (lf 101717107957927) (lf 131407143526567) (lf 136349911810076)) (node (lf 963870386017198214) (lf 696397) (lf 132506789224625) (lf 12885729344)) (node (lf 1400995) (lf 123709085524113) (lf 3326211) (lf 1400995)) (node (lf 1360113478899384334) (lf 123709622509721) (lf 3244397) (lf 1360113478899384334))))) (node (node (node (node (lf 548883) (lf 1071953480082866318) (lf 123709622493337) (lf 3457393)) (node (lf 3154239495) (lf 101167352135830) (lf 1071983720075411622) (lf 12482723875)) (node (lf 101715094462613) (lf 1679561) (lf 1990771) (lf 138551351017536)) (node (lf 1417379) (lf 1080987069898653840) (lf 3547567) (lf 1417379))) (node (node (lf 10134560903) (lf 132503030849681) (lf 53332555817037) (lf 10939924496)) (node (lf 792713258540826760) (lf 101717107875993) (lf 1080992019110232232) (lf 100067235512366)) (node (lf 3959644179) (lf 14564270279) (lf 139104664576213) (lf 16913031292)) (node (lf 127005875364007) (lf 14295916693) (lf 3522863) (lf 127005875364007))) (node (node (lf 110512261177481) (lf 102816619602099) (lf 1843297) (lf 10939990040)) (node (lf 14161240211) (lf 1531963) (lf 68727060930605) (lf 12214362166)) (node (lf 990878240020267148) (lf 1679437) (lf 136905641238745) (lf 131956428636256)) (node (lf 15637881001) (lf 122610110881991) (lf 3359055) (lf 15637881001))) (node (node (lf 13624500363) (lf 12416622771) (lf 827491) (lf 95667980976156)) (node (lf 5838921751) (lf 1581232) (lf 1958063) (lf 12483076154)) (node (lf 4362313753) (lf 183623408467982) (lf 139104664527069) (lf 4362313753)) (node (lf 7315267629) (lf 53332287348761) (lf 3490145) (lf 7315267629)))) (node (node (node (lf 1335431) (lf 62125695688749) (lf 136904298930329) (lf 3178869)) (node (lf 79174434898054) (lf 66524279136309) (lf 66527500755017) (lf 548899)) (node (lf 101715094446217) (lf 1630279) (lf 133605898215603) (lf 1597530)) (node (lf 1482925) (lf 50033618214931) (lf 3490079) (lf 1482925))) (node (node (lf 11208351879) (lf 106114751733905) (lf 139103322218701) (lf 105562780467216)) (node (lf 936845489248239752) (lf 136902151184565) (lf 16040960171) (lf 13087653934)) (node (lf 85232590957988797898440714) (lf 15638077641) (lf 139104933028021) (lf 131955757547606)) (node (lf 8486322024707362447522) (lf 16443482325) (lf 3424567) (lf 8486322024707362447522))) (node (node (lf 900812294652559497) (lf 133602810945683) (lf 123710025212113) (lf 105563317338136)) (node (lf 99516071190675) (lf 102816351084699) (lf 16175177901) (lf 123157516910646)) (node (lf 120956816359564) (lf 14832738507) (lf 136905574121688) (lf 131956831289446)) (node (lf 102816082665643) (lf 118211661586583) (lf 3539279) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 16443187381) (lf 1612345848116297798) (lf 13087506460)) (node (lf 118207768879239) (lf 614467) (lf 1657386792527921200) (lf 136351925076026)) (node (lf 6509764625) (lf 6510223377) (lf 16980476124) (lf 6509764625)) (node (lf 11879686285) (lf 66526963769417) (lf 3342691) (lf 11879686285)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 9150593986187708924056) (lf 3375481)) (node (lf 3288473615) (lf 66524279136281) (lf 132506789404841) (lf 14362632278)) (node (lf 972861642219094152) (lf 118210990497927) (lf 133605831098546) (lf 15435874371)) (node (lf 56628540153895) (lf 133604958691475) (lf 3260709) (lf 56628540153895))) (node (node (lf 13356032135) (lf 7084346957107568115856) (lf 139103053652125) (lf 9664413712)) (node (lf 10134659219) (lf 136902151184537) (lf 16040878251) (lf 11677769774)) (node (lf 102265051635858) (lf 15638012041) (lf 1117027414004367540) (lf 15033172058)) (node (lf 11879653543) (lf 47834326425623) (lf 3350935) (lf 11879653543))) (node (node (lf 10403029131) (lf 133603213598867) (lf 123709958095064) (lf 10201284632)) (node (lf 954862087519248530) (lf 12550750362) (lf 139104396091597) (lf 136351656640566)) (node (lf 532509) (lf 15906513101) (lf 1024115) (lf 138554572243056)) (node (lf 11611234443) (lf 999917878962176150) (lf 3424599) (lf 11611234443))) (node (node (lf 918828892453707914) (lf 1396146674501828630) (lf 128108608643271) (lf 126454307012636)) (node (lf 819738705199775878) (lf 1663171) (lf 132507057856721) (lf 117660629778496)) (node (lf 417827) (lf 123709085556881) (lf 3187075) (lf 417827)) (node (lf 1433647) (lf 119311441764505) (lf 3506535) (lf 1433647)))) (node (node (node (lf 1105927) (lf 132503030849709) (lf 6107586587) (lf 3187075)) (node (lf 114908697059469) (lf 136901614297269) (lf 136905372803241) (lf 15436374118)) (node (lf 972878684850651272) (lf 1035937878814244998) (lf 112434676543674628493180980) (lf 16241942642)) (node (lf 127005338443943) (lf 5973385299) (lf 3359023) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 8855301943827497287824) (lf 1135030266232406172) (lf 133050571571216)) (node (lf 10403111059) (lf 9150449853405433594008) (lf 130857723052202) (lf 136351119769646)) (node (lf 121506572230805) (lf 6107521035) (lf 1693419988130267224) (lf 16241279066)) (node (lf 12416589993) (lf 1540278906820018198) (lf 3178821) (lf 12416589993))) (node (node (lf 11476787339) (lf 3825639475) (lf 1859683) (lf 133051108442136)) (node (lf 47832447000599) (lf 1441187618913452080) (lf 1974511) (lf 13087752250)) (node (lf 794649) (lf 15906480269) (lf 942139) (lf 794649)) (node (lf 12550758539) (lf 1777753) (lf 3318163) (lf 12550758539))) (node (node (lf 3154255887) (lf 101717107957911) (lf 1071984270166999238) (lf 138548935098396)) (node (lf 963870385950048390) (lf 11953940565911115726914) (lf 1085498367919587536) (lf 126456722931776)) (node (lf 1466531) (lf 132505178546321) (lf 3350935) (lf 1466531)) (node (lf 1360112928808026126) (lf 136903762043081) (lf 3309933) (lf 1360112928808026126))))) (node (node (node (node (lf 9518817198302440800262) (lf 1071953480082833550) (lf 136903762026649) (lf 3482023)) (node (lf 385039) (lf 101167352037526) (lf 1908841) (lf 12483584058)) (node (lf 119307280507029) (lf 1745097) (lf 134706483716307) (lf 14362001475)) (node (lf 1482915) (lf 1080987069898621072) (lf 3326235) (lf 1482915))) (node (node (lf 11208302727) (lf 106114751766673) (lf 68725987057755) (lf 95667175669776)) (node (lf 936828446616682632) (lf 136901614297257) (lf 1117020816129196200) (lf 102266258800686)) (node (lf 3959644171) (lf 15638012103) (lf 139104664576181) (lf 14362034262)) (node (lf 127005338427527) (lf 14832836821) (lf 3277107) (lf 127005338427527))) (node (node (lf 110512261243017) (lf 133602945179827) (lf 6510288977) (lf 95667712540696)) (node (lf 14161436819) (lf 3959840811) (lf 13429788191944442740780) (lf 13087719478)) (node (lf 120956816408724) (lf 7315497035) (lf 136905641238713) (lf 133055940280416)) (node (lf 15637749897) (lf 122610110881943) (lf 3440975) (lf 15637749897))) (node (node (lf 86321394720907) (lf 12148170901) (lf 893029) (lf 100066027552796)) (node (lf 100615582834835) (lf 12953518256) (lf 16040911023) (lf 126456320278586)) (node (lf 6509797401) (lf 1712209) (lf 139104597410012) (lf 6509797401)) (node (lf 11879686315) (lf 66526426882121) (lf 3514795) (lf 11879686315)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 136903761928345) (lf 3309941)) (node (lf 95667176464522) (lf 35737953558553) (lf 66528037642281) (lf 1597475)) (node (lf 119309428007061) (lf 6912811079) (lf 134156727894226) (lf 15033172035)) (node (lf 98967590600866) (lf 102158438020455122562727954) (lf 3522847) (lf 98967590600866))) (node (node (lf 13355835527) (lf 132504104607913) (lf 123709890863261) (lf 9664225296)) (node (lf 5570224147) (lf 136901614280857) (lf 15906660555) (lf 117659421818926)) (node (lf 102814874558611) (lf 14027399305) (lf 136905641074869) (lf 133055269191766)) (node (lf 8486285992611741450374) (lf 14832803989) (lf 3473719) (lf 8486285992611741450374))) (node (node (lf 5033287691) (lf 102816619585683) (lf 123710025179345) (lf 10201096216)) (node (lf 99516339658901) (lf 102816283967642) (lf 16980484301) (lf 126456051843126)) (node (lf 157231907782670) (lf 15906480331) (lf 136905574121656) (lf 136354877866086)) (node (lf 11745468587) (lf 122609976533143) (lf 3293523) (lf 11745468587))) (node (node (lf 112710479126669) (lf 16443154581) (lf 1612345848116297766) (lf 117658213859356)) (node (lf 118209782161559) (lf 680003) (lf 1657386792527724592) (lf 138550948364346)) (node (lf 6510092313) (lf 7583965201) (lf 1958111) (lf 6510092313)) (node (lf 15906250925) (lf 66526963769369) (lf 3359079) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 62126769446929) (lf 6241869907) (lf 3424633)) (node (lf 5435957263) (lf 66524816023577) (lf 136904835915977) (lf 737315)) (node (lf 972878684850667668) (lf 127008023044231) (lf 2007157) (lf 15436636262)) (node (lf 56628540203047) (lf 133605092909203) (lf 3309861) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320616) (lf 1135030266232471756) (lf 123154966773776)) (node (lf 10403094675) (lf 136901614182553) (lf 15235375275) (lf 126455514972206)) (node (lf 102265051635850) (lf 8560262142083443769480) (lf 1135041812513849524) (lf 827482)) (node (lf 12416524455) (lf 1540279456911474758) (lf 3440961) (lf 12416524455))) (node (node (lf 11476770955) (lf 6863008549520194945170) (lf 123709958095056) (lf 123155503644696)) (node (lf 1237015) (lf 102816283967642) (lf 139104396091565) (lf 138550679928886)) (node (lf 794653) (lf 14027432077) (lf 1024091) (lf 138554706460786)) (node (lf 102816082649227) (lf 972895731106496662) (lf 3473751) (lf 102816082649227))) (node (node (lf 1171471) (lf 1396146674501730326) (lf 128108608643239) (lf 131951865233436)) (node (lf 963853893275631750) (lf 1728707) (lf 132507057856689) (lf 12885639232)) (node (lf 811043) (lf 132505178579089) (lf 3285391) (lf 811043)) (node (lf 1360113478899417126) (lf 123709622509769) (lf 3539303) (lf 1360113478899417126)))) (node (node (node (lf 1543626759) (lf 106114751783081) (lf 6107521051) (lf 3383707)) (node (lf 97316510998665) (lf 106115288719529) (lf 132506789159081) (lf 16107462768)) (node (lf 1269787) (lf 1035945575395639430) (lf 139104933028083) (lf 16643981379)) (node (lf 100616656707719) (lf 14564368595) (lf 3440943) (lf 100616656707719))) (node (node (lf 110511187370119) (lf 8855301943827363070096) (lf 1135028616360984732) (lf 136349106503696)) (node (lf 12013723795) (lf 9150418326558640242840) (lf 129757540335786) (lf 138550143057966)) (node (lf 121506572230797) (lf 12175256454401242972170) (lf 1693419988130267192) (lf 16643981402)) (node (lf 11879653513) (lf 122610110882003) (lf 3227973) (lf 11879653513))) (node (node (lf 13624270987) (lf 4094074931) (lf 13060808269526108487714) (lf 136349643374616)) (node (lf 3691175955) (lf 12953518256) (lf 16175194343) (lf 117660227125306)) (node (lf 532497) (lf 183623811153990) (lf 745531) (lf 532497)) (node (lf 6862972516324592599178) (lf 53332287348821) (lf 3375457) (lf 6862972516324592599178))) (node (node (lf 3154239499) (lf 101717107859607) (lf 1071984270166999206) (lf 11677319203)) (node (lf 1253401) (lf 1646787) (lf 1085498367919587504) (lf 131954281152576)) (node (lf 1859747) (lf 132506252353681) (lf 3449251) (lf 1859747)) (node (lf 97318524510375) (lf 119311441666201) (lf 3342701) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6e31b82150d65 0x1aa2233c467098d 0x18b23aec215042e 0x1d763ae86270426) (w 0xc2a3afc36b06bd 0x1d7427847618656 0x1d9630f85ee8ec7 0x17c43b3c6190b3d)) (q (w 0x1d0c24487488ed3 0x1db630c86168ed7 0x1dbe30b86190c05 0x11f23b8c12b0dc5) (w 0xffc185477388c2 0x167630f859c8eeb 0x1dde30b86190bc1 0x18523bcc4890a79))) (q (q (w 0x1d9430a477b8c3e 0x12243bc846d0efb 0x1e062c085f28eff 0x16aa3c1c1b70509) (w 0x6ec25447858ef6 0x1e2630f86008f0f 0x17ea2c7c5850b1d 0x131c2c985fb8c26)) (q (w 0x131c2fd85be8b27 0x76410445bf85fa 0x184e0cb81f68bf7 0x1e2e08f81c905a9) (w 0x162a3c6c59d0c01 0x12e23c7c5a10c0e 0xf623c8c2f505f2 0x12243b1479381da)))) (q (q (q (w 0x58c0af86368ec7 0x5f412a801a8f2b 0x1e6614882728f2f 0x13b23cdc26d0a71) (w 0xf62107c20f091e 0x17ba247c3230656 0xc8c18e479d8f12 0x81402f84bc8f3f)) (q (w 0x1e860e7821d099a 0x7ea3d1c26504ad 0x132427e47a58b3e 0x1ea620085528f4f) (w 0x63a3d5c51f0a25 0x1a5400d47ad8556 0x179c2f247af8e12 0x1ece30385c88f63))) (q (q (w 0x11623dac22f05cd 0x179c2e547b786f2 0x16b23ddc5a30f73 0x10c40a647bd8afe) (w 0x1b842ab86ee8f7f 0x1c942ab870c8f83 0x1c3434c801a8f87 0x1b8409781310d33)) (q (w 0x1a8c392801a8f8b 0x1bcc345801a8f8f 0x1a6c388801a8d17 0x1b74343801a8d37) (w 0x10b4214830a8d0f 0x1f2e0f782e48f93 0xac43d647cd8ada 0x1dd61fa87748f5b))))) (q (q (q (q (w 0x7ec2d0c5810b41 0x4409a45b98b72 0x187c2d54135826e 0x16ae2c185b0826f) (w 0x16243e7c6190ba9 0x1f4e30f85d28fa3 0x1ef42c447d58c2a 0x13c42c2860a8faf)) (q (w 0x16342d582788c17 0x1f6605e80fc8b57 0x1a0e36386830035 0x171a2c2c5850b49) (w 0x86417247db8f9e 0x1f7e3e985de8fbb 0x1d222c1c5830b19 0x1f8636686f90522))) (q (q (w 0x165412185770b4d 0x165634a818e8aef 0xb422d3c5bd05f9 0x1a563d6817b02fa) (w 0x1662351c6a3031d 0x8222bec1810afa 0x147c2a8459980b6 0x1f9622085708fc7)) (q (w 0x1f9e17081e705a1 0x1fa6169806105a1 0x1fae0bc817d0511 0x1fb617982f707b5) (w 0x6023f7c1d90979 0x147c28845938b26 0x1fce23084ba8fe3 0x11c23fac61f0b89)))) (q (q (q (w 0x147c2a647f78be2 0x15fe2bf87f68ff3 0x16b23fbc7810bad 0x8a417245ad8ece) (w 0x1fee30c85c68ecf 0x1ff617982f90909 0x15bc0eb859905a9 0x1a04356801a8b33)) (q (w 0x1fb43f5801a8fff 0xebc09e80d48fd7 0x99c06a4801816e 0x1e7e3cf85029007) (w 0xe4e1fa839307a9 0x129a0d7c179035d 0x201628084ff065a 0x201e073824f0509))) (q (q (w 0x202619583310a05 0x12f2405c5810c09 0xf8c35e480d80c6 0xd5426d480f8d5e) (w 0xb040c582bc9023 0xb063c684ec857b 0x6b211ac1bd0469 0x65c39c4813836e)) (q (w 0x90416848158d96 0xcda40cc1c9102f 0x994169481b838a 0x207e2d681fc903b) (w 0x1a410c61d0ae5 0x150a2b9c5750ae6 0x197a2bac2770f0a 0x6b2411c28f0522)))))) (q (q (q (q (q (w 0x65c23941ad82f2 0x118e0bf8462904b 0x13022c0c5810b5d 0x12ea413c06100c6) (w 0x1302414c1c90986 0x7ea415c05d00be 0x132425d482d8f1a 0x1e263c485c4905f)) (q (w 0x15aa418c5170acd 0x13242b348338a2e 0xb0616081f8906b 0xf4a41bc3a90a69) (w 0x20e600c877501d2 0x20c241dc2690ad5 0x6d4102483d8986 0x16062c085f2907f))) (q (q (w 0x17ce26185170ad1 0x9ca420c4c30ad9 0xeb42b64843832e 0x170e30e85c2908b) (w 0x13ba423c3330159 0x84431d48498416 0x8460fa82130d72 0x1c0a425c7d30c01)) (q (w 0x18642f8484d852a 0x21461d3830a909f 0x129a3bdc77b0b89 0x129e27e85010382) (w 0xc2a429c3a90615 0xc2a42ac3f107ee 0xe8418548578812 0x154c136853690b3)))) (q (q (q (w 0xfa42a0485b8a9a 0x8f40c4823a90bb 0x4de09b86008477 0x8f6238858104ed) (w 0x15342a881c50949 0x217e0e085528b03 0x2042430c5170a7d 0x182c2d248638f96)) (q (w 0xa140db81ae8b4b 0x6a432c2890c17 0xb92322c6510c8a 0x219e0c5818d0472) (w 0x16f2434c60309e1 0x208617e80071042 0x6a435c0690285 0x6f415f41838306))) (q (q (w 0xc2a436c2e505c6 0x1174288486f86f2 0x21ce128828890e3 0x21d622c835308a9) (w 0x115243bc25105b1 0x159a43cc4570656 0x114185487b8752 0x21f6192831a808b)) (q (w 0x10ee21d83090879 0x10f6353855f0d61 0x1a9243fc5e70c11 0x944169488190e6) (w 0x1e4e3ba87929107 0xb52442c3ad0a1d 0xc4435b488783ba 0x12841fe854c9113))))) (q (q (q (q (w 0x15340e285509117 0xf6c19283d4911b 0x22462b586be911f 0x1cea2bbc5770301) (w 0x138c3f948938abe 0x225612885148fe7 0x208244bc37508ad 0x143a44cc33b067a)) (q (w 0x1244281489b88c2 0xe341c58820913b 0x102c202830a9043 0x215e2018856913f) (w 0xb42437c37310dd 0x54c32148a184d2 0x8c02548a38c42 0x822452c0ad0152))) (q (q (w 0x21fc2f2483f907e 0x229e128851090ff 0x95a454c5570d61 0x14e2455c26905aa) (w 0x9ec0c7855309a2 0x145413488ab0342 0xc9c1cc847f0a1e 0x12ec18d887d060e)) (q (w 0x12a243ec4610ade 0x14a4290818f099a 0x22b62af86a69157 0x6ac457c6b11106) (w 0x1a0423e84850376 0x1afa458c4610ade 0x22d629288b38aae 0xf24189850f0616)))) (q (q (q (w 0x18c35888b110fa 0x1ab434084c10682 0x21f600884610ade 0x14540ee852904ad) (w 0x1a04230887d0a1e 0x221c35348b18022 0xb8c35448878abe 0x221e44386b0916f)) (q (w 0x53c45cc41d0779 0x1724303858b0bae 0x1f2e3e587ac8b93 0x55c08e80d10cc9) (w 0x22f626486be9177 0x1f2c17148bf8aae 0x994266818e9183 0x230e2a8888d0b02))) (q (q (w 0x121c2a7828b04e9 0x179c2d885f508da 0x1a94462c3bb0bb2 0x37432348c78482) (w 0x1abc18888c7080e 0x117446183dd07e6 0x1a04290850f0a26 0x1ae2463c6b70d4a)) (q (w 0xdac27548bd917a 0x1aa446086469193 0x1104359816302ba 0x37446248c18d02) (w 0x230c1ee84070c8e 0x1a0429085130482 0x110a461c6a50d6e 0x122445e48c5888a))))))) (q (q (q (q (q (q (w 0x22f62fa846d0aae 0xd9c22d84291165 0xf9c1c6889906be 0xeec1de808307ba) (w 0x16342e585d9029e 0x1ac407288bd0bce 0x230c35e88c50d66 0x1aac46086af0622)) (q (w 0x1a941cd86b50cfe 0x184260845d023e 0x22c435b856f110e 0x16360ee88768107) (w 0x11fa443c8af0105 0x22c60d088af892a 0x11b2460c22d05cd 0x10f2461c5eb08be))) (q (q (w 0xb42465c51304a2 0x1ac445688cd84a2 0x20e041888700c2 0x1ac4443c8b50a1d) (w 0xb62041c083095e 0x10f43cb85150962 0x22a435f443d8d5a 0x30c2898525119f)) (q (w 0x1ab4041801b087a 0x232c46340838d02 0x12c4168443d8a42 0x232e44a8251118f) (w 0x23460cf82a5050d 0xfd401c87cb1175 0x58c32386270d52 0x1acc340815d02c2)))) (q (q (q (w 0x44a3e5c0830882 0x22d428948bb8072 0x22b635888ad04a2 0x221e45e845d110d) (w 0x116c0f8842b00e9 0x1ec3138039014e 0xd7c1b2836700ee 0xfa41c686471132)) (q (w 0xeec1de83dd07ce 0x221c2f385cb0bb2 0x1ac445686a501ca 0x1abc18888c50d66) (w 0x1aac21e86bd0f96 0xe6c18486b50cfe 0x1adc041801d0012 0x172e3568342887b))) (q (q (w 0x63c26d81a3115d 0x221e01a847e8f97 0x1f2c0c488ab08fa 0x118428785290a4a) (w 0x15bc041843d0612 0x13d42a640838d02 0x22ae2558570887b 0x1e7423648ad8a1e)) (q (w 0x12241b5879d89d6 0x17662f385d8915f 0x1e5a456c8b51159 0x20c45648bd83ba) (w 0x1eb417340838d62 0x22b618e83d08f5b 0x12243bc876f09d5 0x16ca462c6b70d72))))) (q (q (q (q (w 0xcc1ea45b38b76 0xdac46245bb87a2 0x21fc22448c58d72 0x16ec456487f89d6) (w 0x82c0548626915b 0x154a04ac077012a 0x133c45948d3854e 0x1ab4041830b11ab)) (q (w 0x235e1fc85808107 0x6ba46cc3f908a5 0xa0c14288db8062 0xa140c588da91bb) (w 0x121c3ce48db8506 0x20e04186b091bf 0xe7c470c3a30b01 0x20c35688d50616))) (q (q (w 0x13ac42583b691c7 0x203c425c36b0622 0x235418583910d5e 0x1ae447186bd0912) (w 0x20c1c484c30d5a 0x22fe45f86b30d6e 0x1af440784891095 0x13bc04a836291ab)) (q (w 0x187c30c86010b8e 0xdac1db85d30baa 0x154c22f88de812b 0x63c2ee82b70bd6) (w 0x191c17e85230b82 0xf841f283df0b02 0xf8645f86b087bf 0xc2c1ac835508a5)))) (q (q (q (w 0x22fe26788ce8bab 0x237e185885711c1 0x1ab404183e1117e 0xe8421e845291c3) (w 0x132c18588570746 0xf8404186ad11c2 0x17a430e85bc887b 0xe8422945bd85fa)) (q (w 0x22fc356830b073e 0x16f21f0c08307c2 0xedc19d845f07ce 0x1714188835f0f3a) (w 0x1804303861f0bae 0xf841b384eb0c0a 0xe6c1c886b10d5e 0x1ae424488bf0616))) (q (q (w 0x1ab435a867f0d56 0x20c1c484c30a0a 0xf8635b843d0d7a 0xf8421ec4dd0ae1) (w 0xe4445f830a87c3 0x203a302c0830d5a 0xc4404a83dd07be 0xd54269835d06d6)) (q (w 0x1a0433f86ab068a 0xe2426185050d6a 0x1abc35c86b70106 0x160446a40958c0a) (w 0x254185839f0746 0x130c35686050d5e 0x1ae435b80830712 0xf7e244846c812b)))))) (q (q (q (q (q (w 0xd7a302c36708b5 0x187c26085c50672 0x13ac3ce860108ba 0x158426d81eb0c0a) (w 0x1abc188856f0986 0x224435c84890882 0xe7c1d183a10d7a 0x1ab445f830b11be)) (q (w 0xf8404a86b30106 0x8cc3d640958d6e 0x57435486270c8e 0xf86340816302c2) (w 0x25604a84c9119d 0x126423f81b70aa5 0x181e0ef84c08c0b 0x1eb629182470a21))) (q (q (w 0x147c18583a10ad5 0x138c2b84891899e 0x22ca46ac095117f 0x1ac435680831122) (w 0x11fc01a831a9123 0x1e1c24248b388fa 0x121c275478788fa 0x187c30088b306d6)) (q (w 0x1abc40783b70ba6 0x130c35688d50792 0xc3435c80830712 0x118427188910f0e) (w 0xf042ea48d5812a 0x20c35683c90722 0xe842b587ca8bab 0x6241cc83090746)))) (q (q (q (w 0xc6c254800b0316 0x1ab434085d51166 0x138c44887870106 0x2354359809508c2) (w 0x2246248854c8bab 0x1212303c3430c0d 0x181c004831b0356 0x12540c782470496)) (q (w 0x144427184611166 0x132c18583910746 0x1ab434085d5099a 0x20e04a84610106) (w 0x1afc04ac51f0ad1 0x159a2eac0830aae 0x175435846078a3e 0x122c2ee88c291ab))) (q (q (w 0x7c00388210af2 0xedc1dd833d071a 0x17142e9875f06c6 0x177c2f3861f0bea) (w 0xdac18884490bca 0x230e0dd84a48917 0x237e1dd80db0c8d 0x1f7e1dd87df0891)) (q (w 0xf441ed80ef0829 0x238e2e082fc91c3 0x165c23685dd061e 0x6cc287818108ba) (w 0x13c428b85190a36 0x17d430487790a86 0x13142f285e70c36 0xdac244887f0892))))) (q (q (q (q (w 0x145c22e850e861f 0x14541348538898b 0x109c18745198a1e 0x112420c875e861f) (w 0x187c30c85df0b8e 0x146e1b585ef0be2 0x18642cbc1e510d1 0x23142fc8617098e)) (q (w 0x17a428b861d0a7a 0x1aac22e845f0a1e 0x122428286b50cfe 0x131e35c836b0d6e) (w 0x177c22484210acd 0x1dfc2f785170c3e 0xdac35b848908da 0x108441845f98d72))) (q (q (w 0x177c30a84490ef2 0x15a428482d08c2f 0x1a9c0ee84bf0c33 0x3a400d83410abe) (w 0x17e418683db01da 0x22b41ee8415098e 0xd1404186810d66 0x235435e86ad0616)) (q (w 0x15b23bfc8a90d7e 0x20c3bf88318f92 0x1dfe45486bf0d5a 0x131e18884c70bf1) (w 0xd1435b8083101e 0x17e635f86af0d7a 0x1dfc2fc88310d65 0x20c45486bf0d62)))) (q (q (q (w 0x17e646a86ad0616 0xfac2dfc1e50b7d 0x185c27584f107da 0x122435a86ab0c02) (w 0x1ddc29e46178d7e 0x15a421085170892 0xdac35f84890ada 0x12f23bfc6b90d6e)) (q (w 0x3a400d834103ba 0x11b418683d701da 0x17042ee85eb08be 0xfb41f5864705fa) (w 0x1a9c3bf83dd07de 0x1a0433f86ab0abe 0x122428286ad0d6a 0xdac30b861f0bde))) (q (q (w 0x155c35b83450d72 0x1af422086b30d62 0x1aac18742fd8ade 0xd1435b86b50cfe) (w 0x131c35f430f8d7a 0xd1435b880f061e 0xbf435786bd0d72 0xc3e41886be85fb)) (q (w 0x17e417e86b30aae 0x20c356830b11aa 0xddc28042fd8d62 0xf5407486468683) (w 0x1afa263c3dd07de 0x22622e0c5570ada 0x1234010838d0716 0x11b4239835f076e)))))))) (q (q (q (q (q (q (q (w 0x187c2fa85c50ba6 0x1f7c2f285df0bce 0x1702010c3110892 0x20c2ea84a706a6) (w 0xbf426e86ad0616 0x8cc31342fd8d62 0x12360b181610d52 0x17162ab85690d7d)) (q (w 0x129a2e9c0e504e9 0xfc445645d589ba 0x12e403283428bcb 0xf7c35c45e78976) (w 0x1fec2f845ef8d6e 0x149421485668be3 0x109c2b386be8bf3 0x19fc35580210842))) (q (q (w 0x62440246178d6a 0x17121f0c3e1091a 0x20c17e86b1116a 0x115c1d3845885fb) (w 0x17163e48566891b 0x172a30fc3110ebd 0x1ac22e5c30900ca 0x172c185834d0b82)) (q (w 0x118427184b90d5a 0xbf604182fd0fe6 0xeda2e0c49109f9 0x22a418745cb8faa) (w 0xa0a187c0830d5a 0x1542340c2850062 0xbe4231477f8546 0x1fee05c880288c7)))) (q (q (q (w 0x6aa12dc17d04b5 0xbdc1cc41ab82f2 0xc7e179831e8733 0xc6a18cc2f30631) (w 0x5f412c431b85e6 0x77e0bd81de84b3 0x6c21a1c2f50685 0xbcc18e41b182f2)) (q (w 0x95e0be8256863b 0x204a3d1c17d0f45 0x110446c480382f2 0x11a6234851c900b) (w 0x72a19fc2ed067d 0x5d4121417382e6 0x90e177838e8397 0xe4a1c7c17708bd))) (q (q (w 0x3ac468439381d2 0x147627087a088bf 0x20823d0c2ed1131 0xbcc3cf481385de) (w 0x1f2e00687ca8f3f 0x1a010c3e30041 0x15ec00345798af2 0x6062c88180800f)) (q (w 0x166a2bdc61d0bd1 0x17742e745918c3a 0x15e62ee85788b37 0x161a2e7c5dd11c5) (w 0x16d400345878b6a 0x5e60bc801a800f 0x6a0c3c1870035 0x5c400d417f82fe))))) (q (q (q (q (w 0x5ee0bd801a82e3 0x6a0bec17d0035 0x1a4400d4185830a 0x177634e801a8b6b) (w 0x6a2f4c6a10035 0x198c00d461d8d3e 0x6e312801a8cc7 0x63a006c00d031d)) (q (w 0x5c0c740138026 0x63e349818e802f 0xe3e23282f1071d 0x5c20bfc2f902fd) (w 0xba42da41718d1e 0x16d638b85dc88cb 0x18722eec71d0bd1 0x19b433145e98e36))) (q (q (w 0x6e318801a8c3b 0x1de2312c0611019 0x17ac1c745cb8b96 0x5f418b83988cc7) (w 0x340be468f818e 0x30443246918026 0x15e42d446938016 0x15043ea83b88b53)) (q (w 0x1a7e1d088848d3b 0x1a8628883a30a29 0x1e1a3eac0570289 0x1484448480d861a) (w 0x21a606083989043 0xa1a442c0c70731 0x10bc44b48998352 0x22d626f85709153)))) (q (q (q (w 0x4c00b800d0ffd 0x21c6120887091a3 0x1ffa46ac4770505 0x100c41048d9862e) (w 0x1a7606e869c8807 0x208635d855b0d61 0xacc46848e3861e 0x1e241af48e5855a)) (q (w 0x130c42448e789d6 0x136a424c56d05ca 0x23ae26088e983d6 0x5e2476c7870d6d) (w 0xa5434e48ef805a 0xc3418888ec8d3b 0x1a4e063869291db 0xb92478c2a105c5))) (q (q (w 0x2dc06948f38416 0x12e247ac14d0292 0xd9c30b48f7869a 0x118428386b7094e) (w 0xbf404186bd08ba 0xd4c41a461789ba 0x13742308507094e 0x23ee210856c91f3)) (q (w 0x138c0ee88d90f0d 0xe5c04187f308c2 0x149c46848d985fa 0x13f441a849511fb) (w 0xd2c1a681d3094e 0x1ab42f384b90976 0xc2a47fc4dd0106 0x15b4480c433086a)))))) (q (q (q (q (q (w 0x240e35681570cca 0x164a482c1c70235 0x13c40f282610366 0x1de4244887f0a86) (w 0x21ee1d3887a8b27 0x11f2483c16f0c8d 0x242618984df0926 0x11f2485c23305c9)) (q (w 0xc142f3490d8626 0xac415588d0921f 0xc9c19184fc9223 0x140419684fe9227) (w 0x1dce2718772922b 0x12e248bc4610a31 0x246e271891988c2 0xce4182880d0ebd))) (q (q (w 0x138c23084b90bce 0x150c1308468901b 0x14941c8850e88d3 0x11a6234853c923b) (w 0x1a48fc5270a21 0xd8c1af804f003e 0xeec05782430ba2 0x5ac45b401f876e)) (q (w 0x22de11982e6815f 0xd8c1af804f067d 0xcfe1a880a6809f 0x2bc35489110c8d) (w 0x1e9a057c16b02ce 0xd242df416789ba 0xd2624484eb09e2 0xf422dfc31307a1)))) (q (q (q (w 0xbf418987730662 0x244603381488f4f 0x1dca490c5170a21 0xedc275830d090e) (w 0x177c2f187d31016 0x1214193847e9247 0x249e264856c924b 0x236a494c36b0d72)) (q (w 0x1ada46dc5390f36 0x22fc22e80218042 0x132447d89290bce 0x1aac35a86ad09ba) (w 0x24ae18286b10cfe 0xe2c224877708d1 0xe2e2ab855b082e 0xe2c2e5883d1095))) (q (q (w 0x11b41c7857b0c1a 0x1adc18884890a36 0x24ac35c836b117e 0x1afc2ad86bb05fa) (w 0x23fa1c5c6b10aae 0x1abc35e892b0c2e 0x1aec2af86a7101e 0x1ac42ab86bf0ab6)) (q (w 0x106620c84488a37 0x1f3c3d985e106be 0x22222bdc3b70bae 0x1ae41b5857b117e) (w 0x1af41c583890a36 0xe2e358880f0d5e 0x23ec22e84610041 0x1aac35a86ad0bce))))) (q (q (q (q (w 0x862b786b10cfe 0x68c3ff88bd10f9 0x2494125825511a2 0x15bc35684610a2a) (w 0x13143ce451b85fa 0x1adc46283110912 0x132426886b90a36 0xc1449480210986)) (q (w 0x243c47f402185fa 0x1ab426488350a0e 0x31c48f8016898b 0xc1c2f3839909a2) (w 0x1dcc476849b060a 0xc3418886b708c2 0x131435c836b0af6 0xe2c2b780210712))) (q (q (w 0x203c35786bd0d5a 0x156c35d855f0d4e 0x8635885570d7e 0x118440685650a1d) (w 0x122c19d861e8717 0x177c3fa838b0d6e 0x10f435c836b0892 0x19fc35586b50d5a)) (q (w 0x156c35d880f0d5e 0x108435885570d7e 0xd342f3438b8042 0x248a245c4611232) (w 0x1adc271848b0986 0xdac224857b0622 0xe2c1c4843d0d72 0x1aec40786af0d5a)))) (q (q (q (w 0x8421086b10ab6 0xb4c28485688043 0x111422180208717 0x146e18b83d88043) (w 0x11a22e5c91307a1 0x17fc308846705f6 0x7940d982610afa 0x1db427887790a86)) (q (w 0x21fc2f185e11016 0x59a0f2c4890892 0x172c130c32b0662 0x9d217dc4dd0992) (w 0x94435285cb852a 0x1ad40f245df8482 0x1ae435b836b0cfe 0x183c3b684688bff))) (q (q (w 0x108c1a485cf0c06 0xd2624481e5084a 0x239c1c7833b0b79 0x108e1b58489115e) (w 0xf44212c30d1082 0xdac1a483dd07d6 0xc8417d86b70d72 0x1aac35a82fd0f4e)) (q (w 0x1aec35f86b10cfe 0x131626e84c488d3 0x17bc233884f0b2d 0x1afc041856c88cf) (w 0x156c35d85570b2f 0x92c28845bd8d62 0x134446885ef8a4e 0xc4c3b985e70936))))))) (q (q (q (q (q (q (w 0xc14356846109c6 0x189c09889108c1b 0x2be05781610cca 0x1afc2af86a709a2) (w 0x183e3ff856d0aae 0x155c35f86ad0f26 0x1ac42ad86bb072e 0xb62308c3ef0c8e)) (q (w 0x141c28584bf00c6 0x1ffc261856703ba 0x184418683150846 0x183435b834907d6) (w 0xdac2de83050642 0x11a41cb84c50d72 0x1af433f86ab0d6a 0x1aec2af86a70042))) (q (q (w 0x1ac42ab86bf0ab6 0x3a4076860e88d3 0xfbc32385570d7e 0x46c34a86a8898b) (w 0x157c353803f02c6 0x16f405787fe8b7b 0x1afc2af86a709a2 0x141c2f340af8aae)) (q (w 0xf5c1cb80af0ace 0x1afc182856f0d5a 0x1ac42ad86bb0aae 0xfbc32384c5084a) (w 0x1adc1a483dd07d6 0xdac2cb83210c1a 0x1ad423489270d72 0x1a9c35e867f0d56)))) (q (q (q (w 0x1aec2ab86bf0abe 0x2be01086b10ab6 0x23fc1c888f90615 0xd2626486ad05fa) (w 0x10962f385070ad1 0x13241a4830505f6 0x19921a4c6ad09ba 0xe44185843502ae)) (q (w 0x1aec35f86ad05fa 0x131609882d488d3 0x1e4c3ff859783ba 0xfbc1e88647072e) (w 0x10e435b81e507ba 0x11a418283070c1a 0x1af433f86b50d5a 0x1afc1a486b90842))) (q (q (w 0x119a234c4450d76 0x173c2f585fd071e 0xfb41f583450846 0x1adc2ff830b0912) (w 0x1ab417e88d90722 0x155c35e86ab0d6a 0x156c35d855f0d4e 0x131a211c6b906d6)) (q (w 0x17fc2cb87ff072e 0xc1c30683150872 0x11a41868423060a 0x1af41a486b906d6) (w 0x1afc2af86a7088a 0x1ac42ad86bb0aae 0xd2605784210042 0x156c35d80831205))))) (q (q (q (q (w 0x108e35885570d7e 0xf8630684c907c1 0x119e07680e90ffd 0x1e5c09780cb0191) (w 0x119c1eb83150ffe 0x7941ee83ef0c8e 0x1ab41f086b906d6 0x108435e867f0d6a)) (q (w 0x1aec30686b70ade 0x1afc2cb80210ab6 0x111418284390aae 0xd240578423060e) (w 0xf86358855f0d4e 0x7941f785bd0c8d 0x132426886b906d6 0xf2c1df87ff084a))) (q (q (w 0x1adc2cb83e1072e 0xc14183860d0872 0x10841a4856f0846 0x1a9c35d86bf015e) (w 0x1ac42af855b0aae 0x1ad435684450042 0x115a010c6bd0cfe 0x102c46f40af90de)) (q (w 0xc441dd41e587ba 0xf863b986b68693 0xf821f7c1d309b5 0x189c03d83630622) (w 0xd9c1bd832d0646 0x13041f784b887c3 0x108e0e982d487df 0xc3c233c2610f6d)))) (q (q (q (w 0x233c01086b31042 0x131e128828288d3 0x16f631381690d51 0x13443b688610ad1) (w 0x6f427882390c06 0xb94171820b0516 0x1adc24485bd0b9f 0xcb41bd83230ee6)) (q (w 0x21e4218866506ce 0x22022f3c6b9061e 0x11c406b80dd0322 0x18543e987650776) (w 0x1aa4171828b0a86 0x1adc244831102ca 0xcc435786470ee6 0xf741fb840b064a))) (q (q (w 0x157c35385e708b2 0x1ac421886650d7a 0x1acc410830f10f2 0x11a435c88cf0042) (w 0x1d9c47e856888d3 0x10c433281550d52 0x13240b3845b093e 0xc3c467837904c2)) (q (w 0x179e01086b31042 0x1d8a1f0c3e1061d 0x1fd435b86011092 0xdec19183e10ee6) (w 0xf861878367065a 0x11b43bc845d1241 0x16cc3c086150bbe 0x7942ed85d70fa6)))))) (q (q (q (q (q (w 0x36c35b84890622 0xc9419886470ee6 0x79618783dd0816 0xe621f0c3e108b5) (w 0x1594287851104aa 0x3522efc48b08c2 0x17ae08d811d016a 0x17ac2fec1650c8d)) (q (w 0x7140e082e70d52 0xc1c25183350316 0x1fec16945ff8cca 0x2c0198133022a) (w 0x10c19b831f0012 0x16f42fe860d860e 0x17fc332844d0d52 0x1ab4183856f0bbe))) (q (q (w 0x1a9c0f283e10862 0x1ae435886bd0abe 0x11a422086af0bce 0x1acc4678821061e) (w 0xdbc2e745bd8042 0x191a2e7c6b90c4e 0x16f42e7860d02a2 0x177c35b84890bfe)) (q (w 0xf84218844d0cca 0x1ae42af86a703ca 0x110435786b10bce 0x1af435684690ade) (w 0x20841878307119e 0x23a2010c0210d66 0x79625c84c106b2 0x13e02785c30b4d)))) (q (q (q (w 0x6aa1f0c31507b1 0x11a623f847d006a 0x16f61fe83f30615 0x22ca2e1c4971219) (w 0xc2a2e7c47d064a 0xb9a203c40f080e 0xd4c3b045df856a 0x13442b645e7874e)) (q (w 0x17fe267830a8bfb 0x6aa307c2b50aa5 0x120401881b704fe 0x14b42b5427f87b2) (w 0xb5406182588903 0x185e256861185a2 0xf5a30fc4e308c5 0x154414383a308f2))) (q (q (w 0xe8e15480ef0aa6 0x1aa2313c29d0aa1 0xc1c4714665920e 0xd2c1a688048cff) (w 0x1a9606e86a48d6b 0x134447184a111a1 0x1d8643781668d7b 0xd9c1b581670d71)) (q (w 0x1d8e1e2847c8d73 0xc942e783c105f9 0x1ab43b9846109c6 0x189e29186268eef) (w 0x125c041848b0c0d 0x2262041c6ad09c6 0x92c28947a781d6 0x133c2b4480d8a46))))) (q (q (q (q (w 0x147c35685bd101f 0x20d641088cf0042 0x175c22e878108d9 0xc4406383b70a22) (w 0x1adc1c4839f0732 0x121c198808305fa 0x20e357851f07ba 0x103c32382510d49)) (q (w 0x1f7c1c482fd0a26 0x157c2bd86a7082e 0x1ae435b831107ba 0x147c35980830eee) (w 0x1abc41088cf0042 0x1992041c6b1106a 0x134446888e5055e 0x154444686b3012a))) (q (q (w 0x233c41080830a3e 0x135c2b440838042 0x105e264856885fb 0x2214288457b8a3e) (w 0x94446e46658a1e 0x99445585108d4b 0x15342a885690d7a 0x208418784090a3e)) (q (w 0x1ade46780830042 0x12c435cc26505a1 0x157c35385690d7a 0x19fc22086b10cca) (w 0x233c28f854d0aa2 0x2084041830f0812 0x1292010c6b70042 0x132c18540838382)))) (q (q (q (w 0x19fe0f581de861f 0x1a9e183852b0b01 0x15b235bc4d10ad1 0x1dde18586bd899e) (w 0x10e2410c32d0f0d 0xa8c1714835860e 0xe5c07883d4907b 0x2126290850e9083)) (q (w 0x1324130887b0615 0x212e013804884c3 0x1e1a42cc34d10b1 0x15b2430c47d0662) (w 0xadc2a944d589aa 0x37413b487b8932 0x1dde3e4877690fb 0x116422b84090f91))) (q (q (w 0x159e26785668813 0x532440c5270ad5 0x7042544885821e 0xd4403948898662) (w 0x22ae23087869133 0x22be01880c102f1 0xf62462c5570d95 0xa5c36a48cf87f6)) (q (w 0xb660ec82d891b3 0x130246ec06102f5 0x10ac18548df88c2 0x4c34148e3885e) (w 0x10a42b648e5802e 0x239600688e491cf 0x23a61d4839f0a1d 0x23a2476c08b040d))))))))) (q (q (q (q (q (q (q (q (w 0xe7c1cc48f988c2 0x23f60ce847e91f7 0xb421cfc39f10d1 0xd3c1a148698496) (w 0xb9a47fc4c10976 0xb8a481c22d0562 0x89c17249078556 0x243e12a82d2921b)) (q (w 0x11c2488c12f028d 0x5323bec5430efa 0x6c205bc149016e 0x118447549138376) (w 0xcc418548eb9232 0x118427188f90b9e 0x92c29185109233 0x248e0ce82029243))) (q (q (w 0x24a616a80c305a1 0x239615582b111c9 0xda41af834709d5 0x1d9430085f50f72) (w 0xda61348258868f 0x22be1e888af07b1 0x7ea495c60109e1 0x2fc0be45a58b4a)) (q (w 0x143c1348256925b 0x1db429f492f8a2a 0x6ec0d549318c06 0x19520d5c47d090a) (w 0x122439f493382de 0x24de18981aa926b 0xb8a49cc3170909 0x19fc25c493b837a)))) (q (q (q (w 0x12942a7467f8982 0x24fe1ac8438927b 0x18aa4a0c56b0ad2 0xc9c1ec4943842a) (w 0xbc24249458662 0xc4c1ec4947805a 0x252e0cb87429293 0x15b24a6c49108fd)) (q (w 0x2024187494f89b2 0x202623c81ae861f 0x19924a8c51f114d 0x143c40782f70b7a) (w 0x1a42407c8e90a3e 0x154444682650d6e 0x143c17b80c7101e 0x1302407c51f0a22))) (q (q (w 0x19921a7c4bb069e 0x84c1604953877e 0x25562ab87048583 0x155c39a49578dee) (w 0x13c41b589598e96 0x84c0fc859d0c02 0x25761fc895b92ae 0x19924afc31106c5)) (q (w 0x23a4043848712ba 0x25861b784f092bb 0x1cea4aec95d0041 0x25744b1c7550aae) (w 0x203c0e481d905c2 0x62c12b81c10a96 0x143c0638331094a 0x155c37b495d8a22))))) (q (q (q (q (w 0x252e4a586cc92cb 0x95a4b3c36f0c6d 0x31c252818b05aa 0x25a628783310a22) (w 0x25ae39c85570ea1 0x2b2462c8c50dad 0x16c047813300de 0x2ac3ca895692db)) (q (w 0x203c33283f912da 0x144428780c711d2 0x25be0b0862c92db 0x71c4b649718df2) (w 0x12940e0896905c2 0x25741a784e50a96 0xbdc47483310616 0x210c010495d8a1e))) (q (q (w 0x25a60ae86549087 0x109c4b6c15d0cc1 0x258c1b5844912d2 0x210c2d887b112b2) (w 0xacc348442787ba 0x1b5a421c2650846 0x109c4b549738aae 0xefc2b884e5118a)) (q (w 0xa2c33283f90802 0x904407895d0a9e 0x257647485110a1e 0x23a42878953117d) (w 0x23a44a9850e92eb 0x1d0c0b7865892ef 0x231442184270dfa 0xfe420082410516)))) (q (q (q (w 0x1bfc14784269087 0x256c368874d0cb6 0x70401b82e100ee 0x210c2a784871186) (w 0xb340e986910076 0x9044078921117a 0x139428880c705ee 0xf041e184010ae2)) (q (w 0x12fc0e483870a1e 0xfe41c083550696 0xcac4bb88e90cca 0x24f201dc97512ba) (w 0xa3e12b87a30316 0x1394147803b0041 0x257419589770ae2 0x144428780c712ea))) (q (q (w 0xa3e0de854e8077 0x23a401d89530879 0x133425d403b8a1e 0x18c1a1438189ba) (w 0xd3c260842785aa 0x2234132869103a6 0x144406385510f46 0x1b46287803b05ee)) (q (w 0x2b43a6c79512e1 0x532421c0f5056a 0x1e4c099893d81a6 0x99421b88430012) (w 0x203c3d182d508b2 0xcd41938307060a 0x138c2c08945065a 0x1a443d181d30702)))))) (q (q (q (q (q (w 0x31c446855104ca 0x1534288850f05ee 0x210e368856f0076 0x74c0f78427097d) (w 0x12fc02c8342884f 0xc14213884303e2 0xe0436884e30b02 0x99434887a303a6)) (q (w 0xbdc063888d0aa2 0x109e01d85110a1e 0x1992421c36b06c1 0x138c2c08307084e) (w 0x1a440e983810da2 0x154444687a304ca 0x143c06382f70076 0x15fc2e3403b8a22))) (q (q (w 0x18f41118700884f 0x4c00685dc8aff 0x87c10c86908da3 0x4c0068686928b) (w 0x80427381b092a7 0x5e41014201840a 0x63c009800d02f6 0x80c02d88ee92b7)) (q (w 0x5c4a948ef840a 0x23be49488ee92a7 0xb524adc01712b5 0x25760e688ef91de) (w 0x25c62b483ad0a69 0x3400980170d15 0x1444350879a92eb 0x99413d82ba92ef)))) (q (q (q (w 0x249418d42bb836e 0x25ee230848492f3 0x25f637e83110de9 0x80a4bfc46108fd) (w 0x17f24c0c1bd036e 0x9624b8c4d112e2 0x51c16980cb019e 0x26161d083989307)) (q (w 0x452422c8450a69 0x134425d403f807e 0x262627281cf130f 0x140a299c8450a65) (w 0x132427f484590de 0x115c1ab814c9317 0x1e841b0498d885e 0x263e27288fe8f43))) (q (q (w 0x10fa4c8c05d05a9 0x204a4c9c45510ea 0x1ae2409c33d0676 0x7644c7499583b2) (w 0x17ee27285fa931f 0x1f7a4cbc1d90981 0xc1c21f47df87ca 0x266e43c8999860a)) (q (w 0x144a4cec2b305cd 0xb8a487c90f018a 0x11041cc4995932a 0x66e0cd88ec933f) (w 0x23b61ba837b0615 0x26860158031040d 0x24041a987c90871 0x73c1c049a3875a))))) (q (q (q (q (w 0x13c41b38458934b 0xe141828386934f 0x228403082d2870b 0x1224276438784d2) (w 0x118a4d5c2131353 0x1f6c1af49ad8a12 0x110446747db876e 0x15a44d1856c919f)) (q (w 0x124426f84fe9347 0x26be26e89148923 0xc2a4d8c86f08a5 0xcc425449b386fa) (w 0x1dca2a5c54b038a 0x11a24dac331064a 0x138c0c481cf0952 0xc6c0058398936f))) (q (q (w 0x1eee3dd81fa9373 0x95a34ec3e90d39 0x118440749bb850e 0x132c249830a937b) (w 0x26fe24b830a8927 0x87c4e0c29f05cd 0x142c063825a9387 0xc44238425b84d2)) (q (w 0xc1c1848382938b 0x1fae3f587ae938f 0xb824e4c78108dd 0x17410149cb8432) (w 0x27361b3845280bb 0x1224e7c4e50ae1 0xc741eb49d1865e 0x17602e820693a7)))) (q (q (q (w 0x15b402a835d00e5 0x1eda4eac147029a 0xc3a4ebc305113e 0xc3e2a9854f0752) (w 0x27660e081bb040d 0xb4a4edc2b505c5 0x75c49649dd8492 0x15c2496c2d305aa)) (q (w 0xca402449df89ce 0x278e043814e93c3 0x1224f2c85508b1 0x23b411c49e7804a) (w 0x33c08e49e990de 0xe7e1e1839e93d7 0x1fba1e1c0591131 0x137c2e047ef89ca))) (q (q (w 0x226615088e48b83 0x1a4242cc2f710b1 0x139c4914691802e 0x248e26e898a91cb) (w 0x25c2347c2f70d1d 0x3c3c94971831a 0xe8e1f983a28f27 0x23e04780090121)) (q (w 0x24607c800b01f5 0x12e425d80650685 0x3ee0c7869081f3 0x23aa348c255121d) (w 0x138c24548eb89c6 0x22ae27188aa8917 0x19f2212c2f70849 0x1442487c74b02ae))))))) (q (q (q (q (q (q (w 0xc6a4c5c6a10a72 0x221e3b98461110e 0x244e01a84791225 0xe3a4f6c29905c1) (w 0xd2c1a149ef8bda 0xa7c14c88d093e3 0x27ce188875091a3 0xd8a4fac02b050d)) (q (w 0x249425445f18be2 0xdac1b149f788fe 0x12243ac49f98622 0x1a7c33249fb8ea2) (w 0x12e403281de93fb 0xd3c26d49ff8976 0x25e42424a018976 0x280e1ae807492f3))) (q (q (w 0xa12502c0bd05a5 0x9444bb4a0781de 0x282626b856c92ef 0x2152505c1eb05a1) (w 0x6d42634a0d885e 0x5c0bf46a58d4a 0x3ea507c00d0026 0x5c0bc4a11848a)) (q (w 0x285610f82e09427 0x18c0994a178566 0x14fa50cc92905aa 0x13944774a1b8912) (w 0xc041f74a1d83b2 0xef21f7c2f905ea 0x8845084a1f8bb2 0x12f430f84be9443)))) (q (q (q (w 0x131c01882848c3f 0x284414244c784a2 0x1442511c031033e 0x14cc2b44a2584da) (w 0x74c4668970944f 0x27d601689f49453 0xcae196832b0aa5 0x91612882450a6d)) (q (w 0x1302515c0bd0509 0x7bc25d4a2d89ca 0x6941414a2f9402 0xa1c0d08a109463) (w 0x6844bc4a33850a 0x7e188801e946b 0xa541f480dd0ae9 0xa741538a0e8aeb))) (q (q (w 0x16e62dc82dc946f 0x3400980170c89 0xa940cc82869473 0x5c006817a9477) (w 0xa7c507898a947b 0x268c2804a3f8546 0x1da63b481fa9483 0x290e2b484f70a9d)) (q (w 0xb82090c1210ce1 0x5ec4174a439486 0x63c00b8013001a 0x1ed4521852d141e) (w 0x290e26e82e10452 0x1c9a522c51f0a9d 0x156c32e4a478abe 0x4ac0904a498caa))))) (q (q (q (q (w 0x5ec26e882e8243 0xab4159818f141e 0xacc156800d1486 0xab415980131486) (w 0xacc15680171486 0x364329482f9486 0x151c4914a4b81ca 0x20bc1148a430ad2)) (q (w 0x65c11e482f8992 0x5c006869a847b 0x1540394a438026 0x1b22526c14d028e) (w 0x292e525864901b6 0x293e0ac815d0c6d 0x1b42528c0130035 0x65c3a746d1802e))) (q (q (w 0x6409c46d58daa 0x21c1b2474f802a 0x21c252ac31114a7 0x14fc3cc846f0a2e) (w 0x21c63b687bd109e 0x23324c3c1d3130d 0xd7426d4a5783a6 0x3a4076817a94b3)) (q (w 0x1d2c293874694b7 0xe1c502817894bb 0x9b414182850062 0x157c39a438784d2) (w 0x156c2ab8a5c94bf 0x1d7437f4a5d8e6a 0x6f411b42118422 0x2986336889e8ebb)))) (q (q (q (w 0x19bc2178709113d 0x4412b4a6387f6 0x29c0df823694cb 0x56c32c4a678152) (w 0x29ae11182e494d3 0x29b6168827b0405 0xbe417b83030a31 0x29c6128851294df)) (q (w 0x23ba539c5b30f31 0xc8c4594a7583b2 0xa342be48b388fa 0x1eba106c20d0526) (w 0x158c276428d825e 0x249418545638a7e 0x29de0ed82048afb 0x249424289470635))) (q (q (w 0x29ee206855094f3 0x23b253ec4930a01 0x116453fc4550856 0x2a0e454889f1503) (w 0x55439486330cde 0x194c384816302be 0x85c4b04a8582b6 0x14543508398842f)) (q (w 0x2a260da81b0950f 0x2a2e29182ad0aa1 0x15ca546c8ed08b1 0x291c36f457381c6) (w 0x14ac476845a8dbf 0xeac0a6452b881a 0x115c20288ec948f 0x147c2b54a8f88aa)))))) (q (q (q (q (q (w 0x245648a8a409523 0x15ce0a780df0ae5 0x215a520c2ad05c5 0x2a4e22b8459085e) (w 0x65c4d581370f31 0x130c30088c8826f 0x31c12b48c98eca 0x2a5e292856a952b)) (q (w 0x2a6626484dd0a01 0x138c23085250af9 0x2a6e15a8a7a8afb 0x25e254ec78f03f1) (w 0x7bc25e497988c2 0xddc4d94a9f83ce 0x8c411585949367 0x2a8e13685689543))) (q (q (w 0x1f8c52283310105 0x2a4419889008107 0x247a522c7e3148a 0x133c2be4aa5848e) (w 0x2a9e1d885348afb 0x1152554c49f0615 0xc3c27f4aab90ae 0x1d642ab873e861f)) (q (w 0x155c2aa873c955b 0x1d042ad8756955f 0x16a40e54757955e 0x46601381188397) (w 0x13122d4c3b30885 0x5e414444c583ae 0x63c00b800d0026 0x155c3384aaf9422)))) (q (q (q (w 0x1e3e3c781fc9563 0x90c09685870ba1 0xbbc1de40b38166 0x2c40e5412d85d6) (w 0x134c25e417582ea 0x134e18888248397 0xea187c49d061d 0x23322c3c50b0a1a)) (q (w 0x74c0e545d180c2 0xc3e117830e9567 0x18ea55ac3350091 0x18d21b6c36d06d6) (w 0x155c32a4ab78aae 0xe9c19884109573 0x7f2208c5510a9e 0x23643244abb810e))) (q (q (w 0x213432648d99046 0xecc52548239046 0x19542ab8660909b 0x2afe0e98380957b) (w 0x2b0633085550cb9 0x2b0e1108199040d 0x28f60c780131479 0x14b629682af0aa1)) (q (w 0x24fe548893f0129 0x1fc4562c88d141d 0x4c0994ac78a3e 0x165c2ee4ac9802e) (w 0x13541854acb8ab6 0xa9414d8aae89ab 0x2b3e1c38568959b 0x1bda566cacd0509))))) (q (q (q (q (w 0x2b4e3808ad18ab6 0xa0a56ac49f0a05 0x34009817982f2 0x2b660e982d095af) (w 0x4ca56dc3b10ff5 0x28f41684add80b6 0xb4a570c0fb15bf 0x6ba564cac901f6)) (q (w 0x10041d180d10232 0x1ea407782870376 0x155c32041198552 0x295c56641af8c6a) (w 0x2b8e07783a384a2 0x1d02572ca111599 0x1f042acc55f0ab2 0x2b9e2af86348f83))) (q (q (w 0x257a238c76908e1 0x1b8a3ddc1970f76 0x157c37b4ae994be 0x3ec5634aeb8db2) (w 0x1c9c07286ca958f 0xbe4179847c95db 0x131c0bf8a8695df 0x74416a4af184a2)) (q (w 0xa36098828c83a3 0x2bce004800b0265 0x2bd616a81e90285 0x2bde16985970f2d) (w 0x2946006801714a1 0x51257cc26901f5 0x12742a94afb80de 0x2bfe024811c95fb)))) (q (q (q (w 0x44a580c0d10289 0x10d44a74b03819e 0x2b5e07d8ad6960b 0x5e2583c0cf028d) (w 0x6e4143417982fa 0x2c2e57c856a9613 0x252586c55f0e7d 0xa945194b0f89a2)) (q (w 0x20241eb4a3395ca 0x46c12d81bb004e 0x1ea45038551050e 0x96e07784010552) (w 0x1ea614d8247140d 0x130c28b85690e95 0x1dac4d4853f0ac6 0x1a6a29dc53b0e86))) (q (q (w 0x290a404c131025e 0x25415782b709a2 0x9e2572c711148a 0x2a740a7481f903e) (w 0x15bc2308a34953b 0x74c26681f2946b 0x9145034b1180da 0x100415481190aa2)) (q (w 0x13441a184bc8233 0x9162b78b0503a6 0x17bc12588c70ad1 0x180429d48c794ba) (w 0x16e42cf859d0eda 0x14ee235819703f6 0x15bc0e281b708fd 0x1c444048af68b73)))))))) (q (q (q (q (q (q (q (w 0x11840d1893894bb 0x8c448a49398ade 0x1d0c29d87450992 0x231c5218a5d1272) (w 0x2b943a487e1048a 0x5543ca86730b2e 0x8404387110ade 0x1d1c2ab874b0dc6)) (q (w 0x1b3422187350ab6 0x132448a453b82c6 0x15bc10582130e8a 0x2b8c29d47958e22) (w 0x156c3a587470f2a 0x1cd401086e30aae 0x1cd42af81630886 0x15bc53c453b82c6))) (q (q (w 0x1f862b788fe8f2b 0x133c203852d1589 0x147c04a880f09a2 0x23fe18883de918f) (w 0x281a40cc8190f31 0x4642a8811715b6 0x46607784010552 0x154248ac2b715f9)) (q (w 0xd0252ec2af0a46 0x27121a0c56f0996 0x642da49c5832e 0xcb44d14a79802a) (w 0x268e4918a990992 0x1cca562ca0f0fc1 0x4c5624adb8aae 0x5c30e4ac5947a)))) (q (q (q (w 0x1b9a571c013001a 0x2a542884ae58622 0x117c51a4a958a1e 0x2bf62438922946b) (w 0x3e425c834d0ad9 0xc141a584a6960b 0x13242b780f90972 0x2c26584811a9627)) (q (w 0xe8c4b84b15854a 0x2c660dc811a962f 0x13c2582c56f1609 0x16c2106c543041a) (w 0x15bc4c34a1f943e 0x12dc25786189637 0x1ec420c8842895f 0x27ba25bc36b0f72))) (q (q (w 0x17d4304846f041a 0x156c0cb84b70c36 0x169a106c48906d6 0xcec19e841f0ae6) (w 0xcee2c187b91086 0x18240fe882909d5 0xfac1f6833b0b46 0x1bfc1b58489041a)) (q (w 0x15bc40787031626 0x65c37886890df6 0x156c38086c30dfa 0x1bcc463433d8dee) (w 0x53c08f838a896f 0x1ee420c83608717 0x1da423744198f62 0x59c54c84870416))))) (q (q (q (q (w 0x11bc1058afc82cf 0x10642d185f503f6 0x83437f816706ce 0x8360cb86890df6) (w 0xd9c06f80e30f41 0x1bfc26481670716 0x1bec2c187b90676 0x1b640cb86f10d12)) (q (w 0x11742ad87010abe 0x122449186fe81bf 0x7ec237820b090e 0xfb406f85a30bea) (w 0x12dc381820d07d6 0x156c380833d08ba 0x65c37c80870dee 0x1aa44ab86c30dfa))) (q (q (w 0x148c2a740df8a76 0x59e45e834e81c7 0xc4c1e4830b0a2a 0x17bc4ba89390356) (w 0x110c36c891d1636 0x1184379856f0abe 0x83656887010dee 0x255a19dc3051155)) (q (w 0x37e06f853b041a 0x14ec380853b15a1 0x96c3f18118841b 0xaa42d486f50802) (w 0x2b3208cc0df0a76 0x1c1436c8251162e 0x3bc37b85570abe 0x83408c85a90dea)))) (q (q (q (w 0x19aa06fc53b01be 0x4c4345411982ae 0x96e0f38a3c841b 0x55c338433d8382) (w 0x1ba450d86ec8717 0x1d9c50743eb8dce 0xfb617182b10556 0x10660ab81610c45)) (q (w 0x45a25bc0fb150d 0x2b5a275c3cb077e 0x1ba229dc18f002e 0xb8c06f454f9286) (w 0x13241f68b048ae7 0x169e573862a87db 0xfb606f83ed0f81 0x2b122d4c2e501bd))) (q (q (w 0x58431a4609844e 0x1dec1b0461b8abe 0x14cc230861b07d6 0x21c14585690a2e) (w 0xce40f781e70976 0xdb42b78239153e 0xac415585a90c12 0x37c0108573056a)) (q (w 0xfae3e08ae907da 0x1f821f6c7671589 0x165c2d4ca0f147a 0x8a42b982ab1592) (w 0xfac06f82e5045e 0x16a615585a88c13 0x27ec24485570e71 0x18040fd84f10daa)))))) (q (q (q (q (q (w 0x17343fa89630b0a 0x21c1b6861b86be 0x1d144b3861a8d53 0x43401b830d0d52) (w 0x200c1a680ed029a 0xd0c0be8443095e 0x23c043833905ea 0x184416887e10fe6)) (q (w 0x7bc1138a9f025e 0x16a421181d303da 0x15bc2cb82e50416 0x18242b982b50556) (w 0x43606f802107d6 0xb92257c2ab1591 0x15bc50c85a9953e 0x15cc08684af03a6))) (q (q (w 0xb8a086c3eb01be 0x37c08683eb8562 0x12be0a98672821b 0x37e06f88f10219) (w 0x43616987e90265 0x1baa2b9c4110ad5 0x1932304c55b0abe 0x1cf230dc16302ba)) (q (w 0x1aa630486e10aba 0x1b5632a855f0c95 0x1bae365855f0d81 0x1d8e2b787630c09) (w 0x12de00b8a0f096d 0x5c009800d0d31 0x18841138a388ef7 0x190a3d0c16102ba)))) (q (q (q (w 0x1dea3d8c15d02ae 0x1e82401c9530abe 0xb8c1728299053e 0x186c22281f501be) (w 0x20a622281f501be 0x210e46f81eb1235 0x188245ec22d1339 0x18d2463c16102ba)) (q (w 0x8540fd492380fa 0x248e39d86351246 0x1fc249cc22705bd 0xac439494381f6) (w 0x286e184841493df 0xb8251fc299147d 0x295c51f88bf0d4a 0x3cc0bf46a584a2))) (q (q (w 0x1a943e04a3f81e2 0x2a663ab882903ea 0x2b3607d800d10c9 0x4c0c7800d1425) (w 0x224e44986e89427 0xf541ed83250829 0xa7c263817a864b 0x225451e82f70d26)) (q (w 0x18452b84b5154a 0xf6e466825105a6 0xa1414381b51421 0xa7c566469385c2) (w 0x5844838a50954b 0x2b460f78238959b 0x48e33481230dc1 0x12241b8821509e1))))) (q (q (q (q (w 0x23c40ae86d486e3 0x2b5e50c861e91e3 0xa8c14f8a291471 0x2a6417182990542) (w 0x122478c8f102ba 0x1a62024c11b1612 0xcbc0254a298aae 0x280a025c0a50152)) (q (w 0x7c452c4a0383e2 0x8460fa821094b3 0x237a458c4df1161 0x9c442648df89c6) (w 0x74609881d0909b 0x1d8a421c4e31085 0x138c44344998932 0x221e05f8a048ec7))) (q (q (w 0x9124ebc2ff13ad 0x8ac588424583a2 0x1e863d0861a940b 0x1cfa304cacb0c11) (w 0x2b2e39c873b1352 0x2842573c1eb1479 0x289c57382d112e2 0x270611689c095fb)) (q (w 0x1a4a582c29905c5 0xdc439d4693954a 0xdc639c86350e7e 0x1e26278878912bd) (w 0x104a552c2f70a1d 0x5f2209c459091a 0xb5416889290262 0x10ac5238454891b)))) (q (q (q (w 0x18d40ac8654948f 0x2c460ac86229613 0x1162589c1510cf9 0x5445884b17913e) (w 0x101405748a39146 0x284416840af88aa 0x1b442ad877a9623 0x2c7e0968706963b)) (q (w 0x211e22c88471149 0x1dbe4d4876f0ef1 0x22960d284e713ed 0x13940ec83ef11dd) (w 0x2c864e780209353 0x106620c84af0c6d 0x19ca257c4e50975 0x1a943ab4b2382a2))) (q (q (w 0xbcc18188e08d4b 0x1f044e786a491c3 0x19740a886788d4b 0x16fe2df830a964b) (w 0x2c14171829f15f9 0xf6c2b84afd8d4a 0x1aa44e786a515fa 0x2c9e4788ae895fb)) (q (w 0x2ca6373855f0e71 0x1adc50780fb0a21 0x195c1138a4e9657 0x63c4764b2d9486) (w 0x15b422b85fd15a2 0x5445714b2f8862 0x2cbc45182271472 0xb945958525165a))))))) (q (q (q (q (q (q (w 0xa7c1508b0511e2 0x1a940108afd05c6 0x130c3b746a5939e 0x3ea3b7c5170ada) (w 0x10f43524afd9396 0x7fc16846a5917e 0xbdc4704b2d8506 0x284459648e185fe)) (q (w 0x29de0448a76965b 0x3c428983a90649 0xc961cb884104a6 0x2cbe36c816f0c95) (w 0x182e128860b10e5 0x3c612780f110c9 0x5e23f5c0ef0fd5 0x2196537817f12ee))) (q (q (w 0x5f22e8c5d10b19 0x19ac169824f0b2e 0x8324bbc6f302ae 0x25dc0ab866b025e) (w 0x2baa106c1630d4a 0x834352897782c6 0x1a1c2af8698841b 0x2cce06581129663)) (q (w 0x191259ac3910a25 0x3fc16147eb8fd6 0x1fac0bc8183030e 0x4623f5c3b311c2) (w 0x58c37e411982c6 0x2cde0b1868a91c3 0x1bb253bc4e514ed 0x3c43f54b39961a)))) (q (q (q (w 0x2cee1a6834281e3 0xcda432c58d10c9 0x1452022c49f008a 0x22b259ec0c3018a) (w 0x1a7c21b4b3f874e 0x295619c8a549683 0xf623b7c76f0ad5 0x12844694b43806a)) (q (w 0x2cd62928b3491a7 0x94c5a2c3970a29 0xbdc17983d0968f 0xbfc17987869693) (w 0x2d361fc8b489697 0x1a7c28c885903c9 0xf4e18a83d283cb 0x1ba242cc1ed00e9))) (q (q (w 0xf4210bc62b042e 0x9042e54b4f8646 0xbdc00c892e8b97 0x9ac06a4b5185f2) (w 0x3e25a9c1150236 0x5943344b558992 0x208c36141658c96 0xbc01583d896af)) (q (w 0x57c0aa862296b3 0x231c52786568c47 0x293e0b186f6918f 0x1be45adc15b0cad) (w 0x2d7e0aa867096bb 0x2d8633581510c99 0x1bda321c15b0c85 0x56c37949339266))))) (q (q (q (q (w 0xd6434f843e96c7 0x10da5b2c48b08c2 0x22425b3c305060e 0x293c39a48918a46) (w 0x11841ac8b4096d3 0x8ac3bd4b418916 0xd642ea4b6b8462 0x2fc4e94b6d86a6)) (q (w 0xdec22c4b6f8016 0x2dce1cb825696e3 0x656149819504ed 0x10ac21789bf0a99) (w 0x26fe1548a068527 0x143c28882ad16e5 0x2a4a5b9c77f0aa2 0x235c2a68999065a))) (q (q (w 0x217c4ce48d78882 0x139c2e1485f8566 0x190a13fc55304fe 0xac450a464382aa) (w 0x241c3ee8a0f142b 0x1e4e18a879296eb 0x46437c81550ce5 0x24bc05f85148233)) (q (w 0x3a408a467387aa 0x13244d74b778196 0xd6448e8438935f 0x20d25bcc48b08c2) (w 0x109417d4835860a 0xf8607983e085f7 0x19c447681690c69 0x1cd4214843108b2)))) (q (q (q (w 0x10962ac855f0dee 0x132426e82fb0615 0x10942af8a4e85f7 0x10942208a5e884b) (w 0x1022212c2c512ee 0x15343e48409865a 0x15ee2bd858094bf 0x6aa5bdc1530035)) (q (w 0xc4c49283d90062 0x18d25bec4e308c2 0x2dc42af867102a6 0x248a5bfc5590f92) (w 0x1cd21b8c3710f1a 0xe2e5bf855f0716 0x21c1b585f107bd 0x1cfc39a873b0e72))) (q (q (w 0x19cc186845d0abe 0xbec162802107a2 0x10cc1858b7d0862 0x15644e7838b086a) (w 0x11bc464856887a3 0x27aa237c45d0a0e 0x1dea2f8c2570f46 0xb94171890d037a)) (q (w 0x10c23785f1123e 0x65c244865506e2 0x1cec365873902ba 0xe5c2af873f0e6a) (w 0xbec1858b7d07a2 0xe2c21884350866 0x156421289cf0042 0xe2e21286a5058a)))))) (q (q (q (q (q (w 0x1dea1e8ca6b118d 0xb8c48387dd0562 0x37c4b4446f87a2 0x157c39a846f0be3) (w 0xe2e1c58441084a 0x1ea451d8afd0509 0x283a237c0ef0542 0x2dcc339c2ad0d6e)) (q (w 0xe2c28f87e3111a 0xe2e2ac82c5084a 0x2db2212c3f70f91 0x98421a883516f2) (w 0x1ce41a2859284c3 0x1cdc2b08b790872 0x1db42f1880b0d2e 0x10841b584490bc2))) (q (q (w 0x17cc43f43458e6a 0x26d439c84890ef2 0x17843b683451202 0x98439d836b0892) (w 0x157c39f84250e6a 0xe9c1ee85590842 0xe9c4a042618716 0x156428f83f9068b)) (q (w 0xff4480838b04c2 0x9862ac838b04c2 0x29bc21b84411699 0x2cc21c5c3010606) (w 0x112600780150032 0x236a130c2c504c2 0x2d822acc8a704a2 0xe842f245938c86)))) (q (q (q (w 0x2d0c30545e18882 0x55438245e390e6 0x55437b45e58cfa 0x54433045f38ce2) (w 0x155c33e899307f6 0x10ec22089990bc2 0x854495464396ca 0x248c31a859d06de)) (q (w 0x54432a467d8e76 0x19c44c983fb0d6f 0x26645b285e10c86 0x10f221dc43b0882) (w 0x3cc43945e18882 0x4bc0bd46438352 0x186466888300c2 0x11041fc886f08b1))) (q (q (w 0x1e8e097817e8f1b 0x238c24b831304fd 0xfe414985bf0a0e 0x9fe220842b085e) (w 0x139c18b81a70909 0x4bc0bd82d08527 0x4c43d145078f2e 0x190e32180608b7f)) (q (w 0x4a283c1310a0d 0x13943f247a383a2 0xd641a687ee90ff 0x1c140b1874a9193) (w 0x2514477491f8aae 0x144c1258255123e 0x232421b83a1075a 0x1f040ec84e510fe))))) (q (q (q (q (w 0x7945068b7c9247 0x24ae22084e308c2 0x269a438c29110e1 0x84c0cb88710c06) (w 0x1d4436b875913f6 0x842ab89630e0a 0x248c2f0892b0882 0x1232495c43b141a)) (q (w 0xafc247879314b6 0xb8c22c8867037a 0x24ac5b882e50b2e 0x248c3e08a0d11c6) (w 0x178421d842f0882 0xf842df886490cf 0x156450688e31082 0x11042158867117e))) (q (q (w 0x219649187c10876 0x247a433c3a1167d 0x92c436492390ca 0x155c4b6874a9257) (w 0x26660b081ae9327 0xb8c1728695044e 0x155c3a5815d0cc2 0x21963e0892310ca)) (q (w 0x10540cf87a9141d 0x3c451f85e310e6 0x3c655984bd03ba 0x3c4491c4b51199) (w 0x10dc2ac8359069a 0x3c65a08b6710ce 0x15661d083ad14e1 0x21cc0168a670e99)))) (q (q (q (w 0x2db455983cb0c16 0xd4c5b380f10ade 0x29c421b834d06b6 0x9445a0855911b6) (w 0x23b40af81ae81e3 0x11042ab87051526 0xd4e432843b0856 0x79c25f89ad05a1)) (q (w 0x235c4f4834303de 0x217c2cb82e51526 0x1f0443f83530f1a 0x9fc217842b0882) (w 0x9fe43283f90876 0x276c4c94353923e 0x9fe13f886506a6 0x238a1a9c3ad0b01))) (q (q (w 0x2dc433e442f8f6e 0x65c217873b0912 0x21fc5be86b10e72 0x10ec2208a0d11c6) (w 0x2da2217c27f0d96 0x9fc39f842f04fe 0x65c244867c885f 0x2dc4358873b0e72)) (q (w 0x238c43f843d117e 0x9fc21d8441141a 0xac4483877a8cfb 0xdc432a890d05c6) (w 0x10f4358819702ba 0xb921b8c739139e 0x92c07d878d845e 0x10dc1d083ad0a26)))))))))) (q (q (w 0x2d045b38b6d0ece 0x17c45ba83d0875b 0xdc42b783ad03ca 0x19f45b38b410e6a) (w 0x1b2c13086e1085e 0x18d20f2c27f0e7e 0x2a4c476837182be 0x79421d84410856)) (w 0x9fc5b4827f0dee 0x238c5b88b08875b 0x7944ed844107f2 0x10be13f843b075a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(15,465561775529117575924051373723523234676770),(16,1425454),(29,1121530463943147702),(31,7969898747490334834823),(34,40047374898444427758836872034806734993),(36,534850550051491072194787803270),(37,53198934853679317580349574),(39,6774572422831445352316657853841474),(46,1071953480082833547),(48,8965991420967171367046),(65,76473745663680668939780273),(71,11678122127),(72,117659959230615),(74,139104933011692),(87,8892344075504718463129),(89,282277532887434866873424109578),(91,120956816351372),(111,123160269013145),(113,1121529913448792245),(120,343045836853355501189181893156278304694446),(124,130857723248844),(125,98968060395688),(134,102816283852946),(140,15033958556),(144,10469466139),(145,102265050841115),(150,188022327369750),(154,12483526811),(155,299615645646426766220475121711),(178,837755302798958650),(179,601710798517813549942376390790),(184,80273610948643),(185,1342104577746755594),(186,282270278373146871828672757766),(188,7158165463545855164550),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,14315123789751604543522),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(199,107214464712872),(202,11437526317883373985814),(205,8781442908838773792903),(213,71939609680754869359984774),(214,1035927981531660455),(215,16912613392),(216,1035927981128999046),(229,1071969424813433002),(232,102815948316811),(239,837765199746654346),(242,76171477315278417859985590),(256,55012618834602977764950150),(262,1117014765660586081),(263,13577348635934796931113),(264,1080969473349263407),(267,111230030679449967165710394),(282,7084382987553988771984),(285,1080969475564880016),(286,31435871654542306642878486),(289,12470512453668838203410),(290,1139533313822007453),(299,837769598330101906),(300,1089971177462849682),(301,98967926169768),(304,133605495595067),(319,9298253509369529909339),(326,7896048723000072126550),(327,1121530463204548777),(329,1040455773166362759),(349,1116998273120755879),(350,1116998273120780440),(352,34156139369243293977493518),(364,102816284008602),(381,626471111014274568678329123010),(382,139104597450925),(391,75264524673617571024928937),(396,126458200129735),(397,117661167575174),(398,126457260597382),(399,126458200121478),(402,614091709994231467421266542739),(405,136903225057464),(413,9150679567226287792326),(414,128105185681579),(415,7674768884196946591880),(416,1085490119501545617),(417,13691871370),(418,9335151502766246666396),(419,1616854395612930118),(420,1540287703315832854),(423,130857051988138),(425,75264487744115471537578184),(436,1103514961828012178),(438,131951059804241),(440,9664413761),(448,132506319167658),(450,131956429430928),(451,1103488573884522677),(453,1135040711592960195),(455,23757471843),(457,999917329071677587),(460,117661972979858),(463,14564352151),(465,1094477526070403222),(470,76171292748755189018132662),(481,111611974123661),(488,123158255755416),(489,67103352950441143818174599),(493,626471110940523609084204081326),(495,13208413754460270772294),(496,8191327264457543311495),(501,12953395353),(502,1085490118696272040),(503,1135039063466205371),(513,9187573055923462873301),(515,1121515617918664857),(516,76473745618636425792135362),(520,75264635291046463315312792),(521,74961702850856957110714520),(523,16980541681),(524,15033663632),(529,12550774938),(530,9335065932723790733506),(531,1508763056686546982),(535,76171292766772887471800502),(541,9298253509369529909404),(542,1974494),(548,1597626),(559,100616656593031),(561,16242229475),(562,80273610948675),(563,1139543211977195721),(564,71939646596776408078729384),(567,8966085999857881178265),(568,31435871654537908059422734),(576,139104932823221),(581,1094504467327066306),(582,873801143456866438),(583,999917328803635350),(584,1121528814205984944),(585,8892398124748299206850),(588,9187519004481060266153),(595,74962293218737005958660296),(599,129757540114602),(603,1094492369276207272),(610,102816082534539),(611,1094477526137757831),(617,13208332681419566800943),(618,9335137989767737180354),(629,8228216246805170692244),(643,8965991420965426520198),(652,9298276039463033012434),(653,8523395679932774531207),(654,132502896615563),(661,626472924550591456758220398737),(662,1139547609419391129),(665,1117027414004564148),(669,828762948831117480),(677,131957033476281),(679,8855274904080005603375),(684,1094496219781619895),(689,7627097172625338603273428251639856),(691,139104597278925),(697,76473745668175471400386712),(698,4464580488031405129753),(699,2312442300355490579888528234397714),(700,14942159955973048975366),(701,76473745668185917834854600),(702,76473598089726430063116454),(703,8929021365024385925136),(704,9187577558973267247304),(705,3514655),(706,3547439),(707,1121529912039489715),(710,1094477526070411403),(711,3547423),(712,3186987),(713,12886179992),(714,963869287847886934),(715,12550643851),(716,1004405532986228875),(717,3318099),(718,3383599),(720,3481903),(722,34155991687194967395319822),(723,12483428368),(724,130855441277101),(725,1292563332980850710),(726,2548015),(729,3547447),(730,1035908187906162790),(732,1040455773703315625),(733,999917878962176135),(734,1121515618656944322),(735,1022419930287661190),(736,1121528814205984976),(737,9187550532427432255689),(738,9335151509363584729282),(740,12359728404784943906830),(741,11437787536557365993494),(743,71939646596776410427867330),(744,133603213631627),(745,1396163716999209010),(746,9150670557827942711496),(748,3514711),(750,1089951383434608754),(751,136902151110809),(752,16175079639),(753,4929195053208780138374133886337174),(754,138551351279740),(755,121510599205058),(756,1080944184179867760),(757,65289816507438526236926088),(759,1139544311555645621),(761,12886179930),(764,1139544312227045589),(765,102816082608270),(766,16980345005),(767,1139541012081344706),(770,9187550532427432263849),(771,1139547611231781084),(772,1089957431285432411),(773,73450729886136376067539078),(774,38552277366826182375792435036276596881),(775,1121523865061171353),(776,1089973926376145066),(777,11142297321521979711530),(779,8929300622291043270836),(780,9335147005764091469994),(781,12886147169),(782,702641815480746012),(783,133056746307754),(785,10470162497),(786,130857722667147),(787,1121529912375042229),(801,73450766905731361239654557),(802,684627416971264024),(817,27112915043),(818,1099011914909532372),(825,76473745668177119258550440),(831,8781668103664690380938),(832,101167352135815),(833,819735405792378934),(835,837749804301860922),(837,864771402066083904),(839,8523350641186648252554),(840,134156727574675),(841,569510755641977873578182672534),(842,869297544836251801),(844,80273610948698),(845,1008886590141939808),(846,4464634531228745654297),(847,133605831188693),(848,133605831123122),(849,1135006073687965820),(850,136354341593271),(851,9335174029561080512725),(852,1982650),(858,1121520016703463627),(859,10201284637),(860,102816753819818),(862,16980345037),(872,1089970077414260850),(874,12483493912),(879,14362820694),(885,12483739702),(934,15033958544),(935,13087752347),(939,2064626),(941,8264925050529462878257),(942,8855301948225745174700),(943,1504264404458881094),(944,9335137996365679460546),(945,1094502268303753416),(946,3383655),(947,16174817453),(948,1616818657659502606),(949,9150621011627119288416),(950,3449209),(951,76472675203015411734609968),(952,1008908577555570715),(953,133606233923782),(954,977399330331181209),(955,1139534415011578050),(956,13872496542763753201752),(957,98967590600794),(958,36573843430029008950460454),(959,1121530462130938039),(960,3481959),(961,824256599686439062),(962,3088695),(963,74962256325246109491986630),(964,34155991790799201516257294),(965,12549709851),(966,16174817449),(967,1292558934397468686),(968,15973843139),(969,8191322754810601742471),(970,8523413698179507732623),(971,8965991420966902775942),(972,11437526296992653131814),(973,1135043461982617785),(974,34156139369264188121284678),(975,72846562326922064265871494),(976,810745250981281889),(977,842272097640358027),(978,1891538234929102862),(979,1040432681274515591),(980,1094492919233421465),(981,1139547611231568050),(982,1121529913046130869),(983,963850593868234838),(984,10470228065),(985,3481935),(986,132504104665257),(988,3514703),(989,31133049948863736691679246),(990,3449143),(991,1139534411320164492),(992,2064570),(993,2064579),(994,707150362641645626),(995,1134987379708313724),(996,1139534415615557826),(997,5111756551216299013700069774164103),(998,139102986444973),(999,3449175),(1000,2810143),(1001,3383639),(1002,8117337594290481823883),(1003,2547999),(1004,963870386218524806),(1005,3247018815225808371782),(1006,12953444525),(1007,29319845718421472788291606),(1008,124259780608138),(1009,1139547611231617208),(1010,15973753047),(1011,869297544769192109),(1012,12550815883),(1013,5030592245946530068857430998073478),(1014,122060220686486),(1015,129755929600175),(1016,1139547611231699122),(1017,133606502359210),(1018,3383631),(1019,2941271),(1020,1139547611231748312),(1021,116560246309013),(1022,130857387450534),(1023,783706608773414958),(1024,121508115734677),(1025,102266662387880),(1026,1121520017039089872),(1027,842274297670213779),(1028,8264983604474263158880),(1029,3481969),(1030,1121529911972421813),(1031,139104933011682),(1032,1135039063399211180),(1033,247615514129579596624601300998),(1034,1035927975893524519),(1035,12550750259),(1036,93698650647388621143105574),(1037,65289669010057027776749704),(1038,102816753819802),(1039,16624574905800796888285198),(1040,614090803816425138908133204166),(1041,1116998270905163831),(1042,13208332681418425950255),(1043,130857051578507),(1044,122607828213807),(1045,130857051480203),(1046,1661854653933207566),(1047,139104932995265),(1048,1139540463197946050),(1049,16980344949),(1050,123160135016604),(1051,1117027414004408500),(1052,67103316034431699526033555),(1053,139102986346675),(1054,16711688375),(1055,1071952929991499918),(1056,8966117537701804040339),(1057,133606166577325),(1058,72846562326919316359364784),(1059,557140120736047996190571241612),(1060,1121529913046376658),(1061,900812295659192457),(1062,83568722632727),(1063,3449191),(1064,995414828352340162),(1065,1103501219409232066),(1066,1013429227600052418),(1067,1121520016837673154),(1068,918831641232777354),(1069,9298280542513307254996),(1070,13872496542762007986201),(1071,136903694753961),(1072,74962256325246109492125894),(1073,1135039063399211201),(1075,69521425977623634031214786),(1076,133603213615274),(1077,779209057533853835),(1078,1116998822675251352),(1079,1085491219483205826),(1080,1042418959786412277015595376678),(1081,1094477526070509718),(1082,123709958062285),(1083,1094477526070542490),(1084,123709958095049),(1085,1121523315305160857),(1086,11437373169657520111641),(1087,15101255855),(1088,139104530170037),(1089,133603213631642),(1090,8117544775266705023116),(1091,12550594707),(1092,1117024664621359281),(1093,1121530462063894697),(1094,136905573990569),(1095,999917328870744214),(1096,9187573055923462799541),(1097,16107651184),(1098,1094498968359362743),(1099,1013431976714674321),(1100,869296444452053046),(1101,134156727935186),(1102,9187564047074940551344),(1103,1013429226861772953),(1104,134702725243050),(1105,10470228112),(1106,74962256293718160435437736),(1107,1099011914909311159),(1108,1013431975707648145),(1109,9150679567226287751366),(1110,69521425955105635693035714),(1111,67103352950434546278785162),(1112,1085494518957400233),(1113,71939646596776410226499778),(1114,16175128798),(1115,132504104665233),(1116,12617982821816877670422),(1117,6789090952341408063623),(1118,136902151053457),(1119,1892574),(1120,106115221495953),(1121,1080992019110232231),(1122,16912924726),(1123,15033630864),(1124,121509793718447),(1125,1094505015673315511),(1126,133603213631658),(1127,1013428126947156118),(1128,7121276478999942758446),(1129,1121515067961434281),(1130,8597223194669492920498),(1132,1116992773347090489),(1133,623996742240588306150480822446),(1134,873792346357121158),(1135,133606166577322),(1136,126456722931809),(1137,1013431425616593053),(1138,1040428282691272873),(1139,139104060448981),(1140,133605831155925),(1141,9298253519815964197066),(1142,1013426478418247825),(1143,8781523980229606236330),(1144,106115153797167),(1145,1581105),(1146,8117522254519789093004),(1147,1071986468854669517),(1148,133606166700245),(1149,119311374639250),(1150,8781695141208057569449),(1151,13208413754460270772311),(1152,1139532215182966941),(1153,106114214731921),(1154,8597155617034575487126),(1155,12953493657),(1156,1085494518957662409),(1157,16174817425),(1158,12953428113),(1159,138553498763388),(1160,990894732896010387),(1161,128106460790951),(1162,1121528812863299737),(1163,9298276039463368556754),(1164,8966158070648139251906),(1165,133606502359242),(1166,1139544311555875029),(1168,1121529913046163637),(1169,1094506116325793975),(1170,1071983720075436198),(1171,16980517084),(1172,12550750355),(1173,74962366803024376308850840),(1174,7158178969947227742342),(1175,8966135548799832473746),(1176,1661894790738673720),(1177,105563317608538),(1178,1116954837042126938),(1179,589329282504820461436558229638),(1180,106115221528721),(1181,12953460905),(1182,66498742309026112249938060),(1183,9335174031209945268380),(1184,1139544861177446556),(1185,76473745663672969002844328),(1186,58640023505268317957251218),(1187,1071983720074961031),(1188,8523395679932774949014),(1189,8486511180284925698087),(1190,9187564047074940698790),(1191,139102986543277),(1192,9335174031210079281335),(1193,837768498281513018),(1194,138551350747200),(1195,16913006656),(1196,16913268832),(1197,8781460923787441963176),(1198,8781523980229606236333),(1199,1504258906229702670),(1200,1657386792259026961),(1201,16913399920),(1202,12885925952),(1203,1008885488952279121),(1204,10201342042),(1205,16913317990),(1206,138548666663009),(1207,105562780737600),(1208,139104865894573),(1209,138550679658550),(1210,864790096045736000),(1211,12886425697),(1212,8966189603542111928454),(1213,1094505566838505638),(1214,1035945574924869696),(1215,1094505566905884838),(1216,1071958427885191337),(1217,73148129496350693686198425),(1218,121510397894802),(1219,1139541562776576173),(1220,139103388950701),(1221,9298276039463032750258),(1222,1013431975707648148),(1223,124257364729994),(1224,102814673133707),(1226,106115422920879),(1227,1071980969685639343),(1228,16912613473),(1229,1135030816055304348),(1230,136902151110825),(1231,1013432525933666450),(1232,1071953480082710663),(1233,139104395739312),(1234,132506319184045),(1236,1135039060043497647),(1237,111225640025577860217970735),(1239,139104395796656),(1240,72846082666534655126831298),(1241,1085484072456175761),(1242,133606166700233),(1243,614090803558139179633424572587),(1244,963886882651439303),(1245,56221839824645732097507474),(1246,139104933011687),(1247,1121514516997619865),(1248,106115154387089),(1249,106115154436265),(1250,13208337187767973240879),(1251,131955691233424),(1252,1914087023150120998),(1253,106115221545133),(1254,1013431976714764369),(1255,1818799),(1256,941344690761965702),(1257,69521204589670402100478086),(1258,9335043387783591919760),(1259,1085491220154228889),(1260,1071984816164249742),(1261,16711688345),(1262,102816485163155),(1263,15503966383),(1264,896308694488260742),(1265,157233317101590),(1266,8302034750498034778306),(1267,900812294585450633),(1269,7969822201690302128264),(1270,106115154485424),(1271,8965959893569615552647),(1272,14027415690),(1273,1135033558256771143),(1274,101167351849095),(1275,74962256325246109491724454),(1276,12322934004627232448526),(1277,9298276032309361516649),(1278,1099011914909589718),(1279,8781713152855103619244),(1280,9298240007917234651306),(1281,130302598029450),(1282,1085470326144606353),(1283,968375087236792473),(1284,139104395952301),(1285,130304678707373),(1286,8302030247998388715677),(1287,124806650757288),(1288,842273747646120104),(1289,98967590600871),(1290,106114617516185),(1291,136902151102633),(1292,111612980969628),(1293,9150593986187239162008),(1294,106665178693807),(1295,1400667318371532822),(1296,56524034381556543437242513),(1297,6899911046515666509959),(1298,1094498966681591986),(1299,1139547061408858292),(1300,80273610948733),(1301,828762948696760467),(1302,124258371362986),(1303,9298240007917234692266),(1304,1040432681274720431),(1305,8523238035800989048982),(1306,73450766941771153106346137),(1307,1121521114201645228),(1308,810742502202212376),(1309,824254950418882710),(1310,98967590625448),(1311,1022435325195247754),(1312,16711688373),(1313,1008905284121591904),(1314,9335174031207931773085),(1315,1013431976244519052),(1316,16241590296),(1317,117659959230487),(1318,8117486221324723585168),(1319,12885696602),(1320,810742502202146832),(1321,183623408468015),(1322,1504313882884890671),(1323,133603213631661),(1324,138554573168781),(1326,1121529912375025817),(1327,626472924513697969712125378754),(1328,8302012226449093894172),(1329,8302030247994227081244),(1330,837769598330101899),(1332,126454038577217),(1333,12953444497),(1334,71937986182620551457398954),(1335,138555110088899),(1336,1099011913835569335),(1337,15975425339125202829350),(1338,1071963376492871855),(1339,96768768483467),(1340,126456924520550),(1341,1121530462734844057),(1342,596759038619043549362039308464),(1343,68010268680584049615675537),(1344,8302034751046850683025),(1345,8302034738949739716753),(1346,122060152684609),(1347,1094498968627724434),(1348,1035927981732978822),(1349,1121529912375124149),(1350,8302034751048058945681),(1351,8302034753245873905809),(1352,139104933011676),(1353,9187491980683265982621),(1354,9003105606937009897652),(1355,139104530170069),(1356,1135013221251162159),(1357,1121530462734917785),(1358,1771099123350092562446),(1359,130855441146029),(1360,8892294512816187121750),(1361,139104060121269),(1362,134156727894211),(1363,1117027414004105365),(1364,8892380098803105546409),(1365,9187491980684071370946),(1366,16913465464),(1367,6899906541266771706006),(1368,10470006812),(1370,1049431081818857606),(1371,9664700432),(1372,10201571352),(1373,166029410254886),(1374,16912678936),(1375,132506319282349),(1376,138554706690072),(1377,8781474434036165386382),(1378,122607627501736),(1379,76473745663667471444705448),(1380,842272097908883612),(1381,111230326070596805665177648),(1382,7121217923957040218209),(1383,9335115457474271305909),(1384,8855504605810728960144),(1385,16241918016),(1386,8892402614602017669289),(1387,1090000864746487964),(1388,12550815917),(1389,138552827142230),(1390,85772310036623),(1391,842272098311569576),(1392,102816418201768),(1393,810742502202245148),(1394,1035930174715650106),(1395,130304208887976),(1396,15033909344),(1397,12886425664),(1398,117659958722583),(1399,130857454854339),(1400,73450139590326567721648266),(1401,10470252679),(1402,842268248611438740),(1403,8965991420965426512006),(1404,134702188298408),(1405,8117490716677812420753),(1407,534850550051423518200243028102),(1408,8117526745474831425676),(1409,6789217056979600720008),(1410,12953510069),(1411,990891434361176217),(1412,10201727066),(1413,1139531664017686696),(1414,16643981371),(1415,139104933011629),(1416,842273747176341672),(1417,138548935098393),(1418,972878136168620182),(1419,8302034746649475563673),(1420,7969822195093903450262),(1421,1139534965505482925),(1422,133052987965608),(1423,188030850195478),(1424,1818670),(1425,123155772080153),(1426,133051377188978),(1427,1008912431886819375),(1428,15436562534),(1429,1139544862452252840),(1430,56524071293059089365827752),(1431,864793393237860410),(1432,102264380407942),(1433,6789108968389319221384),(1434,1139544310817661106),(1435,864771402066083937),(1436,16644522104),(1437,14832722058),(1438,133605830647955),(1442,1094498968694833299),(1443,1094498968694874259),(1444,122060287959235),(1445,9150666055327894225091),(1447,8191327264458147504329),(1448,133603750527158),(1449,65289816381322892860866696),(1450,1139543212849643724),(1451,9150449851754151936057),(1452,999917878961627271),(1453,123155503644737),(1454,123158188458080),(1455,10469720129),(1457,13087801369),(1460,15033958490),(1461,1085466478122246234),(1463,69521204589670402100715667),(1464,1013431976446206097),(1467,7969961800084342595720),(1468,626471110645348697702128959644),(1469,657604719695413277),(1470,601708682750104822893356957870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1954217815d0e69 0x9fc0f283ad13b6 0x1f142c6869883cb 0x2834471884107c2) (w 0x24ca1d6c6e10882 0x1cd412880f1137e 0x10ec1d684371192 0x98437081e50ab2)) (q (w 0x23243588a9904fe 0x15641d68735086e 0x10ec13f86e103ca 0x2dc410b40f184c2) (w 0x1ba424488710c06 0x2df437381970bc2 0x1b04376887f0042 0x15320f2c6d90882))) (q (q (w 0x11040f2851f0812 0x98407884250f92 0x85e416896083cb 0x10f4374854f0912) (w 0x984315807d0dda 0x19ca13fc9cf0042 0x147c40787e31116 0x2df4373819704fe)) (q (w 0x7944e78b710042 0x3c422087c9084a 0x192a0f2c2610d82 0x58c36c427f82ba) (w 0xeb613081e50dc6 0x98433481570dc5 0x26d45be440983ca 0x10de0828142885f)))) (q (q (q (w 0x2b4052848f00b6 0x19c2d2820b05be 0x18ac0218b770d0e 0x192c1ff879302c2) (w 0x65c244808702ba 0x1ba41b5842f0dce 0x1b044e782fb0042 0x10d40f286e30dda)) (q (w 0x102413089010866 0x9fa204c0f1075a 0x5843158a6b01be 0x79437183ad0812) (w 0xd142bd43ad84c2 0x2cba204c51f106a 0x222c50787e3055e 0x10d44808b0f0b7a))) (q (q (w 0x203c28f86e30812 0xd142c04409937a 0xd16417851f106a 0x222c52282ad1655) (w 0x26f420483451202 0x9840f283ad0a3e 0x110445a41e581e2 0x17602e8796868b)) (q (w 0x10b44ef842f0615 0x11845bc891d0882 0x110417d43ad81e2 0x10260788429085a) (w 0x169221dc48910e1 0x18b4108836f00fa 0x23b4311448f8dfe 0x10a4220842508b2))))) (q (q (q (q (w 0x65c247454f81e2 0x122422c88ed0d86 0x1bf438186ff084a 0x102421480210a9e) (w 0x3c422089cf075a 0x58c3a444098232 0x153e0b186cc891f 0x84c043843b0f49)) (q (w 0x58c3a18745032e 0xbec4e78021085e 0x10d4480848f0a9e 0x3c420484310866) (w 0x2ddc2cb868a85f7 0x186c1ff87930086 0xbec37c89010e9a 0x102421881e5086a))) (q (q (w 0x58c5ad42fb81e2 0x3ec110874c885f 0x76447782d10496 0x10ec06f842e8877) (w 0xbec2b78431048a 0x10be078840903ca 0x92c07d822112dd 0x10ee0ec88ef05a2)) (q (w 0x91421d80df0c35 0xbec2b7842f0df2 0x3c40f284090862 0x12d4255861885f7) (w 0x74c50c84be8813 0xfac172823915a2 0x1f242128b711146 0x15c4204843d139e)))) (q (q (q (w 0x10be07881e505f6 0x10ee1cb850b0219 0x1054255c69505c5 0x12fc0e9843b115a) (w 0x10e44a08359069a 0x1024217891d106a 0xbec0f28571075a 0x79c246442f81e2)) (q (w 0xb8c3c982e50d2a 0x10242f7886c8877 0x10bc21a89010876 0x3c40f282fb0ae2) (w 0x86410f8ac88813 0x76416888ef0496 0x221c4e9442f8ade 0x43420a8af3072e))) (q (q (w 0x12e2086cb3505a6 0x247421c834d06b2 0x20d4495810c8877 0xeb421780df0882) (w 0x110407881e505f6 0x87c07d410d8812 0x76416888ef0496 0x17bc2588aa2843f)) (q (w 0xb44171886d085f 0x3c40f282fb1256 0x434122821f01be 0x3c4204856f0882) (w 0x20a086c2fb03ca 0x219c4a04083837a 0x9165078942843f 0x43428f83f914bd)))))) (q (q (q (q (q (w 0x20d410f42fb81e2 0x4341d6851f05f6 0x110449f42fb81e2 0x160417e8ac88813) (w 0xe841d3880d111a 0xbec22088350812 0x43428f81e5075a 0x1ae450742fb81e2)) (q (w 0x222c40784d10962 0x254480851f148a 0x3c40f2810d05f6 0x23341f088dc821b) (w 0x2d1c3e484251106 0x19a40aa86d883cb 0x1e4c59742fb84c2 0x10c448086e3041a))) (q (q (w 0x43407882fb086a 0x58c371420d84c2 0x1b6410682fb8882 0x248c3f2420d84c2) (w 0x43410680f103ca 0x3cc2e887ea83cb 0xbf619284150bc6 0x281c152800d0c15)) (q (w 0x232417e80ef0f52 0x79441a8b790872 0x3c452b855904a2 0x1d320f2c10d041a) (w 0x9c01682fd814a 0x3cc26388730eba 0x273c4418061027e 0x295c21e81e50862)))) (q (q (q (w 0x9e078810d041a 0x28fc439819f0c15 0x12f456781dd1592 0x10e41ac834d1192) (w 0x295c2ac843b16f2 0x11042b780f1021a 0x67c21782c283cb 0x3cc26388730746)) (q (w 0x9c0f28061119a 0x9e08680f1041a 0x20a4010846f04fd 0x9c35284410dc6) (w 0xf5a106c261021a 0x22fc1ed4325882a 0x94416881d90ae2 0x2c1407986928747))) (q (q (w 0xe8c0f2864300c2 0x9441688a5703b2 0x4340788027041a 0x1f8c1548164804f) (w 0x87a0b2c6d9084a 0x147c0b2883516f2 0x3c4013810d04c2 0x222c313895282cb)) (q (w 0x10d458789010b7a 0xbec0b241e58a3e 0x43413086d903ca 0xa120b2c0f1004e) (w 0x295c51b87e3073e 0x147c4a8825114e2 0x16f41ac809483cb 0x147c0f281650efe))))) (q (q (q (q (w 0x9e078810d004e 0x1e641ee87850ef1 0x13740cb8b490e36 0x12e453c86ad0ade) (w 0xbd4379891b0fde 0x5400c88950d06 0x145c28a8241001e 0x1c8417c82f70a1e)) (q (w 0x4361fd886c81e3 0x43420a810b05c5 0xc0c17f8b490fda 0x42c2b784b88217) (w 0x143c2b2851f01e2 0x1b741c585ef112a 0x9c17c82f705ea 0x1ae4142402784c2))) (q (q (w 0x822078caaf1422 0x93c140817d0056 0x4360de86d08217 0x2a920b2c2050041) (w 0xbe443741e585f2 0x8360cb881e8413 0x87e2668a9f0a01 0xef2130c5211119)) (q (w 0x8c19b42fb8fa2 0xb40d84303805e 0xdcc27a80f88363 0x76450c8a2c8717) (w 0xe8e13682b8873f 0x22721d6c08706c5 0xf6e2e081ef09be 0x29449c822d0da1)))) (q (q (q (w 0x40e0818105019e 0x1b421f0c1310d51 0x8b408e84098556 0x2940a685e7044e) (w 0x105638e8103014e 0x8b4212c9070da1 0x1022217c67900da 0x10d616f84098562)) (q (w 0x9420a806d085e 0x2f41f085dd0056 0x19e431e865d0e02 0x105620482e287c3) (w 0x50a217c67900da 0x40e33c842f0206 0x8b436880cf0285 0x24e2217c4350136))) (q (q (w 0x40c217806d086e 0x197431e867907c2 0x1c040ae816102ae 0x2304368410382c6) (w 0x10421243e1819e 0x10241f084090226 0x55c31e8679121a 0x40c0b1870102c2)) (q (w 0xf860ae865c8207 0x4fc05341038206 0x28c0a6442588a2 0x1092217c4570147) (w 0xb92212c8e30666 0x115c47683ab085e 0x1c7408187471502 0x40c3a38a81084a))))))) (q (q (q (q (q (q (w 0xeac0a344258e3a 0x1c74540845711da 0x5d21d5c1030e8e 0x10c43ab41298252) (w 0x1d1c21283ab02eb 0x5d422b43ab8206 0x291a0bac1030e8e 0xeac0ba88ed013a)) (q (w 0x5d608187470e3a 0x5d431e81590cb9 0x200408a4175964a 0x25c43ab43ab88aa) (w 0x10541718175056a 0x2dc431e417582ea 0x1f2433c840b02d2 0x40c3a3871d0862))) (q (q (w 0x10563ab81750e02 0x40c3a3871d151d 0x57c31e4103882a 0x40e0ba87010206) (w 0x1c04081815b0cb9 0x76441f410382ea 0x1056010817589ca 0x16243b6883310b9)) (q (w 0x227c22d4297852e 0x84c4d18752884b 0x10be3ab871d0416 0x664141810b050d) (w 0xd0a085c4e503b2 0x108c3f788c90c4a 0x10d62b784d10bfa 0x6644c085990215)))) (q (q (q (w 0x7642b7871d1622 0x42e3548757086a 0x10de08588290d75 0x2c14171810d05c9) (w 0x244422f8608821b 0x23b41c380d10da2 0x18f421884250ad6 0x56c0af86790cba)) (q (w 0x1d1c086870102aa 0x1cf426884cf086e 0x1f22086c71d0d52 0x2b5a1c3c44b11a6) (w 0x10c41c386d103a6 0x2b3c38e8a270ada 0x436086871d0d52 0x12121c3c78107bd))) (q (q (w 0x694242443789ce 0x10ee14d82848873 0xe7e4c784c5073d 0x53a228c50715ed) (w 0x26bc41842fb85f6 0x118c1c5446f8992 0x15bc24884ff0a02 0x12741478502891b)) (q (w 0x2aa43b0428f8ade 0x141e35c8610893b 0x11522acc8d916ad 0x2d24384457b8862) (w 0x177600883428b83 0x178625c834b01f1 0x178e270821d12b9 0x116a2f8c0e71465))))) (q (q (q (q (w 0x2b4021811111c6 0x18c59d411180da 0x15bc54f85fd0846 0x116c1ee876e8c13) (w 0x18963cd8a708c33 0xe7a313c12f150d 0x276423f439f88c2 0x18f62b789f70f2a)) (q (w 0x1544225856710ad 0x9445158af08acf 0x53c1da83648c87 0x10c43e643b58f72) (w 0x270c59682e08ce7 0x2334364467d9396 0x187c46f872b032e 0x22c01c80aa8c3f))) (q (q (w 0x1ebc14689dc8d0f 0x1a4e11284c50d0e 0x28f402081c51665 0x1a4c2f1892d0f5e) (w 0x140c38484c511de 0x894343828d09c2 0x13160aa866e844b 0x89653586f5044a)) (q (w 0x1ca448581630de9 0x89636f822506fe 0x13860ad890b0de9 0x1092112c2250ca6) (w 0xe41a080ad027e 0x7142ca881d051a 0x37c1bf81110a06 0x8943848a850ade)))) (q (q (q (w 0x194c48586f50dbe 0x242c37a84c509c2 0x1a4e0aa86f4898b 0x264405446ad9216) (w 0x238c21246b180ce 0x2a4055835d0086 0xa3435880928153 0x1b2638480df0152)) (q (w 0x2b408d835d113d 0x2a436480390056 0x15bc06f837f0a02 0x1314356866f150a) (w 0x89438484e10ca6 0x89648586f50dbe 0xac0a6844b0229 0x2072262c0390136))) (q (q (w 0x227c21289eb027e 0x131405384e180de 0x1382262c0cf0072 0x13141468143013e) (w 0x1c240ad8653019e 0x894550890b0dea 0x1bd4542837f0dbe 0x58c39442259216)) (q (w 0x242c37a8225098b 0x894356866e844b 0x27045828594844b 0x21c54e46ad921a) (w 0x207408f86b90392 0x88c357820b1496 0x1b7c17182ab05ca 0x8b417246ad8d5a)))))) (q (q (q (q (q (w 0x1ab648686ad0b2a 0x2bec44f46938d26 0x32c0a346af8896 0x10c44381148d73) (w 0x1abc36f86b911c6 0x56c32987af0196 0x2a1438486930cde 0x50a35cc6ad0dea)) (q (w 0x1b26349866f00ce 0x1ac40df8991014d 0x34406788ed0b2a 0x1ae403381d10d92) (w 0x1a4c33786df0e12 0x1ab437a815b0ca6 0x1a4c0a4866e8d63 0xb540f3875c8d73))) (q (q (w 0xac35c8a630236 0x89405380ad0116 0x23b435880390dbe 0x1bd40ad865301a2) (w 0x1c24349866f0d5a 0x1bc0a084248d73 0x1c2406888ed0d72 0x56c32986930cde)) (q (w 0x51a35cc6ad0dea 0x16540de80ab089a 0x47408a881d0056 0xe435c8af50d5e) (w 0x2a140ad86530d62 0x1ab437a86df0e12 0x187a357c6930cde 0x7e40fd84c30392)))) (q (q (q (w 0x162c40585a109de 0x187e1098087029e 0x187c01080a31341 0x113c4f8811501ae) (w 0x4c408f872d06ce 0xe454282250ade 0xa3437a815b0ca6 0x1b7c349866f0d5e)) (q (w 0x1bc0a640a38d5a 0x194c38480a3084a 0x1a4c33786f502b6 0xac05340a38d5a) (w 0x298c226813f022a 0x194c01c8a850146 0x1abc14686f502b6 0x1ab436f86930cde))) (q (q (w 0x1cac30c8ada8147 0x103439888890906 0x116c017802d0416 0x4f447680a7015a) (w 0xe405180d10276 0x2a140ad856f0ca6 0x1c24357828d0e4e 0x1bd436f82250e5a)) (q (w 0x1314349866f0d5a 0x1ca2051c6ad0dea 0x4ee051863302c2 0xac42ca867315b5) (w 0x57c37a890705c6 0x4ec05186330e4e 0x4ec0a9866e8277 0x194a09dc0a30c66))))) (q (q (q (q (w 0x28c319813b02b2 0x275c47180ae8147 0xac47680aa815f 0x70406880cb01fa) (w 0xadc2a9811d0236 0x137c281413b8082 0xddc056413d892a 0xebc06a413f80de)) (q (w 0x62c0c6823681ab 0x73410c88ee844b 0x38e15680e2846f 0xa362a683a30aa5) (w 0x1a841bbc0c50731 0xe8e12582d30a2a 0xebe58d81ef1351 0x6c610281b10405))) (q (q (w 0x2dc2203c4070fc5 0x120e54787c90816 0x141a10bc215042d 0x79e0f381ef012a) (w 0x2a8a12fc25f0aed 0x1a444c244c58992 0xa3a281c56b0a26 0xdda147c88d0bce)) (q (w 0x76416843778742 0x1866576814e8b2b 0xb8c30fc1bd04b5 0x11843f0463385ca) (w 0x19be0af863a8ca7 0x19a2348c075014d 0x1ab633886938abe 0x1be2357c9071591)))) (q (q (q (w 0xa6433e46b18c36 0x8640e68a6c8cfb 0x90a0e6c56f1396 0x90e1dd83bd073a) (w 0x2ac056805300e9 0xd2c19f439d8082 0x6f413686d0867f 0x52a35cc2e505c6)) (q (w 0x10c422b46c9874a 0x1ae635c856a8da3 0x1d5c21881550cf1 0x10240a88a488dc3) (w 0x2b4c17282e30c12 0x1aa421886790dc2 0x1ae2204c1030eae 0x18263ab84090bfa))) (q (q (w 0x1ae62b588a10c21 0x162c2d081f90392 0x1d5c08684090d52 0x2b4c2178103010e) (w 0x260c33c442f8c12 0x53c32e8155023e 0x39420486a902b6 0x1824569810d0da6)) (q (w 0x21c220872f0eae 0x1ae2217c42f0206 0x43421786bb03b2 0x1d5c35481030812) (w 0x139438e8a74821b 0x1d1c06f83e08813 0x15fa1f0c103021a 0x1842217c16f02da)))))))) (q (q (q (q (q (q (q (w 0x58c569457f920e 0x42c217865d0afe 0x40c1f081d90812 0x40e354810d0e8e) (w 0x1ae2085c2db149d 0x18d453a82d11442 0x10d45af815f0862 0x1c343ab810b0e6a)) (q (w 0x76427281030ab6 0x120c39a410b8d52 0x42c0af8635149e 0x156c386875705b6) (w 0xa84283410b8206 0x7640858ad305c6 0x56c524410b8d52 0x2512085c10b021b))) (q (q (w 0x29d41688929132a 0x2b4c0ec870d09ca 0x40c2ad86a90216 0x30e0618adc8217) (w 0x1aa40a884ab1491 0x156c33880c30846 0x18ca1f0c6a90206 0x1aa416a82e304ca)) (q (w 0xa7c4b880f08813 0x1d5c35485070546 0x1f1401582e301e3 0xb141f08409059a) (w 0xa8e35481030ab6 0x26c39a87bf0ce1 0x9ac11c815d02a2 0xb9431981bd098a)))) (q (q (q (w 0x292408581030ab6 0x1d5c16881d30d2a 0x26e15182e30d52 0x2c008810b0125) (w 0x2b4a151c26504b2 0x2c721f0c09b021a 0xf8415482a512e2 0xa8e3ab82650546)) (q (w 0xb5402d89f50d31 0x1aa412781030ab6 0x27d40bd43e18546 0xf84127870d03ba) (w 0x1aa4081855b0546 0x2c0088092849f 0x56c0898a4887c3 0x45c19988508813))) (q (q (w 0x2924151870d0226 0x40c2ad826702b6 0x96441d809b15a6 0x93c1b48569099e) (w 0x50c2f942a38eae 0xac34c805b00a6 0x26c081855b0546 0xf84127825904ce)) (q (w 0x264270405b8216 0x33c218814d013a 0x293c52486350e6a 0x1aa42f9815b02be) (w 0x40c2ad870d0eae 0x45204cc09b15a6 0x227c29a802b0762 0x133c29586990082))))) (q (q (q (q (w 0x15b42b587e90ef6 0x18d439a84310bfa 0x56c0af8a4f1492 0x1c343ab86a90be6) (w 0x26c56981030ab6 0x27c202dc09900b6 0x10c4493409980be 0x26e2f98a4f0e6a)) (q (w 0x16e08583e100b5 0x1dda127c42d0ad5 0x1dea133c4050816 0x3c2151c2a50536) (w 0x3c6168850704fa 0x1cd421881510ce1 0x156c136856b02ba 0x1a5452481030c66))) (q (q (w 0x9f635481d30eae 0xb8a199c4890479 0xb8c35480f104fa 0x89620b822481e3) (w 0xb44494861106d2 0xda4112825884fb 0x3c42048ad2844b 0x92405c825b037e)) (q (w 0x3c413e8225110e 0x89635487570216 0x17cc52784310e69 0x156c04d875684b3) (w 0x186204dc0f10206 0x1cd42c18a830882 0x56c52785a31492 0x84386808703f2)))) (q (q (q (w 0x156c0788ad30216 0x2d7c08f820b0206 0x894169809b0476 0x724081855b15a6) (w 0x1d5c08580f104fa 0x13145b5409b8d52 0x156c04d875d046a 0x3c413e81d30206)) (q (w 0x26e35487570216 0x65c043876909a5 0x40c2ad8b68844b 0x4ec2f9423581e2) (w 0x110458d852d0ef6 0x1aa411a840d0906 0x1d5c23584630e1a 0x3c4569815f0c6a))) (q (q (w 0x2b4c08681030ab6 0x26ac39d413b81e2 0x1cd42b6846f0986 0x16bc4058a4f04b2) (w 0x26c386875704ee 0xa440858021032e 0x156c36580f115a6 0x1104241423b8206)) (q (w 0x57c52786350e6a 0x364524827d8e1a 0x4ec39f823b15da 0x1b2c0788ad30eae) (w 0x293a09dc1030ab6 0x8ee081855b01e2 0x12c429588211165 0x1ae42b5827d0152)))))) (q (q (q (q (q (w 0x96452486350ada 0x1aa42f9815b02be 0x2b4c02d870d0eae 0x13a4271809b01e2) (w 0x8ec39a813b0e72 0x1cea09dc1030ab6 0x1c343ab813b1346 0x4ee04d81030ab6)) (q (w 0x156c38689a30ead 0xc6211dc09b0206 0x292409d875704fa 0x156c0788ad302b6) (w 0x2ac31a43198206 0xc64191832902be 0x2b4c02d81030ab6 0x4ee09d809b01e2))) (q (q (w 0x12c445984870581 0x130c05480870392 0x1cd42b6827d0d72 0x293c12c8a490c6a) (w 0x1aa42f9815b02be 0x42c010870d0eae 0x26c0788ad300b6 0x40c2ad823b0e76)) (q (w 0x2da202dc13b09c6 0x3c4081855b081a 0x96429586348137 0x154411a870d02be) (w 0x2b4c02d82a90136 0x1d5c081855b01e2 0x1c345678a268137 0x156c02d86a90136)))) (q (q (q (w 0x2a63ab84c90206 0x7243fa8a550981 0x130c4d582c10c02 0x110404380f90e4e) (w 0x1cec24484550ade 0x1f943d3831a8277 0x4ec39c84e30f0e 0x843e487770612)) (q (w 0x1cfc0788ad30216 0x2a402d89710546 0x156c386809b04ce 0x1fa211ac7570206) (w 0x1e9c49286990502 0xa8c403856f1466 0x1aa4081855b00b6 0x1ce412c813a8477))) (q (q (w 0x2a44b8873f0476 0x42c01080f115a6 0x156c386809b04ce 0x8d418287570206) (w 0x2a424183708153 0x40c2ad87570e1a 0x156c5b480f115a6 0x17ca054c0f10206)) (q (w 0x17c43d386990b2e 0x25c415180a908c6 0x40c2ad87570136 0x434354805b01e2) (w 0x265a02dc0f115a6 0x94402d409b89ca 0x15bc40885e08153 0x40e0ad86b081e3))))) (q (q (q (q (w 0x2aaa085c61b16b9 0x253a086c8e31152 0x137c4a6413b885a 0xdb44b38744846b) (w 0x96641382d48477 0x12ba133c56f03ba 0x66429d427d83b2 0x23c43ff41998cfa)) (q (w 0x6643f488870d36 0xa0c3f382850d02 0x73456f41998152 0x23420e6c29f0532) (w 0xa7c14c8a4311e2 0x66405481cd15b2 0x7fc23184ba8333 0x27b413482831462))) (q (q (w 0x15a42b785271546 0xa664e5853a839b 0x73414c82a107a1 0x5b451c41cd9386) (w 0x14ec11182a114a2 0x270c582856f12b6 0x10ea0e6c1cd09a2 0x7343e04299848e)) (q (w 0x7360cc8ae90332 0x6640e68b270041 0xaa420685528333 0xa7e06e83ba839b) (w 0x2252150c02d13dd 0xa8e0bd817f05ee 0x182a18cc8cd110e 0x220c59e84e508f6)))) (q (q (q (w 0x94400588870512 0xb0c25a8a248653 0xda60c686108587 0xa0a1b6caa91089) (w 0x67c15383d18152 0xc662e88318854f 0x188c33581530c59 0x101628f850e87c3)) (q (w 0x40a204c4e312fd 0x9c4fe410381fe 0x10be27388fc8847 0x1e4a21acb49115d) (w 0x137410f443b860a 0x9f61d7827c843f 0x173a1d7cb491159 0xacc187446395de))) (q (q (w 0x11ae57788b2861f 0x2792063c0c716dd 0xc1c022446f8882 0xe2e279838a808b) (w 0x812257c0270c19 0x9f225dc1d909ca 0x13745aa427d957e 0x1161be8044898b)) (q (w 0xdf615882ab0019 0x15aa270c4b50ae1 0x241c31944e9804e 0x6660cc86a489e7) (w 0x18cc283c8cd00b5 0x243425b452b960a 0x14ee0cc84411382 0x169c29581530d59))))))) (q (q (q (q (q (q (w 0x2c1429d457f8a56 0x16a2bfc05b0afe 0x12dc553453b8a76 0xb8c2b589d5037a) (w 0x1104218867305ca 0x15fc582852b0f82 0x1a94582853b0332 0x2a41674199907a)) (q (w 0xc44213895e8a57 0x1ec45918656884f 0x15fe41581748a77 0x124c0f78b0b145d) (w 0x76c41587f30402 0x10dc0be81a5033a 0xe4428882930ee6 0x226c23083970792))) (q (q (w 0x5f60f2856f004e 0x10ba21bc57f131d 0x124e4d28ac5092a 0x26243298a651315) (w 0x2b1445281cf04fa 0x12f22bfc4610926 0x874280859793e2 0x87626681cf0a3a)) (q (w 0x3e228ec267131d 0x28bc10245cf89b6 0xcf427e42059056 0xd3c26585e10a02) (w 0x209c16a892e867b 0x7f40e486530022 0x21c1b185cd0b0a 0x6d4186813d06ce)))) (q (q (q (w 0x22c420487730322 0x13340108ac5092a 0xc2407c83910926 0x99c3e0413d8ade) (w 0x4f4475834309fb 0x1f8209ec309123a 0x247426d81eb09fa 0x13f62b7830901f2)) (q (w 0x1a8448e82510f81 0x18260a385928be3 0x9643f0460d859a 0x1e3430642598ade) (w 0x2b1421b80df04b2 0x24bc2b780f9099a 0x4f406384fd0be2 0xc2418380270882))) (q (q (w 0x143c1d886a111d2 0x2a24477413d8722 0x75e0eb856f0b32 0x4e409a80550299) (w 0xec6436861a826b 0x14e41e4817d0355 0x94409e856f0a32 0x7043fe805c82fb)) (q (w 0x59a02ec19d085e 0x10dc49b41678ade 0x261c0b38ac50616 0x13f6128813d0ade) (w 0x142c189886107ad 0x9c2b7856b0616 0x5f627e817c8be3 0xbfc17b82f30649))))) (q (q (q (q (w 0x3d409e844102fa 0xf5a0bec25504a2 0x2bbc0f283258a8a 0x13f62b782f705e6) (w 0xc2a192c3250a1d 0x5f42e184fd02ce 0x94409e856f01ea 0x9f407d416784aa)) (q (w 0x11040b380df0932 0x15b40f7895c82fb 0x1fec15d84eb0a32 0x543d18599046e) (w 0x37c09e80270ade 0x1e1a13ec0fb0882 0xbfc1798a6f1412 0x15bc07d827d0f2e))) (q (q (w 0x1740be8167004e 0x11042b7816701be 0x10bc0e088e480bb 0x231c486810282cf) (w 0x1b446341038cae 0x34c01387b1029a 0x3ec0818255027a 0x15bc18b84850346)) (q (w 0x110402e829301be 0x40e505856c80bb 0x15bc41381d30ca5 0x12140dd8a1305a6) (w 0x17428a83c908fa 0x5143d8405d8ade 0x1743f887c0828b 0x5f42fe898a82fb)))) (q (q (q (w 0x11f424281bb1426 0x9c2b785150792 0x1fcc26887c082fb 0x6a413d817903aa) (w 0x12140d080fb05ee 0x5f41e4839704ae 0x17c20bcc56f00ba 0x13644fb82811696)) (q (w 0x15b40c4856f09ae 0xa1a13ec0270a3e 0x11fc2428547079e 0x11e42a942938ade) (w 0xc9423e42bb878a 0xa4c140827b0576 0x1212149c50f0ade 0x16e40d08287079e))) (q (q (w 0xa4c29c827d01f6 0x143c0be813d0ade 0x2b4046427d82f2 0x178448d89d906a2) (w 0x15f40e381c113fe 0x23623f8b5101f6 0x2340c4833d13ed 0x2d44492830b0a3e)) (q (w 0x44005813d0ade 0x5f402e827d125e 0x1352046c1790a1e 0x77c32942879212) (w 0x17c2149c189033a 0xa1c14980fb129e 0x4f4013851f011a 0x2fc0088b510a1e)))))) (q (q (q (q (q (w 0x1740bc827d125e 0x73c329408d82fa 0x17404687c0817f 0x1f8441582fc80bb) (w 0x7bc57381f105c2 0x1294182833501f2 0x186a046c56f0312 0x26745ae4179933a)) (q (w 0x2b140e0817982f2 0x110402e80df011a 0x6c2046c03b0a8e 0x15bc562817d839e) (w 0x9f628e87c08363 0xd4425c408d811a 0x28ba143c56f06ba 0x11040bc856f0c3e))) (q (q (w 0xa4e53281de82f3 0x95416680d30289 0x154c1df85150526 0x173c143895902f2) (w 0x9c2b781891402 0x9f422080df027a 0x2b140e987c0828b 0x16f4172828c82f3)) (q (w 0x1f841a78a2f002a 0x9f406f814502f2 0x236220856f011a 0x37c0a2c3b112b1) (w 0x23429c8a950a3a 0x28f2046c441027a 0x236c0e98179854e 0x94445387e102f6)))) (q (q (q (w 0x1f042b7826707de 0x2345a3805d027a 0x209c09c408d84fa 0x15bc10287e084fb) (w 0xa8c1538538840b 0x2562146cb47114e 0x37c007830f0c36 0x3e42668ac50882)) (q (w 0xa4e046856f067a 0xaee34d815d0c89 0xbf61cb82550a29 0xbf415d82930289) (w 0x4f43f081df051a 0xcf407c84cd158a 0x23422080df0ade 0x209c2c687c0828b))) (q (q (w 0x231a146c1450ade 0x37c1df83c9008a 0x4f400a830b0882 0xcf407c84cd158a) (w 0x1160a2856f011a 0x154c1eb81bd0f3d 0x3d402285190b7a 0x44185849f051a)) (q (w 0x37c0a28009002a 0x2b1402e813d0882 0x15bc19e80f9099a 0x10dc3e04045811a) (w 0x3e42668ac5008a 0x1162b7808d067a 0x17606980b91689 0x15bc18589b315a9))))) (q (q (q (q (w 0x37c0778a3a811b 0x123c38140ef8882 0xac44c48ac4828b 0x114171886d01be) (w 0x110457489770882 0x66430d8ae8851b 0x3e42688ac501de 0xa3435e84410ade)) (q (w 0x1144078045004e 0x1140138a9081df 0xa4e2748044851b 0x3bc220843701bd) (w 0xec45ae42bb8ade 0xe1419b85fe85ff 0xaec43682fe861f 0x21ca192c28d0882))) (q (q (w 0xa4c28583250f06 0x15b2149c0ef0796 0xc542ff432586aa 0xbcc19ec2670f2e) (w 0x1140778515027a 0xa3443682bc86bb 0xf5c077889501da 0x1a5459b42bd86ba)) (q (w 0x110415e80f50d36 0xf5c077889505fa 0x37c07a42bd86ba 0xf5c15e80090b32) (w 0x11040db856d06ba 0x62417e8045004e 0xaf60778293112a 0x9620ebc01503ad)))) (q (q (q (w 0x9c170835d8c1a 0x4f402e82bd0a2a 0xaf607782930576 0x4f402e835d01dd) (w 0x8b4187435d804e 0x11042b6835d045e 0xf3c022813d004e 0xaec07a8025001e)) (q (w 0x70407782fd112a 0x961498515057a 0xaee077856f086d 0xbcc077813d0679) (w 0x145401380450ada 0x96149802507ae 0x75e0998af303ad 0xb3443680df0c11))) (q (q (w 0x9c077889504b2 0x37c02e83bf0a2a 0x1104146813d0576 0x17f407d4025804a) (w 0x1740818ac480bb 0x9c02280ef004a 0x8dc10d874c804b 0xbe4220856f12ba)) (q (w 0x24f2022c025141e 0x18c1a18a190612 0xb542b781ed153e 0x17417082fe80bb) (w 0x110402280df057e 0x941288255141e 0x100449e4045804e 0xd0c18283090b02))))))))) (q (q (q (q (q (q (q (q (w 0x118454f81d700c6 0x15bc4ae85e303da 0x94412a8a0f05f2 0xb5401380250a12) (w 0x24f450c405d808a 0x16f41f981cb06a2 0x3be2b782b90aa2 0x140425e805513e1)) (q (w 0x40e11484cd03e6 0x1341e383c5006d 0xc144868581011e 0xb54031834302fe) (w 0x40c2d4844101be 0x15bc23081ad01de 0x94412a8a0f05f2 0x110406f804505aa))) (q (q (w 0x9c012850900ba 0x2b640128a0f03a6 0x14e2022c025141e 0x1143e0404d8752) (w 0x17601385fc808b 0x1160228025141e 0x23e110856f0335 0x15bc10184b10ad9)) (q (w 0x1141108025004e 0x40e0748b3281df 0x60c220810b0232 0x6dc0dc82f9011e) (w 0x88453b802501de 0x26a43e040ef808a 0x4f607780450442 0x9820cdc77516ed)))) (q (q (q (w 0xb643e041ad87e6 0xe5c06383d7017a 0xc1c18e80ef0306 0xbe41a0808d011e) (w 0x29dc0128461027a 0x1f02063c0450442 0x31c1d4851304aa 0xe5c09e8341011a)) (q (w 0x9417c808f0306 0x3bc022822114ee 0x6b444585fe811b 0xbe4013851f0c0e) (w 0x1d32012c045004a 0x42a046c441011a 0x23422080c781be 0x3be15887b4811b))) (q (q (w 0x1142208a1501bd 0x944368045811a 0x25b2012c08d0332 0x4f64b4808d8aae) (w 0x944ac8025008a 0x11044ac40258882 0x11601280271102 0x37c0b08a6b0c81)) (q (w 0x11042b5815d0cc2 0xb8a0d6c045004e 0x6b601281ad04da 0x6b4022815d1571) (w 0x1144838024808b 0x32607480c8808b 0x25ac0cb89731029 0xb440ec80c6835b))))) (q (q (q (q (w 0x92c02284410f82 0x9c01288810f82 0x11609a8146804b 0x1302063c02700b5) (w 0x9e209ac4b915ce 0x39436741cb943e 0x80e06e87de83af 0x11c2f5423786d6)) (q (w 0xe8444d86a6808f 0x24043e48941074e 0x16c28f81e5087a 0x1eac1328a0e84ab) (w 0x1fdc1de4261880a 0x1b7c18880dd08da 0x1bac36a845d004e 0x121c14e82af101e))) (q (q (w 0xe2412a84971652 0x91402d84d104c2 0x1fe43f18261911a 0x79441a84d110ae) (w 0x954182805b0a3e 0x912146c05b012a 0xa4e207852d056e 0x79452282610ff1)) (q (w 0x25414684d10a3e 0x134c590426180b6 0xc441dd85d70f02 0x117451b86eb01ba) (w 0xf741fe86df0cca 0x2ca414986d504c2 0xa3452288bf09a2 0x16c28f81e5012a)))) (q (q (q (w 0x154a12ac255060e 0xe9c1a9426190ae 0x95612a87c0851b 0x1f0428f84610845) (w 0x2c3c14942bb80b6 0x2b92149c305080e 0x95401286df0576 0x24044a042bb80b6)) (q (w 0xe9c207840d057b 0x1f0428f86dd0a5a 0xdac37442bf80b6 0x1bac20b8203059b) (w 0x10843718411146e 0x147c21180250dbe 0x1b5402d82550f82 0x2a2c2c94203857e))) (q (q (w 0xafc101844b0862 0x80e02d82550f82 0x104451b82370dd5 0x9436f84210daa) (w 0x8de02d82550846 0x1b8c11b840f0579 0xa3c1d3844b0dd2 0x2c3c1018245111a)) (q (w 0x9543e0851f0dba 0x24ca101c2bb00b6 0x8de101855f0566 0x8dc25b80e31265) (w 0x2c3c14983310822 0x157c39a80251202 0x147c0f282550406 0x147c1d3894100b6)))))) (q (q (q (q (q (w 0xab4499423780b6 0x13442c08ac70526 0x1f8c4468095082e 0x80c2af8735046e) (w 0x147c211846103ca 0xad436a423780b6 0x159c33885f302a2 0x80c2af82370862)) (q (w 0x16c12a851f03ca 0x118430281348407 0x80e10187c0846f 0x95629187ad0075) (w 0x2a443e0428f826a 0x175a101c05b0406 0xc440eb4293870e 0x2ce20ebc3b9076e))) (q (q (w 0xdec08642bb8406 0x92c02d410d9526 0x29fa15fc2d1057b 0xb86454846f10aa) (w 0x10c42bd887910a5 0x1094215836c85ff 0xc3e020837f027e 0x1e2218ec2a914f5)) (q (w 0x21c3dd43318912 0x2dec30e433d842a 0xd0600780150032 0x2baa110c2210739) (w 0x25d429684a3095e 0x128a1a8c5930442 0x2245018337012a 0x1a1c05580ad063e)))) (q (q (q (w 0x1c041a881890436 0x227c021846f0ab6 0x17cc37987c911da 0x10c40aa8a6b0b26) (w 0x128a1a8c42d0852 0x280c19b85690a8e 0x2ac056831f0112 0x10c23786870bd6)) (q (w 0x10a421887c911da 0x86c0c4818d085a 0x24181869086a7 0x14b42518337063e) (w 0xd4c021822115c6 0x23b423787c914c2 0x10b4218866d0852 0x88453585928443))) (q (q (w 0x2b8a110c43106a2 0x241c528830382a6 0x228c1f087dd142a 0xb7a110c4310442) (w 0x8e418182df8556 0x1f22181c3e11146 0x62c158889f008e 0x11e21684290862)) (q (w 0x8e418182df14a1 0x8f211cc3e11146 0x25c211ec31101ca 0x1eec31c42df804e) (w 0xcc433d43038c52 0xc0c0a986770cea 0xc7e04383e10332 0xcc61b781530ced))))) (q (q (q (q (w 0x18ec31f84890479 0x66419886290c72 0x23cc18f423d87c2 0xad416f80a3047a) (w 0x11c11c82e30516 0x228c1a083e10042 0x16a110c2210862 0x16a11cc1ef012a)) (q (w 0x10c42f9423d8cca 0x46c135811485bf 0x280c0f484bc863f 0x15bc0298b3b00ea) (w 0xb42029c42d0862 0x24a03ac2d50186 0x2b8c00580110436 0x1ab2049c31f16a6))) (q (q (w 0x1a4a03ac25b00ea 0xa6c13287d905a6 0x6f4049802b00ea 0x24e289805a80eb) (w 0x9b401580fd0182 0x110418f829b04ca 0x17c59d40c18896 0x3040aa8975153e)) (q (w 0x14c05681bd00ea 0x10a421884410ade 0x14e16f844b089a 0x4c5a9829b01f9) (w 0x7b442c80090022 0x14c05380ab037a 0x10b421484310882 0x24a029c44b089a)))) (q (q (q (w 0x9bc3fd80cd0732 0x1104029811d0bd6 0x14e22584290862 0x14e029843107c1) (w 0x1f2202fc6f30f91 0x17c0aa84310cda 0x14c21883e10086 0x15a43f9853280a7)) (q (w 0x17e172863303de 0x63a03ac1210245 0xd04060c90d1206 0x30c0238ac48187) (w 0x11e2188053120e 0xb8c11082b500bd 0x241c023890d0ece 0x8e4436404780a6))) (q (q (w 0x14e0cc818d05ca 0x19a202fc85f10d9 0x140c2af86d502a2 0x994218804700b6) (w 0x30e22082e304da 0x11c06186b70ce1 0x17c25b40c38862 0x11c02980c30332)) (q (w 0x14e02d84410896 0x223202fc4970f91 0x14c2c940c38a3e 0x16a023c431008e) (w 0x160c1da40538a0a 0x1ce447f873e819b 0x1dc04381648243 0x55437941238ade))))))) (q (q (q (q (q (q (w 0x63e476842482cb 0xf840c781650cd9 0x2bac0af85a682cb 0x133c0238525031e) (w 0x15ac2b685930892 0x48a110c05b008e 0x48e25b8ae703de 0x88211cc0470f99)) (q (w 0x8e425b893b05ca 0x88422080471102 0x27fc0ce863c8443 0x30a11cc56f08c2) (w 0x88402d42df90ae 0x6640ad86f68443 0x82095c12b0d96 0x1b0c043862d1586))) (q (q (w 0x664436433180ee 0xcc4091856c866f 0x5642b5851f066e 0x36c095815b029e) (w 0x220422086df0ade 0xcda091c04700b6 0x4ae02388811522 0xaec36a82970245)) (q (w 0x110436f804715d6 0x17f2091c05b0256 0x133c16f4297808e 0x1af216fc0470c0e) (w 0xd245944331808e 0x21741f486150fa6 0x110436f8b0d0daa 0x13242fc849c8683)))) (q (q (q (w 0x208c41983408693 0x12dc1388b5105be 0x4ac0238881052e 0x110436f8123109a) (w 0x6ec235845a8257 0x246411c8a950afa 0xcc41a4812b08c2 0x2d4414b84b705be)) (q (w 0x9c4023856f1102 0x2b12091c4410246 0xb9417181bd055a 0x48c02d412b8ce6) (w 0x192c0ad86d88247 0x9b419b41238246 0x48c171812b0ad6 0x5a091c221008e))) (q (q (w 0x7c403981150082 0x51c0a68011017a 0x20dc18480d1008a 0x1bc0c740418a6a) (w 0x48c023814d13aa 0x28d449740bd8442 0x32c4cf844108c2 0x1494110812313aa)) (q (w 0x1302095c0470ad6 0x5241e1807300ae 0x11743ce405784fa 0x224c02b848906de) (w 0x169c26484cf0622 0x32c09582bb1652 0x130c36f856f13aa 0x1042208297096e))))) (q (q (q (q (w 0x884091856d0ad6 0x11240c74057808e 0x15c0918047099e 0x15b42b580410a4a) (w 0x1061108123008e 0x15e361815f0c51 0x2f2095c3710ded 0x33c2b5874f0a62)) (q (w 0x48c023818d160e 0x80c02040bd8442 0x30c1224041817a 0x48e5858ade817b) (w 0x11c24080bd00b5 0x11c2a4856a817b 0x147c0f2856683e3 0x2f605e81f100b6))) (q (q (w 0x3320c7c18f0cb5 0x1052066c41b083a 0x19da0f8c077010e 0x5942c9422182aa) (w 0x25f424d877282cb 0x10943264239861a 0xd8c40983670d3a 0x1b0c07285c906ca)) (q (w 0x2c00e899f1196 0x1bec37b84410dea 0x1bcc18583210d12 0x9142288164848b) (w 0x133c0f8830b0472 0x48c29285170ada 0x1bcc020856b0a4e 0x1c0c220804700b6)))) (q (q (q (w 0xfac19b41f1817a 0x15ac2938123017a 0x48e023804100b6 0x63e38d818f0c75) (w 0x118c0eb80cd1595 0x13bc1b3845b07ba 0x168c2ce87cf0c02 0xb040fc84870b3e)) (q (w 0x57c0ad818f0426 0x1104051856f010e 0x7240ec80210962 0x48c0f884c9099e) (w 0x15b4261856b0a4a 0x11c02080bd00b6 0x9443138882817b 0x11042588165017a))) (q (q (w 0x10402d856b0a4a 0x11c2b684cf0246 0xb442848258817b 0x15ac02080bd019b) (w 0x53a020c05b008e 0xa5c02040478fae 0xb5412586328083 0xfd41ea40bd85a6)) (q (w 0x2492091c0250722 0x9418989b5086a 0x2a5a0b2c4e308c2 0x942b8418f8866) (w 0x25ea0f8c4df03af 0x21cc575423989c6 0x1044aa42458d86 0x96637b84430497)))))) (q (q (q (q (q (w 0xb5c120897d0395 0x1b0c072811f083a 0x5ca0e5c6f50542 0x6042bb85910002) (w 0x7ec12e81b303c2 0x1ef42d0827904ee 0x72c0a785890b16 0x1bec28280770392)) (q (w 0x1bd4072855f0d12 0x1bf415086c3032e 0x6016802f0472 0x9dc0a7825d0251) (w 0x167c2d187bd0b06 0x4a60cb81fd041a 0xa8436180e50002 0x141403b8aeb0abe))) (q (q (w 0x1bd437b801d0de2 0xb401782390dfa 0x107c17d40018042 0x9644e780008367) (w 0x401289ce8003 0x4a43c5814e8397 0x16c4575855f0b06 0x65c41180d904ee)) (q (w 0x91432686f70de2 0x141403b81cb0042 0xfe446786fd003a 0x4012802b07b2) (w 0x76016802f0472 0x42c3ba86bd12a9 0xac1ec86f70de6 0x9c017801d004a)))) (q (q (q (w 0x1e5c16c40018002 0x132447b84c4803b 0x9402d402b89ba 0x3ec041899c805b) (w 0xbe28f850310d2 0x101c3f188570821 0x71c55a40838a3e 0x72e1b7833c8253)) (q (w 0x18b437f86fd0d86 0x96633786fe848b 0xa5e47c89b50615 0x220a160c15b0cbd) (w 0x94444a8a87018a 0x1a2c0aa861c85a7 0xb7e020848285b3 0x19b416f85570bc9))) (q (q (w 0xb6c31185930232 0x27da16dc2db0be6 0x12a20e2c47f038a 0x8d217dc335038e) (w 0xeba11aca13141e 0x139c21c4321969e 0x91e1238a868663 0x1b3432b85750e91)) (q (w 0x139451789a8866b 0x13cc16a434183b2 0x6fe0df82e685ab 0x215a167c4f3059d) (w 0xeea1a4c455112e 0x9da1a8c31107c6 0xfa414f4353852a 0xd761548284853f))))) (q (q (q (q (w 0x2af21b6c4e312f1 0x15b455e4371899e 0x9c328885506e2 0x19443bb8ac086e3) (w 0xdc61f883f706e2 0x114c4d883910641 0x19441a280270882 0x1fe2190c05b06e2)) (q (w 0x164a02fca9100be 0x2af41b884410af6 0x122403d8216868b 0x273c32c8647032e) (w 0x6643248441117e 0x197c190865b068a 0x11543e48abc842f 0xdc4220865116e2))) (q (q (w 0xc8410b86208643 0x2a442408616842f 0x15c406381990ada 0x2af410b83450882) (w 0x8e402d42178daa 0xc86407805a8473 0x28e21b8c4470775 0xbd404d4385917a)) (q (w 0x104221409b85f2 0x74c1b44387939e 0x79c43643698332 0x6340cc82e305ca) (w 0x227c19783aa83cf 0x5407e8b170f92 0x10c4494813315e6 0x66405e87cd0c66)))) (q (q (q (w 0x4ec0208369031a 0x5843a4413383ce 0x1e142e9413b8c7e 0x5841f186290a82) (w 0x39403c8046873b 0xe7436686370ba6 0x15a412085170276 0xad40f7811f05a2)) (q (w 0x2f448686330516 0x63405182e305ca 0x664010813306d2 0xba023c1e7070e) (w 0x2544de880f0962 0x16c017c82f008e 0x18dc19e8744812b 0x8ec35987430d9a))) (q (q (w 0x994281805a8267 0x664171886d04da 0x122419a4095812a 0x1d244a587430e8a) (w 0x79e204805a8277 0x25219ac041117d 0x16a023c0470956 0xe2422e80958a2a)) (q (w 0xda60208570867b 0x12921c3c461145d 0x122c02d439d88c2 0xe9e45b88c68743) (w 0x6ba013c0270c0d 0x224411a43a98396 0x155c2f9423587b6 0x164c37982df0bca)))))))) (q (q (q (q (q (q (w 0xb6a1d5c11907c2 0x8020aac3ab02aa 0x20ac3c380f909ee 0x61c183830903b6) (w 0x15fc134824d0cca 0x244c0ce84610ade 0x8120cec02506da 0xcec2e741cf839e)) (q (w 0x1f020edc4610ade 0x125425b42018082 0x118401283a3157e 0x20c06f82b8840b) (w 0x15a40f784d912ba 0xbe42b78a0f0ad6 0x960208025005e 0xbe4147818901e1))) (q (q (w 0x8dc2c0852111da 0xdec1bf80410ade 0x23b40318b00805f 0xdd417a834300b2) (w 0xabc2978a7a8107 0x6b4213896a846f 0x18e40af86fc85b7 0xc7416d80a28677)) (q (w 0x12440438521090e 0x1334010848d09fe 0x11042b78ac5043a 0x245411b83670082) (w 0x16a10ec44f138e 0x13ec2a682378a42 0x87622789c7043a 0x15bc10484f90bc1)))) (q (q (q (w 0x2a7c03189f086db 0xadc25b81ed0292 0x183c2a98a5d02aa 0x1104020856f10b6) (w 0x18e10e844f089a 0x7042b78a9f047d 0x276c19683830696 0x18e031821d06da)) (q (w 0x121211fc50911a9 0x267c11f85150502 0x1e9c18d804901ce 0xcb422784410ade) (w 0xa0c28485e08093 0x15bc29b80491186 0xaa418e821d0082 0x734196838306aa))) (q (q (w 0x9bc3408afe8093 0x1e4211fc18b04d2 0x124141c86f09ea 0xc74154832d047e) (w 0x874227856f039a 0x7362b782828093 0x2684010808705b5 0x47408d80cb01fa)) (q (w 0x15bc2528155038e 0x18c2ef83670082 0x154c0e684870656 0x110402480a3089e) (w 0xd5448d423f843a 0x154c0e683830696 0x113c11f832b043a 0x45c4f3811c8507))))) (q (q (q (q (w 0x21ec141853704de 0x10453d832b047e 0x199211fc21d089e 0x9be220854708c2) (w 0x16c137846108d5 0x8fc220821d0ade 0xa0e0af830284df 0x840438211048a)) (q (w 0x6c622080a30362 0x1040d887c310dd 0xabc15b826f06ce 0x18c2ef8049047e) (w 0x1f0c4764049843a 0x1240208a7b0a42 0x20c017406380b6 0x297403182b502aa))) (q (q (w 0x113c226804900b6 0x16041c3804a8093 0x240328521111a 0x27c404c80590616) (w 0xdec1ba802f05ea 0x113c020856f06fe 0x1d9c15c402f8092 0x5240ea81388097)) (q (w 0x165a031c0b703e6 0x295c03181e900d2 0x1334025819902aa 0x11342b789c709f6) (w 0x12dc2a6802f0092 0x12e2278441111a 0x12c332886f0739 0x7942a6888d065a)))) (q (q (q (w 0x332025c44f0882 0x1a6100806383a6 0x2934039801101a5 0x554039c8f506ae) (w 0x148403484b710be 0x113c22684410096 0xbe02d802f0092 0x284062803702fd)) (q (w 0x11dc23a8067013a 0x1444289814d028e 0x160402d844d02aa 0x9ac13282ad06fe) (w 0x124220829d0122 0xbc136854d065a 0x5340aa4037889e 0xab4226838306ae))) (q (q (w 0x9b42a6832d04d6 0x12e01b844f005e 0x12c1b98a4d02a9 0x634156826b006e) (w 0x732017c44d005e 0x113c2a98551046e 0xbc1714037805e 0x1c403683828097)) (q (w 0x113422084b711ea 0x148c01b832b0092 0x113c01785510a42 0x1a602d804b02aa) (w 0x14842b7879111d9 0x113c017855100b6 0xdc03481891022 0x1a40c480730082)))))) (q (q (q (q (w 0x148c290804b02aa 0x124017855100b6 0x1882017c44f089a 0x1d8a01bc15f02b6) (w 0xa22024c4610716 0x12e58a81151096 0x25ca034c041035d 0x257c2e4807381ca)) (q (w 0x1244b540838622 0x20c024c37900b6 0x1104051806900f6 0xd8a048c04106ce) (w 0x210c0ed40998b92 0x276020805b12d6 0x274230826713e1 0x264186805b12d6))) (q (q (w 0x1a403d80830402 0xd9c22080a3005e 0x28c03980910082 0x2ca039c0410882) (w 0x18641de805102a6 0x17342e3858f0f9e 0x21bc188895f0736 0x1ec05183670092)) (q (w 0x1d042aa8aed0e1a 0x840e587388093 0x6c2028c7ef1236 0x7bc0c681891086) (w 0x1cec02888631022 0xd9c02083390092 0x1b2c02d80a3058a 0x804220806900e6)))) (q (q (w 0x47c05e812a8093 0xd842e6858f0c32 0x1ec039805b0092 0x1a4220820106ce) (w 0x16fc3ea88768093 0x12c07580e702fe 0x11341bc886f01a2 0x1040178a6f089e)) (w 0xb4c128819902aa 0x12e02484410402 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094480272164970560),(3,15089733908562725388294),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,73449401720558669591036038),(15,465561775529117575924051373723523234676770),(16,1425454),(18,42041886290877463537151839017664676008),(19,1139547611231781079),(21,139104396001501),(22,1827031),(23,136904298979537),(27,10201727041),(29,1121530463943147702),(31,7969898747490334834823),(32,16980386015),(34,990894183140196498),(35,139102583791803),(36,1013432525732102288),(37,73451135885664776099143824),(38,1135043461982658740),(39,6774572422831445352316657853841474),(41,115),(43,105565331259446),(45,242),(46,139104530129069),(47,76473745663675720802173122),(48,8965991420967171367046),(49,1103515514335355053),(58,12483526683),(70,138548666441819),(71,1004398935513636999),(73,16376283314),(74,15168323762),(77,13087760559),(81,1753174),(84,12550856883),(87,8892344075502973329561),(91,120956816351372),(95,8966158073944056635530),(96,878308042290176145),(97,1139547611231617193),(99,1810647),(100,64987511238522682488291475),(106,995394484165582994),(111,123160269013145),(113,1121529913448865973),(119,132504104542361),(120,9298240001319963861164),(124,130857723248844),(125,98968060395688),(129,7932928700348475007112),(133,15033958552),(134,9187491980682326155409),(136,4564057202517696902927929792733329),(140,15033958556),(144,108208011476459914353393751),(145,1094492921246458006),(148,128102769434758),(149,12886081626),(150,188022327369750),(153,594280740356571468950361866327),(154,1071980969685581992),(155,299615645646426766220475121711),(157,5030631862445970836595770831593519),(158,16912679009),(159,8892253978219175354504),(162,136354475802744),(170,1573020),(178,1094501717474091146),(179,1040455770481967273),(184,80273610948643),(185,1342104577746755594),(186,102816082632846),(188,75262532177551932897190023),(189,873792345753075846),(190,71939572589096243238903976),(191,124804368777350),(192,14315123789751604543522),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(199,139104530112669),(202,11437526317883373985814),(204,1581239),(205,64987289949653041279033480),(206,41210997071815961417122646258326298758),(213,71939609680754869359984774),(214,1135033562148757543),(215,16912613392),(217,27506272499038045014769678),(223,106115221495945),(226,74962256325246109491863718),(229,4169428079252425007121),(231,9298240001319963582637),(232,102815948316811),(235,16309403863),(237,623996742166846376299961303212),(239,837765199746654346),(242,16376553667),(243,15571148966),(248,133606837903575),(256,15101321402),(257,2039994),(258,8966203115441646985403),(260,1085492319867273425),(262,31131869222130632009891854),(263,13577348635934796931113),(264,1080969473349263407),(267,123709487775768),(271,132505111445677),(272,131951865233473),(274,3800470679780097130543),(282,75264598474125007254061224),(283,16712114389),(284,15503769766),(285,131956428898385),(286,134155586945236),(289,846853145309220564801958363154),(290,594280739175979831736450678831),(291,8966135550998654394514),(293,1013432524590506048),(295,139104597319885),(298,136905506963637),(299,837769598330101906),(300,131954281414768),(301,98967926169768),(303,2312442301262406305528384630046738),(304,9187523507529656582328),(318,1071980968611635346),(319,102264782725178),(321,4665404862538723675847114367557646),(323,124259780894861),(326,9187559539076595622088),(327,9187573054273859698856),(329,12655011432248984223814),(331,1094501717608333506),(332,1094475326912929942),(335,12618117929805699014681),(336,1094477526070321287),(337,73449143448125039587704966),(339,1121499123834757255),(349,1523832),(350,12550840499),(351,12550840490),(352,136349643374657),(353,5030639292805109064914716025225368),(358,1080966171660525626),(359,869297544366342297),(361,1094498968627798199),(362,106115422699673),(364,864776900161126534),(367,1139534413803233425),(368,8302034750497094869137),(381,136355549880457),(382,1094498968694907027),(383,76473598008653388621299869),(385,4665404862538723675837768451358734),(391,4888650041947987895932083613409425),(396,1094477526070386822),(397,117661167575174),(399,972877035583225992),(400,16980582626),(402,139102986576077),(404,1094506113641406611),(405,136903225057464),(408,1040455772025577647),(409,299615645461810701747874029590),(410,16980435169),(411,136352395329688),(413,126456723275878),(414,11946188883),(415,923349533773119624),(416,1135039062660833455),(417,13691871370),(418,1013428126544494616),(419,1616854395612930118),(420,9187491980684071288977),(423,130857051988138),(424,12618117938603604238358),(425,11437526291493953937430),(430,1121496924475826326),(436,16980492513),(440,12618009843415380443158),(443,121510397894811),(446,869296444452053127),(448,132506319167658),(450,75262753524965619140796440),(455,23757471843),(457,999917329071677587),(460,117661972979858),(463,133606166454447),(464,129757876035778),(465,1094498968627798197),(467,1085490668452118680),(468,76167639806978254937972783),(470,183623811121199),(472,1116992775226851425),(488,102816686727334),(489,67103352950441143818174599),(495,13208413754460270772294),(496,12886179984),(501,12953395353),(502,1085490118696272040),(503,1135039063466205371),(513,9187573055923462873301),(514,1139547611231699154),(520,75264635291046463315312792),(521,74961702850856957110714520),(524,15033663632),(529,134156727894237),(531,3837386685927330725902),(535,1044962122311000233),(541,999917328266371207),(542,1974494),(548,1597626),(559,100616656593031),(562,80273610948675),(563,1139543211977195721),(564,71939646596776408078729384),(568,31435871654537908059422734),(585,8892371099301707153583),(595,74962293218737005958660296),(603,1094492369276207272),(605,102816149790862),(611,1094477526137757831),(617,13208332681419566800943),(624,15235530923),(643,12550856874),(653,8523395679932774531207),(654,124259780747439),(661,102816619511962),(669,15033663640),(677,131957033476281),(679,123157516656694),(684,1116998272919207993),(689,7627097172625338603273428251639856),(697,76473745668175471400386712),(698,4464580488031405129753),(699,2312442300355490579888528234397714),(700,14942159955973048975366),(701,1139534415682797725),(705,3514655),(706,3547439),(707,1121529912039489715),(711,3547423),(712,3186987),(713,12886179992),(714,12550815919),(717,3318099),(718,3383599),(722,34155991687194967395319822),(723,12483428368),(725,1292563332980850710),(726,2548015),(729,3547447),(730,1035908187906162790),(733,999917878962176135),(735,1022419930287661190),(736,122060287795286),(738,9335151509363584729282),(740,12359728404784943906830),(741,11437787536557365993494),(744,133603213631627),(746,9150670557827942711496),(748,3514711),(750,13691871379),(752,130857723248849),(755,121510599205058),(756,1080944184179867760),(757,65289816507438526236926088),(759,1139544311555645621),(765,102816082608270),(770,9187550532427432263849),(773,73450729886136376067539078),(775,1121523865061171353),(776,1089973926376145066),(777,11142297321521979711530),(786,623996742166720263963106812087),(801,73450139590326567721721994),(817,27112915043),(831,8781668103664690380938),(833,819735405792378934),(837,864771402066083904),(839,8523350641186648252554),(844,80273610948698),(845,1008886590141939808),(847,133605831188693),(848,133605831123122),(849,1135006073687965820),(855,7121285480151480762521),(858,1121520016703463627),(868,8117526775161846710412),(872,1139534415682732189),(874,12483493912),(885,12483739702),(934,15033958544),(941,8264925050529462878257),(943,1504264404458881094),(945,1094502268303753416),(946,3383655),(947,16174817453),(949,9150621011627119288416),(950,3449209),(952,1008908577555570715),(953,133606233923782),(954,977399330331181209),(958,36573843430029008950460454),(960,3481959),(962,3088695),(967,1292558934397468686),(971,8965991420966902775942),(972,11437526296992653131814),(976,810745250981281889),(977,842272097640358027),(983,963850593868234838),(985,3481935),(988,3514703),(990,3449143),(992,2064570),(995,1134987379708313724),(996,1139534415615557826),(997,5111756551216299013700069774164103),(998,139102986444973),(999,3449175),(1005,3247018815225808371782),(1006,12953444525),(1008,124259780608138),(1009,1139547611231617208),(1014,122060220686486),(1017,133606502359210),(1024,121508115734677),(1025,102266662387880),(1026,1121520017039089872),(1028,8264983604474263158880),(1029,3481969),(1030,1121529911972421813),(1034,1035927975893524519),(1035,12550750259),(1036,93698650647388621143105574),(1037,65289669010057027776749704),(1038,102816753819802),(1042,13208332681418425950255),(1043,130857051578507),(1052,67103316034431699526033555),(1057,133606166577325),(1058,72846562326919316359364784),(1059,557140120736047996190571241612),(1060,1121529913046376658),(1063,3449191),(1066,1013429227600052418),(1067,1121520016837673154),(1071,136903694753961),(1073,1135039063399211201),(1077,779209057533853835),(1078,1116998822675251352),(1080,1042418959786412277015595376678),(1081,1094477526070509718),(1082,123709958062285),(1084,123709958095049),(1086,11437373169657520111641),(1088,139104530170037),(1089,133603213631642),(1090,8117544775266705023116),(1094,136905573990569),(1095,999917328870744214),(1097,16107651184),(1098,1094498968359362743),(1099,1013431976714674321),(1100,869296444452053046),(1101,134156727935186),(1103,1013429226861772953),(1105,10470228112),(1107,1099011914909311159),(1108,1013431975707648145),(1109,9150679567226287751366),(1114,16175128798),(1116,12617982821816877670422),(1117,6789090952341408063623),(1118,136902151053457),(1119,1892574),(1122,16912924726),(1123,15033630864),(1133,623996742240588306150480822446),(1135,133606166577322),(1136,126456722931809),(1137,1013431425616593053),(1139,139104060448981),(1140,133605831155925),(1141,9298253519815964197066),(1142,1013426478418247825),(1149,119311374639250),(1153,106114214731921),(1154,8597155617034575487126),(1155,12953493657),(1157,16174817425),(1158,12953428113),(1159,138553498763388),(1163,9298276039463368556754),(1165,133606502359242),(1166,1139544311555875029),(1168,1121529913046163637),(1170,1071983720075436198),(1171,16980517084),(1175,8966135548799832473746),(1176,1661894790738673720),(1178,1116954837042126938),(1187,1071983720074961031),(1188,8523395679932774949014),(1189,8486511180284925698087),(1195,16913006656),(1196,16913268832),(1197,8781460923787441963176),(1199,1504258906229702670),(1201,16913399920),(1202,12885925952),(1205,16913317990),(1211,12886425697),(1214,1035945574924869696),(1218,121510397894802),(1219,1139541562776576173),(1221,9298276039463032750258),(1222,1013431975707648148),(1228,16912613473),(1229,1135030816055304348),(1231,1013432525933666450),(1243,614090803558139179633424572587),(1244,963886882651439303),(1245,56221839824645732097507474),(1246,139104933011687),(1250,13208337187767973240879),(1251,131955691233424),(1252,1914087023150120998),(1254,1013431976714764369),(1255,1818799),(1256,941344690761965702),(1261,16711688345),(1262,102816485163155),(1263,15503966383),(1264,896308694488260742),(1265,157233317101590),(1269,7969822201690302128264),(1273,1135033558256771143),(1275,74962256325246109491724454),(1276,12322934004627232448526),(1277,9298276032309361516649),(1279,8781713152855103619244),(1282,1085470326144606353),(1289,98967590600871),(1290,106114617516185),(1291,136902151102633),(1293,9150593986187239162008),(1294,106665178693807),(1297,6899911046515666509959),(1300,80273610948733),(1310,98967590625448),(1312,16711688373),(1313,1008905284121591904),(1317,117659959230487),(1319,12885696602),(1320,810742502202146832),(1321,183623408468015),(1323,133603213631661),(1324,138554573168781),(1326,1121529912375025817),(1332,126454038577217),(1333,12953444497),(1335,138555110088899),(1337,15975425339125202829350),(1341,1121530462734844057),(1342,596759038619043549362039308464),(1344,8302034751046850683025),(1345,8302034738949739716753),(1347,1094498968627724434),(1349,1121529912375124149),(1350,8302034751048058945681),(1352,139104933011676),(1353,9187491980683265982621),(1357,1121530462734917785),(1359,130855441146029),(1366,16913465464),(1368,10470006812),(1371,9664700432),(1373,166029410254886),(1374,16912678936),(1378,122607627501736),(1380,842272097908883612),(1382,7121217923957040218209),(1392,102816418201768),(1393,810742502202245148),(1395,130304208887976),(1396,15033909344),(1397,12886425664),(1404,134702188298408),(1409,6789217056979600720008),(1412,10201727066),(1417,138548935098393),(1420,7969822195093903450262),(1423,188030850195478),(1428,15436562534),(1432,102264380407942),(1435,864771402066083937),(1437,14832722058),(1438,133605830647955),(1443,1094498968694874259),(1444,122060287959235),(1448,133603750527158),(1452,999917878961627271),(1457,13087801369),(1460,15033958490),(1464,1013431976446206097),(1467,7969961800084342595720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c4321899f0c49 0x12c4e38883025e 0xbc220804102aa 0x16c02481990402) (w 0xdc0cc89568097 0x12e02480410096 0x5543f081d10f81 0x1784078886303d6)) (q (w 0x12c1bf80410ade 0x1a6090872680a3 0x1ccc3ac89f307bd 0x1a64b580690aae) (w 0x1dc10584bb0041 0x27cc4af84f1075a 0x13a039c73313f6 0x7c244834707ce))) (q (q (w 0x1cdc38586970622 0x1cc2ab87270e7e 0x1d943dc85d90c02 0x11844b580690bea) (w 0x16c3e089630a0a 0xbe4476839b08ba 0xbc025837f00a2 0x7e020844106ce)) (q (w 0xbe48b85291135 0x96c570805d0c21 0x16a025c0470332 0x1f455b404f8fe6) (w 0x12c2d34051844e 0x6340c480510c82 0x952025c22700fa 0x93402d405188c2)))) (q (q (q (w 0x1ce291805a80bb 0x16a03dc51100b5 0x118402d407d8a1e 0x2463cb805a8107) (w 0x16a04cc50d00b5 0xe4402d409d8a3e 0x2ce1ca805a8143 0x16a05ec39700b5)) (q (w 0x225402d40cd84a6 0x3c6439805a81a7 0x16a090c91700b5 0x247402d41b18806) (w 0x7463b9805a839b 0x16a0eac69f00b5 0x246c02d41e98d42 0x7ce455805a83df))) (q (q (w 0x16a10ec8e900b5 0x23ac02d403b8076 0x936490805a847f 0x16a128c98b00b5) (w 0x131c02d42538ec6 0x9be453805a84cf 0x16a154ca6f00b5 0x24bc02d42af901a)) (q (w 0xc7652b805a85b7 0x16a196c5ef00b5 0x1f8c02d43399522 0xd86543805a868f) (w 0x16a1b1c9bd00b5 0x210c02d436d91be 0xdd644d805a86e7 0x16a1bcc60b00b5))))) (q (q (q (q (w 0x2cf402d437b968e 0xe1e2e8805a86ff 0x16a030c06100b5 0x2d4402d438b90e2) (w 0xe562c3805a8723 0x16a1cbc4b700b5 0x79402d439b880a 0xe76545805a83cb)) (q (w 0x16a1d1c3a300b5 0x38c02d439f873e 0xeae441805a81c7 0x16a1d7c42300b5) (w 0xa8c02d42c38586 0xc6618c805a8547 0x16a194c32900b5 0x212402d42a18542))) (q (q (w 0x2fe05f805a876b 0x16a1dbc88100b5 0x30c02d425584aa 0xbf617e805a8187) (w 0x16a147c28f00b5 0x7c402d41d783ae 0x63e0c7805a83e3 0x16a0b2c16500b5)) (q (w 0xa5c02d4247848e 0x6000805a852f 0x16a00ec01d00b5 0xb4c02d41238246) (w 0x17e02f805a85a7 0x16a013c02700b5 0x297402d4235846a 0xa6614c805a8773)))) (q (q (q (w 0x16a0cec19d00b5 0x81402d41db83b6 0x96012805a840b 0x16a031c06300b5) (w 0x14402d402f805e 0x1154024845a80a3 0x16e06384548093 0x2dc09cc1390291)) (q (w 0xf0e2d5814e877f 0x18a21e2c3051435 0x243444c43c785be 0x11c37543c985c6) (w 0xf3e0a886668797 0x19240ae86cd0862 0x5a41e386cc87af 0xf2a0b4c6c702d6))) (q (q (w 0xf5c0b486c3018e 0x10c40b086cc82d3 0x1b0a0b5c1690cce 0x18a41e3c54f0792) (w 0x5a4333843102d6 0xb7c1e3416987ae 0xf3c324416b8d8e 0xbfc2b543c782d6)) (q (w 0x57436680411152 0x1b1c0b58649078e 0x43c4c6416b82d2 0x1241718041113e) (w 0x5640b086490d9a 0x18a40b486c700ae 0x54c333404982d6 0x1260b586290092)))))) (q (q (q (q (q (w 0x15e481890d0d5d 0x227a024c0491189 0x1154436856d099e 0x1b420a9c4310082) (w 0x11a20b4c041064a 0x20c1a0416b8682 0xae015856c85ff 0x3c00a8b370e21)) (q (w 0x66e00c819a864b 0xd06115806d0159 0xf1e15582b10025 0xf2634d81610035) (w 0xb8c0de826b0025 0x2ec04a426b85ca 0xf601e81128177 0x1a6a1e5c09b1439))) (q (q (w 0x58c37f43cf966e 0xf341de80a287af 0xe261c480d7061a 0x4c4022c0c70089) (w 0x1dd40358142879b 0x3f408383cd002a 0x1ae0cc800901ea 0x2407a810905c5)) (q (w 0x21ac1e341078332 0x2407a8107023a 0xb8a035c06b0332 0x2407a806b020a) (w 0x414022406b8332 0x3d4035813105c6 0x1160cc800901fa 0x1ae0768b490309)))) (q (q (q (w 0xd4a07ec233027d 0x288c1e8410581ba 0x2c7a083c18d053a 0x1c2a084c70701ca) (w 0xb4221413f8abe 0x6362ab870a830b 0x61402082338e46 0x4fc36d4353887a)) (q (w 0xbc41758824827f 0xf3640b8798878f 0x58c317810d0e1d 0x1bc4174815502be) (w 0xf6e1b1823287a3 0x1764084802d07a1 0xf6c38a83c70bea 0x206430943db8d56))) (q (q (w 0xf7c2fb85850b66 0x84c17882eb032e 0x13b21f3c3530e32 0x60424382631262) (w 0x1c4c0c8819303ce 0x6061a987190d1a 0x11a40da81b90155 0x25c243862f03ce)) (q (w 0x202c27784ed06ce 0xf340fd85af00ee 0xd4c38c821304e2 0x1c5402784c30106) (w 0x97a0c9c6ab07ce 0x1ef43008273041e 0x6040c9859f0b3a 0x13c0b984c30b22))))) (q (q (q (q (w 0x1a3438981c903c6 0x84c16280050006 0x1c5414883530e32 0x2c62001c6ab07ce) (w 0x79c234864f036e 0x150424383dd0202 0x90403d85170a7e 0x9c413b827301ae)) (q (w 0x163de876d0106 0x111c28b85c50e1d 0x14fc2a184c30e46 0x121c276856309e2) (w 0x140c881e7124a 0x167c2ce876d0c02 0x20c1a9871905d2 0x9d4080864e82e7))) (q (q (w 0x1ec1c482410236 0x150c28b83dd06ea 0x1db43de87cf0a7e 0x2ac317407b8106) (w 0x180c2788367012e 0x121c17d81c100f6 0x8e40f389f7038a 0x7dc0fc819100ee)) (q (w 0x1c64109800302e6 0x1c54041829106a6 0xe355871f07ce 0x71424382fb00f5) (w 0x140c8823903ce 0x84c00182dd0b6e 0x20c14883530e32 0x1aac38f83e70e2a)))) (q (q (q (w 0xe02986f107b6 0xf1c2fa87b914a5 0xbb417584e30e2a 0xe00186ab000b) (w 0xe00180470465 0x1aac001800503ad 0xb44e78003827e 0x142ec8108800b)) (q (w 0x171c3e7810880f7 0xbb42fd807706ca 0x644002813f0006 0xbc403d85f508e6) (w 0x22fa002c71505d6 0x284c4fb407b805a 0xd8c196898702ce 0x20c27382ff03b2))) (q (q (w 0x140018353027e 0x1c7c06b835c8007 0xf941f18b1f0c9e 0xdac2e387db0f9e) (w 0xbbc17682eb0ebe 0x1638380030d8a 0x1b6a04bc21d0479 0x31c19c41018abe)) (q (w 0x6642b783d08213 0x75c09fc0030d8a 0x5ce09f857082cf 0x63439183690885) (w 0x4fe0b98167027e 0xc36280f30631 0x1c54149812c82cf 0x1c1c38f82f105d6))))))) (q (q (q (q (q (q (w 0x35c0b382d30106 0xd4c38c80030d8a 0x11ec0eb412d827e 0xe1c232416781e2) (w 0x3c40d4816705fa 0x59e00186c5025a 0x1d7c1af89cd0e1d 0x17d43be87b907ba)) (q (w 0x59c38a83df0912 0xbb4175802d018e 0x64409f871f05e2 0x4b4142828b01e2) (w 0x1c6400186c50152 0x104270412d86a6 0xb4c00285070e1e 0x8cc1a98719025a))) (q (q (w 0x40400186c50152 0xb44e740038e16 0x4060838178800b 0x5a422b80af0705) (w 0x10c4020887905be 0x4fe27181aa825b 0xbdc179809b01a6 0x95a0b3c2f9001e)) (q (w 0x5a61348af900c6 0x7cc1a182050cfd 0x5a411e83070612 0x138c2b8802d06c2) (w 0x6a40e881bb0106 0x240058239034e 0x114c0b4836082e7 0xc2c1a586b5069a)))) (q (q (q (w 0x125c14782370a8a 0x20c27181730076 0x3c00581d10376 0x6aa0b4c2390352) (w 0x5a4271808313be 0x6720bcc02d02e7 0x20c16d8361072a 0x29f40ed41818722)) (q (w 0x7fc02e805103d2 0x4405f87e1158a 0x1041cf83910302 0x6ac0bc8173003e) (w 0x7440dd808309c6 0x52a05fc1690472 0xa1c066837f0176 0xbd41a18b3b02f6))) (q (q (w 0xb4169867f0fc2 0x267c4c286c88177 0x238c24b8538819b 0x33403e814903aa) (w 0x209c123813500b2 0x55405d80150022 0x20c271802d0082 0x6640b481d10376)) (q (w 0x22fc11c80bf034a 0x984268812080b3 0x13c0d0827b15f2 0x138c1a7830b124a) (w 0x159422940bb8106 0x8d40b540bf8082 0xb6c05f81210c0a 0x441b083990176))))) (q (q (q (q (w 0xc9c1898343047a 0xdb4027830b0646 0x20c271834f052e 0x55205dc05905e6) (w 0x29640cc827d0296 0x2cc1ca83a504de 0x6c41da823700be 0x138c1a78297009e)) (q (w 0x7540f4805905e6 0x94a02fc0830176 0x2ce26d81890952 0x2841a180090635) (w 0x164271834f06da 0x28604180bb060e 0xe043e581f10635 0x164271834f009e))) (q (q (w 0xbc04180bb060e 0xb6a017c05f0142 0x27dc254828102d6 0x2cc0c4802d07aa) (w 0xa5c027802f09b6 0x16417984e3069e 0x20c05d81e9060e 0xdb42ee80a100be)) (q (w 0xcd404184e3069e 0x13e1e089b8805f 0x484402854504a5 0x164041804f00fa) (w 0x151c4dd404f866a 0x25400580350066 0x26e418d825300c6 0x20142298397047a)))) (q (q (q (w 0x20c27182550c0a 0x61a019c04f00b2 0x26e41288317017a 0xc1401981210d1e) (w 0x138c2f080f90742 0xcd402c82f30106 0x17e01781ef00ca 0x138c02f830901f1)) (q (w 0x81c33f405f8106 0x251c01a84f7040a 0xb418d82530012 0xc1c02c84e308a6) (w 0x12cc19a8309047e 0x8740ea802f00be 0x7c2b840358106 0x114a01ac4e3006a))) (q (q (w 0xcc09089b9005a 0xc2c1ac8355009e 0x17c19a805905e6 0x440ef4033806a) (w 0x2be4234836105a6 0x211411e81b503fe 0x24941938313047e 0xbcc04184e3060a)) (q (w 0x7ac259833500b2 0xcc01a802f00be 0xce22082e0805f 0xa9c00640358602) (w 0x61427082d2809f 0x67c161857080b3 0x16402fc0f30512 0x40413380a9030a)))))) (q (q (q (q (q (w 0x1660cc81d30546 0x99c054802d00bd 0x17e0cc81d30202 0x163c0a780db0145) (w 0x258c04380690bee 0x236c04940698082 0x1a42ea83070732 0x15c4020801f157a)) (q (w 0xb4c22e84b1096a 0x47c02c802f00be 0x74c15181010152 0x28f202cc1d90042) (w 0x99c02c845f0536 0x4bc28382a303a6 0x2f40bd40598262 0x1a60c4817c80bf))) (q (q (w 0x7c39a8a15149d 0x1bdc0ad865480fb 0x116c25088e28143 0xadc0aa840d0aa6) (w 0x28403e8b690167 0x2ca03ec70d142e 0x37c00f840d10be 0xb9c1168b088177)) (q (w 0x1f405d80a10566 0xacc171407d8e1a 0x19340ac862c8177 0x56c1254037806e) (w 0x1f40208abd017f 0x5bc382407d8176 0x42a066c5570e96 0x194203ec0bb00fa)))) (q (q (q (w 0x57c00d40db96c6 0x3c00a86f3015a 0x7c22d80b30282 0x17ac08d80b50886) (w 0x8dc0e381c1023a 0xb4446885f0aa6 0x2ce03e82b70316 0x61205ac0190649)) (q (w 0x1f603e80b3081a 0x2af40d6887d0dad 0xb404b40b38aae 0x1d642e58250812f) (w 0x74c1a7830a81e7 0x11a45628237092e 0x20c2b7807d0076 0x1d0407f808c81f3))) (q (q (w 0xec03186a2811b 0x1f041d180f300fa 0xee39980dd04e2 0x29ac079c15b0e09) (w 0x1c12080c159035e 0x56c145820b05ce 0x40435f80b3044a 0x1d0407f803b08ba)) (q (w 0x2ce3a8873304e2 0x1e0408084d30d7d 0x20c3a880b30b5e 0x2ce016873308ba) (w 0xbc4f988b913c5 0x147435f808d0e96 0xec2d885830bb2 0xb439980dd0166))))) (q (q (q (q (w 0x6ca01dc7c10e82 0x21c2e483650836 0x2ce44b8854811b 0x5643a582e1035d) (w 0x3763928b1302ba 0x1fb418582971291 0x146c02f4101805a 0x17e01687ed07aa)) (q (w 0x10bc0e3854b0225 0xac4db89ff01f6 0xdec04a805d0172 0xf1418280bd05fa) (w 0x138c1a7806500be 0xbc26781ef004e 0xae04181cd0202 0x5ec18b892703e5))) (q (q (w 0x1941a680270056 0xc14267834f03de 0xb43f681cd0202 0x7ca013c4e30106) (w 0x74c51e824d116a 0x240b280270f82 0xa5c1a782390346 0x138c04187ed0a36)) (q (w 0x13a013c02d062e 0x73c562402b820e 0xd8c04180510926 0xc5c11c404f80fa) (w 0x45a013c0270062 0x32c1fd8b770386 0x1760cb81048063 0xe0a02fc3290ae1)))) (q (q (q (w 0x21d4195823711da 0x103415a8a9b08b2 0x20e05e80c880cb 0x1a05cc0030af1) (w 0x16429540038006 0x16e1fd805a800f 0x21e2064c02d0745 0x4402241018082)) (q (w 0x11602084668023 0x1a2082c0c71309 0xdf4581406989ca 0x29411682270d46) (w 0x1904382803900de 0x1d2c487816102c6 0x41c1fd8874820f 0x1c943e3843b0616))) (q (q (w 0xb406e86610246 0x31c065814c820f 0x243c0b0864100de 0xf5418583fb0e96) (w 0x41c05ec0bd111e 0x37433081230e4a 0x1c9405e4107805a 0xb406e86610246)) (q (w 0x82c44282e6817b 0x1d444fd81970b4a 0x1b5c3aa836b004e 0x66407e8021018e) (w 0x1904382808b00de 0x1d2c487816102c6 0x8c3ba83fb0802 0x1dc05e87c716b2)))))))) (q (q (q (q (q (q (q (w 0xb406e8661020e 0x99c03040238e4a 0x74c35140618e4a 0x1c030829b054a) (w 0x1c140ad81550cc2 0x552030c7c10332 0x8040cc83ab00b2 0x1d14541865a80b3)) (q (w 0x88412c816302b6 0x2b3205ec6ff0e36 0x1114463876701de 0x1f7450a8a5081fb) (w 0x76409f4107920e 0x4761c8817a822f 0xf7413c87850a79 0x47e3f68b4901ae))) (q (q (w 0x474198837303bd 0x5ec17a82f302fe 0x45a090c2a3023b 0x4840bd817f05e6) (w 0xfec07a4117823a 0x5ea07ac7ed1692 0x29cc2fb411d8136 0x1ebc02389c50d16)) (q (w 0x17a42b68489018e 0x840cb843d095a 0x1c941cd8721023a 0x25434182411452) (w 0x5ec17b817f0546 0x2cc42b781170b6a 0x3841c683bc823b 0x1fc04280b90d32)))) (q (q (q (w 0x2c4121407f82e2 0x394046820d029e 0x17642c1859b00fe 0x161455d407f8622) (w 0x3d2042c1970bee 0x1fc33140b9805a 0x21405c87af09a6 0xbd433f82a30d06)) (q (w 0x474010805302fe 0x7240bd81170b6a 0x1fc2d18aba80ff 0xa8c34181970392) (w 0x19fc01081170b6a 0x5ec17a817f023a 0x257c072837080ff 0x90410640858622))) (q (q (w 0x1ebc3f6809501ae 0x57432880df010a 0x167c2d187cf0f72 0xbdc0bf808703fa) (w 0x1a6c0108683032e 0x19fc15181c900fe 0x5fc0bd82f5023a 0x2cc203fc1170b6a)) (q (w 0x5ec03f80858136 0xe418f407f8032 0x144252409b81da 0x38c1ce83a707fa) (w 0xe14222818b055a 0x2434222815d118e 0xeda06bc445118e 0x66455e83b1018e))))) (q (q (q (q (w 0x24a06bc0d702ba 0x195a049c26d04ca 0x56431840df842e 0x3c00c80b881c3) (w 0x50a05cc1990066 0x1a6a07ac06704d6 0x290c40480f513ba 0x9da08bc227045a)) (q (w 0x252c08ec6130b5a 0xafc0e480270e86 0x29043a48295022e 0x290c06c820b0332) (w 0x8b406f80210172 0xb9405c8ae9044e 0x1406b81990092 0xb41fb8b70800b))) (q (q (w 0xb40598454804f 0x1f2455880dc8167 0x9c0a8866d0166 0x37c01680050a76) (w 0xedc0a9400581ae 0x2ce1fc8199004f 0x2cc06e85571611 0x231c07080c708aa)) (q (w 0x35c06f80051146 0xb402d4005805a 0x302059c00500b7 0x440c140b9920e) (w 0x240c00240c181da 0x96c07d82d081af 0x3b445d40d9844e 0x61c09880f481bb)))) (q (q (q (w 0x36415580cf01ba 0xb9411380d70172 0x92416740d9800a 0x1406c812f002e) (w 0x366172822701ae 0x40c04f80c7016d 0x19c063814c813f 0x33c06e809f030e)) (q (w 0x2e406c88030556 0xb9411380d7000a 0x2b8c0ab8a42813f 0x2cc0028903121a) (w 0x27e0028907013e 0x3c00a80190791 0x2e64838004816f 0x3b41be803d0019))) (q (q (w 0x3a400883c8807b 0x2cc04f8419000a 0xf40f682e481af 0xac40df8112807b) (w 0x66c4f0883881b3 0x31406c801700e2 0x15401e80d70792 0x140168147029a)) (q (w 0x2e4059809f0832 0xffc076803e807b 0x8a407e8a42807f 0xf6063803c80ab) (w 0xf2202ac22f00a9 0xb92009c00d0026 0x2cc04f80b900aa 0x1d2c0b0864080ab)))))) (q (q (q (q (q (w 0xad4060890480e3 0x4a2060c4010c1e 0xb408d83d90052 0xa4008806a8053) (w 0xad430780c10026 0x2e405b802d0802 0x1064002803d0196 0x35a008c0b3013e)) (q (w 0x2662014c00501da 0x11c2035c09f0ac2 0x22fc3a1876b1296 0x843ad8079005a) (w 0x18dc0cc80110fba 0x1ac1ec830d0e8a 0x2e406582b10026 0x2cc04f841900aa))) (q (q (w 0x1401e82e3021e 0x1f32008c029005a 0xfac57082d51002 0x440388ae90053) (w 0x27c00280b9007a 0x5842d340558166 0x1c405c80550052 0xf4059809f0022)) (q (w 0xd5c0524005800a 0xd401b40118156 0xc5440d402990aa 0x1bc036830b001a) (w 0x2d640534035801e 0x1d3201ec02d0072 0x14016803d08b2 0x15622c810a807b)))) (q (q (q (w 0xf6002802d007a 0x156002802d00a9 0x116c4718141007d 0x34401a403f801e) (w 0xe404d811b022a 0x154076803f0e9a 0x46201ac005007a 0x14016803508b2)) (q (w 0xf64708742806b 0x8c400680cf0299 0x1bc01c80ad0682 0x1d3408c800f0eea) (w 0x36002803507f6 0x2c00482a10271 0x1d3408c806f014e 0x7ec1c5859e807f))) (q (q (w 0x1dc24481970002 0x403d803c8003 0x3405e803f0092 0x10040a2802d018e) (w 0x22c01080ad0416 0x1dd40378039014e 0x143a68119001e 0xa2000c03507f6)) (q (w 0x164c0858035001e 0x1152000c0050002 0x1d341f083fb11c6 0x3c002802d006e) (w 0x164a006c001065e 0x3401c810b0066 0xda006c00f000a 0x14014c5930066))))) (q (q (q (q (w 0x4141e94035801e 0x2c016845511c6 0xd41fd80ed001e 0xe406a84548073) (w 0x3b41fd831f022a 0x34005802d006a 0x26416883be8017 0xcfc2dd8009097e)) (q (w 0x6f412d835506ae 0xc2c008809b0236 0x4540688b590876 0x464085800d01da) (w 0x1d340168001001e 0x36063800b000a 0x2da2008c97715d1 0x242b680230aae))) (q (q (w 0x1dd42f3835501da 0x42c0068001001e 0x2742000c0050016 0x40748b770062) (w 0x57c345400987f6 0xf5c3a2400b8036 0x6e1608702801b 0x42c011c0db0051)) (q (w 0x15ec3e04031800a 0xfec002802d02aa 0xc600280110062 0x4c403380c70291) (w 0x32c04140358062 0x41e78091025e 0x2d408c810b0062 0xd43a64031800a)))) (q (q (q (w 0xc600281190062 0xecc2e083931519 0xb6201ac3fb005a 0xecc2e080351502) (w 0xfec0008005005a 0x2422c40358062 0xfec01a83e10016 0xc40008005005a)) (q (w 0x601880050046 0x5401880ff0051 0xd12000c0050002 0x14018800100b6) (w 0x8ac11883968003 0x2b9c2834005805a 0xddc1574009853a 0x15a40048025103a))) (q (q (w 0x1b5a004c3af005a 0x104005c5570076 0x9e4120833c8047 0x42a012c19709a6) (w 0x155c07940298332 0x61402081990142 0xd601180a08063 0x29ac4b183330041)) (q (w 0x25ac58483111216 0x292c05180410046 0xd40248295005a 0x1040178aad0062) (w 0x10455e4023830a 0x8e0118031830a 0x15ca01ac0590309 0xe6011802d013a))))))) (q (q (q (q (q (q (w 0xce420880090405 0x260118073005a 0xe615c80390199 0x1f405080090015) (w 0xa401c80290046 0x2fc050802300fa 0x13c07c40098142 0x8c101816700a2)) (q (w 0x612005c0090332 0x8640344029805e 0x2452080228073 0xfe3b383968077) (w 0x8c03e803b07d9 0x66401c404f8012 0x4cc0b683028073 0x82c02582270476))) (q (q (w 0xe417280210332 0xe5c00580090146 0x8c03e802d0076 0x24340d7400b809e) (w 0x1f40ac803b072e 0xb4004800b0082 0x1cd2004c0310046 0x4bc4ee400b8ee2)) (q (w 0x4e00b80128047 0xe5a00bc21b00d1 0x2401689070fba 0x8c47d83b88063) (w 0xe6004802d055e 0x7201dc2bd0b29 0xfac018401d8b7e 0xc2f640318012)))) (q (q (q (w 0x8040c24003871e 0xb4077803e8097 0x132c253403f8012 0xaa444f801f0ade) (w 0x240c2840b0082 0x10ac29c83ae809f 0x25a028c1850082 0x136028845b009a)) (q (w 0x6bc2ab815f0e09 0x1460c280410256 0x5d404780890039 0x14740288017072e) (w 0x1041548035005a 0x12c0c281550076 0xc4404640178052 0x124072812b0676))) (q (q (w 0x7601680a3006a 0x15bc002830f072d 0x160c28009005a 0x8c4f589850125) (w 0x116c4718043000a 0x24016804f140a 0x61402082a9003e 0x11c40468934800b)) (q (w 0x25ac4b183110426 0x1040028957035a 0xb405180e5010e 0x55402580350092) (w 0x5c010801d030a 0x32402640058052 0x5e0c28041003e 0xf2c088801d0041))))) (q (q (q (q (w 0x87c54f83ef14f6 0xe5c020856f00c6 0x1f43d18b3b005a 0x116c0aa804b0072) (w 0x7c0048005081a 0x258a002c029030a 0x10402b896b0752 0x664024802d0146)) (q (w 0x241c01f80310042 0xa40c280050012 0x1174112896a803b 0x7417280170416) (w 0x66402480410052 0xc4010802d0146 0x276c0c280050096 0x273c002c009000a))) (q (q (w 0x5e002843c8013 0x193200ec005117d 0x24010401f853e 0x23b408084128047) (w 0x1421882df0066 0x192c16f86ee8053 0x1c32016c6dd0c56 0x1584541802d0abe)) (q (w 0x143e085a70daa 0x56c0af81550022 0x41c310401195d6 0x4c111895a805b) (w 0x4e3ee8907142a 0xf0c0a782c70f1d 0x5dc0014031810e 0x9e404085af1392)))) (q (q (q (w 0xaec40a820d0912 0xb2001cb291126 0xb60ae816114d6 0x7401680030041) (w 0x12400080a301ca 0x49c2af855d0332 0x2c16582c9024a 0x29ac00988c68007)) (q (w 0x7439c400b89ca 0xb40cb8030805b 0x12400080a301ca 0x2c01080030332) (w 0x205401840038abe 0xa016c55f0dd6 0x2c0104003802e 0xc442eb87b3075a))) (q (q (w 0x7437382cd06a2 0x28c07282030dda 0x1b8c0cc86c10002 0x9742bb400b8006) (w 0x9e413b81e10162 0x7f40fd89e3032a 0x176c2c2858f0b66 0x840cb808706a2)) (q (w 0x9fc00980e500a6 0x1b9426e80010146 0x1b0400e86e70d0a 0x80c37686e30332) (w 0x9a001c00b0006 0x18aa005c1990862 0xb7c01686e70396 0x840cb85750daa)))))) (q (q (q (q (q (w 0x2c24480750012 0x2ca444987c10576 0x28c0728003003a 0x80c0cc80490002) (w 0x175410485e08013 0x1f04264804511ce 0xc00e800909ba 0x172001c4490406)) (q (w 0x266a004c5db0b66 0x14549400b800a 0x9e0028a828027 0x2ba016c005108d) (w 0x140864031800a 0xd600283488067 0x17a01cc0051501 0x14032403b800a))) (q (q (w 0x16002811e807f 0xd6c1cb82270059 0x1294476843f01c6 0x22f400580c7051a) (w 0x2e01f8033006a 0x82016c1f506f1 0x5403f4021810a 0x40514035801e)) (q (w 0xe00180108083 0x284a008c97d003d 0xd425f401f836e 0xa01ac2f905ea) (w 0x74c0014043857a 0x12e0ee8002808b 0xa026c2d70005 0x34c001404f8152)))) (q (q (q (w 0x14e078800280a3 0xa02ac2af0005 0xb40014057863a 0x1665648002805b) (w 0xa02ec2a30005 0x11c001405f857e 0xae0158002808f 0xa003c0070005)) (q (w 0x4438140038076 0x9601283bc8023 0x290a01cc3dd0071 0xb9446382270f42) (w 0xee05d8a4113b6 0x42401580f70059 0x8c00e80570006 0x12c41bb804c8007))) (q (q (w 0xae42b4804300aa 0x2741a380c30672 0x93c42b402b8642 0xc084802b0216) (w 0x63c0144003813a 0xc0858155006e 0xa6017810a8007 0x193437e80090021)) (q (w 0x176401c83ba8013 0x65c18882770b62 0x156400d800914d2 0x12401b8a4b0066) (w 0x42c000804102aa 0x182004c0230052 0x26001800912ca 0xc004815b1579))))) (q (q (q (q (w 0x7409e813a8007 0x11c0cc80410046 0x231c01d80011216 0x56455e40098006) (w 0xb941b3820b0606 0x2c45180870026 0x11c011801d002e 0x240cc80010082)) (q (w 0xa2c08e40098006 0x17c171820b0392 0x65c0008a4b05ca 0x8c00181990092) (w 0x11c00e833712d6 0xe00480030002 0x263e7884f0049 0x27e42e685c70b66))) (q (q (w 0x4011808712fa 0x39401e86f90082 0x2e024801d0082 0x2c006c0170019) (w 0x167c3de80088017 0x104043831103f6 0x10407282130046 0x2c0b1894b0092)) (q (w 0x34011801d007a 0x39c075805c8013 0xa6400f400b8006 0x1140058053050a) (w 0xc02780070096 0x9141b38282800f 0xcc00980870422 0xc40208023005e)))) (q (q (q (w 0x55400180070012 0x4b4017896a8017 0x55400380090006 0x258c1488332801b) (w 0x1040728311155a 0x2c0118957001a 0x240018031025a 0x1e0aa80070092)) (q (w 0x60038001008d 0x2600189db000d 0x240c486890700b1 0x109a005c003000e) (w 0x25ac0d68aad0912 0xdac00381990046 0x8c043896312b2 0x7400480410002))) (q (q (w 0x85424485a48003 0x8c0d7896b035a 0x2004c0070332 0x9c0054001802e) (w 0x22005c0010006 0xfc4b18aad06de 0x11c0d78079005e 0xc000800b00b6)) (q (w 0x162004c023000e 0x241c01880ef0ece 0x2400180070002 0x2001c2f90003) (w 0xbdc0004007801e 0x2e00a80008013 0x1bca006c0190001 0x122409b8005008e))))))))) (q (q (w 0x65c28b82410e42 0x130c0f280950736 0x14401a87250d8e 0x7438b85e90aae) (w 0x2400180010e1a 0x84003800d0016 0x2c0068001000e 0x2e)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h55 h59 h61 h79 h94 h95 h109 h114 h117 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z1176 u95 95),Z2259,Z3826⟩,⟨(R u15 Z317 15),Z1381,(R Z2644 u123 123),Z3982⟩,⟨(R u16 Z572 16),(R u98 Z1731 98),(R Z2909 u128 128),Z4076⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2058 u103 103),Z3335,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1214,Z2329,Z3895⟩,⟨Z392,Z1426,Z2693,Z4012⟩,⟨(R u15 Z621 15),Z1799,Z2994,Z4100⟩,⟨Z952,(R u98 Z2148 98),Z3540,Z952⟩⟩,⟨⟨Z184,Z1235,(R u127 Z2414 127),Z3917⟩,⟨(R u65 Z447 65),Z1445,(R (R u117 Z2752 117) u125 125),Z4034⟩,⟨Z715,(R u117 Z1888 117),(R (R Z3094 u59 59) u64 64),(R Z4132 u109 109)⟩,⟨(R u82 Z1009 82),Z2198,Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R u117 Z2525 117),Z3939⟩,⟨Z528,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 Z2841 127),(R Z4055 u109 109)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3177,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u18 Z1077 18),Z2228,Z3760,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1181 u95 95),Z2266,Z3831⟩,⟨Z329,(R (R Z1393 u95 95) u123 123),Z2652,Z3987⟩,⟨Z599,(R u98 Z1739 98),Z2947,Z4082⟩,⟨(R u82 Z906 82),Z2064,Z3463,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1223,Z2367,Z3901⟩,⟨(R Z403 u80 80),Z1430,(R Z2699 u114 114),Z4019⟩,⟨(R u15 Z633 15),(R u98 Z1829 98),Z3001,Z4115⟩,⟨Z963,(R u98 Z2157 98),Z3560,Z963⟩⟩,⟨⟨(R Z190 u66 66),Z1267,(R (R Z2456 u47 47) u64 64),Z3923⟩,⟨Z455,(R u61 Z1466 61),(R u117 Z2781 117),Z4039⟩,⟨(R (R Z721 u80 80) u94 94),(R u34 Z1922 34),Z3113,Z4139⟩,⟨Z1023,Z2207,Z3684,Z1023⟩⟩,⟨⟨Z281,(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z3945⟩,⟨Z542,Z1659,Z2859,Z4061⟩,⟨(R u16 Z791 16),(R u39 Z2014 39),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u16 Z791 16)⟩,⟨(R u82 Z1108 82),Z2233,Z3765,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,Z2271,Z3849⟩,⟨(R (R Z351 u79 79) u103 103),Z1401,Z2678,Z3991⟩,⟨Z611,(R u39 Z1763 39),(R (R Z2960 u123 123) u125 125),Z4086⟩,⟨Z917,Z2093,Z3488,Z917⟩⟩,⟨⟨(R u65 Z128 65),Z1227,Z2371,Z3905⟩,⟨(R u1 Z423 1),Z1437,(R u117 Z2733 117),(R Z4024 u109 109)⟩,⟨Z652,(R u98 Z1839 98),Z3010,Z4122⟩,⟨Z967,(R u98 Z2163 98),Z3578,Z967⟩⟩,⟨⟨(R u1 Z212 1),Z1274,Z2472,Z3927⟩,⟨Z498,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u117 Z2788 117),Z4046⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128),Z4157⟩,⟨Z1057,(R Z2217 u123 123),Z3706,Z1057⟩⟩,⟨⟨Z293,Z1341,(R (R Z2619 u55 55) u59 59),(R Z3951 u109 109)⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),Z4065⟩,⟨Z830,Z2031,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z830⟩,⟨(R u82 Z1121 82),Z2250,Z3787,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1210,(R u61 Z2284 61),Z3861⟩,⟨Z380,Z1421,Z2682,(R Z3998 u109 109)⟩,⟨Z615,(R Z1793 u103 103),Z2977,Z4095⟩,⟨Z948,(R Z2112 u109 109),Z3496,Z948⟩⟩,⟨⟨Z172,Z1231,(R Z2377 u109 109),Z3912⟩,⟨(R u65 Z440 65),Z1441,(R (R u117 Z2747 117) u125 125),Z4030⟩,⟨(R (R Z670 u79 79) u109 109),Z1852,(R Z3017 u114 114),(R Z4127 u109 109)⟩,⟨(R u82 Z999 82),(R (R Z2193 u47 47) u59 59),Z3617,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1285,(R (R Z2486 u80 80) u128 128),Z3934⟩,⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),Z2799,Z4050⟩,⟨(R u16 (R u15 Z782 15) 16),(R u98 Z1948 98),(R u63 (R u61 Z3128 61) 63),Z4167⟩,⟨(R u117 Z1064 117),(R Z2221 u123 123),Z3722,(R u117 Z1064 117)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1367 u31 31) u59 59),Z2630,Z3958⟩,⟨(R Z561 u79 79),(R u98 (R u65 Z1695 65) 98),Z2901,Z4070⟩,⟨(R u82 (R u65 Z859 65) 82),Z2054,Z3325,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2255,Z3810,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1177 u95 95),Z2261,Z3828⟩,⟨(R u39 (R u15 Z318 15) 39),(R (R Z1389 u95 95) u123 123),(R Z2645 u123 123),Z3984⟩,⟨Z593,(R u98 Z1732 98),(R Z2910 u128 128),Z4077⟩,⟨(R u82 Z901 82),(R Z2060 u103 103),Z3337,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z115 65),Z1216,Z2330,Z3896⟩,⟨Z395,Z1427,(R Z2695 u114 114),Z4016⟩,⟨(R u15 Z622 15),(R u98 Z1826 98),Z2995,Z4101⟩,⟨Z953,(R u98 Z2151 98),Z3542,Z953⟩⟩,⟨⟨Z185,Z1260,(R (R (R Z2430 u79 79) u103 103) u109 109),Z3918⟩,⟨(R u65 Z449 65),Z1446,Z2753,Z4035⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z1900 u103 103) u109 109),(R (R Z3096 u59 59) u64 64),Z4135⟩,⟨(R u82 Z1010 82),Z2200,Z3661,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R Z2538 u114 114),Z3942⟩,⟨(R u15 Z529 15),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R u127 (R u117 Z2843 117) 127),Z4056⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3195,(R u16 (R u15 Z787 15) 16)⟩,⟨(R u18 Z1081 18),Z2229,Z3761,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2267,Z3832⟩,⟨Z332,Z1394,Z2653,Z3988⟩,⟨Z601,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2948,(R Z4083 u109 109)⟩,⟨(R u82 Z907 82),Z2065,Z3464,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1224,Z2368,Z3902⟩,⟨(R Z404 u80 80),Z1432,(R u117 Z2727 117),Z4020⟩,⟨(R u15 Z634 15),(R u98 Z1836 98),Z3003,Z4118⟩,⟨Z964,(R u98 Z2158 98),Z3572,Z964⟩⟩,⟨⟨(R Z191 u66 66),Z1268,Z2462,Z3924⟩,⟨Z486,(R u61 Z1467 61),(R u117 Z2782 117),(R Z4040 u109 109)⟩,⟨(R Z722 u94 94),(R u98 Z1932 98),Z3117,Z4140⟩,⟨(R Z1048 u53 53),Z2209,Z3686,(R Z1048 u53 53)⟩⟩,⟨⟨Z282,(R u82 Z1328 82),Z2594,Z3946⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),(R (R Z2880 u55 55) u64 64),Z4062⟩,⟨(R u16 Z793 16),(R u39 Z2019 39),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u16 Z793 16)⟩,⟨(R u82 Z1109 82),Z2235,Z3773,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,Z2273,Z3854⟩,⟨(R (R Z352 u79 79) u103 103),Z1403,Z2679,Z3992⟩,⟨(R Z612 u80 80),Z1780,(R (R Z2961 u123 123) u125 125),Z4087⟩,⟨Z922,Z2094,Z3491,Z922⟩⟩,⟨⟨(R u65 Z129 65),Z1228,Z2374,Z3907⟩,⟨(R u1 Z424 1),Z1438,(R u117 Z2736 117),Z4025⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1840 98),(R Z3013 u114 114),Z4123⟩,⟨(R u18 Z981 18),Z2170,Z3579,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1277,(R Z2482 u128 128),Z3929⟩,⟨(R Z509 u66 66),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u117 Z2789 117),Z4047⟩,⟨(R u16 (R u15 Z779 15) 16),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),Z4162⟩,⟨(R u117 Z1058 117),Z2218,Z3716,(R u117 Z1058 117)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3952⟩,⟨Z558,(R u98 (R u65 Z1689 65) 98),Z2891,Z4066⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,Z3317,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1126 u94 94),Z2252,Z3789,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1211,(R u61 Z2293 61),Z3863⟩,⟨Z382,Z1423,Z2683,Z4000⟩,⟨(R Z616 u80 80),(R Z1794 u103 103),Z2978,Z4096⟩,⟨Z949,Z2117,Z3517,Z949⟩⟩,⟨⟨Z173,Z1232,(R Z2378 u109 109),Z3914⟩,⟨(R u65 Z441 65),Z1442,(R (R u117 Z2748 117) u125 125),Z4031⟩,⟨Z702,(R u39 Z1854 39),Z3071,(R Z4129 u109 109)⟩,⟨(R u82 Z1000 82),(R (R Z2195 u47 47) u59 59),Z3620,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1286,(R (R Z2487 u80 80) u128 128),Z3936⟩,⟨(R u15 Z519 15),Z1606,(R Z2805 u114 114),Z4051⟩,⟨(R u16 (R u15 Z783 15) 16),(R u98 Z1949 98),(R u63 (R u61 Z3136 61) 63),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u117 Z1065 117),(R Z2222 u123 123),Z3724,(R u117 Z1065 117)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1369,Z2633,Z3959⟩,⟨(R Z563 u79 79),(R u34 Z1723 34),Z2904,Z4071⟩,⟨(R u82 (R u65 Z862 65) 82),Z2055,Z3327,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2256,Z3813,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1179 u95 95),Z2262,Z3829⟩,⟨(R u39 Z319 39),(R (R Z1390 u95 95) u123 123),(R Z2646 u123 123),Z3985⟩,⟨Z594,(R u98 Z1735 98),Z2912,Z4078⟩,⟨(R u82 Z902 82),(R Z2061 u103 103),Z3339,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1218,Z2331,Z3899⟩,⟨(R Z400 u80 80),Z1428,(R Z2696 u114 114),Z4017⟩,⟨(R u15 Z630 15),(R u98 Z1827 98),Z2997,Z4102⟩,⟨Z961,(R u98 Z2152 98),Z3543,Z961⟩⟩,⟨⟨Z186,Z1262,Z2435,Z3921⟩,⟨(R u65 Z450 65),Z1447,Z2768,Z4036⟩,⟨(R Z719 u80 80),Z1905,Z3111,Z4137⟩,⟨(R u82 Z1011 82),Z2201,Z3680,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),Z3943⟩,⟨(R u15 Z531 15),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R u127 (R u117 Z2847 117) 127),Z4057⟩,⟨(R u16 Z789 16),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3220,(R u16 Z789 16)⟩,⟨(R u18 Z1089 18),Z2230,Z3762,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1186,Z2268,Z3842⟩,⟨(R (R Z348 u79 79) u103 103),Z1398,Z2655,Z3989⟩,⟨Z605,Z1746,Z2958,(R Z4084 u109 109)⟩,⟨(R u82 Z910 82),Z2077,Z3465,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1225,Z2369,Z3903⟩,⟨(R Z405 u80 80),Z1433,(R u117 Z2730 117),Z4021⟩,⟨Z643,(R u98 Z1837 98),Z3004,Z4120⟩,⟨Z965,(R u98 Z2160 98),Z3575,Z965⟩⟩,⟨⟨(R Z193 u66 66),Z1271,Z2463,Z3925⟩,⟨Z488,Z1490,(R u117 Z2783 117),Z4041⟩,⟨(R (R Z723 u80 80) u94 94),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),Z4154⟩,⟨Z1051,Z2211,Z3688,Z1051⟩⟩,⟨⟨Z287,(R u82 Z1329 82),(R (R Z2615 u55 55) u59 59),Z3948⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z4063⟩,⟨(R u16 Z795 16),(R u39 Z2020 39),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u16 Z795 16)⟩,⟨(R u82 Z1114 82),Z2240,Z3774,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,Z2275,Z3858⟩,⟨(R u16 Z361 16),Z1404,Z2680,Z3996⟩,⟨(R Z613 u80 80),Z1781,(R (R Z2964 u123 123) u125 125),Z4091⟩,⟨Z926,Z2100,Z3493,Z926⟩⟩,⟨⟨(R u65 Z130 65),Z1229,Z2375,(R Z3908 u109 109)⟩,⟨(R u65 Z434 65),Z1439,(R u117 Z2739 117),Z4026⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1841 98),(R Z3015 u114 114),(R Z4124 u109 109)⟩,⟨(R u82 Z997 82),Z2185,Z3613,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1280,(R (R Z2484 u80 80) u128 128),(R Z3930 u109 109)⟩,⟨(R Z510 u66 66),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2793,Z4048⟩,⟨(R u16 (R u15 Z780 15) 16),(R u98 Z1943 98),(R u63 (R u61 Z3125 61) 63),Z4164⟩,⟨(R u117 Z1059 117),(R Z2219 u123 123),Z3719,(R u117 Z1059 117)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1364 u31 31) u59 59),Z2623,Z3955⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1692 65) 98),Z2897,Z4068⟩,⟨(R u18 (R u1 Z838 1) 18),Z2052,Z3318,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,Z2253,Z3791,Z1129⟩⟩⟩,⟨⟨⟨Z88,Z1212,(R u61 Z2295 61),Z3866⟩,⟨Z383,Z1424,Z2691,Z4006⟩,⟨(R Z617 u80 80),(R Z1795 u103 103),Z2990,Z4098⟩,⟨Z950,(R u34 Z2119 34),Z3536,Z950⟩⟩,⟨⟨Z175,Z1233,(R Z2379 u109 109),Z3915⟩,⟨(R u65 Z443 65),Z1443,(R (R u117 Z2750 117) u125 125),Z4032⟩,⟨Z704,(R u39 Z1867 39),(R (R Z3092 u59 59) u64 64),(R Z4130 u109 109)⟩,⟨(R u82 Z1007 82),(R (R Z2196 u47 47) u59 59),Z3632,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2488,Z3937⟩,⟨Z522,(R (R Z1628 u31 31) u64 64),(R u127 (R u117 Z2834 117) 127),Z4052⟩,⟨(R u16 (R u15 Z784 15) 16),(R u98 Z1950 98),(R u63 (R u61 Z3137 61) 63),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u117 Z1069 117),Z2223,Z3756,(R u117 Z1069 117)⟩⟩,⟨⟨(R u39 Z310 39),Z1370,(R Z2641 u123 123),Z3960⟩,⟨(R Z564 u79 79),(R u34 (R Z1729 u2 2) 34),(R Z2906 u128 128),Z4073⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,Z3328,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2257,Z3816,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1180 u95 95),Z2265,Z3830⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1392 u95 95) u123 123),Z2647,Z3986⟩,⟨Z595,(R u98 Z1736 98),Z2946,Z4081⟩,⟨(R u82 Z903 82),(R Z2062 u103 103),Z3449,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1222,Z2332,Z3900⟩,⟨(R Z401 u80 80),Z1429,(R Z2697 u114 114),Z4018⟩,⟨(R u15 Z632 15),(R u98 Z1828 98),Z2998,(R Z4114 u109 109)⟩,⟨Z962,(R u98 Z2154 98),Z3559,Z962⟩⟩,⟨⟨Z187,Z1265,(R u16 Z2453 16),Z3922⟩,⟨(R u65 Z452 65),(R u61 Z1465 61),(R Z2778 u53 53),Z4037⟩,⟨(R (R Z720 u80 80) u94 94),(R u34 Z1911 34),Z3112,Z4138⟩,⟨(R u82 Z1012 82),Z2203,Z3683,(R u82 Z1012 82)⟩⟩,⟨⟨Z275,(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),Z3944⟩,⟨Z541,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z2850 127),Z4059⟩,⟨(R u16 Z790 16),Z2011,(R (R Z3224 u125 125) u128 128),(R u16 Z790 16)⟩,⟨(R u82 Z1103 82),Z2231,Z3763,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1189,Z2269,Z3848⟩,⟨(R (R Z350 u79 79) u103 103),Z1400,Z2665,Z3990⟩,⟨Z607,(R u39 Z1752 39),(R (R Z2959 u123 123) u125 125),Z4085⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2089,Z3467,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z127 65),Z1226,Z2370,Z3904⟩,⟨(R u1 Z421 1),Z1436,(R u117 Z2732 117),Z4023⟩,⟨Z650,(R u98 Z1838 98),Z3007,Z4121⟩,⟨Z966,(R u98 Z2161 98),Z3577,Z966⟩⟩,⟨⟨(R u1 Z207 1),Z1273,Z2466,Z3926⟩,⟨Z497,(R (R Z1494 u94 94) u95 95),(R u117 Z2787 117),Z4044⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),Z4156⟩,⟨(R u117 Z1053 117),Z2214,Z3704,(R u117 Z1053 117)⟩⟩,⟨⟨Z288,(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z3950⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),Z4064⟩,⟨(R u16 Z796 16),(R u39 Z2021 39),(R u127 Z3260 127),(R u16 Z796 16)⟩,⟨(R u82 Z1115 82),Z2242,Z3784,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1202,(R u61 Z2282 61),Z3860⟩,⟨(R u16 Z362 16),Z1413,Z2681,(R Z3997 u109 109)⟩,⟨(R Z614 u80 80),Z1792,Z2965,Z4092⟩,⟨Z935,Z2106,Z3495,Z935⟩⟩,⟨⟨Z139,Z1230,(R Z2376 u109 109),Z3909⟩,⟨(R u65 Z437 65),Z1440,(R u117 Z2745 117),Z4028⟩,⟨(R (R Z668 u79 79) u109 109),Z1850,(R Z3016 u114 114),(R Z4125 u109 109)⟩,⟨(R u82 Z998 82),(R (R Z2191 u47 47) u59 59),Z3616,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1282,(R (R Z2485 u80 80) u128 128),Z3931⟩,⟨Z512,(R (R Z1498 u94 94) u125 125),Z2794,Z4049⟩,⟨(R u16 (R u15 Z781 15) 16),(R u98 Z1944 98),(R u63 (R u61 Z3127 61) 63),Z4166⟩,⟨Z1063,(R Z2220 u123 123),Z3721,Z1063⟩⟩,⟨⟨Z300,(R (R Z1366 u31 31) u59 59),Z2624,Z3957⟩,⟨(R Z560 u79 79),(R u98 (R u65 Z1694 65) 98),Z2898,(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2053,Z3324,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2254,Z3792,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1213,(R u61 Z2296 61),Z3881⟩,⟨Z391,Z1425,Z2692,Z4010⟩,⟨Z618,(R Z1798 u103 103),Z2992,Z4099⟩,⟨Z951,(R u98 Z2145 98),Z3539,Z951⟩⟩,⟨⟨Z176,Z1234,(R Z2380 u109 109),Z3916⟩,⟨(R u65 Z446 65),Z1444,(R (R u117 Z2751 117) u125 125),Z4033⟩,⟨Z706,(R Z1877 u53 53),(R (R Z3093 u59 59) u64 64),(R Z4131 u109 109)⟩,⟨(R u82 Z1008 82),Z2197,Z3635,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R Z2513 u53 53),Z3938⟩,⟨(R u15 Z524 15),(R (R (R Z1653 u80 80) u94 94) u95 95),(R u127 Z2837 127),Z4054⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3140 61) 63),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1070,Z2224,Z3758,Z1070⟩⟩,⟨⟨(R u39 Z316 39),Z1375,(R Z2642 u123 123),Z3981⟩,⟨Z565,(R u98 Z1730 98),(R Z2907 u128 128),Z4075⟩,⟨(R u82 (R u65 Z866 65) 82),Z2057,Z3333,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1156,Z2258,Z3817,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

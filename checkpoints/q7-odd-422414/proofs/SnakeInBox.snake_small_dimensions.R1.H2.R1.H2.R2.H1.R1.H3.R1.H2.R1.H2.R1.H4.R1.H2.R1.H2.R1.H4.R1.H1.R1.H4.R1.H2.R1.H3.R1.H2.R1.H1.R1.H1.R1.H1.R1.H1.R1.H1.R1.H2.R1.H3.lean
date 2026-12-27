import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2542921 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225610018867) (lf 52232775721031) (lf 3514795)) (node (lf 113811198697607) (lf 136901614297269) (lf 9298154428528259072156) (lf 3293523)) (node (lf 10537361549) (lf 127008023060679) (lf 1630362445917274154) (lf 3441023)) (node (lf 102816082665643) (lf 12322848423588720623630) (lf 2007157) (lf 126456320278586))) (node (node (lf 10134610055) (lf 133602945163411) (lf 118761685827734) (lf 3162411)) (node (lf 12013723795) (lf 12550758555) (lf 194620672491619) (lf 3342691)) (node (lf 1482925) (lf 15638077641) (lf 130307900154029) (lf 136349106503696)) (node (lf 1417357) (lf 114912858316945) (lf 139104933028021) (lf 126457662455886))) (node (node (lf 5033287691) (lf 2007221) (lf 1794139) (lf 3473719)) (node (lf 100065692762246) (lf 16980123805) (lf 128108608643239) (lf 3285391)) (node (lf 100617059360903) (lf 120410282221707) (lf 1892559) (lf 1523770)) (node (lf 1450033) (lf 63228026216531) (lf 136905574121656) (lf 133055537627226))) (node (node (lf 112711552835723) (lf 1515577) (lf 120410617757850) (lf 3178821)) (node (lf 10404224881745549475850) (lf 178126521466952) (lf 136904835915945) (lf 3408249)) (node (lf 12416589993) (lf 14027432139) (lf 1085497268139327664) (lf 136351119769646)) (node (lf 106114751783085) (lf 1089990970819895442) (lf 25636634718) (lf 138554706460786)))) (node (node (node (lf 9799024774) (lf 32439284424723) (lf 12617996333166656897094) (lf 3522833)) (node (lf 82209907429036952849072140) (lf 136902151184565) (lf 14832836817) (lf 3473751)) (node (lf 1318945) (lf 127008023044231) (lf 15772442795) (lf 85771570872336)) (node (lf 102816082649227) (lf 14027448523) (lf 68727329415253) (lf 138550948364346))) (node (node (lf 13355901063) (lf 1089971177462849682) (lf 66526426882121) (lf 3440943)) (node (lf 14161436819) (lf 12953542829) (lf 16242229475) (lf 3457383)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 139104127393965) (lf 102265050841116)) (node (lf 26941189349415) (lf 14027448465) (lf 1135043461982617780) (lf 136353267253326))) (node (node (lf 11476770955) (lf 1396146674501828630) (lf 104575551798932480008470554) (lf 3391803)) (node (lf 5972959255) (lf 1135012671294636188) (lf 1044962122311188646) (lf 3457393)) (node (lf 1035923583082487942) (lf 129207314768011) (lf 1974385) (lf 1785946)) (node (lf 35737416622121) (lf 120410953392339) (lf 2072701) (lf 131956831289446))) (node (node (lf 1171471) (lf 35737953558569) (lf 68725718491165) (lf 3342661)) (node (lf 120407060603019) (lf 14228750536) (lf 136904835670185) (lf 3539321)) (node (lf 15637749897) (lf 14832771277) (lf 1666395641519816786) (lf 113261912113206)) (node (lf 106114751783057) (lf 7852433491) (lf 8658034801) (lf 106114751783057)))) (node (node (node (lf 4764852231) (lf 11289920813158069854226) (lf 12617996332616565440534) (lf 3522845)) (node (lf 7674638256168252850316) (lf 1116998273120764072) (lf 14765719760) (lf 3391835)) (node (lf 106113677893777) (lf 1646665) (lf 68727060930667) (lf 102264245534736)) (node (lf 1053937981860438154) (lf 13893197967) (lf 13724918087124272185396) (lf 126456722931776))) (node (node (lf 2751602697) (lf 7852171315) (lf 14564384981) (lf 3244337)) (node (lf 1237015) (lf 16980074677) (lf 57731273482279) (lf 3359083)) (node (lf 56628003266567) (lf 58829979639883) (lf 1135039063399170220) (lf 126454307012636)) (node (lf 1360113478899417126) (lf 14027399313) (lf 13872528070710125199416) (lf 128657222615126))) (node (node (lf 11476885643) (lf 101717107957911) (lf 12765570287405265141786) (lf 3522875)) (node (lf 10330573028833030750216) (lf 1441222253865271328) (lf 62129454243881) (lf 3391859)) (node (lf 3825541159) (lf 1679437) (lf 13577380161132188991568) (lf 1982578)) (node (lf 62126769446959) (lf 120410819158163) (lf 1711438235534524508) (lf 131957099724906))) (node (node (lf 43433863553039) (lf 8120639543) (lf 14832853149) (lf 3342667)) (node (lf 837755303000948874) (lf 56630687899719) (lf 1117020816129196200) (lf 3391869)) (node (lf 58827026571307) (lf 15906480269) (lf 134706483716307) (lf 131953610063926)) (node (lf 132503030833297) (lf 16443416787) (lf 3187075) (lf 132503030833297)))) (node (node (node (lf 9597689991) (lf 133602945179827) (lf 118211661586583) (lf 3260709)) (node (lf 3422773267) (lf 172627285327898) (lf 14497218720) (lf 3539291)) (node (lf 105563922071696) (lf 14027399367) (lf 68727060930605) (lf 126453501706256)) (node (lf 7315267629) (lf 62127843418129) (lf 136905641320629) (lf 136352327729216))) (node (node (lf 92368641532038) (lf 1482931) (lf 136903762043081) (lf 3522869)) (node (lf 47832446984211) (lf 12953493661) (lf 1612345848116068390) (lf 3539307)) (node (lf 96218610196615) (lf 12175328519691929477130) (lf 1974447) (lf 136349911810076)) (node (lf 11879702699) (lf 1728595) (lf 136905641238713) (lf 138552827412566))) (node (node (lf 15944059559947) (lf 101167352135846) (lf 120960977617098) (lf 3440961)) (node (lf 32437539397643) (lf 12953526433) (lf 66528037642281) (lf 3277173)) (node (lf 11879653543) (lf 5167996941) (lf 16175177961) (lf 126455514972206)) (node (lf 62126769446953) (lf 133605361344659) (lf 16980549853) (lf 133057014022256))) (node (node (lf 113809185431691) (lf 66524816023593) (lf 14832803997) (lf 3457359)) (node (lf 10478164982626875818004) (lf 56630687883271) (lf 59930564976683) (lf 3539325)) (node (lf 58827026554891) (lf 44535523106831) (lf 134156727894194) (lf 105565599039546)) (node (lf 132504104607889) (lf 16443482325) (lf 3350935) (lf 132504104607889))))) (node (node (node (node (lf 1138823) (lf 32439150206995) (lf 52232775720983) (lf 3547567)) (node (lf 927820697673220230) (lf 106115288719529) (lf 6376087639) (lf 3359063)) (node (lf 14832345243) (lf 118210990497927) (lf 1630361895557480490) (lf 3473791)) (node (lf 96218878664843) (lf 12322848423588720590862) (lf 68727597867123) (lf 128655343566906))) (node (node (lf 11208351879) (lf 133603213598867) (lf 118211594469526) (lf 3244331)) (node (lf 14161207443) (lf 102816351084699) (lf 194621209362531) (lf 3359079)) (node (lf 12081004712) (lf 15638143177) (lf 139104396091597) (lf 138548129792016)) (node (lf 1941677) (lf 14027448521) (lf 136905641074869) (lf 128656685744206))) (node (node (lf 2885902347) (lf 1499191) (lf 51133398278171) (lf 3506487)) (node (lf 117657878806662) (lf 16979959965) (lf 15638257831) (lf 3375473)) (node (lf 127005875364007) (lf 129206375243915) (lf 1892527) (lf 1572928)) (node (lf 35737416622125) (lf 63227757748243) (lf 136905573990584) (lf 136354072559706))) (node (node (lf 774704907479523466) (lf 35737953558581) (lf 1810525) (lf 3195205)) (node (lf 102814874558611) (lf 1679561) (lf 136905372803273) (lf 3424633)) (node (lf 15637815465) (lf 14832738507) (lf 1990771) (lf 138550143057966)) (node (lf 97318524526737) (lf 1089990970954113170) (lf 8658067577) (lf 138555109113976)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 12617996333166656897046) (lf 3490073)) (node (lf 82209907429036952849072136) (lf 136902151184553) (lf 14832836769) (lf 3490135)) (node (lf 2214830097) (lf 963883583378350214) (lf 15772246187) (lf 1179664)) (node (lf 129205167055019) (lf 14027448519) (lf 68727329415221) (lf 113262583201856))) (node (node (lf 13356032135) (lf 1089973376486105234) (lf 8120901719) (lf 3457327)) (node (lf 1946329107) (lf 12953542813) (lf 16242262243) (lf 3539303)) (node (lf 56628540153895) (lf 1663051) (lf 1135039063399415980) (lf 113260167282716)) (node (lf 26941189349391) (lf 16174948557) (lf 2039929) (lf 138552290541646))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3440955)) (node (lf 5973155849) (lf 1581121) (lf 1908841) (lf 3482023)) (node (lf 1035927981128999046) (lf 981897982156300426) (lf 70926084186217) (lf 1884262)) (node (lf 26941189333009) (lf 133605092925651) (lf 68727329366109) (lf 133056342933606))) (node (node (lf 25839664226315) (lf 4362543159) (lf 14832853205) (lf 3211591)) (node (lf 120409073885339) (lf 1630279) (lf 1117024664621465800) (lf 3187075)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 1666395641519816754) (lf 119858981978166)) (node (lf 132504104607919) (lf 7852499029) (lf 8658034753) (lf 132504104607919)))) (node (node (node (lf 4764917767) (lf 11289920815357093109778) (lf 119311441748167) (lf 3178789)) (node (lf 7674638256168252850312) (lf 1531963) (lf 120960776274080) (lf 3440987)) (node (lf 10805813393) (lf 5436416071) (lf 68726792478797) (lf 105562780467216)) (node (lf 1053944578930204810) (lf 936862535504150670) (lf 13724936103172250435636) (lf 128655746220096))) (node (node (lf 4899086345) (lf 7852204085) (lf 136903762043093) (lf 3162419)) (node (lf 5838659603) (lf 12550774941) (lf 56631493189671) (lf 3391851)) (node (lf 56628540137479) (lf 50033081278475) (lf 1974507) (lf 128653330300956)) (node (lf 1360113478899417102) (lf 132505178546321) (lf 13872528070710125068344) (lf 131955757547606))) (node (node (lf 13624369291) (lf 101717107859607) (lf 121510733439179) (lf 3350935)) (node (lf 1269787) (lf 1441222253865205792) (lf 66527500755017) (lf 3424627)) (node (lf 3825606697) (lf 5436448843) (lf 13577380161132188991536) (lf 2031736)) (node (lf 62125695688721) (lf 133605361377491) (lf 1711438235534458972) (lf 133056611369066))) (node (node (lf 43433863536651) (lf 4362543157) (lf 139103053766869) (lf 3359055)) (node (lf 981870491076804746) (lf 56630687948871) (lf 1117024664621220008) (lf 3416479)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 134706483716275) (lf 133053121708086)) (node (lf 106114751733905) (lf 14295916693) (lf 3227907) (lf 106114751733905)))) (node (node (node (lf 10134560903) (lf 133603213615283) (lf 118761685926086) (lf 3309861)) (node (lf 5570256915) (lf 1414162721943142426) (lf 120960776274080) (lf 3318163)) (node (lf 160532187676712) (lf 14564270279) (lf 13429788193594314162220) (lf 128652524994576)) (node (lf 1417387) (lf 62127843385361) (lf 139104664576213) (lf 138551351017536))) (node (node (lf 109960827576454) (lf 16443154611) (lf 16711885013) (lf 3359031)) (node (lf 47832446984199) (lf 16980123829) (lf 1612345298024710182) (lf 3178861)) (node (lf 100616656707719) (lf 120410416455883) (lf 1925351) (lf 138548935098396)) (node (lf 11879702695) (lf 63227757764691) (lf 136905641107641) (lf 126458467762266))) (node (node (lf 24740957921293) (lf 101167352135830) (lf 990912328639266970) (lf 3473729)) (node (lf 50031738724379) (lf 12953460897) (lf 13282196226605859799080) (lf 3342709)) (node (lf 12416524455) (lf 6241787981) (lf 16175177937) (lf 128654538260526)) (node (lf 62125695639569) (lf 1089990970954121427) (lf 16980484317) (lf 136355548954736))) (node (node (lf 96216999387271) (lf 8120705081) (lf 16980353229) (lf 3490127)) (node (lf 10478164982626875817996) (lf 12027664488512367419398) (lf 58830516477995) (lf 3359103)) (node (lf 58827831861259) (lf 52232104534087) (lf 134156727763122) (lf 113262180548666)) (node (lf 8855301943827497320616) (lf 9003002018649834406036) (lf 3416479) (lf 8855301943827497320616))))) (node (node (node (node (lf 1204359) (lf 63225878454323) (lf 52232641470535) (lf 3383707)) (node (lf 1187857) (lf 136902151184567) (lf 6376087631) (lf 3408215)) (node (lf 14832378013) (lf 127008023109831) (lf 15906726091) (lf 3506559)) (node (lf 129205167038635) (lf 12322848423038629232654) (lf 66528306159701) (lf 131953878499386))) (node (node (lf 13355835527) (lf 837769598330101906) (lf 1777753) (lf 3359023)) (node (lf 12013756563) (lf 102816283967642) (lf 194621209395299) (lf 3408231)) (node (lf 1368103) (lf 14564270217) (lf 139104396091565) (lf 1277980)) (node (lf 15906218125) (lf 114912858284177) (lf 1117027414004367540) (lf 131955220676686))) (node (node (lf 5033517067) (lf 31339772796967) (lf 50033349713947) (lf 3522871)) (node (lf 117659959222418) (lf 864793395117523100) (lf 15504007367) (lf 3408241)) (node (lf 127005875298439) (lf 129207314800843) (lf 1695919) (lf 1687630)) (node (lf 26941189365777) (lf 63228026183699) (lf 1121530463204868280) (lf 138553095848026))) (node (node (lf 918828891648401546) (lf 3825655861) (lf 68725718605853) (lf 3227973)) (node (lf 120407060603027) (lf 1745097) (lf 136905372803241) (lf 3449251)) (node (lf 12416524425) (lf 15906480331) (lf 64329148424243) (lf 102266795671606)) (node (lf 106114751783081) (lf 1744981) (lf 8658067569) (lf 106114751783081)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 12617969311018801217558) (lf 3522841)) (node (lf 6493974569610265067656) (lf 864792845495992488) (lf 14832771233) (lf 3539287)) (node (lf 4362346525) (lf 1035941177416278150) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 129205167022219) (lf 14027448463) (lf 68727597867093) (lf 117660629778496))) (node (node (lf 7305658333200028598407) (lf 3825639475) (lf 8120901717) (lf 3506479)) (node (lf 3557007381) (lf 16980123835) (lf 1892455) (lf 3211625)) (node (lf 30239724199943) (lf 50033081294923) (lf 1080994218401956012) (lf 117658213859356)) (node (lf 26941189316623) (lf 14027432081) (lf 66528306077753) (lf 119861129461846))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3473723)) (node (lf 10330573015638220111880) (lf 35737953509409) (lf 66528037642343) (lf 3539313)) (node (lf 1035927981531652230) (lf 1053955576194228362) (lf 62129722695729) (lf 1917034)) (node (lf 62125695688745) (lf 118211795902611) (lf 14020102025498824900700) (lf 136354877866086))) (node (node (lf 25839664226311) (lf 66524816023607) (lf 14832853197) (lf 3162443)) (node (lf 120409073868947) (lf 47834058006599) (lf 1117024664621465768) (lf 3219847)) (node (lf 1400875) (lf 15906611405) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 106114751766673) (lf 14564368595) (lf 8657969217) (lf 106114751766673)))) (node (node (node (lf 4765048839) (lf 102816619602099) (lf 119311441748119) (lf 3195173)) (node (lf 7674638256168252833928) (lf 172627285393450) (lf 14765719712) (lf 3473755)) (node (lf 12953329821) (lf 5973286983) (lf 68726792478765) (lf 113259361976336)) (node (lf 1417261) (lf 1712209) (lf 139104933028083) (lf 131954281152576))) (node (node (lf 92918464454791) (lf 11363716797751741530132) (lf 14564384969) (lf 3309875)) (node (lf 5838659591) (lf 16980074669) (lf 1612345848116297798) (lf 3441003)) (node (lf 10847144912192706764806) (lf 58829174300683) (lf 1974503) (lf 131951865233436)) (node (lf 1360113478899384334) (lf 16174948497) (lf 13872528070709319761976) (lf 133055269191766))) (node (node (lf 13624500363) (lf 100617327796375) (lf 121510733439131) (lf 3375425)) (node (lf 32437539397651) (lf 11806492703664302850080) (lf 66527500754985) (lf 3473779)) (node (lf 7046832169) (lf 6241755211) (lf 13577380161132188794928) (lf 2064508)) (node (lf 62126769446957) (lf 120410953375891) (lf 139104664527069) (lf 136355146301546))) (node (node (lf 43433863536647) (lf 66524816023605) (lf 139103053766861) (lf 3408207)) (node (lf 981886983751221386) (lf 47834057990151) (lf 1925227) (lf 3441021)) (node (lf 32438747488267) (lf 1695823) (lf 134706483585203) (lf 136351656640566)) (node (lf 132504104607913) (lf 14832836821) (lf 3293443) (lf 132504104607913)))) (node (node (node (lf 11208302727) (lf 102816619585683) (lf 118761685926038) (lf 3326245)) (node (lf 10403094675) (lf 12550824107) (lf 1859683) (lf 3514795)) (node (lf 1417385) (lf 15638012103) (lf 139104127639757) (lf 131951059927056)) (node (lf 1450157) (lf 12396576851988690042896) (lf 139104664576181) (lf 117661569302606))) (node (node (lf 109962438189190) (lf 1515701) (lf 16711885001) (lf 3408183)) (node (lf 118209782145171) (lf 12953428125) (lf 15638257891) (lf 3244397)) (node (lf 127005875314855) (lf 113813212455051) (lf 1925327) (lf 1425454)) (node (lf 11745419407) (lf 63228026200147) (lf 136904835801273) (lf 128657491050586))) (node (node (lf 42333143965709) (lf 101167352037526) (lf 120960977617050) (lf 3522881)) (node (lf 50031738707987) (lf 106115288670369) (lf 136905372803303) (lf 3252619)) (node (lf 11342766217) (lf 7315529805) (lf 16175145169) (lf 131953073193006)) (node (lf 62126769446929) (lf 981902380739747986) (lf 139104597410012) (lf 138554572243056))) (node (node (lf 113809185431687) (lf 8120639529) (lf 14832738461) (lf 3539279)) (node (lf 10478164982626875768844) (lf 118211393167559) (lf 1630362445917470794) (lf 3383707)) (node (lf 10994520702001000833034) (lf 43435743043599) (lf 1099011914909499570) (lf 117660227125306)) (node (lf 8855234388183685070992) (lf 1761367) (lf 3449251) (lf 8855234388183685070992))))) (node (node (node (node (lf 1204363) (lf 63225475784723) (lf 52232641470487) (lf 3522823)) (node (lf 44531361898505) (lf 136901614297257) (lf 6376054863) (lf 3424599)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 130307900137643) (lf 3539327)) (node (lf 129204227498123) (lf 114912858300615) (lf 66528306159669) (lf 136351925076026))) (node (node (lf 11208417415) (lf 1089973376620331187) (lf 66526426882133) (lf 3408175)) (node (lf 14161240211) (lf 12953542837) (lf 15705358563) (lf 3424615)) (node (lf 30239724216359) (lf 15638012041) (lf 132507057627309) (lf 100066027552796)) (node (lf 1433647) (lf 16174948559) (lf 1135041812513849524) (lf 133054732320846))) (node (node (lf 9597722763) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3359035)) (node (lf 117659959222406) (lf 1135009372759752860) (lf 15504007335) (lf 3441009)) (node (lf 819750800968704134) (lf 120410416439435) (lf 1080992568866095278) (lf 1753174)) (node (lf 62125695688749) (lf 12470512453668838203410) (lf 136904768684216) (lf 128658296356966))) (node (node (lf 918828892453707914) (lf 66524279136309) (lf 68725718556701) (lf 3293509)) (node (lf 102814874558603) (lf 1745101) (lf 132506789159081) (lf 3473785)) (node (lf 15637881001) (lf 13758980237) (lf 63228563054643) (lf 105565330604086)) (node (lf 97318524493969) (lf 6241820755) (lf 8658067521) (lf 97318524493969)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 12617996333166656798742) (lf 3244315)) (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 14564335777) (lf 3359067)) (node (lf 4362346513) (lf 1035945575462789254) (lf 1941613) (lf 100065222246416)) (node (lf 837765199746654346) (lf 13893198023) (lf 68727597867061) (lf 119859653066816))) (node (node (lf 1140924423) (lf 3557187605) (lf 8120901705) (lf 3522863)) (node (lf 5704491029) (lf 12550840477) (lf 57731273482311) (lf 3342697)) (node (lf 56628540203047) (lf 58829174317131) (lf 1135037413930401964) (lf 119857237147676)) (node (lf 25841409253391) (lf 16174948553) (lf 13872528070710125199448) (lf 126458199326806))) (node (node (lf 13624270987) (lf 101717107957927) (lf 12765561280206010400794) (lf 3506491)) (node (lf 10330573028833030750228) (lf 1441222253865271344) (lf 62129454243913) (lf 3359091)) (node (lf 1384489) (lf 1053962173263995018) (lf 70926084153393) (lf 1966192)) (node (lf 35737416622097) (lf 133605361361107) (lf 1711438235534524524) (lf 138553901154406))) (node (node (lf 43431850270727) (lf 3825655849) (lf 16980353243) (lf 3244363)) (node (lf 120409073868939) (lf 56630151028807) (lf 1080992019110232232) (lf 3375485)) (node (lf 32438747504683) (lf 14832738445) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 132504104607917) (lf 14832804051) (lf 3162371) (lf 132504104607917)))) (node (node (node (lf 79187223900077411688054791) (lf 100617462112403) (lf 119311441649815) (lf 3227941)) (node (lf 3422740499) (lf 172627285393434) (lf 14765654176) (lf 3490139)) (node (lf 12953329809) (lf 7047028807) (lf 68727060930637) (lf 117657408552976)) (node (lf 3288703019) (lf 62127843434513) (lf 136905641320661) (lf 133053792796736))) (node (node (lf 110510650499207) (lf 12416622771) (lf 16711885015) (lf 3391797)) (node (lf 5838921751) (lf 16980074653) (lf 1612345848116297766) (lf 3457387)) (node (lf 100617059377319) (lf 12175256455500821782538) (lf 1974479) (lf 133051376877596)) (node (lf 1360112928808026126) (lf 8855378520966094717072) (lf 136905641238745) (lf 136353804124246))) (node (node (lf 7453250302387237781643) (lf 828762948696850582) (lf 120410684874907) (lf 3408193)) (node (lf 50029725442067) (lf 12953526449) (lf 66528037642313) (lf 3539315)) (node (lf 7046897705) (lf 7315497035) (lf 13577380161131920359472) (lf 105564793733166)) (node (lf 62125695672337) (lf 133605092909203) (lf 16980549869) (lf 138554169589866))) (node (node (lf 96216999387275) (lf 8120639541) (lf 16980353237) (lf 3440975)) (node (lf 1286173) (lf 56630151012359) (lf 59930565173291) (lf 3473789)) (node (lf 58827831894059) (lf 44535523139655) (lf 134156727894226) (lf 138550679928886)) (node (lf 132503030800529) (lf 16443449557) (lf 3326211) (lf 132503030800529)))) (node (node (node (lf 13355786375) (lf 133603213631667) (lf 972895731106496662) (lf 3326247)) (node (lf 10403111059) (lf 12550824091) (lf 63229100089443) (lf 3162467)) (node (lf 1482921) (lf 14564335817) (lf 139104127639725) (lf 133050571571216)) (node (lf 15906250925) (lf 14027448525) (lf 139104933028053) (lf 119860592590926))) (node (node (lf 1138699) (lf 16443187381) (lf 1117012018962530504) (lf 3424567)) (node (lf 118209782145159) (lf 16980123821) (lf 128108608643271) (lf 3342701)) (node (lf 127004935774343) (lf 129207314784459) (lf 1925295) (lf 1490998)) (node (lf 792729753094504590) (lf 63227623530515) (lf 136905574121688) (lf 131956025983066))) (node (node (lf 95117487743115) (lf 100617260679318) (lf 120960977551514) (lf 3547567)) (node (lf 50031738707979) (lf 106115221553312) (lf 136904835915977) (lf 3375481)) (node (lf 15637749927) (lf 7315628109) (lf 132507057660081) (lf 133052584837166)) (node (lf 91880723694654925561987088) (lf 1089988771796639890) (lf 1056863) (lf 136355683172466))) (node (node (lf 113811198697611) (lf 106115288719541) (lf 16980353181) (lf 3244369)) (node (lf 10805813403) (lf 113812943986823) (lf 1630362445917470762) (lf 3408255)) (node (lf 10994736874783114616842) (lf 12322848423588720623686) (lf 133605831098546) (lf 119859250413626)) (node (lf 1466419) (lf 52232775721043) (lf 3482023) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d5a3f2c3d30835 0x1c4a3abc1d303ba 0x1c363ab870d03a2 0x1a8a3abc31f05d1) (w 0x1b9431446a38dfa 0x19523f4c6a70fcf 0x180c32e47eb8dfa 0x1fb637286e28cbb)) (q (w 0x1b9436347ef8cb2 0x1fc62ab86e38dc6 0x1b7c3f9c6fd0c49 0x1fde26685ae8feb) (w 0x1fe630286fb0bc1 0x1bea3fdc6fd0dbd 0x1a8c36f47fd8dfa 0x13343fb84b50fff))) (q (q (w 0x191e37e86469003 0x12ec401c5ff0d51 0x1ff63fe86de900b 0x20263fb88078bc2) (w 0x18ea405c7eb0c49 0xd1422c47fb8ff6 0x203e1b08756901b 0x1bec408c6fd0d85)) (q (w 0xba2409c5e10aae 0x6c21d0c3a1074a 0x1fcc36143a5825e 0x205e0e882d4902b) (w 0x6ca40cc7050bc1 0x1cf43a0881b82ee 0x207e1118008903b 0x84430986eb0c65)))) (q (q (q (w 0x9b412346338236 0x208e11f85a89043 0x20962f1858f0b9d 0x209e0e684d90aa5) (w 0x1082414c01d0079 0x154a415c319063e 0x1334416c5b50dc6 0x20c62f1882f8a22)) (q (w 0x203a419c2370449 0x117424a849707da 0x1b74332483588be 0x20e62ca857a906f) (w 0x1bba41dc3a70931 0xb043aa483d8c0a 0x1b2c33c483f8e86 0x21060fa82de8cf3))) (q (q (w 0x19ea421c3af0931 0x18b6316867b8d3a 0x195a422c5fd0c7d 0x1d22423c6f10de6) (w 0x3a400448498906 0x39c00440e581ca 0x1bf434740e381c6 0x193e300864e8d1f)) (q (w 0x1a5a425c6f30c91 0x3943bf464f8c9e 0x1a3c37740e581c6 0xb7c0ce82c6909b) (w 0x21462fc8668909f 0xba2429c61d05c2 0x11ec23b88558746 0x215242bc4950932))))) (q (q (q (q (w 0x1c042f0485588da 0x11ec23b82e88e03 0x216e19d845e90b3 0x17fc315485d88ea) (w 0x218632d81b510bf 0x189630286250369 0x1d1a431c39f05d1 0x18ea432c745090e)) (q (w 0x1fbc2d948678dfa 0x21ae433865490d3 0x7fc14b486d8496 0x1806300864290df) (w 0x11bc24b880f08b1 0x21ce372868690e3 0x1772341c6fd0d05 0x21d617485a506d6))) (q (q (w 0x21de2ab86030d99 0x178431586cb0e05 0x18ba43cc1b50c57 0x21f60da887b8c06) (w 0x103c43fc8730ced 0x11d417448818706 0x221637986f09107 0x48a443c15f0245)) (q (w 0x784091488983ca 0x223633082e09117 0x17e608d85f90c39 0x222a30ec5950b85) (w 0x1664443488b83ca 0x1072443c5c30b8e 0x16542bc488f87aa 0x224e1d788589123)))) (q (q (q (w 0x1d3a348c6f30d21 0x1e62449c7551126 0x1d4a44ac5e70bc6 0x124244bc7430bd6) (w 0x138c42c82e90756 0x22662e185c70b3e 0x1f7244dc5eb0f6d 0x16fa44ec7ab074e)) (q (w 0x17b43cc489f8b2a 0x200c34448a18bd2 0x1f9c31f48a38972 0x22961b184968fcf) (w 0x17f4343840f0e8d 0x22043a246878c52 0x21243a348818e8e 0x229e1a384589093))) (q (q (w 0x178416987eb0df5 0x1fae26684b88df7 0x1d44454c49f0e99 0x1c1634e87049157) (w 0x155c456c5ff0d91 0x22c61b58530915f 0x1b7c459c6fd0d61 0x22de0bb8298916b)) (q (w 0x22e608e8121051d 0x177c0e7886105a9 0x22ee40a855290c3 0x192c369c6e50da5) (w 0x1ac640886b0917b 0x1bf436748bf8aa6 0x11841b1834c8dfb 0xc1c01648c188ba)))))) (q (q (q (q (q (w 0x174442382d0805b 0x231642385d09187 0x18f2463c6fd0d85 0x1b3a464c6d10de6) (w 0x232e2e8883d907a 0x16d2466c23d058d 0x221437048cf8dbe 0x6da468c5b10b9a)) (q (w 0x66c0c847e78fce 0x1bac2f748d3854a 0x46c000861311ab 0x23660b8817911af) (w 0x1b4246dc5830ea5 0x1bf436f48dd8de6 0x16cc201824891bf 0x18142fd86df0c7a))) (q (q (w 0x100e2ef86cf0da2 0xffc12487fb0b65 0x177c201856d080e 0x1b4437986a48807) (w 0x1b4646d8754880f 0x1fee0d9880b05a5 0x17be2f885ef0001 0x7fc302863b0491)) (q (w 0x221436245f18dbe 0x202e2c1856c8d8b 0x236e32486f30c4d 0x23863c381770ec1) (w 0xa6a471c12f0495 0x180c32848e58416 0x19462c185d08c07 0x1bba473c12f0975)))) (q (q (q (w 0x17fc32048e98c8e 0x2326464856c91d7 0x16d2467c4cd119d 0x204433948ed899a) (w 0x20462ff865a8ce7 0x1b22477c5810bb9 0x23c616a88119022 0x16d2479c26d0e85)) (q (w 0x11cc44147f58fea 0x220e1fb85a488e7 0x1ada47ac0ed08b9 0x23ac35448f78d96) (w 0x177412085a491d7 0x23ee105829691f3 0x1aca47ec1770a01 0xfc41ef48ff8de6))) (q (q (w 0x157e2af852c9203 0xa52481c49f0a05 0x20540d949058c06 0x241e0978246902b) (w 0x2152336c6eb0cd9 0x125424c885588d6 0x242e1d384909213 0x1c72486c3250129)) (q (w 0x744487c75d039e 0x1c344874911834e 0x23b62ef88ec921f 0xa92489c5110ba5) (w 0x9c43cc491582da 0xbf421882e8922f 0xc3248cc423083a 0x246e211841d0636))))) (q (q (q (q (w 0x247621a82fd0841 0x1a9c281837b0975 0x18a42fd85fd0d66 0x127c0bb81b70c4e) (w 0x1ace1e984608bf7 0x1a9a48fc5110aa9 0x22ec0da46a78dca 0x22ee23682e88dcb)) (q (w 0x2486218846b0921 0xba2491c46d08b1 0xac1c9492587ea 0xd8c22e49278046) (w 0x12dc27b85529253 0x10d4174492b8362 0xc1c211492d8862 0xd8418c82e8925f))) (q (q (w 0xba2498c4910842 0x237c2d94933887a 0x24de08e8290926b 0x160c2d988df0ad9) (w 0x181436785689273 0x14ec25446cf893e 0x169a49ec50d1277 0x24fe2df85c7047e)) (q (w 0x1ba24a0c46b1175 0x10ac2d9487d90fa 0x1e4a4a2c5831287 0x106a4a3c791093e) (w 0x24b42488387870e 0x219c36149498676 0x132c2c085be9297 0x1bbc2a985cd129b)))) (q (q (q (w 0x171a4a7c5df0d86 0x1aa449549518996 0x17f42ff86c30c52 0x18ec31f86410c0a) (w 0x177c13884cd0496 0x8dc14645fd825e 0x170c0b384ee8bff 0x58c2e346058b7e)) (q (w 0x18fe07581188c77 0x154a354c8f70a01 0xe8c431492b8962 0x4bc43e88ec90c7) (w 0x18be43b862e92a7 0x21de12d815b0291 0xe2c20d495584be 0x256611e82de92af))) (q (q (w 0x256e08f812103fa 0xb8400088d50cc1 0x150c29f84a68cc3 0x257612085a891ab) (w 0x23542bc495f8bb2 0x10741f7849492c3 0x2596474829492c7 0x15e24b3c3af05d1)) (q (w 0xda424a4969893a 0xb9c21f896b8932 0x14b42ee496d85c6 0x25c617483f712df) (w 0x14f41a783891149 0x125c4078494914b 0x25d610f82a492e7 0x47c13f814904b1))))))) (q (q (q (q (q (q (w 0x214e429811a92ef 0x12524bcc19d05bd 0x17724bdc497063e 0x156c174897d87ee) (w 0x16542ee497f8756 0x260e30182969303 0x1cb63d680db0e59 0xc2a3d6c4e90b7d)) (q (w 0x87c12f49858636 0x26261e9841c930f 0x262e23a833f08bd 0x11744c6c3f90aed) (w 0x59c2e1498f879e 0x21ac16a49918b7e 0xdbc047486b8492 0x2fc004499386d2))) (q (q (w 0x24a42304995817a 0x29414f80f09253 0x266610f857e932f 0x266e08b83ad092d) (w 0x1ff62f087fd0b65 0x1a4437f499d8b06 0x26862f08447133f 0xcb619683330cc1)) (q (w 0xd324d1c4370839 0x269622e845900a6 0xb424d3c1a30245 0x15d42d249a98bce) (w 0x21a416849ab8476 0x44c1db48698bd6 0xb9c1728491092a 0x14be1b6852e935b)))) (q (q (q (w 0x19fa4d7c51109f9 0x178233fc2e1106e 0x20de36587038e06 0x259a499c43b1265) (w 0x1b2c34a49678756 0xcc428184470d6e 0x24400c803c8d6f 0x87c2bc46cb812a)) (q (w 0x26ce0ff857a9363 0x26ca300c6010d15 0xa2c09149b38b02 0x26de1308248936b) (w 0x5224dcc18d12e9 0x1bfc2f049bb82b2 0x1bc44dfc6f3137b 0x1a2a4e1c5cf1383))) (q (q (w 0x1bfa382c5e10e0a 0x1732378c6f10de6 0x19a417046ff9382 0x271609d81228cd3) (w 0x1a2a4e3c3950921 0x1bc42e9468b8d3a 0x180c38346f18bc2 0x19124e4c5e10536)) (q (w 0x92438386458cbe 0x2dc13889cb8bc2 0x106c014841c939b 0x274613082de939f) (w 0x1b224e9c16705bd 0x20de2a886c9906e 0x106a01ac035011d 0x106a4eac9cf061a))))) (q (q (q (q (w 0xa1c2e349d7884a 0x276e21b860493b3 0x12424eec4370921 0x9c0a449df884a) (w 0x278e12c825b13c3 0x96412d811f13c1 0x279621f849093c3 0x279e1b6836b0921)) (q (w 0x9c4403c8070b69 0x27ae26684b493d3 0x15e24f6c28304b1 0xb824f7c5990432) (w 0x1b142e646658cca 0x19224f9c55113e3 0x26fe14c8649937e 0x16fa4fac29d0449))) (q (q (w 0xfc42df49f789ba 0x107e175841e93f3 0x13ba491c33f1245 0x16042e849fb82be) (w 0x199e33382e093fb 0x16a24ffc49d0aed 0x28062bb857f0476 0x187e17088510c3d)) (q (w 0x48a428c43713a9 0x1a7434b4a0389ca 0x281607784608d2f 0x962503c43113a9) (w 0x192414b4a09824a 0x282e23b85dc8c93 0x7bc0914a0d8b36 0x28461ca8556941f)))) (q (q (q (w 0x267e2f0899f0895 0x284e24b83f50931 0xdfa50ac8590bb9 0x2840044a1785e6) (w 0x286e182841a9433 0xb5250ec125096d 0x9c12c4a1f84d6 0xa142e14a2184b6)) (q (w 0x20a60ae88289447 0x257a487c2cb121d 0x17a43fb495f87f2 0x209e2f488268fef) (w 0x26b2400c5e91001 0x12244bf49ad88f2 0x28962f386fa92ff 0x2440c8651101))) (q (q (w 0x17dc00045f58bea 0x62f980008bef 0x46a00bc607002d 0x185408d45f38c26) (w 0x184e30b811a8c0f 0x46a30ac6190235 0x18dc11a411b8c36 0x8d631c82348c2f)) (q (w 0x1782170c66305c1 0x1bcc30b45e18e0e 0x182e34e860a8c2f 0x1832304c65f0c11) (w 0x197c308460d8cbe 0x5e32f80168c23 0x1a7a11ac65f0469 0x1bac31046198dd6)))))) (q (q (q (q (q (w 0x181e37686068c37 0x2170c6ed05c1 0x1b7430940018dba 0x188636e86648c27) (w 0x1a0230ac6c10c29 0x1a6c2fa46378d36 0x18e634d86668beb 0x26aa2fbc6530bed)) (q (w 0xdac2af465387e2 0x197e2f382ce8abf 0x18e2331c3af12fd 0x1242332c429084e) (w 0xcc450b466786c6 0x1a6e2ae85be8d03 0xa5a34ec6910ce9 0x129c2bb469f81b6))) (q (q (w 0xf7405485788d83 0x9ec16846dd8aee 0x1bb634889bc8dd7 0x2852379c3311341) (w 0x135442947078a46 0x28c4aa497f89a6 0x29c46949a1800a 0x1fe432a49ab800e)) (q (w 0x289e3648554942f 0x48a514c8110aa9 0x922515c1ef03ea 0x21fc1c24a2d8c8a) (w 0x26361f7898c945f 0x28c62bc83f10afd 0x282c519c1a30a59 0x174c426844c9417)))) (q (q (q (w 0x27da51ac46501b6 0xee44ff4a378b2e 0x28e650b82d493ff 0x1a8251dc0a307b9) (w 0x44c24b4a3d8bee 0x290623e83ad147f 0x173a514ca2905a5 0x7041694a438d8a)) (q (w 0xb543f785b4948b 0x29261dc857a948f 0x25a2525c4e10245 0x1444378496983fe) (w 0x1bb6376844c8de3 0x962513c511144d 0x87c4694a4d82b2 0x29461b08458949f))) (q (q (w 0x294e23689dd07a6 0x174252ac3090845 0xbdc1c14a57910a 0x27042e8406f80de) (w 0x296e32e82d094b3 0x1812426c84d0895 0x26d252ec3f907ea 0x285c1684a5f8512)) (q (w 0x27460e089d094c3 0x112a426c84d0ba1 0x298e2e8869f0aca 0x15a2532c0b10841) (w 0x11944624a678b02 0x13f447b8688918b 0xcc4179849f0812 0x22d44d74a698782))))) (q (q (q (q (w 0x22d62c1849f0fee 0x22535c3c913a9 0x10744e78a6d813e 0x29c61ca849694df) (w 0x214a539c2b90245 0x7f253ac5190a2e 0x27e20fec2df033a 0x29de4d289f98aba)) (q (w 0x29e62e182611351 0x167c53dca330bb9 0x29fe069845c94fb 0x2a061dc832b08b1) (w 0x2a0e13085810b85 0x298e23280db14c5 0x2a1616a88110aad 0x108a4d0c0a91341))) (q (q (w 0x6740914a8785d6 0x2a2e19884469513 0x25f235fc5f90d7d 0x7c4091497d87ea) (w 0x25f447c4a8d83ee 0x2a3e44285cc92fb 0x106a548c5110b99 0xf82549c2eb0772)) (q (w 0x2a56210841b0146 0x16c254bc3510c71 0xf2c2bb426784ce 0x16742bc4a998b36) (w 0x2a6e1b2834c8b3b 0xb7a54ec1f30245 0x10419c4a9f83f2 0x295219cc38306fe)))) (q (q (q (w 0xbac2104aa1817e 0xd7c1aa84fc9547 0xd7e2fc86ae86ab 0x2a42357c3010835) (w 0xd2422f4a918b06 0xad40c84aa581de 0x208c4f04aa7854a 0xc2421049e18b52)) (q (w 0xa9411c82289553 0x2ab618182e89557 0xb52557c1ff0491 0x29c1ef4ab18caa) (w 0xcfc4918ab388be 0x125a55ac2e708da 0x34c4374ab792ce 0x197a55cc45d0af6))) (q (q (w 0x280255dc1d904f2 0xbcc2044abd8772 0x2b061dc8408957f 0xb3a4d5c0a91355) (w 0x163453a827903b2 0x2b0e2e985d10b1e 0x2b1655b84310929 0x2b1e17283191529)) (q (w 0x23e2564c3b90ad9 0x23e2565c36b05ce 0xd3422f4acd8a46 0xf7c00380a7159f) (w 0x87c12c4ad1934a 0x184c311817e95a7 0xce4336888c82ff 0x188e18184208673)))))))) (q (q (q (q (q (q (q (w 0x8aa336c5230bb9 0x223612f825d046e 0xba256ac3b908b1 0x63a219c4390866) (w 0x2fc5544ad780a2 0x2b6e1fc893e95b3 0x1d5e1fa83690ead 0x2b7617284e3127d)) (q (w 0x116256fc5a70b85 0x94c0a34ab39566 0x1084264802702b6 0x168414085c0828f) (w 0x1474150850c95c3 0x24ec4c5c33f1316 0xb94190893e9277 0x17cc30d817c95c7))) (q (q (w 0x1c04369856882fb 0x2b9610e825e8c37 0x169a573c2810b85 0xa1c0914ae98482) (w 0x2bb627089d895d7 0x2bbe1b0836313b9 0x2bc6277811f0b4d 0x1c1455fc3c1157d)) (q (w 0x2b9e2cc8ae68e0b 0x1582579c3d90afd 0xd9422c4af583e2 0x11d44c04af786da) (w 0xf4c57b843295f3 0xda61b482e895f7 0x2be2560cac10aed 0x260257cc43315f6)))) (q (q (q (w 0x278a57dc2e90a46 0x18642f94afd843e 0xc0604aff894a 0x20341f68ab29603) (w 0x2c160b184ee9607 0x1812583c33b1565 0x22584c2e50b3e 0x522585c07d00f2)) (q (w 0xba2586c4e509ba 0xc842df4a7d94fa 0x162c100856a961f 0xba428e88f89623) (w 0xb9417e8a949627 0x396072845c962b 0x48a170c2e10cd5 0x2c5e15f866b8576))) (q (q (w 0x2c660ea81d90bf1 0x2c6e26a812b096d 0x18ca58ec2450b61 0xd8c4924b1f845a) (w 0xf5c05e841c9643 0x2c962cb85769647 0x892593c4a70db9 0x88c1524b298472)) (q (w 0x5ee0bd85029657 0x28ca566c2e71599 0x102a596c5dd06d6 0xf042044b2f8782) (w 0x2cce2c188689663 0x2cd617e83d70835 0xa62467c7f9119d 0xb8c21f4b378c9e))))) (q (q (q (q (w 0x2c1e2368b069673 0x24cc21b846d1565 0x2c4e42c8b129677 0x170a59ec1ff04b1) (w 0x297c2e04b3f8b42 0x125c21e88589683 0x17542df4b438932 0x7c60f88118968b)) (q (w 0x260a5a3c6450495 0x2d2636b89838416 0x171a5a5c39f1265 0xfdc2d34b4d8516) (w 0x29d25a8c5c1169f 0x112a5a9c58f0b1a 0x28c0044b5581b6 0xc1c2104b57804e))) (q (q (w 0x2d6e13d877496b3 0x29d25aec18b0549 0x247a5afc4d709b2 0x26431948119022) (w 0x70c0e485f296c3 0x11f423c82e896c7 0xb425b3c49116cb 0x72408d427384e6)) (q (w 0x8e41524b698386 0xfdc1f6857696d7 0x2dbe1a28b0296db 0x116245dc3f51175) (w 0x28ea5b8c45f014e 0x28bc55f4a3b87da 0xea424b4a2f85e6 0x2dd615e8a7296e7)))) (q (q (q (w 0x291e0e884cd148d 0x1ffe2da87ff0971 0x2540b483270d95 0x86c2cc8578812b) (w 0x27fe4ff89ae96ef 0xaa45bcc2a70245 0x41c0d0806496f7 0x41e0e981b280cb)) (q (w 0x244a5bec0db116d 0xe4a5bfc8b711d2 0x1d425c0c30700fa 0x2b6c2df4b838afe) (w 0x2e16105856a95b7 0x2bc649f8af10c09 0x15a2463c8c70aa1 0xab43a04407880e))) (q (q (w 0x2e261fa845c970f 0x23ae12588eb0975 0x237e3fb88df0ad1 0x154c25b81a909fd) (w 0x177c456880311ee 0x18be31781b49717 0x205648f81771029 0xba25c6cb8b0ded)) (q (w 0xc6c5c4c9291712 0xb225c7c423083a 0x2e4e0ce8b918472 0x21aa5cac2550549) (w 0x21b416a486b84d6 0x117c1f7836890db 0x8ec112436988c2 0x246a5cbc57f0aee)))))) (q (q (q (q (q (w 0xf4c2bf4b9987aa 0x15dc11d857e9737 0x8942bf4b9d87a6 0x2aaa5cfc3d3173a) (w 0x177c4354ba18312 0x77440882d290d7 0x2e8e1a6845a9023 0xa62436c26b10d9)) (q (w 0xfb42104ba591b6 0xa525d3c307125e 0x2ea60d988db91b6 0x96a5d5c30105d1) (w 0x52408f815b0456 0x4a446b4bad911a 0x127c2b44baf8262 0x22f645e856c9763))) (q (q (w 0x15b25d9c1d30e21 0x290c2a94bb58416 0x171c2e184cb0b02 0xb8617082fa976f) (w 0x6c217dc8dd0ad9 0x82c1234bb990f6 0x287e0e88a1e9777 0x2ef6191831d0841)) (q (w 0x264411e82d90519 0x17645744bbf8b86 0x924541856c9783 0x1432541c8450da6) (w 0x2f0e19f845f06da 0x22325e2c1a30a61 0x6da5e3cbad0046 0x10945514bc991b6)))) (q (q (q (w 0x2f2e0e782d29547 0x28141ef83ef08bd 0x2f3e231845e979b 0x6c414a81251679) (w 0xf7a59ec87b0c06 0x11e44314bd187de 0x219c1254bd38932 0x2f5e5a58b4297ab)) (q (w 0x12545eccb4b092d 0x2f7628885ce97b7 0x23b2187c31b061d 0x9ec21582d50fde) (w 0x16c46b47ef8bbe 0x2ac07c405b80b2 0x127c2b540d781ae 0x2f7e2ca89b091af))) (q (q (w 0xd8c11c89f50a19 0x14324fac51d0bba 0x2f862ee8453053a 0x14142ed829f08bd) (w 0x1b742e0883317c2 0x27d417484330646 0x16542bc85770152 0xad4091450596da)) (q (w 0x2644419823713eb 0x15dc05485050b86 0x1c2a282c5950af2 0x2f8e3a28be180e2) (w 0x21925f2c4370db9 0x7443a14be7886e 0x2fae179838297d3 0x1b745f6c46d08bd))))) (q (q (q (q (w 0x2db419182e9086e 0x2fc61cb855697df 0x2fba5f9c62b036d 0x47c11282a30a16) (w 0x15dc054832309de 0x4bc43c450b8af2 0xba45e18be490f3 0x287a5f7cb6d0646)) (q (w 0x4bc4364a1f8bda 0x1d2c05b85ed03a2 0x1d3c39f87470e86 0x47c14f822497eb) (w 0x142c5f785790152 0x142e191857709de 0x2fd25f7c33f17d9 0x143429081230516))) (q (q (w 0x2fbc24b82a30212 0x1cf449988bb067e 0x20cc11b843d0a7e 0x15e4054850b0b82) (w 0x1cf2285c57707a6 0xaa44da4907920e 0x2db42858be4936b 0x894090818e8a17)) (q (w 0x117c28680510546 0x1224499880f06d6 0x2db42bc85770152 0x2f9429d850b0a7e) (w 0x1f72285c53316da 0x17942a84be58bda 0x20cc154828c97eb 0x26442e182370246)))) (q (q (q (w 0x142c2bc85770152 0xa360d1850c846f 0x52a285c9050bc1 0xe020a5c1bf0a86) (w 0xfbc1f049058d3a 0x28c44114bf788aa 0xbcc3c64bf98af2 0xfbc1ee4bfb8f22)) (q (w 0x2ffe0d185dc97fb 0x30060b0815b037d 0x1202601c3311469 0x13c2602c9dd113e) (w 0xc402d4c07977a 0x302e2a1891a9813 0x128e2fc86a10945 0x97a350c33106fd))) (q (q (w 0xf341744c0d8282 0x1c8c2c1871e879b 0x1f062c187c0981f 0x30462998535094d) (w 0x304e24a896b0901 0x1db2508ca110931 0x109424c4c15893e 0x29262c08a48982f)) (q (w 0x306617182e50901 0xa2c16f4c1b92f6 0x307e2158746983b 0x1252610c5110e99) (w 0xe5460b4c23884a 0x10744e780c0982f 0x309e03d81be984b 0xba209cc1e70272))))))) (q (q (q (q (q (q (w 0x27ea614c3ad0762 0x17042e18c2b8646 0xb944fd85c6985b 0x30be61685a707ee) (w 0x154a618c5e50b9d 0x30d60e88c33899a 0x1d3261bc42310c9 0x30ee0bb8c398a66)) (q (w 0x1cfa61ec5390e79 0x14c0784c3f84d6 0x158429a84f09883 0x310e11e85c089e3) (w 0x1582622c4e310b1 0x1eb42e385d502c2 0x172442c8893087a 0x462449c4e50a92))) (q (q (w 0x259c2484c47856e 0x2b4453487489893 0x14d429b874b0e8a 0x1d1c3a68751084a) (w 0xadc08c8b429897 0x148c2b082ad151a 0x313627289330756 0x313e4c8859f1891)) (q (w 0xac40918893189a 0x313e4498c4e989b 0x48c2d0823d0b85 0x1c1c4994c4f989e) (w 0x1c1e62784e30b6e 0x24ca621c5a11885 0x224c0914c518a46 0x1772449c7071886)))) (q (q (q (w 0x10cc6254c5398a2 0x14cc2b0850f0a46 0x1cfa625c53717ce 0xa540ff820b04b2) (w 0x2f8c0d986271096 0x312c0e08a8d02b2 0x14e429b873d02ee 0x167c3a085330e9a)) (q (w 0x314c2ca87510b76 0x313c62681230cc6 0x1c1c62188930e0e 0x224e19887488e0f) (w 0x1132621c8ab0e95 0x160452c4c4b8662 0x101e20384b4989b 0xf8454a80050619))) (q (q (w 0x17942888836989f 0x59c19184f2906f 0x5dc27f44f38b7a 0x315631681b498a7) (w 0x214a62bc4df05d1 0x962018c0330062 0x20143814033850a 0x36c3764805893e)) (q (w 0x316621587868ddb 0x171a62dc42b0ea5 0xa0c16f4c5d850a 0x8aa630c1e518bf) (w 0x318e11d85750152 0x319617282e7076d 0x319e56d893f0922 0x962634c3b90afd))))) (q (q (q (q (w 0xc741744c6b8476 0x248422a846d0836 0x2f400449218922 0x31be41e85ce98db) (w 0x31c620d831d13a9 0x97412c80a10455 0x31d60dd825898e7 0xdfc549ca9308a1)) (q (w 0xe9c1da8be298ef 0x106c18e85c698f3 0x20d6238883498f7 0x31f624b843110c5) (w 0x22ea63fc92d0931 0x67c2af4c81886a 0x157e20a8a3a833f 0x2fda51dc3f91781))) (q (q (w 0x179c1694bc1814e 0x247e2f2891e97ef 0x244a328c5e30ca1 0x120c59749138bca) (w 0x303605f8c0c965f 0x2b1a340c4850d01 0x121455f4ac7863e 0x30d62f48c34957f)) (q (w 0x1c1263dc43918f5 0x17945bf4705890a 0x20462f6881096ff 0x2672404c5e91011) (w 0x121435b499d8bc6 0x27ce2f289f28d6f 0x2cea461c5e71185 0x17945db4b3b8876)))) (q (q (q (w 0x31400280c6976f 0x31e2418b30818b 0x2a42241c5451815 0x179c5e54a918bd2) (w 0x2e860038ba09663 0x28ba379c4850de5 0x121c5344a2f890e 0x291e2f68a4694d3)) (q (w 0x301240ac5e51029 0x16a42bc4bcb886e 0x5044464c059462 0xc00280f09817) (w 0x321624f84b69907 0xa0c643c27f0245 0x322e4998a229913 0x522646c2f30971))) (q (q (w 0x1f3a647c22b000a 0x96a648c7ab05e6 0x8412e4c938472 0x325e55f8746992b) (w 0x48a64cc1431859 0x45c3854c9b8506 0x29c264fc397193b 0x13343f14a7188c6)) (q (w 0x263436e4ca18f9e 0xfbc1db84909947 0x19a2652c2e505ce 0x131c2bc4ca78b0a) (w 0x32ae12085c09953 0x31d24f8c9f10aa5 0x13343ef4c758432 0x2d4c2e94cad8f96)))))) (q (q (q (q (q (w 0x1ee2658c5d1195f 0x140a659c7b50b06 0x16042be4cb58662 0x32e6193803c996f) (w 0x158265dc21f17f1 0x4f42534cbd891e 0x87c5698cbf980a 0x245606989149983)) (q (w 0x24b211ac0ad0469 0x13345f84cc388fa 0x2fbc298850c998b 0xe6c53a4cc78692) (w 0x2bf40ac8ad29993 0x333610a81229997 0x15ba667c3f10b4d 0x3346489849f107a))) (q (q (w 0x1e9e38f83970f4d 0x334e3ee85830fb1 0x335639c84650f85 0x335e19d89330921) (w 0x1dce3b985830ee9 0x16c266cc3f915e1 0x2b402d4cdb899a 0x16e07d80f90156)) (q (w 0x273a66ec3d30aed 0x160466e4cdf87a6 0xaa41538a9c99c3 0xd245024ce385be) (w 0x1b16362891e99cb 0x27c1524ce79226 0x2b4c013825a99d3 0x333412d4ceb843e)))) (q (q (q (w 0x30a676c0270276 0x12c0044cef886e 0x1c92678c021013e 0xc6c4924cf388ca) (w 0x2fc218dc41d0846 0x303463649258996 0x310e621856a98db 0x171a64ac0231929)) (q (w 0xe4a67ac321063e 0x8542d342ff85fe 0xe5c67345a7843e 0x33de0e9870a99cf) (w 0x96267cc0bd04b5 0x4f466641438286 0x194267dc25b04ba 0x27043284cfd907a))) (q (q (w 0x29242e846518bc6 0x1a5c3778a498896 0x12da67fc8190ff2 0x1d12680c8ab099a) (w 0x3172681c74d0662 0x341e2728d0596a2 0x1d32684c2f30e89 0x1bbc6584d0b8a7a)) (q (w 0x343e29d874c9a1b 0x34462e08b4f0b8d 0x160c2668b8d0b9d 0x9225c6c5110bca) (w 0x31bc2b54d138416 0x2bae1408aea98df 0xa6a68ac2411361 0x116406983b9117a))))) (q (q (q (q (w 0x4bc3b448bd88be 0xafc0914d178f42 0x346e2ca85c09a33 0x17042e385d71979) (w 0x2c5c0fa84e5183a 0x1dba65ec2bf14be 0x1c9268ec76502ee 0x12143a24d1f81b6)) (q (w 0x6cc31683809a43 0x348e0bb874c8c5b 0x2e3a5dccbb90bc1 0xc8c3f24b8f87a6) (w 0xc7c3f24d25863a 0xd1c6384d278632 0x15ec25f80a10012 0xfe44c68cdf0fca))) (q (q (w 0x1acc69282e91642 0xf4c22e8929171e 0x34ae2f287029a53 0x23c60e888f11869) (w 0x208425b858112d1 0x1fb442286a70b62 0x30d60e882d292d3 0x932696cced04b9)) (q (w 0xdc429842098412 0x34be2708b4c8a63 0x1c00182810181 0x2ed61e08bb49a63) (w 0x2446488870d0f29 0x34ce2f685eb0fb5 0x28e269ac51118a5 0x14fc56b4a3984da)))) (q (q (q (w 0x15ea4c5c50d1316 0x28420e4ad7843e 0x235428481909a6f 0x24de09089369a73) (w 0x34ee2f28397144d 0x1b6a59bcb370899 0x26841ee4d3d9632 0x78c0f381229a7f)) (q (w 0x8cc69e859083cf 0x160c2c784a28b23 0x6cc00781349a7b 0x4dc09141358362) (w 0x154c2d685ce9a83 0x350e09784b68b5b 0x351615a82b10245 0x15426a3c4cd0f5d))) (q (q (w 0x23dc27f4d4996a6 0x353626e85c09a97 0x353e2888d4b1a55 0x21226a8c97f096d) (w 0x12626a9c865068a 0xfb421f4d558752 0x125423c8c289aaf 0x7745f84d598932)) (q (w 0x15fc51883dc9ab7 0x174c27c844c9abb 0xee42c0884c9abf 0x22143488a48909b) (w 0x2c1e1738b069493 0x170a6b0c125037d 0x12426b1c5990512 0xfa42c94d6590c6))))))))) (q (q (q (q (q (q (q (q (w 0x2b262c08ac88b27 0x12526b3c46f1091 0x19226b4cab70876 0xc5c26d4d6b8416) (w 0x15826b6c4b70976 0x14442a94095812a 0x355452089329adf 0x35ce23689329ae3)) (q (w 0x142a6bac2710495 0x2c44db450b82ee 0x35de0e68b52936f 0x210a45cc8b91199) (w 0x24cc24c4d799266 0x11e423e88631af7 0x35fe0e9891e9afb 0x125c24c847d1265))) (q (q (w 0x17cc30c84a09b03 0x15ac2c9856e9b07 0x186436d84a10b27 0x91a250c5f30bf2) (w 0x13845a045f984e2 0x6c236dcb170c33 0x2a41124b4182de 0x361e1da8a3e9b0b)) (q (w 0x1ec26c4c11716e5 0x216424a4d8b8a16 0x14ec25584c89b1b 0x364628e89329b1f) (w 0x278a6c9c1770529 0x26458f4d958432 0x353a58fc299052a 0x8ec6174d4f893e)))) (q (q (q (w 0x127c2b74d97985a 0x346c1918b049b33 0xc8c2e14b058c3a 0x366e57085a109de) (w 0x146a6cec2190b39 0x74437d46bf8d7e 0x204e26688129b3f 0x127c4de88ff0a05)) (q (w 0x8e411e82589b43 0x28fe2388a3e9b47 0x23f24a6c94d0b9d 0x4dc63948fd8662) (w 0x369e5848d649b4b 0x21626d4c9330929 0x259c6c04dab8762 0x2e9440d4dad88f2))) (q (q (w 0x7ac4f14ba582ee 0x1cea6d7c28509ba 0xb2239bc7370b06 0x23a6d8c2a50336) (w 0x18d41094a45948a 0xbcc47342138c72 0x295e2c08a5691cf 0x36ce17484e90b8d)) (q (w 0x2d6a6daca3b0b85 0x9ac48b4b5b84d6 0x36de2ca86dc922f 0x36e62ca89910245) (w 0x1fea6ddc2f31009 0x2a6a6dec1cf00e2 0x1d32283c0550a0e 0x2a6e3a8874b1b76))))) (q (q (q (q (w 0x31560978c5517d5 0x1caa6ddc1ff0c91 0x31ca6dfc79f01b6 0x9b45304dc1827a) (w 0x171a6e1c7530e7e 0x33344f14dc589ba 0xc00280f29b8f 0xc00280f49b93)) (q (w 0x167e2cf85c281eb 0x155a470c8e10fa9 0x1f9c1264dcb96be 0x367e2f68d9e8fcf) (w 0x3826e6c5a70b85 0x1d2a070c0010c1e 0x16642e1460f825e 0x32360978c8c9b9f))) (q (q (w 0x374615982af0245 0x1e8e3d185110f49 0x374e3b4826d0f51 0x15dc2bc80a91065) (w 0x36ce5848db29067 0x17026eac0690725 0xeec3304dd78b32 0x37660978c848777)) (q (w 0x6d467bccf70e9d 0x15e26eec87b1bb7 0x5dc3e84ddf8482 0x20543a74de18f0a) (w 0x2f226f1c7410eaa 0x2ecc3c24bc982ee 0x379617987c89767 0x341259fc281167d)))) (q (q (q (w 0x47c0ac816315a6 0xa0c4204de78506 0x37a66d18c729083 0x37ae3d587a30ba5) (w 0x1ee43db8cb30ba1 0x37b615e81229967 0x14245274def8e66 0x268404f8b2b1332)) (q (w 0x96c09e80c3000e 0x37c610f8ad319d6 0x30a6f9c021130d 0x96c2bf813b07b2) (w 0x28026fac28313da 0xfdc3f24df796da 0x2fe42bd84c51046 0xfe44d24df987a6))) (q (q (w 0x13ba6fdc82305ce 0xa1451185c10872 0xa360c3828c9bfb 0x32fe08f8cbf13d9) (w 0xa1465d84c7094d 0x37fe10f825b130e 0x37f629d85331bf9 0x1f62700c32b08b5)) (q (w 0x1f5a701c7dd133a 0x1f6a702c78902ee 0x1f343ea88e11a9e 0x2eb26a7c7e30fbe) (w 0x381e4d0888d0056 0x47c6e04e098842 0xa141548dc69b83 0x380e70187da9b8f)))))) (q (q (q (q (q (w 0x13bc172832315bd 0xa144f182151a0a 0xa0c08f8d0695bf 0xc1618284209a0f) (w 0x15da6c5cd8b0ef9 0x382e2ca861d0abe 0x8aa706c5951859 0x37f64f18dfd0476)) (q (w 0x25f41b282bf0a59 0x48a707c4170726 0x384e4f18e118432 0x69c67b8be31039) (w 0x1d245cd8df49c2b 0x26fc2858d1f03fe 0x384c3a681770582 0x69c15f85331822))) (q (q (w 0x341c6e34df58e82 0xa420b89849c2f 0x372e6e58554930b 0x2fc270cc4dd18b9) (w 0x31ca70dc1d30d92 0x36541634e1d985e 0x365616f897903e6 0x323e4f18c8f18e5)) (q (w 0x387e388850b0e35 0x38863c0850b0f8d 0x388e3c3850b0fa9 0x1f643e88cd311ad) (w 0x1f1c2c18bdc9c4b 0x389e3e487cf0f96 0x2b4c714c13d16f5 0x38b628886fe9c57)))) (q (q (q (w 0x2b4c15384c71809 0x2cf42f04e2f843e 0x4741634e3182ee 0x38d61a380089c67) (w 0x35fa71bccab1a09 0x23f43954d7f915a 0x2fe271cc72f0e66 0x1ea271dc25f098e)) (q (w 0x32e271ec72100e2 0x694298416982d2 0x14c60d38910834b 0x1a82488c48717d5) (w 0x17b46ad46a1890a 0x205e2f6881697d7 0x30ca65cc4e51b5d 0x32f46834c338bd2))) (q (q (w 0x324e11e8c929a0f 0x23c2652c3ed1949 0xa1468248f18bda 0x330608f8cc09a0b) (w 0x2a6a5c6c49f1719 0x178c6e54487890e 0x16e085805a9537 0x312a561c5ed1585)) (q (w 0x166c5054485890a 0xc7e18f8ae29417 0x289a51cc5eb1471 0x14744c54a278bca) (w 0x1f6c71287c89317 0xfbc1738ace95c7 0x317a567c8c107be 0x36c3994c4b83e6))))) (q (q (q (q (w 0x332262fc50b0c92 0x155c2c7858d04fa 0x33262d785b50aa6 0x7041ca84cb0ac1) (w 0xbcc40d8911096a 0x19cc4884d5b80e2 0x1d345ee87548ce7 0x1fe437786d10e9e)) (q (w 0x202429d874a9b5f 0x1d446d786d10e9e 0x36be3a98c1f0ea6 0x9643a28125090d) (w 0x22ac2b581ff0a6e 0x14d438086d30e96 0x1b4429987fd04c2 0x1d1c21587511b5e))) (q (q (w 0x37c44f144878ea6 0x1d142a0874a9b5f 0x33dc2888d3b1866 0x1d2a6e5c70b0e9e) (w 0x14d429b8d099a12 0x14f46844dcb9b96 0x372e6e5874d0a76 0x96c2bd846b1045)) (q (w 0x34c3a481ff08ba 0x5dc45b8b7d052a 0x208e3a68dff0e82 0x1d3c67b84cd1991) (w 0x208c29d85330e96 0x103c20480b10772 0x180c36186df1b96 0x20642f087f90d16)))) (q (q (q (w 0x1d4c215870b0eaa 0x96a411c7470e4a 0x208c2434dcb85b2 0x140a411c117022a) (w 0x1d040bb89c90ace 0x1164069832b055a 0x1d241dc846f08ba 0x20643458b2f0816)) (q (w 0x1d443a6870311ee 0x14dc6ad87449393 0x329a6adc70b19ee 0xf04063861b05e2) (w 0x1ac2fb8671066e 0xd5c6ad81b300e2 0x22ac6d08c530a1e 0x19ec3a3842b0e16))) (q (q (w 0x178443d88190d16 0x1d4438188f71006 0x3852035c74d02ee 0x1d2c063c5350a82) (w 0x45c156874100d6 0x2cc3a685e110f6 0x1d4c21589c9016a 0x1d12035c7471046)) (q (w 0x13345f882f18a7a 0x1b0c1418dc10e96 0x33dc3a787f90246 0xafc15685330576) (w 0x45c385882300d6 0x11bc36e406b8ea6 0x143c2c08a0d0bba 0x33dc3a78c331012))))))) (q (q (q (q (q (q (w 0x272616c8df48ce3 0x10ac253874b0ce2 0x1ac15687f90d86 0x208c3a38753022e) (w 0xab42f0887b018e 0x1ae41181170e9a 0x327c063c67317e1 0x1d3c3a28be3099a)) (q (w 0x14cc29e874b19ee 0x45c385806b0a76 0x3102035c7470ea6 0x15fc22e84590442) (w 0x87c7158dae8ce3 0x14446854673850a 0x33dc5f885530e8a 0x271a411c7550e16))) (q (q (w 0x208c3a749c788c6 0x38dc2658703115a 0x45c14281a71c2e 0x143c6ad4a0d80d6) (w 0x22ac0bb8c53167a 0x90470e4ca78e9a 0x2ad42998d0b9916 0x1bbc5318749194e)) (q (w 0x200c47b86970c06 0x1d2c392885f0cf2 0x1fe43aa87510e82 0x283438188190bc2) (w 0x1ac08b8115050a 0x1d3c2658d6e941b 0x1d541428e3719ee 0x1c0c456874d0a6a)))) (q (q (q (w 0x283403581170a76 0x14f45f14a0d8e8e 0x5dc42f874d036a 0x1d040928bb90e06) (w 0xaec67b82ad18e6 0x1ac65e8285022e 0x38cc4f14a0d941a 0x5dc14a89ef03fe)) (q (w 0x1784301874d0e82 0x329e14281a7094e 0x34ac64f86791221 0x1d543a5874f0e8a) (w 0x14cc29e8be30e8e 0x19cc08b8115194e 0x329e0d3806b141a 0x5dc59e853519ed))) (q (q (w 0x14ec2f0874d0e82 0x19cc08b8285194e 0x329e0d3806b141a 0x1d343a08cf71c61) (w 0x122c2ee8d911ab7 0x329c65e861d0b2a 0xa140d38a0d0ce6 0x30ca035c06b022e)) (q (w 0x2dea339c5110d92 0xe543f846c99082 0x284c21f47f18b6a 0x25b41db8a0d8932) (w 0x1b163628a909427 0x1ca239dc0db0e75 0x2a6a394c77f08ca 0x259a653cd2b115a))))) (q (q (q (q (w 0xc8c5064d6f88d6 0x32826c8c4990ac2 0x19426d0c807133a 0x33ce3a4875119e6) (w 0x2aca6d7c15918e5 0x48a6f8c497101e 0x379e0ce82a71bce 0x37d608f81631a09)) (q (w 0x17026ffcb75058d 0x9046d189e30986 0x6740d38dff0472 0xa1416f8df51bce) (w 0x1702261c48700d6 0xa1411c82411972 0xb7c6d781229973 0x2cbc17987ba9b5f))) (q (q (w 0xe544884dff881e 0x216443a84969c2f 0x11bc4be849490eb 0xab415f8dae9c4b) (w 0x36be03584c30576 0x130c6d78283162d 0x36be4208d188987 0xd4c30f4e318576)) (q (w 0x5dc48f8501026a 0xe6442941358a22 0x163c2c684d909ae 0x1e0c4a18cc9144e) (w 0x1e243c28c590e22 0x1b7c361877d0f0e 0x163409a461f8ff2 0x328426c84cd09ae)))) (q (q (q (w 0x1fe436188070ffa 0x1c0c42f89bd11fe 0x24ac69a4e378856 0x38dc3f187cd0a22) (w 0x1fe436181771772 0x233a495c9bd11fe 0x24ac3ea87c70856 0x1ec42888c329257)) (q (w 0x24ac3dc87b70f5e 0x128a495c7f90d86 0x144469a8827104a 0x1bbc36187550947) (w 0x12b44de88ff0ff2 0x38dc2a08e3c9c6f 0x38de381885f1036 0x46c54d83990c71))) (q (q (w 0x163c2c684d909ae 0x1c6c2158943100e 0x38dc3ea87d70f62 0x1b7c36182431256) (w 0xe6630f874f0ff2 0x1c643d083971535 0x1ff4266858f0b1a 0x32843fc86c3100e)) (q (w 0x33143ce461f900e 0x187c21587170f5e 0x244230fc7f90d86 0x38f43d48717872e) (w 0x1e763db87210f9a 0x187e38186790c3e 0x332a662c3971029 0x19cc3c14ccb9c5e)))))) (q (q (q (q (q (w 0x10ac66446738f12 0x1fe43eb86c30dbe 0x388426686730a16 0x387c71181c11b16) (w 0x27b40ff806b1896 0x130c16b8ccb02b2 0x339c3bd4673834e 0x1f5a673c7890f06)) (q (w 0x339c28587f91a1a 0x284c188897b08c6 0x53c0e086730a82 0x1ac6258e1f1c46) (w 0x332c0ac89ed03fe 0x19ce0d384c305ae 0x339e3c2850b0fa1 0x5644f681ff0ce6))) (q (q (w 0x69c26182d71996 0x368c65489e28ce7 0x67409182190482 0x69c26182d71997) (w 0x9046548da29a1b 0x19cc6864d8b8432 0x1c41cb80c68ce7 0x1e043bd84cd018f)) (q (w 0x1df43c387850e22 0x25ec2318cb09a1b 0x284c3ce8cb18622 0x34ac3fc86790dde) (w 0x312c0a7853b0a7a 0x31c3d5479d80d6 0x1ee43918ca10f9e 0x14f40358c4b0f3a)))) (q (q (q (w 0x31e0e086730a76 0x19e42078c171221 0xbcc380870310e6 0x1c743e487a500e2) (w 0x97405880c70f66 0xb5c0358c4b02b2 0x384c339853b0a7a 0xb5c0ce86730a76)) (q (w 0x3222063c4c3034e 0xb7c3a086738552 0x1b2a3cec06b018e 0x329c26c83951962) (w 0x10ac2c7858d100e 0x1b0c25187b11286 0x23fc3fc86ef0dbe 0x1d4c49584ad137a))) (q (q (w 0x9842b182430732 0x321c3aa81a1032a 0x130c339879d0506 0x1d3c03580c705be) (w 0xa644128b608733 0x128e288850b02ee 0x18e4495c4690ba5 0x201c08d84d716be)) (q (w 0x250c215858f0b1a 0x1b7c25187b11bde 0x26f442587f90dde 0xa641188b6096bf) (w 0x1f5c70289430a16 0x71c3a98b5f0f72 0x25642b18243039a 0x1fe436f828304c2))))) (q (q (q (q (w 0xb7c33989bd1096 0x18ca5afc4c300d6 0x163c04c880702aa 0x250c14c81950856) (w 0x1ecc6f08ce70246 0xe645af87db0fba 0x1fe44de86df1096 0x25642b182430f3a)) (q (w 0xb7c339828304c2 0xe66261806b018e 0x1262319c0db16fd 0x12741ca8a0116da) (w 0x10244f585570772 0x1b9c34186a3115a 0x133417985b50dbe 0x1e1c62c87810ef6))) (q (q (w 0x2d4c4a146838efa 0x15542ab84d909ae 0x126448686ca8f3b 0x155c3ce8d468d97) (w 0x22b436f86cb072a 0x1fc23cecd2b0ff2 0x1ee465086cb0856 0x80c196479d8f3a)) (q (w 0x1d419c8a750d3e 0xdfc28b84d1099e 0xf9442585571222 0x26f445686790aaa) (w 0x34ac17983951852 0x1ce43e687a90d96 0x187c3ce87b70fc6 0x321c15e81a10d06)))) (q (q (q (w 0xb7c339828304c2 0x14f427a806b018e 0x80e26183990a76 0x18e219cccb11425) (w 0x174c28bc11b08d2 0x153439888250c3f 0x16d2341c4cd09ae 0x30a41f286830856)) (q (w 0x322415e81a10d96 0x1b7c16f828304c2 0x35221f2c7f90dde 0x16d42d88395085e) (w 0x1ebc65884cd141a 0x1b7c377833907ca 0x98469587f9115a 0x10ac403433985be))) (q (q (w 0x98419c87b91942 0x7340e3875305be 0x14f403580c70406 0x1bb2101c3990a76) (w 0x11a42f783c70666 0x214c05980b50c6e 0x103c204811b0be6 0x1354269858f0b1a)) (q (w 0x1cd440387fd10e6 0xaf421582f30e02 0x48c3e487a5032a 0x1f6c3ee87b30f0a) (w 0xe6429d853d0406 0xb7c13082830ce6 0x158c03580c712b2 0x332c16f40b38986)))))))) (q (q (q (q (q (q (q (w 0x130c059806b1082 0x263424a40b5834e 0x259c29a84a716da 0xb5c09181a31b22) (w 0x210429980b504fe 0x2ce26180b300d6 0x1b7205ac42b0f61 0xba44bd846f12be)) (q (w 0x151c42b896d16da 0x2ca063c1a7094e 0x317c3de4203970e 0x15d443843398a16) (w 0x25ec0cf8c65142a 0xce42378497092a 0x312c06385410406 0x5644f681ff0582))) (q (q (w 0x2cc14184c305be 0x2cc15d8d1900d6 0x1cc406d87ba818f 0x6bc70b8498833f) (w 0xbcc20784bb084a 0x2cf43968dbf033e 0x192443986a70cf2 0x127438087030bc2)) (q (w 0x25ec237895f0dba 0x2c46868a1305ca 0x5644f6825d03fe 0x312c16f82c10382) (w 0x14f4156806b0506 0x2cc26180c70a76 0x67e2378496818f 0x2cc15d80c71a31)))) (q (q (q (w 0x1ac05982bb1b5e 0x30cc37187f680d7 0x31e10e80088167 0x32b20d7c49f11bd) (w 0x1eba101c8071b42 0x160c3a843398856 0x10ac3dc43998eaa 0xf962a1873c878f)) (q (w 0x1cda261c06b1879 0x1f042e985cf08ca 0x80c70146378b9e 0x7ac4ac81228407) (w 0x3012341c8410e7a 0x1cf446a869f854e 0x222c39e46e3843e 0x121c39e8c750ddb))) (q (q (w 0x271c489472d80d6 0x1e762128737906e 0x233c26680b5078e 0xd6c1cd8638878f) (w 0x20dc66481d70236 0x9f43a6870b1226 0x1fe437786df0d86 0x202411984cd0b1a)) (q (w 0x1e7405a4233919e 0x1d543a984cd0466 0x1bbc08b874b0e9e 0x1ac39e853f0ff2) (w 0x2d6035873d0a86 0x22b44898a710aa1 0x16d437086e7110a 0xb7a119c4cd0a22))))) (q (q (q (q (w 0x29ca13ec0b50e5a 0x78616f81e503c2 0x145a396cc4b16e9 0x2d4c09185d3032a) (w 0x135c2c7858d0e62 0x16d42d988cf09b2 0x9f4130827f0506 0x145e3fc86ef0dbe)) (q (w 0x12544bd8d571571 0x173c2318cd50b02 0x1e1c3ea85110ba6 0x9841e383388f63) (w 0x14fc3d8827d0a2e 0x212c3fc86ef016a 0x1ac371873d137a 0x9841e34339890e))) (q (q (w 0xce43f187cf04fa 0x1cf43fc86ef0a7e 0xa0c6f6433980d6 0x7860f083c784fe) (w 0x2d4035873d0672 0x25fc289892a8673 0x16d42c7858d032a 0x9fc14189430246)) (q (w 0x1b7c39a827d04c2 0x1f243ee87f90dde 0x1ac39e853f0fa2 0xce43d987db0856) (w 0x2d4035873d03c2 0x2d6035873d0a86 0x32ec29c8cbf13c5 0x78629984a7043e)))) (q (q (q (w 0x208a05ac4c30169 0x287412c427d8d86 0x11c456382e88673 0x25ac24c849508f2) (w 0x1fe4266827c890f 0x9f63a7874b0ea6 0x338c13e44c3822e 0x1334411427d8986)) (q (w 0x145e3a787530e96 0x16ba13ec67304f9 0x1fb404585b10196 0x2fc436686c70c12) (w 0x9f439e40cb872e 0x87c253869e84fb 0x97410a8d408dc7 0x18da3d8c2a904b6))) (q (q (w 0x18de2888913179e 0x31ba065c4cd0195 0x1e9c3dbc583093e 0x1e9e28884cd0aa2) (w 0x1f063a78d010e95 0x8543f8c259024a 0x208e38086a71116 0x7fc57187a70e99)) (q (w 0x237436182590a8a 0x1fe43778e27137a 0xb7c15381171a82 0x1d543a982a91046) (w 0xaa409147a784fa 0x19ce33987a69047 0x1a7a3d3c2eb14c9 0x14fc2538673043e)))))) (q (q (q (q (q (w 0x564647427d84fa 0x1614170467398e6 0x1a7e24f87d68b0b 0x12e2412c5450f51) (w 0x49412a80a9150e 0x222e11c8c730456 0x1c0435384cd0fe2 0xf9c0928d508fe3)) (q (w 0x7fc102861b04b2 0x173c2898515093e 0x1f4457187850ca2 0x389c3f887d919a6) (w 0x1c0437788dd0d4e 0xce23f8c7f9137a 0x127c38086a71116 0x1f743eb87cf1942))) (q (q (w 0x133c42943398fc2 0x37a409284b709a2 0x162c2c4835502e6 0x23dc2e785d309fe) (w 0x144424f86ef1006 0x1e1c3ea87f91a56 0x1fc43ef87db0f9a 0x5ce05a827d0672)) (q (w 0x1f4a19cc115090d 0x109437785830e6e 0x1fe436f85b10406 0x121c36887e0890f) (w 0x1fe436f84cd0b62 0x389a243c17304c2 0x1bfa2c4c7f90dde 0x25fc39a851308d2)))) (q (q (q (w 0x16c421682050672 0x334c3e88ae30f0a 0x162424387d90fba 0x23742128123032a) (w 0x1fe44de82030dbe 0x9fc130827d016a 0x214a101c1730506 0x173c1aa83eb0b16)) (q (w 0x134419cc4cf0ba6 0x1bbc0ca849f0a22 0x121e69588f70ff2 0x20dc25a83771049) (w 0x200c47b84fd090e 0x48c6958511093e 0x1f6c3e687d51a9e 0xa0c10187df0fc6))) (q (q (w 0x5ce13e817304fe 0x174c2c08cdd0e51 0x4445d942038b9e 0x71c16f84a30406) (w 0x144461988270382 0x90c3aa874d0ac6 0x1b0c2f08603094e 0x77a088c7f90dde)) (q (w 0x46c31886390736 0x109446781530c26 0xd6c16381950e6e 0x244c1f584cd106e) (w 0x45428885cf0b1e 0x157c39b41c78596 0x71c10c825b0afa 0xb7c2e7858119ba))))) (q (q (q (q (w 0x2d42888c330382 0x4443aa874d099a 0x2d43fc86c30dde 0x1d2c0b9827d094e) (w 0x173c67087ba8223 0x2cf20e3c5d308ca 0x4443a741df82ee 0x163423385cc8223)) (q (w 0x233c377879c8407 0x133408882610ff2 0x1cc21cdc7550e9a 0x1fe437781c71bda) (w 0xe6c3e787c70a22 0x9fc0b984a7016a 0x1d4c3a781110506 0x278c08f8e328223))) (q (q (w 0x133429f81739116 0x2d43a58d2b1006 0x71e3a7827d0222 0x36544bc895b058d) (w 0x45c28b439b8a7e 0x121e69588ad08cf 0x14fc39e839b0e9e 0x1d54088827d038e)) (q (w 0x155c6bb8550838f 0x194213ec4cd0b62 0xe5413e439b88c6 0x10bc36186df0932) (w 0x9f646787f9084a 0x16342c78b530c3d 0x201c3fe84d909ae 0x2a6a251c7f90dde)))) (q (q (q (w 0x174c2c78b53039a 0x12541ca84630ba2 0x1094217842d0932 0x1cc409181950946) (w 0x1fe445686ef04fa 0xf2c4ea41cd9a56 0x306c693849884fb 0x24b44ea44a3886a)) (q (w 0x732289c3d31246 0xa0c13f8261090e 0x44429f873d038e 0x3692088c7550e9e) (w 0x29d461841c7823e 0x12646618496839b 0x34ac4568557072a 0x1d2c16f81c1099a))) (q (q (w 0x4441e381150e9e 0x4463a98755016a 0x33dc3858d3b0e89 0x37742f043c78e9a) (w 0x16260e98cc4890f 0x2dea309c2831b81 0x187e29d821f197e 0x45c2a083c70e79)) (q (w 0xf4c22c43c78a76 0x1d141cb8de28c63 0x2f8c3a68cf70e16 0x1d2423286328c73) (w 0x18ce3a0874d0e4a 0x1d543a783c70221 0x15dc2628422878f 0xf4c6fc8dfb04a2))))))) (q (q (q (q (q (q (w 0x4442a183c68e53 0x1cde6798754878f 0x1d4428886d11385 0x1e763a787550e9a) (w 0xeb4614892d12c5 0x44429d879c8fe3 0x2096319874e8f3b 0xb7c0ce8d8b058d)) (q (w 0x237e4128754904f 0x150446f853b0e51 0x14ec30f873d104e 0xf1c08880b50f3a) (w 0xaac30fc1110a86 0x18e631c874e8e53 0x1e7639e853b0a82 0x442357c6af05d1))) (q (q (w 0x1ca41e3872d0f3a 0x44608885430c3e 0x1cdc23180ef08b9 0x33e405f80090ca2) (w 0xee416c875104b6 0x22ac2b5856903fe 0x23743a587510da2 0x44405a8533137a)) (q (w 0x44436481150eaa 0x34c1dc8e00878f 0x22dc30d85030ad3 0x1784301849f02ee) (w 0x1cdc1cd89bd11fe 0x160c3a0874b0e9a 0x1d5408a87510e7a 0xf1e1e381110a66)))) (q (q (q (w 0x1d443aa839b1589 0x1d4c05a83c70222 0x26fa1cdc1110a6a 0x1d343a481771a3e) (w 0x263450043c78e82 0xf1c30fc3d30ce2 0x1cf405a8533094e 0x2d61cd811103c2)) (q (w 0x2dd405a41e1822a 0x14d408881e11082 0x2d608885390222 0x2d2088c283038d) (w 0x20743a641e1855a 0xaec16b86728737 0x12421e3c1e1016a 0x11dc364c41b0716))) (q (q (w 0x1ca644185a507e2 0x1cf416c81171ab5 0xafc64d472d83c2 0x1cb415d82df0e6f) (w 0x121a1e3c0b5078e 0x37a4092811717c6 0x1cf41e3853d05b2 0x19cc16f43c783c2)) (q (w 0xafc15d83c71936 0x19c21e3c1e1016a 0x29344f1448788de 0x121e1e984868ce3) (w 0xe3c294806106e5 0x246443188590012 0x48c48e892f0846 0x18612882210aea))))) (q (q (q (q (w 0x1d2c38580cb0e89 0x2f8c67b874f0ea6 0x45c6ad873c8197 0x1d142668e1a871f) (w 0x1d2c3a787530e16 0xe3c08b86738a7a 0xe3e0f0873d05b2 0x218c21a8859092d)) (q (w 0x129c2a38a9910ae 0xe3c1e3873d00d6 0x2a7433943c7816a 0xaec1e382df12f2) (w 0xe3e39e80b5071e 0xf1e392810b0e15 0x2d415d8737071d 0x2d40e38b16871f))) (q (q (w 0x1d2a0e3c1e1071e 0x307c3a78753119e 0x71e0e382610ea6 0x202417985811581) (w 0x1a2c3a9874b0e8a 0x129c3a787471032 0xe3c0e3853f0a8a 0x71c62d8746838f)) (q (w 0x19ce6308122838f 0xaec339472d857e 0x44458b4673857e 0x4460f0838f016a) (w 0x192439bcd1f0e91 0x20242c0857903fe 0x121c3a587530e82 0x14fc25381e10222)))) (q (q (q (w 0x45405a838f038e 0x1e760f087408223 0x347c1988a9313d5 0x1d343a488ab0e8a) (w 0x154428788f8904f 0x11bc248839518ca 0x1a9c4568545104e 0x206438087030d2e)) (q (w 0x45c08a84cd0f3a 0x71c29f8111084a 0x1d2c3a980b5071e 0xcc41cb8c768f3b) (w 0x1c2c3a487451a3e 0x206433d86970e9a 0x14fc2a284250e82 0x45c088879d090e))) (q (q (w 0x14fc25381e1022a 0x19cc05a838f038e 0x4463a780b5071e 0x81413b80ad0c2d) (w 0x140c1ab86bf0b0e 0x7140e5817718a6 0x1d443a6870b1156 0x14dc5f1839b0e4a)) (q (w 0x45439e85490b92 0x1d4c47f8533022e 0x26f443d87410e96 0x44405a89c90bc2) (w 0x2d471881e10e7a 0x44608885390222 0x1d3439e862b1c29 0x45c088853b0a82)))))) (q (q (q (q (q (w 0x265421141c583c2 0x117422c84c500a6 0x71e1e9846f090e 0xab415d86131a31) (w 0x34620e5c0b50222 0xcc431641e19896 0x1c2c67b8749072e 0x9de5f1874f0e8a)) (q (w 0x1d040e3874d02ee 0x14ec156873d00d6 0x2d40e581110a82 0x71415d82c103c2) (w 0x14d40888543016a 0x2f743ad406b8222 0x1d643fb86e1110a 0x1d743b0875f0b06))) (q (q (w 0x71617589ea8223 0x223a0e5c22119f1 0x9ec52341e1817a 0x185e5f481b0871f) (w 0x26e42538d151809 0x21dc4c3462b843e 0xd1c2a34673843e 0x2f0c5e247598692)) (q (w 0x3bc3ac818d127a 0x2a4446418d8952 0x21dc572475984be 0x3004569475b843a) (w 0xad40258123026e 0x87c0c482a50562 0x1d8632e88168ebb 0x15ea3cec27b102d)))) (q (q (q (w 0x20ac18648278796 0x220e1108af290ef 0x15fa447c3c11b31 0x1f5a486c2211342) (w 0x1f3c3f08e051206 0x24ae4d08bac9207 0x1e2a315c62b0011 0x14e44aa494397f6)) (q (w 0x294053857e92c7 0x1d342428744932b 0x271e24f8cb49387 0xf0c1dd49c98f16) (w 0xf0e29987d48777 0x31a2102c205175d 0x10dc56c4a1383fe 0x29362a08864943b))) (q (q (w 0x3fc5ed4a1d943a 0x249a532cc8308e2 0x97c518845710c6 0x287429e84a70afe) (w 0x2996532886494e3 0xa4543c8630725 0x29c451884570042 0x14f4253821f1332)) (q (w 0x29c650e8a6510ca 0x196c442894d1715 0x177c28882d30cae 0x359c6d3494d83a2) (w 0x22ac4a64a9390ca 0x25363a5874d0e9e 0xa9c617829f04b1 0x4244a68743050a))))) (q (q (q (q (w 0x24cc54987551212 0x1cf429b8a71160e 0x299443285450a7a 0x144464a65943a) (w 0x29c414f825e94e3 0x10dc66f84210056 0x2124532ca65017e 0xfc434d89da94e3)) (q (w 0x261c5e083e113ba 0x1084015830301ea 0x29c405f8437083a 0x3d60028a1d14ca) (w 0x117a50ec33b1265 0xd6407e4a6599ae 0x14041088337045e 0x22cc31a866f1b26))) (q (q (w 0x17d400086110c06 0x35406c86f90dde 0x2dfc0bb85111226 0x42439287410e9e) (w 0x11c43aa89331212 0x2994231846f08da 0x2c2b1898f10c6 0x643283750882)) (q (w 0x124206cc2851a15 0x1d0a07ec45f0712 0x424108c0d9129a 0x24cc54989090eaa) (w 0x14dc3a68001160e 0x3d4121853d094e 0x643285450e7a 0x177c69a8511117d)))) (q (q (q (w 0x21942a08000845f 0x1d54108873c8003 0x219449989090212 0x13a456f87428423) (w 0x11ac56d82e9129a 0x2a4c084875501fa 0x293c58389331212 0x151429e85370e7a)) (q (w 0xc00088650a82 0x2bbc5f6400181ea 0x10841e4830305d2 0x405f8437083a) (w 0x3d6424800181ea 0xc1c19bcd210e91 0x3d405f84370842 0x4243f740018002))) (q (q (w 0x125c5b6886281eb 0x74407a83599212 0x1fba280c47110ca 0x1d4c392810d03a2) (w 0x1d3c3a1873d0002 0x1d1c3a588650a6e 0x14f425385008c6b 0x43a9874b0c6a)) (q (w 0x1d1c43285370e9e 0x1d52280c7430e7a 0x15042804635845e 0x9ec416450190ca) (w 0x215c71284250a1e 0x1334117875501ea 0x127c29b874f03a2 0x1d4c43285df0e96)))))))))) (q (q (q (q (q (w 0x15043a687510002 0x1d1c3a085010a7a 0x8be39e88650e86 0x20c436682611679) (w 0x1d4c2ef87550a2e 0x33dc0bb874b0e9e 0x145e09d8d188a03 0xb6415f816b1c25)) (q (w 0xc8c192851705b6 0x367442e80fd05d2 0x45c21585011ace 0x1cf429b80010ea6) (w 0x1504253898f0e9a 0xbfa192c8650a7a 0x11bc45d8a0108a6 0x218c192890906b2))) (q (q (w 0x129c0008c83131e 0x2194117853d0a82 0x4541ac43258e82 0xc943a3435988e2) (w 0x14f42a084a706b2 0xf7a192c865045e 0x3f428bc45d07da 0x1d5207ec8651ace)) (q (w 0x1464180fd171a 0x1d44432853d0e9a 0xb0467b863481fb 0x127c07e84711b12) (w 0x1d3c3a58751099a 0x1d3400087530e82 0x1cf429b88650a7a 0x15041928865045e)))) (q (q (q (w 0x122c11940fd90ca 0xca43a7874b084a 0x11bc236875505d2 0xd64641898f08be) (w 0x1d341c68391094e 0xa0c29e854109da 0x6400087530bbe 0x14dc64a8261004a)) (q (w 0x3f40118021111a 0x2ea200cc865000a 0x1d0429e874d02ee 0x7fc29b80190a62) (w 0x8c03e802104be 0x219439e80fd00d2 0x125a00cc8650a8a 0x101a07ec471022a))) (q (q (w 0x16bc117c3ff0802 0x1b442888b8b0dce 0x1d4445582ad0eaa 0x133439e874d0bbe) (w 0x1d4c43285410e96 0xab437143258e9e 0x6443285410002 0x1ed45c687b286b3)) (q (w 0xab419287550f5e 0x15142a0873d06b2 0x14dc3a680010ea6 0x2792192c8650032) (w 0x115422b886305fe 0x87c4cc8a4f1462 0x6443280010006 0x1d2c07a874285ff))))) (q (w 0xad44b840f58e9e 0x359c07a890912f6 0x74458380010ea6 0x219400c85370e9e) (w 0x3d619287430e7a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136901479686239),(11,130868802688602808906743815),(12,8080637776871904305247),(22,64987400504012844940984455),(24,3099395306545140080649),(25,1121502422369714342),(26,62870636635062723996123271),(45,85837127573708163720028166),(48,344406467860518550058497633237969673805992),(50,544755278406032920444406988938),(53,1116998822741934174),(55,100949106390483070995275783),(74,72846488431829688939323532),(89,36574286196933771584536624),(90,9298276011972355948638),(98,14362787991),(99,842273747645841542),(101,5030631862445306582659138649972768),(107,10478165015062670188563),(108,5111783787408652625992130177220791),(112,2139948428184489377798),(113,102814874558598),(114,66499000698551131796357178),(122,344405969217515584599237251633526692634711),(126,120410483466397),(131,11142342353119804006414),(136,41210976806738425267976572480491552814),(141,222104838832168),(154,275403362341466700853890314268722080336439429663416360),(156,788223404620783751),(161,1040432681274720431),(163,574474002033400409435051335854),(165,55012618834602977764950150),(180,15637487750),(185,3992176435376650207379048424497691361356349543),(189,13355924648406880313355),(190,17531343052985563827470346),(191,32038452888361113923944458),(198,5111766455643455253428475841069195),(207,139102919458976),(210,138554573168781),(215,299616552599090953313529299026),(226,13208765039629923311714),(227,626471110645326176403510976668),(229,1094492919300546707),(230,940872213068905544127873450024),(239,130873009199320292917641263),(240,986407080079843475),(243,98967926202513),(248,8892195431974849224860),(254,72542670448848202592682128),(257,114852675792889122365546525),(258,2332732137901572505995236178280458),(260,11437247068317056942099),(264,23021427560172150790284503290087039817544719777887),(265,282275719203508000156018958354),(279,287236849568908836341021352023),(281,3245502487017720809170522480508984),(282,15975402816179129434141),(283,9187577560622870315190),(307,113643749955257345633607733),(313,1441222253865246752),(315,594277112914858664786458435626),(318,73450730016758360065032392),(326,1058470170803413131),(368,25995004526041467670028294),(376,1925198),(381,1878064824006098994),(383,40380047015429168471978846261074780255),(386,1040450275608486038),(391,1035947225669755014),(397,995413729243398294),(399,1135044011537080521),(402,70730241085236526915313759),(406,27506161805062804009533446),(411,14631419999),(412,34714700495735221733837676859546792518058145841192),(426,1630361895557636173),(431,198465338834984),(436,986403230916870298),(451,7969961829225159319755),(455,36574175471422335386771488),(460,138554706436213),(461,11142887365099632590862),(464,116562259992721),(466,11142297321521979711530),(477,34759827421229969580310534),(481,136355616063594),(483,10470162465),(486,968389932053233811),(498,1892398),(513,299616552599009877521965965362),(527,972895731106103367),(537,136903762043084),(563,7464550730885870836867555021291567),(569,139103053766856),(577,968389380350853254),(578,12765628834750780792858),(579,626471110460858735666415460508),(592,61479310120983581885907971940762877992),(593,9298253506070055223452),(609,5111781310923742043885961525051439),(632,74962293209714411527602344),(633,131957033476281),(640,343045836792523116171283190583790884315183),(642,9335174031210683580598),(643,130305953980587),(645,4722848419710780194863),(649,73450914547251691101208776),(651,73148129640485127040745618),(663,1135037413930541228),(664,1080969473349263407),(687,119861331779735),(692,990912320115400731),(706,2454461274770835405505767825530886),(708,309519165923708230582120095758),(712,297140974715081595626671513649),(713,921139219441970303187357696050),(718,1139544311555596466),(719,1139547609419653304),(723,9298262511619103187123),(726,7708226811946787259666526789640240),(752,28992077918),(759,213856219643910),(760,1697955469567909910),(761,213308745809960),(762,222652312666118),(763,224851335921670),(764,1396182408629731366),(765,2332742054721694262400277683683342),(766,2454451368833296749082463590277142),(767,864792845495984296),(768,2810167),(769,3547451),(770,9187577558973267247304),(771,216057524879400),(772,3547409),(773,3514649),(774,3547417),(775,126447528566823),(776,3547421),(777,8929264569304701395113),(778,220455571390504),(779,11142698173774585741350),(780,9187577554022981533865),(781,4722888963654916227154),(782,1139547611231617208),(783,5111781311830288951767624748294300),(784,218258695880776),(785,972895730502123655),(786,1860013037537509390),(789,5111781311830436381587432015020166),(790,232756908816962640674497576974),(791,316946806048744545341571121166),(792,1094495670428688586),(793,70730204065627245072228399),(795,517271073310536988327690548119700826366059),(796,76171182126832593577050159),(797,1121515066820534441),(799,8080538698228381737104),(802,3547447),(803,3383611),(804,576512433309761562),(807,2842939),(808,563016481593081948),(809,136355885244595),(814,3547457),(815,1441220604597829680),(816,3099395317538511470598),(817,139104395927761),(818,1824024375511933004),(819,118761216123083),(820,224306009833544),(821,139101174333608),(822,1139544862318362829),(824,8486331036855090684078),(825,73450729886136376067539078),(828,3481935),(829,3514703),(831,185273347047496),(832,100949254004974105169363023),(833,8892199938872944361518),(835,11179690730671198224406),(837,3514711),(839,3383643),(840,3416411),(843,3514715),(845,1121530463808848081),(846,2842959),(847,9298212923639857995875),(848,12322906976431257542726),(849,3383655),(851,3449191),(852,1914089222441615402),(855,8523368657785053659340),(856,3023211),(857,1094495120404332698),(859,32342381650910976496230442),(863,37480832969660159670714408),(864,1099011915446534354),(866,309521584070648513798452412464),(868,990910679707435215),(869,7674638260567306018956),(871,15237533085669964701778),(872,138555109056627),(873,3449203),(877,9335174031760170688684),(878,9003105606939157643476),(882,316946806196426584322304425998),(885,1441222257623441440),(886,106114953125934),(888,4722929494952654913628),(889,4722848418613416312911),(893,576512433712398368),(894,3383667),(895,4722929496601989464156),(896,28186771550),(897,28455207006),(898,38689869442725882091987023),(899,139104932995244),(902,864786795631353905),(907,100949475365900790123339790),(916,76473708779200819280601268),(918,9334921796642510594208),(923,119857236893723),(925,9297861642867312123931),(939,14832836817),(940,8929174493463661822102),(941,69520134534379144305860742),(942,9335146978823103701131),(944,15975389310328250949664),(953,9150675031733708955702),(974,11806461204855794294816),(977,8855491110951476633678),(979,118761684787223),(982,1121530462131003561),(984,7121285486749557317782),(987,316950433453550346711553859634),(992,108207790160633555424583718),(1010,1094495120471548102),(1011,16624574905800796888285198),(1012,2941231),(1013,13208413754460270542886),(1014,3449209),(1016,968388829588406417),(1017,3383599),(1018,11179303435947725226040),(1019,13872496542763753201752),(1020,27717009502),(1021,38688024520596339288178702),(1022,4722911482202540408888),(1023,316949223900487379383126261798),(1024,36574286196931022469922886),(1025,3481959),(1026,38689869460746878073749542),(1027,4722911475605470642232),(1028,4464634545523806421080),(1029,13651153631026661179442),(1030,1058466873409683663),(1031,119311240405195),(1032,37783101309046965024325649),(1033,38690090848697360352673840),(1034,309519165923712734181814820878),(1035,11806425149669892284448),(1036,28723642462),(1037,11142315338119512449038),(1038,11142671185715952746510),(1039,1094477525801844870),(1040,11437526296992653131814),(1041,106115422912680),(1042,72544183234991230370684975),(1043,1099011914171326642),(1044,13423141001),(1045,118211527385238),(1046,316949224232551299505336025136),(1047,2596457950851410648778954722705456),(1048,309521583996834513706558095408),(1049,9003105606937009922230),(1050,120407261946010),(1051,4612194984016132948048),(1052,1139547611231568050),(1053,132505648357536),(1054,3121523),(1055,10537107520),(1056,1085473625350676640),(1057,132505648308384),(1058,3449143),(1059,3121473),(1060,14631485535),(1061,3416379),(1062,606654394809750490895824412698),(1063,76169447916704787734986908),(1064,9187514494833246453960),(1065,3099395317540793450536),(1066,121510733422799),(1067,139102718124192),(1068,16980353224),(1069,990912328437964954),(1070,1139531116141191322),(1071,3481903),(1072,235228254575038016285747322894),(1073,14228791503),(1074,14362984543),(1075,3383607),(1076,4464634531777360625696),(1077,28714386540302495658541078),(1078,38688024552122086167150614),(1079,172635338530842),(1080,9335038908926667669664),(1081,3449175),(1082,76473708765673526717218976),(1083,69521167669158457826787462),(1084,38689426680315922522431502),(1085,3547439),(1086,1697883450952171534),(1087,2810191),(1088,64685131804301781553561614),(1089,1094498968963309715),(1090,3416445),(1091,9187573042176412975271),(1092,869293696008708268),(1093,7261701866072937957670853993627751),(1094,8929061901822569136274),(1095,111829881547431942942285874),(1096,1139547611231699122),(1097,119853948723275),(1098,136352327803005),(1099,16644571265),(1100,1139547611097399480),(1101,1117010363989803073),(1102,1135022013384884302),(1103,1139547611231748312),(1104,136352327802993),(1105,1544791853705510950),(1106,981898531844653194),(1107,990912328639307915),(1108,128650578813027),(1109,133056611278947),(1110,3481969),(1111,15680308985534809243696),(1112,1135039063399211180),(1113,3383659),(1114,309521584070648513799190675530),(1115,1414189110826229786),(1116,9298276008124199911580),(1117,121510733488328),(1118,544759813427198308464242081834),(1120,8634062630277010899082),(1121,4612208486566060294176),(1122,11843386224801097670685),(1123,13688060625574446301264),(1124,1400683263504826418),(1125,1670905838888190044),(1126,1135009373095297180),(1127,38690090848697360352739384),(1128,316950433453554850310979813432),(1129,8633918497494601515146),(1130,1859759),(1131,13651113095330943262770),(1132,32340684347767820887670790),(1133,166579971440682),(1134,3416435),(1135,76171182126839190646915119),(1136,9150639005139001606187),(1137,11437445227251558113302),(1138,11585073224686030372890),(1139,108202661326189092844003375),(1140,3121467),(1141,31133455732197912253612054),(1142,113643491664804369251631160),(1143,139104060407925),(1144,299615645646426766220542205984),(1145,105561236906039),(1146,990912328639144083),(1147,3481963),(1148,9335169527061367455956),(1149,1414193508872806426),(1150,109411771653779054783848495),(1151,3416427),(1152,1103514963975757970),(1153,7342856271450350723969192462729263),(1154,12802463769505168965646),(1155,11437765008663691845682),(1156,120411020452000),(1157,132505916866767),(1158,8966153571994233585811),(1159,1080959577744744497),(1160,12322888959833724805134),(1161,1711436585461702748),(1162,102816282927131),(1163,136352327213111),(1164,968389382498779286),(1165,8486470663288824971398),(1166,118211393167510),(1167,13577366650333239574576),(1168,8597169145428731101339),(1169,129207314825421),(1170,111229772163807112736407569),(1171,936862535503896711),(1172,120410617782426),(1173,599232500034115663481835536518),(1174,14564384972),(1175,968389382498336903),(1176,8117540288163443466390),(1177,16711885004),(1178,13688060629973029552184),(1179,136352328261805),(1180,316950433453550335714759475250),(1181,9335142501614171562171),(1182,1090000867967975594),(1183,9298280542513307254996),(1184,14832853192),(1185,8486466157489234174016),(1186,113643749973274493660618808),(1187,8634112159971199967296),(1188,8117553798962191392971),(1189,3023159),(1190,338961451468484933650667093164812375810080),(1191,8356969316130658788217708012601392),(1192,136903694680169),(1193,20106865603576428544311360690059599886),(1194,8486326530506415587462),(1195,972895731106586831),(1196,106115020226720),(1197,8855306449626147848336),(1198,138555110105300),(1199,16645005533),(1200,134156727500975),(1201,8892366572059559641222),(1202,209460924923946),(1203,16174973137),(1204,69955552220664109067963232467118645286),(1205,14497194144),(1206,136353804820640),(1207,76473561182725833756344492),(1209,120960507797664),(1210,1094477526070542490),(1211,69520355895311878990446726),(1212,106115221528736),(1213,14765596832),(1214,9335169527061367455961),(1215,36573880323514957748928556),(1216,1139547611231781084),(1217,1950121864529895450),(1218,119310837670039),(1219,1094477526070509718),(1220,1094495120471548054),(1221,626468692609219500911581560987),(1222,133605831188693),(1223,1094498968963555482),(1224,136905573990569),(1225,8154384215269987958920),(1226,133605830647955),(1227,98416760938634),(1228,1094498968359362743),(1229,120960037953681),(1230,4612231017210527285304),(1231,4722789871818260496410),(1232,1035943925054292115),(1233,136903627784342),(1234,8634067138824709456076),(1235,15906275496),(1236,1441220604597829664),(1237,1053958323832209555),(1238,1080982672120594589),(1239,13356005721448725102666),(1240,1099011914909311159),(1241,133604756594739),(1242,1121502422638207156),(1243,1396217599444312114),(1244,8966176068551893532811),(1245,1035925232752582790),(1246,27918336094),(1247,576512433309696026),(1248,25569525854),(1249,12766200854575686836250),(1250,824257699399393415),(1251,109412029908202684592807978),(1252,7342742365850772844723108072390698),(1253,4722789852024635015190),(1254,4722911470107442470962),(1255,118761685926023),(1256,106113609965617),(1257,1049444827861950624),(1258,8486475169637500305608),(1259,118211594469465),(1260,1121523865061089449),(1261,9187577558973267239112),(1262,136903963369680),(1263,14765654105),(1264,623996742240588306150480822446),(1265,8486331036855090659496),(1267,15906570445),(1268,4722911475605470642231),(1269,13208413754460270772294),(1270,869295345343209638),(1271,1121529913046130869),(1272,316950433269073898775002185776),(1273,37783212016548400826384464),(1274,139100771745960),(1275,1121530463808970968),(1276,9187564034979104710865),(1277,1080992019110232231),(1278,1711502557166149724),(1279,896342341883292443312474710090),(1280,9298276039463033012434),(1281,1121528814004240556),(1282,986403780672577675),(1283,8486470664938361307336),(1284,101167352135719),(1285,9335147007963584700620),(1286,1117010369292337312),(1287,1085473625149415592),(1288,111229145118632043306876976),(1289,133605830058035),(1290,139104597409992),(1291,21542994014),(1292,98416425255046),(1293,1040450275608510671),(1294,1121516718302814411),(1295,11806425149669825175584),(1296,101167352135815),(1297,1121530462130938039),(1298,563001634830286880),(1299,4612194984015461744688),(1300,38689795678261536532856864),(1301,132504104632497),(1302,1950089428668399638),(1303,284757342233196325944452268046),(1304,133605831123122),(1305,131957302051020),(1306,316950432973840415854866948125),(1307,9187573055923462799573),(1308,4464535439940503601184),(1309,16443654365),(1310,195164521971718),(1311,120410483171473),(1312,13758603409),(1313,1661898639633449068),(1314,6490886100053677720783442755985440),(1315,299615645461891771489036132384),(1316,8458366497383761163935109322858522),(1317,1121524415823511724),(1318,15503900767),(1319,73450877460088965743984778),(1320,990912328639324365),(1321,1121529912576630989),(1322,1040449725516660871),(1323,1878135743378858076),(1324,576529479565557852),(1325,1950129011758137376),(1326,9187559539076595622088),(1327,136902151184556),(1328,576512433712463904),(1329,63145348290971402350547985950191345693),(1330,9187469461035861794970),(1331,1666466560019808338),(1332,284758853980834210783664201807),(1333,69521315274641193637101768),(1334,85222285721734),(1335,972895731106144394),(1337,106114416181405),(1338,37783101318056363772248104),(1339,41377110008942423982986738212496064716),(1340,96723253146716106056540192),(1341,9335151511563212128460),(1342,76473745650166570851860680),(1343,120960977616923),(1344,120960976576587),(1345,1042420776680072601014530097174),(1346,316946806048744554688024018976),(1347,954876934013632654),(1348,12081045672),(1349,104576031423286146071412815),(1350,132503232192657),(1351,15385161086953331720284),(1352,114852565094406983399596124),(1354,8929206035155875692742),(1355,222664862629960),(1356,1139544311555875029),(1359,1085473625417711761),(1360,1040449725516931207),(1361,118207567044679),(1362,1058466873409495179),(1363,76473192009122789901680778),(1364,1040450275608019079),(1365,8929066404872709161106),(1366,968390481809039495),(1367,1396214294534086678),(1368,15200693613226860347424),(1369,8929215044004330766538),(1370,1090000317138518221),(1371,132505916833952),(1372,94909679945352030904270907),(1373,11806479223655571660841),(1374,9298276039463033012307),(1375,103367400792108542938767439),(1377,940931148534689195368192213057),(1378,132505916858528),(1379,1089990971021205705),(1380,1666466566462398514),(1381,9335169527060293624013),(1382,9335169527061703000269),(1383,599233709255209296722970951818),(1384,599233709292125307270466224332),(1385,1094477526137757862),(1386,120960977551443),(1387,1099011913835569335),(1388,1040450275608289415),(1389,9298280542513307295960),(1390,9298280542513911234761),(1391,41875732786451682312077987517155360936),(1392,1139547610493149365),(1393,7505115550093248009750285254524978),(1395,1121529912375042229),(1396,138554908754132),(1397,136901614297260),(1398,1121523315305275561),(1399,136903627743435),(1400,623997044361407791259610415304),(1402,8892393620597372199057),(1403,130306826453197),(1404,9335174031209609765079),(1405,76473745663681218024734920),(1406,73450729886136926427529384),(1407,4206335084795594637352),(1408,100065692762251),(1409,599234011523580212577161568458),(1410,76473745663680668939780273),(1411,1089991520709894349),(1412,9335174029561080512725),(1413,113809252556943),(1414,9187564044322335940742),(1415,1121530462131069129),(1416,13651153627726985224245),(1417,9335169527061300281544),(1418,8929206035155875651785),(1419,16980123816),(1420,1842034374364004401),(1421,13208413748962376736809),(1422,930969599633468175430514532391),(1423,777460801234050365134383431720),(1424,121510599155912),(1425,1094493471136735379),(1426,1121529913046376658),(1427,73753441168080973772538068),(1428,102266796662930),(1429,1094477525197996179),(1430,9335151511563212128465),(1431,12618090910408166268950),(1432,11806479192864816627729),(1433,37783396492985339442823200),(1434,8966090515553747280019),(1435,28413151371721600143802394),(1436,1117012018962530509),(1437,1121529362820833482),(1439,1139547609419407541),(1440,11142099159290017587238),(1441,139104932724896),(1442,9335174027911947329752),(1443,1950089428668301334),(1444,1670898687632924698),(1445,136903761993935),(1446,1121523865061171369),(1447,1135041812513890484),(1448,76171514204269013099806900),(1449,37783396502006285545832488),(1450,104575551798932480008347677),(1451,116009685147786),(1452,972895730904776839),(1453,136351656190009),(1454,1058448728716075162),(1457,1747432393037717551),(1458,14832697501),(1459,118761216082077),(1460,1819489987075645487),(1461,102816485294234),(1462,133605831155925),(1463,73148683047312037668110543),(1464,120960977551507),(1465,120960171901073),(1466,12953387165),(1467,1121529913046163637),(1468,106115422847144),(1469,12953542824),(1470,11585037213481465929757),(1472,7933036814230610911367),(1473,124258908258418),(1474,13651113095330338922551),(1475,16980123706),(1476,986407629500252314),(1477,8620303888645783627377463232553007),(1479,1094495120403939478),(1480,1135012671227527324),(1481,1135012671227568284),(1482,6899906535768877908119),(1483,8966135548799832473746),(1484,69521315270132641979064454),(1485,1094498968963571890),(1486,1094498968963571893),(1487,73450582456316567458594962),(1488,8929066404873044705419),(1489,579422437386256546727319519370),(1490,3947868970543292301326),(1491,968391031765778567),(1492,2176941007070529142798),(1493,1040449725651321031),(1494,599232499111764944048062873734),(1495,31131758528153741401669642),(1496,13651113095330943262802),(1497,8855274904080005603375),(1498,111829918476942290041921591),(1499,75263602093181567148851248),(1500,4722789847626051567654),(1501,11437499272096421175334),(1502,128107534688406),(1503,1121530462130847905),(1504,133055739748507),(1507,599232499111764944048062873743),(1508,3947868971642804027406),(1509,5050921700294099916831578119569564),(1510,599229175598864247485581377675),(1512,1089992620221554834),(1513,995414278797525149),(1514,1860017436120891414),(1515,1139547609486712992),(1516,1121517268058628256),(1517,136903963304096),(1519,9335174031210079281335),(1520,79170139185167),(1521,113259361722383),(1522,1135039056150757441),(1523,136903761969247),(1524,105560699969583),(1525,13577312602188029632529),(1527,129207314784410),(1528,111225898279992691517685777),(1529,4722789847075960176654),(1530,13577366650333306880080),(1531,1441220604597764128),(1532,9298276039463032791218),(1534,995415378779332754),(1535,139104597278893),(1536,833262149740863630),(1537,2596457946922180315549132560752669),(1538,9298276039463032750258),(1539,9150634525731381903510),(1540,15717105647220594439168006),(1541,73146875099735434166681735),(1542,968374537145409671),(1543,9298248963432396005392),(1544,1974499),(1545,9298140916629864972444),(1546,8486321992267675230262),(1548,1135028616763613340),(1549,1135026966354985116),(1550,1121502421899878560),(1551,14362288217),(1552,128651249983597),(1553,14765260889),(1554,972895731106365586),(1555,6494042137350181625991),(1556,14228791441),(1557,1080992019110371495),(1558,9187577558973266985127),(1559,623997044361407791257462669479),(1561,13577348635934797389872),(1562,11806492730053185888288),(1563,945869184734249055),(1564,1974378),(1565,132495110955051),(1566,1974318),(1567,12214345785),(1568,914332989407846546),(1569,111834567592453638510764082),(1570,1139547611097538781),(1571,1139516271391678608),(1572,132505916866772),(1573,869295344739156113),(1574,1103452285839327324),(1575,4908912642396202648349303235002568),(1576,1139547611097571545),(1577,13355929156955920621615),(1578,2089320948200596116642836349575182),(1579,1121524415823773900),(1581,16643727447),(1582,1121523865061171383),(1584,869295345141883040),(1585,134704335896755),(1586,1080981022584717456),(1587,623997044361407792359121993872),(1589,1103483076057931942),(1590,7932924208295196156042),(1591,38690238436167346920636466),(1592,8597218685024632193230),(1593,8929061902373466046630),(1596,132505177284623),(1597,1121514518809747640),(1598,990911229463224480),(1599,118211460300960),(1600,121510733488343),(1601,102265051635847),(1602,13208386729564038815782),(1603,869296445190406312),(1605,1121530461325631671),(1606,108202698242195238399959087),(1607,599232499111769452597506064552),(1608,9298194954321929101383),(1609,12282405014),(1610,101167351849095),(1611,103371053301484930229534799),(1612,75264635363083714307678375),(1614,12953329680),(1615,869283246352506959),(1617,9003105606939359002838),(1618,1080981022718935184),(1620,1099011915244781735),(1621,136904768422069),(1623,7707632599821088320456614069469224),(1625,940910601334199779887437021270),(1626,13355924648408021327914),(1627,1094498968359288949),(1628,9187564022332707479729),(1629,76171477315281164759933111),(1630,139104932995265),(1632,623996742166819330510323900585),(1633,121510599254173),(1635,5111761502371808746430327438917771),(1638,842273747646120104),(1639,1135041812513841332),(1640,309519770608105091763064684594),(1641,9298249016208954138736),(1644,5111783788315420822729688700616904),(1645,113643749955257346237980728),(1646,1099011914909573335),(1647,1094495120471548039),(1649,869297544769044625),(1650,1058466323049701515),(1652,842270998262898835),(1653,1094477526137757831),(1654,6899911046515666509959),(1655,1121515614361501830),(1656,10403111055),(1658,136903225057464),(1659,131951059410991),(1661,8523238036351483216022),(1662,1670904189352304732),(1663,601692661014597149105536589850),(1665,128656685621323),(1666,76171514204269011489185972),(1667,9187568552321285021865),(1668,126457662332999),(1671,1892458),(1672,9298280542513306992820),(1673,11437499272096421175318),(1675,8486430115490425069607),(1676,139101174399144),(1677,1139547611231748280),(1678,8633913996085943459883),(1679,85768014356507),(1681,128646820257835),(1682,1094502817254269129),(1683,1094495120404390089),(1684,1094502817254269082),(1685,233104854622302),(1686,6899911046515666370695),(1687,1121523315305357481),(1688,1121498024188764299),(1689,136355549028417),(1691,972895731106341011),(1692,124806113878154),(1693,37783101309054662545375249),(1694,37783396502000237560561704),(1695,69521278372144197561409710),(1696,824257699600760999),(1697,13208337187768711438383),(1698,16980074664),(1701,1914089222441812010),(1702,1121530463808970936),(1705,129206979223647),(1706,118761148645521),(1708,118757994504337),(1710,8966135553199758000274),(1711,63145347830456800377844449370605707290),(1712,792729753094307879),(1713,1121529912375124149),(1714,120960776306895),(1715,139103053725791),(1716,136905372696736),(1717,4722884448507799199770),(1718,891425031574052344718489354278),(1719,132505984000209),(1720,1121510117407432849),(1721,136904030511321),(1722,1396182408629633046),(1724,1121528812058255520),(1725,136903157973152),(1726,1121517817142968477),(1727,128452980529038364334481425),(1728,136903157612701),(1729,3911169165217732329512),(1730,950361788171845811),(1731,132505916383377),(1732,120960172171409),(1734,139102718066848),(1735,1089998668676251814),(1737,1414189110826254383),(1739,623997044361407791257462661287),(1741,626472924366146514227314466984),(1742,1139544311555612853),(1743,508958439301832736),(1745,12282405030),(1748,136903963279520),(1749,139103053684881),(1750,1121528813198770333),(1752,76169411027718040785748122),(1753,626472924366146531820909822121),(1754,1121529362955043000),(1755,76473745663672971553325268),(1756,9335174031209408135340),(1757,806214708352213018),(1758,38688541105991596820922385),(1761,9150404786067171975200),(1762,1121528813870317752),(1763,75264118642582117221253288),(1764,119857237680263),(1765,869295345343144086),(1766,623997043402050974995499638963),(1767,1121529912375050421),(1768,12550733981),(1769,9150512902143969075257),(1770,936862535504150543),(1771,1121529913448792245),(1772,108203104088588605979025455),(1773,11142914363599129722894),(1774,15975961310911032246286),(1775,133605830860978),(1776,8855491099955487432747),(1778,8855473044873370263623),(1779,9298280515572252205233),(1780,1089973376754573478),(1781,940910601039015841513018720334),(1784,73148129640485127041220768),(1785,8965959893569615552647),(1786,76171514204247570341306537),(1787,9298276039463033053394),(1790,2776772209598979912317127548839037655338778770),(1791,6937153602757642903437406078885910),(1794,9298212957725321977899),(1795,599232500034174211926862971030),(1796,4908912641791702827025147188592790),(1797,76473745663672971553079447),(1798,76473745663680668939780263),(1799,23112760262132732957335903419060965283371364311182),(1800,1094475326778867880),(1802,91282754745903670759350319),(1804,9187564043225643098295),(1805,38689795660254835544285201),(1806,5111783787408652625982233968566452),(1812,1040437629345521831),(1813,8966158057452187615415),(1814,38690238436166247341867100),(1817,1135009372759728284),(1818,986402131471908998),(1820,7342811698354348181614135569932316),(1821,623996742166805818611863011478),(1822,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542921,get4 s2542921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b44288822f0165 0x1d4445580f50eaa 0x1d3c3a581d1099a 0x14dc3a680010ea6) (w 0x1cf4192874310ca 0x129c17f80f58e8e 0xc9665d8cea85ff 0x21942a0854505fd)) (q (w 0x844c380f485ff 0xbfc04080190046 0x1b44117401990ca 0x21942a080188103) (w 0x320a00cc8650a7a 0x230443880f581fe 0x24bc4cc84310b52 0xf4c66f8b9d19ba))) (q (q (w 0x6405f80010006 0xcec5e3839285ff 0x151443182e906b3 0x1448e8307174e) (w 0xeda1c6c019017e 0x12441e483031852 0xc0e49689a50842 0xd9424b80f508bd)) (q (w 0xc0c17388f906d6 0x2fc000846f071a 0x3d625382ff0032 0x14496839f06b1) (w 0xc1c21084a705fe 0xc0e2a28019017e 0x273c21083c91559 0xe3c3a74359925a)))) (q (q (q (w 0x125c3f88638871b 0xe46212838d0212 0xe443a1899b0c71 0xe4470489ce8723) (w 0x1d2c0008753017e 0xd642368c0b0e7a 0x2fc00280f50606 0x3d625382ff0032)) (q (w 0xc0e5c082ad0231 0xc0c2a3829f1819 0xd9424b845f01d6 0xd6417388f906d6) (w 0x6405f800108de 0xc0e07a84a705fe 0x1cf43aa8cf7105d 0xe462ef874f0e9a))) (q (q (w 0x6cc3f084f70add 0x13342ef8831105a 0x1b7c37e86e910f6 0x303c46b43ff91da) (w 0x1bf41ff81d30e3e 0x1f5a1ffc8ed0dbe 0x1bf41ff87d31016 0x2b8a1ffc8ed0dbe)) (q (w 0x10062ef8cd3126a 0x4462ef81110ec5 0xffc3e589390f9d 0x4443a985df0802) (w 0x325412f826103fe 0x2e041c9892700d2 0x4496839f0676 0xee418184a705fe))))) (q (q (q (q (w 0xc1c2108425125e 0xffe2a28019017e 0x1d443a686d111ad 0x23b436f86fd080f) (w 0x9740ff82610802 0x10942a38141181a 0x1d2c0008753017e 0xda407583c68803)) (q (w 0x42424983611852 0xda623682e705c6 0x70416e8a850e85 0x117c1ca82a3037e) (w 0x151c4b589310922 0x9843a784cd06d2 0xac012825f04ba 0xb9c23684010842))) (q (q (w 0xffc3a9874b06b2 0x42ef80f50606 0x129c17f8019017e 0x3d60158420804b) (w 0x189c0ff88dd080d 0x70416e81b504b6 0x320c22f83650ac2 0x1d2c4cd811517c6)) (q (w 0x2b341738ab70756 0x9429b835908da 0x409d8c07024a 0x2fc25382ff111a) (w 0x1f4a181c019000a 0x16cc3a0858302ee 0x22cc3f681b11206 0xb5432a86590fe6)))) (q (q (q (w 0xcac1b285610382 0x1c521b4c3ab0bbe 0x1c7c38d87110bf6 0x320c0898be310c2) (w 0x10943a5836908be 0x11b455b81091892 0xc0c3a1827b05ce 0xd642368acd0ea6)) (q (w 0x301c09280250a6e 0x129c17f888d0276 0x6400080bf000a 0x149c09143038e7a) (w 0xb8c16e828309e2 0xda41548d2c86d3 0x1d521b4c0bf054e 0x11b456687511666))) (q (q (w 0xda43a9874304f6 0x129c17f80010606 0x42462484250756 0xd64173846d156e) (w 0x14e40128019017e 0x13cc12e4025804a 0xf4c25584c90a6a 0x5145508ad90612)) (q (w 0x9600c80bf004a 0xbfe1e9892306b1 0x14c413d87f50369 0x2f8c2128b750e86) (w 0x49409d8421099a 0x1d2c3a787530e7a 0x14f44468e071482 0xd645f789231906)))))) (q (q (q (q (q (w 0xbfc00080050bbe 0xc0e00c80bf004a 0x48c1b4c5211279 0x97c13f82830546) (w 0xa8c1b4427f84ba 0xffe05f825b19da 0xffa1b4c18506d1 0x2fbc13f813b190e)) (q (w 0x2fc17f833f06d2 0x20b213fc0250032 0x24f428789e7084a 0x97c12e82a304c2) (w 0x8f409144018bbe 0x100409d83ff080f 0xda413f874303a2 0x1d3c3a9873d099a))) (q (q (w 0xd645f7833f0e96 0x9417f80010606 0x9429f8019017e 0x9429d80250a66) (w 0x2ab2012c8490033 0x24b44e784210796 0x45c4528b8084ff 0xa0c09182bf0722)) (q (w 0x97c12e821904c2 0x1d2c00087530006 0x1084212839f0032 0x9405f827f060e) (w 0x237c6ce8d1885ff 0x129c17f813b16ea 0x1fea17fc73d0032 0x143c08488f11bc2)))) (q (q (q (w 0x177c42c8a15092e 0x1a403e890f0722 0x9841488165005a 0x97c12e82190ca6) (w 0xe7c49780010ea6 0x1cf41838421084a 0x9405f827f05c6 0x4241c6402d8e86)) (q (w 0x1d0c0168927114a 0x1d4c001873d05fe 0xe7c00c874b0002 0xc1c210842504fe) (w 0xb62a28025017e 0x125c6e481150521 0x167455388590276 0x87c1928987181a))) (q (q (w 0x4001802d19d6 0x24bc1f0891d094e 0xcdc5d38863000a 0x601280bf0032) (w 0x96171851d1429 0x64016c53d066d 0x14dc19b40018002 0x6000801900fb)) (q (w 0x6413fc541066d 0x243406140018002 0x129c2a280010033 0xe4c18784908523) (w 0x117c1e7804b10c6 0x174a17fc347114e 0x1d04288817712ca 0x118c23787550e9e))))) (q (q (q (q (w 0x25540ff800905fe 0x177c39e8673121a 0x129c3a685450002 0x62415242918522) (w 0x14f414888648607 0x31ec174429190ca 0x11b42358a01060f 0x94471a845908de)) (q (w 0xf4c2bf88830002 0x2423688a6861f 0x220c000830f1232 0x171c500430f87a6) (w 0x11744c7892d08de 0xda61e98d291252 0x11b423583070c3d 0x14c0748459090e))) (q (q (w 0x246c128800906d2 0x220c2bf8999061e 0x230a183c3d30002 0x128c13087430212) (w 0x2782187cc7b18ba 0x15ec2c0830f0a7e 0x349423186b301d2 0x11bc23582e90eaa)) (q (w 0x2c8c004834908b2 0x129c491892d0002 0xc3e14883d3060e 0x1acc06982970e81) (w 0xe3629f873c86d3 0x27ac355860306d1 0x15cc12885c50ea6 0xbac24e830f03fe)))) (q (q (q (w 0x1d3c3a58d2519ca 0xd2422c846b05d2 0x1f940008b230012 0x129c491892d083a) (w 0xa4614883d3060e 0xc3e448895f0921 0x31740198c1913f5 0x4142404369822a)) (q (w 0x41408c43ff95de 0xda41ff839300f2 0xc3c4f089dd0932 0x28c42af841910c6) (w 0x2419b85790afe 0x41488849017a 0x7040b5430f894e 0x143c29480b30246))) (q (q (w 0x11c03c83730076 0xcf42bb83930b02 0x105c496855f09d6 0x218c2488425086a) (w 0x113a1b4ce0b1532 0x33dc68f81df0d32 0x1d243a687410e7a 0xcac6ea8ba487ff)) (q (w 0x1cf467b83ff1a3e 0x45c3a4874d0e82 0x215c19b85450a7a 0xe721ffc33710c6) (w 0x2a14216835d0cfe 0x7440428a4711e2 0xffc3a1811904f6 0x215c20d81090772))))))) (q (q (q (q (q (q (w 0x2164496831105fa 0xda4231847f08f6 0x9447058753099a 0x2a646ce821f04aa) (w 0x1514253830f0e7a 0xdd43a585df0a7a 0x405e8009066e 0xda614888490e9e)) (q (w 0x28021cec59b104d 0xffe21b84310abe 0x1d52200c3cb1ac9 0x1004364444f8c66) (w 0xa44424833707fe 0x9ec542440186d2 0xb42534487899a 0x1006148840109d7))) (q (q (w 0x13ce39e81150c65 0x1d0c13d8c2111e1 0x15d42e1875309e6 0xc3c084821f04a2) (w 0x1d2c2a284990e7a 0xda41ff87550e9e 0x10044c688630a7a 0xc3e1488849066e)) (q (w 0x1514290c44f0e79 0x266420d82fd16ce 0x2634431853d061e 0xda43a7833707fe) (w 0x13ac20082911092 0x177c243430f8522 0xffe2cb89da86d3 0x127417588010ea5)))) (q (q (q (w 0x108c21284370b02 0xf5c591857b0afe 0x347c5d244018442 0x1d243a6874119ee) (w 0xe3c3a144878e7a 0x125c08484870582 0x121e39e874f10b2 0x11f41c88261109d)) (q (w 0x1d543a784f3092e 0x1d0c13d83908b37 0x255410c84870b36 0x151403480790ce6) (w 0x10dc20987530726 0xf2c174833d084a 0x1d3c2008009123a 0xa44424830f0e96))) (q (q (w 0x216424844018002 0x151433985208b37 0x166c3a78b670002 0x2124187891d0802) (w 0xa0c3a144018522 0x1cf41308061148e 0x16a4000848304ba 0x1fac09284310432)) (q (w 0x10943fb86df0d46 0x1d4c21182eb0b02 0x125c084841d086e 0x10dc21885a910b2) (w 0x15fc2bb841d0432 0x1d3c48e853d0802 0xa44424830f0e96 0x218c1e5891880c3))))) (q (q (q (q (w 0x13ac0304401873e 0xa44424830f0802 0x8841eb857e80c3 0xa440308336861f) (w 0xa46280874080c3 0x64615282a90321 0x1d2c3a888b50e9d 0x120e45a87b48847)) (q (w 0xcac23784230ea9 0x27c051846108ba 0x109449980c30ea6 0x13ae4248865160e) (w 0x45c0c88c1f0521 0x28c22e846f1432 0x21244848009013e 0x4030874d09d6))) (q (q (w 0x1d4c43285450e7a 0x140628888f08523 0xa44290c74304f6 0x1d543a7874b0ea6) (w 0x27c051845d08de 0x219448481090012 0x1843a684eb1092 0x6443a142918002)) (q (w 0x4241488211129a 0x28644328b071212 0x1d54030874d09d6 0x27c051845d08de) (w 0x1cf442480010012 0x2020c8c8650a8a 0x1d444558423099a 0x1d5410887530e8e)))) (q (q (q (w 0x1174230846f0656 0x25544d0875b014a 0x1844328b070002 0x1d343a7874b1092) (w 0x1b7c20286ce8103 0x1b4411787f71002 0x1d4c26687511156 0x21942a280808423)) (q (w 0x14f400080090322 0x240453d408190ca 0x21945838d67114e 0x2f320c8c0071092) (w 0x2eb2117c00701de 0x1c00085450186 0x2044328347045e 0x1d32040c0611092))) (q (q (w 0x15145d642118422 0x101600080088523 0x2dc448d833b1231 0x11bc20280bd07aa) (w 0x1aaa275c0810002 0x1d0467b888b03be 0x14a409182830e9a 0x26843ad85dd1232)) (q (w 0xaec394873d12aa 0x1840008d890a8a 0xcdc05e891d10b2 0x1d3c3a984cd0102) (w 0x42447841df8e96 0x25f443a850f04f6 0x268410b841d0862 0x42a2873d12aa)))))) (q (q (q (q (q (w 0x2f448e88590e96 0x246210bc753066e 0x1d0a1e6c91d079a 0x1d3c03081df042e) (w 0xf341cf89dd0102 0x2405e891d10b2 0x20400084eb066e 0xf2420a8d6483bf)) (q (w 0xee44eb421788b2 0x27ac5d885af05d6 0x1bd435186fd0fda 0x133424f85df0dde) (w 0xe1e1c3845889d7 0x2dc22cec33b0799 0x78448d859d1902 0x420280bd07aa))) (q (q (w 0x13cc29044058102 0x1d2c000873d0eb6 0xe7c24b85450212 0x1d5419b80bd079a) (w 0x113a290c74f0102 0x1d3c2a2873d0eb6 0xf343a6852108fa 0x20405e8001066e)) (q (w 0x1014000800903be 0x1d4c21b8af0889f 0x24741e682e7089e 0x101419b8009017a) (w 0x204030800103be 0x77c202802c83bf 0x117c077829083bf 0x41a38217842e)))) (q (q (q (w 0x25f21e6c46f000e 0x11bc20a892d15ee 0xf2451988f8880b 0x2b2c227c46f134a) (w 0x148623784050922 0x276408c82c30245 0x4622cecc5d15c2 0x3bc074822b0066)) (q (w 0x27ec1a085a108be 0x16741908a7d13b6 0x2c244ee84951852 0x11bc003852117ce) (w 0x18404081df079a 0x23c15d81188457 0x4dc0dd88290246 0x125c000892b0eb2))) (q (q (w 0x3bc02580e908de 0x14a41b8836b08be 0x113c47c82e30682 0x8ac48d83c908de) (w 0x1840ef83cd0002 0x21dc21041bb8102 0x8ac0dd8be713ba 0x184000846f079a)) (q (w 0x85a0ddc1df0102 0x1c04080610002 0xca210bc1df068e 0x30ca01cc4ed0072) (w 0x1f2c3af871f03a6 0x1bdc37e88ad1016 0x1d5428889130dde 0x1f8c66887de8457))))) (q (q (q (q (w 0x202a115c22b0f9a 0x1f4c3ea87d719fa 0x1f744658ae2879b 0xf3411587db19a6) (w 0x47416382a503fe 0x13403c8039023e 0xe4c1dc8bc100fe 0xba449682fd0836)) (q (w 0x18400085df10c6 0x8ae040846303be 0x3621e6c4eb1521 0x1fc03c811915be) (w 0x242417e84e90726 0x10dc43182e9127e 0xd1c0dd80610456 0x11c4235846d03be))) (q (q (w 0x116203cc081042e 0x105449680d98682 0x22cc45589ae842f 0x177c28885510d86) (w 0x13ae1dc8bb08457 0xcac36184590dfa 0x13342c1822b0aa2 0x1d443a685110bbe)) (q (w 0xc7c5358af08457 0x12441ca822b0ea6 0x13b63aa874f0e96 0x6ec0ef8081042e) (w 0x6ba290c07900c2 0x109421b87530b06 0x246c1dc84ed035f 0x1d3c04080010a42)))) (q (q (q (w 0x1843a881bb0eaa 0x148603c874b0e9a 0x2ec21e6c5830799 0x16862ef85cd107a) (w 0x48c02f818300ad 0x170c08c8d3100ee 0x151c2d085811916 0x12641dc8bc108a6)) (q (w 0xc7c6388bbd09d2 0x24b4238851115b6 0x11ac0ef846d05d2 0x148423183cd0ea6) (w 0x1d543a680610ea2 0x2043a5874f0376 0x4946ed405780f2 0xa0c3668de910f6))) (q (q (w 0xaec26681230aa2 0x167408c8be30ea6 0x12541ca8c290642 0x1cf449682e90922) (w 0x14fc287851f0a3a 0xf240748051127a 0x11bc552845908be 0x1d2c1a480610bbe)) (q (w 0x77c02b853d0e9e 0xa34458405f8102 0x14fc49582170922 0x116422f8051127a) (w 0xd242548001154a 0x77c02b805f00c2 0x9840b940798102 0x1bd435187ed0b62)))))))) (q (q (q (q (q (q (q (w 0x1842ef85cd0dde 0x47c1634173899a 0x9ec46140398072 0x45c20c80388307) (w 0x60c028874308c2 0x5cc287893d030e 0x1d3c3a584990212 0xba4496847108c6)) (q (w 0x6345d6846b08da 0xd2403c853f000e 0x1d443a985830002 0x15c02f875500c2) (w 0x32a01cc08103be 0x160c01c8c29078e 0x1d543a885df0ea6 0x14f439e847108d6))) (q (q (w 0x18402f80790a7e 0xa146fe403980ae 0x6ee2ef89f082e7 0x61c0fdc1fb011d) (w 0x1d82024c049009a 0x154c64786cd04c2 0x24f4663850f0242 0x1d0c08c81d10092)) (q (w 0x248424c810902e6 0xc7c26584e9064e 0x1cf40c6803915b6 0x11c449682e90a7e) (w 0x17c03c846d08d6 0x177c02b83490e9e 0x1c04080610952 0xab4243403983be)))) (q (q (q (w 0x218c21287530232 0xa447078069066e 0x1d0c6c48115055a 0x218c24b8109071e) (w 0x42128431086a 0x1d2c0ef800700c2 0xcdc2a2873d0e9e 0x12601c87530102)) (q (w 0xaec39482bf12dd 0x1c341b4405780c2 0xea41cf80570e86 0x215c2488109072a) (w 0x15143a7874b0092 0xe43a98081066e 0x15e21a8b148093 0xcdc02b88590091))) (q (q (w 0x12603080810072 0x11c154852b06e5 0xa7c4428636808f 0x97409287eb0d4a) (w 0x105c4aa839104c2 0x13cc023839305d6 0xe3c3a18d89022a 0x151424b873d0212)) (q (w 0x10c44968863067a 0x18400085df084a 0xcdc3a581df0102 0x1d543a9874d0e9e) (w 0x106a023c0390092 0x1d441c5858309d6 0x154436186fd066e 0x13342ef8491072a))))) (q (q (q (q (w 0x18404080470a22 0x1243aa874b0ea6 0x11e01c874d0e9e 0x11c3aa84630799) (w 0x1d2c04087530092 0x1d3403087510e9e 0x2c24431859a808f 0xfc44ab89dc8093)) (q (w 0x276c0248af107f2 0xcdc02b8047086e 0x14f403080390102 0x154201cc039066e) (w 0x11e2ef84fd0d62 0x177c28888c71761 0x11bc0d1897c80bf 0x1845b7852c80c3))) (q (q (w 0x1e6583846f12fa 0x20617383651565 0xe20b9c31f076d 0x63643281878a6e) (w 0x2e620efc2530b8d 0x3bc22f4253817a 0x24b45d6828d8682 0x94c0048491042e)) (q (w 0x304418385390002 0x6340c383370072 0x66406a8204842f 0x207402d8d9318a6) (w 0x21ec30886031166 0x4c409486f90dde 0x1d0438585fb0ba2 0x45c5f187450e4a)))) (q (q (q (w 0xfc2ef81830e86 0x1cf400082530012 0x1d343a5849f0a72 0x1d542c181090a66) (w 0xe460883070ea2 0x16e0c3818d066e 0xa940ff88cb11ad 0x7dc08c40d58bbe)) (q (w 0x33f45d841318ac2 0x35402a84610772 0x1d4c2c1805b01de 0x24b4174849915ba) (w 0x11b423584710eaa 0x1d4410b846308de 0x14cc608874d060e 0x94c004874b0072))) (q (q (w 0x40c3818d066e 0x259c4968a6a80b7 0xebc0c68187066e 0xe601c805b0756) (w 0x356432805b8a82 0x2940e581c71c75 0x14c00480bd01da 0x41e9845d08b2)) (q (w 0x48a0c1c0d50072 0x18415d82ad0c26 0x4540c184910072 0xf5447a4187892e) (w 0x18e20c6c28d0012 0x1cf429d8117030e 0x63424b80390a86 0x35402d8491125a)))))) (q (q (q (q (q (w 0x4f409141878002 0x10541e987591926 0xe42ee8af70a52 0x354248892d031a) (w 0x3940c141c78002 0x16343a8813507a6 0x135c0e387550b06 0x16cc2da858109b2)) (q (w 0x1fcc45987ed115a 0xb5432a86590cb6 0x61c3a181d104f6 0x124424b84250212) (w 0x12b400082430bbe 0x1d4c3a7844101aa 0x14ec3a685430e7a 0x28240db40e58072))) (q (q (w 0x18e4152816d05b2 0x1d0a09ac11717c6 0x202c0ff81350f3a 0x1bbc32e887b0dfa) (w 0xee45e08a910df2 0xc043f2841b0ea2 0xe4084848b05d2 0x118c3a6874f01aa)) (q (w 0x11bc3aa846b08da 0x3644d2413580b6 0x126409a873c81b3 0x24b401c85430a76) (w 0x1d4c07280d508da 0x137c3f28ada81cb 0x11b423582e90602 0x39421b89dd08de)))) (q (q (q (w 0x16c19b80d50072 0x39629a803881ab 0xd2422c40d581aa 0xc842644135934a) (w 0x6d41db81250602 0x1b343a0887b051a 0x2f8c0e98555102a 0x14441e48c290e16)) (q (w 0x1cf43a684ab01b2 0x7842a180090a76 0xe5401c85df091e 0x419b886501aa) (w 0x60e3aa80e50e9e 0x24b4614818d0c71 0x125429d873d0862 0x39406a80390a86))) (q (q (w 0x60c000833710ca 0x143c2ce88f88307 0x177c2ab85550996 0x30a438581d3072a) (w 0x78400480d90792 0x406a853b091e 0x150c39e80e50e9e 0xe443283370306)) (q (w 0x113c5768d44830f 0x21ec40d8741051a 0x2f8c0e981870d9a 0x3641e48c290e16) (w 0x35424781e10012 0x1d34072874f0002 0x60c2a1873d0a76 0x61e01c8865066e))))) (q (q (q (q (w 0x10dc496836b12f9 0x60c0c38495038f 0x7820c1c86501aa 0x14c1b08009125a) (w 0x60c1e9845d08b2 0x419b886501aa 0x74c3628d0e8003 0x150c3a887530e7a)) (q (w 0xba43858d27063e 0x11b423587551852 0x1d3c000846308de 0xe5401c8865066e) (w 0x218a000c0e501aa 0x16c00040398792 0x2e8a02dc73f0003 0x116a06ac007013e))) (q (q (w 0x309404f80d506c2 0x3564328001083a 0x15440aa81d70671 0x22b447b86ef123e) (w 0xee42b786d50dfa 0x177c08b870b01aa 0xe543a0805b0416 0x123c3a6849f0a22)) (q (w 0x16041d889da81ab 0x1edc637870b0ea6 0x42406a87431022 0x16c10588650bbe) (w 0x1d3c28883950e82 0x3563a6874b093e 0x39626581250991 0x6342a981b50612)))) (q (q (q (w 0x1c2c5f1863903a6 0x1cf450f8743022e 0x197443d88ad0a86 0x14442d986e90dce) (w 0x10942ef87550b06 0x21941388109125a 0x1d3c3a6805b0ea6 0x61e08b87428307)) (q (w 0x217c32a8e15143e 0x5dc472864d0c8e 0x1d3c084805b0526 0x8c00e81fa8397) (w 0x20b426584c9027e 0xab43a1811903a2 0x72c3a0818d01d6 0x104c06985430e7a))) (q (q (w 0xd9457b837108be 0x60c03088f90a1e 0x1d3425585350e9e 0x109424b87510bbe) (w 0x1244138892d0862 0x16c43289dd0ea6 0x236439e401d8a76 0xcac00585030a72)) (q (w 0xee43a08459031a 0x2ec4100820b041a 0x22cc37e8b1b11ae 0x160c2d986df0d46) (w 0x10942ef8acd0eaa 0x1d4c2488271125a 0x127c02d886513ba 0x1863a587510e9a))))))) (q (q (q (q (q (q (w 0xc4c1bb83e705c1 0x8ac1e681af116a 0x54496835107fa 0x1b7c35184b713d6) (w 0x2194138842511da 0x1d3424f84cd00b6 0xc4c2c2413f8ea2 0x13f42a88bb106f6)) (q (w 0x23e461b850f0772 0x5409f8755080a 0x22b44f584b705d6 0x1b9c35188b30dfa) (w 0x1d3c26688ed0dbe 0x177c3a6849f00c2 0x10c421283fd0ea2 0x1244138892d06a2))) (q (q (w 0x16c43289dd0ea6 0x1d0a00ac01d0e96 0x14fc39e8a4708ce 0x1d3c47686e7115a) (w 0x1d2c00a8b130a66 0x10d40848271003a 0x124424b84250862 0x27743a9805b0bbe)) (q (w 0x24e43aa401590ca 0x9c422c897d0772 0x24b43a9880f06d6 0x177c21284370862) (w 0x7602d875110ca 0xf92030ca511349 0x259c2e480d50c72 0x219403083c91852)))) (q (q (q (w 0x279c22740d58526 0x74c5d4413f91f2 0x82c385817717c6 0x34c47d418380b6) (w 0x344a0e5c36108be 0x20ac67a80b104c2 0x191430181cb05d2 0x1d2c24f856f0dae)) (q (w 0x4fc0c1873d0a86 0x7424a80d50eaa 0x1d3402d87510416 0x259c3a78c290772) (w 0x5443280610792 0x1cf46bf86e681ab 0x160c13885430b66 0x10dc0d787530e96))) (q (q (w 0x16c43285df084a 0x247a09fc74f0772 0x150c39e81d31486 0xe542ef87530b06) (w 0x1d3c2888c290e16 0x3024392418392ce 0x2f8c0e9808b0112 0x1824100820d0e7a)) (q (w 0x1b343638a830a86 0x2aa42a880eb0162 0x634265845f0016 0x60c0b98c6706c2) (w 0x4fc24a84ed0212 0x1d442ef85c90a22 0xee43a6839500b6 0x30a438589670e9e))))) (q (q (q (q (w 0x5443280610792 0x18fa044c0d50e82 0xab4623408b855a 0x71c24a8c29027f) (w 0x1d0a0c1c865002a 0x60c3aa418d855a 0xf2406a87410112 0x22600a886500c2)) (q (w 0x1cf443d8be3020d 0x16cc0b6818b0dd2 0x1d3c385893d0e82 0xdac105858304e2) (w 0x203c3a989671852 0x10dc218892d003a 0x1d4443285df084a 0x76044801500b6))) (q (q (w 0x35622e813514d9 0x259c1e489cf083a 0x352083c8650756 0x21944e7841d1246) (w 0x4d60b6893c81ab 0x60e1b089e7117a 0x9220d7c27100b5 0x21f42d841cb8162)) (q (w 0x2f8c0e984cd025e 0x14fc29d873d0e96 0x177c3a98583035e 0x41c3a7805b0ea2) (w 0x3541e48c290e16 0x544328089003a 0x7de0ee886a83c3 0x78418f853b15e1)))) (q (q (q (w 0x7408380d50792 0x1724044801510ca 0x13342c38d82803b 0x15b42b7815503ae) (w 0x22b446e85550aa2 0x2c468986410c7a 0x2c4c0d7850f1056 0xe542ef875311f2)) (q (w 0x30a4385886509ea 0x7863a8805b0416 0x60e4f388ef0305 0x98468985811191) (w 0xc8467a80b10b7e 0x7840c182e91056 0x1d3c02d87510416 0x3541e483b9020e))) (q (q (w 0x5400e8755038e 0x6320c1c8650112 0x1d2c0e9812f10da 0x2c429f853b0e7a) (w 0x2a9449d800906b2 0x30a438581830e82 0x4243a783d50792 0x71c24a810701aa)) (q (w 0x54044801d0eaa 0x5602d88650bbe 0x309200ec33b1259 0x74c0594089813e) (w 0x1db4585870f0a22 0x1f02059c76f0ee6 0x160c3fb86df0d46 0x1d2c09787510e96)))))) (q (q (q (q (q (w 0x1504000874f0166 0x151408887530eaa 0x2dc422c84130726 0x27742a08425003a) (w 0x3c2059c0150a6e 0x22a083c29301fe 0x12c08387411616 0x116422f84130726)) (q (w 0x2cc24b801d16e2 0x22e00a853d002a 0x422e80890839 0x22e04584908113) (w 0x15043a582110905 0x1d4c21285370e9e 0x1d343aa8b071266 0x116419580150116))) (q (q (w 0x150429b84228167 0x2cc1f68ab30656 0x2c1c4998753084a 0x22c3a68755002a) (w 0x546a98b028167 0x2cc29b8078820f 0x22c5838933020e 0x11a045c491002a)) (q (w 0xe1a023c511093e 0x54045839f125a 0xe600a808b0072 0x52059c38908b1) (w 0xd1c11741078a82 0x11c540805e8223 0xe5410884cd0f6a 0x5404583a70e9e)))) (q (q (q (w 0x1d343a983990eaa 0x41c3a540478072 0x14f400a4047808e 0x2cc0454047808e) (w 0x2404302405f802a 0xe8c083805f07a2 0x22c5a58863074e 0x11e0238039002a)) (q (w 0x4543a180b703ed 0x9c4201405f8212 0x3c404e83fb0b02 0x1d043a8820b00be) (w 0x218c3a7805b0e8e 0x215c3a983a90e16 0x11c04583a700f2 0x4fc22e80150072))) (q (q (w 0x64403c88570752 0x22c1d380470072 0xe7c53d83f1002a 0x11c04583a710c6) (w 0xe600a853d002a 0x11c01c853d14f9 0x22c1d383a3073e 0xe603e8015802a)) (q (w 0x2e2c023c5450e79 0x160c19b87f70dce 0x127c3a784cd0a22 0x15044ef87510e96) (w 0x1d343a983370072 0x2c7446b4039802a 0x1a8c37e87ed096e 0x127c2a886c30d8e))))) (q (q (q (q (w 0x1504288874b099a 0xe41ca83a70e9e 0x16c19b85df0e9a 0x543a887530b06) (w 0xe600a8755005a 0x255a02fc0210181 0xc7c13f860507e2 0xcdc424843710c6)) (q (w 0xe421b89dd1216 0xe600a83371092 0x1a8c25b812f008d 0x1d3c47684cd0dbe) (w 0x15043a5849f0a6e 0x1d442488425035e 0x1d4c3a6805b066e 0x5442489dd002a))) (q (q (w 0x82c09f874080f3 0x16c436f86fd11ae 0x16c2ef8a7b0b02 0x24b442b81af0752) (w 0x1d443a68039073e 0x21242a0874b099a 0x1e41d3874f0ea6 0x122045c015066e)) (q (w 0xe7c496808b04fe 0x212403c83a70746 0x14f400a8039066e 0x295200ac015066e) (w 0x29412480090162 0x16cc2c0857b03fe 0x1ae435a86450fda 0x16c13884250bbe)))) (q (q (q (w 0x26bc29a874e8073 0x1164029832b0072 0x22400a83d308ba 0xb9c500849d094e) (w 0x1d343a98755134a 0x22201cc01507a6 0xf4c22c8039003a 0x1e65268039802a)) (q (w 0x42467b88f1030d 0x11c044c74f035e 0x14dc3a785111062 0x125c0d780790e96) (w 0x1d543a9874d10ca 0x2ca03cc4250072 0x1e4045c863079e 0x1e601c8865002a))) (q (q (w 0x1e400a808b0921 0x140a01cc03910ca 0x1d0439e807982ee 0x22cc15688d5093a) (w 0x265c36f87431736 0x160407f85b310d2 0x17742128109035e 0x18457b8491092e)) (q (w 0x177c3a68753134a 0x1164029832b0072 0x252400a83d308ba 0x22e00a83d308b2) (w 0x22c04ec53710c9 0x33dc03489528167 0x1d0c17581170726 0x13340978a470ffe))))))))) (q (q (q (q (q (q (q (w 0x15042a2874b0e7a 0x42402d88650bbe 0x1d1a083c74f035e 0x60e125813f816e) (w 0x15143a5873d025e 0x16cc37486450a82 0x41c19d8a7b0b02 0x16c43285df0166)) (q (w 0x125c0d78491084a 0x2ce04587530072 0x218a083c0ff132d 0x6361d3839f1416) (w 0xe404588650166 0xe1c0304039802a 0xf4c030c43713ba 0x219400182fe8117))) (q (q (w 0x2ce00a80390116 0x22b406680870aa9 0x1a3434480ab0c1a 0x994137840d11b2) (w 0x6d43a38725016e 0x2ae02d85df0362 0x132c2e085810b9d 0x221435384b9019b)) (q (w 0x45405586270c52 0x4bc1dc81090bbe 0x24005805b0e7a 0x2e130874d0a22) (w 0x221436180cd0aa5 0x1a40da86270fe6 0x33dc00582eb0726 0x9ac3a181170e16)))) (q (q (q (w 0x4bc43285df04c2 0x1d3c288805b0e7a 0x21c0da400b8e9a 0x45c3858cf70aaa) (w 0x195406888170e86 0x219c456885f0c16 0x2c12586410c86 0x4243a685df0a22)) (q (w 0x4fc39e812f0e9e 0x41c448400b80b6 0x129c059800b0eaa 0x14dc2a085450e96) (w 0x109450e8b7108b2 0x21945ed849114ca 0x2e01c80150116 0x2d2c2cb85410c09))) (q (q (w 0x2c1d383a310c6 0x5401c808b10ca 0x248c49680d48017 0x2c00a83d3101a) (w 0xe429e88648073 0xe613f800b8016 0x33dc61984f70361 0xe3c25b8743022e)) (q (w 0x22b42a2873d025e 0x1b7c373887b0d46 0x1d2c47684cd0dd2 0x42429b874f0072) (w 0x10943a68337092e 0x21244ee875304e2 0xe6248800b00b6 0x9242d881ff196d))))) (q (q (q (q (w 0x19143f681af0bbe 0x13342a886cd0d8e 0x129c1ff85110ea6 0x2c450d87550e96) (w 0x1d3c49683cb1416 0xe8c1cf88630802 0x1d3401c8395074e 0x212402d83370bbe)) (q (w 0xcdc29e80150016 0x16843a5400b8016 0xee42c084df0a22 0x31ec2e185c70e9e) (w 0x118c0d7875315ba 0x9843aa87510016 0x92c07285b0802b 0x1be437a86450fda))) (q (q (w 0x1d3c2108a910162 0x118c2ef85350602 0x160c3a6805b0016 0x4bc39e40398eaa) (w 0x2c417588eb0a72 0x24b402d831b0836 0x21e3a5800b08da 0x1d0c045c11717c5)) (q (w 0x1cf416a812f036a 0x132c2b085390382 0x197443d86df0b62 0x168436b86fd0a1e) (w 0x1d3c04383b91762 0x16c23185df079a 0x11b449684990212 0x2c23787550b06)))) (q (q (q (w 0xe43a6874b093e 0x24b423582e908de 0x2efa043c00b08da 0x1d2c1dc85a10b02) (w 0x1d3c26f8c710a22 0x21c3a98add127e 0x1d4423180010932 0x1d3400a84ab0eaa)) (q (w 0x11b4496846b05d2 0x170a00ac00b08de 0x6bc3a9808795d2 0x11ac236892d08de) (w 0x1faa055c2610016 0x1cf4097824b0f4e 0x1b7c32286a30a7e 0x1d3c26685b10dd2))) (q (q (w 0x177c29d874b0a66 0x54236892d00b6 0x11bc3aa85830156 0x185a059c7510016) (w 0x16c09781b70116 0x1c2c0e9894e8117 0x1d0c28681170a1e 0x1954045881702da)) (q (w 0x92c320886710be 0x2c429f873d025e 0x2ef43a584a908a6 0x24fc3a784df18e2) (w 0x424059875315ba 0x1d5402d84630932 0x11b4174892d08de 0x2ac00a800b08d6)))))) (q (q (q (q (q (w 0x114c02f8392802b 0xbf448e841b07aa 0x3204005408b85d2 0x11b4000808a8157) (w 0x2c00a80ab08d6 0x2e6c0508c24802b 0x11b4496831b0002 0x3044045c00b07a6)) (q (w 0x26cc2d840ab802a 0x1a8c32286df0492 0x6bc26689eb0d56 0x1cf2059c05b0bbe) (w 0x23ac09780cd91aa 0x2cc3a98c7b04c2 0x22c24e80ab0e9e 0xbac02d831b0162))) (q (q (w 0x24b43f283010e96 0x2c235846d05d2 0xe200ac01507a6 0xe629d87510956) (w 0x1914045c8e30e79 0x1d342d886e90a7e 0xe43a583cd099a 0x2c43a9858304e2)) (q (w 0x118c2ef882b063e 0x1d5402d87510912 0xba44b3874f08de 0x54005846b08da) (w 0xe469382e88073 0x2c235846d002a 0x144429b874e802b 0x16cc37088850b9a)))) (q (q (q (w 0x109429e82710e9a 0x1d5402d84630bbe 0x54005886508de 0x27600a809c8073) (w 0x1d343708511151d 0x1d2c266853d0b62 0x1d5443284630bbe 0x1d3c005846f0732)) (q (w 0x2740d78541002a 0x21a055c01510ca 0x11b405587531266 0x21e005846f08d6) (w 0x33dc09f8bd5129d 0x25340978743022e 0x21c13085450e7a 0x1d2c29e874d0a22))) (q (q (w 0x12643a784df0212 0x1d4c4998add127e 0x1d5402d84630156 0xba4432885508de) (w 0x54005846b08da 0x23b42f88578810f 0x1d3c2a0874b094e 0x4fc29e85810a6e)) (q (w 0x219402d84250072 0x543a981af010e 0x2ae00a8a4c8073 0x1b0c24c80891865) (w 0x1cf409787eb0d46 0x215402d82eb0a8a 0x1d3c3a5800b10ca 0x4bc37240b3802a))))) (q (q (q (q (w 0x1a424c873d0112 0x114c05983930a8a 0x1d2c25384cd1402 0x177c3a685110156) (w 0x11bc3aa805b08d6 0x21c432800b10aa 0x2743a780390ea6 0x54432853d002a)) (q (w 0x4fc2a2808a8073 0x16042e686f90c8a 0x177c2e385bf04c2 0x11bc3aa805b08c6) (w 0xe449985410e96 0x54432800b08da 0x22e312894e8113 0x27667b81d1030d))) (q (q (w 0x1d3c42a89330932 0x2c23680390a6e 0x5443285450e7a 0x2ce22983928157) (w 0x22c2c080690aee 0x1cf409780ab0376 0x224265831d0a8a 0x14dc3a78511094e)) (q (w 0x1d5402d84630e9a 0x24cc2a0874b08de 0x11b417480870072 0x2194005885508d6) (w 0x54432853d002a 0x1d2a01cc07d002b 0xe43a78541079a 0x1d443a984630e9a)))) (q (q (q (w 0xcdc02b88590eaa 0x15e00a800b1092 0xb602b80150059 0x91a02bc5df11a1) (w 0x33dc0ff85531296 0x1d0c2c081170af2 0x4240d7850100ae 0xb400584630bbe)) (q (w 0x16c0978753099a 0x8ca02bc74f0a22 0x15c24c842504e2 0x1d4c3a7805b0bbe) (w 0x45c67b85fc80af 0x219c32a88170e86 0x2c408481af0496 0x216421a891d10ae))) (q (q (w 0x1cf409780570eaa 0x15042a2874b094e 0xcdc00580390e9e 0x1d34424875300b6) (w 0x6bc5164039802a 0x15f42a881ff0d9a 0x14443a584a7099a 0xfe405887551436)) (q (w 0x100442b874f0796 0x123424483a710c6 0x177c3a68039072a 0x1d4c02d83370016) (w 0x14f400a8849005a 0x1812016c015066e 0x2740da403999b2 0x15e3a7805b025e))))))) (q (q (q (q (q (q (w 0x98440b82d90e85 0xbac25c84cb0b8e 0x1a8c02b80690726 0x1bbc1b1865d10f6) (w 0x4bc2e682e90df2 0x1cf4288858107f2 0x15143a786050e96 0x177c3a685370a82)) (q (w 0x42402d833708c6 0xb442484370932 0x5400588590eaa 0x15e00a83370a7a) (w 0x841c9853d069d 0x2cd448e80c10006 0x15c17182fd162a 0xb421b83370002))) (q (q (w 0x1812000c0151092 0x218c1f783f91436 0x10dc00083a70746 0x544248337005a) (w 0x1c42c440018016 0x24b41e989228017 0x269200ac4311626 0x1c22016c2e7079e)) (q (w 0x1f9202bc10d021e 0x2b4018405b9756 0x15e2018c0cf01a2 0x1f62e189910bfe) (w 0x10dc51b83cb10a1 0x22618c841a810f 0xb7a045c3610699 0x43fc409d9172)))) (q (q (q (w 0x2b648b87668157 0x33e2f485e30fb9 0x370a068c73b0f89 0x179460140d58002) (w 0x1d34392874f0a22 0x39600087490e8a 0x41e2f185e50fb5 0x1d243a286f30e99)) (q (w 0x6461dc86f2830f 0x20620d7c3b9030d 0x451241bb8002 0xcc468f8b3683c3) (w 0x36c59b41f78002 0x27a439341fb8002 0x7ea102c0010e72 0x1bc43df41fb8662))) (q (q (w 0x1bc2108c001020e 0x33fa10bc0010bca 0x7da115c0011b76 0x22dc3a641f782ee) (w 0xee422586990c06 0x306468f853513aa 0x429c873d08c6 0x1c2a117c5330e92)) (q (w 0x1d0c0bb85e71b7a 0x44c3a287550e9a 0x126439e8109022a 0x14cc23c89670a72) (w 0x7d460e422f845e 0x40978bf28467 0x61c4c68abc84a7 0x297c6e7427f894e))))) (q (q (q (q (w 0x2752148c1ef1456 0x13944ec42e1835e 0x1cd410b873285ff 0x1d3c10b874c860f) (w 0xc7e117830988c6 0x1d3a193c0db0455 0x347c1154337845e 0x8bc08384630457)) (q (w 0x2d941888a748673 0x163c2c687431576 0x197423185d30ba2 0x44de88850bc2) (w 0x8bc08383370672 0xd661d88498867b 0x1ff219ec33d0ea5 0xcb42c68271085a))) (q (q (w 0xee4225844701ba 0xc6438e841b00de 0x1dc41748c290622 0x1a441ca87a50f92) (w 0x440c867b137a 0x1634133811a86d3 0x17d4196851903b6 0x133403785510aae)) (q (w 0x1cfc38580df01ba 0x112c223874b0e8a 0xec418c841b0772 0x1b7c1b48b650622) (w 0x1fe4348867b0d86 0xe5429d89bd1032 0x11e423e81150932 0x1ac18f84630672)))) (q (q (q (w 0x41178107067a 0x16fa037c7490ea6 0x37623c847d18ae 0x221418385d10b02) (w 0x8bc23189bd064e 0x37e29d800100de 0x118c60c89fd0c09 0xb440848d8083b7)) (q (w 0x16fc3a182610642 0x19742e885810b86 0x44de88850bc2 0x221423181db16ca) (w 0x8bc06f8001137a 0x150c0a340df80de 0x137c18085710b8e 0x76e06e8b650d5e))) (q (q (w 0x347c428884d0c09 0x99e00084631832 0xc7e2f285e70f29 0x51a06fc22f01be) (w 0x137c1808cf50ae2 0x8bc29d80e4828f 0x1abc0a3849881cb 0x11f408a8b6501ba)) (q (w 0x37c2a180e508f2 0x12fc2bb40dd80de 0x340c22340e58b7e 0xcb6610874e828f) (w 0x126467a82bd14bd 0x37c133811516ca 0x1be11780dd00de 0x307206ec1151b01)))))) (q (q (q (q (q (w 0xcda06fc28b0c76 0x106a037c06f0bca 0xfbc1fc822f81ca 0x1be037874884cf) (w 0xcde379853b0fad 0x1f8a037c06f0ea9 0x225411540cf819e 0x434530422b886e)) (q (w 0x1f0c3c7872f04f6 0x10dc44a84630456 0x1bc661800100de 0x41c19383068457) (w 0x14d410843078a6a 0x118c29d83070f7a 0xc9a108c06f086e 0x1e7c3d4872b0bc6))) (q (q (w 0x1ccc28a8e38860f 0x14e4299897f0e7a 0x16cc39a858f0b1a 0x23fc36f8271099a) (w 0x1ce43988727040a 0x1ac19389bd0ff2 0x7ec3ea42058002 0x14e429988e10e72)) (q (w 0xa4c10281070bc6 0x14543de4205860e 0x134c3df88530a66 0x233c2c7858d09aa) (w 0x9c42e985d10b6a 0x1fe43b588850dbe 0x1eec2f1806b137a 0x8441a882050f86)))) (q (q (q (w 0x10dc1158cc3125a 0x4037842508c6 0x816545874c80df 0x23f2108c1e51839) (w 0xcc44d7422b8a22 0x6460c88a00860f 0xf1a037c06f0ea9 0x17ac3d4433986b2)) (q (w 0x17ac3c7433d8f16 0x34cc3ca43698f86 0x2842bf43719142 0x8121bdc41d172e) (w 0x1bac3a942058002 0x42f0865d0e86 0x11fc0374387912e 0xe2e05f86228713))) (q (q (w 0x424037833910b1 0xce6037847f070e 0x1f21c7c1d1059d 0x2ef4253857904a2) (w 0x16fc30e885909be 0xe4603783390b2a 0x1d3c34c85ed14b5 0x468f844b0e86)) (q (w 0xc845a181090e92 0x16fc231885909c6 0xee430e82610b2a 0xe4429d8c7108fe) (w 0x1bc19c85950b7e 0x1d340bb829a8673 0x347c22586990c06 0x7fc1dc87490002))))) (q (q (q (q (w 0x14d425385790aee 0xe4623185390e7a 0x1ada1ccc85900dd 0x17a43d243cd82ee) (w 0x17a43e843fb8f52 0x17a43df43fd8faa 0x28406044038f86 0x30620e89cf0af6)) (q (w 0x1d240008d1f133d 0x10142f48752880b 0x3063a780c10772 0xb8c2bb86af094d) (w 0xf3439e440d85ca 0x21bc2bc8961093a 0x347c10286990c06 0xff420683b90806))) (q (q (w 0xe64060806b07f6 0x419c84630722 0x1d3a060c95f0712 0x1582102c7530bd2) (w 0x2842bd438983de 0x45c0658c250b02 0x1abc18c84990212 0xd62065c41d0836)) (q (w 0xee42024359822e 0x11dc42c82050196 0x14fc39e846308f6 0x1bc19c80c10a66) (w 0x1d3c4f5874a8197 0x11fc06543918ea6 0x14cc10240cb80de 0x304065806b0733)))) (q (q (q (w 0x2c5a060c0010672 0x304065c5951322 0x2162060c06f0672 0x2d6c16a4339886a) (w 0xe262928388879b 0x1be03783390181 0x3060918619094d 0x1e6a1fec1f31839)) (q (w 0x100e44a87e30bd6 0x10164d8821f13c1 0x100c231853505c1 0x6bc50042e19832) (w 0xfd429a81af894e 0xb86201846305c2 0x195c442832d0ba5 0x1d0c3a781d105a6))) (q (q (w 0x150c39e87550806 0x1c92170c2e108c6 0xb841fac743021a 0x6be2318403035e) (w 0xb8600089c11bd5 0x1bcc47f858113fd 0x103619889bd1c5a 0x10c420d84c513a9)) (q (w 0x30640d783ef131a 0x104e0378740835f 0x19ca20bc3ef140d 0xb4207ac98701ea) (w 0x100c3a1842396b6 0x42420185e10cba 0x42d8002 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95),(5,37783101309046414865981457),(10,76473708734152178757460168),(11,130868802688602808906743815),(12,601708380666214847032486715526),(14,986407629835854027),(18,139104597401805),(22,8966171583096624423118),(24,46524764912514075155380630838503981073),(25,1121502422369714342),(26,62870636635062723996123271),(28,623997044361407791259945992392),(35,1695790),(36,76473745650164371560194248),(43,85771571175457),(45,73450766923757856256327884),(47,100065692762255),(48,9187532511981139058898),(50,544755278406032920444406988938),(53,1116998822741934174),(55,8966113035201688485947),(60,13355924648406880313391),(62,75264635376617605148704950),(64,8929291605748087439565),(67,75264598474116210959696072),(68,972895731106586825),(69,1053957225595887754),(74,72846488431829688939323532),(78,623996740321928747607938826396),(85,3383424),(86,1116998272918487097),(89,66801232157986431163744398),(90,9298276011972355948638),(96,75264635336085756714582188),(98,14362787991),(99,842273747645841542),(101,1139547611231617217),(102,1859630),(103,1135043461646393468),(104,9298140883638609731611),(106,1116992771736477728),(107,10478165015062670188563),(108,8634067138824709456011),(110,136903157883037),(111,1121515067424448672),(112,2139948428184489377798),(113,102814874558598),(114,75264635376620353927921863),(122,601708380297284471357550477462),(126,120410483466397),(131,136355549028477),(136,8929210537655454359691),(141,222104838832168),(152,596758434119136660110869536924),(154,1090000867967975467),(156,788223404620783751),(159,14361747479),(161,1040432681274720431),(163,104580717400685126141829202),(165,55012618834602977764950150),(180,15637487750),(185,623997044361407779714067169424),(189,13355924648406880313355),(190,17531343052985563827470346),(191,32038452888361113923944458),(193,1396233535987572774),(195,8634058124473125273682),(198,1139544312092696783),(200,41875712506513726834234108301695213647),(207,139102919458976),(210,138554573168781),(215,41875712506516145018320114234559037596),(221,3506304),(226,13208765039629923311714),(227,9335142493367700218065),(229,1396198901371297842),(230,940872213068905544127873450024),(237,5050921699991979146897612246450333),(239,9187523502580444749975),(240,68723839205408),(243,98967926202513),(248,8892195431974849224860),(251,47152054982583510456819759),(253,32342160285471893740666909),(254,72542670448848202592682128),(257,114852675792889122365546525),(258,16644964481),(260,11437247068317056942099),(264,1121502421832769696),(265,282275719203508000156018958354),(267,68727060914268),(277,896306371543924372040243961903),(279,75264635376620353927962834),(281,1121528811319795872),(282,15975402816179129434141),(283,9187577560622870315190),(297,4722830383870988599310),(307,75264598429083513422274773),(313,1441222253865246752),(315,594277112914858664786458435626),(318,73450730016758360065032392),(319,41875712506516145350375020009479995484),(326,990912328303599755),(328,9187573055922455978161),(368,76171182126832589684310094),(376,1925198),(381,1878064824006098994),(383,1121528812863414441),(385,842270998598467723),(386,1040450275608486038),(387,109412398870107956041179215),(388,131957100617853),(391,1094498968694874259),(397,995413729243398294),(399,131954281291901),(402,76171477315281164759916679),(403,73446966471072129072193565),(406,131957099831405),(411,623991599988839383191079501903),(412,139103053750487),(414,1117005970171502670),(426,1630361895557636173),(428,118760746262673),(431,198465338834984),(436,1117012567241269338),(440,136355549544577),(445,73450582442805770187129014),(451,16644571168),(452,9335137996364538454189),(453,972895730502393991),(454,1925166),(455,11806492730053185962031),(456,13208985781440458014790),(460,16644923521),(461,11142887365099632590862),(462,1139544310817661106),(464,116562259992721),(466,11142297321521979711530),(477,34759827421229969580310534),(481,136355616063594),(483,10470162465),(486,96723215973956399202172960),(498,1892398),(506,12886179873),(509,1117024662808698958),(510,1121502421430042769),(511,75264598469620857803808968),(512,1094492920978464918),(513,138555109671041),(514,5111781311830436557243762615967918),(515,12416549032),(518,4928942484120514279424219656446031),(521,8966113035201688486074),(523,8486497687635838484680),(527,972895731106103367),(529,11807033199945849511968),(534,1135043458425602209),(537,136903762043084),(569,139103053766856),(578,12765628834750780792858),(592,61479310120983581885907971940762877992),(593,9298253506070055223452),(609,5111781310923742043885961525051439),(632,74962293209714411527602344),(642,9335174031210683580598),(643,130305953980587),(645,4722848419710780194863),(649,73450914547251691101208776),(651,73148129640485127040745618),(663,1135037413930541228),(664,1080969473349263407),(687,119861331779735),(692,990912320115400731),(712,297140974715081595626671513649),(713,921139219441970303187357696050),(719,1139547609419653304),(723,9298262511619103187123),(726,7708226811946787259666526789640240),(752,28992077918),(759,213856219643910),(761,213308745809960),(762,222652312666118),(763,224851335921670),(764,1396182408629731366),(768,2810167),(769,3547451),(770,9187577558973267247304),(771,216057524879400),(773,3514649),(775,126447528566823),(776,3547421),(777,8929264569304701395113),(778,220455571390504),(781,4722888963654916227154),(782,1139547611231617208),(784,218258695880776),(789,5111781311830436381587432015020166),(790,232756908816962640674497576974),(791,316946806048744545341571121166),(792,1094495670428688586),(802,3547447),(804,576512433309761562),(807,2842939),(808,563016481593081948),(809,136355885244595),(814,3547457),(815,1441220604597829680),(816,3099395317538511470598),(817,139104395927761),(818,1824024375511933004),(819,118761216123083),(820,224306009833544),(821,139101174333608),(822,1139544862318362829),(824,8486331036855090684078),(825,73450729886136376067539078),(828,3481935),(829,3514703),(832,100949254004974105169363023),(833,8892199938872944361518),(835,11179690730671198224406),(837,3514711),(839,3383643),(840,3416411),(843,3514715),(845,1121530463808848081),(846,2842959),(847,9298212923639857995875),(848,12322906976431257542726),(849,3383655),(851,3449191),(852,1914089222441615402),(855,8523368657785053659340),(863,37480832969660159670714408),(864,1099011915446534354),(869,7674638260567306018956),(872,138555109056627),(873,3449203),(877,9335174031760170688684),(878,9003105606939157643476),(886,106114953125934),(889,4722848418613416312911),(893,576512433712398368),(895,4722929496601989464156),(896,28186771550),(897,28455207006),(898,38689869442725882091987023),(899,139104932995244),(907,100949475365900790123339790),(918,9334921796642510594208),(923,119857236893723),(939,14832836817),(940,8929174493463661822102),(942,9335146978823103701131),(977,8855491110951476633678),(982,1121530462131003561),(984,7121285486749557317782),(1011,16624574905800796888285198),(1012,2941231),(1013,13208413754460270542886),(1016,968388829588406417),(1020,27717009502),(1022,4722911482202540408888),(1025,3481959),(1026,38689869460746878073749542),(1027,4722911475605470642232),(1028,4464634545523806421080),(1032,37783101309046965024325649),(1033,38690090848697360352673840),(1035,11806425149669892284448),(1039,1094477525801844870),(1040,11437526296992653131814),(1041,106115422912680),(1042,72544183234991230370684975),(1049,9003105606937009922230),(1050,120407261946010),(1051,4612194984016132948048),(1052,1139547611231568050),(1053,132505648357536),(1055,10537107520),(1056,1085473625350676640),(1057,132505648308384),(1058,3449143),(1059,3121473),(1061,3416379),(1063,76169447916704787734986908),(1064,9187514494833246453960),(1066,121510733422799),(1067,139102718124192),(1068,16980353224),(1069,990912328437964954),(1070,1139531116141191322),(1071,3481903),(1073,14228791503),(1080,9335038908926667669664),(1081,3449175),(1084,38689426680315922522431502),(1085,3547439),(1087,2810191),(1088,64685131804301781553561614),(1089,1094498968963309715),(1090,3416445),(1091,9187573042176412975271),(1092,869293696008708268),(1095,111829881547431942942285874),(1096,1139547611231699122),(1097,119853948723275),(1099,16644571265),(1100,1139547611097399480),(1101,1117010363989803073),(1102,1135022013384884302),(1103,1139547611231748312),(1105,1544791853705510950),(1107,990912328639307915),(1108,128650578813027),(1109,133056611278947),(1110,3481969),(1111,15680308985534809243696),(1117,121510733488328),(1120,8634062630277010899082),(1121,4612208486566060294176),(1122,11843386224801097670685),(1126,1135009373095297180),(1127,38690090848697360352739384),(1129,8633918497494601515146),(1130,1859759),(1132,32340684347767820887670790),(1133,166579971440682),(1134,3416435),(1139,108202661326189092844003375),(1140,3121467),(1145,105561236906039),(1147,3481963),(1148,9335169527061367455956),(1149,1414193508872806426),(1150,109411771653779054783848495),(1151,3416427),(1154,12802463769505168965646),(1155,11437765008663691845682),(1156,120411020452000),(1157,132505916866767),(1158,8966153571994233585811),(1159,1080959577744744497),(1160,12322888959833724805134),(1161,1711436585461702748),(1162,102816282927131),(1166,118211393167510),(1167,13577366650333239574576),(1169,129207314825421),(1170,111229772163807112736407569),(1171,936862535503896711),(1172,120410617782426),(1173,599232500034115663481835536518),(1174,14564384972),(1177,16711885004),(1179,136352328261805),(1182,1090000867967975594),(1183,9298280542513307254996),(1184,14832853192),(1185,8486466157489234174016),(1186,113643749973274493660618808),(1187,8634112159971199967296),(1192,136903694680169),(1194,8486326530506415587462),(1195,972895731106586831),(1196,106115020226720),(1197,8855306449626147848336),(1198,138555110105300),(1199,16645005533),(1200,134156727500975),(1201,8892366572059559641222),(1203,16174973137),(1204,69955552220664109067963232467118645286),(1206,136353804820640),(1209,120960507797664),(1210,1094477526070542490),(1211,69520355895311878990446726),(1212,106115221528736),(1213,14765596832),(1214,9335169527061367455961),(1216,1139547611231781084),(1217,1950121864529895450),(1218,119310837670039),(1219,1094477526070509718),(1220,1094495120471548054),(1221,626468692609219500911581560987),(1222,133605831188693),(1224,136905573990569),(1225,8154384215269987958920),(1226,133605830647955),(1227,98416760938634),(1228,1094498968359362743),(1229,120960037953681),(1230,4612231017210527285304),(1231,4722789871818260496410),(1233,136903627784342),(1234,8634067138824709456076),(1235,15906275496),(1236,1441220604597829664),(1237,1053958323832209555),(1238,1080982672120594589),(1239,13356005721448725102666),(1240,1099011914909311159),(1242,1121502422638207156),(1243,1396217599444312114),(1244,8966176068551893532811),(1245,1035925232752582790),(1246,27918336094),(1247,576512433309696026),(1249,12766200854575686836250),(1250,824257699399393415),(1251,109412029908202684592807978),(1252,7342742365850772844723108072390698),(1253,4722789852024635015190),(1254,4722911470107442470962),(1255,118761685926023),(1256,106113609965617),(1257,1049444827861950624),(1258,8486475169637500305608),(1260,1121523865061089449),(1261,9187577558973267239112),(1262,136903963369680),(1264,623996742240588306150480822446),(1265,8486331036855090659496),(1269,13208413754460270772294),(1270,869295345343209638),(1271,1121529913046130869),(1273,37783212016548400826384464),(1274,139100771745960),(1275,1121530463808970968),(1276,9187564034979104710865),(1277,1080992019110232231),(1280,9298276039463033012434),(1281,1121528814004240556),(1282,986403780672577675),(1285,9335147007963584700620),(1286,1117010369292337312),(1287,1085473625149415592),(1288,111229145118632043306876976),(1289,133605830058035),(1290,139104597409992),(1291,21542994014),(1292,98416425255046),(1293,1040450275608510671),(1294,1121516718302814411),(1295,11806425149669825175584),(1296,101167352135815),(1297,1121530462130938039),(1299,4612194984015461744688),(1300,38689795678261536532856864),(1301,132504104632497),(1303,284757342233196325944452268046),(1304,133605831123122),(1306,316950432973840415854866948125),(1308,4464535439940503601184),(1309,16443654365),(1310,195164521971718),(1311,120410483171473),(1312,13758603409),(1314,6490886100053677720783442755985440),(1316,8458366497383761163935109322858522),(1317,1121524415823511724),(1319,73450877460088965743984778),(1321,1121529912576630989),(1323,1878135743378858076),(1324,576529479565557852),(1326,9187559539076595622088),(1327,136902151184556),(1328,576512433712463904),(1329,63145348290971402350547985950191345693),(1331,1666466560019808338),(1332,284758853980834210783664201807),(1334,85222285721734),(1335,972895731106144394),(1337,106114416181405),(1338,37783101318056363772248104),(1339,41377110008942423982986738212496064716),(1340,96723253146716106056540192),(1341,9335151511563212128460),(1343,120960977616923),(1347,954876934013632654),(1348,12081045672),(1350,132503232192657),(1354,8929206035155875692742),(1355,222664862629960),(1359,1085473625417711761),(1361,118207567044679),(1365,8929066404872709161106),(1367,1396214294534086678),(1368,15200693613226860347424),(1369,8929215044004330766538),(1370,1090000317138518221),(1371,132505916833952),(1372,94909679945352030904270907),(1373,11806479223655571660841),(1375,103367400792108542938767439),(1377,940931148534689195368192213057),(1378,132505916858528),(1379,1089990971021205705),(1380,1666466566462398514),(1382,9335169527061703000269),(1383,599233709255209296722970951818),(1384,599233709292125307270466224332),(1385,1094477526137757862),(1386,120960977551443),(1387,1099011913835569335),(1388,1040450275608289415),(1389,9298280542513307295960),(1390,9298280542513911234761),(1395,1121529912375042229),(1397,136901614297260),(1398,1121523315305275561),(1400,623997044361407791259610415304),(1402,8892393620597372199057),(1403,130306826453197),(1404,9335174031209609765079),(1405,76473745663681218024734920),(1406,73450729886136926427529384),(1407,4206335084795594637352),(1408,100065692762251),(1410,76473745663680668939780273),(1412,9335174029561080512725),(1413,113809252556943),(1414,9187564044322335940742),(1415,1121530462131069129),(1416,13651153627726985224245),(1419,16980123816),(1420,1842034374364004401),(1421,13208413748962376736809),(1423,777460801234050365134383431720),(1424,121510599155912),(1425,1094493471136735379),(1426,1121529913046376658),(1427,73753441168080973772538068),(1428,102266796662930),(1429,1094477525197996179),(1430,9335151511563212128465),(1431,12618090910408166268950),(1432,11806479192864816627729),(1436,1117012018962530509),(1437,1121529362820833482),(1439,1139547609419407541),(1440,11142099159290017587238),(1441,139104932724896),(1442,9335174027911947329752),(1443,1950089428668301334),(1444,1670898687632924698),(1445,136903761993935),(1446,1121523865061171369),(1447,1135041812513890484),(1448,76171514204269013099806900),(1449,37783396502006285545832488),(1450,104575551798932480008347677),(1451,116009685147786),(1452,972895730904776839),(1453,136351656190009),(1454,1058448728716075162),(1457,1747432393037717551),(1458,14832697501),(1460,1819489987075645487),(1461,102816485294234),(1462,133605831155925),(1464,120960977551507),(1465,120960171901073),(1466,12953387165),(1467,1121529913046163637),(1468,106115422847144),(1469,12953542824),(1470,11585037213481465929757),(1473,124258908258418),(1474,13651113095330338922551),(1475,16980123706),(1476,986407629500252314),(1479,1094495120403939478),(1480,1135012671227527324),(1481,1135012671227568284),(1482,6899906535768877908119),(1485,1094498968963571890),(1486,1094498968963571893),(1487,73450582456316567458594962),(1488,8929066404873044705419),(1494,599232499111764944048062873734),(1495,31131758528153741401669642),(1497,8855274904080005603375),(1498,111829918476942290041921591),(1499,75263602093181567148851248),(1500,4722789847626051567654),(1501,11437499272096421175334),(1502,128107534688406),(1503,1121530462130847905),(1508,3947868971642804027406),(1509,5050921700294099916831578119569564),(1512,1089992620221554834),(1513,995414278797525149),(1515,1139547609486712992),(1516,1121517268058628256),(1519,9335174031210079281335),(1520,79170139185167),(1521,113259361722383),(1522,1135039056150757441),(1524,105560699969583),(1525,13577312602188029632529),(1527,129207314784410),(1528,111225898279992691517685777),(1530,13577366650333306880080),(1531,1441220604597764128),(1532,9298276039463032791218),(1534,995415378779332754),(1535,139104597278893),(1536,833262149740863630),(1538,9298276039463032750258),(1542,968374537145409671),(1544,1974499),(1545,9298140916629864972444),(1546,8486321992267675230262),(1548,1135028616763613340),(1549,1135026966354985116),(1550,1121502421899878560),(1553,14765260889),(1554,972895731106365586),(1555,6494042137350181625991),(1556,14228791441),(1557,1080992019110371495),(1558,9187577558973266985127),(1559,623997044361407791257462669479),(1561,13577348635934797389872),(1562,11806492730053185888288),(1564,1974378),(1565,132495110955051),(1566,1974318),(1567,12214345785),(1568,914332989407846546),(1569,111834567592453638510764082),(1570,1139547611097538781),(1572,132505916866772),(1573,869295344739156113),(1574,1103452285839327324),(1575,4908912642396202648349303235002568),(1576,1139547611097571545),(1577,13355929156955920621615),(1578,2089320948200596116642836349575182),(1581,16643727447),(1582,1121523865061171383),(1584,869295345141883040),(1585,134704335896755),(1586,1080981022584717456),(1589,1103483076057931942),(1590,7932924208295196156042),(1592,8597218685024632193230),(1593,8929061902373466046630),(1596,132505177284623),(1597,1121514518809747640),(1598,990911229463224480),(1599,118211460300960),(1600,121510733488343),(1601,102265051635847),(1602,13208386729564038815782),(1605,1121530461325631671),(1606,108202698242195238399959087),(1607,599232499111769452597506064552),(1608,9298194954321929101383),(1610,101167351849095),(1611,103371053301484930229534799),(1612,75264635363083714307678375),(1614,12953329680),(1615,869283246352506959),(1617,9003105606939359002838),(1618,1080981022718935184),(1620,1099011915244781735),(1621,136904768422069),(1623,7707632599821088320456614069469224),(1625,940910601334199779887437021270),(1626,13355924648408021327914),(1628,9187564022332707479729),(1630,139104932995265),(1632,623996742166819330510323900585),(1633,121510599254173),(1638,842273747646120104),(1639,1135041812513841332),(1645,113643749955257346237980728),(1646,1099011914909573335),(1647,1094495120471548039),(1649,869297544769044625),(1650,1058466323049701515),(1652,842270998262898835),(1653,1094477526137757831),(1654,6899911046515666509959),(1655,1121515614361501830),(1656,10403111055),(1658,136903225057464),(1659,131951059410991),(1661,8523238036351483216022),(1666,76171514204269011489185972),(1667,9187568552321285021865),(1668,126457662332999),(1671,1892458),(1672,9298280542513306992820),(1673,11437499272096421175318),(1675,8486430115490425069607),(1676,139101174399144),(1677,1139547611231748280),(1678,8633913996085943459883),(1679,85768014356507),(1681,128646820257835),(1682,1094502817254269129),(1685,233104854622302),(1687,1121523315305357481),(1691,972895731106341011),(1692,124806113878154),(1693,37783101309054662545375249),(1694,37783396502000237560561704),(1695,69521278372144197561409710),(1696,824257699600760999),(1697,13208337187768711438383),(1698,16980074664),(1701,1914089222441812010),(1702,1121530463808970936),(1706,118761148645521),(1708,118757994504337),(1710,8966135553199758000274),(1711,63145347830456800377844449370605707290),(1712,792729753094307879),(1713,1121529912375124149),(1714,120960776306895),(1716,136905372696736),(1717,4722884448507799199770),(1718,891425031574052344718489354278),(1719,132505984000209),(1720,1121510117407432849),(1721,136904030511321),(1722,1396182408629633046),(1724,1121528812058255520),(1725,136903157973152),(1726,1121517817142968477),(1728,136903157612701),(1730,950361788171845811),(1731,132505916383377),(1732,120960172171409),(1734,139102718066848),(1735,1089998668676251814),(1737,1414189110826254383),(1739,623997044361407791257462661287),(1741,626472924366146514227314466984),(1742,1139544311555612853),(1743,508958439301832736),(1745,12282405030),(1748,136903963279520),(1749,139103053684881),(1750,1121528813198770333),(1752,76169411027718040785748122),(1753,626472924366146531820909822121),(1754,1121529362955043000),(1755,76473745663672971553325268),(1756,9335174031209408135340),(1762,1121528813870317752),(1763,75264118642582117221253288),(1764,119857237680263),(1765,869295345343144086),(1766,623997043402050974995499638963),(1768,12550733981),(1769,9150512902143969075257),(1770,936862535504150543),(1771,1121529913448792245),(1772,108203104088588605979025455),(1774,15975961310911032246286),(1775,133605830860978),(1778,8855473044873370263623),(1779,9298280515572252205233),(1780,1089973376754573478),(1784,73148129640485127041220768),(1785,8965959893569615552647),(1786,76171514204247570341306537),(1787,9298276039463033053394),(1791,6937153602757642903437406078885910),(1794,9298212957725321977899),(1797,76473745663672971553079447),(1798,76473745663680668939780263),(1800,1094475326778867880),(1804,9187564043225643098295),(1805,38689795660254835544285201),(1806,5111783787408652625982233968566452),(1812,1040437629345521831),(1813,8966158057452187615415),(1814,38690238436166247341867100),(1817,1135009372759728284),(1822,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d4220c0d3133d 0x118c21684050a12 0x41dc853f0806 0x105c209848b13aa) (w 0x10b660c81af0a76 0x1e543c880ad119d 0x178432e84230f32 0x304a211c0010806)) (q (w 0x306429d8417085a 0x37244aa442d835e 0x14242bd89750abe 0x108c10f840513c2) (w 0x14fc299842d084a 0x6bc29d84170826 0x367a202c3f51832 0x1efc29f873d021a))) (q (q (w 0x1cbc3c781af0a66 0x10320d7c001080a 0x178c3a944058002 0x108e3aa8187081b) (w 0x10b627889d30ac1 0x108a206c40d0ea9 0x304420b8a010772 0x108e60c84630a6a)) (q (w 0x1d12067c107019d 0x1d543a6874f080a 0x1d242118463019e 0x25c2c68212820f) (w 0x1ff412584d30462 0x9c40978807120e 0x10943ed87c90ee2 0x25e00085e10c8a)))) (q (q (q (w 0x1e843b48271119d 0x32ba109c0010f52 0x201c3fe84d709b2 0x8c600087f90dde) (w 0x1db438783971025 0x704091827103e6 0xb7c4bc82a70002 0x84c231823104c2)) (q (w 0x109429f8563012e 0x406784c2812f 0x1d4c04b87548427 0xd4403782131826) (w 0x2d4240853f0e7a 0x1bc3a08001019e 0x6bc60c8533082e 0x29e204bc1070a76))) (q (q (w 0x1bbc05ac5d10b02 0x111c34c868f0cba 0x1e243bc83310bce 0x43bf877b0f06) (w 0x15d42208db0820f 0x2ddc1dc843700fa 0x1f64288001094e 0x1fe432a826b1351)) (q (w 0x1f43e2878f0ed6 0x10dc0438c130212 0x5a42b0407d8002 0x3cc0258a8d1326) (w 0x36c407a80bf0232 0x12041b6807d043e 0xf5c083853916ee 0x14d425388510772))))) (q (q (q (q (w 0x21c609810912ce 0x25c231806f086e 0x179c3a1407d9832 0x179c3c740f58eaa) (w 0x3d403e41078f8a 0x51e000814680fb 0xa442b084e51045 0x1f43a084a716ee)) (q (w 0x259c240853506da 0x10dc60c806f010e 0x24942df407d812e 0xcc42c0871b0fa2) (w 0x221445684470ba2 0x195432b865b0d1e 0x195a043c00105a6 0xee4169822f14ae))) (q (q (w 0x14c43a28743010e 0x1dc2043c755063e 0x5a661a89a904d6 0x17441dc8581045d) (w 0x195c3478885028e 0xc7c3a181690caa 0x6744c941698eaa 0xf407981230096)) (q (w 0x87c5918ad91b62 0x21c0b48aed15ce 0x118c2a1873d0e82 0x42403e8c1900de) (w 0x25c21b82670902 0x1cf44238c34807b 0x1efc08385431226 0xf43e2878f0f7a)))) (q (q (q (w 0xf6084807d08c6 0x6fc27781df0295 0x1084164819d023a 0x3cc186804b00a2) (w 0x10dc3a08db11b92 0x18142ba85990a8e 0xf442883d7086e 0x1f404b8c1900de)) (q (w 0x10dc13383fe807b 0x30940b68b2a80a3 0x12141dc80d304ee 0xe02043c001028e) (w 0x21c34a8679193e 0x45f1874f0662 0x38aa043c7450e9a 0x1d243a08087050a))) (q (q (w 0x45c21b85430e7a 0x3ce2f2874e810f 0x21441dc8755030e 0x144609803d010e) (w 0x3064037846300fa 0x14cc01ec097086e 0x1c64097870e80a3 0x21e0008a5880fb)) (q (w 0x16043a787550bca 0xf429d80510c0a 0x118c60c8097086e 0x14669b8c24807b) (w 0x107a04bca170799 0x100c13f41078772 0x210a0a3c4630a6a 0x51c21b8b65020a)))))) (q (q (q (q (q (w 0x26340c84147807a 0x1e1c2f18535094e 0x118c3bd87830f12 0xf40a382ab00de) (w 0x4544b3849882d3 0x129c4c68191886e 0x51c01e81690a6a 0x6be155877e82d3)) (q (w 0xf40a3806f02d2 0x11f466186ae828f 0x1954561416988f2 0x1f444de87f9110a) (w 0xcdc37987d50f26 0x118c5b2831105c2 0x5a400083b90806 0x77e4af89b082d3))) (q (q (w 0x5a601e814702d1 0x11e423e843703b5 0x1d34183874e83b7 0x76c0b442138eaa) (w 0x1e120b4c749007a 0x1dec3c18789080a 0x1bc23182ab019e 0x6bc0b48147007a)) (q (w 0x76c0b4803d00de 0x118c0c34169807a 0x263450083b9019e 0x6be0a38169094e) (w 0x1dec3c184630809 0x76e3c487850bca 0x7fc13081cb1779 0x21142bc85c30b7e)))) (q (q (q (w 0x1da437f87010b02 0x6244ba41cb8002 0xc3c00480e30a8e 0x1e8c18f81cb0716) (w 0x16fa0e5c4a70f56 0x4146c08321189a 0x421b8b6508c6 0x31ec0ff89b6845f)) (q (w 0xee4422857f083a 0x1f5c3bb86f30e02 0x2d942538463045e 0x15fa117c001086e) (w 0x8bc0e5405180a2 0x1bc0ed843716ca 0xf40a38169035e 0x2f943cd41cb88c6))) (q (q (w 0x624004422f863e 0x151c08189750463 0x40e253838b061e 0x2d94081822f0395) (w 0x1bc0d781db086e 0xaac01e814702d2 0x1bc01e814703b6 0x51e29f81038e92)) (q (w 0x25a0b4c5330205 0x1d2a04bc00103a2 0x42424c83951026 0x33c3a781d1012e) (w 0x25a204bc7530002 0x330c04b41af84da 0xccc04c80e0812f 0x2c4223844b049a))))) (q (q (q (q (w 0xbdc20d84210772 0x1d9c09787eb05d6 0x1e2c3ca87910f32 0x1a4442286a7012e) (w 0x3dc23189bd0e02 0x1cf40008cc3019e 0x51c0b4853b00de 0x104c155803d0206)) (q (w 0x38c315406f807a 0x330c5b28b230716 0x40c01e806f0a76 0x183c123406f8826) (w 0x25e0008701108a 0x2b5a04ccbe30365 0x112a070c3ef07f2 0x21ec34881b3122a))) (q (q (w 0x15d400085e1137a 0x2f8c2df841b0772 0x30a419083190a62 0x11e423181051b02) (w 0x8bc39e843716ca 0x1bc20981470a66 0x104c155803d0206 0x4bc3b8403d807a)) (q (w 0x37c091406f8f92 0xf601e874881ef 0x25a081c0010e01 0x118c25381871426) (w 0x1d4c13685390e7a 0x1cfc44b85350e86 0xee41b88186812f 0x11ec23183390d5e)))) (q (q (q (w 0x41601e809708ee 0x15fc32280b1155d 0x1bcc1dc85e10636 0x9b43a6800108c6) (w 0xdc43a98743094e 0x5a60008a38828f 0x25c23d81470e91 0x1cfc01e81050e8a)) (q (w 0x205c0d78658812f 0x1e8426687691a2e 0x4243638a10820b 0x74468b8105035e) (w 0x1e943d08339099a 0x1e2c3d48dd30ed2 0x13340d7410586e2 0x205c32c874b025e))) (q (q (w 0xdc43a7875304da 0x14ec299853f0e7a 0x1c43174147812e 0x1e543898531072e) (w 0x1cfc0a38742835f 0x12646148056828f 0x42401e84770672 0x1d9c09781ae8397)) (q (w 0xce426684991852 0x72c3c887990f2a 0x1cf408281470212 0x14ec299837108ee) (w 0x11fc01e80970a7e 0xab42094097807a 0x25e01e8097020b 0x1d320a3c001133d))))))) (q (q (q (q (q (q (w 0x58458241af9126 0xc845df8b428397 0x165421b88590b7e 0x111a04bc03d012e) (w 0x76e0008331120a 0x2f8c3a2874d0e92 0x59419483951852 0x1cf449b82b10246)) (q (w 0x131c25e83b915a6 0x216419c83010d5e 0x11ec0ef84a711aa 0x25c070803d08c6) (w 0xddc2ab422f8826 0x1d241c884cd0892 0x1a8c45687530e96 0x30d432a865b0d1e))) (q (q (w 0x1d0c000874f03a2 0x1cf41fa83b90e8a 0x25d42ec80d315ae 0x14ec29f849d0a12) (w 0x14cc1b8846303be 0x25c209822f007a 0xf4082803d08fe 0x77e2af825a820b)) (q (w 0x2b5c15a8aeb0c3a 0x4142098595043e 0x313a01ec03d012e 0x25e01e89d5082e) (w 0x1022082cc6d04bd 0x4226422f8002 0x9de000844684cf 0x104213fc001081d)))) (q (q (q (w 0x420542918002 0xc06000845085c3 0xe0a187c0010701 0x41bf43118002) (w 0xc6e00083848633 0x267218fc0010d0d 0x44e543298002 0xcde00089cc8667)) (q (w 0x17821b8c0010ff9 0x44de43778002 0xe06000870286ff 0x28d21c1c00114c5) (w 0x45aa43858002 0xe4600088368717 0x186a1e6c0011009 0x440444038002))) (q (q (w 0x1026000862c880b 0x1922205c0010ca1 0x469d440f8002 0x104e0008d2a8823) (w 0x142a20fc0011abd 0x451344238002 0x111e00086fa8883 0x2ee2224c0011491)) (q (w 0x443c444b8002 0x113e0008c54889b 0x367a228c001137d 0x46b544538002) (w 0x119e00088ce88b7 0x386a241c0011c59 0x46ff44878002 0x12fe00088068957))))) (q (q (q (q (w 0x204a035c00100d5 0x453044c38002 0x13164a080968003 0x2d44269c4e51699) (w 0x32f408f84e50516 0x3124628856089ab 0x1a2c13f44d992ce 0x13ae608857689bf)) (q (w 0x1e3209fc13f0e7d 0x1582276c7b90bce 0xb7616e8a5f0a4e 0x1a3432282490e7d) (w 0xb74276813f05c2 0x16f44b384971266 0x10dc0ff842504c2 0x1ddc2f3876685bb))) (q (q (w 0x48c154822489e3 0x179c3c844f38472 0x228c11744f78f9e 0x32442f389428a03) (w 0x13c427b812f0a02 0x132c27284f309da 0x10dc21282dd0b82 0xc6c3a242dd8a6e)) (q (w 0x8bc276c6890cf2 0xdcc19587471a12 0x266c0918be30342 0x259c49984e50ab2) (w 0x86407a82850b82 0x14dc29c873d05ba 0x30442bc80a90a6a 0x10dc21284eb0772)))) (q (q (q (w 0x15f216ec43d15f6 0x6433941df83be 0x6601d816b029a 0x200c18d84fb11cd) (w 0x1a240db803b8cf2 0x1cfc13f831f025e 0x48c00c8ceb027e 0x1d142b08527058e)) (q (w 0x129c515874d0e96 0x14e42cc8d0917c6 0x266c08a87470a6e 0x2adc07a85390e7a) (w 0x109429a89671266 0x16dc21e8afb086e 0x6629982dd0b76 0x53636e85990245))) (q (q (w 0x36e200cc0191891 0x10ec24842dd847a 0x10ec2cb869b0032 0x264200cc7510032) (w 0x364c3bc431f8b2e 0x14bc2b044eb8f26 0x1b72278c11d02c2 0x165423b846f1822)) (q (w 0x10dc62285be89e7 0x142279c59509e6 0x6445e583d31822 0x31741d782e505c6) (w 0xec320405189c6 0x1cfc09782490fce 0x1d143a38d090e9a 0x15fc0ff874b17c6)))))) (q (q (q (q (q (w 0x2d1c346403b827e 0x342439f8291025e 0xec1dc87470e96 0x14cc6088535027e) (w 0xd6429c873d0a6e 0x138c2e3826118ba 0x6427980f500a2 0x7dc3a0403b8ea2)) (q (w 0xaa43a287490e9a 0x250401e814d057a 0x304429c898d0e7a 0x134c01d85370a66) (w 0x6427980f508c6 0x25e4091403b8ea2 0x1b742cc85bb00a3 0x13cc07a8c110466))) (q (q (w 0x122c21b843b0ea2 0x10f445d80190076 0x250200cc0190076 0x158c65e8d7315ba) (w 0xb9c53b403b8032 0x14cc29b8c490922 0x64616d8560829b 0x323a0fbc4ed04fd)) (q (w 0x9266e389e30472 0x92409f8d0903ed 0x16f43a3856309aa 0x266c6f88be30322) (w 0x2b4419583650756 0x109421d84371566 0x14e439e803b029a 0x158c29b85330a6a)))) (q (q (q (w 0x29fc47d403b8032 0xa4439f87410772 0x19f433b860310e6 0x12420a6c2f31222) (w 0xbe42fb41919b6a 0xc5470c86690e96 0x2c41708291084a 0x7fc39f828504b6)) (q (w 0x23ec02c805d015e 0x3ec06b80f9052e 0x1a4c308860310e6 0x347c232838b0d32) (w 0x1c943aa87410782 0x42465e87490e16 0xec00c8117022a 0x25a02ec74700b3))) (q (q (w 0xfc404bcc490a6e 0x2b742e385c309ba 0x2772057c437197a 0x16fc04b83ef0aba) (w 0x2bc1448ccf13ee 0x17421b841d15ba 0x642b1803b197a 0xfc434d89dc80bb)) (q (w 0x28c1f183e107de 0x642b1803b0abe 0x14d4186403b80ba 0x32f44e7841b15ba) (w 0x1643a380190ac6 0x25e21b874680bb 0x14dc01d805900ba 0x1666838b788077))))) (q (q (q (q (w 0x13545bd405d8552 0xee01d80190ac6 0x1d52057c0f30ea9 0x74c1f240d78bca) (w 0xa0463585c281e7 0x3ee1568de681f3 0x6fa0fbc0bf16b1 0x9260c480ef172a)) (q (w 0x13ba18ac4631225 0x31ac6a643e3977a 0x1c06144d38502 0x26c33044d58006) (w 0x98c167409b87ce 0x5bc0ba85f50236 0x6d40d98127025a 0x4d2093c65d10f6))) (q (q (w 0x3174035412d8656 0xf9e1b5893c826b 0x2ac32e86ef1585 0xdfa26ec5e706ee) (w 0x17ac00044ed910a 0x13ee597878e89ef 0xc3a280c21d19d1 0x28c46045098d3a)) (q (w 0x160c3cd450b81da 0x244443f8abe8a2b 0x2e4c08e814a8a33 0x17b43a7414b9722) (w 0x2d245da451f8e86 0x149638387528a43 0xd2a293c49f0fa9 0x27e4248434b86c6)))) (q (q (q (w 0x14d44ea84c51892 0x17ac3c945298a6e 0x14dc28f452b8faa 0x156644d878c8a5b) (w 0x1f322b8c6970909 0x15f63c885eb1266 0x225a2c2c0b70ecd 0x2d6c05645898876)) (q (w 0x16362378ad0815b 0x1a444be846304ed 0x29a41e086850a1e 0x16341b48331157e) (w 0x3d4496857d0ab2 0x14ac296833d084a 0xda623d8acc867b 0xda429985350679))) (q (q (w 0xcf63a8858901ea 0x67438343699266 0xcf433685b709b2 0x3d41b4847b0b12) (w 0x158c00c8896867b 0x129a19ec51f067a 0xb0c08c4369897a 0x27dc63885be8587)) (q (w 0x13664218d8c897b 0x15821edcc4f07b5 0x11fc0f8452b968a 0xebc4218c490a56) (w 0x225c19e82e509c6 0x3d20f8c51f01ea 0x147c1da84950586 0x7c442c833d0922)))))))) (q (q (q (q (q (q (q (w 0x225c07a870701ea 0x2ac55840f58a3e 0xb0e1e0829083e3 0xcf62b586d30205) (w 0x1b0a28fc1f10e85 0x1552295c5570156 0x1194193452d83ba 0x15662f287aa864f)) (q (w 0xa42224c4650891 0x13b42e7457d8d16 0x166e0e881f08b13 0xe0217dc2fb06fd) (w 0x1aa41c0459d8cf2 0x8f611e8caa8b43 0xe02144c2891bad 0x2db418f45af91ee))) (q (q (w 0x14442f28588863f 0x16ce13581f08b13 0x166a2dac0a90451 0x19140c1459b8bda) (w 0xb44bd82e88307 0x16f66c481171336 0x37122e2c27106e1 0x2dea2e6cd4d169e)) (q (w 0xcc42d045df8466 0x86c6088dde8b43 0xf0419883008437 0x1d143a4874d0ea2) (w 0x179e42f83808bc3 0x1a022f5c9eb0f21 0x137c0dd459d8b3a 0x3d22f8c2f309bf)))) (q (q (q (w 0x10d400a45f792f2 0x1164620845c802b 0x277421b84c48bf7 0x300402582a48bfb) (w 0x254425a45ff8312 0x40c2f886a7084a 0xdfa304c2f3093e 0x1194399460d81ea)) (q (w 0x16bc281460f8fae 0x147e07a851e8b5f 0x494308c5e70369 0x68c2ed852e8c2f) (w 0xa146f382de8c33 0x187e2f281ba8c37 0x1c07689ab1181 0x9740108cee8c47))) (q (q (w 0x94410e8d1102be 0x642312c21f042a 0x13a43128af118ca 0x94410a821f1a22) (w 0x189629c854500ee 0x13bc17283231b99 0x18ae10a821f1a22 0x18b612885390a86)) (q (w 0x189631685430c49 0x1d2219ec49f0679 0x21cc3a88747165e 0x2374621462d8206) (w 0x1d32317c7510c1a 0x1d443a3874b0c12 0x14c404c460981ea 0x1d3c5f8870a8133))))) (q (q (q (q (w 0xf7c1f685c28c67 0x18243a24635999e 0x18de0e8891e8c13 0x18ba31cc5430c11) (w 0x187a31dc5c30b02 0x1d3c3aa8b2f0d16 0x10943a887470e92 0x119419689f28c7b)) (q (w 0x1d243a787550e4a 0x16041ca8c650a7a 0x18f42e18af10322 0x117231ec1170556) (w 0x132c274863d1282 0x341431a829f09c2 0xaa415682df0246 0x94405f805d0162))) (q (q (w 0x87c063821d042a 0x44c6d4405d81f6 0x154a07dcb651482 0x18d63a78755065a) (w 0x74439e85450c71 0xe0419688ad0aa6 0x2c43a787430eaa 0x31c02e80f5017e)) (q (w 0x94410f8d110996 0x2f5c42b4553842a 0x218c5a58b088c73 0x11bc23d834e8c7b) (w 0x1e5c27d878c8c7f 0x48c0b581c1088e 0x177443982b50b6e 0x24cc50e83650206)))) (q (q (q (w 0xe4c31f8491084a 0x151c31c81090c7a 0x13844fa44fb81ea 0x1514304463f9b1e) (w 0x87c2a9863f09f6 0x325412a80b1042a 0x944014801b017e 0x24f227dc0c700ba)) (q (w 0x11bc2ea834b030a 0x33d427484910246 0x170c2e38b0905d2 0x291408c41859266) (w 0xd844b983670e86 0xadc32e893d07ea 0x11ec28e8377053a 0x61607a818505ce))) (q (q (w 0x3d429886330e89 0x6941b3893c8697 0xd2e047834a834b 0x6941a5836107cd) (w 0x111c0e8874e834b 0x26407d83f50e86 0x21ec45681a502da 0x1cf407a83770702)) (q (w 0x18ac27481630996 0x14ec29e81851a22 0x6c02e84fb0a7e 0x94410f80c7192a) (w 0x2fa43a74099842a 0x17427d853f0e7a 0x694295874e834b 0x24cc01c8491072a)))))) (q (q (q (q (q (w 0x18ac26584e90132 0x14ec29e81851a22 0x325410a821f09f6 0x17407a82510036) (w 0xadc098401b818e 0xad45a185b70246 0x198c42c85230cda 0xe644c843d1266)) (q (w 0xe42e685370c11 0x2fc02e801b0a66 0x2c410a821f018e 0x2a5c08d401b84a2) (w 0x4a420d843305de 0xc341f4858b0772 0x12d425b86090e8a 0x22ac29b856b0ade))) (q (q (w 0xe0446e88030a66 0x14e407a873d0c1a 0x1d2c09181950552 0x1d5426584e309ca) (w 0x8540ff8d110b9a 0x94400d80030162 0x1c1a01cc21f0ea2 0x30a01cc039056a)) (q (w 0x12ac3cf405d8866 0x4a648784468133 0x11cc2ec84150f59 0x189422f8a051a8a) (w 0x4c600d80ef009e 0x170402e8a3b0519 0x67409181630b8e 0x87410f81310492)))) (q (q (q (w 0x94400d8003042a 0x4c61f883e080bb 0x171c098854318e1 0x87c02e84370b86) (w 0x6c00180c304a2 0x1e6a02ec73d043a 0x2772098c7dd03a2 0x170a0b9c0c302e6)) (q (w 0xc51d818599de 0x9261a1893c834b 0x1252146c4530e9d 0xc67781a50212) (w 0x94410f821d0036 0x1d244628c3485df 0x1d3c3a187250eaa 0xc67785c30b02))) (q (q (w 0xc67789ad01ea 0x333c22e85a705de 0x8540018cef0b86 0x6c01c805d034a) (w 0xa7c10f821d04a2 0x186c08b817285df 0x170c2d382e705de 0xe40d2800319de)) (q (w 0x87c10e82510036 0x69621d859e82e7 0x13a417482490a8d 0x175c67785c715da) (w 0x5cc6a281a5030a 0x87c02e81a7053a 0x6c0018251043a 0xadc1fa40398072))))) (q (q (q (q (w 0x333c4ab80c280bb 0xc0c28cef0322 0x87c10e801b0072 0x5ce156821504a2) (w 0x7fc31d800319dd 0x5cc128801b043a 0x150401c853d043e 0x1394688401b8072)) (q (w 0x73c3854039850e 0x97467d8d9682e7 0x87c09182870072 0x350201cc01b042a) (w 0xfcc1ef4191854e 0x5640e58c72842b 0x197440b874e8397 0x9460ad84068493))) (q (q (w 0x2b9a177c1131ae1 0xa0410c859903be 0x45c0f482de83bf 0xd0e05b827e861b) (w 0x1d121a5c2ad0c35 0x117431643678a8a 0x33bc706809f0146 0x45421b848b058e)) (q (w 0x4740af8135084a 0x25dc4dd89e305be 0x2c403582850a82 0x14209ac255004e) (w 0x67470840519896 0xa1462582df1bd2 0x1ac0428c9d0066 0x17ec2458bb687bf)))) (q (q (q (w 0xf9e3a78825065a 0x122c2af8c8310b5 0x318c51181851916 0x284035828507ce) (w 0xf9e67b8755022a 0x122c50e8c8308bd 0x165430e8e0b030a 0x4542a084a707ce)) (q (w 0x14f4050806b050a 0x1ac01982851bd2 0xf9e39e813507be 0x13b42e8846317b1) (w 0x1e2421187d687d3 0x170468d858107d2 0x37c6f481630a7a 0xf7c1f382df03fa))) (q (q (w 0xa1409a803303fe 0x6c209ac73d00d6 0x364c3a643df9a46 0x1d041ef86271096) (w 0xfa608b83e799ee 0xfa416f81591511 0x1cf411c81ff024a 0x1ac142825b04ba)) (q (w 0x312c58b4135826a 0x5640fe43e9822e 0x14f409a41fd85be 0x312c11c8a88826b) (w 0x1d121f9c28505be 0x14209ac367026a 0x17943d581170576 0x19c2028c2850f4a))))))) (q (q (q (q (q (q (w 0xc3408b82df0a82 0x14609a8051050a 0xfca1f4c3e9019d 0x2141f48051193a) (w 0xf9c39e4051826a 0x97412d81ff024a 0x14412e813705e2 0x22ac03c43e78506)) (q (w 0x189c47f874b0e9a 0x1e467b83de80f3 0x18c49983730656 0x10dc24784d50e82) (w 0x175c3a2853d023a 0x38344ec82c10bb2 0x57c39e81fd185a 0x1440928137027a))) (q (q (w 0x2172028c3e70506 0xc7c1748cef1906 0x138429e84a71c16 0x346c160861d0646) (w 0xcc63980a10e8a 0xa0c08f83e700a2 0x47408a82c680a3 0x1e92031c051023e)) (q (w 0x218c06e40798ab2 0x37c427843b00f2 0x47c09a805100c6 0x2c5c09a82050506) (w 0xa24615803280a3 0x1d52031c2191ac6 0x4d43a785e500a2 0x1ea2028c7450a6e)))) (q (q (q (w 0x32e450740798bc6 0x4d6142884105be 0x1ec400d819104b1 0xfea0c8c2850552) (w 0x1440c8806b0a8a 0x866102806a8323 0xcc18fc01b04b9 0xab46174373850a)) (q (w 0xa143a28541054e 0xf7e028821906e6 0x135404f853d11a5 0x221c21b8cef0e8a) (w 0x87c67582a904b6 0x864142837307be 0x33ba0c8c0510322 0x14e46088535121a))) (q (q (w 0x32f401c825b19da 0x6441548373110e 0xaa402c828500a2 0x103202cc19100a2) (w 0xdce0358191855a 0x3012028c05100b2 0xad40ce85610b72 0x15e408e89e30346)) (q (w 0x175c2b04059843e 0x5841438167180a 0x33bc62443df8af2 0x15842eb852f1982) (w 0x2b4c12d867102be 0x16409183df19d6 0x14d4486821b0a66 0x28c44b385790a72))))) (q (q (q (q (w 0x261a02cc21f1822 0x37ca015c02b0052 0x66c28040238046 0x25d40cd825087bf) (w 0x1c9422487548337 0x1d0a128c6570e92 0x94607a825105a2 0x28c1ef8d391331)) (q (w 0x97a1efc0070a02 0x66e10f825b0336 0x265446a84c70ce5 0x141ef825f0336) (w 0xbc425343df843e 0x87c12f84c705e3 0x14c41fa851e87cf 0x14342a383930742))) (q (q (w 0x16ec2108d5d08ae 0xad415981a3064a 0x66c13083df0542 0xac39e89991462) (w 0x8fc09181450046 0x97c12d815b0af2 0x15043a24145843e 0x1440a2867302b7)) (q (w 0x5161b383e700b2 0x372411fc457150d 0x87c518802b0046 0x9421d0c4a71332) (w 0xfd41d0800901de 0x14f42a089e304c2 0x4741ef87450a8a 0x87c1598db101a6)))) (q (q (q (w 0x9460288121056a 0x368c4b08ca90291 0x30a0a4c11f0482 0x151a1d0c14507be) (w 0x175c3ae850d150e 0xbc44cc85790832 0x14c02582c9073a 0x164128805101ce)) (q (w 0xe84150821f0292 0x12e1ef8009028a 0x28c40618419150d 0x62425385471332) (w 0x2402680551372 0x5141ef804b12ea 0x12e0ad821f00b2 0x2664518823f1ab9))) (q (q (w 0x14f42a084a7149e 0xc1ef821f0e8a 0x2fc1b380230056 0xdda015c1450096) (w 0x223c3c7404b8492 0x1e4c3c8878d0f2e 0x14e447874c809b 0x1e4c3c8833d0f2d)) (q (w 0xfc4568405981ea 0x312205fcacd134a 0x962073c46f125a 0x4ec1438145863e) (w 0xfdc0e38df08293 0x30a0adc495033e 0x1d0a061c3d907a6 0x16542bb41c780ae)))))) (q (q (q (q (q (w 0xee01d80f4847f 0x282a124c3e901e9 0x14d44b1425185ce 0xc7e23a8acc85e3) (w 0x80a19ec5ed1869 0xdb404042038bc6 0x36645380d88103 0x25120fdc46503f5)) (q (w 0x1c28543678bc6 0xcfe19f898a873b 0x105a1d0c2e507fd 0x59c27843e785ca) (w 0xfa62f2848282cf 0xc21f9c5e90985 0x3d416940318216 0x26144ec410b8596))) (q (q (w 0x1504143825d0992 0x3d209ec4e1027a 0x17a423343fb96f6 0x101e1408d9a87ff) (w 0x1cf200ac4370029 0x138425341318262 0xc0e0778302882f 0x1cfa224c4e11a89)) (q (w 0x45424a445791e6 0x17742ad849088cf 0x26942c680bf07da 0xdd42d5831f08de) (w 0xf2407340bf80a2 0xdd423789a5017e 0x2fe2d5831f00a2 0x364c09281ff13d9)))) (q (q (q (w 0x39e43d8603036e 0x103218fc40d00d5 0x1582239c06b08de 0x17a438e447589ce) (w 0x220c56644838e42 0x2692255c5fb134a 0x2adc1d583ed0a66 0x194c12c43ab833e)) (q (w 0xa0c63085dd03fa 0x3194091836b10e2 0x25ec1d58249076e 0x67c15f84950576) (w 0xc7c035805106ea 0x39c34641fd88e6 0x1c40bb8123045e 0x109419183891a12))) (q (q (w 0x259c3a3843f0e7a 0xf4c1dc85391892 0x2fc2558d9d005a 0x14d429984a70e9a) (w 0xdcc3a98741040a 0x7f408a81170e16 0xdd40358473063e 0x194c6e5402d80a2)) (q (w 0xb42af892d0cda 0x1405482f0817f 0x157c1f680bf07ba 0x2fe035840d005a) (w 0x12441f8855b0bb9 0x1ac20680bf1892 0xc042b38cb4817f 0x180c34888ff0536))))) (q (q (q (q (w 0x5dc187867d0cea 0x325a073c33100e2 0x12444398425125a 0x39c65a83950d6a) (w 0x103456687511156 0x32d2073c17709ea 0x23dc0db831b0966 0xa6c326885f0cf2)) (q (w 0x5dc073857f03fe 0x36c29c873d00e2 0x1d24198874b00d6 0x13d42538051005a) (w 0x1ac2068b870a6a 0x1c9464e80bf1872 0x139c68c40bf822a 0x123415d88590ac2))) (q (q (w 0x2fc035840d05b6 0x2fc035840d0bb6 0x178c3e240bf8432 0x178c39040e78f86) (w 0x68409141fd8e46 0xed40fc809112b2 0x24605f82491896 0x1a0c038866b03f9)) (q (w 0x2104034809100a2 0x1c461e41f9817e 0x1440fc82bf03fa 0x1cf20fcc0690122) (w 0x33c03882bb0e5a 0x14404881f90906 0x1faa048c069017e 0x1d4c3a7874b1a12)))) (q (q (q (w 0x24403541f98e8e 0x6840d180948123 0xaf460d842c812b 0x8660f781a3057e) (w 0x9263c385e30f11 0x1ce2133c50904cd 0x39c06d80d10bc6 0x5dc299860e81a3)) (q (w 0x99c33e86030532 0xe540488051061e 0x14e439e80e70432 0x1ac154824901a2) (w 0xb405f82bd057e 0xcc42f183c281a3 0xafc03580e701a2 0x1f5a10cc051005a))) (q (q (w 0x34419882190a66 0xafc028806b01ce 0x70430b402d805a 0x233416382df1b46) (w 0x2fc01686830122 0x103405f884116f6 0x2fc01688410cd6 0xb405f884114e6)) (q (w 0x1d52016c06b040a 0x142035c5e5057e 0x101c0914091993e 0x72a05fc4ad005a) (w 0x34608f802d050a 0x2c430e842504fd 0xb4142825d18e6 0x1cf42a781b48397))))))))) (q (q (q (q (q (q (q (q (w 0x72c09281370972 0x1a9c15680bf023e 0x19f433b887b10e6 0x14417980911222) (w 0xaec06881228123 0xa14048834b05be 0x1ac06b84ad005a 0x24609b873c80d7)) (q (w 0x2fe2708d1b0c25 0xa1415681230e96 0xa1405f41cb805a 0xaec0e540bf805a) (w 0x34605f80d08433 0x99e16f82bb0246 0xafc035821901ad 0x1d52035c5e50eaa))) (q (q (w 0x8662f280d7855a 0x171c59f81631a31 0x1d1c0168285086e 0x6fc2a3428380d6) (w 0xc64a80250326 0x2842ca81851916 0xdd4019825d18e6 0x48c05f828500a2)) (q (w 0xa6e01682bf0576 0xa6c0af809713b1 0xa0c15d82bf0246 0x1d54016806b0432) (w 0x2f8c048406b8bca 0x1441ba81170536 0x8e40a1409781a2 0x2f8c091873d080e)))) (q (q (q (w 0x1441ba8117012e 0x1d5415f802d050a 0xb41428266812f 0xa1404b85f70eaa) (w 0x1ac06b85e5005a 0x9fa035c74f0bca 0xb8204bc71710fe 0xde445740d78776)) (q (w 0x1ac3a384df0702 0x2c402884cb0382 0x10dc212823904b6 0x48c1208a23047a) (w 0xb414282df033a 0x90464c873d0c22 0x6740918da3024a 0xb414282df0382))) (q (q (w 0x5d406b414380d6 0x112c17a82ed0d16 0x1ecc1a884df0376 0x50c3c287d905d2) (w 0x10ec260873d13de 0xc8c0588425086e 0x96c5118c2d1932 0x8e4120823d024a)) (q (w 0x1ac02881231b46 0xb7c0ce81c10696 0x1f2206bc02d050a 0xb820a1c7b30be2) (w 0x19e4345830f088a 0x1eec20981bb081e 0xe5c49987c71246 0x1f3c38c80710016))))) (q (q (q (q (w 0x14401684250be2 0x318439e8c4b0e8e 0x4f40a18c6303fe 0xcc0b185c10ae6) (w 0x56412e80b11bea 0x109421b828505be 0xb41a580d701be 0x25a10cc05100d6)) (q (w 0x1e043be807105e6 0x4f40a182190e22 0x9742e080b10ae6 0x1cf421284370066) (w 0x37c0ac8df502c6 0xb7c06b8c4b18c2 0xb414280510696 0x17c43a3403380d6))) (q (q (w 0x14403580978e96 0x35e0168437084a 0x1c943aa83270e91 0x30b411085750bf6) (w 0x2c412d825d1b2e 0x1ac142848b01ae 0x35e0198115005a 0x2bc427780631c65)) (q (w 0x1441ba8c650642 0x18e01682850b8e 0x1ac06fc0870ea9 0x118c0168a230b02) (w 0x45c08a80630922 0x18e3a080d70066 0x3cc29d84410e99 0x1d3c1cb80630eaa)))) (q (q (q (w 0xce0198c9d00a2 0xa140198e290289 0xf7c6774063805a 0x30bc0af89d904b6) (w 0xa9c5bd8ced0072 0xcc0a280630552 0x1d22019c02d050a 0xcac0e58747145e)) (q (w 0x63c04f8b890a1a 0x1354677875116ae 0x10942eb84a90276 0x1cf408b8be3087a) (w 0x27642a38e0d086e 0x48c09b8c2d02be 0xb7c14d82bb057e 0xb41428033055a))) (q (q (w 0x103a031c05106ea 0x7fc0528b890e6e 0x18c12d8bad1256 0x276409d843d0e82) (w 0x48c706815f026e 0xaec15682bf0536 0xcc160806b050a 0x101c68c4063805a)) (q (w 0x18c156802d01a2 0x2fc09140638066 0x18c15d82ad057e 0x14d433840338066) (w 0x18e019802d050a 0x2a7a035c5390065 0x4d401640a5822e 0x7ac03140bf8066)))))) (q (q (q (q (q (w 0x10dc04b40638066 0x95426980f9084a 0xb401d80510162 0x2fc0fa81ef0246) (w 0x972031c0630066 0x1cf45f180630c2e 0x1441ba81c103d6 0xb401d8285014a)) (q (w 0x1d02031c033017e 0xddc43d81b71876 0x1ac39e837517c6 0xec14280a500a2) (w 0x3460168033017e 0xcc65e82a90071 0x2df43a64039805a 0x1d2430187410e4a))) (q (q (w 0x14cc39e803b06ee 0x2fc08a803900d6 0x25a06bc02d0066 0x97424880b1084a) (w 0x34406b81251282 0xdd42b084e30bfa 0x68c14280510076 0x8e408a8039058e)) (q (w 0xcc05f8063197a 0x15742e34039805a 0xb41428039091e 0xcc29a8033017e) (w 0x33bc1ef82c68073 0x32f462e823d1a0a 0x9c05f81150066 0xa1401c825b04b2)))) (q (q (q (w 0x14e45864051805a 0x964013803300a2 0xb4142803904b6 0x47403589e2804f) (w 0xcc01c8535004e 0x8ba013c02d050a 0x165c072402d9a12 0xe6013873e8067)) (q (w 0x52409140518e86 0xf5c111857e80c7 0x14003808280d7 0x25e4d389808107) (w 0x2fe3a58cdb0ea5 0x2602068c3f70b51 0x77438540d78346 0x3ce3a180e58e9e))) (q (q (w 0x3e622f8bd108c1 0x47612686010521 0xb8209acde50f49 0x29b422e413d8772) (w 0xf4c4e78349083a 0x65c0bf41438c62 0x56614b82950086 0x19ca0afc27b0ea5)) (q (w 0xab402e417f99d6 0x63e075883480bb 0x118c23285bd0e91 0x1b4444287511226) (w 0x1d543a6858906fe 0x14e429f874f081a 0xc3439281230516 0x68e15382ab0552))))) (q (q (q (q (w 0x4fc0de87f10125 0x40c422824b0162 0x4dc0ae873f04d6 0x374415781e7024a) (w 0x24e0d180f50e86 0x22ac03b881f0af1 0x5b41838139037e 0x16242d088ff0b02)) (q (w 0x1d2c3a4874d06fe 0x63c3a7832d0e8a 0x235429c85450a86 0x4fc21585f082bb) (w 0x24c0ae41bd8e8e 0xabc6e881e70a7e 0x1d540d180f507ea 0x3ea049c10900ba))) (q (q (w 0x26b207dcd810762 0x24b41d48c29076a 0x1d520aeca4118fe 0x39422341a388fe) (w 0x77600c840c8397 0x79e42c83090ea9 0x347c1c5864f11f5 0x14d429d81e683d7)) (q (w 0x88629b84c48433 0x1d54231840b0ea5 0x21a111c75110b2 0x90623180878b02) (w 0x95642c875501ea 0x1c1412dc5370e89 0x1d2421284370e8e 0x1d4410c874b1282)))) (q (q (q (w 0x98400042678446 0x9541fa82670b86 0x9c3a180f50446 0x14fc3a6428396ca) (w 0x1bbc22989130e7a 0xa0c3a780ab07ea 0x118c01380f50e86 0xa0e5b288590eaa)) (q (w 0x7441d2812d04ed 0x14fc3a3873d0782 0x1d342c0850f13b6 0x21ec48985d10ba6) (w 0x1bbc3a8861f0d2e 0x1d3c2f283770156 0x1094016412d8e96 0x297c29e85c304ef))) (q (q (w 0x276c3a383c10552 0x244c2e8874d0b02 0x2ac377861f0d16 0x4b43a1874f0bca) (w 0x1bbc30183830e82 0x187c05583770d2e 0x1d24231874f0bca 0x1c9442c87551282)) (q (w 0x88c10c875116ca 0x61a096c2830e7e 0x1d243a383c10a6e 0x1d444a084630442) (w 0x14cc09682670432 0x20ec2624221825a 0x177c3a04285886e 0xa143a383c103d6))))))) (q (q (q (q (q (q (w 0x1d2423182210076 0x8645b287251282 0xa0c39f82230ea2 0x14cc0c341eb825a) (w 0xa1441d87470782 0x1d444a0874908c6 0x3d413382230432 0x29e2110c1eb025a)) (q (w 0x88408483770cba 0x3d43a1825504ce 0x1d54111812d03d6 0x2bf439f412d90b2) (w 0xc9c4018741191a 0x1d143a3873d0702 0x139429b85290a72 0x25043a485c70996))) (q (q (w 0x1d2c5b287250eaa 0x122c2b1885903ba 0x1d0a0f5c12d0432 0x230c2b0812303de) (w 0x9842c085b90b32 0x88429486dc8443 0xba41b681eb02ce 0x122c29984a7131a)) (q (w 0x25042318109091a 0x4b410c88590eaa 0xb9c2998b2683d7 0x7ac142812d1282) (w 0x7ae0f58d7b0432 0x21c0f587570d35 0x21640ee875508c6 0x328a043c12d0ac6)))) (q (q (q (w 0x250429b803d1822 0xc9c3a041eb825a 0xfe42d4821b0443 0x1d240ee808703d6) (w 0x1c9442c87551282 0x21e096856316ca 0x1d543a785e50481 0x8da0eec08710b2)) (q (w 0x1fac25d8753093a 0x34fa0f5c243025e 0x1cfc1108ad701c2 0x25043a481a703d6) (w 0x8643a58b650e4a 0x1d3c2f283811006 0x77404388590eaa 0x21c0f340e1825a))) (q (q (w 0x1d1c68480e0810f 0x14f429f803d0e7a 0x4b410c8941010e 0x1cf429c80e4810f) (w 0x1c2c3a18b3117ee 0x11943928113022a 0x38605586550212 0x77603881d3089d)) (q (w 0x2fd20f3c331061d 0x5dc22841eb8a22 0x88642588fa8433 0x1d243a88d090585) (w 0x3d40e587428447 0x8de1cb852c8397 0x90617c81330975 0x17ca12ac56315b9))))) (q (q (q (q (w 0x98c1348b631682 0x5d4039825284cf 0x82605c820882eb 0xa0e1a9835d09f9) (w 0x5460ab8151096d 0x1872142c109092d 0x20cc2e1429b85ba 0x35c5ef82c48587)) (q (w 0x127c3c042c59b3a 0x30543b742c78f06 0xb9e23883f485bb 0xa6a176c81f16b9) (w 0xbdc330429b81ae 0xf141de8cb50086 0x121418d82830626 0xcc40f386f3093e))) (q (q (w 0x1a5c1c088f70cf2 0x9c3a142838376 0x3ac02b844685e3 0x9c07a844685eb) (w 0x117410a80648613 0xc2408481c708e2 0x3d417a80f90676 0xdd4015802705e2)) (q (w 0xbc42a2873d02e6 0x11c428b849280cb 0xdd4015810901d6 0x1941d4802707ea) (w 0x5ce493825c80cb 0x14dc2a2828d0e79 0x19417ac2f1042b 0xe4c014817280cb)))) (q (q (q (w 0x1400180648053 0xc2636880be80cb 0xc366be8b4b0929 0x197416743139b02) (w 0x9c07a853106ee 0xc6e023826105e2 0x86014802102e5 0xa63a580530e91)) (q (w 0xdfc46e80538e8e 0x1942a0802701ea 0x1961ba802b0ea2 0xc6c03281ff1441) (w 0x1d3a032c5370a7a 0x1d4c215827b07fe 0xbc43a381738e96 0x365a18dc5410a6e))) (q (q (w 0x33b46758537056a 0xc6c0a489e3028a 0x4246b883f4863f 0x3d40254323804e) (w 0x14dc178804b804e 0xc8c39e831f04c2 0x15142a080650636 0xc6e0f0875480cb)) (q (w 0x984025c04b0e79 0xc8e0e8831a863f 0x4a219dc68b05c1 0x120427182ef01ea) (w 0x1244084836305d2 0x4a643185c70932 0x1d243aa80e101bd 0x4a421e8b21092e)))))) (q (q (q (q (q (w 0xbc401380f50a8a 0x165443180210b02 0x14dc02540df8b2e 0x16ec24c81090a8a) (w 0x165c43180df04c2 0x14f436040df85e2 0x141ee80df0a82 0x10ec29b860481c3)) (q (w 0x37c2a080e105ca 0x47c203831a81bf 0x9843a78c7303a2 0x150417885370096) (w 0x8ec61640e18e7a 0x4ec13089e3191e 0xbc429b80e10096 0x12e06f85450a82))) (q (q (w 0x37e084831307e9 0x7da025c0270096 0x12e02580e1886e 0xb4a094c545121d) (w 0xea451f80f507ea 0x98450e80208277 0x3d4142849103e2 0x38417880650096)) (q (w 0x98470e423b804e 0x4242cb85a303e2 0xba431e84950c0a 0xe8c01380f51266) (w 0xb4a142c855073e 0xa1411d847100ae 0xbc41bb865d0276 0x9c07a85410096)))) (q (q (q (w 0x4c202bc0e100ca 0x170c2c085450ba2 0x1264084800104c2 0x9c07a80ab0dde) (w 0xbc4237846300ae 0x24cc07080650096 0x384032804b08da 0x842a2831e8263)) (q (w 0x125c2488109143a 0x19402582f10262 0xea4094402181c2 0x14dc17880570042) (w 0x29c051819a8043 0x12e10f89991aba 0x173a02bcdf7139d 0x732032c2cf0a9a))) (q (q (w 0x129a070c27504f2 0x36dc0128bff0db6 0x24cc21d859508f6 0x1d541c8874e8253) (w 0x4ee1ca89dc8263 0x10dc4b383af04f9 0x22604489d4839b 0x10cc17480330835)) (q (w 0x576089815c8067 0x8ee24a899b1265 0x35a42368d791281 0xa16215834284fb) (w 0xb4e16580f50b65 0xba6212827107fd 0x2cea177c27b09ed 0xc5422f43138656))))) (q (q (q (q (w 0x15ba18ac9af0656 0x17bc3108207077e 0x146c35f86bb0d7a 0x440cc81550a9a) (w 0x6dc22583170082 0x200c1bb887b190a 0xd5c1bf88dd0702 0x2ae2020c49f0b5e)) (q (w 0x16220ccc75107a6 0xf2c04442078b06 0xc6e48584911892 0xfd418fc47f0929) (w 0x127c18343438212 0xd262828750860f 0x22021a5cb9b0ea1 0x9c09f43539a12))) (q (q (w 0x136419c8ac486af 0x14dc1d584d88673 0x5dc3a0435d88de 0xd8e07a82ad0e9a) (w 0xdb421681f507f5 0x33c4968967158a 0x3d421b84350862 0xa9c07a436d86c6)) (q (w 0x7d40b382de86e7 0x33c15483730246 0x3d21bcc48901ea 0x3d416f80af1456) (w 0x26d407a438986c6 0xa9c1c4836306f2 0x1c428c437981ea 0xe261ca889d0f9e)))) (q (q (q (w 0x1ea471e85190f99 0x1d4407383890bc6 0xfb45b681fd134a 0x2adc4b68395076a) (w 0x14d42538537092e 0x1d1c21280cf0a92 0xde41b989b5019f 0xdb61b180f506da)) (q (w 0xd8c1b98a2b015d 0xdb607a836d05be 0x76a03cc0790f55 0x1d441e0807900e2) (w 0x118c0fe80e7131a 0xe541da8d6f12ce 0x14d42538499092a 0xfec41d80f50466))) (q (q (w 0x1e61b683630e9a 0x210c073c5350989 0x20ec03c8747092a 0x1e61b180af06da) (w 0x2cbc3bd84251075 0x190c401868b11ce 0x5c35541db8c82 0x1b4017824105f2)) (q (w 0x83405288d90e22 0x934130826504de 0x3d405b81db0496 0x9f43bf812f02ee) (w 0x5dc3c082490032 0x210c29b80e6802f 0x5c3a38437158a 0x1e1400c8535058e)))))))) (q (q (q (q (q (q (w 0x347470282490bca 0x3d4013836300f2 0x3d200bc74d02ee 0x1d04057802f855a) (w 0x1d02036c74d02ee 0x1b407a803b0322 0x5e3a68177002e 0x1b61d287e91bb1)) (q (w 0x1e63bb85e30ee9 0xc2a052c03b0819 0x8fa00fc16b003e 0x814073cd1b082e) (w 0x8e411382d902d7 0x9c1568b290152 0x3074102419181ea 0x2bc15f81230322))) (q (q (w 0x48a0c8c23901ea 0x2ca411380a902d6 0xb5c11c8027055a 0x2bc0c8819d01ea) (w 0x158c2ef822682d7 0x3d4013803b0032 0x646206816b0472 0x1e607a802700f1)) (q (w 0x1d2a0edc46f08b9 0x217c1d281fd8a6a 0x1cfc3a082950c9a 0xab400b816b03fe) (w 0x89e0c880f5004e 0x9c39f81ad0bf1 0x4bc0fe41ad81ea 0x21140d68bc90483)))) (q (q (q (w 0x14943a082950c96 0xafc0ff873f0e9a 0x9c156801702d6 0x5ae113819101ea) (w 0x21141d289d11775 0xa54326864b10be 0x64609780f50416 0x1e40c88bf90ea1)) (q (w 0x12b4253816b002e 0x6b629b876880f3 0x9f4393876b03f6 0x1d340c8877716ea) (w 0x9c03c80190516 0x1d0407a82d9002e 0x1e605280f505be 0x1e416f828b16f5))) (q (q (w 0x1e620680f5014a 0x14d43e785e30f99 0xec11981228323 0x3d415482a70322) (w 0xec4ac80f48323 0xaf45018560844f 0x79c398850f072a 0x1e8403881fb11fa)) (q (w 0x19e447b82270a6e 0x82c3dd82950c9a 0x1e043b687c704fa 0x6429a87cf0e32) (w 0x5c07a80270076 0x1e620680790322 0x126a04ec0270139 0xa3c0b38ac5019e))))) (q (q (q (q (w 0x48a067c0f5004e 0xb7c0678233012a 0xed407a811712b2 0x4bc39f407980f2) (w 0x3d401381fd012b 0x1dac19881ac819f 0x1dbc16e827d0a06 0x59e00c80f5004e)) (q (w 0x1b4265823d0245 0x59c3a681fd0032 0x33c0d8862711fe 0x2940f781f50a6a) (w 0x5c07a80790382 0x347c4e14019881a 0x2c5c00c406d8e92 0x259c23a407981ea))) (q (q (w 0x7d423b861910b2 0x1e607a801900f2 0x1c463c8c9d092d 0x9c04a40a581ea) (w 0x1cdc14c409581ea 0x33e313884b0e82 0x33c0db80950e95 0xb040528535002e)) (q (w 0x6403c80f5055a 0x2e3c09f409584b6 0xa6412580d30162 0x82c42588450ea2) (w 0x6dc5e486270c52 0x1d043a982710482 0x5c013873f0e9a 0x25405282ad197a)))) (q (q (q (w 0x96c00c807901ea 0x2e0a03cc0af0033 0x2561dc849d0ace 0x29644883691a35) (w 0x4940e0801f1b1d 0x3d200fc1b70366 0x1d4414a820b0072 0xe5c18984088073)) (q (w 0x2cbc3888bb30efe 0x1dec49980b71336 0x21cc01c87850eca 0x7c31386291096) (w 0x10f43a885d90e8e 0x2942e08425086e 0x5c013828b1a5e 0x1e4156801902d6))) (q (q (w 0xafc091854101ea 0x7e07a80790576 0x6cc03e81d300dd 0x5c07a8027036e) (w 0x152c6ec407d8032 0x1d94163878109fe 0x1a9c01c87850f06 0x189c314884b11fe)) (q (w 0x17042ec8d8900fa 0x22443a881230516 0x9c00f84a70a8e 0x640b58017034e) (w 0x1e415d82bf055a 0x287459d401f81ea 0x1f4067846f1aca 0x58c0d282df022e)))))) (q (q (q (w 0x151c44881230516 0x5ac00b81a7094e 0xafc16082ad0032 0x7c07a80790576) (w 0xaec15f801f1496 0x81200fc0f500f2 0x7e00f80398032 0x1e65f18639015d)) (q (w 0x7c00c82db03e6 0x236a03ec03901ea 0x1d2c39f83a50416 0x3d401381d30e82) (w 0x29415687510e16 0x45c5f18541015e 0xa2c03e82df0e9e 0x640b5801701ea))) (q (q (w 0x2ba00bc039003e 0x5c00c80f50cd6 0x5c15f80ae802f 0x8ea00bc01901ea) (w 0x6608b8b431b56 0x7e44885950181 0x2dc17983c10239 0x4fc03c83528073)) (q (w 0x9c21284370e8e 0x3d400c80170a76 0x2bc5a183950c72 0x2bc00c895b01ee) (w 0x2bc15f80f5034e 0x1e600b853301ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,70373106712608),(5,37783101309046414865981457),(10,1139539913039618263),(11,15704530991),(12,139104932602001),(13,1121499123834839191),(14,986407629835854027),(15,626472924476844998015682232492),(16,136903090692231),(17,1094477526070321287),(18,139104597401805),(19,1581239),(20,111834272426527463511351346),(21,133603213631566),(22,12618608887587232473170),(23,16980074625),(24,5679292591859628314865799461519377),(25,75264598429080214484648136),(26,62870636635062723996123271),(28,284757342233191817945167577126),(29,136905372213377),(30,1094496220117393614),(32,21270163236108662985882585866734747686),(35,1695790),(36,76473745650164371560194248),(37,8966135553199758074039),(38,7505090787060779112545626662371378),(40,524342),(41,111834272426527470155358258),(43,76171477315281166639186055),(44,73148646198845036336513074),(45,73450766923757856256327884),(46,16980074529),(47,100065692762255),(48,9187532511981139058898),(49,9187320822455069933703),(50,7708107969703015840642138135601208),(53,1094498968694907027),(54,104580717454789898616406075),(55,8855473083357954695207),(60,136899936133167),(64,1090001416650145997),(65,113259563843727),(67,1810632),(68,8486475169637500330190),(69,1053957225595887754),(72,100616656707630),(73,102816082436129),(74,97863179329587),(75,9335174031209676570792),(76,6937153602761000305435512970862614),(77,28110587807869520008265734),(78,76171477090079192420450460),(85,3383424),(86,136352328237113),(87,16913399937),(89,66801232157986431163744398),(90,7708108006276379245455877534654496),(95,113648177664733993184927800),(97,1094495120135479430),(98,14362787991),(99,842273747645841542),(101,1139547611231617217),(102,1859630),(104,1135043461982658740),(106,1116992771736477728),(107,1139547611231649965),(108,1053963273782313099),(110,136903157883037),(111,136903090765857),(112,7707625170971742303089255634182201),(113,102814874558598),(114,131951059542065),(115,76473745663677369062719657),(121,131954281414705),(122,1572993),(124,8929210537655118545042),(125,136899936362641),(126,120410483466397),(129,3440768),(130,7932924208295196278922),(131,972895727079022663),(133,175926222913568),(136,8929210537655454359691),(141,222104838832168),(142,26297162157928486757777430),(147,8782600290678451883182326737420302),(148,76473745663668573439705281),(150,16242155720),(152,1135039054674198608),(154,8855473096552094556231),(156,788223404620783751),(157,136903963369553),(158,1540347076943732758),(159,14362787863),(161,8966176086696251818199),(162,1121499123901980838),(163,576511335945879578),(164,1121499123834757255),(165,5111642644108036047927687804731526),(166,299484874279789291133718708589409509490702),(168,1612345298024603689),(172,777458383382388615679209488424),(173,9335156016261411594400),(174,14429692049),(175,16643530809),(180,544971292731113504),(185,1117024664418967617),(186,38689426612764127604891659),(189,13355924648406880313355),(190,17531343052985563827470346),(191,73450729886136926427529366),(193,1950176290154143782),(194,9187577528181639495814),(195,8634058124473125273682),(198,1139544312092696783),(199,120409073909917),(204,94909679841768689449713723),(205,1094477526070411414),(207,139102919458976),(209,14832345212),(210,139104932765880),(215,128657490829387),(221,3506304),(222,7896026189056734715983),(226,13208765039629923311714),(227,105563586428961),(229,131954281414688),(230,75264598474124457431146702),(237,139102919475354),(238,279805581928444819058503049233),(239,9187573047676252905653),(240,68723839205408),(245,13577366650333239771216),(248,576496490189815840),(251,972895730905047175),(252,108208011521560239842902054),(257,14020088512500382474269),(258,16644964481),(259,563016481593237611),(260,11437373171306787553299),(264,1121502421832769696),(265,109417084915129649931706447),(266,13892067360),(267,68727060914268),(268,576519580135317530),(269,133606837543093),(272,1878064270491967514),(273,103372086837130244748140566),(277,896306371543924372040243961903),(279,1540279456911474758),(280,842269349062525062),(282,15975402816179129434141),(283,111225898279994890541080593),(285,1121517266447630481),(287,1139547611231699154),(296,1139544312495554773),(297,4722830383870988599310),(298,9298280541962477576307),(307,960732746783178471124440047654),(313,1441222253865246752),(315,12618608893642465271890),(318,136905372688544),(319,1540279456911376406),(321,316947410622438424082054242318),(322,1540297598853234743),(324,1121529913448865973),(326,131945757794336),(328,1540278906820018198),(333,1139547611231650008),(353,75264635376617605148655798),(354,626472924476808984062875590812),(361,35737819283488),(368,1540279456911474710),(371,121510733283361),(372,977347647177023543),(374,73450914353572713774268550),(375,8120705056),(376,1499200),(378,13893034016),(381,576524531696025650),(383,1121528812863414441),(384,1558295504352788506),(385,986391134678147211),(386,1040450275608486038),(387,896306371617738378730550288463),(388,931007081019862647212843343928),(390,1121511220073201821),(391,1504246261309063182),(392,1504246261309030414),(394,940943845723931660218104897634),(396,1504246261309063238),(397,8966203113791641288919),(399,139102717739165),(401,1134969232866795552),(402,76171477315281164759916679),(403,8965694149300729634845),(404,563016481593032760),(406,131957099831405),(409,576491542320398358),(411,576527278595825714),(412,139104395911328),(413,1932092624492707862),(414,1441214007527989280),(415,76473229078273864857125019),(417,139102718001185),(420,9335174026812032729202),(421,1017933926738837618),(426,1630361895557636173),(427,14362877975),(428,118760746262673),(430,139104395944096),(431,198465338834984),(435,13872514559911175839800),(440,576527280542253112),(443,3539072),(445,73450582442805770187129014),(447,3408000),(448,3473536),(449,7708172398800220013494626989596701),(450,38690238400125353480118301),(451,16644571168),(454,1925166),(455,11806492730053185962031),(460,16644923521),(461,11142887365099632590862),(462,8634062628076712550547),(464,9187573055373639868629),(483,10470162465),(486,4722884455657577693222),(493,599232500292505204447992463560),(495,133603213631635),(497,8855486620552029077654),(498,1892398),(499,1035949424760234190),(500,563013732679901276),(505,544997684231667760),(506,12886179873),(510,1121502421430042769),(511,544997684231733304),(512,1094492920978464918),(513,576524531696156754),(514,544999334170386520),(515,76473745650164369345388712),(517,68727597850716),(519,70372704010266),(520,4612194984014454849553),(521,28455182449),(527,7708172342585058639872490431930394),(529,576519580135342127),(537,136903762043084),(544,563012083009585200),(547,70373106647072),(548,1139547610560651451),(550,4722830383871055749134),(553,62126769430560),(555,105565331071033),(557,576523978181894170),(563,120960776151197),(579,4722875446807444709393),(592,61479310120983581885907971940762877992),(593,9298253506070055223452),(606,75264635367604908268863694),(607,576527279736946744),(610,8486497688185728516296),(618,14362534027),(622,4612231016110881308737),(629,94909310780768273616486447),(633,1139547611231822045),(643,130305953980587),(649,73450914547251691101208776),(650,9298023770806375309376),(655,105556874756128),(656,35063091929836598069747738),(659,9150638968851158327395),(692,990912320115400731),(696,15827788350986566361114),(702,1932092074401251350),(706,864791189852258327),(708,68727262290027),(712,297140974715081595626671513649),(713,921139219441970303187357696050),(717,508942495779250208),(718,38689574294820702671994959),(720,4722852930459380867114),(726,7708226811946787259666526789640240),(730,1089987120515678387),(734,8966171583096624259217),(738,576527280542253111),(752,104581012674759272432328730),(755,2482304),(757,886434588447054839993682411584),(759,213856219643910),(760,4722830402015615115286),(761,213308745809960),(762,222652312666118),(766,9187514494833112236232),(767,6899915547366716153995),(768,2810167),(769,3547451),(770,9187577558973267247304),(771,216057524879400),(773,3514649),(774,3408064),(778,220455571390504),(782,1139547611231617208),(783,28723617905),(785,8634062628076712738963),(791,8929278100444950724658),(792,1094495670428688586),(793,111230030490289986723242032),(794,111230473644551595707138096),(795,111225787599529898595065903),(796,139104932716704),(802,3547447),(809,136355885244595),(814,3547457),(815,1441220604597829680),(818,1824024375511933004),(819,118761216123083),(820,224306009833544),(822,1139544862318362829),(825,73450729886136376067539078),(828,3481935),(829,3514703),(837,3514711),(840,3416411),(843,3514715),(847,9298212923639857995875),(848,12322906976431257542726),(851,3449191),(863,37480832969660159670714408),(869,7674638260567306018956),(872,138555109056627),(873,3449203),(878,9003105606939157643476),(886,106114953125934),(889,4722848418613416312911),(898,38689869442725882091987023),(899,139104932995244),(923,119857236893723),(940,8929174493463661822102),(1013,13208413754460270542886),(1025,3481959),(1032,37783101309046965024325649),(1039,1094477525801844870),(1040,11437526296992653131814),(1052,1139547611231568050),(1055,10537107520),(1058,3449143),(1061,3416379),(1066,121510733422799),(1067,139102718124192),(1073,14228791503),(1081,3449175),(1085,3547439),(1090,3416445),(1092,869293696008708268),(1096,1139547611231699122),(1103,1139547611231748312),(1108,128650578813027),(1110,3481969),(1120,8634062630277010899082),(1129,8633918497494601515146),(1132,32340684347767820887670790),(1134,3416435),(1139,108202661326189092844003375),(1140,3121467),(1147,3481963),(1148,9335169527061367455956),(1149,1414193508872806426),(1151,3416427),(1155,11437765008663691845682),(1156,120411020452000),(1157,132505916866767),(1161,1711436585461702748),(1166,118211393167510),(1169,129207314825421),(1172,120410617782426),(1174,14564384972),(1177,16711885004),(1183,9298280542513307254996),(1184,14832853192),(1185,8486466157489234174016),(1187,8634112159971199967296),(1194,8486326530506415587462),(1198,138555110105300),(1203,16174973137),(1210,1094477526070542490),(1213,14765596832),(1216,1139547611231781084),(1217,1950121864529895450),(1219,1094477526070509718),(1220,1094495120471548054),(1222,133605831188693),(1224,136905573990569),(1226,133605830647955),(1227,98416760938634),(1228,1094498968359362743),(1229,120960037953681),(1233,136903627784342),(1236,1441220604597829664),(1238,1080982672120594589),(1239,13356005721448725102666),(1240,1099011914909311159),(1249,12766200854575686836250),(1250,824257699399393415),(1251,109412029908202684592807978),(1252,7342742365850772844723108072390698),(1255,118761685926023),(1258,8486475169637500305608),(1260,1121523865061089449),(1261,9187577558973267239112),(1262,136903963369680),(1265,8486331036855090659496),(1277,1080992019110232231),(1280,9298276039463033012434),(1282,986403780672577675),(1286,1117010369292337312),(1290,139104597409992),(1292,98416425255046),(1293,1040450275608510671),(1294,1121516718302814411),(1295,11806425149669825175584),(1300,38689795678261536532856864),(1304,133605831123122),(1310,195164521971718),(1312,13758603409),(1321,1121529912576630989),(1326,9187559539076595622088),(1331,1666466560019808338),(1335,972895731106144394),(1338,37783101318056363772248104),(1341,9335151511563212128460),(1354,8929206035155875692742),(1361,118207567044679),(1365,8929066404872709161106),(1369,8929215044004330766538),(1370,1090000317138518221),(1373,11806479223655571660841),(1378,132505916858528),(1379,1089990971021205705),(1380,1666466566462398514),(1383,599233709255209296722970951818),(1384,599233709292125307270466224332),(1386,120960977551443),(1389,9298280542513307295960),(1395,1121529912375042229),(1402,8892393620597372199057),(1403,130306826453197),(1404,9335174031209609765079),(1406,73450729886136926427529384),(1407,4206335084795594637352),(1408,100065692762251),(1412,9335174029561080512725),(1413,113809252556943),(1415,1121530462131069129),(1416,13651153627726985224245),(1419,16980123816),(1420,1842034374364004401),(1421,13208413748962376736809),(1423,777460801234050365134383431720),(1426,1121529913046376658),(1428,102266796662930),(1429,1094477525197996179),(1430,9335151511563212128465),(1431,12618090910408166268950),(1432,11806479192864816627729),(1436,1117012018962530509),(1441,139104932724896),(1449,37783396502006285545832488),(1458,14832697501),(1460,1819489987075645487),(1461,102816485294234),(1464,120960977551507),(1465,120960171901073),(1466,12953387165),(1467,1121529913046163637),(1473,124258908258418),(1474,13651113095330338922551),(1479,1094495120403939478),(1481,1135012671227568284),(1486,1094498968963571893),(1487,73450582456316567458594962),(1488,8929066404873044705419),(1494,599232499111764944048062873734),(1495,31131758528153741401669642),(1497,8855274904080005603375),(1501,11437499272096421175334),(1503,1121530462130847905),(1513,995414278797525149),(1516,1121517268058628256),(1519,9335174031210079281335),(1520,79170139185167),(1521,113259361722383),(1525,13577312602188029632529),(1527,129207314784410),(1531,1441220604597764128),(1534,995415378779332754),(1538,9298276039463032750258),(1542,968374537145409671),(1544,1974499),(1545,9298140916629864972444),(1549,1135026966354985116),(1550,1121502421899878560),(1553,14765260889),(1555,6494042137350181625991),(1556,14228791441),(1561,13577348635934797389872),(1566,1974318),(1567,12214345785),(1572,132505916866772),(1577,13355929156955920621615),(1581,16643727447),(1592,8597218685024632193230),(1597,1121514518809747640),(1598,990911229463224480),(1599,118211460300960),(1600,121510733488343),(1608,9298194954321929101383),(1610,101167351849095),(1614,12953329680),(1615,869283246352506959),(1618,1080981022718935184),(1625,940910601334199779887437021270),(1630,139104932995265),(1638,842273747646120104),(1646,1099011914909573335),(1647,1094495120471548039),(1649,869297544769044625),(1650,1058466323049701515),(1653,1094477526137757831),(1654,6899911046515666509959),(1655,1121515614361501830),(1656,10403111055),(1658,136903225057464),(1659,131951059410991),(1668,126457662332999),(1671,1892458),(1673,11437499272096421175318),(1682,1094502817254269129),(1694,37783396502000237560561704),(1697,13208337187768711438383),(1698,16980074664),(1701,1914089222441812010),(1706,118761148645521),(1708,118757994504337),(1712,792729753094307879),(1716,136905372696736),(1718,891425031574052344718489354278),(1721,136904030511321),(1722,1396182408629633046),(1725,136903157973152),(1726,1121517817142968477),(1728,136903157612701),(1730,950361788171845811),(1731,132505916383377),(1732,120960172171409),(1734,139102718066848),(1735,1089998668676251814),(1739,623997044361407791257462661287),(1745,12282405030),(1750,1121528813198770333),(1752,76169411027718040785748122),(1753,626472924366146531820909822121),(1755,76473745663672971553325268),(1770,936862535504150543),(1772,108203104088588605979025455),(1774,15975961310911032246286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542921 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2efa03ec53b002d 0x3d4013848b0bb2 0x1d1401c8748814b 0x327c3a74039825e) (w 0x1d2c01c8745029a 0x82c5f180f5004e 0x1d0405789810ea2 0x3d4013813f0e8e)) (q (w 0x175c4998bbe8073 0xbc01380390a3a 0x2bc05280170a7a 0x3d408b803b00fa) (w 0xcfc5f7402f80f2 0x2241ed83b70952 0x277421b8cf50196 0xb640d280a5005e))) (q (q (w 0x2bc00b853d057e 0x3d408b803b00fa 0x3d4013873f00f2 0xf46928940805f) (w 0xbc1cc80168073 0xbe1dc833a802f 0x36ca01dc8390ea1 0x14e410240798866)) (q (w 0x30600b838c80fb 0xafc00b88890e79 0x3d2067c0f50576 0x14843a440f7962e) (w 0x53607a82c10e6e 0x19e464f8d090631 0x23ec326874f0e8a 0x358408e416381ea)))) (q (q (q (w 0x24a417980830772 0x34c3a58745159e 0xcac1a0819302c6 0x1d1c09f8ab315a2) (w 0x30415682bf004e 0x15142a18117197a 0x1cf40678c1d014a 0x3dc14581a5002e)) (q (w 0x20e3a8820b01ea 0x117c36b80d31305 0x1e41dc83610ada 0x304041806113ba) (w 0x2942a1828b197a 0x1cf406780f7183a 0x82c2c080f5002e 0xf6a030c5950ea2))) (q (q (w 0x10dc4ee808919ea 0x1d44030814d0e8e 0x15142a185810b2a 0x1cf40678c1d014a) (w 0x3dc14581a5002e 0x6bc3a2406181ea 0x1d44040873702c6 0x29ec2a285430582)) (q (w 0x2942ee8cbd0182 0x1844c884370e8e 0x1cf407b80cf183a 0x2ca2030c0f5002e) (w 0x184073801f0152 0xafc01380f70516 0x30407a82ad0576 0x1cfc00b873d00fa))))) (q (q (q (q (w 0xab43a080f5004e 0x30143a8401f81ea 0x1e62bc875080c3 0x1cf429c801f015d) (w 0xb0c3a84017802e 0x1f61cb81dc803f 0x1914040c01706ed 0x1bcc2e584028107)) (q (w 0xcc41c088f709fa 0x2cac3a840a5802e 0x1e4c1038794815f 0x39428f40c18f36) (w 0x29d42d640cf8e86 0x5c167827504f2 0x1d52072c6691632 0xe3a073c7430cbe))) (q (q (w 0x5c0dd40f5802e 0x43e087870a81ef 0x17ac3ca411d8e86 0x82c1318158829b) (w 0xf4c3a8416382a6 0x5ae2bb875082cf 0x16920c8c57b0ea1 0x207c3a841938ac6)) (q (w 0x6c600b82d4835b 0x8a20dbc017059d 0x158c1f041bb8ac6 0x7762ca875083a7) (w 0x1d420f3c0170b61 0xf643a841ef879e 0x7d61eb875083e7 0x15520fdc5750ea1)))) (q (q (q (w 0x5c2a841fd802e 0x81e00b85ce840b 0xb4210fc21f0ea1 0x5c2ab4227802e) (w 0x8ce2b1893e8453 0x1d4211ec9990ea1 0x5c19942419402 0x96e4c387508493)) (q (w 0x1d42137c017066d 0x294c3a8425184a2 0xa2e2b188f884f3 0x2aa147c5631529) (w 0x5c1b840ab802e 0x40e00b8102857b 0xe0215fc01706fd 0x26343a842c3802e))) (q (q (w 0xb3e5188750858f 0xe12168c0170705 0x5c2e942d5802e 0xb662b18ad085af) (w 0x2b1a16dcaf90ea1 0x1b743a842dd8ac6 0xc4e57387508617 0x2ad2198cafd0ea1)) (q (w 0x5c38243338ac6 0x9ce00b8272866f 0x2eb219fcb9f0ea1 0x2e743a843418ac6) (w 0xd8e5ef875086a7 0x2e821b4cb770ea1 0x158c56d436d8ac6 0xdce00b83cc86e3)))))) (q (q (q (q (q (w 0x1d421bbc0170805 0x337c3a843799122 0xe0666e875086ff 0x1d421c1cceb0ea1) (w 0x5c20743859362 0xe2e5c787508713 0x108a1c7c017083d 0x5c2234391802e)) (q (w 0xe7e30e87508733 0x3521d2c5631b2d 0x5c22640d5802e 0x158c00b8cb28757) (w 0xeee00b845a875f 0x1d421dec017090d 0x128c3a843bf8a26 0xf1600b84be8787))) (q (q (w 0x1d421e5c6730ea1 0x158c3ac43a18742 0xf3e2008750879b 0x442192c3250ea1) (w 0x26543a841118ac6 0xf601e875087a7 0x1d42129c01704a5 0x18c43a8437b86f6)) (q (w 0x16e02d875087af 0x61a0a3c017028d 0x5c1934187802e 0x158c6c743278ea2) (w 0xf764ba875087b3 0x7c21f0c563159d 0x5c09341f1802e 0xf6e2b183da824f)))) (q (q (q (w 0x1d421fbcdb70ea1 0x227c3a8423f847e 0xfee279875087f3 0x179a200c5bd0ea1) (w 0x5c2f84403802e 0xa2614487508813 0x1d42206c0170b41 0x158c2f0421b8436)) (q (w 0x105e00b859c881f 0x132015c02b0ea1 0x158c02c404d8ac6 0x66e0cd875080b3) (w 0x18d220fc0170c65 0x158c5554423802e 0x56e2b1815a885b 0x1d42218c5630c5d))) (q (q (w 0x5c17d43df87be 0x30e061875085f7 0x1d42011c0230ea1 0x2c943a841df83be) (w 0x3e62b180f8888b 0x1d4206bc0d70ea1 0x25c3a841438286 0x600b8000812f)) (q (w 0x28a20dec0170379 0x5c11b4447802e 0x2fe00b80be846f 0x4b2225c0170b89) (w 0x1ac3a8412d8ac6 0x88e2b1822280d7 0x5d20bfc17f0ea1 0x5c10c4175802e))))) (q (q (q (q (w 0xa0e00b82828433 0x1d42019c0330ea1 0x5c18441cd839a 0x19600b80648613) (w 0x1d4214dc29b0ea1 0x26243a842ed85da 0x113e2b185b4889b 0x1d4202bc0570ea1)) (q (w 0xb143a8418d831a 0x12e0258750858b 0x102094c1290ea1 0xc6c3a84041802e) (w 0x5e00b80b48637 0x1d4205ac0cb0ea1 0x32940e940398072 0x1e444e4878e8197))) (q (q (w 0x11942b880f688a3 0x11ce0b388c088b7 0xa6223ac26b0001 0x36e06d8465071e) (w 0x352a14cc20b0491 0x81a1c7c2c3093e 0x2ac32a447791d2 0x1d344548c528907)) (q (w 0x47c20344858e96 0x101e36c8592823f 0x40a243c13f0811 0x1236597848990e6) (w 0x3562247c1ff0321 0x8ac1f244938226 0x45463e84668457 0x11f41d18c7e88cf)))) (q (q (q (w 0x119e08a846716ca 0x81a24dcbd30929 0x372103c657110a 0xf206ec115061a) (w 0x3543a1430d88e2 0x1c603883aa81ab 0xece27183b315e9 0x35a251cd430f21)) (q (w 0x14f401e40d787f6 0xf4c050838a87f7 0x123a19fc33f0696 0x15f407b448f8b02) (w 0x120e24181b68953 0xe3a060c0c10f31 0x28c58544ab8a22 0xeac19e80508967))) (q (q (w 0xf1c67b874f0e96 0x1cf403484710966 0x8462d405188be 0x122417040218012) (w 0xee405884d50042 0x68a010c7470146 0x19543778737002e 0x126408480ab028e)) (q (w 0x1d241dc89dd08c6 0x1d5423f87368347 0x1d2423184dd028e 0x1d3c1ff842f0922) (w 0x1d040d1875302be 0xee41ba802b0186 0x15043a580270e86 0x10540fb853710c6))))))) (q (q (q (q (q (q (w 0x33c402840c38042 0xd1c32a85450726 0x14dc061828f0156 0x2420c88630a82) (w 0x28c010841503ee 0x9840c2815e80a3 0x30c013851e8187 0x12441d4810f01e6)) (q (w 0x1441f883ef1216 0x10540fb80270e86 0x1242010c0a30042 0x68404740518166) (w 0x2ce01080c4811f 0xeaa061c3e90ea9 0x1fc585873d19ee 0x774302407f80d2))) (q (q (w 0xf244318050818b 0xe4c333834e80a3 0x33dc1f98752828f 0x1504302874b0e9e) (w 0xea443183a707e2 0x1440a383950746 0x28c2a2805f0e7a 0x2cc20c84150042)) (q (w 0x28c0108b010a7a 0x17e130825880a3 0x35d2059c1d30079 0xfac2c84147816e) (w 0x162410b80010732 0x1d0c079810a830b 0xa0467681448343 0x14418241218242)))) (q (q (q (w 0x58c5fb41a39436 0x19b421941639352 0x96a0fbc1dd0536 0x4840314281898e) (w 0x48609f84a880c7 0x7da182cc2913b9 0x43c00041f7807a 0x5840b2808d05e2)) (q (w 0x8c1c1812304c2 0x40415782b301c6 0x78c613408d81fe 0x12d4083856e81c7) (w 0xf241f3845c81ff 0x117c5b880f08203 0x21cc684827e81e3 0x248c49641078206))) (q (q (w 0x89a0a1c1670286 0x1cc2f7410d821a 0x141c145407380ea 0x7fc2c0807880eb) (w 0x596000879482c3 0x42c1138153163d 0x51a085c65d0c06 0xee42474147825e)) (q (w 0x31fc23d849682a7 0x23604683dc83c7 0xa2e15e848f0491 0xb12059c0b317f9) (w 0x36b46b442af804e 0x7361d381cc8567 0x25540ff845309d5 0xafc42585410a7a))))) (q (q (q (q (w 0xdd401580030e9e 0x9c07483f50042 0x8629b85450e7a 0xbc401382e70429) (w 0x1d02162c34708be 0xdd401580d30712 0x15042538b8303fe 0x8616280210a7a)) (q (w 0xbd210ac2150e85 0x1102162c02707ea 0x1441a042e7872a 0xd1c003800308c2) (w 0x15142a080e90042 0x24744a040e9858a 0x117c5028051058b 0x3a408880ef068e))) (q (q (w 0xbac09040218042 0x215416283930e8e 0x118422f83b900a2 0x1f52074c021068e) (w 0x1fc3a541118816 0x8400385370e7e 0x1d02003c0e90a82 0x1cf429e874d0432)) (q (w 0x1c07780d30a8a 0x860b3845c800f 0x1faa035c06b067d 0xcea03fc3ff1546) (w 0x112c12480f70aca 0x1d1a05bc271016e 0x57c07340e98446 0x5ee19a817a8243)))) (q (q (q (w 0x10e14a8043052d 0x182020c041071d 0x9c41e240619822 0xd642a184c48447) (w 0x27421b823b1aaa 0x424049815d03d2 0xec44968d8c813b 0x42404e81e3075a)) (q (w 0xca40648298813b 0x1d241158d0e8193 0x1d3c1ff81990e96 0x1254562842501a2) (w 0x32430188f7061a 0x1d4c13080810586 0x1d040f28c1d05be 0x20fc5ba82c10572))) (q (q (w 0xf1c23387450556 0x1cfc1658109013a 0x21c4cd409d804e 0x21a064c435125a) (w 0x326064849506b2 0xb7463f40d18212 0xc345b2847d08e2 0x3441e384670212)) (q (w 0x1d2c27c8d0e8333 0xffc0d981fd061e 0x21ec3a78cf70e8a 0x3dc04086c30cf6) (w 0x1d4c1388be30156 0x2b142128437072a 0x119c0cc8495092e 0x27439e80d1078e)))))) (q (q (q (q (q (w 0x276013873f0212 0x4bc03f80b10495 0x3461dc8b8280ff 0x2741fa815d0239) (w 0x666184874e813b 0x74a0d9c7370775 0x6fc39e40a7814e 0xbf4028841a837f)) (q (w 0x1940f34051923a 0x5bc122829480cb 0x49c03985f304ce 0x21ec166826904c6) (w 0xcc172805a80e7 0x441b940338866 0x60439e400f801e 0x49e11b870a8023))) (q (q (w 0x239c12681ff0129 0xbc1454095825e 0x7bc222402f81ee 0x1d1419b87488303) (w 0x1d120f1c7470e96 0x2620f2c74b090e 0xdf44d74099891a 0x1d341e080a483cf)) (q (w 0x1d1c45487490eaa 0x2ac32a8162814b 0x3420b1c2bf1096 0x70c08540d183fe) (w 0x7a651e84a48217 0x782086c27b0219 0x2dca085c0810216 0x16a0fec47f0226)))) (q (q (q (w 0x16e235846d1902 0xd740ad8b2d033d 0x6340cf415b88de 0x16c00e83d6831b) (w 0x2dcc08e401d8346 0x83c5d7405b8212 0x143c1038226833f 0x30a44bd8a0c8347)) (q (w 0x81e23f815d0226 0x50a107c36514f5 0x1ec39e423788de 0x10a421380e080f7) (w 0x8161ad820481c3 0x19613a858f00c9 0xe541ff82cd0451 0x11fc18f8497084a))) (q (q (w 0x532114c4cd0212 0x7640d8414d928e 0x105412e41b184d2 0x25c11f8287026e) (w 0x10e412a40978536 0x34c23b8296826f 0x5ac22e81ff0b02 0xb6c25e42459706)) (q (w 0x299a124c16703ba 0x9564ea86050772 0xee453d8af70bb9 0x99e2b5856f0b02) (w 0x45c24a83591281 0x59c13c803284f7 0x9e608a8ac48067 0xa5e484894117b1))))) (q (q (q (q (w 0xa6613d8d730475 0x49426582eb07b1 0x125c4bd83b68573 0xd8456a802c858b) (w 0x125424b82c5084a 0xb3610583908597 0x12a216dc3bd0e79 0x8240f480bb012a)) (q (w 0x4bc17988e702ea 0x1a9c040864509ea 0x180414240bb8206 0x6f43a54175828e) (w 0x7a601387450ea6 0x361411f4285997a 0xb3461e42f186f2 0x215c2128222859b))) (q (q (w 0x4bc09581588447 0x2fc5dd841f0b0e 0x180c0de82710192 0x20436186df0c8a) (w 0x1d04013820b0156 0x1334111874509ea 0x4ae3a9874f0e96 0xffc11b83fb1845)) (q (w 0x4ac1388027037a 0x1d2c26682230e8a 0xb6a095c7530e9e 0x327429e87450a7e) (w 0x1d3c3a584cd0256 0x2c407f412b8ea6 0x1914454820b1a26 0x40c36986a70102)))) (q (q (q (w 0x7d4112807881ff 0x1d1c07f82bb06f6 0x2fc2128c5b0b02 0x2ac36f827107fe) (w 0x1d4c266812b094e 0x9c3a0874f0e96 0x11bc00a849481ff 0x4ae21580b6802b)) (q (w 0x1d1a0acc15b0319 0x6431c80150596 0x1c078401588de 0x2f8c1d5418d868a) (w 0x88e1c681f599ee 0x11bc00a8115031a 0x1d2c07b868b0032 0x1d2c31c8222802b))) (q (q (w 0x144024418d8032 0x4a405a4049886e 0x12411141298442 0x63408a87370252) (w 0x1d2c00c82bf002a 0x82c13340158e82 0x11bc15d82f11152 0x4a20c6c741004e)) (q (w 0xafc06e80490e6e 0x1b4c3a5818d0e82 0x12600a84a70206 0x106c05a80a30195) (w 0x1d1c17584370842 0x1d141cb84170d42 0x1c2c0c687490092 0x1d3c3a5874d0032)))))))) (q (q (q (q (q (q (q (w 0x1b4c07b867b094e 0x3fc00ac0150206 0x1d4c13881988093 0xf0a051c0ab0dbe) (w 0x2d60a183bf08e2 0x127424581c50835 0xcfc0a18167016a 0x9c051853d03d2)) (q (w 0x1d5420988030ea6 0x7d205ac74f0e96 0xc9c39e872502ba 0x1d140de80ff8a7e) (w 0x2d43a480a30a7a 0x1d043a587550ea6 0x2e12051c049004e 0x1d043a588a90da2))) (q (q (w 0x4a608186d3016b 0x316c0eb82710061 0x11a46c4870b027e 0x1c9416b820308c6) (w 0x7ac619839501fa 0x1d4c3a6832d099a 0x182c3a7874b0eaa 0x2ac37786c301ee)) (q (w 0x9c094833f0e8e 0xba424d40fd894e 0x1d2406d8725022a 0x1d2c3aa87530e9a) (w 0x3dc34b87410e9e 0x2ac37780810c06 0x3240de40fd81fa 0x4c464f83970e16)))) (q (q (q (w 0x1d4c3a68745099a 0x4a6013874f0e96 0x28e02480a301fa 0x3f63a582990445) (w 0xb4439280fb0445 0x3f43a487550e96 0x1d1c05d873c8287 0x1d240a180ff0a7e)) (q (w 0x1d0429e874501fa 0x180c3aa861f0d2e 0x1d2c05586ef0102 0x14f411140fd8e9e) (w 0x3f63a580fd022e 0x1dec3888bb300e1 0x48c0f686ca80e3 0x30a4240828906de))) (q (q (w 0xff460d8a5d09de 0xa5a07fc0fb0476 0xb5c3a4846312f6 0x37606e872501b6) (w 0x10dc1f5813f0061 0x16243928351084a 0x9845ba82c5092a 0x244c16f8c1d08c6)) (q (w 0x1c2c20881c103ae 0xc63a2874f004e 0x8ec14c846300d9 0x1d3406e803101f6) (w 0x15ba06ec755065a 0x82c1dd89af0ad2 0x23fc08186d31152 0x3c20a1c74d057e))))) (q (q (q (q (w 0xee413b8007143a 0xcfc122801f0e8e 0x162423185810286 0x1c9406d82d70e92) (w 0x1d3419680dd022a 0x1d043a7874b0eaa 0x1a2c30584a7004e 0x20430180f70d2e)) (q (w 0x1e07e80ab0dde 0xa1200fc0490146 0xb343a040498672 0x34448340a38e9a) (w 0x6bc39b85390602 0x9c4051833f0e92 0x1d140248115037a 0x20434b86450a6e))) (q (q (w 0x1d043a5875301ee 0x7c29984a7004e 0x346299801e8093 0x376013833f0379) (w 0x1c940de803d04f1 0x1d1406e874901b6 0x1bbc36980b50a6e 0x2ac08186970c06)) (q (w 0x1d4c3a680f70102 0x9c3a0874b0eaa 0x12400f80d1094e 0x9f460d80868093) (w 0x1cf2068c2b31ad2 0x14e468484a9012a 0x28c19f8747027e 0x36c3a485370e8a)))) (q (q (q (w 0x180c37786a70e4a 0x40c08a86970c8a 0x34407b80810156 0x1d043a587550e9a) (w 0x14cc2538cbd004e 0x7e00f80490147 0x4f414540498a76 0xca400e8747027e)) (q (w 0x24243aa842504e2 0x9c07b868b02b2 0x33dc5f1839a803b 0x150c20080db8e7a) (w 0xf9206ec15b08de 0x54c22540f18016 0x109413780b705c2 0x32413d8747027e))) (q (q (w 0x3743aa80f10e16 0x1d3c3a0801d0e8a 0x3dc345874d0ea6 0x76013808110f6) (w 0x150c39b82190e79 0x1d043a6801d0582 0x2dc1158754816f 0x743a485410e8a)) (q (w 0x23fc3a6874f0e82 0x150c06d401d857e 0x45c040887b0a82 0x7600f8049003a) (w 0x1cf205bc18b0e79 0x62439e40dd8282 0x1de03b873c81fb 0x1cf208ac1a70a8d)))))) (q (q (q (q (q (w 0x69c198413d8372 0x50e1b6873c8283 0x1cf209cc1390e79 0x69c4f14153981a) (w 0x6260d383ca82b3 0x1cf20c5c1a711a5 0x52c39e4105820a 0x6360d386228297)) (q (w 0x1cf20dcc5ff0e79 0x24c39e41c58606 0x5fe0d3817e8127 0x1cf20ebc2ed0e79) (w 0x38c39e41e98462 0x25e04b873c81c7 0x36a0f6c2110e79 0x2743a340db834e))) (q (q (w 0x80e2a0801e834f 0x7600f85350039 0x80c024840301b5 0x7400c801507ca) (w 0xa64078870a802b 0x2c0f68b748033 0xb5439280fb0e16 0x1d3400c8749035e)) (q (w 0x2e3aa832d0e9e 0x1d5400580f11939 0x1d043a687450e9e 0x5400380490406) (w 0x14d40514007803a 0x9c39f801d000e 0x2e1048072800f 0x35200ac0010e85)))) (q (q (q (w 0x39200cc243000e 0x2fc0328b53040a 0x195436f81d909ba 0x109c21488ad110a) (w 0x104c30680ab0906 0x1d0c3a584cd07fe 0x4bc0c18080803b 0x2b41c68019013a)) (q (w 0x6600382430e96 0x1d1a00fc161048d 0x2b2463840498b0a 0x1e2a051c5c70b86) (w 0x1c3bc87910176 0x2fe00387428177 0x1bc3d2800b1775 0x47452083f48017))) (q (q (w 0x1d0a037c3431266 0xe3406dc007051a 0x12421b80a281cb 0x4bc5dd824d04c2) (w 0x20432282430f22 0x12610581030da6 0x1c461482610349 0x1e1431c8b4301ea)) (q (w 0x195400387810ef2 0x42400c838d0156 0x342f7407181ca 0x4bc1d58209049a) (w 0xa540b784a10be6 0x3d413482630086 0x2c10581a703a2 0x69c03886390092))))) (q (q (q (q (w 0x90c00380e50212 0x19542e485ab09ea 0x20430186450156 0x641c681030da6) (w 0x5942cd84a28017 0x132c1908b430212 0xe7c06283f904c2 0xd24012849d1266)) (q (w 0x40c353800b03ba 0x641218007071a 0x2fc0b187548017 0x363a0800b09ea) (w 0x2c05f83230e9d 0x44c07d400b801a 0x9607d811c801b 0x16a021c10907ea))) (q (q (w 0x1c0d981091afa 0x30a40e340498e82 0x35ec24a847108d6 0x42400383331266) (w 0x2e40744071813a 0x124241874500e6 0x1c43a0874303a2 0x20430180070e9e)) (q (w 0x641c680f70d16 0x2e00581a7013a 0x12600384750e85 0x124038c00701bd) (w 0x3ec1fa40738032 0x2c05d838c8147 0x2e0398049034e 0x1c1fa80fb021d)))) (q (q (q (w 0x64024800b0212 0x7a005c53b0a66 0x6604082bd0c8a 0x7e0da82b90621) (w 0x1e2c3c783070f25 0x1ce3c8879b0f2a 0x69c3a0820b0051 0x40c369810902b6)) (q (w 0x2d2014c0490016 0x2d6005800701be 0xcbc09984cf0135 0xdcc25a83bb1226) (w 0x1d54684817b135e 0x1bbc24f856f0e8a 0xafc47f86a70156 0x40c369820b034e))) (q (q (w 0x2d43a6874b0e9e 0xa43a081030da6 0x101a014c00b0092 0x26e46c8615041a) (w 0x1d32014c3e50051 0x1d04005820b0722 0x8e417840298052 0x334014824306f2)) (q (w 0x1d3c0c2874c816b 0x5842c440b98eaa 0x16041b58a148177 0x16c4bd8497058a) (w 0x109423f8207057a 0xd0c1fa80ad0ea6 0xa412880490212 0x1c05a82430016))))))) (q (q (q (q (q (q (w 0x19a426b83c48053 0xfac69e83550cca 0x7542c48b190236 0x2aec0328913095a) (w 0x1d343aa801d01ce 0x2b43a987430e9e 0x183444288ff0486 0x2ac36f8655000e)) (q (w 0x2e0058049034e 0x2c00ec1090049 0xa4024800707ea 0x2ac32a80f48017) (w 0x2fc13580bf0016 0x9661e800b8e9e 0x7da014c35f09b5 0x145402c405b8492))) (q (q (w 0x51c3a540598f32 0x69c04086450ea6 0xfd41598049004a 0x124084800b000e) (w 0x108a005c00b0a6a 0x1d0c0e380f30452 0x1cfa012c74f099a 0x114c3a140498016)) (q (w 0x2d606d804680cb 0x7441fa82290241 0x1d3c3a987430e96 0x2ac3618655000e) (w 0x166a062c047016a 0x14dc06240e582be 0x4740fe83f4818b 0x1c42a080c481cf)))) (q (q (q (w 0x21a038c537016a 0x14621b89dd00a2 0xe1a043c2ef0ea5 0x57439240b5800e) (w 0x1c43a240c5821a 0x11bc00b875481d3 0x9541d889dd08c6 0x197421b874d093e)) (q (w 0x1b4c05586ef0102 0x197405f81a10206 0x1c41c680070102 0x1d3200bc74b016a) (w 0xbac092838d06e6 0x10dc4d18421079a 0x1d22078c0b50092 0x1d04392875505a2))) (q (q (w 0x32c638823281eb 0x10dc07a815d135a 0x1b43a040cb80e2 0x2244ee846308fe) (w 0x32c1c68b0903a6 0x180c34b80f1017a 0x2ac04080f70dde 0x2d421b80710092)) (q (w 0x200bc74b002e 0x2f612e806d84c2 0x10942e38261044d 0x132c05e80b10812) (w 0xbcc1b984b5024a 0x200c3a6849f01d2 0xe34040865d0586 0x5c3a380bf0092))))) (q (q (q (q (w 0xaba00bc74b016a 0x12400680b908de 0x19740d080bf0b56 0xe3406680070102) (w 0x96205ec017016a 0xf418240cb81ba 0x3143a140e98742 0x316040865d000e)) (q (w 0x1d4c0af8c5b07fd 0x1c2c062874701e3 0xb0c26688ad17d6 0x1d4c3a187450e9e) (w 0x1d32062c071000e 0x1d5405f870b1022 0xf407480970276 0xe3425381df00e2))) (q (q (w 0x12602480bd002e 0x2e204bc25107ed 0x12404b80bf0b56 0x2f4062838d094e) (w 0x36c3a5874f002e 0x1c032401787ca 0x69a00bc74f002e 0x1c3a5874301e2)) (q (w 0x57c0db4049802e 0x1c05586550e86 0x1c3a183e503a2 0x28a024c74f0092) (w 0x5c0248109000e 0x5c003811c8093 0x12661e80178092 0xc2a032c535002d)))) (q (q (q (w 0x78c15e85811822 0x316c6c3847108f2 0x5c08e83f502be 0x2740d387430ea6) (w 0x14d40388007016a 0xf418d40a3802e 0x11fc2718370816b 0x1c44ee85fd061a)) (q (w 0x1afa05cc437002e 0x140c1978391045a 0x12140bb800102a2 0x14cc0ca874d1152) (w 0x5c2a485c90e0e 0x1d2c3a287430e82 0x200c003860d11fe 0x1c2a05ec0710586))) (q (q (w 0x4dc59885fd076a 0x2ac05e86550eaa 0x1c40038743002e 0x9842c081a2817f) (w 0x4642e385bf0766 0x17f405c80390246 0xc6c18980d10eaa 0xbfc05f805b039a)) (q (w 0x5c0388049086e 0x2c39f80070e86 0x5ec0cf40398146 0x1d34454839106e6) (w 0x7840e182730a66 0x1d0400b80bd0eaa 0x34243a587450e86 0x23fc05586550e8e)))))) (q (q (q (q (q (w 0x1c400380390c1a 0x1c1a02dc0490146 0x2bfc25d40b981ae 0x7240bb81a904e6) (w 0x1d540f0810b0386 0x200c024805b0172 0x342405582c30caa 0x1d0c3a580390e8e)) (q (w 0x1c400580070e82 0x2e03280a3002e 0x2c08482b307e9 0x1e00b80070146) (w 0x2e07b868b0131 0x1f3c3eb8c9106e5 0xe61498006802f 0x1d52024c2b7000d))) (q (q (w 0xab4003405b8956 0x50c22788c080cb 0x1c60038b6b054a 0x1a04cc2a7000d) (w 0x2dc00340a38562 0x2e60d68006816f 0x1a05ec0ef000d 0x3ac00340bf81da)) (q (w 0x3461518006818b 0x1a06bc29f000d 0xa9400340db8556 0x3b610f800681d7) (w 0x1a008c011000d 0xaa400340ef81fa 0x3f610e800681eb 0x1a085c29d000d)))) (q (q (q (w 0xa84003410d856a 0x44e11e8006821f 0x1a08dc25b000d 0x2bc00341218282) (w 0x4ce1b18006815f 0x1a09bc369000d 0x3334003413b8286 0x50e67280068283)) (q (w 0x5f20a8c385000d 0x338c00340398072 0x5760c4800682b7 0x1a0b0c325000d) (w 0x62c00341639b62 0x5be1ee800682cb 0x1a0bbc39d000d 0x86c003417b831a))) (q (q (w 0x60e0dc800682fb 0x1a015c02b000d 0x35140034189838a 0x5260a480068317) (w 0x1a0a2c145000d 0x1124003401b8036 0x6560cd8006831b 0x1a0cdc42d000d)) (q (w 0x24c00340238046 0x63e0c780068127 0x1a02ec05d000d 0x75c003417f82fe) (w 0x12e0258006833f 0x1a0d0cb6b000d 0x7a400341a38706 0x6a61408006834b))))) (q (q (q (q (w 0x1a063c0c7000d 0x234003406380c6 0x1e1ef8006811b 0x69405c81f31705) (w 0xd2c0688472835b 0x6ce085837881a3 0x59c03580570011 0x16a416380d880af)) (q (w 0xd4c1c0816700ae 0xa1c048814480af 0x3661d2814480d7 0x67406e8023037d) (w 0x149c3e640238012 0x160c34f87ce836f 0x271c3a441b7836e 0x6e63a687450e96))) (q (q (w 0x2c2405341c582da 0x18c0d240a7883a 0xf5446040638022 0x117a05bc0b7034a) (w 0x117203ac46f00ea 0x67a0e3c46b03de 0x273c12084a70286 0x59c01081db1902)) (q (w 0x3bc0d64021838e 0x59e02381288287 0x22e22f808b0921 0x30f42ee820f08bd) (w 0x11443c9419f88de 0x1d2c02d874c835b 0x1940b3405b8e9e 0x35661e80d5071a)))) (q (q (q (w 0x42c0b3c95d00f1 0x1d24196840c838f 0x7363a687550e8a 0x2f406289970695) (w 0xee406b8b8283af 0x1d143a481af0602 0x39e03280e6835f 0x76661e80650251)) (q (w 0xfd20a6c9430299 0x24c01241df818a 0x1b0c012c74b0ea6 0x3540ec8c3d0156) (w 0x16a049c38d008e 0xe340b68065187a 0x354023807081ab 0x3d409140d5871a))) (q (q (w 0x1d2c052874483b3 0x1d244548212814b 0x23dc023874b0e8a 0x19461e81e38586) (w 0x1d3206ac38d01aa 0x12a409a8c910b12 0xee4068874706ae 0x2e0c03c8581039a)) (q (w 0x11c0b680ef0216 0x1e6066838d187a 0x346058838b06ad 0x4c412684b10629) (w 0x1d143aa874f193e 0x23dc3a5873f0e9a 0x2ac16186450dde 0x7fc1c68c3d0102))))))))) (q (q (q (q (q (q (q (w 0x26407a8123183a 0x34602380d101d6 0x327c09884af0d41 0x1d143a4874f0426) (w 0x19ec47b874b0e9a 0x307406880f70586 0x1e407a86ed0246 0x2641c6804700ca)) (q (w 0x1e604980d5187a 0xa643a680310ea9 0x3dc305809300ca 0xe3402380ab0dde) (w 0x9942c5823481a3 0x65c02280390402 0x7ac22089af02aa 0x1d3c64f87251152))) (q (q (w 0x1d343a2805b0eaa 0x11c068874b0e7e 0x2ac16186c311ee 0xe3406280650102) (w 0x78a068cc3d00f2 0x30f4068838d00ca 0x35606b837881a3 0x1132018c2990061)) (q (w 0x4c6058813f086e 0xb5a09ac43706fd 0xee4195845908c6 0x1d1c68484a90632) (w 0x240188c9f026a 0x1d143aa874f065a 0x182c33d86ef0e9a 0xe3409880f70156)))) (q (q (q (w 0x35405e83d3008e 0x34461e8079019a 0x1a5c0d740318126 0x33402380d301ee) (w 0x3441c6803100f2 0x10dc01687468063 0x11bc02d402d884a 0xee40b6802d0116)) (q (w 0x1a2c02388c100e2 0x4ec049838d01ee 0x1e60878071987a 0x48c0e581390011) (w 0x2f405f810d0146 0x1c603c803100e2 0x98c0ea80450071 0x6c44d481e1135e))) (q (q (w 0x1d0c3a787551152 0x1d2c39f874d00b6 0x20447f865d00e2 0x30f4018838d0c1a) (w 0xb741ed8088808b 0x183447f81c480e3 0x11c0228031071a 0x2a44d1805280f3)) (q (w 0x66c07581ff0142 0x183446e809300f2 0x14e0228031071a 0x22403883f113b5) (w 0xa3a038c43705ba 0x27741728371063a 0x1e621b80710bfa 0x60c5374089814a))))) (q (q (q (q (w 0x74c0dd8c7b0246 0x2c2404f85fd0146 0x43421b80a700e2 0x27e207874680e3) (w 0x1a44049804700e2 0x114018838d0c1a 0x27a038c05301a6 0x34c038804700f2)) (q (w 0xe34306869100a6 0x30f402280310126 0x77406a819e808b 0x2c3a029c0cd071a) (w 0xd840c483b703f6 0x30f422e845f0116 0x52a038c38d008e 0x230400180ef009e))) (q (q (w 0xc842df81fb08c2 0x1c4238894102c6 0x4dc1c680471852 0xe02980cd0302) (w 0x4f409180670069 0x33400880ef0286 0x2e4c01b808e806b 0x58c01a814b0592)) (q (w 0x1dc03d80b8806b 0x250408c8163006a 0x124424c847108da 0x14c09b80310006) (w 0xe0498045019a 0x24a41dc84890059 0x24c02380031266 0x1d5407984408007)))) (q (q (q (w 0xe54614874d0e9e 0x30c3a7402d8922 0x5ac01ac5810e9a 0xc4016846308aa) (w 0x3340c0838d187a 0xc049804500a6 0x1d1c09881068007 0x11c0018425086e)) (q (w 0x2ca001c093008a 0x8fc128829b015e 0xe340238c3d0366 0x6143aa402d819a) (w 0xb43a687430e9e 0xc61e80310b56 0xb60498045071a 0x109421b81e50e8d))) (q (q (w 0x944059829a806f 0x340934053847e 0x116c05587250d86 0x1d0c3a787550a22) (w 0x14c3a687450e92 0xdc01680d307a6 0x11c1c680cd0006 0x24c0188045187a)) (q (w 0x25041d883c68007 0x4240c78499092a 0xfd44cd83c6805b 0xb421e89331282) (w 0x762016c109031e 0x1d52018c09903da 0x1bc3a7874d042e 0x42424a84630062)))))) (q (q (q (q (q (w 0x24c001838d187a 0x4fc023800a8063 0x24c018802d084a 0x2e001809d034e) (w 0xc2a018c299078d 0x125423182c7006a 0xb404e80970212 0xb7a01ac38d019a)) (q (w 0xc2c2dd80430dda 0x4dc01680350876 0x27461e800b019a 0xe04980030212) (w 0x3aa005c24f0749 0x6dc17d40358282 0x54c1dc81ff0ade 0x3bc05b80751182))) (q (q (w 0x8408186d30202 0xbbc02c40378006 0x3ac0c981ff033e 0x40401b87530342) (w 0xc013809d0042 0xd341f68b388043 0x84237845f0116 0x22a01bc0ef1182)) (q (w 0x442022c941087e 0x118c1d780171226 0x49402282e305b2 0x1d3c000826104ae) (w 0x31c01080ab0dde 0x23040d283d102ee 0xc01380c101de 0x5e2538143006e)))) (q (q (q (w 0x116084818f07e9 0x11c0018027002e 0xf840b04017871a 0x3bc01b8017000a) (w 0x11c01084a70006 0x194c0cf4005871a 0x114177401783b6 0x1d4c07580170182)) (q (w 0xe34013800502de 0x17c00040058006 0x23dc0d6805d002f 0x244082804b0586) (w 0x9c08580a30246 0xe340238003094e 0x3bc008816d000a 0x5b41c6805a8043))) (q (q (w 0xb3c0e340378042 0x129c001803701da 0x22010c021071a 0x9c1c3403781ba) (w 0x6e2029c09d008b 0xe6413a81d50072 0xe616188f70002 0x97464a803f1431)) (q (w 0x9840e081bf0072 0x13402e80010732 0x5040a7809100a6 0x9c08680eb03fe) (w 0x1b4c3a980050e9e 0xc010816f0206 0xbba000c38d008e 0x23dc0398753013a))))) (q (q (q (q (w 0x294013816f0586 0x14010816f0002 0x6001838d008e 0x48c003811f00b5) (w 0xe340b6801100c6 0x8ca002c00300d6 0x4621b810107c6 0xf84027800b037d)) (q (w 0x4340ce801101f2 0x3ac07e801b0282 0xd2005c16f00d6 0x5bc0058089021a) (w 0xc000806b000a 0x661e838d008e 0x22005c14d0f31 0x32c004401182a6))) (q (q (w 0x44005822704c2 0x200c040865d004e 0x2fc1c680030586 0x1d0a005c001017a) (w 0x24402e8027002e 0x406b80a30246 0x2a008c003021a 0x4013804703be)) (q (w 0x21c039400b8006 0x23dc008800b008e 0xc013838d0586 0x2ac3618027004a) (w 0x10c2005c38d0006 0x9c00581ff0da2 0x2e008838d0006 0x2c07682cf02cd)))) (q (q (q (w 0xe3425380030022 0x16002800b987a 0x6fa008c06b0315 0x97c1648cf1033a) (w 0x2fc05e80371b46 0x40448027018a 0xc00580050022 0x304a008c047071a)) (q (w 0x12c21b80e90232 0x11c16480230312 0xde4167808d07a6 0x129c0138011026e) (w 0xc0058001071a 0x38c0674011800a 0x9c05e802d018e 0x93c1308001000a))) (q (q (w 0x1ac0a0810d01b2 0x44001800b01da 0x504023810d0112 0x1ac1c6801101da) (w 0xf9461e80030016 0x1c9423289c28003 0x1d12001c7550e92 0x98c12340059baa)) (q (w 0x5c4014400b8402 0x461d5825302aa 0x7e200bc26106cd 0x7d408b80c907fa) (w 0x200c07a853d0246 0x1d2c39f812f0586 0x6e00085330132 0x1d3a010c0950521))))))) (q (q (q (q (q (q (w 0x195400d8743067a 0x6e00085330156 0x8e0428c9d0191 0x2362012c5330e9d) (w 0x2c6c2b58029841a 0x2c4412980110b06 0xdcc18b81030da6 0xb0c4018dd9025e)) (q (w 0xbe4014824c805b 0x4bc1b98747027e 0x21140408ddd0046 0x22a4588805b025e) (w 0x134408186d30eaa 0x200c3a68dd90e9e 0x43a5801b0586 0x6ac17383928053))) (q (q (w 0x26bc195802900d2 0x23dc29b874f00b6 0xbac3aa88a90586 0x4bc00d874d06e6) (w 0x2f8201ac0010e96 0xbdc2a4802d0046 0xde000812f06e6 0xdc3a781e70051)) (q (w 0xd43a28d090e8e 0x1d5445482c311ee 0x4bc00d874d06e6 0x92a014c0010e96) (w 0x4401684570026 0x40c3698b11108a 0x37640978373062e 0xb4a016c2c31006)))) (q (q (q (w 0x1d141be85030356 0x23dc2a4802d0a6e 0xdcc16187551152 0x1d0c3a5812f0e9a) (w 0xdf41ca8004805b 0x26bc31b83ab0656 0x1d0c016874f03a2 0x4bc1b982eb0052)) (q (w 0x1d2c3a688a90eaa 0xb0c47b80ab0d86 0xdca002c0010036 0x55c04d40298082) (w 0x3c0d5816903e2 0x40c3538dd90da6 0x4bc005802902e2 0x17d2007c0810c8a))) (q (q (w 0x2084125820d0026 0x7445b4801104da 0x21ec005800f036a 0xa40bc80810c8a) (w 0x40c3538dd9062e 0x1d0a005c12f06e6 0x22a4005800f80ca 0x142e4874b0e9a)) (q (w 0x1639f801b0002 0x3c32a8a1f0001 0x12005c74f0156 0x2e39f800b0a6a) (w 0x3e08b801702b5 0x1042008c53b0009 0x4e3a7870b19ee 0x1d343aa87450046))))) (q (q (q (q (w 0x6e00580178002 0x45c0c384630475 0x1d1400987490782 0xa6000874d0eaa) (w 0x1d1c0148c9d0531 0x1d1400980850036 0x43a6800b0eaa 0x5c00787468037)) (q (w 0x1d0c009801b0ea6 0x2ac36f874f08a6 0x1d54008874d0002 0x1429a87450016) (w 0x27ea002c0050a82 0xa1c4ec814509d2 0x1d0c22980008017 0x3e3a78005004e))) (q (q (w 0x43438340118a6a 0x118402a80ea802f 0x110c141401b9182 0x1d14069801b0e92) (w 0x562014c3b90e9a 0x240a489a904c2 0x1d0c0bd801b017a 0x340014009804e)) (q (w 0x7fc1dc80290012 0x3dc34b843106ee 0x73c38580810cba 0x22a400b87550732) (w 0x3c29980110e96 0x1401387430002 0x49403681448007 0x162c30386ad1ada)))) (q (q (q (w 0x70c08186a70b56 0x6e200dc3990392 0x7fc1dc81ab0012 0x6c21883770006) (w 0x23fc00b87550732 0x22a404082bf0cba 0x1d0c00785490a66 0x1d2c0008005004e)) (q (w 0xe00280450022 0x3a002c4250925 0xc2001c0030a6e 0xfd400140098212) (w 0x46013801c801f 0x5e19480490ea9 0x2f8c20f8395003d 0x4241fa800d1b02))) (q (q (w 0x3dc33d874303a2 0x2ac361808110f6 0x1d1400180010e9e 0x1d4c0af83668037) (w 0x3c024801d8eaa 0x2ac36f87430036 0x72007c003034e 0x1d0c00780e701be)) (q (w 0xc0d380ab0dbe 0x440fa873e801f 0x3c400083f5001a 0xc0d3874f0e86) (w 0x1012006c00f0e96 0x1b440cc875301c2 0x3407380df0eaa 0x1b7c377800f0e96)))))) (q (q (q (q (q (w 0xc0d3874f0156 0x316c00b400d8e86 0xfd4159875302be 0x69c0848743001a) (w 0x4b411d400d8006 0x19400483c71836 0x36c0018109001a 0x4ac0d34009801a)) (q (w 0x3400180270e7e 0x82001c0090ea6 0x30fc00a400985e6 0x1413f400d8e86) (w 0xbcc12586430d16 0x3ec056874b025e 0x1cfc08e8745027e 0x42404e81a707ea))) (q (q (w 0x16000853b001a 0x36012859b0001 0x68c005800719dd 0x9840af812102fe) (w 0x14ec0008743001a 0x1600180050a66 0x47407d81730e85 0x1408481a707ea)) (q (w 0x2c02002c53b0a66 0x2e1c5847302ee 0xba006c4750e7d 0x4fc07d875318b6) (w 0x2740d383f5023a 0x1cfc135800d0212 0x16fa006c0030e86 0x129c0d4818d082a)))) (q (q (q (w 0x3b4099803b03ba 0x27140ae400f8006 0x1054030810d0236 0x2cc4b3831b13ba) (w 0x5f4089834b059e 0x400385351822 0x392003c00301da 0x274003874f001e)) (q (w 0xe54223400f8002 0x454019803d13ba 0x3c3aa851103a2 0xc003874f0e9a) (w 0x1d0c0728001013a 0x404e80070e9e 0x592003c005001a 0x3b4000819509aa))) (q (q (w 0xa34000400f8006 0x1a2c212822e8023 0x3dc1dc84551892 0x342408982cf0096) (w 0x10c00885351822 0x34007800301da 0x1c3a38743000a 0xb8405881a8801f)) (q (w 0x6440a883b9094e 0xaf407b85810d16 0x3c3a9815f18b6 0x3b400387430e8e) (w 0x160018005001a 0x1e00184370169 0x51a006c2150009 0x15043a5800f8106))))) (q (q (q (q (w 0x69c39f80430ea6 0xdd40158001001a 0x194002c003000a 0x1d2c01181f4801b) (w 0x9c299873f0002 0x2008c53b000a 0xa6407f40098012 0x1d3c03e870b193a)) (q (w 0x3400087450e96 0x14cc00887470a76 0x9c39f80050006 0x5d43a94015800a) (w 0x14ec0008d090e96 0x1cfc00a80110e8e 0x762008c005004e 0x4c08b83fd0132))) (q (q (w 0x43a2874d0eaa 0x1429a8011001a 0x9c0eb800a802b 0xc0028115000e) (w 0x22003c4a70002 0x1a9c0038747027e 0x1d2c081884510e6 0x9c00a87450e7e)) (q (w 0xba003c011000a 0x8c3a3813f0856 0x1d343aa82710026 0x14d43a2873f0ea6) (w 0x3400280270006 0x2600380010022 0xf4212831b0251 0x6f413880570032)))) (q (q (q (w 0x1cfc3a58753025e 0x1c00484a70e8a 0xc000800d0022 0x1504003c005004e) (w 0xc05d824c8013 0x4fc1e780508017 0x1d3c097800b0162 0x21143a5874d0eaa)) (q (w 0x14dc00680010206 0x24001853d094e 0x1cfc0028027000e 0x1d3a001c005004e) (w 0x1a9c3a3853700fe 0x40c0078271108a 0x1c000874b0ea6 0x9c39f80090006))) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h97 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2542921 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1239,Z2175,Z3337⟩,⟨Z345,Z1424,Z2380,Z3704⟩,⟨(R u94 Z705 94),Z1780,(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨Z1051,(R Z1982 u55 55),Z2965,Z4059⟩⟩,⟨⟨(R u65 Z125 65),Z1277,(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨(R u65 Z446 65),(R u94 Z1481 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3774⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2789,Z3916⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2041,Z3004,Z4108⟩⟩,⟨⟨(R u1 Z207 1),(R u94 (R u82 Z1332 82) 94),Z2276,Z3577⟩,⟨(R (R Z559 u76 76) u79 79),(R u94 Z1542 94),Z2624,Z3823⟩,⟨Z960,Z1887,(R u127 (R u119 Z2849 119) 127),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1182,Z2076,(R (R Z3119 u123 123) u128 128),Z4130⟩⟩,⟨⟨Z283,Z1394,(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R Z639 u15 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z3859⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R Z2911 u128 128),Z4032⟩,⟨Z1210,(R Z2115 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1247,(R Z2191 u59 59),Z3399⟩,⟨Z377,Z1433,(R u112 Z2472 112),Z3721⟩,⟨Z777,Z1792,(R u119 Z2739 119),Z3896⟩,⟨Z1063,(R u119 Z1987 119),Z2971,Z4064⟩⟩,⟨⟨(R u65 Z129 65),(R Z1285 u81 81),Z2231,Z3539⟩,⟨(R u65 Z452 65),(R u94 Z1528 94),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨Z924,Z1850,Z2799,Z3945⟩,⟨Z1130,(R u112 Z2046 112),(R Z3017 u114 114),Z4112⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1364 u31 31) u59 59),Z2298,Z3591⟩,⟨(R u12 Z572 12),(R u94 Z1552 94),(R Z2644 u123 123),Z3829⟩,⟨(R Z966 u81 81),Z1898,Z2859,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1187,Z2091,Z3177,Z4154⟩⟩,⟨⟨Z300,Z1399,Z2349,Z3641⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3864⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z4038⟩,⟨Z1216,(R u34 Z2125 34),(R u63 Z3269 63),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1259 u17 17),(R Z2196 u59 59),Z3458⟩,⟨Z403,(R Z1446 u76 76),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3735⟩,⟨Z817,Z1799,Z2755,Z3902⟩,⟨(R Z1072 u81 81),(R u119 Z2000 119),(R Z2989 u50 50),Z4073⟩⟩,⟨⟨(R u12 Z158 12),(R u18 Z1297 18),(R u112 Z2250 112),Z3547⟩,⟨Z512,(R u94 Z1533 94),Z2598,Z3801⟩,⟨Z936,Z1866,(R Z2805 u114 114),Z3955⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2055 112),(R Z3093 u59 59),Z4119⟩⟩,⟨⟨(R u65 Z237 65),Z1370,(R Z2302 u61 61),Z3596⟩,⟨(R u12 Z590 12),(R (R Z1629 u30 30) u31 31),Z2654,Z3835⟩,⟨(R u18 Z972 18),Z1905,(R Z2880 u55 55),(R (R Z3978 u15 15) u79 79)⟩,⟨Z1191,Z2097,(R (R Z3200 u30 30) u61 61),Z4158⟩⟩,⟨⟨Z310,(R u12 Z1404 12),(R u112 Z2359 112),Z3670⟩,⟨(R Z665 u79 79),Z1754,(R Z2697 u114 114),Z3874⟩,⟨Z1027,(R u98 Z1950 98),Z2946,Z4046⟩,⟨Z1224,(R u98 Z2151 98),Z3318,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1265,Z2211,Z3493⟩,⟨(R u1 Z423 1),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3741⟩,⟨(R (R Z824 u76 76) u79 79),(R u98 Z1826 98),Z2768,Z3912⟩,⟨(R u18 Z1089 18),Z2027,Z2995,Z4077⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u94 (R u82 Z1319 82) 94),Z2257,Z3570⟩,⟨Z528,(R u94 Z1538 94),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z949,(R Z1877 u33 33),(R u127 (R u119 Z2841 119) 127),Z3959⟩,⟨(R u119 Z1159 119),Z2064,Z3112,Z4123⟩⟩,⟨⟨Z249,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨Z626,(R u94 Z1644 94),Z2665,Z3847⟩,⟨(R u82 Z997 82),(R u34 Z1912 34),(R u119 Z2886 119),Z4028⟩,⟨Z1200,Z2109,(R u94 Z3222 94),Z4162⟩⟩,⟨⟨Z330,Z1412,(R u112 Z2368 112),Z3684⟩,⟨(R Z694 u30 30),Z1766,Z2710,Z3879⟩,⟨Z1039,Z1965,(R (R Z2960 u123 123) u125 125),Z4050⟩,⟨Z1228,(R u98 Z2160 98),Z3328,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1241,Z2177,Z3339⟩,⟨(R Z348 u79 79),Z1425,(R u63 Z2394 63),Z3716⟩,⟨(R u94 Z707 94),Z1781,(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨Z1052,(R Z1983 u55 55),Z2966,Z4060⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨(R u65 Z447 65),Z1490,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3784⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),Z2793,Z3917⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u112 Z2042 112),Z3007,Z4109⟩⟩,⟨⟨(R u1 Z211 1),Z1341,Z2283,Z3578⟩,⟨(R (R Z560 u76 76) u79 79),(R u94 Z1546 94),(R u119 Z2627 119),Z3826⟩,⟨Z961,Z1888,(R u127 (R u119 Z2850 119) 127),(R (R Z3966 u15 15) u79 79)⟩,⟨Z1184,Z2080,(R (R Z3120 u123 123) u128 128),Z4131⟩⟩,⟨⟨(R Z294 u66 66),Z1395,Z2329,Z3633⟩,⟨Z650,(R u98 Z1735 98),Z2690,Z3860⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2912,Z4033⟩,⟨Z1211,(R Z2116 u97 97),(R u63 Z3265 63),Z4167⟩⟩⟩,⟨⟨⟨Z88,Z1248,(R Z2193 u59 59),Z3437⟩,⟨Z378,Z1438,(R u112 Z2474 112),Z3722⟩,⟨(R u12 Z788 12),(R Z1794 u97 97),(R u119 Z2742 119),(R (R Z3897 u15 15) u79 79)⟩,⟨Z1064,(R u119 Z1990 119),Z2972,Z4067⟩⟩,⟨⟨(R u65 Z130 65),(R Z1286 u81 81),(R u12 Z2233 12),Z3540⟩,⟨(R u12 Z460 12),(R u94 Z1529 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3792⟩,⟨Z926,Z1852,(R Z2801 u114 114),Z3949⟩,⟨Z1132,(R u112 Z2051 112),Z3071,Z4113⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3593⟩,⟨(R u12 Z585 12),Z1606,Z2647,Z3830⟩,⟨(R Z967 u81 81),(R Z1900 u97 97),Z2870,(R (R Z3975 u15 15) u79 79)⟩,⟨Z1188,Z2093,Z3194,Z4155⟩⟩,⟨⟨Z303,(R u12 Z1400 12),(R u112 Z2356 112),Z3644⟩,⟨Z654,Z1746,(R Z2694 u114 114),Z3866⟩,⟨Z1021,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z4040⟩,⟨Z1217,(R u34 Z2134 34),(R u63 Z3271 63),Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1260 u17 17),Z2198,Z3488⟩,⟨Z404,Z1447,(R u112 (R Z2483 u111 111) 112),Z3737⟩,⟨(R u112 Z818 112),(R u34 Z1800 34),Z2761,Z3903⟩,⟨(R Z1074 u81 81),(R Z2006 u111 111),(R Z2991 u50 50),Z4074⟩⟩,⟨⟨(R u12 Z159 12),(R u18 Z1303 18),Z2252,Z3553⟩,⟨(R u12 Z516 12),(R u94 Z1534 94),Z2610,Z3803⟩,⟨Z937,Z1867,(R u127 (R u119 Z2834 119) 127),Z3956⟩,⟨(R (R Z1153 u31 31) u55 55),Z2056,(R Z3094 u59 59),Z4120⟩⟩,⟨⟨(R u65 Z238 65),Z1375,Z2307,Z3613⟩,⟨Z618,(R (R Z1630 u30 30) u31 31),Z2655,Z3837⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R Z2881 u55 55),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1192,Z2102,(R (R Z3201 u30 30) u61 61),Z4159⟩⟩,⟨⟨Z316,(R u12 Z1406 12),Z2361,Z3680⟩,⟨(R Z666 u79 79),Z1763,(R Z2699 u114 114),Z3875⟩,⟨Z1032,Z1955,Z2947,Z4047⟩,⟨Z1225,(R u98 Z2152 98),Z3321,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1268,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),(R (R u112 Z2487 112) u128 128),Z3756⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1827 98),(R Z2779 u50 50),Z3913⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2030,Z2997,Z4078⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R u82 Z1323 82),(R u112 Z2261 112),Z3572⟩,⟨Z532,(R u94 Z1539 94),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z951,Z1880,(R u127 (R u119 Z2843 119) 127),Z3960⟩,⟨(R u119 Z1162 119),Z2067,Z3113,Z4127⟩⟩,⟨⟨Z261,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3617⟩,⟨Z628,(R u94 Z1646 94),(R Z2673 u50 50),Z3849⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R u119 Z2888 119),Z4029⟩,⟨Z1201,(R Z2111 u97 97),(R u94 Z3223 94),Z4163⟩⟩,⟨⟨Z332,(R u12 Z1413 12),(R u112 Z2369 112),Z3686⟩,⟨(R Z695 u30 30),(R Z1768 u33 33),Z2719,Z3880⟩,⟨Z1043,Z1969,(R (R Z2961 u123 123) u125 125),Z4053⟩,⟨Z1230,Z2166,Z3331,Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1242,Z2181,Z3341⟩,⟨Z353,Z1427,(R u63 Z2396 63),Z3718⟩,⟨(R u94 Z713 94),Z1789,(R u119 Z2729 119),Z3885⟩,⟨Z1058,(R Z1984 u55 55),Z2968,Z4061⟩⟩,⟨⟨(R u65 Z127 65),(R Z1282 u81 81),Z2223,Z3536⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3786⟩,⟨Z917,(R u98 Z1840 98),Z2794,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1121 82),Z2044,(R Z3015 u114 114),Z4110⟩⟩,⟨⟨(R u1 Z213 1),Z1343,Z2294,Z3579⟩,⟨(R (R Z561 u76 76) u79 79),(R u94 Z1547 94),(R u119 Z2632 119),Z3827⟩,⟨Z963,Z1892,(R u127 (R u119 Z2852 119) 127),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1185,Z2083,(R Z3121 u123 123),Z4132⟩⟩,⟨⟨(R Z296 u66 66),(R u12 Z1397 12),Z2339,Z3635⟩,⟨Z651,(R u98 Z1736 98),Z2691,Z3861⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z2922,Z4034⟩,⟨Z1213,Z2117,(R u63 Z3266 63),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R Z2194 u59 59),Z3439⟩,⟨Z400,(R Z1441 u76 76),(R u112 Z2476 112),Z3724⟩,⟨(R u12 Z789 12),(R Z1795 u97 97),(R Z2751 u125 125),Z3900⟩,⟨Z1069,(R u119 Z1994 119),Z2977,Z4068⟩⟩,⟨⟨Z139,(R u18 Z1290 18),(R u12 Z2239 12),Z3542⟩,⟨(R u12 Z471 12),(R u94 Z1530 94),Z2594,Z3794⟩,⟨Z934,Z1854,(R Z2802 u114 114),Z3950⟩,⟨Z1135,(R u112 Z2052 112),Z3086,Z4114⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3594⟩,⟨(R u12 Z587 12),Z1623,Z2652,Z3832⟩,⟨(R Z969 u81 81),(R Z1901 u97 97),Z2872,(R (R Z3976 u15 15) u79 79)⟩,⟨Z1189,Z2094,(R Z3198 u61 61),Z4156⟩⟩,⟨⟨Z306,Z1401,(R u112 Z2357 112),Z3661⟩,⟨Z663,Z1751,(R Z2695 u114 114),Z3868⟩,⟨Z1023,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨Z1222,(R u98 Z2145 98),(R u63 Z3273 63),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1262,Z2200,Z3489⟩,⟨Z405,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3738⟩,⟨(R u112 Z819 112),(R u34 Z1801 34),Z2762,Z3906⟩,⟨Z1076,Z2011,Z2992,Z4075⟩⟩,⟨⟨Z173,(R Z1311 u30 30),(R u112 Z2254 112),Z3560⟩,⟨(R u12 Z521 12),(R u94 Z1535 94),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R Z941 u17 17),Z1868,(R u127 (R u119 Z2837 119) 127),Z3957⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2057 112),(R Z3096 u59 59),Z4121⟩⟩,⟨⟨(R u65 Z239 65),Z1381,Z2309,Z3614⟩,⟨Z624,(R Z1631 u31 31),Z2656,Z3839⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R Z2883 u55 55),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1197,Z2103,Z3220,Z4160⟩⟩,⟨⟨Z319,Z1407,Z2363,Z3682⟩,⟨(R Z670 u79 79),Z1764,Z2700,Z3876⟩,⟨Z1037,Z1958,Z2948,Z4048⟩,⟨Z1226,(R u98 Z2154 98),Z3325,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1273,(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨(R u65 Z437 65),(R u94 Z1478 94),Z2488,Z3763⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2787,Z3914⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2033 u48 48),Z2998,Z4103⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u94 (R u82 Z1325 82) 94),(R u112 Z2266 112),Z3574⟩,⟨Z554,(R u94 Z1540 94),(R u119 Z2621 119),Z3813⟩,⟨Z952,Z1882,(R u127 (R u119 Z2846 119) 127),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u119 Z1174 119),Z2070,Z3117,Z4128⟩⟩,⟨⟨Z262,(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨Z637,Z1649,Z2678,Z3854⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),(R u119 Z2891 119),Z4030⟩,⟨Z1202,(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128),Z4164⟩⟩,⟨⟨Z333,(R u12 Z1414 12),(R u112 Z2370 112),Z3688⟩,⟨(R Z697 u30 30),Z1777,(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R Z1044 u17 17),Z1971,(R Z2962 u123 123),Z4054⟩,⟨Z1231,Z2170,Z3333,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1245,Z2183,Z3349⟩,⟨Z360,Z1429,(R u63 Z2399 63),Z3719⟩,⟨Z719,Z1790,Z2736,Z3886⟩,⟨Z1059,Z1985,Z2969,Z4063⟩⟩,⟨⟨(R u65 Z128 65),(R Z1283 u81 81),Z2226,Z3538⟩,⟨(R u65 Z450 65),(R u94 Z1527 94),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨Z922,(R u98 Z1841 98),Z2795,Z3944⟩,⟨Z1129,(R u112 Z2045 112),(R Z3016 u114 114),Z4111⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3589⟩,⟨(R (R Z563 u76 76) u79 79),(R u94 Z1551 94),(R u119 Z2633 119),Z3828⟩,⟨(R Z964 u81 81),Z1893,(R u119 Z2855 119),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1186,(R Z2089 u33 33),(R (R Z3122 u123 123) u128 128),Z4153⟩⟩,⟨⟨(R Z298 u66 66),Z1398,Z2348,Z3639⟩,⟨Z652,(R u98 Z1739 98),Z2692,Z3862⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),Z2932,Z4035⟩,⟨Z1214,(R u34 Z2122 34),(R u63 Z3268 63),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,(R Z2195 u59 59),Z3445⟩,⟨Z402,(R Z1444 u76 76),(R u112 Z2479 112),Z3733⟩,⟨(R u12 Z794 12),(R Z1796 u97 97),Z2753,Z3901⟩,⟨(R Z1070 u81 81),(R u119 Z1996 119),Z2978,Z4069⟩⟩,⟨⟨(R u12 Z146 12),(R u18 Z1296 18),(R u12 Z2243 12),Z3543⟩,⟨(R u12 Z472 12),(R u94 Z1532 94),Z2597,Z3800⟩,⟨Z935,Z1855,(R Z2804 u114 114),Z3951⟩,⟨Z1141,(R u112 Z2054 112),(R Z3092 u59 59),Z4118⟩⟩,⟨⟨(R u65 Z233 65),Z1369,(R Z2301 u61 61),Z3595⟩,⟨(R u12 Z588 12),(R (R Z1628 u30 30) u31 31),Z2653,Z3833⟩,⟨Z970,(R Z1903 u97 97),Z2877,(R (R Z3977 u15 15) u79 79)⟩,⟨Z1190,Z2096,(R (R Z3199 u30 30) u61 61),Z4157⟩⟩,⟨⟨Z307,(R u12 Z1402 12),(R u112 Z2358 112),Z3665⟩,⟨Z664,Z1752,(R Z2696 u114 114),Z3873⟩,⟨Z1025,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨Z1223,(R u98 Z2148 98),Z3317,Z1223⟩⟩⟩,⟨⟨⟨Z113,Z1264,Z2205,Z3491⟩,⟨(R u1 Z420 1),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3739⟩,⟨(R u112 Z823 112),(R u34 Z1802 34),Z2767,Z3907⟩,⟨(R u18 Z1077 18),Z2021,Z2994,Z4076⟩⟩,⟨⟨Z174,(R u82 Z1316 82),(R u112 Z2255 112),Z3564⟩,⟨(R u12 Z522 12),(R u94 Z1536 94),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z948,(R Z1874 u33 33),(R u127 (R u119 Z2840 119) 127),Z3958⟩,⟨(R (R Z1155 u31 31) u55 55),Z2060,Z3111,Z4122⟩⟩,⟨⟨Z244,(R Z1388 u95 95),Z2320,Z3615⟩,⟨Z625,(R u94 Z1643 94),Z2664,Z3841⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R Z2884 u55 55),Z4019⟩,⟨Z1198,Z2106,(R u94 Z3221 94),Z4161⟩⟩,⟨⟨Z329,(R u12 Z1410 12),(R u112 Z2367 112),Z3683⟩,⟨Z671,Z1765,Z2707,Z3877⟩,⟨Z1038,Z1959,(R (R Z2959 u123 123) u125 125),Z4049⟩,⟨Z1227,(R u98 Z2157 98),Z3327,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1274,(R Z2220 u123 123),Z3506⟩,⟨(R u65 Z443 65),(R u94 Z1479 94),Z2499,Z3765⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2788,Z3915⟩,⟨(R u82 Z1115 82),(R u112 Z2039 112),Z3003,Z4104⟩⟩,⟨⟨Z194,(R u82 Z1329 82),(R Z2273 u76 76),Z3575⟩,⟨Z558,(R u94 Z1541 94),Z2623,Z3817⟩,⟨Z953,Z1886,(R u127 (R u119 Z2847 119) 127),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z1176 u95 95),Z2074,(R (R Z3118 u123 123) u128 128),Z4129⟩⟩,⟨⟨Z276,(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z638,(R (R Z1657 u95 95) u128 128),Z2681,Z3858⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z2901,Z4031⟩,⟨Z1203,(R Z2114 u97 97),(R u63 Z3235 63),Z4165⟩⟩,⟨⟨Z342,Z1421,(R u112 Z2371 112),Z3691⟩,⟨(R u94 Z700 94),Z1779,(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R Z1046 u17 17),(R Z1979 u55 55),(R (R Z2964 u123 123) u125 125),Z4055⟩,⟨Z1235,Z2171,Z3335,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

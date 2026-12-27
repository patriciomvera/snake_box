import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2577227 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132504104607917) (lf 14832738461) (lf 85771570872336)) (node (lf 113811198697607) (lf 11946770586) (lf 67627280850987) (lf 16912449566)) (node (lf 10537361547) (lf 15638077641) (lf 4501537042520553046066) (lf 16107724912)) (node (lf 127005875298439) (lf 6241820755) (lf 16980541676) (lf 127005875298439))) (node (node (lf 10134610055) (lf 16308953267) (lf 576512435256164384) (lf 85772107743256)) (node (lf 10403094675) (lf 576496490592567328) (lf 1941613) (lf 16912449571)) (node (lf 35736342749213) (lf 6241755211) (lf 112434528969722038816768052) (lf 128657222615126)) (node (lf 96218878664843) (lf 4353854988144777773078) (lf 8658067569) (lf 96218878664843))) (node (node (lf 2885804043) (lf 531458844581576726) (lf 1941733) (lf 10469228572)) (node (lf 1237015) (lf 1745091) (lf 9298240007368016167084) (lf 105565330604086)) (node (lf 106113677893785) (lf 423382350740111374) (lf 8121147447) (lf 128658296356966)) (node (lf 15906218125) (lf 66526426882073) (lf 3309861) (lf 15906218125))) (node (node (lf 112710479126669) (lf 12953493657) (lf 66528037642343) (lf 286750)) (node (lf 963853893275631750) (lf 118210990497927) (lf 576522881959002160) (lf 15369502784)) (node (lf 1417379) (lf 114912858284177) (lf 16712114393) (lf 1417379)) (node (lf 62125695688745) (lf 14832787611) (lf 3162467) (lf 62125695688745)))) (node (node (node (lf 1597575) (lf 132504104607889) (lf 778327) (lf 100065222246416)) (node (lf 1187857) (lf 68723839311901) (lf 549498535348551722) (lf 1597603)) (node (lf 1269899) (lf 15638012041) (lf 134706483716275) (lf 16913031292)) (node (lf 3288670247) (lf 14564368595) (lf 1056891) (lf 3288670247))) (node (node (lf 13355901063) (lf 1482805) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 14161207443) (lf 12953452704) (lf 110016824868412175078228012) (lf 11677491246)) (node (lf 35736342749201) (lf 14832738507) (lf 136905641320629) (lf 138552827412566)) (node (lf 15772016811) (lf 119311441649815) (lf 1056889) (lf 15772016811))) (node (node (lf 13624254603) (lf 12282388631) (lf 65427854876711) (lf 105563585773596)) (node (lf 30238650327059) (lf 1745101) (lf 1974503) (lf 117659958689846)) (node (lf 105563922071704) (lf 13893197967) (lf 7986798679) (lf 138553901154406)) (node (lf 279249568330498062) (lf 5973286937) (lf 3277107) (lf 279249568330498062))) (node (node (lf 1171471) (lf 16711688361) (lf 108807751456828358694338600) (lf 12885426206)) (node (lf 1253401) (lf 127008023044231) (lf 16175177961) (lf 133053792796736)) (node (lf 1876137) (lf 1080978823360118928) (lf 8389615723) (lf 1876137)) (node (lf 62126769446957) (lf 14765670554) (lf 3309929) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 63225610018867) (lf 6376054815) (lf 117657408552976)) (node (lf 7674566190327676371080) (lf 4362592303) (lf 130307900334283) (lf 15435874339)) (node (lf 720662262378037388) (lf 12175328511995280900106) (lf 134156727894194) (lf 126457662455886)) (node (lf 1384615) (lf 14832836821) (lf 1007735) (lf 1384615))) (node (node (lf 84122371432583) (lf 1482931) (lf 8929260084949279064226) (lf 117657945423896)) (node (lf 7748434236364146507923) (lf 811075) (lf 139104127639757) (lf 11677769774)) (node (lf 2214830105) (lf 15906513101) (lf 139104933028021) (lf 15705350250)) (node (lf 4094009387) (lf 118761685926038) (lf 1056833) (lf 4094009387))) (node (node (lf 13624369291) (lf 12282405017) (lf 531481937547149350) (lf 10469810204)) (node (lf 100615582834835) (lf 1630279) (lf 1925327) (lf 128655075131446)) (node (lf 417827) (lf 5436465225) (lf 2039929) (lf 138554169589866)) (node (lf 11745452199) (lf 136903762043081) (lf 3195205) (lf 11745452199))) (node (node (lf 43433863536651) (lf 1116998272919437480) (lf 136905372803273) (lf 14362001438)) (node (lf 10268893321) (lf 4899528713) (lf 1085497268139327664) (lf 13826023502)) (node (lf 1026919682631073954) (lf 133605092925651) (lf 68727732084829) (lf 1026919682631073954)) (node (lf 97318524526737) (lf 8389369941) (lf 3277173) (lf 97318524526737)))) (node (node (node (lf 4765048839) (lf 133602945179827) (lf 576512435524665424) (lf 131951059927056)) (node (lf 7674638256168252833928) (lf 4228243487) (lf 15772442795) (lf 16107462768)) (node (lf 990878240020267148) (lf 15772278987) (lf 2007157) (lf 136353267253326)) (node (lf 15637749897) (lf 16443416725) (lf 974911) (lf 15637749897))) (node (node (lf 92919001391241) (lf 2007221) (lf 893029) (lf 131951596797976)) (node (lf 99516339658901) (lf 1859779) (lf 139104396091565) (lf 131953073193006)) (node (lf 2214797329) (lf 15906480269) (lf 9298276040562678857908) (lf 16242221170)) (node (lf 11611234445) (lf 5973401673) (lf 3350935) (lf 11611234445))) (node (node (lf 95117487743115) (lf 16711688375) (lf 15504007335) (lf 131951865233436)) (node (lf 118209782161559) (lf 98531217821732469624815622) (lf 1695919) (lf 138550679928886)) (node (lf 1466531) (lf 7583965261) (lf 576527280676700248) (lf 136355683172466)) (node (lf 1450033) (lf 136903761928345) (lf 3342661) (lf 1450033))) (node (node (lf 96216999387275) (lf 1458346) (lf 9150666052578913616040) (lf 15704342558)) (node (lf 14563877001) (lf 14564270279) (lf 67627683438643) (lf 15435874371)) (node (lf 100617059377319) (lf 14430134419) (lf 4722929499901061333052) (lf 100617059377319)) (node (lf 132503030849705) (lf 8389369885) (lf 3309943) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 16980353181) (lf 9663922192)) (node (lf 927837190414786698) (lf 35738221977629) (lf 59930564976683) (lf 11678277678)) (node (lf 10537361547) (lf 14027399305) (lf 4501537042520552914994) (lf 16241279043)) (node (lf 6715398561535624495238) (lf 6241853525) (lf 16980541660) (lf 6715398561535624495238))) (node (node (lf 11208351879) (lf 133602945163411) (lf 576511335744536608) (lf 10200793112)) (node (lf 12013707411) (lf 4722659250934311682080) (lf 68727060930667) (lf 16912769148)) (node (lf 2214846493) (lf 6241787981) (lf 112434676543674628493180980) (lf 131955757547606)) (node (lf 11611234443) (lf 4353854988144777674774) (lf 1056893) (lf 11611234443))) (node (node (lf 5033287691) (lf 531458844581478422) (lf 2007269) (lf 10940022812)) (node (lf 30238650343447) (lf 1679561) (lf 8855504637150434525356) (lf 12214362166)) (node (lf 106113677893777) (lf 423381800648753166) (lf 7986896999) (lf 131956831289446)) (node (lf 1062946280693907596) (lf 8120901717) (lf 3326245) (lf 1062946280693907596))) (node (node (lf 112711552966797) (lf 16711688373) (lf 62129454243913) (lf 1335326)) (node (lf 963870386017198226) (lf 127007083520135) (lf 508966138500743216) (lf 126456722931776)) (node (lf 1482915) (lf 132505178579089) (lf 16712016089) (lf 1482915)) (node (lf 35737416622097) (lf 14832722075) (lf 3309923) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 7084346957107568115856) (lf 778319) (lf 105562780467216)) (node (lf 88520417992845) (lf 68723570745373) (lf 15906726115) (lf 13825064995)) (node (lf 1286173) (lf 8560262142083443769480) (lf 134706483585203) (lf 117661569302606)) (node (lf 2751782921) (lf 14832804051) (lf 1056887) (lf 2751782921))) (node (node (lf 13356032135) (lf 7852171315) (lf 106994141370980030466244642) (lf 105563317338136)) (node (lf 12013756563) (lf 581699) (lf 139104396091627) (lf 13087653934)) (node (lf 2214846481) (lf 15906480331) (lf 139104664576213) (lf 15435874405)) (node (lf 15771984011) (lf 118211661586583) (lf 8658034753) (lf 15771984011))) (node (node (lf 10403045515) (lf 12282290327) (lf 65427854647335) (lf 13087506460)) (node (lf 47832446984211) (lf 1876173) (lf 1974479) (lf 12214640694)) (node (lf 105563922071696) (lf 936862535504150670) (lf 7986798647) (lf 131957099724906)) (node (lf 279249568330465294) (lf 8120901657) (lf 3309885) (lf 279249568330465294))) (node (node (lf 25840603766799) (lf 16711688345) (lf 108807751488355205353373736) (lf 548894)) (node (lf 396334361072549908) (lf 8486466157489772093634) (lf 16175177905) (lf 136352327729216)) (node (lf 1482925) (lf 1080978823360086160) (lf 8255332459) (lf 1482925)) (node (lf 62126769446953) (lf 14765605018) (lf 3244397) (lf 62126769446953)))) (node (node (node (lf 1597587) (lf 63225610002451) (lf 6375989279) (lf 15369109520)) (node (lf 7674638247921714299016) (lf 4362592287) (lf 130307900334251) (lf 15436374118)) (node (lf 8117288054694580748428) (lf 13893214411) (lf 134156727763122) (lf 128656685744206)) (node (lf 1450153) (lf 16443449557) (lf 1007711) (lf 1450153))) (node (node (lf 92918464454791) (lf 12148170901) (lf 8929278099347788546210) (lf 15369175064)) (node (lf 29139004497941) (lf 1630403) (lf 139104127639725) (lf 15369355310)) (node (lf 2214830097) (lf 14027432077) (lf 9298276040563618513076) (lf 16107044965)) (node (lf 4094042157) (lf 118761685827734) (lf 3162371) (lf 4094042157))) (node (node (lf 13624500363) (lf 16711606453) (lf 531481387455791142) (lf 15369207836)) (node (lf 118207768879251) (lf 47834058006599) (lf 1925295) (lf 131953610063926)) (node (lf 811043) (lf 7583965263) (lf 66528306077785) (lf 133057014022256)) (node (lf 11745452175) (lf 119311441666201) (lf 3227973) (lf 11745452175))) (node (node (lf 25840603750407) (lf 1116992775226982552) (lf 136905372803241) (lf 827422)) (node (lf 14563877013) (lf 5973352521) (lf 1990771) (lf 14362001475)) (node (lf 1368103) (lf 118211795902611) (lf 68727732019293) (lf 1368103)) (node (lf 132503030849709) (lf 6241820701) (lf 3309941) (lf 132503030849709)))) (node (node (node (lf 10134560903) (lf 12148170899) (lf 423388948413939744) (lf 133050571571216)) (node (lf 3422724115) (lf 1581121) (lf 15772246187) (lf 16241279011)) (node (lf 990879889489035404) (lf 13893197963) (lf 68727597867123) (lf 138552290541646)) (node (lf 1400875) (lf 1761367) (lf 778303) (lf 1400875))) (node (node (lf 110511187435657) (lf 16443154581) (lf 958565) (lf 133051108442136)) (node (lf 117108525703317) (lf 11953940565911115726914) (lf 132507057627309) (lf 133052584837166)) (node (lf 4362346521) (lf 1695823) (lf 8121147507) (lf 16644874360)) (node (lf 15906218155) (lf 8120901719) (lf 3178789) (lf 15906218155))) (node (node (lf 112709673787531) (lf 12282306713) (lf 127008828350631) (lf 133051376877596)) (node (lf 118209782145171) (lf 118211393167559) (lf 1080992568866095278) (lf 13087801408)) (node (lf 1859747) (lf 7583965257) (lf 576527280676601944) (lf 138554706460786)) (node (lf 35737416622125) (lf 977398781112287384) (lf 3211591) (lf 35737416622125))) (node (node (lf 113809185431691) (lf 1458330) (lf 1925227) (lf 16107044894)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 67627683307571) (lf 15436636262)) (node (lf 96218610196615) (lf 133605092909203) (lf 4722929499900524331068) (lf 96218610196615)) (node (lf 106114751783057) (lf 16980353237) (lf 3187075) (lf 106114751783057))))) (node (node (node (node (lf 1204359) (lf 106114751733905) (lf 139103053652125) (lf 10939924496)) (node (lf 927837190414786694) (lf 68723839311925) (lf 67627146371115) (lf 12215148598)) (node (lf 1286299) (lf 15638143177) (lf 4501537041969656250418) (lf 16241942642)) (node (lf 8486322024707362447522) (lf 7852466261) (lf 16980476124) (lf 8486322024707362447522))) (node (node (lf 13355835527) (lf 16308920467) (lf 1859683) (lf 10939990040)) (node (lf 10403111059) (lf 576496490592469024) (lf 68727060930637) (lf 100067235512366)) (node (lf 35736342749209) (lf 7315628109) (lf 139104933028083) (lf 133055269191766)) (node (lf 15772000427) (lf 4353854987594686316566) (lf 8658067521) (lf 15772000427))) (node (node (lf 5033517067) (lf 4353710854812276670486) (lf 1892455) (lf 95667980976156)) (node (lf 47830836387863) (lf 1745097) (lf 9298240007367613317292) (lf 13087719478)) (node (lf 106113677861009) (lf 114912858300615) (lf 7986896983) (lf 133056342933606)) (node (lf 1433647) (lf 5973385241) (lf 3211559) (lf 1433647))) (node (node (lf 918828891648401546) (lf 16711590041) (lf 66528037642313) (lf 11677319198)) (node (lf 963870386017198214) (lf 127008023109831) (lf 576522881958805552) (lf 128655746220096)) (node (lf 1417385) (lf 132505178546321) (lf 136905574121688) (lf 1417385)) (node (lf 62126769446959) (lf 14161633435) (lf 3342691) (lf 62126769446959)))) (node (node (node (lf 1335435) (lf 8855301943827497320616) (lf 778271) (lf 13087408144)) (node (lf 114909770817677) (lf 11658630518499183001628) (lf 15906726091) (lf 13825761358)) (node (lf 51131384569877) (lf 1663051) (lf 133605898215603) (lf 13825253454)) (node (lf 7046766631) (lf 16443416787) (lf 1056863) (lf 7046766631))) (node (node (lf 7305658333200028598407) (lf 4094074901) (lf 133606435250403) (lf 13087473688)) (node (lf 14161240211) (lf 614467) (lf 132507057873101) (lf 113261375242286)) (node (lf 4362346527) (lf 13758980237) (lf 139104664576181) (lf 15436914790)) (node (lf 8633859947400709554314) (lf 118761685926086) (lf 1056881) (lf 8633859947400709554314))) (node (node (lf 11476787339) (lf 100617260679318) (lf 531481937547378758) (lf 113260167282716)) (node (lf 47832447049751) (lf 1876181) (lf 1974447) (lf 15369420854)) (node (lf 319523) (lf 1712209) (lf 7986667575) (lf 133056611369066)) (node (lf 279249018239107086) (lf 136903762043093) (lf 3350935) (lf 279249018239107086))) (node (node (lf 43432789811215) (lf 16711491737) (lf 136905372803303) (lf 1597470)) (node (lf 396334361072549896) (lf 8486430125394151096454) (lf 132507057856721) (lf 138551351017536)) (node (lf 1876141) (lf 1728595) (lf 2072701) (lf 1876141)) (node (lf 62126769446929) (lf 14094516378) (lf 3309933) (lf 62126769446929)))) (node (node (node (lf 873787397950750854) (lf 11289920812058490978322) (lf 6376071249) (lf 126453501706256)) (node (lf 7674638256168252850316) (lf 4228309039) (lf 130307900137643) (lf 15704809578)) (node (lf 990879889489084564) (lf 15772262603) (lf 1099011914909499570) (lf 131955220676686)) (node (lf 1384585) (lf 16443482325) (lf 1007679) (lf 1384585))) (node (node (lf 110510650499207) (lf 16443154611) (lf 827491) (lf 126454038577176)) (node (lf 86321931657363) (lf 1663171) (lf 130307900154029) (lf 126455514972206)) (node (lf 4362346525) (lf 15906611405) (lf 9150688575524852891828) (lf 16108003440)) (node (lf 7315267629) (lf 118211594469526) (lf 3285391) (lf 7315267629))) (node (node (lf 7453250302387237781643) (lf 12953510057) (lf 15638257891) (lf 126454307012636)) (node (lf 100615582834823) (lf 56630687948871) (lf 1892559) (lf 133053121708086)) (node (lf 1368227) (lf 5436465169) (lf 4722911483303528562776) (lf 136355548954736)) (node (lf 11745419407) (lf 136903762043033) (lf 3260741) (lf 11745419407))) (node (node (lf 43433863536647) (lf 1116998272785121432) (lf 136904835670185) (lf 1875998)) (node (lf 10805780617) (lf 7047159881) (lf 67627817787475) (lf 14362894422)) (node (lf 56628540203047) (lf 16309199059) (lf 68727731888189) (lf 56628540203047)) (node (lf 106114751783081) (lf 8389369933) (lf 3252619) (lf 106114751783081)))) (node (node (node (lf 11208302727) (lf 16308936883) (lf 576512435524665376) (lf 136349106503696)) (node (lf 3422740499) (lf 35738221944865) (lf 129207851638955) (lf 16241680498)) (node (lf 1318945) (lf 15772246155) (lf 68727597867093) (lf 15369683030)) (node (lf 10994736873683535806474) (lf 65426915254343) (lf 576527830432333886) (lf 10994736873683535806474))) (node (node (lf 900812294652502150) (lf 1499191) (lf 1876195) (lf 136349643374616)) (node (lf 954862087250813074) (lf 1646787) (lf 139104127393965) (lf 136351119769646)) (node (lf 4362346513) (lf 423382350740144198) (lf 8121147495) (lf 16912449637)) (node (lf 11879686285) (lf 5973401625) (lf 3195173) (lf 11879686285))) (node (node (lf 95118293049483) (lf 16711606441) (lf 1044962122311188646) (lf 136349911810076)) (node (lf 118209782145159) (lf 113812943986823) (lf 1974385) (lf 113262583201856)) (node (lf 10773348927599370633250) (lf 7583965201) (lf 136905641238745) (lf 138555109113976)) (node (lf 62125695688749) (lf 1117012018828214424) (lf 3162443) (lf 62125695688749))) (node (node (lf 96216999387271) (lf 1392794) (lf 67627280851043) (lf 16241279006)) (node (lf 10537361555) (lf 13490512009) (lf 63228563054643) (lf 15705071722)) (node (lf 100616656707719) (lf 16309182611) (lf 139104664527069) (lf 100616656707719)) (node (lf 132504104607919) (lf 14832803997) (lf 3219847) (lf 132504104607919))))) (node (node (node (node (lf 1335431) (lf 132503030800529) (lf 1135028616360984732) (lf 95667175669776)) (node (lf 927837190347636870) (lf 68723839311917) (lf 549498535348551754) (lf 12886237248)) (node (lf 1269907) (lf 14564270217) (lf 134706483716307) (lf 16644595832)) (node (lf 8486285992611741450374) (lf 6241820693) (lf 139104597410012) (lf 8486285992611741450374))) (node (node (lf 11208417415) (lf 8929043885775664726162) (lf 63229100089443) (lf 95667712540696)) (node (lf 12013723795) (lf 12953460897) (lf 68727060930605) (lf 105564793733166)) (node (lf 2214846489) (lf 14027432139) (lf 136905641320661) (lf 136353804124246)) (node (lf 11745452171) (lf 119311441748119) (lf 8658034801) (lf 11745452171))) (node (node (lf 11476770955) (lf 12282388647) (lf 57731273252903) (lf 100066027552796)) (node (lf 47832447000599) (lf 1876169) (lf 1974507) (lf 113261912113206)) (node (lf 88521156264080) (lf 14027448519) (lf 7986896951) (lf 136354877866086)) (node (lf 279249568330498086) (lf 8120901705) (lf 3162411) (lf 279249568330498086))) (node (node (lf 918828892453707914) (lf 12953395353) (lf 108807456308923179341512744) (lf 12214255646)) (node (lf 963870385950048390) (lf 118211393151111) (lf 576522881690370096) (lf 131954281152576)) (node (lf 1482921) (lf 1080978823360118984) (lf 8389615731) (lf 1482921)) (node (lf 62125695688721) (lf 14765670602) (lf 3211625) (lf 62125695688721)))) (node (node (node (lf 1597579) (lf 1466419) (lf 6376054863) (lf 113259361976336)) (node (lf 6493974569610265067656) (lf 4362592311) (lf 15906726059) (lf 14362632278)) (node (lf 121506572230805) (lf 12175202411205714526218) (lf 134156727894226) (lf 15369617486)) (node (lf 7046832169) (lf 14295916693) (lf 1056831) (lf 7046832169))) (node (node (lf 1122313) (lf 7852236853) (lf 8634112179769926238370) (lf 113259898847256)) (node (lf 14161436819) (lf 680003) (lf 132507057873069) (lf 117659421818926)) (node (lf 35736342732825) (lf 14832771277) (lf 139104933028053) (lf 15704342629)) (node (lf 1417261) (lf 972895731106496662) (lf 8657969217) (lf 1417261))) (node (node (lf 11476885643) (lf 12953510069) (lf 531481937547378726) (lf 117658213859356)) (node (lf 47832446984199) (lf 1026937276964864194) (lf 1925351) (lf 126456051843126)) (node (lf 352291) (lf 5436465229) (lf 113038991888536552793096246) (lf 136355146301546)) (node (lf 11879702699) (lf 119311441764505) (lf 3178821) (lf 11879702699))) (node (node (lf 43433863553039) (lf 864791196094234776) (lf 136904835915977) (lf 13825064990)) (node (lf 10268893333) (lf 8486466154191170060422) (lf 132507057856689) (lf 13825065027)) (node (lf 1876149) (lf 14430150867) (lf 68727732084845) (lf 1876149)) (node (lf 106114751783085) (lf 1810525) (lf 3285391) (lf 106114751783085)))) (node (node (node (lf 1105927) (lf 12282405043) (lf 6241853473) (lf 128652524994576)) (node (lf 7674638256168252850312) (lf 4228309023) (lf 15772442827) (lf 16107044899)) (node (lf 990879889489084556) (lf 13758980235) (lf 133605831098546) (lf 133054732320846)) (node (lf 1908905) (lf 14832803989) (lf 974943) (lf 1908905))) (node (node (lf 110511187370119) (lf 1482901) (lf 860261) (lf 128653061865496)) (node (lf 117108257235091) (lf 1728707) (lf 139104396091597) (lf 128654538260526)) (node (lf 35736342700049) (lf 14832738445) (lf 9298262528114529304756) (lf 16241279077)) (node (lf 11879686315) (lf 1777753) (lf 3326211) (lf 11879686315))) (node (node (lf 86321394720907) (lf 12953510041) (lf 15504007367) (lf 128653330300956)) (node (lf 118207768879239) (lf 98530627489893313900199942) (lf 1892527) (lf 136351656640566)) (node (lf 1400995) (lf 62127843434513) (lf 576527280676700264) (lf 138554572243056)) (node (lf 792729753094504590) (lf 136903762026649) (lf 3293509) (lf 792729753094504590))) (node (node (lf 43433863667727) (lf 12013887643) (lf 8855486620552901755048) (lf 15435874334)) (node (lf 14563942553) (lf 14027399367) (lf 67627817787443) (lf 1876163)) (node (lf 88859811084653856798556166) (lf 16309215443) (lf 4722929499901061333084) (lf 88859811084653856798556166)) (node (lf 97318524493969) (lf 6241755165) (lf 3277175) (lf 97318524493969)))) (node (node (node (lf 13355786375) (lf 12282388627) (lf 576512435524599840) (lf 138548129792016)) (node (lf 5570453523) (lf 576496490592567344) (lf 1062978719843958954) (lf 16644333688)) (node (lf 18144022470681) (lf 8634004080183119200394) (lf 68727597867061) (lf 126458199326806)) (node (lf 11745468587) (lf 4353854988144777773126) (lf 8658067577) (lf 11745468587))) (node (node (lf 900812294652559497) (lf 531458844581576742) (lf 1908965) (lf 138548666662936)) (node (lf 954862087519248530) (lf 1679555) (lf 9298240007368016167116) (lf 138550143057966)) (node (lf 88521223381137) (lf 423382350740144142) (lf 8121147479) (lf 16913309820)) (node (lf 15906250925) (lf 66526426882121) (lf 3260709) (lf 15906250925))) (node (node (lf 95118293082253) (lf 16711606425) (lf 1908841) (lf 138548935098396)) (node (lf 819738705199775878) (lf 127008023060679) (lf 576522881959002192) (lf 117660629778496)) (node (lf 1384611) (lf 114912858316945) (lf 16712114409) (lf 1384611)) (node (lf 35737416622121) (lf 14832787659) (lf 3318163) (lf 35737416622121))) (node (node (lf 113809185431687) (lf 11946770586) (lf 67627280851019) (lf 16643981342)) (node (lf 10537361555) (lf 14564335817) (lf 4501537042520553046098) (lf 16107044931)) (node (lf 100617059360903) (lf 8929188018558074372242) (lf 139104597410012) (lf 100617059360903)) (node (lf 106114751766673) (lf 16980353229) (lf 83572547584016) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a23afc3770759 0x7b435344398872 0x794305476183ce 0xcf23b0c7610c0e) (w 0xb3a3b1c3530816 0x14f4226476585fe 0x1da603581c88ecf 0x114a3b5c1e30549)) (q (w 0xf2c31a476d82ea 0x1d541e586388edf 0x1dbe3b787468ee3 0xf723b9c1ed0549) (w 0xf4c167477585fe 0x118429e85548eef 0xa4414786a48ef3 0x1df620684208ef7))) (q (q (w 0x1dfe3a1835d0c29 0x8fa3c0c53d0b39 0xc641f34783851e 0x1e1e19387648f0b) (w 0x1e261af8361059d 0x17aa3c5c2d1073d 0xaec25485d30bea 0x174e0ba81c68953)) (q (w 0xa922f5c22104f1 0x4e421045f583ca 0xa5c334478d86ba 0x35c1d9478f8d82) (w 0x14f429f871e8f23 0x1d1c2a487268f27 0x14fc35747938f26 0x153436b47958d7a)))) (q (q (q (w 0x150436447978a7e 0x1b3a3cbc7970e4e 0x1d1a3ccc53d0a82 0x1e663cc86d70a96) (w 0x1e6e0ac82250029 0x71a3cec2390a71 0xbfc1d9479f83ca 0x118422847a185ee)) (q (w 0x1e96230855a8f47 0x16023d3c53d0b3e 0x149428947a98376 0x1eb613081708f57) (w 0x1ebe37a868f0029 0x107a3d8c5b10cd1 0x1c2400a47b3881a 0x1a1c00a47b58d46))) (q (q (w 0x16e42ec46878db6 0xaa23dbc5c30576 0x1eb23dcc585037e 0xc4c1f547ad84ce) (w 0xf3c3bb47bb87fe 0x1b7426c86a68eef 0x19bc208870a8f7b 0x104c20786708f7f)) (q (w 0xadc1f347bf8f7e 0x14fc3ae47c1856a 0x150436347c38e52 0x153436047c58e32) (w 0x153433847c78dbe 0x1a1400a47c98cce 0x7bc15446858d8a 0x1f361ff82ce8f97))))) (q (q (q (q (w 0x1f3e36483bb0dad 0x1a8c35f81ef02e1 0x16d42e447d18e7e 0x1afa2dac5bf042a) (w 0x5c23e8c7d103ea 0xaea347c71d0d1e 0x56413c47d38b9e 0x110c2c047d582ae)) (q (w 0x1eb43ecc4410faf 0x1a8c0b847ad8faa 0x99c3d686a38e7e 0x14fc33f47d584c2) (w 0x150433f47db8ce2 0x170a3efc6670fbb 0x199a2dcc15d0b72 0x42413e45c3851e))) (q (q (w 0x10f422185108fc3 0x1f961bc83b08fc7 0x1f9e0aa81590499 0x1fa615982b70769) (w 0x1ba23f5c2950d4d 0x1baa3f6c6eb0a76 0x1ba23f7c6c10a82 0x14423f8c6df0a8a)) (q (w 0x102420f47f38a4a 0x1fde29285648feb 0x1baa3fcc5a90cfd 0x1b5a3fdc5b10b52) (w 0x80415447fd8b52 0xbbe15982ee8fff 0x200635684130cc9 0x1672401c31b07cd)))) (q (q (q (w 0xa4433248058ace 0xa6435348078cd2 0xa92403c8070526 0xd0438548098526) (w 0x1aac00a480b8746 0x1f9c00a480d8d06 0x43c05f47e78fd2 0x52087c0a1072e)) (q (w 0x19c21cbc6f10d1a 0x19da346c409081a 0x109c33c480f881a 0x204e20688118cfa) (w 0x19d240ac233017d 0x10343314817881a 0x206e2d487469033 0x207621e84430a1d))) (q (q (w 0x61a40fc2990395 0x150c392418782aa 0x16a43aa48218a92 0x85c13c48238b5a) (w 0x1abc1dd86bc904b 0x20a628d8558904f 0xa82415c0c70485 0x5ac139482d8512)) (q (w 0xf042ac482f82ca 0x11c026808e9063 0x20d625184889067 0x9c241bc36f075d) (w 0x82a138c16502d6 0x6440c2420b8326 0x20e61b684fe830b 0x15da41dc3cb0ab1)))))) (q (q (q (q (q (w 0xdbc167483d8946 0x21061078500907f 0x1392421c1970615 0x9ea422c35d03ce) (w 0x64c34748478462 0x212e0cd81cc9093 0x42dd85fb0b65 0x146c33f45b382ba)) (q (w 0x213e0618242909b 0x912426c84d0d01 0xd742724851841e 0x2156251857a90a7) (w 0x90242bc38b080d 0x5d40e64859841e 0x56c21e843090b7 0xd740f384e68863))) (q (q (w 0x5d411f485d8b1a 0x160428c850090bf 0x102c206866e8a03 0x15fa431c31910c3) (w 0x5cc11f48658a32 0x21a628c858290cf 0x199a435c40d0c45 0x1284272486d881a)) (q (w 0x21c60f381c890df 0xf9c3e6c3fb0f99 0x41c1bc83ec90e7 0x54206866c90eb) (w 0xe4c29a48199032 0x21e60ba81ca90ef 0x219243dc0c30481 0x21fe27f887d8942)))) (q (q (q (w 0x1992440c3e104f9 0x41c1f44883881a 0x221e16d87cc910b 0x121a444c40d0cf1) (w 0xfbc43e488b8942 0x22361c6837e90fb 0x8fa447c4a10b09 0xe542c24891841e)) (q (w 0xad415b83ec9127 0x225e28c8558912b 0x173c2eec5fb0bb9 0xfb22e7c2bb061e) (w 0x78c30c48998632 0xf042ad489b8d72 0x7140f2889a913b 0x226e3b0889a913f))) (q (q (w 0x22862cb858d0f49 0xeca451c5190aad 0xddc1f648a585b6 0x22a625184e4914f) (w 0x155a0c3c191030d 0xac1da48ab88c2 0xe4416748ad804e 0xcbc3d083b1115f)) (q (w 0x22ce17c83b09163 0x22d61c98307059d 0x93245bc2e70769 0x59413a48b9841e) (w 0x22f619483e89177 0x22fe2b282390a6d 0xd2a460c51b0aad 0x21fc24348c38626))))) (q (q (q (q (w 0x231623084e090ff 0x11da463c23104dd 0x137a464c565032e 0x61c12648cb8946) (w 0x18b43128014919b 0xd1e1a383ac8c4b 0x233e26b84d3085d 0x5202ec05d0221)) (q (w 0x64c139415f82be 0x88412648d18552 0x23560f381ca91a7 0x57246bc2210501) (w 0x14942bf47b78f6e 0x11d623a856491b3 0x1bb2217c43d085d 0x108246dc5a30b62))) (q (q (w 0xddc1d848dd86ba 0x1e463bb879091bf 0xfa4470c3950a1d 0xef420e48e386ea) (w 0x1592472c5930b12 0x22cc1da48e7832e 0x13dc2da815c9167 0x16441d0422b8456)) (q (w 0xfbc20e45b58b26 0x23ae1bb83e711d3 0x20ea45ec8bd07d9 0x88428b483b8a82) (w 0x23be29d859c91db 0xfa41f38051063d 0x16962d2882c91e3 0x23ce11a850b0a69)))) (q (q (q (w 0xcfa47ac5af0b39 0x128c24348f786a6 0xbf401e44878ad2 0x9e247cc195003e) (w 0xd5421048fb846a 0x11841e5855a91fb 0x3141de83a291ff 0x240e17283b49203)) (q (w 0x137a482c2210a21 0x137a231c46306b6 0x31c1d1490786a6 0x242e06683a29213) (w 0x1992486c461120d 0x6ac46b490f9216 0x244e16a83a29223 0xaea48ac3f90839))) (q (q (w 0xa5c35245d98bb2 0x246648586a4922f 0x1d9a48dc7790d71 0x247635a86b908c2) (w 0x143a43dc29710f5 0x1184226491f8916 0x246e48d86b49243 0x248e1d680290761)) (q (w 0x12341f38395123d 0xce0198092923f 0x249649182ed0759 0x1392493c5190aed) (w 0xedc20c492986a6 0x24b61db841c9257 0x24be14b82210d49 0x24c619a832b07cd))))))) (q (q (q (q (q (q (w 0x1acc355891f059e 0x241e2d68906923f 0xe7a499c2d5073d 0x9b40b849358812) (w 0xef446486270a52 0x1ab416a8935076e 0xdb4359868309a2 0x1a0e35a8549123e)) (q (w 0x1aba49bc123083d 0x12b425a83770d06 0x1aac48f8375059e 0x134435646838d66) (w 0x1af423089071273 0xb3c25686b90d06 0x128435586b306ea 0x137a256c6b5123e))) (q (q (w 0xd4c20c468386ae 0x12b626784ac923f 0x249249dc46d0ac9 0x24aa49ec3531256) (w 0x4ec210493f86a6 0x10624a1c6a71283 0xa5c332494587de 0x1ab4400893c928f)) (q (w 0xc541f383ef09a2 0x1ae435986ab059e 0x25262a5859c927b 0x1fd24a5c1230841) (w 0x1ab41a986650246 0xfbc200864509a2 0x1aac167831507ce 0x24f435786b90d66)))) (q (q (q (w 0x236249ec6b90b5a 0x3641ee494d8f9a 0xaea4a7c3ad076a 0xc541f345d78bae) (w 0x145c11a853892a3 0xb543b349538a1e 0x14f42d385548ecf 0x6d4254455588c2)) (q (w 0x114c0c6846a836b 0x4b4332418d889a 0xec4069862688d7 0xcfa254c3b70796) (w 0x1b41a0495580da 0x24f6263893c92af 0x125c464839107cd 0x4241f64959898e))) (q (q (w 0x143c359895892b7 0x1ae24acc93d0a4e 0x257e3b1895d898e 0x1ab449286af05aa) (w 0x1aac1f3830d0632 0x24f41ca83930d6a 0x129625284de92c3 0xe44287849707cd)) (q (w 0x199249ec961127a 0x11843b3492f925e 0x1ab449286b90d5e 0x1ad435584d1098e) (w 0x143c21289590d7a 0x19923b3c93d12c2 0x24dc3224917922e 0x24f617283ac926f))))) (q (q (q (q (w 0x201a3b3c4cf0ecd 0x251e4a386a504b2 0x1af2499c5491265 0xae4218491b9236) (w 0x205605188148863 0x60a217c15b085d 0x110c29a418382aa 0x14de22185368a6b)) (q (w 0xbaa219c15b0865 0x56411342eb8566 0x6b60ab81ac844f 0xbb21bfc2b706fd) (w 0x110c29942ed8566 0x1e76221879c8a67 0x130a29cc4430a71 0xad418f44c38882))) (q (q (w 0x1e1e15a8786863f 0x11e223bc43f08ed 0x11042624479887e 0x12fe22084be898b) (w 0x226a260c4410981 0x5540c2489b8536 0x22d622188b4830b 0x21da446c2b71119)) (q (w 0x56c46748778886 0x23ce22188f2919f 0x148a233c43708cd 0xaac16c45238876) (w 0xc46156831085b3 0x672187c2ad061d 0x10dc234419d829e 0x148621d852088d3)))) (q (q (q (w 0x5da10ac1510429 0xaac16b4177829a 0x10a60a9842885af 0x20ea215c1530855) (w 0x16b43c6483b8b52 0x23762d688dc8f1b 0x22c23bcc5ab0ef1 0x10ec11548b18fd2)) (q (w 0x256614b82408457 0x10721d1c4090745 0x102c21049618b62 0x23f620988fc92c7) (w 0x2432480c40d1201 0x16b426f490d8b5a 0x242e2a6890a92cb 0x23fa4abc41312ad))) (q (q (w 0xef448448ff8b52 0x259e2a6859c9213 0x202a4b4c5ab0549 0x16dc000480b8f7e) (w 0x16de2dd815c8003 0x5722ddc5bd02b9 0x17040ae45bd8b7e 0x16fe2e882ba82bb)) (q (w 0x153a15dc5d50575 0x17e42a745c18bee 0x17462fd85e08a9f 0x16ea2e3c5fb0b8d) (w 0x17f42df45bb8bfa 0x16f62f785bc8b7f 0x175a15dc5ef0575 0x173400045d58bbe)))))) (q (q (q (q (q (w 0x5560aa80148003 0x520b1c1630029 0x55c00a415b82b6 0x5660ac801482af) (w 0x520b0c1610029 0x1a4c00a45cd8cc6 0x177e34e80148baf 0x522f0c6990029)) (q (w 0x1a7c00a45ef8c86 0x17e634a80148bef 0x5c200ac6050029 0x340b84007800e) (w 0x460088170801b 0x10a20b8c68902e1 0xac421544298562 0x10a621a84288857))) (q (q (w 0x10ba215c4350855 0x10f421945fb8572 0x17f621e88ce8867 0x56a302c38d11e5) (w 0x1bdc0b8415b8572 0x173633685cc82e3 0x177a2ebc6fb0bad 0x1c042f045df8e0a)) (q (w 0x17be32585ee8bc3 0x17e22fbc7070bed 0x183400a45f98dfa 0x18362a08782802b) (w 0x8aa321c40b11ed 0x150443d415182a2 0x192e09588fc8457 0x23fa331c4111215)))) (q (q (q (w 0x153448446898a7a 0x1a56011824c8d27 0x1a66006800702b1 0x233234ec04f0359) (w 0x9ea34fc0050152 0x3341d046f7815a 0x31c1d047838cca 0x227644e8626919f)) (q (w 0x145a470c38b11c1 0x2562479c511071a 0x132435c48f7819a 0x1adc24386b891fb) (w 0x242626a86ac91ff 0x1672485c34507cd 0xa1c2dc496b8ad2 0x1e563ca859c850f))) (q (q (w 0x20324aac35712a9 0x25b60068011000e 0x9ec13c84bd0d39 0xc3419f496f8b0a) (w 0x36c06e880c92e3 0x1224022830e92e7 0x25d6110827a861f 0x25de06285b50b39)) (q (w 0x13fa4bcc2e90769 0x133c35b497b884e 0x98c134896c92fb 0x128426f497f8d66) (w 0xf0406283a09303 0x26161c685829307 0x15624c3c5d50bd1 0x179c233498990d2))))) (q (q (q (q (w 0x133c35a44678b76 0x262e28d85548bcf 0xe7a4c6c4d50d69 0x132c356498f86da) (w 0x264e2b5859c9323 0xec449180a51019 0xf9c1f48051132b 0x1ad24ccc36f132f)) (q (w 0x15ac477499b8992 0x267e2518578933b 0x15fa4d0c52f0b05 0xc341f349a38a5e) (w 0x2bc34f49a586da 0x201c12b86a48d3f 0x941da49a7852e 0x25b6359896c9353))) (q (q (w 0x189a4d5c91f0d71 0x82415449ad8276 0x4e43538607135f 0x143a4d8c11d0276) (w 0xeca4d9c52b06e2 0x14b428849b581b2 0x108210cc219136f 0xcac18f49b9823a)) (q (w 0x26f625585849377 0x26fe17480d70769 0xd0419e80430621 0xc4619680908087) (w 0x24219ec0dd12f1 0xf7419680f701f2 0xbe4303878711e2 0xed43258393085a)))) (q (q (q (w 0x199404385130a2e 0xcf440680ab01b6 0xf9c1f48051132a 0x1ad435286bb06ee) (w 0x167429e85410a76 0x1af419d86b30d56 0x6d219ec79507de 0x118426f84e7064a)) (q (w 0xc9616883b2836b 0x1aea4bcc377132d 0xcf41db897911de 0xcf635e83ef0f2a) (w 0x1e564538103080d 0xcf44d5853d1335 0x1e5219ec6bd0b3a 0x1d9c18e82c3058a))) (q (q (w 0x146c41e479586ee 0x1aec06c88de932f 0x16742a0853b0d4a 0xedc41383cb0c4e) (w 0x199219ec6bd067a 0xfa408286451296 0x604126494b87de 0x42418e83ea9337)) (q (w 0x25f62b5897c9383 0x1ada4e1c33d0d76 0x271e2b589c5898e 0x252a4e4c4f50aa9) (w 0x1ae41a98419131e 0x270c35a82d5138e 0x1aec41386af0b22 0x14642aa494b867a)))))))) (q (q (q (q (q (q (q (w 0x272e1a984209387 0x23c44e6c32b0b09 0x1afc19d86ab07ce 0xcf426786b70ad2) (w 0x1a94110899a939f 0x19942da80c1019a 0x266e1be836d101a 0x14c46b87830d49)) (q (w 0x16444cd810907d6 0xcf41b688270d5e 0x26aa3c1c94b139e 0xfbc413899b8992) (w 0xc344af47838f06 0x246435588ed085e 0xb542c883e70cca 0x209c4a587830d6a))) (q (q (w 0x9ea48cc33d0d5e 0x131c217495f820a 0x243a4e7c6ab11da 0x1ae44e786a505aa) (w 0x1e0c35a83ef123e 0x252c2c886af104e 0x1992487c33d1232 0x263c48749198246)) (q (w 0x16443c186b505aa 0x1e0e41386af067a 0x1914332812312c5 0x1612487c3e9020a) (w 0x11844a5c3531302 0x25f435e86b90d6a 0x1afc2b586b7137a 0x25f619e86bb0ace)))) (q (q (q (w 0x25724dec2e90765 0xedc48789cf86a6 0x1afa487c37712f2 0x23c42b4832b0b0a) (w 0xddc1f3890f0d6e 0xcf419d86ab12fa 0x271c35d490f8f06 0xc343b1497d867a)) (q (w 0x25161a98944938f 0x1ae41a98919083d 0x1afc201864512fa 0x243c1f786bb0ace) (w 0x1e6c1404919867a 0x15a44e2497d85c2 0x26c420e49c58d7e 0xfbc1d683d30c4e))) (q (q (w 0x2746029827c9363 0x145c3cd8109114e 0x131c17082df085e 0xedc4d849d386ee) (w 0x27143e689d3075a 0x26c61bb86b30d56 0xeb41e986890c4d 0x254c212891d05a2)) (q (w 0x1d9c26782c50d6a 0x1acc35f85690d6e 0x271635c83770d7a 0xd4c1f7892b0759) (w 0x137c23e86b69257 0x424453831d123a 0x11844d584a9101a 0xb4417082df0d6a))))) (q (q (q (q (w 0xd4c4e287cd1256 0x24641bb89b10d72 0x1acc355890f07de 0xcf63c1833d0d7a) (w 0x11f6296821d0a21 0x6ac254c10104f9 0xfac056837e8f07 0x1bde05786f6921f)) (q (w 0x140a48cc1a504f9 0x1612281c20f06da 0xc7c1f5491d896e 0xdfc00580ad1257) (w 0xfe420f49ab91e2 0x10041fe82ce9363 0x1ad42a1859c938b 0x27561a9841e93a7))) (q (q (w 0x275e35d84cf13a5 0x10e02185dd0fa5 0x11a24ecc2e10765 0xc3443f4987930e) (w 0x21fe1f483eb06da 0xb3a4edc35311f9 0x26f24eec3d1079a 0xf5c16749bd81ba)) (q (w 0xcbc3b243d787b2 0x11bc45f47658722 0x48c32283fd138a 0xfbc20f86b30d56) (w 0x243e48783e6917f 0xfbc20189cf126d 0xbd40c78986926f 0xfc41fa84df09ca)))) (q (q (q (w 0x1aa4358841f0842 0x1afc1a984450aa2 0x97c31342f5867a 0x1a9417a8127130f) (w 0x132435c859d0a8e 0x1ae425186bb067a 0x1a9a17ac6bf0992 0x49c096862704d6)) (q (w 0x1ae41a98421067a 0x1ada4efc3b70992 0x199435d89d305ea 0x92c0c142f593ae) (w 0xecc22e80270322 0x252e22f894a8307 0xb3c4f0c4bd0b09 0x60c12e896d05be))) (q (q (w 0x1ae44a585650472 0x1ad435289990992 0x15142a185470d5e 0x10cc35d86b30b3a) (w 0xbd419e86ab13ae 0xbd44ef89d285eb 0x22fa17ac6650d76 0x1aec4e9833d13b6)) (q (w 0xedc1f7899a917f 0x22fe35d88bf13a6 0x11bc0c1c2df0305 0x150c35786b513ba) (w 0x1f341ff859d0a8a 0x275c21982f5117e 0x1aec19e86b30d56 0x12cc2c242f58cca)))))) (q (q (q (q (q (w 0x252e2988582917f 0x89a4ccc4b10b09 0x266e13c827d0156 0x9742c289d3891e) (w 0xcf445f894b12da 0x159c35f856b0d6e 0x1adc33289370d76 0xbd42b386bf0ad6)) (q (w 0x3141d142f58d76 0x275e2678430926f 0x1a9a4edc21f0499 0xd4c46549ad935a) (w 0x179a465c46d0d72 0x1d9a4efc6af0a92 0x152435783d106ee 0xcf417a84cf0d6a))) (q (q (w 0x279617d83ac93c7 0x69413c49e78ece 0xddc4f349e98442 0x25cc2a586a493cf) (w 0x1e5426783b10d6a 0x145a4f5c97906ee 0x27ac4ef49ed86fa 0x25324f1c2f513c6)) (q (w 0x12b635986ab095a 0x27ae35785490d69 0x27aa4efc3d113bd 0x277c2b289e708de) (w 0xbd44f18525095a 0x128c4b244ad867a 0x278e09d896093bf 0x12ec4f3c20309e1)))) (q (q (q (w 0xd4c4c085808977 0x143c264842e9303 0x81c25d896c93d7 0xd341aa84f10c0e) (w 0x27be1ff88d88977 0x1df249fc93f11f9 0x10bc23686b906a6 0xedc355855d0a1e)) (q (w 0x27c61ea8627024e 0x12ea4f9c3b70ef9 0xd4c35c89eb0a52 0x199409389f113e6) (w 0x27741ea89310c4e 0x12ee35986ab06ee 0x97c12c89430c4d 0x1abc2a686a5076e))) (q (q (w 0xd4c19e82f50976 0x152435a88fd095a 0xcf417a84bb0d5e 0x24c44ee44bb895a) (w 0x14942c1494386ee 0xbec465892493d7 0x1adc19d86ab08be 0x1592465c3ad0d7e)) (q (w 0x128c4bc83ef124e 0x92435249278d7e 0x1ad4217854b0a2e 0x232c49386b90992) (w 0x164435583770762 0xef44a048cb8d6e 0x97c12c86270d4e 0x15343528353067a))))) (q (q (q (q (w 0xcf417a88cb0d5e 0x1abc2a486b511fa 0x232e19e82f51196 0x25e41bb89e50f99) (w 0x160a47ec6b30d56 0x1ad4493c46f0f9a 0x159447e86af0a92 0x12b425d88cb0a4a)) (q (w 0xcf417a86b30d56 0x12ee4b586b6895b 0xcf41bb83d10ece 0x1992465c2f5095a) (w 0x1d9c1ec8627126e 0xedc256898f076e 0xcf426786b505aa 0x232e46586af05ea))) (q (q (w 0x12ea47ec21d0a25 0x232e25686bf1196 0x160a4a0c4ad0b39 0x273c20c896b87de) (w 0x232c19e8525076e 0x250c4f749cf85ea 0x25ac49f494393ba 0xcf417a88cb0a4a)) (q (w 0xb544c7850e927f 0x1abc49f86b5085e 0x232c29289cf1286 0xbd435986ab076e) (w 0x26b2256c4ad067a 0x232e4b6897f04ca 0x25f249fc2d50bcd 0x1e6c4538517093a)))) (q (q (q (w 0x248c3b383ad132a 0x1aac4bc83770f2a 0x1d9e02f808e893b 0x1a9c1a9846b083d) (w 0x247c1de862704d6 0x15a435b849d0d5e 0xbd425689410d7e 0x15a435b895d067a)) (q (w 0x179a24ec9410d7e 0x1aa4358804308c6 0xfc42b983530d6e 0x25e4357893f07ea) (w 0x15a435b849d07de 0xbd425689410d7e 0x25042b486b712ba 0x117c4c040438d7e))) (q (q (w 0xbd425685250aca 0x160224ec33d0086 0x12dc46c45738972 0x179e1ba87cd059e) (w 0x11c4263842f0a1e 0x1aac24e86b908da 0x10c29285650d66 0x10e19e82f5095a)) (q (w 0x37a17ac9490d49 0x10c49c433d8006 0x12b60938664893b 0x243a022c0450b9d) (w 0x14bc46445cf8626 0x1ec4064795858a 0x14bc167491f80fe 0x24fe25985809273))))))) (q (q (q (q (q (q (w 0x10c35685431319 0x242602189089283 0xb3a467c3bd119d 0xb242e749499342) (w 0x1f344d182ce8b9f 0x15ac4a0859c92bb 0x1ab426886bb0d6e 0x27141f549418086)) (q (w 0x2606302858692fb 0x176a058c0b70161 0x7ac2dc40b78b7e 0x17cc290498f83d2) (w 0x12b44c345218baa 0x135435a82f50be7 0x1adc2b480430d5a 0x1af435f849d083a))) (q (q (w 0x247c0e0809085eb 0x232c184837b0b02 0x159447388c90a1e 0x135430383d5085e) (w 0x12b41a6835d0c4e 0x1aac20e8419023a 0x1ae402186ad0d66 0x1af417a849d0a4a)) (q (w 0xf7c2c148cb9282 0x1e2c1a549878a4a 0xdb4057891f130e 0x10bc2a4850f0a22) (w 0xd7430389090d6a 0x232c3578419069a 0x1af417a8525093a 0x250402186ad0d56)))) (q (q (q (w 0x12b447542f58d72 0x3644b986270636 0x23fa3c5c0430d5a 0x17442ee8429061e) (w 0xd641ad851d0fa6 0x15a425184190aee 0x1ac422284cf0d6e 0x1ae427980430d52)) (q (w 0xc3e4a082f50d7e 0x14f4214c49d0975 0xbd435f830f0d6a 0xaa40ff87d485eb) (w 0x181c23586a7061f 0x474256835d0c4e 0xbd42b6841d0832 0xe1429042f58d72))) (q (q (w 0x15ec2bb8359045e 0x11ae0848910845f 0x12b61bd80db0761 0x8ba25dc5270a1d) (w 0x128c2f9841f05e6 0x152c35284d10d6e 0x13cc35486b10b22 0x10a435a86bd0d72)) (q (w 0x10c35686bf1212 0x160a117c2f51282 0x25b43d482f39102 0x10bc28785110462) (w 0x1494473849d1212 0x250435586bd045e 0x26d2117c2f5076e 0x150435a86a505ca))))) (q (q (q (q (w 0x10a435f45218a7a 0x209c1e586270a42 0x10c35683b70aa2 0x25e2290c22f05ea) (w 0x1acc355875f110e 0x8bc2a888270a42 0x10c35682f5076e 0x10c4c8422f9282)) (q (w 0xa02117c22f05eb 0x14ac2c14521844a 0x122423180448a4f 0x1aa4358842711fe) (w 0x1ae425185670086 0x1ab424e898d0d6e 0x8bc1fa83f10086 0x11617a86bf0d76))) (q (q (w 0x37435285410b39 0x277440686bd116e 0x1adc18980ff0ad2 0x13441f3880307d2) (w 0x1acc355897906ee 0x1ab41fc864507de 0x8bc35f80450086 0x1ad42a48428808b)) (q (w 0x1afc02286af1212 0x1464292891a808b 0x10a616484c285eb 0xed43c5883b0d49) (w 0x143c1ee851905b6 0x189c26a842f1366 0x1e1435e83130eee 0xddc1db894307ce)))) (q (q (q (w 0xfbc35986ab12f2 0x1ab40228941045e 0x237430344638086 0x15ee4f58826893b) (w 0x15ec26582f50b05 0x1144a084631212 0x8bc1f780430d5a 0x11641486ba8087)) (q (w 0x1602117c57d0ac9 0xc142ae82cf066a 0xbd61c886b30d56 0x118e2c184b71271) (w 0x1acc35584710b0a 0x16041ca82ce8abb 0xc04276855d065e 0x1602276c6b30d56))) (q (q (w 0x25fa2bdc4e90abe 0x12e44bf45dd8402 0x17762ee84f10be7 0xbd42ee455d8aba) (w 0x1af42d886a70aba 0x1afc2d686b90b52 0xe2447842f58b46 0x157625b84ab059e)) (q (w 0x1adc358c36d12f5 0x1aec28c83e70d6a 0x15fc19384c9098e 0x1d942ae895d11b2) (w 0x1ae435f82f505fe 0x16a42d685a30d7a 0x162c2c486b30d56 0x132c35c42f58086)))))) (q (q (q (q (q (w 0xbd617a80430b5a 0x1ae435f857b0bb9 0x16b42d186a70d7a 0x157602185b10b52) (w 0x15ee02185a30d7d 0xeb22eec5f30b09 0x1aec17b85f39072 0x1abc1de841a8f17)) (q (w 0x1adc35d84270f16 0x131c28c85250d6a 0x9ac2b286270992 0x13b41a6858b0b12) (w 0x100c322813307de 0x17743e683650c0e 0x15ec17a85b10d4e 0x1ae42ae86ab0d66))) (q (q (w 0x1af220dc0430b5a 0x10e021841b0b52 0x26c220dc1bf0b01 0xe4c29b44ed86ba) (w 0x4740a1849c8abb 0x25b40ff8606893b 0x1a94313824f0f1a 0x64c0218297134e)) (q (w 0xcb4032457b8cca 0x10c2c7841c80cb 0x15ec15445dd823a 0x95c48b457b8d72) (w 0x1af41e586270c0f 0x15ee021857b128e 0x1a9e0218259122d 0x19122eec5dd0af5)))) (q (q (q (w 0x1ae42ee83f9093a 0x1af224ec6bf0af6 0x189c24e83cb0d4e 0xeca24ec0430c0e) (w 0x23a41f5457b85ce 0x19160d3827c8bbb 0x2582353c19b0391 0x7944b446b787f2)) (q (w 0xef420484208f17 0x20a62b48854901b 0xa82151c1e50545 0x77c0ae4839850a) (w 0x34342415d83b6 0x9f242ac6cd0022 0x4ac46e4881820a 0x21560038854910f))) (q (q (w 0x232e1c983890a1d 0x9e246cc11d11d1 0x1b3442a48eb843a 0x23fe0ff82a890ab) (w 0x1672484c22504f5 0x16b420c491b8b62 0x1ec342491f8b26 0x1e6c4f6493980fe)) (q (w 0x14424a0c6c50d0a 0x9e24a3c21d0a52 0x21524b4c27d0156 0x20ea4b9c26104ce) (w 0x16124bcc67f109a 0x164c21389791116 0x218c44483e3061a 0xc4c3bb886b13ba))))) (q (q (q (q (w 0x19b440b868d10c2 0x146441d488b881a 0x222c33e850f12f3 0xf944318445085e) (w 0x1ddc43589dd0cfe 0x205c34688610626 0x19da445c40d0cda 0x2184445897b89aa)) (q (w 0x65401f488b881a 0x2194340403f81f2 0x165c2c688a909fe 0x4cc32040f98b26) (w 0xed4458890a90cb 0xf9c1c883469163 0x218433682cf06de 0x21b21a3c8170d1a))) (q (q (w 0x294445881901ba 0xd141d6876507d2 0x218445883470636 0x19b440b82cf06de) (w 0x21841af83610d1a 0x155420a84de868b 0x19fc230858d109a 0x22dc010834a868f)) (q (w 0x42440c435f85ce 0xd141af83ed020e 0x1a021afc68d10c2 0x1543dd819b106a) (w 0x2224409805b0212 0xd2c16d84d1059e 0x19b440b859300f6 0xd1443084d5101e)))) (q (q (q (w 0xd7c1bb836f0cf6 0x1fc1a540558d1a 0xde41af405b85ce 0x132c02a435f8d1a) (w 0x1a3402d835f1032 0x218202ac34510c2 0x1f341f443458996 0x1354450880e86bf)) (q (w 0xedc1a2867b10c2 0x1a341d689dd0cfe 0x205c43080550626 0x37440c44158cda) (w 0x105241ac68d01b6 0x1056346886105b6 0x164e2c9859710fd 0x164a41ac83510d9))) (q (q (w 0x19f426a880f1026 0x10541f2837707be 0x218c44488610d1a 0x222c41a441580aa) (w 0xc6c34683ad076a 0x204c490483590c2 0x165c222842f1366 0xb9433b45978d1a)) (q (w 0xec41e6867f0b2e 0xb441738819014a 0x1f341b783e9106a 0x1a3440b8415059e) (w 0xc6c18988630cda 0xd1433d886100aa 0x27741a3867c879b 0x29405583b10a2e))))))))) (q (q (q (q (q (q (q (q (w 0xde434084a30cda 0x10564098486868f 0x2064167834711c6 0xb9c16d880f085e) (w 0x19b4346881705ca 0x218418d8313061a 0xd1433d83cd0d02 0xd1e02a88631112)) (q (w 0x19fc4c585170cf9 0xed41db89dd014e 0x121e3368379075a 0x19f41bb88e312a5) (w 0x1a0433f83cb1316 0x27743af841490db 0x20643c8886b10da 0x205c222842f090e))) (q (q (w 0xc4c186866d0d1a 0x218c44488610636 0x1a041a2867b00aa 0x21821e6c347079a) (w 0xf9441a441589aa 0xd1c20a880f079a 0xedc211405580aa 0x220c0f388a8868f)) (q (w 0xd74430858d09b2 0x222434080550c06 0x21821e6c3450cf6 0x13441e6441589a2) (w 0x8d411343cd90c2 0x9ec12482268847 0x27742b283b30a62 0x19b422f84610cfe)))) (q (q (q (w 0xde41f083ff10ba 0x21bc07c442f86ee 0x19f41b6858d085e 0x220c0f3835d06ee) (w 0x205c26584d90cf6 0x222402a860310c2 0x105434683771026 0x4241f540f9879a)) (q (w 0x1f341bc82e71032 0x218407c82db079a 0x3e633688170d1a 0x3e41f283df0b25) (w 0x1a341bb867d1026 0x3e61e684151112 0x252416785970cfd 0xc4c41a82d105b6))) (q (q (w 0x1a3440b83e707d2 0x19b41e6841510c2 0xd1a20ac67b01f2 0xb6c32083ad0266) (w 0x10541f787cd0806 0x16341a2867b06ba 0x19b4430868d102e 0x3e41e680550c06)) (q (w 0xfa202ac86112f6 0x103402a40f98722 0x3e607c82ce80ab 0xbb21a2c0a702b1) (w 0xd1e1da83b105f2 0x145a1e6c3770a2d 0x10361bb850f046a 0x3e220ac1b10b65))))) (q (q (q (q (w 0xe241d940f9917a 0x9f2217c2e7116e 0xb442294487809a 0x164e16f82ce8b1b) (w 0xb5a2cbc5c70b6d 0x114205bc2ab016e 0xbec1d942d782ea 0xb7c07c4451860a)) (q (w 0x3e63f483b50762 0x16322d9c9cd07d5 0x13542fd458d82ea 0xdfc1c583ea8b6f) (w 0xe2c1bf45c792b6 0xfec4c2835e8d1b 0x1222407c895058a 0x5cc45c4813884e))) (q (q (w 0x206617d82ee902f 0x241241ac2f905dd 0x123c179485d8a4a 0xbce292850f0b02) (w 0x180a430c35712ad 0x183a431c06f00ee 0x218e431866f00d6 0xd02400c8010085)) (q (w 0x154021486b85aa 0x1dec3f586c090db 0xa6414a86668ef7 0x21be2d689ca8fd7) (w 0x21fe066854d0741 0x220e334812b0c15 0x1a6425a81a5093d 0xb2c18a83db04da)))) (q (q (q (w 0xfaa165c2310586 0x134413b870f128a 0x202a444c441093e 0xb541a98077019a) (w 0x1c3c26988010cea 0x152c14788890632 0x1cb438e86e10b42 0x9ac366873f0e6a)) (q (w 0xb2c1db83db059e 0x24ca165c2b7015e 0x153446743db876e 0x1c7c36786351017) (w 0x1344467862e9113 0x222e363870b0a96 0x127217ac85f05e9 0x152c17a877b052a))) (q (q (w 0x222444583db0d92 0xb2c1ec84d309a2 0xdb410782f306ee 0x144428780551196) (w 0x220a165c4c7099e 0xbd608e8099025a 0xf6e3a1854911ed 0x143a450c7eb125d)) (q (w 0xf9413e48b186ee 0x6940e0849f1173 0x1a640d288b8919f 0x2bc15b843f0462) (w 0x1b4c1ed867a91c7 0x242e0f286dc87b7 0xf6c26f84e106a6 0x4d4320492191b6)))))) (q (q (q (q (q (w 0x1b7a17ac2f50cd2 0xbd449087230bea 0xf6c39142f591b6 0x9ac444888b120e) (w 0x228440087bf05ea 0x12840df827d020a 0x22c446788e3093e 0x133c46483090602)) (q (w 0x69426384d309a2 0x8c422f843f0d32 0xbcc16588e70aca 0x2bc1b682b7041e) (w 0x19a2165c5110a1e 0x1ef217ac6dd00ee 0x177a1edc2990526 0x1efe39c800d000e))) (q (q (w 0x200625083ef0b09 0x22260fa81ef000d 0x222e0fa81ef0d31 0x22862e686750019) (w 0x22864508675000d 0x42467c855052e 0x215414b88cf0cea 0x166c2c7841e919f)) (q (w 0x23c2490c35311c7 0x160c2c28605097a 0x24841f783f90d02 0x133413c866f0cf6) (w 0x19b432084d309b2 0x1364478492f833e 0x22fc30284bd1267 0xfe436c85830b0a)))) (q (q (q (w 0x67c13c86c507de 0x133436386d31242 0xa5c323829709b2 0xaa408e8141125e) (w 0x9ac1308257119e 0x1fac303492184ce 0x1732303c92104ae 0x19d4444800d0022)) (q (w 0x95c0f78855052e 0x181e303826704c2 0x181c3f5c7eb122d 0xa4c2e1460784ae) (w 0x22ac33b45c38f1e 0x19d400888a08f1f 0x16041ca85349143 0xa02490c585122f))) (q (q (w 0x21342ab492f820e 0x16642c782210cfa 0x163c2ab49458cfe 0x144433e497b8b32) (w 0x25144bd8519109a 0x180a4bfc67f08c2 0x173403e84df06ae 0x12840df81d70096)) (q (w 0x228c337858f0b02 0x9e44b4827d048e 0x19dc33d846112fe 0x136426b84cd0bfa) (w 0x19b433f88a1033e 0x94440385990b1e 0x181c2e1825b04be 0x261e0088686930b))))) (q (q (q (q (w 0x1b840cf81a7000e 0x16642c788aa931b 0x264426b86e29323 0x170c403825f0dd6) (w 0x265630389850526 0x182a4d0c4d7100d 0x1a1c250807d0d06 0x75c1ed804b0b02)) (q (w 0x268437184610836 0x91c34c89950a32 0x163c13c896904fa 0x97c37586db0dc2) (w 0x170c128825b131a 0x181c4c28293100e 0x1c006898687b7 0x133437346838dc2))) (q (q (w 0x2614149880707b6 0x23cc3ce43db8c0e 0x2414374479d8a22 0x1b9c4c885190a36) (w 0x135c26685fd0dc6 0x1b6c37583db0dda 0x170c12f89850526 0x23021edc607100e)) (q (w 0xd5420f460788c2 0x261605783ec9183 0x1b7a4c3c4d50db9 0x22fa4c8c6e305aa) (w 0x14d248bc4b3122e 0x1ea40dd88939126 0x268601b80fa932b 0x6b419a84cd0985)))) (q (q (q (w 0x268e3d485830b02 0x6ec26184cd0359 0x268c16483950b0a 0x18141f08582872b) (w 0x26b61188278934f 0x26d60c9819103ad 0x1c52299c8930a65 0x1b9a449c35506ba)) (q (w 0x17f428849cf8d12 0xb41e8803e93cb 0x13641a3403f8766 0xdec1a349ed89ae) (w 0x27c60fd82a893df 0x27ce1f688bd063d 0x9324fac1d304f9 0x9a400349f782fe))) (q (q (w 0x68c13e49f984c6 0x27f628d874c93f7 0x27fe2cc858f0ab1 0x17ea500c1bb0b09) (w 0x28162638a038992 0x281e36982950d71 0x282636482950d5d 0x1b1a505c5250b01)) (q (w 0x109c3674a0d85aa 0x28460e789ac941f 0x6a4509c3350985 0x26b450ac5830b02) (w 0x2a44f94a178472 0x1a1414b85cc9433 0x28761de83a29437 0x287e36982970cf5))))))) (q (q (q (q (q (q (w 0x19e2510c2a90b85 0x284c2c14a238946 0x289611c8a138b02 0x1faa513c10704f5) (w 0x28462e182a91422 0x28840f781f5119d 0x28462e187eb1422 0x28861d8892301bd)) (q (w 0x28a603e80790b99 0x5ec515c07d03ad 0x7cc4504a2d83ee 0x1f342c241f983f2) (w 0xda4161836a945f 0x63616a818c86d3 0x107a1b5c03b01f5 0x51c1544a318b62))) (q (q (w 0x16c43fc866904d6 0x19040998055083e 0x28c43344a338c06 0x19040998a330402) (w 0x12e42c283ef0806 0xd943018055069a 0x12e433a866d145e 0x28ce29885809463)) (q (w 0x13344d6869d108d 0x19a251aca330956 0x246a51bc62313c6 0x170c333856b0a8e) (w 0x9a412e867d0cd2 0x131c47386790a4a 0x9b451b4a3980aa 0xedc02a83ef04d2)))) (q (q (q (w 0x132c4d54a379472 0x12ac25b89dd0cda 0x161451b86750cda 0x28dc2c185250a5e) (w 0x28ee2668806946f 0x28d44508a371471 0x28de2d882a4946b 0xfa251cc365059d)) (q (w 0x150c2264a3d820a 0x65c1828478947f 0x16844cf44798ac6 0x168c2d4875c933f) (w 0x290e09d8a369483 0x291636b83c10c51 0x291e31283c10bed 0x29261dd83bd0c79))) (q (q (w 0x292439383cb0c61 0x18bc1de870a9497 0x293e3f387ae949b 0x2492528c4d70ced) (w 0x18da492c3ad05f6 0xef431d4a53877a 0x180c276864094ab 0x13b608e81450282)) (q (w 0x9a452bc2631141 0x296e0f684e494b3 0x1b7a52ec2d50745 0x180a52fc6c9051e) (w 0x23ea530c12d027a 0x223c2724a638352 0xd4c363488f87de 0x1dc3634a658da6))))) (q (q (q (q (w 0x10ce15c843294cf 0x1922fec2b90bf9 0x95c4b940498092 0x220e530888280cb) (w 0x1a62454c5a11151 0x168441446998022 0x21fe208887e9053 0x12724b9c0dd13ed)) (q (w 0x167c41c449d80aa 0x27562d689d49073 0x1e4248bc16b122d 0x1f0447847918012) (w 0x254e40e895291e3 0x265a349c4090d25 0xb343ca49978ad6 0x179e15b85e68f2b))) (q (q (w 0x203a4fbc28f0be9 0x5ac50b42cd859a 0x1ade09a86b6901f 0x23ba499c4d31265) (w 0x104c4aa48ef8b3e 0x260e208898292ab 0x149a530c5a90541 0xa3c152452787f6)) (q (w 0xe7e207839e94d3 0x290a535c5a90841 0x1f044d54a43851e 0x29b614885f49357) (w 0x25da276c5ad09d9 0x167c2ab44118822 0x20c001808492ef 0x38c00280e48107)))) (q (q (q (w 0x38e0b88698810b 0x2752072c4091015 0x169c4cb46998816 0x265e1ff89989017) (w 0x27da205c40b10dd 0x159c477486f8b5e 0x26662d189b091df 0x29724d8c13b14c1)) (q (w 0x16bc53649d58a92 0x6d62d381b493ef 0x197a530c1bb0985 0x14e42884a6d8246) (w 0x844d44a6f91e6 0x29c626686d29353 0x25b2539c4d90d8d 0xe7a4b6c255049e))) (q (q (w 0xb543a4439f85aa 0x2b428b4a758e36 0x29e61a9896294ef 0x244e2cd85991225) (w 0x1d7253dc02101c1 0x160253ec74908c2 0x11843ac4a7f912e 0x11843a74a818e8a)) (q (w 0x442eb4a838e82 0x7d40f78889001a 0x222639686e3049e 0x1c00680110bed) (w 0x93c12c8a858e76 0x27fa543c19303de 0xe341d84a898796 0x2a3605280de9517)))))) (q (q (q (q (q (w 0x19a184c3090079 0x91c13c4a8f8672 0x2a4e052827a9523 0x2a5626682590fd5) (w 0x209454bc69d04f5 0x93c3f5482582d6 0xa644504a99899a 0x2a6426687eb12da)) (q (w 0x2a6e110879c92db 0x1afa54ec4b90b09 0x161254fc6810532 0x2a6c4768aa187c2) (w 0x9ec13c81bb140a 0x21342ac4aa38442 0x12e42998572954b 0x2a8c33e8aa50a67))) (q (q (w 0x2a642cc858f0796 0x13343f5825512da 0xf6c3118a950cfe 0x6945014a998532) (w 0x11411082790f3a 0x25b42cc858f153e 0x1af41e587eb04aa 0x133454c8627152a)) (q (w 0x14644ff404587b6 0x25b41e580450ae6 0x2a5435e87eb04aa 0xf6c2668a990c4e) (w 0x189e1e08912808b 0x22a2489c45f08b9 0x146c39f496d86ae 0x1efa54ac73b0e72)))) (q (q (q (w 0x442fb87b50a36 0x2a5654a8007001a 0x12c548ca9103ad 0x34008815a9533) (w 0x38a54fc43d000e 0x440aa4aa3842e 0x186c1ab8716954b 0x1d5c28d8752954f)) (q (w 0x190414b86469553 0x163c42986029557 0x170c0a18045143e 0x214c3044aad9422) (w 0x2aac0a18aad052e 0x163c0d984a70516 0x170c0228a1f1422 0xa3411482268517))) (q (q (w 0x172c13d80af06ee 0x1b242ea8105147a 0xf241e283ef07ea 0x163c3c6841f077a) (w 0x1b0c508811d0b36 0x1824314835d0d96 0xa2c0228a1f0536 0x170c55581410286)) (q (w 0x474471428b9422 0xa2c14b860306ba 0x287c5088aab0286 0x24ca145c5c3008a) (w 0x28c05e82c9071e 0xad402481190466 0x9f413d819f07d6 0x50414583ef020a))))) (q (q (q (q (w 0x1fac2e18aab0286 0x135c36740499422 0x1261fc8048817b 0x1faa08cc51b0dad) (w 0x13643f5428b89a6 0x129e26b85fa851b 0x172e36382970cdd 0x1fac467819f1335)) (q (w 0x19dc14b86ce91c7 0x41c4c2827a955b 0x19c40638626930b 0x2abe31186670cfe) (w 0x287c508811d0d31 0x12602485c3008a 0x124558c4d90b95 0xa5c36840498fd6))) (q (q (w 0x128c2698ab38cf2 0x170c0228a1f0fd6 0x2acc0248828956b 0x170c0228a1f0516) (w 0x2ade1bb89228517 0x220455583f90d31 0x284408e828d0b96 0xa362e18045143e)) (q (w 0x1b5c4738231119d 0x146421083b70796 0x18a413d835d0af2 0x50c0a081050c12) (w 0x163c14583f91556 0x284408e859b0b2a 0x1242e18045143e 0x1fac146819f156a)))) (q (q (q (w 0x15e608283ea8517 0x287c508859b09d9 0xa2c14b85c3008a 0xf2c52c867e89db) (w 0x166c0a1860311ba 0x11450f8a11023a 0x1fac146819f0b86 0x20a22e5c28b052e)) (q (w 0x287c2e58aab07f2 0x2acc02485c3008a 0x1263f5828d0352 0xa5c02484ed0c45) (w 0xa2441440498516 0xa3608482808517 0x28ea276c31d12b5 0x202c33e45cb808a))) (q (q (w 0x12a60d384a891bb 0x17624ebc9d7093d 0x94c4504a1f931e 0x1140fc88069477) (w 0x2aae03e85cc83f3 0x84052804b0b99 0x1a02559c24d0502 0x16642ca88a90a02)) (q (w 0x140633c84270cf6 0x19dc337820f06ae 0x134c26b84d904f2 0x7e433d81bf03b2) (w 0x19f40f8860302d6 0x67c0f785c30bd6 0x2acc107850083f3 0x128426e81d303aa)))))))) (q (q (q (q (q (q (q (w 0x1a0442e867d09ca 0x170c26986791152 0x118433f88070bfa 0xd5c33481ed09ce) (w 0x204424441d58b1e 0x139e33c84a30b2a 0x28ea280c2390a21 0x5ac5124a3b84ba)) (q (w 0x2ad628c8a889567 0xf6c31181a31346 0x22ba55cc2590cfe 0xec41da87e905f2) (w 0x19c41e0841c915f 0x163c33a8583115e 0x19fc1ed86230b36 0xaa408e84bd0492))) (q (q (w 0x9e44d38921037e 0x228455c85eb04fa 0x188c55a8259049e 0x166e12c867f07b6) (w 0x2ad60d285eb122d 0x269c1d888310ce1 0x9f413c88770492 0x160c0dd85190bd6)) (q (w 0x2ad42cd83ef0b0a 0xf6c31185990b1e 0x93c45082590cfe 0xf6c54486228b37) (w 0x19f4426867f1573 0x2372426c2590bd6 0x1a0433f84251536 0x9642ca84890cf2)))) (q (q (q (w 0x19ec34086790946 0xfe432048dd808a 0x16542444abb8286 0x2af6022867b0946) (w 0x135433783531151 0x109454d88110cee 0x2aec30181e7157a 0x1994154867911ba)) (q (w 0x66c0cf81b7034a 0x22842cd8681109a 0x11412c824f0cf6 0x28ec3ce84e68b37) (w 0x19d40cd819f1546 0x19ec2fe84d30ada 0x201c26b8677099a 0x210413c44e78b36))) (q (q (w 0x180c0f6896c8ccb 0x75c54c85cd00fa 0x9f44b4824703f2 0x133433d866904f2) (w 0x136433784d30cf2 0x139c4d688a1100e 0x75430144e78b36 0x2a4454c85cd00fa)) (q (w 0x19dc26681f90cf6 0x67c26b866f04fa 0x19d410f8aa309b2 0x268a0eac59b100e) (w 0x69c0d488a10472 0x1a040ea8279033e 0x7562cd880709ce 0x17344b986270ce1))))) (q (q (q (q (w 0x9ec12680a50182 0x19fc0c883db0c46 0x19bc26b867704ba 0x75412a880709b2) (w 0x268c28c897a83f3 0x134c0d381f9128a 0x19fc26b867708c2 0x201c266867b04ba)) (q (w 0x21a20fcc1d504aa 0x2484261897b066a 0x59c0fc897f0bd6 0x11842fe84d302ca) (w 0x97433f84d70cee 0x95440384cd0cf6 0x2abc55841d583aa 0x7e60ea87eb07b6))) (q (q (w 0x1fac0cf8a5914a2 0x143a273c1d50b86 0x17f42cdc58307c2 0x2ab2313c2730a4a) (w 0x189c13484d703f2 0x9f413c8969044e 0x1fac1ed84e7135a 0x75402486810b86)) (q (w 0x139e1bb89a883f3 0x75c113804b1436 0x26b413e827912d2 0x170c50882a70fd6) (w 0x284c28c8ab88c4f 0x1fac26680490d02 0x10a429a481183aa 0x19fa214ca131242)))) (q (q (q (w 0xf6c41781a91022 0x7e431381d50fd6 0x17f4458462783aa 0x204613188e30a4a) (w 0x170c3f5862704d2 0x7e40ea80490d02 0x170c40887ea8c4f 0x7e40ea80490d02)) (q (w 0x9ca0fcc6270322 0x6440fc882f142e 0x12426686810c4e 0x7561ed81d50fd6) (w 0x13820fcc9310985 0x6fc49044e18942 0xb5433746278852 0x14dc1c689229023))) (q (q (w 0x123c0d645378aba 0x229a2aec1bb09ae 0x1892420c04f00a6 0x1c319800d0022) (w 0x1c2fc46338c66 0x21363988011001a 0x55a46ec19f12d1 0x29ba4a2c011000e)) (q (w 0x25b612c8255153e 0x440068007072d 0x5d4363497f8e1e 0x162420e49a98e22) (w 0x1ac40f4a1780aa 0x28ee16a89009437 0x1c528c15704f1 0x5c400680e30022)))))) (q (q (q (q (q (w 0x98c22084b91533 0x5645284aad84d2 0x2946131826902e2 0x98c52887d7000d) (w 0x32528caad04d2 0x9a45568a510fae 0x1f5c0084a5184c6 0x98c1348aad14a2)) (q (w 0x152c51d87ae8faf 0x1a141cb85d71442 0x2415b80130c5a 0xd940e187cd0346) (w 0x9640a38a31011a 0x15843ff816d04d6 0x157c26584c909e2 0x1f5c1008aad0b02))) (q (q (w 0x152c3a2408d8806 0x33406186308c5b 0x2ab404685848faf 0x28c62d4859c811b) (w 0x294609981310bfd 0x1f5c31480c50d91 0x2ab600680148faf 0x3400880070bad)) (q (w 0x443df4aaf8e5a 0x2ac60ba881e8f7f 0x2ae636b81750e8d 0xfa255dc0550b39) (w 0x2af61bb88bd115e 0x2afe17d83050ebd 0x2b0617b82ff0ebd 0x90a561c4130685)))) (q (q (q (w 0x10420a4ac5819a 0x9e220ac1cb038e 0xb545614ac79122 0x5d45624ac980ee) (w 0x2b360ba882a9597 0x1fea567c1250541 0x207a568c8db0a62 0x78c404481f80ee)) (q (w 0x2b5614981d495a7 0x1c9256bc29903a9 0x159256cc5470a9a 0x1b9a21fc443087e) (w 0x8323b0c89f0ec2 0x68c2f5420d8326 0x994136897e913f 0x17f424c81ac95b7))) (q (q (w 0x22ee0b588ba95bb 0x2b7e0e081bf0129 0x1752570c06b0ce1 0xa141434ae387e2) (w 0xa1e0d48880850b 0x6721acc3590949 0xfc42ec40418082 0x1040e5419d87ea)) (q (w 0xfd45714041838e 0x119623285d887e3 0x1f82252c0c111a5 0x10b438f4ae38356) (w 0x1c8a572c54b15b2 0x133c3904ae7899a 0x2bae133868e95d3 0x1a3a576c1410551))))) (q (q (q (q (w 0x2bb413081f503de 0x2bbe2d08aba95db 0x22aa578c1bd0221 0x13243914af38b4e) (w 0x2bde03b81cc95eb 0x19c257cc42d05e5 0x10cc22e4afb8fae 0x1ac4384afd899e)) (q (w 0xaee15d85c095ff 0x16021b1c3631471 0x14ec39245c18472 0x2c0606887ae9473) (w 0x155c2ad83850a45 0x148e2988a12870b 0x1a62581c7931575 0x22342bf4b0587de))) (q (q (w 0x16ac29e88aa960f 0x14fc2a287589613 0x2c360cf8aa29617 0xe92587c10902a9) (w 0x1d32157c2ab055e 0x1932588c5690ace 0x1a643a542898512 0x2c5616a876c9627)) (q (w 0x2c5e3ab84c90e91 0xb2e285850d0595 0xe8a58cc54d11ed 0x1862169c2d30772) (w 0xee6449860f06a6 0x1240ea82970db1 0xd741dd87548093 0x1b62449c41f083a)))) (q (q (q (w 0x15243674b1b8ad2 0x102c3694b1d8a9a 0x299c3334b1f8d8e 0x1f5c063862294cf) (w 0x344a24b218736 0x81c071494582e2 0x12ac3a74b238406 0x207439c4b258eaa)) (q (w 0x2c9e3538278903b 0x2ca6389856b0e2d 0x1efa54bca9704f1 0x79449447bf8e72) (w 0x2cb61dc84209657 0x26ee02984951375 0x2cbe3a5856b0ea5 0x2c92598c56b0e61))) (q (q (w 0x2fa592c7590ad6 0x1c92050c0a10732 0x16c436f43998ace 0xb5e16a82d69667) (w 0x202259ac1a51335 0x2ce60968b378b62 0xe5a59dcaa304f5 0x2ab259ec109020e)) (q (w 0x196a556c0070022 0x14fc47b4b3f87f2 0x2d0e02b80909683 0x17c0d284af0385) (w 0x19dc0ba860c895f 0x2d1e2b5867c968b 0x180219bc3370121 0x1c9a09ec135027a))))))) (q (q (q (q (q (q (w 0x173251ccb0b1472 0x6040ad4b4981a2 0x15a43a54b4b8bf6 0x153458a4b4d8eae) (w 0x2d3e10e827a962b 0x2d4638984a30e29 0x2c7438f854b0d91 0x1c00885ee96a7)) (q (w 0x15143a24b55801a 0x19da410c8210e3e 0x17825abc67f0a7a 0x2d6600680070022) (w 0x1922428c85104f1 0x4043434b5b8246 0x2d7e0db894496bb 0x3400885470bbd))) (q (q (w 0x199a5b0c855000e 0x1b3a5b1c67d0a8e 0x1b525b2c5470a86 0x1c82316cb650c5a) (w 0x1d425b3c7250ad6 0xb543314b698ad6 0x23bc38d4b6b8776 0x1d2c046874e96db)) (q (w 0x22ac3a74b6f8ea2 0x1802455c7410e96 0x284a5b8c1230256 0x38c54b4b7382d6) (w 0x16b42d1875696eb 0x2de6536868096ef 0x2dee33c85690d01 0x21965b888650c05)))) (q (q (q (w 0x183a5b8c0450939 0x1c625bec66f0256 0x2dc40214b7f8a7e 0x18e409d86e696e3) (w 0x4b4093862a9703 0x4b409d86229707 0x1b4c2a08754970b 0x18a42a58634970f)) (q (w 0x17fc0ff86329713 0x18825c5c12b024e 0x19025c6c1270246 0x2e3e5c686230262) (w 0x29fa5acc73516b1 0x272c3914a7f8956 0xb543a14b918e16 0x2e564e589371727))) (q (q (w 0x2e5e31783cb0e31 0x1d525a3cb470cf1 0x9e25ccca4b1396 0x1f645cdcaa3128a) (w 0x2e7e3098aac973b 0x294431081390c01 0x18fc1e5875c94a3 0x2e8e1fc865c9743)) (q (w 0x2e9632683f90e35 0x2e9e3ab83f90cb1 0x2ea631f83bd0e51 0x1a3a5d1cba30eb9) (w 0xd4c3b84bab8a7e 0x2eb620e841f172e 0x2ebe09581390c45 0x2ebc30181270bfd))))) (q (q (q (q (w 0x2dfe5bf870a9763 0x1efa5a8cb510e35 0x14fc3aa4bb391de 0x13245cc4bb58e46) (w 0x13243a94b998f26 0xe6c26a8792976f 0x1d5c2648a749773 0x49c38d89cb126e)) (q (w 0x2ef60a189ae9777 0x1d4a5dfc0e30fe5 0xef409387171396 0x9645cc8b7e9783) (w 0x14fc1cd812701d2 0x2dfc12c8bb896ff 0x384052897496ff 0x2ee616a89369733))) (q (q (w 0x2e561de81271729 0x2a6a299c16b0a65 0x27a44bf4bc3940a 0x2f0c2678b95049e) (w 0x1c4c4e58b4c978b 0x2eec2ce8569178a 0x2f165e183bd024e 0x29ba5e3c02111a5)) (q (w 0x13444128bc98b6e 0x8845bf8ad7178a 0x2f025e2c1c504b2 0x2ee43a24bcb900a) (w 0x13242ce85670e2e 0x2eee1de8bbb1796 0x2c465888b690eb5 0x2b5c5dd84d10b3a)))) (q (q (q (w 0x28025b4cbc516fe 0x23b420e8add07de 0x9ec027841106da 0xef409382210bd6) (w 0x9e412789449403 0x1f6404685331546 0x1c644e484109777 0x2e54388871504b2)) (q (w 0x28045e083bd099e 0x2ca44e5874a9393 0x2f042ce856b1392 0x28045dd83bd024e) (w 0x27265b48ad716fe 0xfbc049834907cd 0xd34076841d005e 0x9e40a389a70efa))) (q (q (w 0x2984154827d1102 0x10a431381c1097a 0x49c12c824f1242 0x2eec26880c5077a) (w 0x2da450089c901d2 0xbe12a8ad716fe 0x272a1a4c8cb12a5 0x1df638587231496)) (q (w 0xed24a9c2a715e1 0x50c47f445b88b6 0x23e418383b29393 0xb241ee403d807a) (w 0x27a4127896c9403 0x3743be496d8442 0x227c13d80a502b6 0x9645e18a6f153e)))))) (q (q (q (q (q (w 0x1df6110896d104a 0x96454d84590bf5 0x2f243be4af191a6 0x25b44128af104b2) (w 0x3740ad477d8442 0x9543be4af181b6 0xbc09380e9038a 0x1a8c5d98a8496d3)) (q (w 0x14ec29e874496ff 0x2ece2a18758972b 0x2f063ab88ef0ea5 0x16725b6cb6d0e2d) (w 0x272430e4bc5972a 0x108420e83551746 0x2f1656b8bc50e32 0x2dfa5e4c4c71621))) (q (q (w 0x49c56b824f178a 0x2da45e484c904b2 0x2e545d9874696ff 0x2dfe2658b7e972b) (w 0x1172412c2171049 0x2db438c447988f2 0x2ece5e0875496db 0x96456b8b6d1396)) (q (w 0x272e0938b6916fe 0x2e542ce4b6d89aa 0x2c445e0c25916ff 0x2b5c5b689cb09a2) (w 0x14ec3aa49cb96d2 0x2f162a1874296db 0x150c38b4bcb8ea6 0x9544e54bcd8e22)))) (q (q (q (w 0x2f242648bc09397 0xfaa5e0cb6915ae 0xfbc5d1810512e2 0x2e5c1a980770d32) (w 0x49c07482590eaa 0x25c65e089cb0796 0x25c2172c2e50765 0x2e54402497189aa)) (q (w 0x25c412c8ba10eb2 0xf2c5b480e915ae 0x1c46648059396 0x12e4550497181c6) (w 0x9e413d804f035a 0x714502822111da 0x1c55249cb898e 0x2eea0b8c00d02e2))) (q (q (w 0x20144e58aa584aa 0x106e20d8a129397 0xf725b4c35314d5 0x2e5e1d883b505f2) (w 0x2a2e43b8a8b0a69 0x13c2ae88e90b09 0x2e8e2f5822104f6 0x126410c82551289)) (q (w 0x17ac3ec84db13d2 0x12b44de85f68433 0x282c1db83cb1496 0x71410c855d1746) (w 0x9ec027812701d2 0x2a825d1c5eb0442 0x6b44768bbb8376 0x2e8c26884d50bf6))))) (q (q (q (q (w 0x8842f5827b009e 0x2e8e40289cb038a 0x2a2c5e0c8af0b05 0x9244d38b91179f) (w 0x12f40dd827904fa 0x1f6412c84291242 0x2e460e284cf104a 0x9f412489a70761)) (q (w 0x248452581bb04f2 0xedc5e8c2590852 0x71426788251722 0x93c12a8b9a9723) (w 0x1f640e284db122e 0x27025c8cb9104b2 0x3a45c84b9b87de 0x20144e5802f024e))) (q (q (w 0x1e943934b919746 0x2f3c5ca871f0e46 0x9e413e8249134e 0x10a449084bd0376) (w 0x1f64268882504b2 0x2f425e9c1c509aa 0x2f4c1db84d1104a 0x20144e58ba31722)) (q (w 0xbe07481c5005e 0x2e3c5d789c90c05 0x272e29e855a900b 0x2da43374b9188c2) (w 0x19f45e184d50cf6 0x96433f8ad711de 0x96433f83cb0d02 0x22840748805005e)))) (q (q (q (w 0x20160178255049e 0x19f44f485fb1535 0x228433f880511de 0x1a04127825904aa) (w 0xaa2402c02f15ae 0x15740db858511b2 0xaa244fc89f0bd6 0xd4c44f86271372)) (q (w 0x1354264866f0cf6 0x2eec13d489f956a 0x236611085eb11da 0x236455287a50cf5) (w 0x227c33b85fb0a7a 0x19fc45083cb156a 0x2014127825904aa 0x984556402f805e))) (q (q (w 0x27f2309c12b0c26 0x13245ca47a58946 0xbc12c863c900b 0x292420e489f84ae) (w 0x15440e282550efa 0x292459649b9913e 0x15443be8bc309aa 0x27f6477863a8efb)) (q (w 0x227c56b81c50efa 0x1df6017863f04aa 0x146c41e84c90c71 0x18841fc89b90c76) (w 0x18dc2b4877d1392 0x18cc31f889f099e 0x1df6017824f04aa 0x27f454d896d0bf5)))))))))) (q (q (w 0x227c2a88ad70efa 0x18ca3bec02f0c7e 0x17fc12782551392 0xbc3be812b171a) (w 0x227e2b386a28efb 0x1ca2329c65316a9 0x95c3be496d8ace 0x66c43886388efb)) (q (w 0x2b5c2f588d9140a 0x1284422487180d6 0x21c455289210c72 0x954127863304b2) (w 0x211601782570efa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(23,7121267441558748520473),(25,62870636635062723996123271),(30,7932856640005456601222),(31,616559126632581996418067185799),(32,90068884550283068271067174),(33,95663820357678),(34,16174817343),(36,16912924735),(42,95),(45,7933036814230610911367),(46,6383294111765882896523),(50,106114416058422),(65,113261375783055),(66,117659959230615),(70,139104932995265),(80,1103480875222524053),(88,64383048328715367900954771),(91,247614002861602096447494873094),(94,100067303014454),(113,1026919683100868776),(114,47834259185689),(124,8523422700980447428758),(135,121508115734677),(140,9150404784419448447030),(158,85771571175457),(168,4538425991329451671570),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,122105197422654854925770786),(175,873791246241448070),(176,873793445264703622),(177,873797843311214726),(184,1026919682631073959),(187,10847144907794660253702),(193,70126220951342823417389230),(194,126456052433063),(195,126455515504774),(198,59817693991661355475900838904668479560),(206,15053106169082238533698),(214,1053937981860438154),(218,168800160858396484364908356664655144878146),(234,516126),(252,1080994218402005164),(261,864788446912544912),(262,1080969475564880044),(266,1378164161628233746),(268,626471110977417104378851418286),(275,1089971177462849682),(277,544965794837291033),(279,9335174027911947329752),(312,136352328237229),(322,123617277192009961460531234),(323,15772016797),(324,7600761188634916823101),(325,4612194984015327404061),(326,11946770571),(337,38689795484596856615723040),(343,531476438915244054),(349,163355310700935027896652610293898863460406),(357,9187573052623585460403),(358,16980287642),(361,531472590087725078),(363,35667149065317487917588527),(364,12027736550504451858438),(370,1040450275608486038),(373,1035945575865450695),(374,1035941177416278150),(375,1035945575462789254),(377,1139547611231772898),(378,927847080649941007),(388,1049431082355728518),(391,869282699281571964),(392,62871706699349633019265160),(399,1053955576194228362),(402,118761685434439),(411,66800826302568819349110920),(414,819738705199775883),(418,873796744135131270),(419,8486470663288824971398),(420,9298276039463033053394),(428,576529479364313165),(431,9335079437474217869466),(433,8892357580805304238225),(436,131955422773392),(437,65289410570967669760229521),(447,1089988771796639890),(450,921066079429888123372256952372),(458,1139539362880774282),(459,927821796849270862),(460,1089988765957447766),(463,4353895520541424107599),(465,531473140380385302),(476,131955220938833),(486,133605831139506),(491,9187505488733100589209),(493,1253439),(504,14942425704639981224002),(517,62128313196576),(518,133605831139509),(520,316948316615754797159429693465),(522,1115127104774152607910333941118177508008804358),(525,1139544862251368625),(529,1103514961828012178),(532,76473708765688922161709228),(533,194621209395299),(535,968391031765778567),(536,16242229475),(537,16242262243),(540,13429788191944845393964),(543,16711983320),(552,128107534688406),(557,8523418197380820164758),(561,626472924403071551763864158402),(562,1010195646232350740450671951938),(563,2271889873848535090615370251567138),(564,13282196222757367775272),(565,133606434857099),(570,1121530462131003561),(571,1080992019110232232),(572,8855477611153885544614),(574,139104530219189),(579,10335936651),(590,1135039060446134318),(594,133602945056791),(595,15705333935),(596,11745337483),(598,1094493471136735379),(599,8892389086209070309521),(605,1121529913046376658),(607,1135039063399416012),(608,1135039063399415980),(609,1080994218401956012),(610,1135039063399170220),(624,1067423488015138864),(627,133605092352135),(630,15772303499),(640,133605830860978),(641,7785332210516859191411),(656,133602072543379),(657,9335174029561348661420),(659,16980533461),(665,1139547061408899245),(666,1117027414004367540),(667,9298262528113656627335),(668,1135043461982617780),(679,122105935535646271603392566),(682,544999334170386520),(686,130307631440010),(697,139104597450925),(700,14765605021),(701,972895730904776839),(710,7342335622723857211439),(713,69823878766432928203858114),(715,11031603344631304355874),(717,1139544862452629659),(722,562985691710226461),(729,139102986543258),(730,553991138517336086),(731,15705333967),(732,15089887040847405711394),(733,14499591230488700059682),(734,14794739135668052885538),(735,14499591248083033849922),(736,16980476085),(737,12886392895),(739,8929188013056690634891),(741,1974335),(742,80273610948638),(743,1089992070465708237),(744,3187043),(745,3800308532600855978026),(746,14942313105852063088706),(747,1035908187906162790),(748,15052993570294320398402),(750,7453178230496327041056),(751,1089951383434608754),(752,1080944184179867760),(755,76473745663681218561597640),(757,16308953258),(759,702641815480746012),(761,534855084039548722297055371362),(762,4722875425365827117088),(763,1116972981198831736),(764,1053922586415644778),(765,15705358563),(766,1859759),(770,136355885244595),(771,38690238458686994794815591),(774,544971292731129894),(777,58337017233056073467043871),(786,684627416971264024),(787,76473708765688922161709233),(790,133056343490679),(793,810742502202212376),(801,62127709175822),(802,11745312907),(805,576509136116899857),(809,810742502202245148),(817,396364600662482975),(818,6272442489094758359138),(833,864790096045736000),(834,819735405792378934),(835,864771402066083904),(836,66528037625881),(838,1089992620221554834),(839,963869287847886934),(841,47833453879321),(842,824256598411174023),(844,62128581632032),(846,1053937981860438171),(847,1035943925054292115),(849,1135006073687965820),(851,770149624362426382),(856,63775338521714209518870631),(859,563001636373930013),(891,1728659),(943,133605160050886),(944,8855301942176215605295),(945,62127709175878),(946,1026942225639678146),(947,53199119357155448965939336),(948,2287612463763440263185),(949,4722659250933439135761),(950,4353895526037841174575),(951,1117019161626460249),(952,1117024659184681049),(953,4722875425365826994193),(954,1117012018828288152),(955,8412692696941886718105),(956,4464634545523806371905),(957,105565331505215),(958,76169447903163196755009567),(959,1080990364070625361),(960,4722915988551550877758),(961,15771869323),(962,129207381934287),(963,1026940026280878283),(964,8412670175645416308881),(965,4464621008333893394464),(966,508958440845156369),(967,69517957539324481074241566),(968,8412683683694915035271),(969,136354878636151),(970,9335174029561080512725),(971,136353804632183),(972,136354878374007),(973,1094481374092542086),(974,1135043461848514738),(975,4169256928722152669222),(976,118211527385238),(977,4464643552723060965414),(978,73148645725928042867335277),(979,563016481458937944),(980,139104596893867),(981,1139547611231568050),(982,139101174333593),(983,963850593868234838),(984,12885958686),(985,576511335207272479),(986,1134987379708313724),(987,2028448957264014187371642338213922),(988,1139531664957218976),(989,139102114128026),(990,105558351282222),(991,1089970077414260850),(992,1802435),(993,1135043459901522039),(994,1117005969500332110),(995,963875885588340800),(996,117659958960158),(997,106114617548960),(998,1139536064882999490),(999,1117010367546597430),(1000,9298028306845622304814),(1001,14315123807345938333762),(1002,106114416058492),(1003,963870386016215063),(1004,2072805),(1005,136353804115998),(1006,136347428249630),(1007,136351656632350),(1008,1392779),(1009,16309330098),(1010,118761685434515),(1011,7932924192900087103622),(1012,14430003350),(1013,12215238719),(1014,1117025761380720704),(1015,1116998272918937664),(1016,1089988770453708864),(1017,1139547611231699122),(1018,576511335677427744),(1019,1139547611231748312),(1020,16644055070),(1021,16644571265),(1022,136351656714294),(1023,132504104575136),(1024,16979435613),(1025,120960373612683),(1026,136355684163703),(1027,12886327359),(1028,576496489652813855),(1029,4612231017211802509404),(1030,576508586428203033),(1031,139104328523951),(1032,927798153926205470),(1033,4501523527323087593514),(1034,116560246309013),(1035,100615380688935),(1036,1049465171377447046),(1037,136354877939814),(1038,15369650290),(1039,355810761995763743),(1040,133056343752823),(1041,16644964481),(1042,128655142854830),(1043,1117010367009726510),(1044,563012083009683516),(1045,4353823448651587174425),(1046,4722929468561355440157),(1047,136351657074840),(1048,4722911483303528423449),(1049,6494024117452704669832),(1050,1035947225669755014),(1051,972895731307823254),(1052,4612230989720588820512),(1053,66528238559257),(1054,38690238463189494776291420),(1055,8412683687543608770754),(1056,133605092581515),(1057,7969930299079226892424),(1058,58337422881249267879763985),(1059,1482906),(1060,963869288183464022),(1061,770149624295243790),(1062,1053941280395296874),(1063,4353710854811471306777),(1064,6272424443905829027862),(1065,576522881958543377),(1066,819754099772031030),(1067,1135028616293875868),(1068,806209208646557718),(1069,3800308532600788828174),(1070,1139547611231699127),(1071,4353895506245625200687),(1072,508950193300037649),(1073,113259361722383),(1074,10470162465),(1075,752166013118111794),(1076,16980344949),(1077,3800452665383265624078),(1078,11677450286),(1079,508942495712141344),(1081,9335079437474352136386),(1082,14430060691),(1083,1117027414004408500),(1084,3800308532600855977998),(1085,531454995955179545),(1086,139096073543773),(1087,396364601467789343),(1088,1392797),(1089,12886081569),(1090,14765670547),(1091,508958440845205521),(1092,8486326529956726489152),(1093,564559297937638673671957897362),(1094,1103514963975757970),(1095,9334629024177985290288),(1096,806209208646557734),(1097,614090799757515365918439637009),(1098,1597594),(1099,1103452285571088472),(1100,129206710821018),(1101,1080959577744744497),(1102,430849077575369174876257181742),(1103,9297969755651815989363),(1104,98967590600734),(1105,1103452285571088488),(1106,972895730905194646),(1107,133605092835482),(1108,563012083009585200),(1109,614090803668837618887477330026),(1110,118211594215559),(1111,8412710711340798935190),(1112,134156727894231),(1113,118211594494102),(1114,1103501219409182857),(1115,968389382498336903),(1116,14161633450),(1117,136352328163480),(1118,14094540954),(1119,139103993299117),(1120,4722789871817454780433),(1121,936862535705477262),(1122,4722911480554212614192),(1123,864791196027125912),(1124,75264635363109006095352008),(1125,133605831155925),(1126,8486326530506415587462),(1127,819754099772031039),(1128,9150454355355659141272),(1129,133602945056918),(1130,4169243409676329164814),(1131,133602945089690),(1132,1139544311555612845),(1133,16913006721),(1134,11745468563),(1135,133605160050838),(1136,133605831188693),(1137,1089971177462759487),(1138,553993337540182041),(1139,136905573990569),(1140,995365892702011424),(1141,16308936874),(1142,133605831098551),(1143,563016481593081918),(1144,1053963273178300620),(1145,133605831123122),(1146,4501537040869876047934),(1147,531472588476923935),(1148,13355909257),(1149,16443154602),(1150,134156727763125),(1151,106114483224721),(1152,531472589483401241),(1153,1040449725517127830),(1154,134156727894199),(1155,62129655578703),(1156,16308715667),(1157,7600923311624432263215),(1158,544997684567400527),(1159,1089992070465749194),(1160,1094503914349478027),(1161,1040455772025438313),(1162,4722929484506018873373),(1163,1139547061408850093),(1164,15772000410),(1165,549504032034005054),(1166,139104395952333),(1167,554004882748276816),(1168,1139547061408858292),(1169,118761685926023),(1170,70428415467721786926940354),(1171,76473745668180420343922882),(1172,576522881958797360),(1173,8634067131677480796298),(1174,977351494192562208),(1175,11946770579),(1176,15906521293),(1177,990907380434223279),(1178,531473140380483654),(1179,4353827965996116467737),(1180,7637771781922016583734),(1181,1121530463808970968),(1182,1040450275608510671),(1183,139104597401773),(1184,8966135533403448066102),(1185,76473745663674070997852354),(1186,1026919682631098536),(1187,136905506963637),(1188,76473745596115677668245698),(1189,139104932823221),(1190,76473745663678469782438082),(1191,74961333870937287085834423),(1192,129207381934285),(1193,7121240444704224657556),(1194,508950193568473105),(1195,360331405596811281),(1196,531454995955179542),(1197,14094516363),(1198,76473745632148872733720770),(1199,1458333),(1200,423388948413816864),(1201,576509136184401952),(1202,62129655578704),(1203,4722915973707069898807),(1204,1392787),(1205,16980541533),(1206,1135024762096869462),(1207,9335106464569875644590),(1208,569521333595312034896233693334),(1209,968374537145409671),(1210,16308953242),(1211,563016481794588776),(1212,134698295025689),(1213,66528238960703),(1214,8412625134700467560602),(1215,927840490828922958),(1216,9335169523761758757043),(1217,4464643538428000198681),(1218,1654931),(1219,127006478549056),(1220,9335043363591919943768),(1221,4612231017211802476632),(1222,7084360468456138932288),(1223,123616834470152191827386402),(1224,8486466149785069477952),(1225,4722897970854774947902),(1226,9335169527057608974507),(1227,16980467917),(1228,563001635836788765),(1229,133053122248874),(1230,4722911481653657059390),(1231,4612235521361185693756),(1232,65289410570967669760229511),(1233,1139544861848199306),(1234,14764630091),(1235,1139547059328016539),(1236,8486430115490425069607),(1237,73148646153821141134328012),(1238,1482922),(1239,132504104468625),(1240,544971293200973849),(1241,1139544311555875029),(1242,96218677321870),(1243,1139544311555596466),(1245,130305953980587),(1246,1040450275608289415),(1247,1040449725516685447),(1248,15772385419),(1249,1103448436743397464),(1250,1026942224498704541),(1251,111608014168134),(1252,106114483200145),(1253,576527279737069656),(1254,139102986543307),(1255,8855301913036406128665),(1256,13624361099),(1257,1090001417723625652),(1258,463919145969901590),(1259,1090000867967975594),(1260,972895730502123655),(1261,100616455241875),(1262,9187505488733838868674),(1263,563012083009781840),(1264,139102986543277),(1265,423388948413816857),(1266,1099011912761753775),(1267,8892393620597372199057),(1268,133606434857133),(1269,139104933011676),(1270,968389380350853254),(1271,73450730012249808406995078),(1272,106114617442449),(1273,1053957775351300234),(1274,11745312911),(1275,62126769430560),(1276,1121521664494239879),(1277,11611095179),(1279,66528238829631),(1280,1117012018358452376),(1281,16175153379),(1282,1974499),(1283,1080963977804906559),(1284,963870387493060671),(1285,139104933011692),(1286,7600878270131204579382),(1287,8486321992267675230262),(1288,12215124031),(1289,1139544862251368620),(1290,9335151511559252312235),(1291,67626139844640),(1292,8634004052691838460042),(1293,216198623187427345),(1294,531472589483352086),(1295,18777373889419200718953653516160606242),(1296,7969961829223346929810),(1297,1053911039865626654),(1298,1139542662825025708),(1299,1458323),(1300,788210208870621214),(1301,6494042137350181625991),(1302,788223404620783751),(1303,1139540463399272642),(1304,549505682912297022),(1305,139104932954293),(1306,1139547611097038878),(1307,35738289045536),(1308,136355683942519),(1309,4353895519991131004953),(1310,14765670557),(1311,517971138665267270),(1312,16913465473),(1313,35737819283481),(1314,9150404799260976144438),(1315,74959009283906837427200087),(1316,136349643120727),(1317,136353804386393),(1318,963883580156223566),(1319,6752183951195412414550),(1320,85772108693537),(1321,1053925882802675799),(1322,1089954680358510679),(1323,1121502421631434782),(1324,136902151077918),(1325,4722875449006535221265),(1326,4353895520541424082966),(1327,963875885588070463),(1328,1080994218401956011),(1329,134705946468527),(1330,1080977172481056822),(1331,927841582420713487),(1332,576496490122706976),(1333,544987237864570912),(1334,1134992876326101023),(1335,9298276039463032750258),(1336,100067303096374),(1337,100067302817846),(1338,9298194954321929101383),(1339,1094498966211616915),(1340,576522880616620064),(1341,963853893275631759),(1342,9298276032309361516649),(1343,76473450479685112601428056),(1344,9150675058121249792105),(1345,9150639029324163661929),(1346,1116991675178483832),(1347,869295345276149880),(1348,66528238624793),(1349,9150688575523980214422),(1350,819740354534367366),(1351,1067447680156934282),(1352,824255500577489038),(1353,11946614931),(1354,76171477310752275358351477),(1355,128654807253164),(1356,125356406571176),(1357,1135043461848514743),(1358,139104395952301),(1359,124806650757288),(1360,139104060334235),(1361,1026921332368310440),(1363,8929151952371149840465),(1364,9298249016208954138736),(1365,6457018031068129869854),(1367,1035926881885814886),(1368,3800277003555106447374),(1369,139104328958133),(1370,1139547060938662061),(1371,133605160050823),(1372,9150620988537844391975),(1373,70376932425790),(1374,1094500068206264470),(1375,133606300901577),(1376,133605092892873),(1377,355825057190371342),(1378,4353823448651587174431),(1379,765676812000223270),(1380,3800421135787424604191),(1381,35667112099758000954531871),(1382,35667112099758000954531865),(1383,4722659250934311542809),(1384,134703060787329),(1385,4722659242686095286289),(1386,532543),(1387,516143),(1388,133055269232695),(1389,1121509568456892494),(1390,124806113878154),(1391,8744693534779314937998),(1392,963817602411536399),(1393,1925259),(1394,8670992149414633193527),(1395,117659489140822),(1396,127007955173462),(1397,7896075757243361075286),(1398,7896075754493575372886),(1399,563017031550378046),(1400,1022435325195247754),(1401,545000433883422823),(1402,127007955222614),(1403,2914864812664348262431),(1404,1139547611231772903),(1405,963870386016665623),(1406,1089998668676251814),(1407,4169243409676597714961),(1408,64684283546847403920375894),(1409,9150621006130567921726),(1410,121503618818080),(1411,76473487377727443424665746),(1412,544999334170386497),(1413,136355683164247),(1414,8412539554761400475816),(1415,873790147333865606),(1416,138554707361915),(1417,8855491055973680406560),(1418,3800470679781707800623),(1419,138546787516518),(1420,47832447205407),(1421,1135007169910759478),(1422,126456051982423),(1423,8855364996965287247904),(1424,819738700904062999),(1425,8892357563211104788625),(1426,76473708765687265444692080),(1427,801674821754019854),(1428,1089999766509543502),(1429,4722875449006468112431),(1431,1090003066923475056),(1432,128658229387379),(1433,117660630130774),(1434,1090000314655211693),(1435,35737349390367),(1436,4362469407),(1437,1026921331898515610),(1438,113260100632654),(1439,1089956880120168541),(1440,544983387359035423),(1441,62870046285209169762017416),(1442,69517699032671230961770526),(1443,133056611442718),(1444,6752197464743073595422),(1445,8634098644228005576842),(1446,1135039063197180016),(1447,16308936858),(1448,9298240005716868702286),(1449,126458199982199),(1451,136354877857822),(1452,1080962878159519856),(1453,864776894657339423),(1454,7084256874667915132992),(1455,1026919682966642856),(1456,73148424621736776397291639),(1457,133053121749022),(1458,126456051982451),(1459,1089999767046414422),(1461,4464575984433388511263),(1462,1117024656970113136),(1463,8633945489401927565418),(1464,1135013220647157806),(1465,1139544862251368629),(1466,8634103146178835480744),(1467,16913399937),(1468,138548935098401),(1469,138554169581598),(1470,113259361976353),(1471,74962330076136975482208318),(1472,1080969473886650401),(1473,105563317084191),(1474,10201079841),(1475,1117024661198004336),(1476,1035927980054863896),(1477,58337312421501896340283423),(1479,10470228001),(1480,576527280341049432),(1481,8855473044873370263623),(1482,136355684073591),(1483,9150553451042148909206),(1484,8966081490758615097478),(1485,15771721821),(1486,1139511323119681704),(1487,810742502202146832),(1488,1135043455740772441),(1490,1135020366264770638),(1491,1135039057962598493),(1492,1135024764043100249),(1493,7896017206049890050167),(1494,614090802635468669987196731424),(1496,10201727009),(1497,76171477310785256680046654),(1498,1117024663345487984),(1499,133056410042480),(1500,35667112104275346087731225),(1502,132504104444049),(1503,626472924476817994559859818664),(1504,76473561128672192196346006),(1506,1080990362393010288),(1507,1094475325906215047),(1508,138554707419259),(1509,1090003066655006832),(1510,1089997567486255182),(1511,5132063721131782936247063463493782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577227,get4 s2577227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13541f786990c5d 0x6ec2fd86390b0a 0x21c62f588d9140a 0x2e3c438899d0c75) (w 0x18dc42285ff1392 0x954319863d156a 0x1df4127825704b2 0x188a3bec02f15ae)) (q (w 0xbe017877d04ae 0x1df631c83bd0e45 0x1c8a422ca530e41 0x193a438c7430a92) (w 0x136a4cec6550a92 0xcc456f49b9838a 0x1c62260c4c1097e 0x2a224fec61d00de))) (q (q (w 0x294e3198a85152a 0x2a3a0ccc1990611 0x8ec05041c18382 0x8ee0e287608143) (w 0x2c82184c54d15c9 0x103c4354761847a 0x21ae0468532881f 0x2b12544c0a71525)) (q (w 0x14fc4184a8f8a9a 0x2a4e10b827a9063 0x17d254ac28f159d 0x16841ac4aa58b5e) (w 0x23162d388c486b3 0x12ba3b5c2910ed5 0x2e2c5c144af8406 0x20ae2a0882a955b)))) (q (q (q (w 0x2b4a43cc29510f1 0xa543c54ac58252 0x25f644a897c8f17 0x1672567c5a90ab1) (w 0x102444944138826 0x224e14a82448813 0x2a3a569c3e304f9 0x16bc5954a8f852e)) (q (w 0xb5e2a482d695bf 0x103a572c2990825 0xb244954b2186aa 0x24ae4f9837f0716) (w 0x2a12595c1bb1289 0x6dc0d64b2d9756 0x2da61f088ae96ab 0x2e2e31f8a75126d))) (q (q (w 0x185a408c8110ced 0x2caa5c6c61f0ad2 0x24843ec827d04aa 0x2eae16a88609747) (w 0x143a5d7c36d0821 0x23bc53e4bbb856e 0x47c32f4a7d8ab6 0x2a8c13c4bc38d02)) (q (w 0x2f4e1ab840e97a3 0x18da157c2af0de5 0x2e72379c7210782 0x93c2f582a9036e) (w 0x2f5e10f815897ab 0x51a204c4090c39 0x424082816100fa 0x67c46e8a9104fa))))) (q (q (q (q (w 0x2f6e0e7827897b3 0x29f62ad8a7d1501 0x2eca5eec3bb0aa9 0x17f454d4a7d94fa) (w 0x2f7e1dd87289767 0x2de2278019016d 0x1d5a5bfcb1116fd 0xbc24e4be18ace)) (q (w 0x1d0c0f38614893b 0xacc160894e97c7 0x18cc1e587a68583 0x222454387d116b2) (w 0x93c0e2829b03de 0x22040a347a784aa 0x2f62444c19f0552 0x22c0e184bf057e))) (q (q (w 0x294c0cf8a911112 0x1e9c12a824f0552 0x2e54588859d093a 0x127426985fb1536) (w 0x136438c408b84ae 0x22c26b849c857f 0x12761bb83e68117 0x2dc225fc2d110c1)) (q (w 0x22e04584cd005e 0x1ae423082571139 0x1ad401786af0d7a 0x2f3a35acb95005e) (w 0x2cac13c8249134e 0x10a44908165097a 0x1e9e3ec88251746 0x93c430c2551739)))) (q (q (q (w 0x22c35a87a7122e 0x222646c81ac8d6b 0x9ec02784d10bf6 0x1ad411085eb0432) (w 0x93c5ce42198116 0x222235ac2550a66 0x17ac2fd827b009e 0x86435a84c70442)) (q (w 0x24341cb42198116 0x1ad62f085d70bee 0x237435a800917b1 0x2cac54884d90096) (w 0x24845ce8ba30942 0xa9c127825704aa 0xa9e10c808b0fb2 0xa9c154824f0c4d))) (q (q (w 0xa9e045821909a6 0x17ec4db819f10c1 0xa9c26982210bd6 0x8660458219099a) (w 0x2a12153c78f0cfd 0x1c8a35ac68f0776 0x114a3c7c7550776 0xdb41688505102e)) (q (w 0x1ab2229c3b10766 0xbc35c882714f2 0x22c26a84cf0f4e 0x27fc02145058432) (w 0x1ae60178a4b0d7a 0x115c57885070769 0x146412b86b911b2 0x9ec02781ad1346)))))) (q (q (q (q (q (w 0x133c28282210bd6 0x95e08e808b0432 0xaa4313825517a9 0x8642678257049e) (w 0x132410c84d70116 0x67c4a2408b8432 0xaf415b82c08433 0xaf6213845284af)) (q (w 0x2e843b886070c75 0x2e5453e83cb0ede 0x144c1c98b968583 0xdec256822301b6) (w 0x114e06d87e48447 0x201a256c353081d 0x27dc2f045058116 0x2e1433445078d0e))) (q (q (w 0x262c37446279706 0x87c51346b98dda 0x1b8c35c86e68f4f 0x22c0ea82930d73) (w 0x29f240bca4b0fcb 0x205e40b8a4b0f26 0x24442fd8a9314dd 0x61c46948278442)) (q (w 0x205c5d98b9910c3 0xc7418d84da902f 0x1ba41e5898a9113 0x18ac37186e70dda) (w 0x227604581d50526 0x233246cc1ab04f9 0x2c42486c21f01b6 0x2274160491195c6)))) (q (q (q (w 0x209e08488268583 0x88c40380430a0e 0x22c16086271766 0x2b543734223902e) (w 0x109c1688a3e8583 0x1b9406c83b308c2 0xa4c36f86e30dd2 0x201c16084d303aa)) (q (w 0x22c3f283b70776 0x262c3da42c18446 0x276a283c5df0bae 0x2e5447a4187830e) (w 0x3440c347e59222 0x1ae43f28506830f 0x88c0c3808b0582 0x40444483ea8a0f))) (q (q (w 0x245420e865907de 0x205e096867a8fcb 0x141c2f087570fca 0x22c35c8223030e) (w 0x141c2698b7e8a0f 0x140c46645078582 0x146c281c0d90762 0x23d437686e90dbe)) (q (w 0x293a35cc3bb076e 0x2b8c3d787e581b2 0x1ae2444cb11030e 0x1e3a35cc08b172a) (w 0x1ae455487530a06 0xb045ca82231112 0x140e28383bb076e 0x1b8c37686070dd1))))) (q (q (q (q (w 0x1d1450f88c48c0f 0x1e941ac869b0e06 0xf0c21d85530a36 0x11844bb443b878e) (w 0x2a044bb45538e3e 0x67440546b9972a 0x10d415288ab131e 0x1ae427f81530562)) (q (w 0x154c06c83b106da 0xeec1db88390876 0xaf221acb95078e 0x1d6c5ef875101b2) (w 0x134c30384350e92 0xaf65ca83b70116 0x10ea21ac4d31621 0x20f4455443b8a3e))) (q (q (w 0x4b43408b950876 0x134c5ca84170c0e 0xaf60458435057a 0x3641d886b10e95) (w 0x2aa43a9878f09a6 0x140c21a82bd0e86 0x2e541608507076e 0x56c54d42bd8446)) (q (w 0xaf45d98187104e 0x69c3f042238446 0xaf43d38686857b 0x69c14642bd8116) (w 0x141456a82bc851b 0x1f341b0834a857b 0xc6c1f683eb0756 0xf2c5c842c180f6)))) (q (q (q (w 0x2cea21ac6e30c56 0x96c21dc27d0346 0x1b840c386870212 0x1e0c0d184288a07) (w 0x87c10b822102b2 0x2d72282c27d04f6 0x19a4091864901fa 0x22c28184348a0f)) (q (w 0xb0600782c0886b 0x10d415e89f70085 0xb6c3dd82ce8087 0x9ec10f81568a07) (w 0x181e44a855384fa 0x2c02358cb310e71 0x4c2a946b981b2 0x190433685048f07))) (q (q (w 0x10c09681350446 0x4043204223886a 0x190407e85cc8a0b 0x4d409682230a0a) (w 0x278a021c4350086 0x9f402983eb07de 0x22c37387710c72 0x1cd421d825b0086)) (q (w 0x1e0c2f042238086 0x1782111c0430446 0x14160848435820e 0x19a2021c0430446) (w 0x1914021422396b6 0xdc61b885128ee3 0x276a3b8c1090ee1 0x1f94312478381b6))))))) (q (q (q (q (q (q (w 0x6a410f82808f4b 0x202e26985f88fcb 0x57c0b180e904e9 0x3a61cd82570f4a) (w 0x95e372856b0dd1 0x175a3d2c7710c0d 0x1e4c48d48278f02 0x22c15e87810dc6)) (q (w 0x209c05280ad13da 0x1e943b88043057a 0x55425285b4815b 0x56c47682b706da) (w 0x177c2b5880a857b 0x3a43d783bb057a 0x1dc43d280ad020e 0x1902021c0430116))) (q (q (w 0x2b61118135025a 0x88e36e812d0cdd 0x19da252c40307d1 0x17323b8c6e3025a) (w 0x141c07e8781825a 0x1e063c086868a0f 0x23d2283c1030a0d 0x25d45ca47a58522)) (q (w 0x1bac3aa86bd0f4a 0x19fa3d2c0430116 0x1bac2ce82938526 0x2e52405c0430116) (w 0x1e940d3880b11ae 0x67c0bc80109017 0x36c29088d3108e 0xa4c2ce8793172a)))) (q (q (q (w 0x1bac39d880b0bee 0xa4e3d280430116 0x1d3a290c3530f65 0x1d642e3856b063a) (w 0x154a3d2c00b12ea 0xa4c3d2880b8e0e 0x13443a747a58086 0xc6c45387590ad6)) (q (w 0xddc2b58758904f 0x2c144e083e90e9e 0x1e9440588270e32 0xa4e02187550526) (w 0x10c08381090bed 0x4b433f42938526 0x10c37582930f4b 0xa4e26380438116))) (q (q (w 0x202e029800b0b8d 0x9f2413c6450aa5 0x154e44a85531016 0x22c5ca88070b39) (w 0x160a405c043099a 0x264436e4839846a 0x202e4ba880a907b 0x18ea1ccc3990e51)) (q (w 0x1d02444c6370ad6 0x181a44ec7450ad6 0x2222455c3eb13a2 0x10ec47483cb04b6) (w 0x22ac40586b10c0e 0x181e4ba8043098e 0x202e37683f90c91 0x264a074c0e90f5d))))) (q (q (q (q (w 0x177c34385f915aa 0x22c0838109098e 0x22ae0218b950c0e 0x1672474c0ab14ed) (w 0x201c07483bb057a 0x22ac303808b0212 0xddc47640e98f26 0x22ac2fd88e901d2)) (q (w 0xa4c02184cd0c0e 0xa4e28380ac81d3 0x85c12d89fb12e1 0xaf62a980d9119a) (w 0x19d415e459d8dc2 0x189c3c0859d025a 0x189a15ec08b01d2 0x22c07482bd030e))) (q (q (w 0x22c056850712ea 0x3a602184cd01d2 0x4f432481330c15 0x19d409686e0827b) (w 0xaf61868ac2830f 0x275a283c0db1579 0xa9225ac1a5096a 0x14ac1b8459d9136)) (q (w 0x181e26885fa86e3 0x171a44dc88d0b05 0xf9a2e3c00b0212 0xacc1d648ab862e) (w 0xcac4874911856e 0xde4442490f8592 0x22ae45588f0910b 0x2bea48dc31b0b8d)))) (q (q (q (w 0x253e12187618ec2 0x19a1c4c38911e1 0x25c60488097037a 0x164a4bbc3e30695) (w 0x14422c9c75f1222 0x9ba463c8e7118e 0xb3a4c5c16f02d2 0x20aa4c8c7350e02)) (q (w 0x8dc05f49939352 0x150436840bf81f6 0x9401083b29383 0x1b042a586e293b7) (w 0x27b609686e493c7 0x19e220fc055083d 0x47c33449ff93da 0x1882324c6490c56))) (q (q (w 0x1544964a1f824a 0x107602a841c925b 0x1a624e0c9c10e9d 0x152c55d4a27825a) (w 0x230602a88c0947f 0x1b8a529c20f10f5 0x21e253bc6eb0a7a 0x152c3634a7983ce)) (q (w 0x152c3684a7d8e22 0x10fc4644a878e82 0x2a4e09386989193 0x1b4a511ca230cf5) (w 0x1a8a554c7430a96 0x2bc64e4826704c2 0x1d0a50fc121143d 0x152c36c4afb8a7a)))))) (q (q (q (q (q (w 0x2cc617087909603 0x1d5259dc0551759 0x34c07d4afb95f6 0xd4c33d4b5b816a) (w 0x3744ec4b5d8cde 0x16b42d886e693b3 0x2dfe2d4871896e3 0x2e6625c820109e1)) (q (w 0x19025c0c3531701 0x192450f8623025e 0xa26144871a825f 0x192632f81210dd9) (w 0x13c2151c2910545 0x67c07141998332 0x287e13e827b043a 0x6b25cec79b04f5))) (q (q (w 0x55a5d1c05700be 0x17ac4ba804f01fa 0x1b8c43c86c0975b 0x168c38d4bcf85ea) (w 0x18bc09d886e97ab 0x2f6636e87150d8e 0x1b4a5f2c1a702ad 0x20225f3c74302ea)) (q (w 0x5442ab4be983da 0x28c602a8a3082a3 0x199a5f5c1350cb1 0x5d44274bed825a) (w 0x2fbe33c87410c6e 0x24a5f8c82f1425 0x2a7c5df4bf386ce 0x25d402785ea953f)))) (q (q (q (w 0x15042a38758977f 0x1b5429d86d697eb 0x36c0ab4bf797ea 0x10825fcc24d12e6) (w 0x1543c6442180aa 0x106602a84188f1b 0xe821d2c0550749 0x15419f43a180aa)) (q (w 0xd0602a8340867f 0x25821a1c0550685 0x154477496180aa 0x259e02a896691df) (w 0x1ada4ccc0551331 0x15453546b780aa 0x23d602a88f494d7 0x2452017c055005d))) (q (q (w 0x154157491580aa 0x22e02a808a855f 0x10a074c05501d1 0x1542ee404380aa) (w 0x15602a88868bbb 0x168c3a9808d0eb5 0x64c3df48878b5a 0x1c1439c846297f7)) (q (w 0x2eee15c8bba88c7 0x1d863eb87610ccd 0x224a3ebc36d1269 0x1334436489382ea) (w 0x2ffe16a83a497fb 0x1c2c3638b190cdd 0x19dc58c86ce9803 0x2c643144c038e3e))))) (q (q (q (q (w 0x2c643364c058c46 0x3026186833e980f 0x266a570cae10c21 0x1b42074c0b84c6) (w 0x98c3ec8218981b 0x18b210cc2691816 0x1c5a607c23d09aa 0x162c5b18c0f0a42)) (q (w 0x1d32608c11d047a 0x7242728483099e 0x79413586e89827 0x305e1358bf4982b) (w 0x162c5b1812d1011 0x1d4c26b86bb182a 0x2fd411e862d0992 0x1ba260acc170dd2))) (q (q (w 0xfbc20f4c1793ee 0x8f426b862c9833 0x18b44fb8bb69837 0x305431d8125047a) (w 0x307626b886c976f 0x18b42cc8b63176e 0xf242ec4bb7847a 0x132431645d9878a)) (q (w 0x2cfc6084c1f847a 0x1dc60e4b3f8286 0x7fc1318b609823 0x2fd413487390552) (w 0x2cfc374861b047a 0x1ba460f87530eb6 0x10e259fc61b176e 0x77423489070906)))) (q (q (q (w 0x166440f81cd03c2 0x176c16c8019183a 0x17542df85e90bda 0x108419083c50792) (w 0x49c1a0833f0d32 0x2cfc2b683531822 0x16642c587030e6e 0x18b42a685410a96)) (q (w 0x305431d8c0f0e2e 0x8f45b18c1f0ea6 0x1aec0f38c128033 0x1b41ab833f1836) (w 0x162c60f87530032 0x303c38b862d0b32 0x202200cc23d16c6 0x243c2c241dd83ca))) (q (q (w 0x4de09b876a83c3 0xb3a16cc4d71729 0x79437444398656 0x6436a858b005e) (w 0x75c12e8b0c88d3 0xf22dfc17f12e6 0x1640eb80930496 0x94c12f87bf0342)) (q (w 0x1ce400c86d50b7e 0x24c02f8148807b 0x6412f86d48bb7 0x15ea2f6cb0b14aa) (w 0x524047457b81ba 0x162c0178c16903f 0x1ba409680190daa 0x6436a858b005e)))))))) (q (q (q (q (q (q (q (w 0x16641524b0b8cfa 0x162c01786e9025a 0x2c3633e80190daa 0xa9259fc0770681) (w 0x1ba25b0c5990b16 0xb6400c86d504b2 0x162c374802f10da 0x2ede2cc80190daa)) (q (w 0x177a5fac34d083d 0xd02607c0dd01b6 0x114423b4c1186a6 0x2a4403e861a88ef) (w 0x1d4c15281d903da 0x67c46e84cd0bbe 0x94c3df85990b16 0x97c31d813b04ba))) (q (q (w 0x2a465db80190daa 0xcc412587a106cd 0x16401e81d70386 0x7640f6861b00f2) (w 0x162c2668753054a 0x97c31d813b0b32 0x1efc54881a1176e 0x6436a825d04a6)) (q (w 0xf626c84d71042 0x36433e86271011 0xa6c00c86d50b16 0x6dc5fd4079976e) (w 0xf601e82d88343 0xb66001800b01c1 0x2edc548c12d0cf9 0x36412f8a3897f7)))) (q (q (q (w 0x1d4a51cc0190daa 0x208426481dd83ba 0xf435d8bb70b16 0x12840cc80929827) (w 0x112459f8489069a 0x131c3a2874d0896 0x11a430d87530992 0x7340e481d903c6)) (q (w 0x2edc2c8859900ee 0x3740cd803d0d76 0x304c6078047009a 0x6436a8bfb1472) (w 0x1362c88488808f 0x13425182c10eb5 0x1da430d81c70892 0x1d143a6875308d2))) (q (q (w 0x1c5c26a84d10996 0x304c607804f008e 0x6436a85990e72 0x2fec0cd803d0d76) (w 0x135438b40478cfa 0x2082026c42106a6 0x17b402641998992 0x6643a9858b17f6)) (q (w 0x1aea026c7251042 0x10820ccc03d161a 0x2c2c35d41c78b16 0x132c3a942c1807a) (w 0x1dc38b82c10893 0xb0633e803d0d76 0xf2415dc3c50575 0x108420f83210796))))) (q (q (q (q (w 0xaea1e2c58b067e 0x8b40ae42bb8796 0x26c403c815d81d6 0x1aec5db869b0a9e) (w 0xd441a782bb007a 0xb042cc80c1078a 0x111426a871717f6 0xe6c36a80d90c76)) (q (w 0x1cdc3818019009a 0xe1e1c380ea845b 0xaec20e822d0baa 0x1c5c1e28351069e) (w 0x1c0c39b844509aa 0x36431d839b0b16 0xb0400c86d5009a 0x18ea116cbfb0182))) (q (q (w 0x1b5402680d9070e 0x3042c5841d0032 0x57415042bb97f6 0x162c34d873700f2) (w 0x18ec01e86bb176e 0x6436a804d01b2 0x1e62cc8bfb0182 0xd441ad84490e2d)) (q (w 0xc8c15d80790baa 0x1c0c39b8421083a 0x1c5a03ccbfb0b16 0xaee1a7815d8996) (w 0x107c190833f02b9 0x2fec160858b0576 0x1aec0cc84690ea6 0x1640e1415d807a)))) (q (q (q (w 0x8a43ad87bf0972 0x5742ec85b9050a 0x76c3a9825d0542 0x6640ec846903be) (w 0x18ec1168b9500f2 0x1cdc0268c0f01b2 0x16642c5869b0e06 0x1aec5db80190daa)) (q (w 0x11e0238bfb007a 0x186c5db81e30331 0x11e01e86bb008e 0x94c39c8b2b04f9) (w 0xc92026c0190daa 0x25f418683430ac6 0x11c39c84f108e2 0x1660ec84c91042))) (q (q (w 0x164026c25d0099 0x6436a89150cb6 0x13427840598b16 0x15fa026c0190daa) (w 0xa8203cc4e90abe 0x196a0aec19d050a 0x1d6c48a8059020a 0x162c20e83ef00f2)) (q (w 0x12e412e87be80b3 0x13c4129815d0eb6 0x77c20e880500b2 0x1a6c381873703b2) (w 0x6436a85990b16 0x1aec03b834d176e 0x71c38b8351007a 0x1645b08bb680b3)))))) (q (q (q (q (q (w 0x25a02cc67d0996 0x11c402640798bb6 0x276c04382ed0096 0x97c3df88f900f2) (w 0x11c14d83b304a6 0x6436a8b9504ba 0x1aec0f1861b03b2 0x17b43928bb7007a)) (q (w 0x6602c83b70996 0x662026c25f0c75 0x2cfa00cc4c90032 0xedc02383b305a2) (w 0xf435d85ed0e4a 0x132c38b834d0cfa 0xd1a00cc01900b2 0x1d4a023c0050d3e))) (q (q (w 0xf435d80191616 0xb5a00ccbb71522 0x16b455d403d88be 0x99c13087be80b3) (w 0x21e05c811080f3 0x2e607d87650131 0x186c32d89c900f1 0x2a44374812b0246)) (q (w 0x49c33e415d8cfa 0x275a0aec15d0c76 0x1ec5a141998662 0x76e5408906838f) (w 0x20c2114c49b0501 0x2622116c58910d2 0x134c43642bb8b12 0xc8614888f48583)))) (q (q (q (w 0x1e8a191c2bd07cd 0x1dc561432582ea 0x1394250858686b7 0x16240f2838d06a6) (w 0x1d3435389d6870f 0x128414c830d08fe 0xcfc272801915ca 0xd4c2d78420878b)) (q (w 0x112656b8afe8793 0x112e2d488870eb1 0x1b9a234c73917a1 0x1a5446644e997a6) (w 0x158e2fe88ec8a9f 0x135c26684e90dc5 0x2b5c4ea87bc89d3 0xf6c31580c50dc6))) (q (q (w 0x2eac30545b98cd2 0x1ef40eb86e703e2 0x974341898d099a 0x16e41e086eb04a6) (w 0x170c4038ad70cd2 0x16e637183db0c56 0x24aa2edc3c10745 0x28622f6c21f04ee)) (q (w 0x424413465b820e 0x1a5600185c30db6 0x1a6e08387e50cb5 0x55449781d1100d) (w 0x201c36d824d02fe 0x13a440341d18b86 0x20403e86dd0c16 0x91c40385b900d2))))) (q (q (q (q (w 0x170c10f86db02b2 0x20640381d109ae 0x25ec4d1851b0dd9 0x2a2c13a8461136a) (w 0x1b9c04086df0dd6 0x135c37184d3099a 0x1ba440383db042e 0x13a62e181d10442)) (q (w 0x7c430584bf007d 0x9742df86e7000e 0x19a427484cd0f7a 0x87c36d815915ae) (w 0x170c0e88217048e 0x20436f86e1100e 0x13343c686e6807f 0xedc1ed862b100e))) (q (q (w 0xfc4ed807d0c16 0x87c0ac80810dbe 0x170c40386db03a2 0x16e201fc8070d2a) (w 0x92c1ed839b14f6 0x201c26b85c3007e 0x37414686868103 0xfc124824b0f06)) (q (w 0x2020e8c8070b86 0x74436f82d90d36 0x170c1ed803f09b2 0xef4205403f900e) (w 0x74651a867e8103 0x1a0a123c01f0125 0x1594568828d8b62 0x13a62658b70897f)))) (q (q (q (w 0x5bc0b4816d0519 0x16e62d886da8a37 0x1b8a2dfc58111b5 0x9944a245c38b62) (w 0x16c4372469584da 0x1a7e4d6899a8d37 0x1b72353c5b10dd1 0x171a36dc4e90b62)) (q (w 0x15f44d545c780a6 0x97414647038a4a 0x171e2e389a2851b 0x171c4d6828d1335) (w 0x2dc426387030972 0xa3646d84e90ff6 0x1c0c14687d70a1d 0xedc27488db0b16))) (q (q (w 0xb5450284c70ff6 0x2dc426485c31666 0x15842df428d8db6 0xb141e8828d0ff6) (w 0x28ba146c7fb0586 0x2dc425b85b90a36 0x236c29782cf11b6 0xa342dc851b0ff6)) (q (w 0xb3c1c883888b8f 0xa342e385bf096e 0x16e428d84e911b6 0x17ea146cb71098e) (w 0x24942b2438988aa 0x157c18543919276 0x12dc25588f08b7f 0x1c0e211827a8b8f))))))) (q (q (q (q (q (q (w 0x13c22d8c5b10c15 0x81c25f422f845e 0xb3c238822f0406 0x16e428d83ff07f6) (w 0x236c1468b710ff6 0x11c4105822e897f 0x146c1ff83fb059e 0xa345b887fb0b72)) (q (w 0x1992105c4bf11b6 0x82c0db85730a32 0x162426485c3084e 0x131c34d86a70b16) (w 0xb3c238822f0fee 0x16e428d83ff07f6 0x236c1468b710ff6 0x2cca105cb71099a))) (q (q (w 0x170c2138c0d0be6 0x162426384c90d36 0x1fdc35387b10b16 0x159428c82f711b6) (w 0x11c41a683650b62 0x82c14687fb16e2 0xfec28d85b9059e 0xd0a105c8db07fe)) (q (w 0xa3606683a5134a 0x170c21384c70d35 0x162c2c484ff0992 0x160c46d42f796e2) (w 0x171c1b682f68687 0x146429286a70b0a 0x1fec5b884e90686 0x82e36d88db0416)))) (q (q (q (w 0xfa17bc5491575 0x1dec436434395aa 0x94c2b9897e884f 0x4dc30744bf84ba) (w 0xd8c2af822e89d3 0x1c3c09b860f0406 0x133435684b90b0a 0x94c4bf84bf0a5e)) (q (w 0x82c36e86f104ba 0x97c31741378996 0x2aea09bc4cb026e 0x29f436e86c7051e) (w 0x82c26584c9026e 0x231c2b98ada897f 0x2ca426581370a4a 0x132c25f84c70bf6))) (q (q (w 0x27dc35641378992 0x160c1f08223143e 0x1fdc292850f032e 0x1c3c36e85fb1652) (w 0x1e7a0cbc1370e2a 0x66c0d486ad1352 0x974519899b0b2a 0x4dc38a86dd12fe)) (q (w 0x12fe0cb82f31466 0x69445f8ad3093d 0x25fa25fc197097e 0x15f43e68475135a) (w 0x11d6259870f0de2 0x252c211825d12fd 0x9e44b484750b06 0x49453444758966))))) (q (q (q (q (w 0x12fc179847489ff 0x65c25f848f032e 0x7942708a0a832f 0x117c21886dd0416) (w 0x11d42fe86ac88eb 0x1c540cb84310fee 0x14944934197826e 0x1c3c3788b290fee)) (q (w 0x65e0cb84cf08eb 0x12fe10583431575 0x211a270c12d0ce1 0x47c327851b820a) (w 0x47e13086310ce2 0x47c34782050551 0x1b7a08fc11d11fe 0x19c208fc11f09c2))) (q (q (w 0x47e08f86110256 0x1072270c3ef12c1 0x27dc36f45b187de 0x128c50587288b73) (w 0x47c15244a38942 0x1c8c25189288b87 0x1c2c3cb858b0992 0x2d4c3648ad909aa)) (q (w 0x1b7a2f9cb5315d2 0x132439181e504d2 0x1e5c2f9859910da 0x19965a984d716a6) (w 0x1ca234dc4d716a5 0x1a641f783f913d6 0x272432784d50e16 0x7940f386df0c22)))) (q (q (q (w 0x2b643cb8b53023e 0x1a6c43685f30d92 0x2d4c3478af50b32 0x5ac54b45998cca) (w 0x16644a38309043a 0x1b243cb8ad90d36 0x1ca42b484888613 0x137413c8a130336)) (q (w 0x109410e852902d6 0x251c21687210946 0x128e2b48aba8913 0x284a294c569133d) (w 0x15a42ccc7290a4a 0x137426783210e42 0x128c2cc45f382ca 0x17cc43684d30e42))) (q (q (w 0x297c36f816509ba 0x166613483090416 0xc242f9c56915dd 0x1d8412046659412) (w 0x83c34dc3090d92 0x14943d4827904d6 0x1a3c39086650e52 0x133c50484890b32)) (q (w 0x1b7c0f285c28913 0x282435784890416 0xc2455d448989ae 0x122439385a70b33) (w 0x1ca402487210ad2 0x199626b8a088b87 0x9ec027882f0359 0x18c443d820f04f2)))))) (q (q (q (q (q (w 0x1a9e33883090d92 0x2aec3b484850c85 0x1122242c1e700ee 0x79c55d84e50902) (w 0x51424286108903 0x19c426a870b0d4e 0x1c8439385a70612 0x199424484d70d5e)) (q (w 0x19c41ae8480890b 0x23fc3e586110d5e 0x106c0c982390d1e 0x169c18484850552) (w 0x199439084890e4e 0x1aba242c4dd0b86 0x1b7c08f84d713ee 0x2aea242c4cf090a))) (q (q (w 0xe6455d448996ce 0x199608f89f68b87 0xfec16482c51291 0x1b6e08f8b048d5b) (w 0x1aba39bc0af044d 0x51447f46658cca 0x265434f477b8faa 0x184457088d48f07)) (q (w 0x253c2b6877b0f1b 0x1b24242871f02ea 0x1b7c3578a090612 0x13dc41d47a38cca) (w 0x1c9c2d3887b1576 0x1c9450483090d92 0x1623d8c6310f46 0x25140d2805996ce)))) (q (q (q (w 0x1c743d8826904c6 0x1e8c34f8a090612 0x1f523d8c6650dbe 0x1ec413582610f06) (w 0x199436f856d0f46 0x6fc505869e8ccb 0x199433847a3836e 0x168450485988ccb)) (q (w 0x2baa3d8c6650e52 0x5143c647bd84c2 0x76457088788f1b 0x1abc3c682a911fe) (w 0x1c7c242869e8f1b 0x1ef450486c90f1a 0x1ec42b487208f1b 0x1994394878d034a))) (q (q (w 0xe64577478d8f7a 0x1e340ba871f090a 0x1abc50483090d92 0x170a1ccc6650e52) (w 0x1b240ba871f090a 0x16843578a090612 0xe644a786650e52 0x16e450483090d92)) (q (w 0x5421ccc11f0d5e 0x118415281eb03d2 0x83c04e87f30e4e 0x8fc1218725023e) (w 0x17ec25187291576 0xc2436484d30e42 0x1c7c36f8a5f0416 0x2761cc8725090a))))) (q (q (q (q (w 0x54628c8b090e4d 0x12220f4c4d30731 0x297c04e84f309a6 0x27618483990416) (w 0x1686390856b0b31 0x16e636482970ce1 0x21222d0c5ad0b42 0x170e15487cb101e)) (q (w 0x51c3ea819f158d 0x17cc04487290b86 0x226085872109ba 0x1b244f88145129d) (w 0x2742dc83990612 0x9a434487268b87 0x19940828a1e8ccb 0x2243278aed0c62))) (q (q (w 0x1c7436485c30c22 0x1c94242871f0612 0x2742d085b90732 0x2762f987288113) (w 0x2261cc84d30111 0xc245b385ad0825 0x104e364829703d2 0x1b6c13589a707cd)) (q (w 0x111c4ef87290d36 0xc3420984850e3e 0x1c2c1ab895512ae 0x1ebc03e84d90c22) (w 0x2241cc820f0156 0xa5c02581e90e42 0x9e2025c6710d92 0x12e1cc804b03a6)))) (q (q (q (w 0x284c393851915e5 0x1c7c26e83090fe6 0x67c0f484850bf6 0xc2404e839904f2) (w 0x19c414b81e90e42 0x222c0eb409d8d92 0x27413b80ab043a 0x5cc1cc871d0dea)) (q (w 0xa5c02c804b0112 0x7a418486c90ce2 0x1ef443d86308097 0x9ec10783090d92) (w 0xe64025827d033e 0x9a44a2404b8ce2 0x67c50982350852 0x2260b5852280b3))) (q (q (w 0x12c52f820b0b31 0x27ac0a88582813b 0x1c7c26c870b0db6 0x15a45b38729090a) (w 0x12c36f8399013a 0x7a4390404b88f6 0x23ec2c0404b8096 0x5462e08920813b)) (q (w 0x2b9a0c7c18f08cd 0x131c24441e98096 0x282402587230612 0x12ac34e439983d2) (w 0x104e2e089ad108e 0x1ca404685a90e4d 0x82c02587230b46 0x23435343998732))))))))) (q (q (q (q (q (q (q (q (w 0x12c39184c704ce 0x12c391868f099a 0x132c460870a88cf 0x5141f786110b52) (w 0x12e43ff882f0b0a 0x1c8c0468727023e 0xf8428944858096 0x14b4244c27b0b06)) (q (w 0xe642428467043a 0x1b244488a9688cf 0x1c7c0ba8a5f0612 0x7a435784c9098e) (w 0x119c02587230d92 0x9ec1f0851683d3 0x1c7c0ba8891090b 0x161435784c9140a))) (q (q (w 0x1b240f484b9099a 0xe6402587230612 0x128a0f4c46714be 0x131c26687211412) (w 0x7a439485a30612 0x2a5a025c04b0e46 0x8740b581e9898e 0xde41bb82268613)) (q (w 0xaa40c98b5e8733 0x128e2d1891488cf 0x23436c44ab8db2 0x25a408485e08a47) (w 0x16660bf8701104e 0x209c2cc81a70869 0x2aea21ac17f0e02 0x96404545999796)))) (q (q (q (w 0x16e62c783430b43 0x9642e1c8230115 0x15ac26b85988be7 0x16e446987530e96) (w 0x134c21a85f30416 0x94412d8b58886b 0x17ce55984288b33 0x1c8a318c255097d)) (q (w 0x145c1e6836d1306 0x2bec318856b0ea6 0x1d2c3aa84d70bfa 0x10d4124867b09a6) (w 0x18c62cc8b590c72 0x158a327c1a71359 0x15ac3a98563975e 0x19ec1a183c1097e))) (q (q (w 0x26b45fc8723176a 0x82c269874b0c9e 0x1c043aa8631049e 0x18e421a82490496) (w 0x9745ac424b8b32 0x9e2125c24b04a6 0x9241258599833e 0x3742f0424b886a)) (q (w 0x484372443581b6 0xa9433446318cae 0x18b2327c3430416 0x123c4d1462d86ee) (w 0x1a6e0358a788ccb 0xe9234ec3bb0839 0xa5c0ea46a7819a 0x1b262c484e48d5f))))) (q (q (q (q (w 0x254049803b0291 0xee20187cd00ce 0x27ca188c3270621 0x1b6e00581070dee) (w 0x266c27181811225 0x255c0cd848305a2 0x1d342ef89550392 0x1aec0f380770866)) (q (w 0x9f40cd87688907 0x2a9c0f384830212 0x120e38b86bb0c36 0x18ec2c283ef1525) (w 0x119c54b81450376 0x112c017899b044e 0x19f456b86db0906 0x133c26a87170112))) (q (q (w 0x1d4c39c84d70d76 0xeec2054483811a 0x1c7e201857889c7 0x2cc209fc13f06d5) (w 0xbc211436b8586 0x1dc1e247278b02 0x35435c43c58b12 0x1ce62ca8b268d73)) (q (w 0x1ce2088c0fd0221 0x162453f473983ca 0x1654427478d8b22 0x16243b547b18b22) (w 0x1ef62c482a48ed7 0xfb23ebc3b70815 0x19ea3f2c3eb10ae 0x29545dc47fb8b5a)))) (q (q (q (w 0x1d1433e863b0e4a 0x2e2c39447259042 0x201619d86811752 0xfb20eec1dd0cf9) (w 0x79445448078936 0x18fc2b3863a901f 0x20ee2a28018904f 0x6e40d648499576)) (q (w 0xc9c0cc484f8126 0x2aec148803e8333 0x79437648578416 0x242c38a48698eae) (w 0x221e03b867690f3 0x222e08e808f1105 0x224613e81010159 0x38a2fac1250be9))) (q (q (w 0xd02463c21704ba 0x2345ea439d873a 0x168c34048d596fe 0x23d626486d291b7) (w 0x1a9247cc4f31235 0xa6414b85b914e6 0x241e55d85b983aa 0x1682485ca410115)) (q (w 0x21b2489c24b0b5a 0x244e2dc8913005e 0x244e48982591045 0x96404584cb16fd) (w 0x12142c249139226 0x249e11084b91237 0x2d7c278836309d1 0x21b410585eb0376)))))) (q (q (q (q (q (w 0x1b7438786f10b72 0x14442af88f31226 0x249c537825f0c5e 0x8840b28309140a) (w 0x133454b84cb099a 0x234a274c221098e 0x1082495c02b0052 0x8c5e3492f8776)) (q (w 0x253e45486e49277 0x55c0ad82b711d9 0x255e2f58a8912ab 0x23a42fe845910c1) (w 0x14544824d12ea 0x12642f549618442 0x88412684590bf6 0x25a61de86b68933))) (q (q (w 0x182c2ff861f0c02 0x25ec035864e92f7 0x72411d812f15c2 0x2a6c3c4825f0476) (w 0x4141f285850696 0x23b415b88f307c2 0x24ac11085110886 0xddc2f5819b1276)) (q (w 0x17ac4f48b2b09b6 0x6444ba8181000e 0x8e422188ed049a 0x2c3c43682210a22) (w 0x258427489130b72 0x23b415b824d12ea 0x2cf224cc2210932 0x25d424c817f09b2)))) (q (q (q (w 0x1b9a24cc221049a 0x253e1058809129e 0x190431189690ce1 0x1906097894f0cd2) (w 0x190437688090d01 0xd2c1a687890476 0x24ac49d80dd07ca 0xadc11088f30416)) (q (w 0x190609785fb11da 0x19a431584110dbd 0x2ecc11687189013 0x15244a2825d1576) (w 0x18bc38584850472 0x17f44f287110e1e 0x16e426b819f09b2 0x17ac11089130416))) (q (q (w 0x255c06e80d50012 0x246a116c499177e 0x2a5c56e8a6f091e 0x8840b3816504ba) (w 0x1402479c5eb177e 0x140645d827515ba 0x246e54b84d112fd 0x35426a81050c81)) (q (w 0x19bc2fa862e8c83 0x282c32087150dba 0x246c0b689e90376 0x21b4479850104a6) (w 0x17ac4ab80d5045a 0x13a424c8975177e 0x244c10585b90442 0x82c424870a845b))))) (q (q (q (q (w 0x69459485b91226 0x29407044e984f2 0xfbc47245f5919a 0x2c444448b670b0a) (w 0x84320c88b1576 0x1354410820b0036 0x23ce12b8aba9117 0x1354410820b0c81)) (q (w 0x222c126854f003a 0x13a426a825f0bea 0x6940db81bb0372 0x8b4489827b04f2) (w 0x82c48344e98b72 0x27dc597454f9042 0x153c5a38889024a 0x135426884cb0a9f))) (q (q (w 0x82c2dc825f11e6 0x135441084d11226 0x10ec52745f5845a 0xb3c4ee89d904ba) (w 0xffc2d946418736 0x87c12486408b67 0x13240748b248c83 0x268c530800309ba)) (q (w 0x9f42c485351242 0x16cc166827b042e 0x21b2445c9751622 0x17b419d84d90bea) (w 0x222c32085530006 0x1ac444a82cd0b66 0x9f44ba827b1622 0x97c2a742cd8b2a)))) (q (q (q (w 0x165459484d910da 0x2404026454f8536 0x153c12b404d85aa 0x2d1c2c8804d1226) (w 0x95a026c89d16ce 0x135c241886d03ba 0x5742ca8589009a 0x776265804d9622)) (q (w 0x153e12f87251652 0x26aa026c4cd0099 0x2d9c52a84d509c2 0x153c12f88890276) (w 0x134436802f04ae 0x2ee2026c5890b2a 0x1654121413b8b22 0x23ec5ba44e18b22))) (q (q (w 0x106c0ff8b55040a 0x138436a441b8412 0x154e1ff85ce8a9f 0x160c28c83bb0ef1) (w 0x244c12b8b110ea6 0xe6c0ee87590676 0x26aa0eec4d5113a 0x16ce48e88f1071a)) (q (w 0x89a2f6c3b7142d 0xfa437b827b1072 0x19060b5899a8beb 0x160c54b82351335) (w 0xeec15d47258c82 0x16245fa42bb8b22 0xf542a9477982ba 0x1ac4594813707ae))))))) (q (q (q (q (q (q (w 0x285a09bcb11011a 0x222e1f785538776 0x225658882cd0be9 0x66c320826d0f7d) (w 0x5d43d881cd0c76 0x1612479c5950daa 0x2772480c9d908c6 0x177c4798901123a)) (q (w 0x1ac44a588950212 0x1b6c264889d0e0a 0x132c5948b4700ee 0x2c442ca84cd10da) (w 0x23ce08485de912b 0x132c36d82cd13b2 0x266c0d084f09203 0x14c42be89010ef2))) (q (q (w 0x1f344ee84710aca 0x1ac444a83ef07fe 0xc8a0d0cb110e0a 0x1c143e68463160e) (w 0x13456586d488c7 0x164423182c3058a 0x1dc36d8b110d62 0x1654266886d168e)) (q (w 0x2ca40d08b6705aa 0x686264889d0996 0xb0c162888b1355 0x6843ac84cb02ba) (w 0x16cc2c1446396ce 0x1c1435884630f9a 0x23c2231c4cb1622 0x1de63e6891d107e)))) (q (q (q (w 0x20c04cc1490131 0x22040ca8067005a 0x59412d817d035a 0x6b423440838006) (w 0x132c04184f10972 0xfbc2f640838006 0xc1404184eb0b0a 0x37417089d90f42)) (q (w 0x1de416184cd02ba 0x1ac438284cb08c6 0x16240d0808b1622 0x1d64264858901d2) (w 0x212c13e40838342 0x68603b85950212 0xb843c887b11111 0x1b540ba81a10bbe))) (q (q (w 0x118c3bc82c30106 0x227459486db168e 0x133443684c90996 0x1c143588b110b2a) (w 0x686598804a8107 0xb0c06180cd0c76 0xb0c0d04463847a 0x1a6426a84748343)) (q (w 0x222c50b8759076e 0x20c3a98b1107de 0x11a426a89aa88d3 0xb14161815d0736) (w 0x1d644518bf088d3 0x68422e845f08de 0x2c4421985910b12 0xb8c11e80830d62))))) (q (q (q (q (w 0x5d444e8469113a 0x1ac423184e102e6 0x1efc261809c8343 0x542171ca2d0c82) (w 0x19c40f44638432 0x11a60e7819f0586 0xb8c53084630e3e 0xc7c036861b006a)) (q (w 0x20c58884d91652 0x21b411e82c30006 0x1b603485950342 0x1f401a810508d1) (w 0x83c30d827b04f2 0x162412b887b17d2 0xc04187530b22 0x86454042e39112))) (q (q (w 0x190c1a9847f09be 0x1b426c8b2905c6 0x1ac458885891662 0x57404187530e9a) (w 0x684436823d0586 0x130a036c4450b2a 0x12a171ca610c82 0x2272036c23d00da)) (q (w 0x684436806d09ae 0xfbc290406d8b2a 0x162426c89331652 0x57404187530e0a) (w 0x16540d0886d0586 0x14036839b06fe 0x574445406d858a 0xb0c026875916ce)))) (q (q (q (w 0x68603686d5058a 0x111604189f70ea5 0x1114234c4d910d9 0x22c12b81a11356) (w 0x5742ca8589009a 0x1b436a82c50586 0x135c344889c809b 0x21b20d0c0830ea6)) (q (w 0x22c12b81a113ee 0x276444489dd0eb2 0x1b436a804d1662 0x1c1435885950b12) (w 0xb0c0ae80830ea6 0xb8c2c2404d8cfa 0x1ac402687cd0106 0x28ba036c7051622))) (q (q (w 0x1c1458886b1009a 0x1343e6806d121e 0x6863828b110d62 0x186c3c482e71185) (w 0x1a403b806b1652 0x111616487050d62 0x1c9223ac5851621 0x1b423a84bd035a)) (q (w 0x1ac402687cd0006 0x186a036cb110e0a 0x1438140338066 0x1f341f5832b0afe) (w 0x1c1458886b1009a 0x160c54088a28657 0x16244a5875909ae 0x1f3404187530b22)))))) (q (q (q (q (q (w 0x1c1458886b1009a 0x7b4019447580da 0xcc459583530d92 0x74c0e784a10382) (w 0x11d4001899b0b0a 0x1f3404187531652 0x1c1458886b1009a 0x95c195810500da)) (q (w 0x128410c81da8067 0x2ca401984d70b0a 0x1f34041875309b2 0x1c1458886b1009a) (w 0xdbc499403380da 0x6840368033059e 0x2c44358804d0f9a 0x37421740338e0a))) (q (q (w 0x1b40ee8b6680db 0x1f3429a858280db 0x25cc10b87050592 0x9744f087be8343) (w 0x1f344b982170342 0x1c1458886b1009a 0x1343e681e10066 0x6863828b110d62)) (q (w 0xb3c478836f1135 0x1ac402687cd000a 0x68426c87051622 0xcc2c4802e8343) (w 0xbe2ca81a110da 0x26f40c082e908f1 0x1dc39c41db89b6 0x10cc0ed81e083bb)))) (q (q (q (w 0x1ac402687cd0106 0x68401987051622 0x160c2b089a683b7 0x15ec5a384450e72) (w 0x173c3dd831310e6 0x1f34041875303b6 0x1c1458886b1009a 0x16540d0886d0066)) (q (w 0x23c2017c02f04ae 0x21b43a98b29070e 0x95c16785950342 0x1f3401789490116) (w 0x20c3588705009a 0x1b42c480331622 0x1f34019802f059e 0x1c143588b11009a))) (q (q (w 0x1e9c2ef402f8106 0x13608482cc8067 0x1d4c0f28b39168d 0x41c479406d8106) (w 0x5d4063854e8343 0xec444e888916ce 0x1e0c2b0848304d6 0x1bdc10d86d50f52)) (q (w 0x177c01981ad068a 0x9ec13e81c50e0a 0x684588806d0dd2 0x15f43934033805e) (w 0x14c0d183eb1426 0x9f413d80330016 0x2c442c4806d0dd2 0xce01781a10106))))) (q (q (q (q (w 0x21b401781a10c89 0x9ea029c5950066 0x14c2ef83e9015e 0x2ca2017c02f0342) (w 0x20c3a984d90d32 0x1654019886d02ba 0x9ea017c02f07de 0x1a62019c27d00b2)) (q (w 0x16243a58353111e 0x14e017856b1622 0x160c25b852f1355 0xcec1cd8b110b0a) (w 0x185c103822e80b3 0x10741a68355076e 0x16423983ef0fea 0xbc2b58b110b12))) (q (q (w 0xbc2b5884d00a6 0x15cc1f78b1280a7 0x80c30b40598b06 0xd341aa847109e2) (w 0x15f434c87f50e96 0x1b637e83ef0f9a 0x128425c89290e95 0x162402c806d0b0a)) (q (w 0xbc2b586b11622 0x2394132863680b3 0x164029894b07de 0x14e017856b1622) (w 0x16242c183ef0d39 0x16cc3a540599622 0x108420e835307de 0xe6c58885890776)))) (q (q (q (w 0xbc2b5874f0676 0x15ac3a780590107 0x2272029c053005e 0xb54146415d8276) (w 0x289458841a18b22 0x13d441841db82d6 0x162444486f30822 0xbc2b585910b2a)) (q (w 0x76a0f0cb67168e 0x76e0b58a97099a 0x96c595825f1241 0x6040ae420784f2) (w 0x9345b384e9108a 0x24841ff83e1115e 0x2134595819f0b0a 0x42408385f904f2))) (q (q (w 0x81c444827b168e 0x2c44358802f0ad6 0x2fe40f0874e82bb 0x5940be825d152e) (w 0x17e413c86fd02ba 0x81c13d8109020e 0x1ac4017856b03b6 0x434150415d9622)) (q (w 0x2114472817d81d6 0x57406080dd16ce 0x195c0ed82071112 0x41c08281090bf2) (w 0x2c442ca858904f6 0x576017856b0d62 0x24c45e041db8492 0xb340f089a71516)))))))) (q (q (q (q (q (q (w 0x1ac4588874f1242 0x57410b802f0ad6 0xffc5b441e183b6 0xb3c4ee89d8840f) (w 0x1ab410389e1045f 0x16542c4817c851b 0x3140bec84511ca 0x974426828d16ce)) (q (w 0xb340828b470cae 0x2c4444481db03c2 0xbc2b586fd0d62 0x162062c15d042e) (w 0x16243a785590a32 0x97c017856b0b22 0x1d3a02ccb67018a 0x15ac02c83bb04be))) (q (q (w 0x1665b380c5005e 0x160c426828d1515 0xb3402c820704b6 0x1ac458880c501aa) (w 0x85c017856b0dfa 0x1342fc405982ba 0x15ac0ae821f00b2 0x16242d0404d805e)) (q (w 0x1344f68b4680b3 0xbc2b5805904ae 0x4dc0be8888809b 0x23c43a7833b05c6) (w 0x223448782bb019a 0x13436886fd16ce 0x41432b8121020e 0x2c442c18585168e)))) (q (q (q (w 0x21b202cc02f0ad6 0x165459884cd17de 0x132402686d10b22 0x15ac37e836f059e) (w 0x132c2e386b1005e 0x161408381090bf2 0x164017856b1622 0x2c442c2804d05c6)) (q (w 0x24c018814880b3 0x162452d4095812a 0x1f40e78094818b 0x2ca41a980c50c2e) (w 0x1d2c13c8a9709b2 0x16425e8331096e 0x160c25081c10846 0xa6c0268b110b0a))) (q (q (w 0x41408381090bf2 0xb8a02cc02f0ad6 0x1641ff804d09ba 0xb8418540c59622) (w 0x14c20e804b076e 0xd42c481d909de 0x117c16b8b66826f 0x10741db830b075e)) (q (w 0x94010889d10da 0x4dc01d84c900fa 0x15cc1b184cb1652 0x162401a80c50e96) (w 0xa6c02686d10b2a 0x48408381090bf2 0xfbc5a381050cae 0x1bf435887cd07fe))))) (q (q (q (q (w 0xbc2b583e107f6 0x31602c8b110afa 0x132c3a581ed10a5 0x31430b88c10e26) (w 0x195c09085890942 0x1641f78b47020a 0x25da062c02f0ad6 0x4de16e807f0f12)) (q (w 0x211401b85bf02a1 0x5761db8581075e 0x1d2c23885570e9d 0x25dc22f8b2906a6) (w 0x57400d80210616 0x3142c085190b22 0x10741db87b3069a 0x17e437e87cd07c2))) (q (q (w 0x48435881070212 0xfbc5a381050cae 0xbc2b58b1100b2 0xec0a5415d8b12) (w 0x20c07d81d900da 0x2d9c4228b2900a6 0xb8416e801f004a 0x10741db815d0052)) (q (w 0x160405087b3069a 0xfbc1ff87cd018a 0x195c2fc812100b2 0x41c0828109168e) (w 0x1bf43588b110b12 0x9614d802f0ad6 0x100c32b81350f79 0x1654017856b1622)))) (q (q (q (w 0x794265874a8077 0x21b4017856b0076 0xee36d84d90b2a 0x89a029c02504f5) (w 0xec02980598462 0x2c4401285f5009a 0x1cdc1f44025809a 0x1334214403b84f6)) (q (w 0xec08481ad04d2 0x16144cd81bb1656 0x1ac458885830472 0x15ac01286e5009a) (w 0x15f4332403b805e 0x118c588803b0212 0x943728279152e 0xbc2b58b11009a))) (q (q (w 0x211c0b5823100a7 0x227442f886c80db 0xc7c26584d50066 0x83c113800b130a) (w 0x1b442c8859504f6 0x134588803b07fe 0x94372806d0d62 0x1c4a019c02f0ad6)) (q (w 0x9ac1a98147026e 0x6ec3d9874b02a2 0x2d1c2fc805310d6 0xcc083810904ee) (w 0x1b44cd8467023a 0xfbc3e683fb0806 0x13401286e50076 0x1bf43588b110b12)))))) (q (q (q (q (q (w 0x1402012c02f0ad6 0x59c127825304a2 0xbe01285eb177e 0x1c8437985630cf1) (w 0x96c5fc874f0c6e 0x67c426817904ba 0x1bf42c885950b12 0x942f58bbf005e)) (q (w 0x4142d286568067 0x9d40928a0b0ea2 0x18dc01285950dca 0x255c33c80d50b42) (w 0x945df89750b12 0x165457b89128077 0x132c389404d8336 0x1e7c0e6874b00ee))) (q (q (w 0x66c02686e50b2a 0x6ec01d88d302e6 0x21b454b81650bd6 0x9401785950066) (w 0x2efc4ab402f8cf2 0xee2f580248067 0x6b4351825d1765 0x207c30f404d8006)) (q (w 0x6e40cf886d158a 0x1bb415281d9009a 0x9449d85950b12 0x13631f8bc316f6) (w 0x1340b382530a01 0x15a42c481050b42 0x94001803b005e 0x6b2026c01b01aa)))) (q (q (q (w 0xc0b589b70bfa 0x16244044053804a 0x17fa036c5910b2a 0x162430186110822) (w 0x1b43b985910b2a 0x130c19880951496 0x92c2c2812f0382 0x22c1b683e1020a)) (q (w 0x73c2fe88ed099a 0xc2ca8589035a 0x13406a80251276 0x22ea036c03b01ba) (w 0x3542c4806d0b42 0x20e2208b2a80db 0x14c036825d1416 0x25d401d8025009a))) (q (q (w 0xddc070403b804a 0xec019404d86fa 0x201424c4033804a 0x17ec3ce83cd04be) (w 0x42408381550302 0xbc2b485910e12 0x94019897511a6 0xee4fb867a805f)) (q (w 0x1612029c3bb159d 0xf8422185eb1656 0x2d2c476851108fa 0x6444ba8109020e) (w 0xbc012803311a6 0xddc22d85fa805f 0xedc44b4033879a 0x106c154406d8a26))))) (q (q (q (q (w 0x42443280ad13e2 0x257c3ec811d04f6 0x2a5c4f88a508143 0x119c0db810504c2) (w 0x474154827b04f2 0x7d42b4884c818b 0x5bc54b81c50fa2 0xaa413c80c5036e)) (q (w 0x1ed2062c0a1023a 0x1bb2097c5f90ad2 0x27b42b48137825a 0x576225820a82a3) (w 0x143a0bcc0d51691 0x1334184417d8a4a 0x70646a820a8303 0xa8a0e7c0051219))) (q (q (w 0xa542e941db8b5e 0x3a62d480e883c3 0x196a103c8031155 0xa443cf421f8016) (w 0x4a6094876a849f 0x249212bc54d0d4d 0x1f6451742759222 0xa4614c81c8851b)) (q (w 0x140a151c2990399 0xa5c12142cd8566 0xa6614c8768852f 0x63a184c53f1461) (w 0x5ac209418f886e 0xcae2d3855a863f 0x2aea1bec5a91229 0x154407443878b56)))) (q (q (w 0xb1e163836a81d3 0x18c2023c0db008d 0x9ec08286490ad2 0x28605080c516f6) (w 0x128a062c3d5156d 0x794234436b876e 0x1d4441686568823 0x2842ca85890dca)) (q (w 0x136435f4413820a 0xe9453a84cb10d2 0x16442fd851706da 0x15a436c80cd004a) (w 0x20dc02f0826 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,16241320050),(18,16242262139),(23,128655142830203),(25,8966171580345093513366),(29,1080899647851200542),(30,8596646656944328073263),(31,12885426239),(32,90068884550283068271067174),(33,9150666050926625734784),(34,16174817343),(35,8486470661088258408595),(36,16912924735),(37,14362787926),(38,1094490718129545350),(41,66528373276759),(42,62128312803345),(44,133053122240658),(45,7933036814230610911367),(46,6383294111765882896523),(50,106114416058422),(54,73450250374370499182403702),(60,1089977224239718514),(64,508954591950536729),(65,130304208887976),(66,117659959230615),(67,6678442016945235763340),(68,1139547611030438069),(69,136352395354240),(70,139104932995265),(74,515041091276016251770177159303),(76,515041091276016255618669183112),(78,139104060088490),(80,128654806835233),(86,12886179873),(88,64383048328715367900954771),(91,160630559239963965466895492805472524238919),(92,310374242490502703344517289643383903584392),(94,100067303014454),(95,534854175943384603354314457224),(98,1121529912307687559),(113,1026919683100868776),(114,47834259185689),(116,126456119214201),(124,8523422700980447428758),(135,121508115734677),(136,720662261975376012),(140,9150404784419448447030),(143,14362001441),(148,553978491448844305),(151,9298212935736029659259),(155,1135012667535400991),(157,37178269378793632556113945),(158,105563586428961),(159,65289410557456870878118033),(168,9298212961023789637663),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,16241401970),(175,873791246241448070),(176,873793445264703622),(177,873797843311214726),(184,1026919682631073959),(187,10847144907794660253702),(188,824242854582894622),(190,1139547611231699154),(192,16309428405),(193,70126220951342823417389230),(194,126456052433063),(195,15369502753),(198,59817693991661355475900838904668479560),(199,277330306866150144393750085666),(203,76473745542064784752468046),(204,1090000316467355818),(206,15053106169082238533698),(208,544730795554941606588886278158),(214,1053937981860438154),(218,168800160858396484364908356664655144878146),(224,132504976629838),(227,62871780292669494613074056),(231,1035946124077547667),(232,1139543208419590174),(234,516126),(237,508942496047685664),(238,53801737380843323788746783),(240,463901001410535466),(244,132503097950380),(252,1080994218402005164),(259,128657626120331),(261,1572993),(262,1080969475564880044),(266,1378164161628233746),(268,9335174030658108833967),(271,128656686112915),(273,113262583201825),(275,1089971177462849682),(276,129206240821402),(277,544965794837291033),(278,16308953166),(279,616563056268892237742038507655),(285,1080969473349263407),(291,62871485216815312027091079),(293,131953677688944),(295,508942495175229478),(299,391858252256043039),(312,136352328237229),(314,8597218685024632193230),(322,123617277192009961460531234),(323,15772016797),(324,9298086840439994327101),(325,4612194984015327404061),(326,139104060244162),(328,216198623455862798),(329,105563519238177),(331,531454995149873174),(332,216198623455862801),(337,211692274780987406),(339,74961886894906546500542494),(343,117655663566870),(349,1139531660259172439),(350,914274159763382286),(351,136351186878542),(352,15771090990),(355,118210990121095),(357,9187573052623585460403),(358,76472970774313388866068634),(361,531472590087725078),(363,3837386685927263756335),(364,117657945956491),(369,8929305125893824938166),(370,1040450275608486038),(373,1035945575865450695),(374,1035941177416278150),(375,1035945575462789254),(377,1139547611231772898),(378,927847080649941007),(379,576527829425643582),(388,67078330179646),(391,869282699281571964),(392,7564079388915934544008),(399,139104395632814),(400,549504033309073455),(401,8117513191789357686798),(402,36574359983907315428810799),(405,545000433682022488),(411,66800826302568819349110920),(414,819738705199775883),(415,43985767317518),(416,43985767284750),(417,1572927),(418,873796744135131270),(419,8486470663288824971398),(420,9298276039463033053394),(428,68727060889677),(429,355825057190502431),(431,9335079437474217869466),(433,8892357580805304238225),(436,131955422773392),(437,119305400483869),(440,1139544310817661106),(446,563016479780634653),(447,1089988771796639890),(450,921066079429888123372256952372),(451,549505682912059454),(452,15705383139),(456,616567892931419408538531381442),(458,1139539362880774282),(459,927821796849270862),(460,968389930576674995),(462,4390725957743834423310),(463,4353895520541424107599),(464,531473140380483606),(465,531473140380385302),(466,531472590289027094),(476,131955220938833),(482,4908647691791923629651853954113567),(484,508955141706620960),(486,133605831139506),(491,9187505488733100589209),(493,1253439),(504,14942425704639981224002),(516,614090800347964314057974669344),(517,62128313196576),(518,133605831139509),(519,463918595744325646),(520,932307249635246129),(521,76170960576737129469534314),(522,1115127104774152607910333941118177508008804358),(524,70374918914128),(525,41875428520582557565704570518261604383),(526,70374918914080),(527,70374918848544),(528,70374650413088),(531,105565331505198),(533,194621209395299),(535,968391031765778567),(536,16242229475),(537,16242262243),(538,8855405529915917942896),(540,8744783628215225221314),(541,1026921331629965451),(543,16711983320),(548,508932599234945041),(552,128107534688406),(553,118761685704851),(562,1010195646232350740450671951938),(563,1026926829993549984),(565,133606434857099),(571,8855486620552029077654),(574,139104530219189),(576,2596440617272787531677230591893521),(578,133605831188658),(579,10335936651),(580,139104597467314),(590,133605428486346),(593,68725382578205),(594,139102315061402),(595,15705333935),(596,11745337483),(597,9297978716663931207709),(598,508963388580814862),(599,1085496714423672977),(602,1090000316198895789),(605,1121529913046376658),(607,12885901430),(608,76171182140358783877128334),(609,1080994218401956012),(610,1135039063399170220),(625,544997683157917728),(627,133605092352135),(630,15772303499),(639,4722659247085215539225),(642,131951798304880),(643,8966144558747664728211),(653,1482909),(657,9187564022332639903798),(659,16980533461),(660,563013732679901244),(665,1139547061408899245),(667,9298262528113656627335),(668,1135043461982617780),(681,554009280794779680),(682,544999334170386520),(686,130307631440010),(697,139104597450925),(700,14765605021),(701,972895730905047175),(710,7342335622723857211439),(713,73450766964290252902662348),(715,11031603344631304355874),(716,11946811565),(717,1139544862452629659),(718,72541969292404120854446112),(722,562985691710226461),(728,121504625524768),(730,553991138517336086),(731,15705333967),(732,639039),(733,14499591230488700059682),(734,14794739135668052885538),(736,16980476085),(737,136355549552823),(739,9335137999114122969294),(741,1974335),(742,80273610948638),(744,3187043),(746,14942313105852063088706),(747,1035908187906162790),(748,15052993573043099418649),(749,4464643538427194843158),(750,909811795714834464),(752,1080944184179867760),(755,76473745663681218561597640),(757,16308953258),(759,702641815480746012),(761,9335169527061636006060),(763,1116972981198831736),(764,1053922586415644778),(765,15705358563),(766,1859759),(770,136355885244595),(771,15436898511),(774,544971292731129894),(777,58337017233056073467043871),(786,684627416971264024),(787,12886147105),(790,1035946125956661367),(793,810742502202212376),(800,133053122191530),(801,62127709175822),(805,576509136116899857),(807,105556337754142),(809,810742502202245148),(817,396364600662482975),(833,864790096045736000),(834,819735405792378934),(835,864771402066083904),(836,66528037625881),(838,1089992620221554834),(839,963869287847886934),(841,47833453879321),(842,1121521663084945561),(844,62128581632032),(845,4169428061659701960721),(846,576527278931632160),(847,16241836202),(849,1135006073687965820),(851,4353823459647710224415),(855,516151),(858,9150548929847785488473),(859,68725382848541),(860,824242854582894678),(877,15705161875),(911,16980197533),(923,1089987120515678387),(924,6567594895121536376846),(943,133605160050886),(944,117659959230487),(945,62127709175878),(946,1026942225639678146),(947,53199119357155448965939336),(950,4353895526037841174575),(951,1117019161626460249),(952,126456722931745),(954,1117012018828288152),(955,8412692696941886718105),(957,106113140924540),(958,1080981568514555993),(959,1080990364070625361),(960,864771402066083873),(962,129207381934287),(963,1026940026280878283),(964,8412670175645416308881),(965,4464621008333423632416),(966,9335137998008101052504),(967,1117024663345430617),(968,8412683683694915035271),(969,136354878636151),(970,9335174029561080512725),(971,136353804632183),(972,136354878374007),(973,1094481374092542086),(974,1135043461848514738),(976,118211527385238),(977,1139547607137657005),(978,136347495440417),(979,1499283),(980,139104596893867),(981,1139547611231568050),(982,139101174333593),(983,963850593868234838),(984,553972993286725657),(985,576511335207272479),(986,1134987379708313724),(987,2028448957264014187371642338213922),(988,1139531664957218976),(989,139102114128026),(992,1802435),(993,1135043459901522039),(994,1117005969500332110),(995,963875885588340800),(996,117659958960158),(997,106114617548960),(998,1139536064882999490),(999,1117010367546597430),(1001,14315123807345938333762),(1002,106114416058492),(1003,119304595562528),(1004,2072805),(1005,136353804115998),(1006,136347428249630),(1007,136351656632350),(1008,1392779),(1009,16309330098),(1010,1135019269840666778),(1011,7932924192900087103622),(1012,14430003350),(1013,12215238719),(1014,1117025761380720704),(1015,1116998272918937664),(1016,1089988770453708864),(1017,1139547611231699122),(1019,1139547611231748312),(1020,16644055070),(1021,16107184158),(1022,136351656714294),(1023,132504104575136),(1024,16979435613),(1027,129206710526106),(1029,1135012669683376192),(1030,576508586428203033),(1031,4612194984014522097711),(1032,1035941169831927838),(1033,4501523527323087593514),(1034,116560246309013),(1035,131948912058401),(1036,1049465171377447046),(1037,136354877939814),(1038,15369650290),(1040,133056343752823),(1041,16644964481),(1042,128655142854830),(1043,1135040157205880856),(1044,563012083009683516),(1045,4464503913093844484121),(1047,136351657074840),(1049,6494024117452704669832),(1050,1035947225669755014),(1051,972895731307823254),(1052,139102986346675),(1053,16241320023),(1054,8486466157489234174016),(1056,133605092581515),(1057,7969930299079226892424),(1058,1053959970750283865),(1059,1482906),(1060,1089941486755831870),(1062,1053941280395296874),(1063,4746598883509989897574609851596936),(1064,6272424443905829027862),(1066,819754099772031030),(1067,105561304514607),(1068,806209208646557718),(1069,3800308532600788828174),(1070,1139547611231699127),(1071,4353895506245625200687),(1072,8966153548354129412230),(1073,113259361722383),(1074,10470162465),(1075,752166013118111794),(1076,9298239982621621100591),(1077,1139543762806513837),(1078,11677450286),(1079,508942495712141344),(1080,1080990368768385136),(1081,9335079437474352136386),(1082,14430060691),(1083,1117027414004408500),(1084,8855365002462174257199),(1085,531454995955179545),(1086,139096073543773),(1087,396364601467789343),(1088,1392797),(1089,12886081569),(1090,14765711507),(1091,1035883994690215951),(1096,105564525912097),(1097,4353895502396998934550),(1099,1103452285571088472),(1100,129206710821018),(1103,9297969755651815989363),(1104,98967590600734),(1106,972895730905194646),(1107,133605092835482),(1108,563012083009585200),(1110,118211594215559),(1111,8412710711340798935190),(1112,134156727894231),(1113,118211594494102),(1114,1103501219409182857),(1115,968389382498336903),(1116,14161633450),(1117,136352328163480),(1118,14094540954),(1119,139103993299117),(1121,936862535705477262),(1122,544997684567400496),(1123,1121521663823208620),(1124,9187577558973267247304),(1125,133605831155925),(1126,8486326530506415587462),(1127,819754099772031039),(1128,9150454355355659141272),(1129,133602945056918),(1131,133602945089690),(1132,15771844747),(1133,16912490526),(1134,11745468563),(1135,133605160050838),(1136,133605831188693),(1137,1089971177462759487),(1138,553993337540182041),(1139,136905573990569),(1140,133605830647955),(1141,16308936874),(1142,133605831098551),(1143,68727597850686),(1144,1053963273178300620),(1146,127005807738934),(1147,531472588476923935),(1148,117661636845683),(1149,16443154602),(1150,134156727763125),(1151,106114483224721),(1153,1040449725517127830),(1154,134156727894199),(1156,16308715667),(1157,138555109679287),(1160,14497276099),(1163,1139547061408850093),(1164,15772000410),(1167,554004882748276816),(1168,1139547061408858292),(1169,118761685926023),(1171,9335147008512803397805),(1173,133604018937991),(1174,119305602301984),(1175,576527278596030496),(1176,15906521293),(1178,531473140380483654),(1179,4353827965996116467737),(1180,7637771781922016583734),(1182,1040450275608510671),(1183,139104597401773),(1184,8966135533403448066102),(1185,76473745663674070997852354),(1186,1026919682631098536),(1187,136905506963637),(1188,76473745596115677668245698),(1189,139104932823221),(1190,76473745663678469782438082),(1192,129207381934285),(1193,7121240444704224657556),(1194,8965941872572694085766),(1196,531454995955179542),(1197,14094516363),(1198,76473745632148872733720770),(1199,1458333),(1200,16308953235),(1201,576509136184401952),(1202,62129655578704),(1203,576527828351696951),(1205,16980541533),(1206,1135024762096869462),(1207,9335106464569875644590),(1208,515044717463179285298995609736),(1210,16308953242),(1212,134698295025689),(1214,1026931779137937562),(1215,927840490828922958),(1216,9335169523761758757043),(1219,127006478549056),(1221,125906967773336),(1223,123616834470152191827386402),(1224,1080980472493310064),(1225,38219483505841431106098332397589618713),(1227,16980467917),(1228,68724845707293),(1229,133053122248874),(1230,1035945572509343772),(1232,65289410570967669760229511),(1233,1139544861848199306),(1234,14764630091),(1235,1139547059328016539),(1236,8486430115490425069607),(1238,1482922),(1239,132504104468625),(1241,1139544311555875029),(1244,1080992568866095151),(1245,130305953980587),(1246,1040450275608289415),(1247,1040449725516685447),(1248,1117021362663121002),(1249,1103448436743397464),(1250,1026942224498704541),(1251,111608014168134),(1252,106114483200145),(1253,576527279737069656),(1254,139102986543307),(1255,8855301913036406128665),(1256,13624361099),(1257,1090001417723625652),(1258,463919145969901590),(1259,1090000867967975594),(1260,972895730502393991),(1261,118761685377159),(1262,9187505488733838868674),(1264,139102986543277),(1265,1035933479626268736),(1267,8892393620597372199057),(1268,133606434857133),(1269,139104933011676),(1271,73450730012249808406995078),(1272,106114617442449),(1273,1053957775351300234),(1274,11745312911),(1275,62126769430560),(1276,1121521664494239879),(1277,11611095179),(1278,9150512881256066572303),(1279,128655746220065),(1280,1117012018358452376),(1281,16175153379),(1282,1974499),(1283,1080963977804906559),(1285,139104933011692),(1286,7600878270131204579382),(1287,8486321992267675230262),(1288,12215124031),(1289,1139544862251368620),(1290,9335151511559252312235),(1293,216198623187427345),(1294,531472589483352086),(1296,7969961829223346929810),(1297,1080992561818869790),(1299,508957340729876511),(1300,788210208870621214),(1301,6494042137350181625991),(1306,1139547611097038878),(1307,35738289045536),(1309,4353895519991131004953),(1310,14765670557),(1311,576527829425438775),(1312,16913465473),(1313,35737819283481),(1314,9150404799260976144438),(1315,74959009283906837427200087),(1316,136349643120727),(1317,136353804386393),(1318,963883580156223566),(1321,806209208176599065),(1323,1121502421631434782),(1324,136902151077918),(1326,4353895520541424082966),(1328,1080994218401956011),(1329,134705946468527),(1330,1080977172481056822),(1331,927841582420713487),(1332,576496490122706976),(1333,66526359715872),(1334,1134992876326101023),(1335,9298276039463032750258),(1336,100067303096374),(1337,100067302817846),(1338,9298194954321929101383),(1339,1117019164310954048),(1340,4169428061659701846030),(1342,1035941176207663182),(1345,9150639029324163661929),(1346,1116991675178483832),(1347,1053968768856678506),(1348,1237139),(1349,9150688575523980214422),(1350,819740354534367366),(1351,47832447107103),(1354,4722659249834464370713),(1355,128654807253164),(1356,125356406571176),(1357,1135043461848514743),(1358,139104395952301),(1359,76473745663674068514472104),(1360,139104060334235),(1361,1026921332368310440),(1362,508942496181903392),(1364,1080990366620901488),(1365,6457018031068129869854),(1366,6641625096038660710431),(1367,1035926881885814886),(1368,3800277003555106447374),(1370,1139547060938662061),(1371,133605160050823),(1372,9150620988537844391975),(1373,70376932425790),(1374,1094500068206264470),(1375,133606300901577),(1376,133605092892873),(1377,355825057190371342),(1380,3800421135787424604191),(1382,35667112099758000954531865),(1383,66528373276760),(1385,14832722090),(1391,508966136822898735),(1393,1925259),(1394,4722915986900672438303),(1400,9298028294199628144764),(1401,545000433883422823),(1404,1139547611231772903),(1405,1117024664419229808),(1406,1089998668676251814),(1408,1135007169977966695),(1409,9150621006130567921726),(1418,3800470679781707800623),(1419,138546787516518),(1420,47832447205407),(1421,1135007169910759478),(1422,126456051982423),(1423,8855364996965287247904),(1424,463918595676708878),(1425,8892357563211104788625),(1430,9150548929847785488503),(1434,1090000314655211693),(1435,35737349390367),(1436,4362469407),(1437,74962256181087484129280032),(1438,113260100632654),(1439,360331405596942367),(1440,544983387359035423),(1442,69517699032671230961770526),(1446,1135039063197180016),(1447,16308936858),(1448,9298240005716868702286),(1449,126458199982199),(1450,1053939631262097546),(1451,136354877857822),(1452,1080962878159519856),(1453,65289927079803932852248712),(1454,131955220422686),(1455,1026919682966642856),(1456,65425304322080),(1457,133053121749022),(1458,126456051982451),(1461,4464575984433388511263),(1462,1117024656970113136),(1463,8633945489401927565418),(1465,1139544862251368629),(1467,16913399937),(1468,138548935098401),(1469,138554169581598),(1470,113259361976353),(1472,8855301930077360087073),(1473,105563317084191),(1474,10201079841),(1475,1117024661198004336),(1476,1035927980054863896),(1478,1135035758622498832),(1479,10470228001),(1480,576527280341049432),(1481,8855473044873370263623),(1482,136355684073591),(1483,9150553451042148909206),(1484,9335137996364538454189),(1485,15771721821),(1486,1094481372414820486),(1487,810742502202146832),(1488,1135043455740772441),(1489,8633859946850014077069),(1490,1135020366264770638),(1491,1135039057962598493),(1492,1135024764043100249),(1494,1094481374361133190),(1496,10201727009),(1498,1117024663345487984),(1501,16376553667),(1502,132504104444049),(1503,16308953227),(1506,1080990362393010288),(1508,138554707419259),(1510,1089997567486255182),(1511,69520835551190734189494319),(1513,4169428079254035374094),(1514,138552290582606),(1515,873798945037435014),(1516,72543150100227313032085551),(1517,11946827951),(1518,544999334170386519),(1519,1135024762164027481),(1520,1135039055748030576),(1521,8855473062466562695215),(1522,873794546454118534),(1523,8855473083357954695207),(1525,1080949679992610849),(1526,100059920646177),(1528,76473708774696121416466584),(1529,4868288397835182769109429019312264),(1531,136355683680375),(1534,16173744174),(1535,4353895519991332724758),(1536,963883582169399346),(1537,1035945574254034994),(1538,819738700904022040),(1539,107208222629938),(1540,111605799575566),(1541,1121529361075716266),(1542,3800421136337515831313),(1544,62127709143054),(1548,121504625459232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c43684c910d1 0x104c2b485950836 0x31402582a50837 0x1bb405085950b12) (w 0x4bc01784130ad2 0x108e0128109020e 0x8541db809b01d5 0x16f402585c9156e)) (q (w 0x6cc14181890836 0x1ec40618241054a 0x1624211863f152a 0x9427985910b2a) (w 0x41432f86ed0142 0x15a436c873d0d42 0x41c097802f0826 0x1b455b409b8212))) (q (q (w 0x7940bb406d86ee 0xe941df8447031e 0x8541c2809f10fe 0x16ec2e485f10b8a) (w 0x2a3c58c81890b7a 0xa0c036804b019a 0x1d7415282a10366 0x1b64350873d0136)) (q (w 0x104c2b486ed0cbe 0xbc2c885950b12 0x414050802509e6 0x424083812f002e) (w 0x1d741cd8bde802f 0xdb444b851280db 0x16243ae806d0742 0x1b62c880cd004a)))) (q (q (q (w 0x62c17880b30f6d 0x3b407583f70702 0x6bc34980e511ca 0x9ac4fc863f1752) (w 0x1cfc1cd8591055e 0x284547873d0d42 0x424083812f019a 0x5c03681050cbe)) (q (w 0x9ac42284a280db 0x195c1cd80170142 0x5e082806d0ad2 0x26e1338261000d) (w 0x5c25183bb0e9d 0x28403685690cae 0x2c6c3684017820a 0x27e03b886c80db))) (q (q (w 0xbc036801704f5 0x2ce16a8256802f 0x195c097836b156d 0x9ec0848105020e) (w 0xbc00b804b0142 0x1562076c751004a 0x2d320bbc5910b12 0x135438d84c90816)) (q (w 0x41c0978ab7076e 0x3b42b4827b0212 0x5c02583cd0bf6 0x5e01780a1004a) (w 0x3b63a785690eb9 0x2dca00bc01716f5 0x119c54b852d03fa 0x9e43ec82a9036e))))) (q (q (q (q (w 0x1f320c4c017004a 0x3dc07a83690616 0x115422b882f028a 0xbc26b8a9709aa) (w 0x17ec15c85250312 0x1f640128489140a 0x15742c240f5802e 0x9ec02785fb01ea)) (q (w 0xb207ac01704f2 0x26c0ca82eb010a 0x74c0bd84c30586 0x157454b84cd09b2) (w 0x16140ab81bb0106 0x145c24288e9056e 0x13c3ec802f01ea 0x1224296827904f6))) (q (q (w 0x13e01280170736 0xf8419a8a6104fd 0x17ec23685831416 0x943f985250fee) (w 0xf8413d40f5802e 0x2cc38c40f78b06 0x135c5ff87468167 0x5ee15f80cd06da)) (q (w 0x1d540c4c1e51671 0x1bac0bd886d0996 0x19fc01786d7009e 0xedc07a85950b22) (w 0x132439c87548317 0x1dc12b82d50e8e 0x21b436b86eb06da 0x62c38c418f8b2a)))) (q (q (q (w 0x19fc36b817b031e 0xbc2c883b701ea 0x21fc36b40f5809e 0x3d41b6802f0cfe) (w 0x160c19a8a0a81eb 0x5ee292846f059e 0x9400b852501ed 0x135447840f581ea)) (q (w 0xb0c01285170bf6 0x2842c485b101ef 0x24c42c2418b876e 0x1f34289852b059e) (w 0x3d43d5873b0e0e 0x289a0c7c025002e 0x19fc3aa88f107de 0x5c3d5804f0dd6))) (q (q (w 0x63c161802501ea 0x3d428b8a050676 0x16dc28b404f804a 0x1eac0278719004a) (w 0x13e012801701ea 0x5a07ac36d04ad 0x154a0c7c04f0576 0x63c1f7804f0142)) (q (w 0xc5c052815a809f 0xb7c2c9835f10e6 0x1d7c48883b10bf6 0xdc41bb83cd156e) (w 0x13c02587e3002e 0x119a050c025005e 0x16120c7c2610282 0xdc424e80f70872)))))) (q (q (q (q (q (w 0xddc1e682b90fc6 0x94017804f0096 0x1f8c0c587cd002e 0xddc1e682b90142) (w 0x5c017804f0096 0x17ec4934017804a 0x2092017c533156a 0x9540178a85098e)) (q (w 0x170c48584c9099a 0xbc2d4808a805f 0x22e0cd82a2805f 0x2f4a050c7d91531) (w 0x96401740f780de 0x62e03b8680805f 0x6be33b85490ce1 0x6ce06e80db02c1))) (q (q (w 0xd0c01785830091 0x8560a087ca836f 0x2aea12ac3cb0815 0x89428b42598a82) (w 0x30c14b427f86f6 0x1d22157c1750507 0x1dc14842bb9602 0x47408b80ac857f)) (q (w 0xbc63d286ea85bf 0x1b8c37589cf0c55 0xd0c0178048862f 0xda63bb8b5a86bf) (w 0x2a5a1b8c4a115bd 0x1dc38a437b841e 0x1a341f643818cf6 0x4e4210438587d6)))) (q (q (q (w 0xefe5c987148273 0x104e36780cd0ced 0x9220dc4c70049 0x133c012442389a2) (w 0x10745c084188853 0x1b9c1a986dc8833 0x3961b680e4886f 0xd14052815b0a2d)) (q (w 0x248c18e83b107d2 0x104a18ec49d06ee 0xe8449a887f141a 0x1c6221cc9351022) (w 0x13941a98711118a 0x118419544418b12 0x10841a8819c8657 0x6b42f5419d883a))) (q (q (w 0x7dc4504445977e 0x27c4313444783e2 0x152c153444b823a 0x19dc333851904da) (w 0x135c12d867b1426 0x112c10584d3099a 0x59422587ad02ca 0x263c232855a854f)) (q (w 0x20a414f83f5082e 0x19e4294851f0a3a 0x19cc330866b03aa 0x134c33d86690416) (w 0x96c33f87df099a 0x27d214fc68104da 0xa4e133807d0526 0x1a0414f829d1151))))) (q (q (q (q (w 0xd34266867b0cd2 0x134c33c8293012e 0x111c1338039054e 0xbc4684293823a) (w 0x4741548626853b 0xa9e0128aba853f 0x75410b821d16c6 0xa7c22381fb0416)) (q (w 0xa7e269829f17b6 0x105e08e89f10159 0xa4e14f81670525 0x1302225c51b082d) (w 0x70c46e84cd1556 0x111c450819f00be 0x134c08e84a90896 0x4420e1c4170526))) (q (q (w 0x14ec55d4111816a 0x8d44af444b804a 0x1334269816b1426 0x116e018876688ab) (w 0x228446e85cd00fa 0x70c2548455088e 0x47414f8293082e 0x70e11b80fa80fb)) (q (w 0x1d8431185db0ce1 0xa4e29288e6846f 0xa7e58c820f002d 0x2a7a20bc17315f9) (w 0xf0431144478526 0x2dc22643c18cfe 0x113600289ee816f 0x9ec13e821d08cd)))) (q (q (q (w 0x9410e801688ab 0x1196264875488c7 0x1b42234c5a30aed 0x24bc33f446d941e) (w 0x2c643e7842088e7 0x1552239c04b08e6 0x11d636986d70f9e 0x19fc33d83bb1721)) (q (w 0x11cc3bf84751632 0x11ce10788230096 0x1a1a23ac3551819 0xe7a23cc0d301ae) (w 0x95c360439f8a92 0x4e61aa813888ff 0x1b7c2a484d50dc5 0xbc3134483805e))) (q (q (w 0x16e426882a68913 0xbc241820b0676 0x126619d822c8907 0xeec53544838906) (w 0xbc10582a68953 0x134419d85b9045a 0x12f65aa884e896f 0x12da145c3f90515)) (q (w 0xcec11684d51042 0xcec2dc859c8983 0x132c0e2802f0416 0xd34461899089bb) (w 0x16e4152842103ca 0x10bc1db83d10676 0x82c2bd80dd05ce 0x137403f84cb005e))))))) (q (q (q (q (q (q (w 0x16e426c886d0982 0x16c305407f8676 0x1084189834d06ba 0xedc26586e70416) (w 0xbc370857b13ba 0x16e03f84830012 0x122426083d50af5 0x1264211405b80b6)) (q (w 0xa961a4892280ff 0xbc03c82611669 0xbc35786d48693 0x2264012435d8686) (w 0x9f40cd8298885f 0x2ac33e86bb03ce 0x106c57242998c36 0x120e0ae87170032))) (q (q (w 0x19f220dc41b1575 0xa643a984cb0906 0x23fc03c42998d76 0x641204079828a) (w 0x1e431d80c306ba 0x83c01786d50532 0x16601780590cfa 0x169c55d83490049)) (q (w 0x1e63ac835d0032 0x16602c886b03d1 0x167c1ae80190835 0x1e43a980590eb6) (w 0x90a02cc26b0eb2 0x1d1203cc35d0032 0x2aec03c81750852 0x1b541ae80190186)))) (q (q (q (w 0x16433e863b005e 0xa9a02cc15d0d76 0x105a03cc35d0032 0x12341f341e985a2) (w 0xa9e0ba82968533 0x131c02c820b00f1 0x7941a983c48693 0xf1635d80590dd2)) (q (w 0x2aec1e284230e2d 0x164105835d0032 0x16660483ec8033 0xcfc1868c1907cd) (w 0x641a4875286bb 0x57403c40198cfa 0x2a5200cc01909a6 0x1a1a03cc29b0416))) (q (q (w 0x57601780dd01b6 0x621a4c02f17e1 0x229c00c43c58896 0xa6e14d8856882f) (w 0x164a179c2f30031 0xff620083fd13ba 0x18e21e6c3cd0031 0x16a42d6863d011a)) (q (w 0x8e41028aac8837 0x100c15485830847 0x108c1544429823a 0x2e143158623023a) (w 0x112e1bb88fc8847 0x209c31482590c79 0x18fc2d18a110896 0x108c3118429005e))))) (q (q (q (q (w 0x98c5c2862b023a 0xaa2211cb850c56 0x234408e8269155a 0x474311802f0846) (w 0x2e3c5d88b850c56 0x168c20d863e8847 0x8de11b867e8853 0x2752225c04b05aa)) (q (w 0x3004225887b148a 0x83c3b08c051806 0x136402581d304f2 0xbaa0e9c4d716a6) (w 0x161401684c30586 0x9dc474848502be 0x24da175c47d0142 0x12c602887b148a))) (q (q (w 0xb4411b802f16a6 0x9ec107879b005a 0xbc5a9808505d6 0x284c292856d0faa) (w 0x11f405081950322 0x6440e981d7034e 0x1f5450980a10a4a 0x133426c84d30ada)) (q (w 0xbc26b85fd08fa 0x27ac1f0817c832b 0xf84285858283a7 0x143c28c8472846f) (w 0x74c417877b046e 0x6540cf827d04f2 0xbc26b84cd0bfa 0x656154811d0ada)))) (q (q (q (w 0x67c13c820f180d 0x1c020e9c02f0d8a 0x13345dd86fb1386 0x74c3ea8a4709ae) (w 0x3c009817d0e0e 0x65415c8009056e 0x6562b6802f0096 0x284475852d1429)) (q (w 0x6540fe81f503de 0x74e535867e832b 0x1a7c0d484cd0be5 0x7d60ca802f0432) (w 0x6540fa819f0c81 0x16b43694195805e 0x7d458c87fa83eb 0x198c0f4828283fb))) (q (q (w 0x106c2d683bd0cf6 0x2aec01781f51076 0x12c41d84db0fd6 0x694012819510d6) (w 0x248413587a90abe 0xbc320816b0376 0x5cc57e8be683d3 0x19ec331829705a2)) (q (w 0xbc20d85ad077a 0x1d8455d81f51076 0x16e4017804b1076 0xcec2dc886d0676) (w 0x940ca886b03d2 0x9ac3d4855f034a 0x19040b581bb1242 0x149441741e9805e)))))) (q (q (q (q (q (w 0x23420fac02f0f52 0x5ac01782a90f46 0x1b5c58c867e8433 0x4ac30e42eb80a6) (w 0x1464175441b8cfe 0x9e43cb8581041e 0xaa4233826b037e 0xbc0b587d90096)) (q (w 0x2aec5028822837f 0x5c2c283e10a2e 0x9ec13c81a50376 0x7a402582eb041e) (w 0x9ac3cb81950fd6 0x208c34e42eb805e 0x14642c1857307de 0x474017804b05d6))) (q (q (w 0x1192175c26b037e 0x2a3c0cd8ab90892 0x3344ac820f04f2 0xbac36b867f0c3a) (w 0x21b4025826b0f2e 0x5140ca802f0fd6 0x208c20441bf837e 0x5ec496856485d7)) (q (w 0x2eec1f787d907f6 0x149449f85fb03fa 0x2344f5823702fa 0x9f40b2816b04e6) (w 0x9e41078219023a 0x12c0f481bf03ea 0x9a40504165805e 0x23ea0bdc16504c6)))) (q (q (q (w 0x160c2c289d3091e 0x132c36341bf805e 0xa8c0cd885083d3 0x123c50941f582ea) (w 0xc7c11c85c1135a 0x5940ca802f11a2 0x264c31741fd82f6 0x161210cc6c70e32)) (q (w 0x181420e83ef03f2 0x7f408e8a4b1426 0x7e60b2817b1046 0x160c2c286050531) (w 0x292c2d881f902f6 0x5ec41181fd023a 0x8de20583be83f3 0x10741f787850432))) (q (q (w 0x2aec1d185b506da 0x5943b081f9152e 0x7f408e8a4b0f2e 0x5ec0ca886d1046) (w 0x281a0fcc02f0096 0xbc0fc85b90816 0x4740bd8a4b032a 0xbc3b041f983fa)) (q (w 0x86626581f883fb 0x8644d4882b0e31 0x5ec0fc85cb10da 0x8660ca802f0096) (w 0x2aec3c6837b12b1 0x297433b87471036 0x172c3cb81650432 0x12c0bd8a4b03f2))))) (q (q (q (q (w 0x8660fe8195005e 0x1e5c52e84cb0c5d 0x7e410c863503fa 0xbc025817b1496) (w 0x1b3c52e81e88433 0x292c0fc81fd0432 0xbc0bd87970096 0xbc36384d503d3)) (q (w 0x66c15f866683f3 0xaa446881d9135a 0xbc35281f902f6 0x102c47a41fd832a) (w 0x7e40fe811d0433 0x5ec017804b148a 0x216454b41f983d2 0x1d8401787eb099e))) (q (q (w 0x5ec3cb81e903f2 0x1eb4017819502ca 0x216413c416582ca 0x166c1c487f682f7) (w 0x27ac5dd833513ba 0x1f644cd85251416 0x208c0b2827d0112 0x656105802f16ee)) (q (w 0x1d5c3a481e71561 0x66c0ca406b80d6 0x7e62d1874883d3 0x66c2c7858b02f5) (w 0x1ff42d1852282f7 0x18fa0fec20b005e 0x168c520820b04d6 0x132442f881a84e7)))) (q (q (q (w 0x9e4046820f0533 0x30c2c7858b04e6 0x66c0f481fd02f6 0x7f63fc817b8416) (w 0x236a139c4290415 0x5ec0f481fd011a 0x168c36c417b8416 0x206a0f4c20b005e)) (q (w 0x132455c41fd8992 0x163c2c58298857f 0x234105802f0ffa 0x65214cc20b041e) (w 0x9a41188a0b0106 0xec218fc20b1046 0x28454487a90ac2 0x89c39b81651816))) (q (q (w 0xa644118269063e 0xa661058231005e 0xc7e0f4858b10f5 0x236a1bdc4cb17a9) (w 0x29041358273063e 0x9ce10782990416 0xdea0e0c4cb0381 0x5d415188db00ee)) (q (w 0x7a40bd84c903f2 0x1e7400c41e991b6 0xa662c7885a83f3 0x6218fc40f0095) (w 0x1dc3fc437b8a2e 0x1ff414c81fc8713 0x82c046817b005e 0x7a4046838903d2)))))))) (q (q (q (q (q (q (q (w 0x37a0bdc1c10416 0xf841d889231512 0x6ec3d485850ac2 0x59413c827b152e) (w 0x82c017882304d6 0x2ddc0bd8273038a 0x13f41bd417b82f6 0x2d620e0c36d084a)) (q (w 0x131c0bd41e98b5a 0x9ce1688ac283fb 0x6214cc26303d1 0x9a414c43898f56) (w 0x69460542998416 0xa6449f8525005e 0x82c0fe817b16ee 0x7f4263882283fb))) (q (q (w 0x1334411417b82f6 0x7f62c7817b10da 0xa662c7817b17f9 0x5ec436819f0329) (w 0x9a404481e90b1e 0x134c10581fd011a 0x5ee2c7817b10da 0x2dda0caca6f0031)) (q (w 0x1c6a0bdc29902f6 0x5ec55d40f781ee 0x5c3cd802483d3 0x620fec00b000a) (w 0x15a431f420b889a 0x15a438942998c6e 0x15a43a043a38e36 0xe8c16a8a75077f)))) (q (q (q (w 0x4743e58b828813 0x112e30988a08853 0xbda226c17b12cd 0x5ec57242f782f6) (w 0x11ce541874a88cb 0x2282241c17b1605 0x218a242c97f00ee 0x98c4bf448983fe)) (q (w 0x122401787c504d2 0xbc13187de8933 0x1212260c49900ee 0x64c5cf4485840a) (w 0x130424c806f0912 0x121624484c1090a 0x122633680770de1 0x90a12cc17b04b1))) (q (q (w 0x96401284cf1352 0x19bc38c862f0186 0x9660e2802f0fd6 0x188c5ae83cb03a5) (w 0x299c12c80770cfe 0x121408e8145005e 0x74e431820904c6 0x62104c3770031)) (q (w 0x143c00c421d843a 0xdde289801884b3 0x621e5c5150031 0x1e6c00c442d885a) (w 0x10ce2798432890b 0x6224cc5090031 0x13cc11344c18a1a 0x10860bd8420844f))))) (q (q (q (q (w 0x6220ec17b0839 0x14ac00c44c38a4a 0x13760bd855689b7 0xdfa1bac3750031) (w 0x142c00c437f89e6 0x13860bd84e489bf 0x6220fc17b083d 0x89400c42218442)) (q (w 0xa860bd82a0844b 0x1fc2272c17b0f65 0x13cc3f644e989e6 0x10c6279843089d7) (w 0x62277c4f310ed 0x5ec4b144f591da 0x14060bd864a89fb 0x62281c8d30031))) (q (q (w 0x238400c45099366 0x14363af80188a17 0x62287c9430031 0x232c00c45118bce) (w 0x145629380188a27 0x62206c40d0031 0x5ec534451790ba 0x14764a380188a37)) (q (w 0x6228fc9410031 0x13cc48b45219212 0x14963f980188a47 0x62293ca9b0031) (w 0x22c400c4529956e 0x14b627988e28a57 0x62297c9050031 0x282c00c45338bd6)))) (q (q (q (w 0x14de27985368a6b 0x6229dc8410031 0x27a400c454f929a 0x155e56080188aa7) (w 0x622accabd0031 0x13cc4eb447d88fa 0x157655f80188ab7 0x622afc9eb0031)) (q (w 0x5ec59d456395f2 0x15de279899a8ad7 0x272a2c4c4f31041 0x5ec5c8458b82f6) (w 0x164e2798bc88b1f 0x2a2a2cdc4f31729 0x13cc5e6459d89e6 0x1686279886a8b3f))) (q (q (w 0x10a2d1c8610031 0x5ec2ee404382f6 0x141e28380188b4f 0x2fda25ac4f30969) (w 0x127400c45a989e6 0x16ae5df8018893b 0x622d6cbad0031 0x2e7400c42cb8596)) (q (w 0x16c646b80188b5f 0x13fa2d9c4f30d3d 0x5f400c44ff82f6 0x16d63fb801882fb) (w 0x2032240c17b0901 0x25d400c45bb82f6 0x6060c080188b7b 0xb8a2dfc17b0d39)))))) (q (q (q (q (q (w 0x5ec42442e389e6 0x8b400c45c189e6 0x170e4aa8018845b 0x620ccc4f30331) (w 0x13cc01240338066 0x3160628018804b 0x622e2c9610031 0x1f8c00c404d809a)) (q (w 0x173e49580188b93 0x622e9c4f30c81 0x13cc1c244bb8976 0x10660bd8418870b) (w 0x62223c4470031 0x115400c431d863a 0x1116222801888ab 0x672149c2930031))) (q (q (w 0x9fc00c419d82f6 0x176e5a7801884ff 0x28fa2eec8eb0031 0x11ac00c45df82f6) (w 0x179e46f801888d7 0x622f5c4f30e6d 0x13cc21742a5854a 0x4e60bd8138885f)) (q (w 0xd72273c4e70031 0x5ec1e2435d82f6 0xff400c417b89e6 0xf1627985f28033) (w 0x74a0dfc4f3037d 0xa3c01f41d389e6 0x14845f2827c807f 0xff62a381e8851f)))) (q (q (q (w 0x27ca279cb6503d1 0xd3420f45ed8412 0x17ce1f7841c8be3 0x17d632b81230cf1) (w 0x1b622ffc1310839 0x17fc314460391de 0xedc20e45ff87aa 0xedc1f785fe8c0b)) (q (w 0xedc2f945ff8c8e 0x1b0418786088c17 0x4c409a81330c52 0x180c2b6860b023a) (w 0x17fe32385ff0dae 0x182e508811d0c15 0x5941a146118bfe 0xd0c134852c8c27))) (q (q (w 0x182e305894b0a5b 0x1b64508811d06d5 0x122305c6470c16 0x8e427740498c26) (w 0x12430881b70c27 0x204c05e41b78c16 0x298c0cd86d108c6 0x161427784a111f6)) (q (w 0x6dc2ff86030b06 0x102c53940bd8dae 0x134c0124603876e 0xf545c786028c17) (w 0x15da05eca71017a 0x16144a582690106 0x180e4cb80248107 0x252c442822712dd))))) (q (q (q (q (w 0x1b3436289dd132e 0x12ac0db80bd0bfe 0xedc1ea86290262 0x135436341318c8e) (w 0x186e47a840b0c23 0x1b5c0db84cf02f5 0x26bc30446318262 0x155408e81330da6)) (q (w 0x191c1db811906fa 0x184c2c141198dae 0xe1a08cc1190db2 0x27dc36984c7004a) (w 0x4d436085a90dae 0x18c436781190d82 0x17fc05e886d0262 0x2c7a05ec1b70c8e))) (q (q (w 0xb0c5004119898e 0x1b5c263817a8263 0x940f44135836e 0x6dc2ffc4d106fb) (w 0x184e05e804b0a8a 0x1324367846d0319 0x2f402585450d96 0x17a436385510da6)) (q (w 0x184c36383510baa 0xfcc1fb86c30d96 0x10843698135098e 0x1b1a09ac647076e) (w 0xedc09a840b0bfe 0x2f40258545036e 0x4d60918666817b 0x107205ec647017a)))) (q (q (q (w 0x2f432383b7026a 0x4d61f7841e817b 0xc9c47884c706cd 0x63624e85570412) (w 0x18a430489c900c9 0x49c09586c10c8e 0x1963338bed0246 0x6de19d85b903d1)) (q (w 0x15e2193c3150939 0x50c22a4351862a 0xfce2b781e886cf 0x14ac26184c90f31) (w 0x8f42a6804b0a8e 0xafc50d43f7940a 0x109c2df861d0cfe 0x80c10081f3027a))) (q (q (w 0x100c1f7823d03b2 0x18744fe8b2083e7 0xf427842018e32 0x1d1c38c820106ca) (w 0x132c11e804b0d7a 0xf625c84c9099a 0x100c1f780ad0b7d 0x12c0f9803d02ca)) (q (w 0xf60b687cd047a 0x80c09e8a37179d 0x133401f842703b2 0x13245cc84f10996) (w 0x1f3401e855d0aae 0x100c25c816d047a 0x1aac153866c807b 0x30426484cd0df6))))))) (q (q (q (q (q (q (w 0xffc1fb816d115e 0x14a0f9c03d056e 0x7cc02585730a32 0xfdc11e803d0e0e) (w 0xfdc0f4403d953a 0x14d401e403f807e 0x168401f403d8972 0xd944f3403f807a)) (q (w 0x7ce263802480a7 0x14a01ec03d007e 0x3c3c0403f88e2 0x4c1b440538012) (w 0x984133800c8403 0x8f609185ee8407 0x2e3a00ac12b0029 0x4cc32942bf8806))) (q (q (w 0x941fe4133973e 0x9841ed81330a46 0xbc032826704d6 0xc3a099c2bf027a) (w 0x474056813d8ada 0x17ca099c133057e 0x2c8c049430f80ca 0xd4c1aa86d30c12)) (q (w 0x155436943658d9a 0x161424688f10996 0xf742ae845d0d9e 0x14640be86d70262) (w 0x12742868513076e 0x147c06b80270a56 0x8241da83e90212 0x19451e86470956)))) (q (q (q (w 0x9e28683b70412 0x42428f86050a51 0xc3a1b4c3ef00ca 0xf6e294830f876e) (w 0x1a141fbc53b04f9 0xda41e6822507b6 0xcb41b284fc86d3 0x144c3c382cf0d8e)) (q (w 0xb84173801f076e 0x42428f84e70a52 0xda424e83e9004e 0x1b1403283cd081a) (w 0x462013c2090d9a 0x14a41db849d0632 0x186c2fd436580ca 0x19429483b706ca))) (q (q (w 0x115c1764365804e 0xbe41c982cf0626 0x2ac1da85e706ee 0x1441b28685014a) (w 0x1b34362849d07d2 0xc3c028c0270412 0x82449e8606814b 0x1b4a052c0a5004e)) (q (w 0x2943638a050d32 0x194013805107de 0x14626586d2804f 0x15142d489dd0095) (w 0x2960f486cd0d8a 0x8661db80650431 0xb8a176c4d10049 0x1fac2018585050e))))) (q (q (q (q (w 0x29405e85cb06be 0x941768118814b 0x29603283b7014a 0x94082831512f9) (w 0x29416180bd0d9a 0x86610c86108233 0x4c2143c35311e9 0xd0c20280830282)) (q (w 0x29405e8a1106be 0x29614386c68107 0x4640f4821916c9 0x158427740838106) (w 0x8cc0518226817b 0x1cb2051c27b022a 0x1dc33a411989ae 0x21b41a98aaf081e))) (q (q (w 0x134c38784cf0d1e 0x10f444f84d10a56 0x5b40b781690886 0x8663ec87350686) (w 0x1cc42b487d90e7d 0x131c39842198432 0x8643ec86a30ad2 0x8660b6816f02d2)) (q (w 0x1324436885f155d 0x1b34347854d099a 0x1724297852b041e 0x110c0b4843d02de) (w 0x12fa119c34302da 0x2abc2a182198432 0x5b40b482330992 0xf544c5423382de)))) (q (q (q (w 0x150c08c4287887e 0xb8e295871c8233 0x150438e82870e75 0x1a0a143c6cd0a9a) (w 0x5b40b7816913ee 0x21b40c382330e6a 0x14bc14341878686 0x110c21e81870232)) (q (w 0x15c448f41198432 0x1c3c55783530aaa 0x134439d86b5099e 0x207439882cb0732) (w 0xbc44f85690b92 0x5a43ec86a30232 0x1cd40f4816f02da 0x46401788ce830f))) (q (q (w 0x8660b7816d02d2 0x10f42a3854d05c5 0x46401786cd0886 0x8cc10c81868467) (w 0x8662b481e8830f 0x1f6435184c70e62 0x5b42648aaf0a96 0x1acc14a816f02d2)) (q (w 0xbc3668187099a 0x16c1e041198232 0x8b20b4c5cd02f2 0x5e40b6c33b11f2) (w 0xb640b483a082df 0x2a41b680c102de 0x5a626a81af0ce2 0xcec2dc84110cf5)))))) (q (q (q (q (q (w 0x189c327416f8cd2 0xbc265816f01b2 0x1e241a5416982d2 0x2324021416f80f6) (w 0x13543c48361071a 0x15ec15b84cb0696 0x150c11640438232 0x1ec26a85d703d2)) (q (w 0x2a419d85b90086 0x10e1d3857b00fe 0xe9c2bd80d90099 0x135459b86e2809b) (w 0xcec2dc81e90a86 0x134441807f005e 0x132c26c886d0476 0x10c017833b0b72))) (q (q (w 0x2a9421a404382d2 0x49426c84cb10da 0xcec2dc86870c4a 0x15ec0b4802f0152) (w 0x10c18d80d9074e 0x38402d84828087 0x1fc054833b0b72 0x152425b404d8086)) (q (w 0x13406a86b90bae 0x5ba026c4d50152 0x5b4026407b8232 0xeac0b640438086) (w 0x2cb41d2404d8086 0x58c0b087af02be 0xb441b682b704be 0xeac01480e1009a)))) (q (q (q (w 0x10e06080a90086 0x6da026c37d06e9 0x7a2092c02516a6 0x1ac30f415f96f6) (w 0x1ae0f4806d0ad2 0x185c3a0869b0e95 0x21b40af806b0da2 0x5865ef875c80d7)) (q (w 0x4520b4c01703d1 0x46422a416d8716 0x3bc082816d06fe 0x2a4042888310ca) (w 0x1e220b6c11d0086 0x13619d85b9009a 0x8320b7c119056e 0x39c04281190136))) (q (q (w 0x24404b81bd0152 0x6c08e816d02de 0x2a4073802109a2 0x13545a984d90996) (w 0x12f445c40858086 0x136426880030696 0x134400d82b7009a 0x2a407380210052)) (q (w 0x46402184d516a6 0x137c2c1806a809b 0xcec2dc81e9002e 0x132c26c84d507be) (w 0x137c09a858282db 0xd3403581e9002e 0x2d4c268816d0696 0xcec2dc84d909aa))))) (q (q (q (q (w 0x135426881250996 0x840148085009a 0x8602180a901ce 0x13ca014c0150b99) (w 0x10c19d85b909aa 0x842688209004a 0x1b6428d86ec8043 0x15a443786e48087)) (q (w 0x2d4a026cb4d00da 0x292c2d340858c5a 0x4640c7827c8153 0x50402e820281cf) (w 0x464017800301be 0xbc00180df01de 0x464167405d8206 0x49608c878681df))) (q (q (w 0x1f3209ac1190eed 0x4643c8416d8232 0x4608c801082df 0x1a006c1190019) (w 0x4644ae40078232 0x61e08c89dc82f3 0x143a0c7c1191291 0x4643b241b78232)) (q (w 0x8ce08c8510837b 0xf5a143c1191389 0x46407142958232 0xb2e08c887281c7) (w 0x27e207cc11901f1 0x46455142cf8232 0xb8e08c88ae85b3 0x156217cc1190a9d)))) (q (q (q (w 0x4644a2430f8232 0xd9608c843a86c3 0xb321b4c1190a0d 0x46459142cd8232) (w 0xdf608c869486ef 0x2e21b1c11906c5 0x46423340b98232 0xe4e08c8b5e871b)) (q (w 0x231a1d0c1190f11 0x4640b843a78232 0x26e08c809a82e3 0x111a117c119045d) (w 0x46400c43ab8232 0xd9e08c83668033 0x80a100c1190401 0x152c43341198232))) (q (q (w 0x28a433b820f03ae 0x67c46e84d704f2 0x199c0ea81fb14b2 0x67c44041d5805e) (w 0x7541548a59028e 0x7540f78a5683ab 0xb920eac26b04d2 0xd6a0ebc93d0042)) (q (w 0x7be37782ad0556 0xaac266876d0d51 0x132437c854b0562 0xac4155876c83f7) (w 0x13543b186ee8407 0xab415582030df2 0x80e35481fb0dfe 0xac615682ab0ec5))))))))) (q (q (q (q (q (q (q (q (w 0x1be426a82e58dde 0x7ec37f82030a96 0x7ec17286fe8407 0x7ec26c820283f7) (w 0x1b0c158822c83f7 0xfec0c7420383f6 0x80e10186fe8563 0x133435442e58996)) (q (w 0xab41558ac300ee 0xb94377866b0406 0xb9606e85028407 0x1bfa1e0c4590a05) (w 0x9437784c70ec6 0x80c15682ab00fe 0x150c0f481fb0d86 0xbc1a182030df2))) (q (q (w 0x13540fdc1fb0d86 0x1aa20f7c66b03de 0x7be0fd81ef09ae 0xd820fdc4cf0049) (w 0x1a101c25304ba 0x7c451542ab84ba 0x1dc045827c855b 0x134438d85670d02)) (q (w 0x94269886d02ea 0x1b640fd87490b2a 0x276c123408b8ace 0x66430f83390766) (w 0x66c0ec81e7093e 0x942ca81cd0396 0x1d240ba8431076e 0x3ba0f3c56703f6)))) (q (q (q (w 0xec41d9836f05c2 0x2f841db870903ce 0x159c268871b00ee 0x165401284d310da) (w 0xf9413983ae83cf 0x1dc1db81e7061a 0x134c43684d10e36 0x159c3408595004a)) (q (w 0x79c060829683cf 0x22c08387b50d02 0x1654269886d02ea 0x7ec3a480250b22) (w 0x2b8c0f985670db2 0x96c5d0408b804a 0xc5425a80070556 0x248c1b780ef108e))) (q (q (w 0x9446c87b513b2 0x22c22985670e12 0x21a451b41e7876e 0x484305886d03e6) (w 0x79c082865f0d02 0x1654045802f0dda 0x36c07c408b8ace 0x2f8206dc04706f2)) (q (w 0x1bb401289f7098e 0x1bb40968567005e 0x159c3408567005e 0x48601285950582) (w 0x2de4205859317c1 0x9418c871b0116 0x79e13e81050ace 0x4842c985d30989))))) (q (q (q (q (w 0x91e0f380250ab6 0x134438d8b790815 0x131c19a8be106a2 0x942ad85670116) (w 0x1d22045c24703ce 0x7320f3c175099e 0x21b40cd818b0b2a 0x1654012808b0352)) (q (w 0x6a443681e70ace 0x1b6404580250b2a 0x1c6a045c5670242 0x942b3808b09a2) (w 0x4861ef82e28117 0x65c17080770b99 0x16740c381790766 0x6fc442809d0afe))) (q (q (w 0x484436849b091a 0xad4045859509a6 0x4860128319062a 0x52410281d30141) (w 0x1a443189710126 0x221c4d4417980ce 0x1dd40a489708317 0xdbc165416f82de)) (q (w 0x148c0bc419781de 0xb8401a830b030e 0x243d08451058e 0x13444cb819710c6) (w 0x94269886d0012 0x22c090871f0b2a 0x1dc2688396806b 0x134c43680350b9a)))) (q (q (q (w 0x942ca812110ea 0xe5c269809e806b 0x8a443a409f8b9a 0x12241cb8b3d068a) (w 0x8a2090c4d100ee 0x17340838875014e 0x1654269886d0242 0x5e2090c035004a)) (q (w 0xfac1f781330be2 0x9f40d2849b0e3e 0x134c43680d70036 0xd409084d10b2a) (w 0x4ce0458025132e 0xf840bc81bd1441 0x694247858502f3 0x6c06e8009000a))) (q (q (w 0x134c43684d101ae 0x265c2ca80350242 0x4cc082808b004a 0x5e60828178832f) (w 0x1a40a4820d011d 0x5e40df806710c6 0x4cc08281970ba6 0x1404584c7132e)) (q (w 0x35c00d80dd0012 0x13442ca84d310da 0x6e01280350242 0x156a01ac839044d) (w 0x48601284b1062a 0x6e0128ae30035 0x2c2099c3810545 0x4c02940b186e6)))))) (q (q (q (q (q (w 0x526093868080a7 0x90410784cf002d 0x4240ac41798a82 0xc3c1da80ab05d2) (w 0x2ae3f480170412 0x14b20cbc02f0fd5 0x67c50983c50472 0xd7c022802f0b66)) (q (w 0x122022c19709a6 0x11401786af004e 0x126040804a808b 0xd0a0cbc2530555) (w 0x6a617b8045808a 0x11320dfc04503d1 0xe7421041d3808a 0x8620f3c04503d2))) (q (q (w 0x11412041e9808a 0x12cc1f1855a840b 0x94c00388bf034a 0xfbc2df421984ba) (w 0x90624a85868453 0x5a123cae30869 0x22b2139c0250442 0x92c28188cd0412)) (q (w 0x9cc12384cf0442 0xb4415e867a8557 0x1c0445983b50596 0x19c04c42bd8e2a) (w 0x83419f88810772 0x167445d83070482 0x8bc3d089d9058e 0xbc186831501de)))) (q (q (q (w 0x2f84123807f0e2a 0x1c045eb824b0036 0xaac10b827315c6 0xfac10c89a68133) (w 0x2b8c3808bd70132 0x2f8400d82bd06de 0xaac03f8273048e 0xb1c1e8856a8133)) (q (w 0x100c0b68beb13b2 0xbc373870107de 0x2f5c5f0807f0132 0xaac1398ae30e02) (w 0x484117816e8133 0x4a40e686190336 0x8c1b783b30cf6 0x1c0400e88ad0056))) (q (q (w 0x2b8c00d802f0dce 0x2f844af824b10da 0xaac04c824d02e6 0x760228273048e) (w 0x740aa810701b5 0x2b8c1258099049a 0x1c0403f8273048e 0x8e0e288cc803b)) (q (w 0xae32c81230cf5 0x1c8c1bc843501f1 0x2aa45e283688133 0x1b4a06dc10710e2) (w 0x2c2a385450132 0x142d780db020e 0x266083800b0026 0x16ba06dc1270cf5))))) (q (q (q (q (w 0x2c0838013000a 0x48602285c081f3 0x5a20aac77d0831 0x114057809909a2) (w 0x26421781be82d3 0x266083816901f2 0x264083880713e5 0x41c13e80af0016)) (q (w 0x2b3204cc10704f6 0x34c1d840af808a 0x5a602281ca81f3 0x7320b7c0450391) (w 0x11451b41c9808a 0x73602282428397 0x8fa106c0450541 0x1141224219808a))) (q (q (w 0x90602285a4847f 0x2121c04511dd 0x7bc0da400183de 0x9160f785d4836b) (w 0x21b2123c1ef0fa5 0x114415424d808a 0x10602280408543 0x1052155c1ef07e1)) (q (w 0xe1a15ec04503de 0x11418442c1808a 0xbde0f785d885c7 0x672183c0450901) (w 0x1142ef419d83de 0x7d602281f483df 0x57a0bdc04502f5 0x114035415f808a)))) (q (q (q (w 0xc2602283f280d7 0x27a185c04507f9 0x1140bc409f808a 0x5e608285b0808b) (w 0xfda19ac0990bc1 0xc3a19cc3350a0a 0xcbc19b433f8a0a 0x514188849d065f)) (q (w 0x1c0409a85010c32 0x1c5429483b709ce 0x8241da801f116e 0x160c26d8b968623) (w 0x10743ab83ef036e 0xedc10487010946 0xce418883390a52 0x160c4bc87548623))) (q (q (w 0x10743ab83ef036e 0xc4406b86390946 0x1964294802b076e 0xce401786d30e02) (w 0x812015c67b020a 0x36c20e4205841e 0xedc06b83ef0c72 0x824294830f07d2)) (q (w 0xfa2015c3390056 0x14a41db82090be6 0x43420e40db825a 0x4b4061807901d6) (w 0x7dc2068b5880f3 0x2542fd824d03e2 0xc8c19683150702 0xffc0c682cb0c32))))))) (q (q (q (q (q (q (w 0xb4417487570a02 0x22dc1da86b70e2a 0x18e416380d7026a 0x36c082865900f2) (w 0x139c01586e70e02 0xb943698529076e 0xae33d8209115a 0xd6c03cc28f0499)) (q (w 0x37c09a83ad05a2 0xc6c2d887150cf6 0xfb445e853b061a 0xac282833f0bc2) (w 0xae04c82090e02 0x2f204ac4d90499 0x2c02e40998472 0x2f629e8af280bb))) (q (q (w 0x16ea06dc54d047d 0x14f405740eb824e 0x436017882e815f 0x4ea0c6cb1d0871) (w 0x484391413b877a 0x7de19d822c83e3 0x6fa11cc589037d 0x68c1d3828f8b36)) (q (w 0xc466807f04fa 0xc6c4ad84d50042 0x7de26c81f70212 0x13640fb84d500d5) (w 0x1b40df406b8a9a 0xfb4035808505cb 0x13440fb831b09aa 0xba601281be80d7)))) (q (q (q (w 0x135420b831196ca 0x7dc18d806b0096 0x1e841a5406b89a2 0xfb41c58021059a) (w 0x29242d342cd87d6 0xcb62da80bf0647 0xe2c41a881905fa 0x12c1f5840307da)) (q (w 0xc041964337870a 0xcdc1a582ff0606 0x52c166804b070a 0x841c5840302da) (w 0x1ac1f683eb09aa 0xc6c005800f0006 0x6fa035c88303ee 0x132c03542cd96ca))) (q (q (w 0x21426882e880d7 0xc6c1f681f709aa 0x20d40de834a85ff 0x232417d85648603) (w 0x16fc1a682eb0696 0x6fc02784df083e 0xbfc104804b0602 0xfbc26584d10006)) (q (w 0x3c26a808507d6 0xbae18d83ed03ee 0xbac5d880e710c9 0x71c3f2406b80d6) (w 0xbbc17e82c30742 0x1ec26a84170006 0x1ac17f83ed06ea 0x10a0e3c00f0636))))) (q (q (q (q (w 0x24c0ec81bf009a 0x12c58e80570286 0x9340e38407023a 0x7dc26c84d10996) (w 0xbf416183a107d6 0x135420b800305de 0xbfc1f6837500f6 0x10e007831b00d6)) (q (w 0x13626f82711425 0x2c74026804f037d 0x514191404d8096 0x12c1f68337009a) (w 0x2e3a026c41705de 0x16d4026811d017e 0x206417e80430806 0xdd4180807b05de))) (q (q (w 0xfb41f584d50042 0x1ac26582ff082e 0x2c007800309a2 0x42424381f70636) (w 0x136109823e8087 0x6fa035c20907d1 0x2bc4376407b8a86 0x49c31f8b79025a)) (q (w 0x2fe340812b0c3e 0x4da0e3c7c3037d 0x3640e341f7805e 0x5c01788bb0782) (w 0x71e29385fb0442 0x149c0e384a70889 0x1d7429e81be838f 0x84e293842d0e92)))) (q (q (q (w 0x1c6c0ee84c70ead 0x1bb4110821300fe 0x932109c1c7005e 0x71c109827189a6) (w 0x27dc58b41c78d02 0x6cc0df87290a92 0x93401786ed0e12 0x154c11080170b56)) (q (w 0x71c129825d0d46 0x72403b822c8427 0x66c109850302e6 0x1a8a109c24d0a66) (w 0x71c129825d0b32 0x71e34082130442 0x71e0e381f70d01 0x7de39484750d01))) (q (q (w 0x1b9a109c793037d 0x133412642c3902e 0x984133844a85d7 0xbbe5d8811d0ffe) (w 0x8fa09bc1370d01 0xd4c1ae42fb819a 0x8f4180c07705ff 0x1c7c1cb824d0bc2)) (q (w 0x173426a84d70992 0xc0e0ab82b5056e 0x6fa18dc567037d 0x167c0df432396a6) (w 0x35c01881c2865b 0x18f4093867e8387 0xafc08280a2866f 0x2e3c08e82430292)))))) (q (q (q (q (q (w 0x4141b340a3805e 0x28c5c78bb10293 0x5d40e640a3866e 0x2ec44e48a588487) (w 0x108c09380a3171e 0xafe08e82a88147 0x28a19bc4d70499 0x38c4af433984ce)) (q (w 0xafc0ff833904c2 0x48c45041ff8146 0x22c0df42bf8ca6 0xafc08e88fe8673) (w 0x9840ff80a304ce 0x98405141ff8146 0x4c00a866c857f 0xa200ac009001e))) (q (q (w 0x219405180d300ba 0x3fc014405d83fe 0x3ba07fc8650206 0x3ec01b801f106e) (w 0x35c04d8063026a 0x47408a811b01fe 0x7fc00a88650146 0xf4c06b89a0803f)) (q (w 0xa44a9811880c7 0xbf41d783790552 0x18c02e80ff01f6 0x28c08e828707a6) (w 0x7c0ff801510ca 0x1c0068028803f 0x18e0ff82ee8053 0x3fe30f812b0d01)))) (q (q (q (w 0x172081c26b0145 0xc9a02ec0a301ae 0x22c5bd8119850e 0x4ac08c86168237) (w 0x15b404585690236 0x5443280ef037e 0x2df200ac41b0a82 0xb6c1dc88630682)) (q (w 0x1941d982d1002a 0x17408180bb005e 0x854126806301e6 0x7c05a82670052) (w 0x7fc43282bf0146 0x39c08787b8802b 0x5407f82670142 0x28c43282bf003e))) (q (q (w 0x65200ac1ff023a 0x23a00fc15b02b2 0x2aa014c0970666 0xb1c143405d899e) (w 0x2400a8627015a 0x23e08280ac80c7 0x4d40308117002a 0x2b40318009023a)) (q (w 0x18e00a86271106 0x3bc00382e11085 0x25e004806100be 0x2ec04b89db0121) (w 0xc403181c301f6 0x189c056888301ae 0x220a031c015023a 0xc43134091802a))))) (q (q (q (q (w 0x14a2048c0150122 0x2fc45489ff0332 0x764198834d0b0a 0xa40e181930726) (w 0xb0c4ed82c701de 0x35c07d80bb06c6 0x2405686270122 0x47400a888300c6)) (q (w 0x2ec16380ef0802 0x24408e80d701f6 0x2400a80ad0c4e 0x6f42bc80ac8053) (w 0x189c01483cf024a 0xa600a80630012 0x18e3f488b301dd 0xeb2048c799037d))) (q (q (w 0x34c10540978042 0x1e0408089fa8143 0xa408e805f0222 0x5444180ad0c4e) (w 0x28e00a889080bf 0xe405181931065 0x4740808087001a 0x5444180ad0c4e)) (q (w 0x64c05c40a380be 0x21c08980110072 0x1e0407e80d3016a 0x189c014811d0146) (w 0x540298883015a 0x86c058408780be 0x4fc01c80ef0022 0x80407e80d3016a)))) (q (q (q (w 0x15c0308781026a 0x220c029805f010e 0x5408e8627015a 0x58c00f40118052) (w 0xa6133884c802b 0x185c31b89c904c2 0x19e42fa812b024e 0xc2426e403993fe)) (q (w 0x11cc1e381b512ca 0x1d2c3a0872f0e9e 0x9ac4e040538706 0x5ec3a74057805e) (w 0x102c389405f84d6 0x195c082806a80c3 0xe420e84a307de 0x23fc01440878ea2))) (q (q (w 0xd741aa8617028a 0x934265871300ee 0xe42668209081a 0x28e2fd805f0cf2) (w 0xd641e383c30489 0x4f42f18751010e 0x185c22781450856 0x1b4439781750d36)) (q (w 0x1d3c02b8679005e 0x11cc3a0874b00be 0x1a62055c26b0146 0x10ac05b835300a6) (w 0xf1c1e182470ba2 0x1cbc3a8808706b2 0x1d2c3a7839b0072 0x1a62029c74108e6)))))))) (q (q (q (q (q (q (q (w 0xf0c3898353036a 0x15b42c784d9078e 0x1d3c01c872f00a6 0x2ac12687410e96) (w 0x9ac051805f00ae 0x15e29d87e080a7 0x17c06b80d30bf2 0x240c1db8060810f)) (q (w 0xe410480870bce 0x14c02f84c90e96 0x45c0dc802880a7 0x257c082821d04fa) (w 0xfbc1fc86570282 0x5943a8402980be 0x1d3a014c0530052 0x14c39083bb04d6))) (q (q (w 0xa60148039083a 0x179c294827f01bd 0x135c2fe8a8705d2 0xa442283b7005e) (w 0x102c266874a80a7 0x14e38980530072 0x14a02fc205002d 0x2a1c0df405389b2)) (q (w 0x22da030c02f09aa 0x30406387210732 0x10c242823f0da2 0x18dc23186fd004a) (w 0x9343a081750052 0x135454386d100a6 0x18400b820f005e 0x21141cc8a2080a7)))) (q (q (q (w 0x118c00b802f076e 0x15a030c6fd03fa 0x128c3a84087804a 0x4142948657036e) (w 0x1bf404385ed090a 0x9400b80530072 0x195a043c02900c2 0x28e01c81050946)) (q (w 0x169c4e880e513e5 0x1c840b287510146 0x1b4401c8061010e 0x14c0148637005e) (w 0x1d04264874a80c3 0x1c8442281a90816 0x14c38980290072 0xfe45de8656810f))) (q (q (w 0x107430b874b16de 0x18dc01c81390816 0x14c38985510052 0x151c1048a208147) (w 0xedc0df802f0da2 0x14c01486db0146 0x19e2029c061010e 0x18dc01786d10186)) (q (w 0x17c0df40298052 0x1b4402989c10052 0x941854029805e 0x1861d181be80a7) (w 0xd92043c19f0499 0x11bc0b640a38212 0x702055c55f0b6a 0x5d458a823f041e))))) (q (q (q (q (w 0x2de4fb86d28163 0x12ea05cc1650531 0x5340e440bb86ea 0xeec33140bf829e) (w 0xa5425882f8818f 0xd5425440d387b2 0x39e0e9804a81cb 0x621580010bc9)) (q (w 0x107a079c1ed0395 0x67207ec34f07ea 0x133c174410185ee 0x43e26382e88207) (w 0x1c62088c1f70c3d 0x12a2089c0cd17fe 0x81c0ac411794ca 0xfbc18e411986f6))) (q (q (w 0x46e2058699076e 0x49609a88a501dd 0x60a095c1eb0395 0x6dc055413987a2) (w 0x17ec2948118827f 0x1a6408d83b707de 0xe420a0c2090816 0x53610484c3036e)) (q (w 0x130c0db82750ac9 0x10a4319414f8412 0x566135826904c6 0x47a000c1530001) (w 0x4920a9c01105c6 0x3bc16d8135012e 0x3e61bc80f8812f 0x180432a806f14f1)))) (q (q (q (w 0x932037c64d0cb2 0x7140d6412582fe 0x5fe0d3824c82c7 0x168a0c1c1c50309) (w 0x7140e74185838a 0x6564f8824c8327 0x11a0ccc1c51745 0x71454b4047838a)) (q (w 0x69e125824c833f 0x9320d6c1c516a9 0x714222407d80fa 0x6de0e284bc836b) (w 0x9320dcc1d50499 0x182c12641c1855a 0x4e60e281388387 0x47a0acc1590499))) (q (q (w 0x7bc33b411f8022 0x5c60c88170838b 0x3e20c8c2c50561 0x1eec0c740f987aa) (w 0x2d41bf418f82da 0x100c2528115071e 0x4561b88534816b 0x19ba0e7c3d503ad)) (q (w 0x756334867b022a 0x6420f5c7c7037d 0x1ec37141918592 0x7b6090811e80f7) (w 0xbfa0fbc80b0d31 0x11bc09c41ff8412 0x8065b681be8273 0x81636387cf0815)))))) (q (q (q (q (q (w 0x4020e1c1c3037d 0x128c38d410181fa 0x4443a4420b8c9a 0x12944dd89808223) (w 0x41438f895f0806 0x70e5b281c2842b 0x1f6432812300f9 0x15e2091c12702b1)) (q (w 0x17b2093c30d07de 0x1d1a0acc3cd04ee 0x2ce1dc84a90166 0x9dc4f984df1425) (w 0x2540438091002e 0x86e13881c302fe 0x2dec0768409018d 0x86c04880c780da))) (q (q (w 0x5fc04a81590096 0x86e13885fb0386 0xc8a122c4c31425 0x91e2fd817f02b2) (w 0x102413b80f513e5 0x91c0368b7b002e 0x564025821b048a 0x17ec043817f012a)) (q (w 0x7a07ac1c304e2 0x82413f840d054a 0x1c4405e8718803f 0x53c28c814102b3) (w 0x17ec015827f0a56 0x2540e182710646 0x56620581588283 0x18c0b689cd0595)))) (q (q (q (w 0xedc0ac40639166 0x14640a784850a52 0x1e20acc5fb0a56 0xac0ac80030212) (w 0x50400b80950386 0x814369400384e2 0x19fc1dd832a80f3 0x2c640acc67b0cee)) (q (w 0x5c107859100f2 0xf842af42058096 0x8140be827d0437 0x9c42fd81410006) (w 0xe04a80f50386 0x7c29c850b040d 0x506206852b0412 0x14a41db840b0415))) (q (q (w 0x9f40828109090a 0x9c42fd802b079a 0xc04a80f50386 0xf9a102c32301eb) (w 0x13941b683ef138e 0x2dec20483530d4e 0x8140368b4d0746 0xc07a804b16a6)) (q (w 0x2b2001c271012a 0x3d60088165042a 0xd840c682671491 0x21c4f985db06da) (w 0x654432417f82fe 0x47c08e817f020a 0x1f6085807c82ff 0xc04a827102fd))))) (q (q (q (q (w 0x7a409b410b8386 0x9c401c80f50216 0x254001801116a6 0x19742b48152812b) (w 0x594440807d16f2 0x2b201cc0390022 0x25401c807d9102 0x189a01cc00304e2)) (q (w 0x21c1b0826906fa 0x48c0dc40958a3a 0xc01c809500fa 0xe13885fb0386) (w 0x84a01cc273051d 0x17ec01c8221079a 0xe6138800304e6 0xc01c80870405))) (q (q (w 0x6fa043c27900fb 0xc138809584e6 0x704079861481eb 0x9f40848bd7024a) (w 0xb6407a85430dc6 0x9740d3802f010e 0x14cc001803900fa 0xe203ec00300fa)) (q (w 0xbc03e862704be 0x1d1a001c2eb0006 0x1f3c1dd867f0226 0xe63cc804b031a) (w 0x17da03ec1110e35 0x714333408781d2 0x3d614c81be81e7 0x1bb2085c231044d)))) (q (q (q (w 0x86c0be41118ad2 0x41c08485d68227 0xe19b80028247 0x268a092c0c112b1) (w 0xec41a384d10132 0x17ac05380050016 0x1613d8165044e 0x2f843a480f70c3d)) (q (w 0x6fc045896d0ace 0x50c1c6400b96ca 0x89c13d400b8016 0x2e3c43a80a88133) (w 0xd8413380990016 0xc0d284d10936 0xd82002c311000a 0xba400281a504d2))) (q (q (w 0x19a2002c27d16ca 0x2e025883d08fe 0x62a04ccb6510ad 0x794127816f03c2) (w 0xecc1688c10814f 0x18ac02580c1026a 0x5d414182d7052e 0x2a623080030d82)) (q (w 0x26207bc78b0005 0x10204cc003000a 0xa8a020c1b10b2e 0x19a40cd82ed05ea) (w 0x1436086e302ea 0x2644fb827d0006 0x134409940998006 0xc5f3867b0336))))))) (q (q (q (q (w 0x2d94174827d0132 0x4ce10882188133 0x47405680b50c4d 0x159c09b80b58022) (w 0x160028099059a 0x1600281f30599 0x15940e680c108ed 0x2662988167030e)) (q (w 0x2dca09bc2650c69 0x50e0b5819f046a 0x4da026c0c90099 0x32613186e309fe) (w 0x1209bc9f70cd1 0x13ec11f4005908e 0x29d40ba80cd04ae 0x25b426887490db2))) (q (q (w 0xc16685670116 0xc6c340415396ca 0xe920a9cb6502a6 0x51409e40b18162) (w 0x13dc3b78176827b 0x59e09e86350456 0x7240cd810b04f1 0x248c2478aa08217)) (q (w 0x59413181870aee 0x15dc250809c82d7 0xa441ab819b09c2 0x2ae40b38be30c2a) (w 0x5d44d4812302d6 0x265c263810b17ce 0x41c00181650036 0x13415e409d89a2)))) (q (w 0x76c0f2812b0266 0xbd44d4870d0d16 0x13603b80730702 0x3dc11380c90e8d) (w 0x1c4437181dd03ca 0x134408380030e86 0x54c16684c7013a 0x73800a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4206335084793312657414),(1,1589294),(2,1035934579138183283),(3,98967590600839),(5,69521130762151813802770496),(6,98967590600843),(8,1761313),(10,76171477094560799264915570),(11,15704932475),(12,75264155662186448107577458),(13,118205755318287),(14,1080982120350834800),(15,76171477238713924250058866),(16,14161666199),(17,8486326530504804843567),(18,15704481907),(19,118209714733110),(20,15705055338),(21,131955824672880),(23,1581239),(25,8634044598283698094194),(26,9335043393282626437235),(28,9150621006135802904658),(29,1080899647851200542),(30,139104395567159),(31,9187564045973415370897),(32,17614299336154903082588345891595534370),(33,1695883),(34,1040399142008315926),(35,8486470661088258187311),(36,7896026180807578353689),(37,14362787926),(38,2676402517832757605121999199906982679246266383),(39,128654806835287),(40,113811668205622),(41,15704416311),(42,62128312803345),(43,14429544562),(44,945840589512499214),(45,136903090692231),(46,1040449721489907826),(47,1053909940689100822),(48,1135035762783207502),(49,9335020891779244769430),(50,12214255649),(53,120960708722802),(54,1135035761172635702),(55,594280739692371572207858868252),(57,4766935767915831208676438831267871),(60,74962256217145971585761312),(61,1035933475599704128),(62,9298194958725479006332),(63,13893034107),(64,508954591950536729),(65,119309226369078),(66,126457998655607),(67,9150620989089345781894),(68,1139547611030438069),(69,138552894513267),(70,139104932995265),(71,12886171681),(72,136354878374010),(74,15704973430),(75,7933054828629255012505),(76,344407132413706352813241360055727630508070),(77,106114416058503),(78,344404806061800494841214686482131702964255),(79,8670897536440338530319),(80,8486470661086244921458),(81,12282298507),(82,1040444775834722358),(83,569514684466108865182083440682),(84,2274940101272017805687293384382760713428656142),(85,9335174024612338483314),(86,12886179873),(87,4464575984431777832985),(88,292184982321294113260064595990),(89,41210936217151951524958997544693923871),(90,1139516269176709153),(91,8855256846250518372384),(92,8634040102929401077784),(93,136904366006386),(94,66528239034471),(95,3154403342),(98,1121514514984001650),(99,623996741834759933230268244055),(105,76473745627639225120923762),(109,391843407506751510),(113,98968060395688),(114,544983388969500689),(115,117659958984759),(116,126456119214201),(117,47834124771353),(118,1135043461243691128),(119,116561924391106),(121,126456052006942),(122,1135035759159328792),(124,136903627317395),(126,68724778967072),(127,138548129792033),(128,15053106169081298681881),(129,15503114355),(133,6715272431600945905678),(134,136352395272344),(135,16174202995),(136,1135012667468898368),(137,1139547610090266738),(138,76473745082646487886209071),(139,72543150055157777291460640),(140,579424250811879450217538437234),(141,71032324876072166577791008),(143,704545),(144,8188223575),(145,126454240165990),(146,680108418610380831),(147,10536853579),(148,553978491448844305),(149,62126769381408),(151,9298212935736029659259),(152,136354006147224),(153,531487981639737382),(154,977399330331181209),(155,864753254016483358),(156,9187519004480523280431),(157,4538362960728226521113),(158,139101174177937),(159,9335174024612271374450),(160,76171477274748769992720498),(161,1139542662825025583),(164,106113409359986),(166,76473745654659724179161202),(167,76473745605120128278085746),(168,9298212961023789637663),(169,9298217485518903885939),(170,72543445248115997026254927),(171,873792345753075846),(172,9150666050922263273502),(173,124804368777350),(174,968374535333167168),(175,138554169540638),(176,1135043459901522009),(177,1053936882281431087),(178,16980295873),(180,26391433494542),(182,139103053611202),(183,26391433527310),(184,12081004711),(187,67628086231128),(188,100616723734642),(189,15704465523),(190,1139547610090717298),(192,16174719090),(193,126456052375599),(194,8486326515110568149039),(195,1121515618656944322),(196,62126769430559),(198,8486430115491096485970),(199,9335174011417125208218),(200,139104932765890),(201,1035946124077326383),(203,136901479989383),(204,8633846428353745231919),(206,15053106169081903046688),(207,128654807236655),(208,544730795554941606588886278158),(212,8188125271),(214,1053939631060500527),(215,126458199466014),(217,7932973750639742083210),(218,1053942929662296111),(219,579418808837617502599097942063),(222,121510599205058),(223,999542),(227,138550747037810),(228,25841342136334),(229,4362469408),(230,64874877337622),(231,1121523315238363289),(232,1139543208419590174),(233,8187994167),(234,626472924366038432229672476702),(235,127008090284239),(237,508942496047685664),(238,53801737380843323788746783),(243,4501397411138478800910),(244,8389574763),(245,963875885588365376),(246,8188223521),(247,8188125239),(248,1080981566501314672),(250,35667111955634564930650126),(251,76169410888069612053200928),(252,1135043460707270770),(253,15503155315),(254,128655880773755),(255,7932613424180336263182),(256,1117024657171439728),(260,14430134386),(262,4362567712),(266,1139547058992406685),(269,1139547609083633778),(270,12148170866),(271,128656686112915),(272,12282388594),(273,113262583201825),(274,12013690994),(276,121504155754528),(278,12281856078),(279,75263565325837645441851527),(281,9335174030109561127026),(283,594280739692065296098727092256),(284,126458199490675),(285,1080969473349263407),(286,5756041752418271371295),(287,531454995955236886),(288,68723839074333),(289,531481384569921558),(295,508942495175229478),(298,544997682620661785),(300,134155586912370),(312,1925166),(313,15704973435),(319,124259243548786),(321,531454995149873177),(322,123617277192009961460531234),(324,9298086840439994327101),(325,563012083009462301),(326,139104060244162),(327,136354877882483),(329,1139547609419292786),(330,1121515617918664857),(331,531454995149873174),(332,1135035759159369752),(333,67078128672815),(334,1116998822540869784),(335,1053909938608726047),(336,544983387358937113),(339,4353895502396797476886),(341,1824026575273435208),(343,4353895502396797476889),(349,1135033562149388407),(352,67078330433601),(353,131954281152545),(355,118210990121095),(357,1139526168003281090),(358,126456052007027),(359,136902151078023),(361,531472590087725078),(367,990897481473687585),(370,1135035761172594742),(372,15704440947),(376,136352327729185),(377,1139547610694828146),(378,927847080649941007),(379,1837523629521862681),(381,4353823444802960932895),(383,945818049456635918),(384,7748141461149768220703),(385,9335092926828998901894),(387,35667481124721362760622097),(389,8188223543),(391,118207835979890),(395,9150666050927229861952),(397,8389574771),(398,8670960625323196563570),(399,7896026175310087708686),(400,549504033309073455),(401,126458199982202),(402,36574359983907315428810799),(405,545000433682014296),(406,1035941172181098574),(407,8154384206473894936712),(410,131950657454192),(411,1892398),(412,138552894472307),(414,819738705199775883),(420,76473708774696121416556696),(429,355825057190502431),(430,945799907514777614),(432,98967590625448),(433,1085484072456175761),(437,119305400483869),(443,1085466478256726161),(452,1139547609016713330),(458,1139539362880774282),(459,927821796849270862),(460,968389930576674995),(463,463919145969926223),(465,1135035762783248462),(469,9335174016363585175666),(476,131955220938833),(479,1053968765031506022),(484,508955141706620960),(485,1099002567986659442),(486,124259243802738),(507,118207835889778),(516,76170960747889306324623431),(517,62128313196576),(519,463918595744325646),(521,1035927976699158551),(523,118211057238130),(526,6174736416),(528,5906235424),(533,194621209395299),(537,15705333875),(539,1080977173152145472),(544,74961887246190066013143088),(548,508932599234945041),(557,435807185773817442327222927495),(561,15704957051),(562,549504031027224607),(564,563017031416119388),(565,129204898324594),(571,8855486620552029077654),(572,7932964726946336424000),(574,139103388999794),(578,873796743262683250),(580,113262784274447),(588,134705409581170),(590,120960709116018),(598,508963388580814862),(599,1085496714423672977),(602,1058458625931321459),(603,13893034102),(608,124808731189362),(609,139104933027954),(621,139104664330354),(623,134704335839346),(625,544997683157917728),(626,50582903848991),(627,118207097659506),(628,963875881360449600),(629,1116998268691046464),(630,15772303499),(634,124258908299378),(641,100616455241842),(644,1139534964968824946),(646,118761685827698),(650,16980287602),(651,1139547610090496114),(654,136904365744242),(655,8338748052324194598966),(656,10335969394),(657,1139547060938580083),(658,1139547610090455154),(660,118761685311602),(661,134155586953330),(663,134155586691186),(665,12282314866),(666,139104932954226),(667,9298262513267900473459),(681,129204898603122),(682,544999334170386520),(685,1062978718233084019),(687,139104932823154),(689,1139547610694869106),(699,100067639115891),(700,14765605021),(708,126458199466099),(709,66527433646168),(710,7342335622723857211439),(717,136354877857907),(723,111061009891360),(724,136351656632435),(725,12282060914),(726,873798943561007218),(730,1139547610493419634),(731,15705333967),(734,12282183794),(737,6752278526787587194994),(738,12282126450),(739,9335137999114122969294),(742,80273610948638),(743,109413688991858),(745,100067169353843),(747,1035908187906162790),(749,12147966066),(750,12148097138),(752,1080944184179867760),(755,118761685434482),(758,8634044613675988369522),(761,14831779872),(763,1116972981198831736),(765,15705358563),(769,139101979238515),(770,14563377184),(774,544971292731129894),(787,12886147105),(801,62127709175822),(834,819735405792378934),(835,864771402066083904),(836,66528037625881),(841,47833453879321),(844,62128581632032),(877,15705161875),(911,16980197533),(924,6567594895121536376846),(944,117659959230487),(952,126456722931745),(954,1117012018828288152),(967,1117024663345430617),(969,136354878636151),(970,9335174029561080512725),(971,136353804632183),(972,136354878374007),(979,1499283),(992,1802435),(994,1117005969500332110),(995,963875885588340800),(996,117659958960158),(999,1117010367546597430),(1003,119304595562528),(1005,136353804115998),(1006,136347428249630),(1007,136351656632350),(1011,7932924192900087103622),(1015,1116998272918937664),(1024,16979435613),(1031,4612194984014522097711),(1032,1035941169831927838),(1034,116560246309013),(1044,563012083009683516),(1049,6494024117452704669832),(1066,819754099772031030),(1067,105561304514607),(1073,113259361722383),(1074,10470162465),(1082,14430060691),(1084,8855365002462174257199),(1086,139096073543773),(1088,1392797),(1089,12886081569),(1097,4353895502396998934550),(1104,98967590600734),(1110,118211594215559),(1114,1103501219409182857),(1115,968389382498336903),(1118,14094540954),(1119,139103993299117),(1138,553993337540182041),(1147,531472588476923935),(1151,106114483224721),(1164,15772000410),(1169,118761685926023),(1180,7637771781922016583734),(1192,129207381934285),(1196,531454995955179542),(1197,14094516363),(1199,1458333),(1205,16980541533),(1219,127006478549056),(1227,16980467917),(1228,68724845707293),(1230,1035945572509343772),(1234,14764630091),(1236,8486430115490425069607),(1239,132504104468625),(1244,1080992568866095151),(1246,1040450275608289415),(1247,1040449725516685447),(1261,118761685377159),(1264,139102986543277),(1265,1035933479626268736),(1275,62126769430560),(1277,11611095179),(1281,16175153379),(1282,1974499),(1294,531472589483352086),(1296,7969961829223346929810),(1297,1080992561818869790),(1306,1139547611097038878),(1309,4353895519991131004953),(1313,35737819283481),(1317,136353804386393),(1318,963883580156223566),(1321,806209208176599065),(1330,1080977172481056822),(1331,927841582420713487),(1334,1134992876326101023),(1339,1117019164310954048),(1342,1035941176207663182),(1348,1237139),(1350,819740354534367366),(1351,47832447107103),(1367,1035926881885814886),(1372,9150620988537844391975),(1380,3800421135787424604191),(1383,66528373276760),(1385,14832722090),(1391,508966136822898735),(1393,1925259),(1405,1117024664419229808),(1418,3800470679781707800623),(1420,47832447205407),(1435,35737349390367),(1438,113260100632654),(1439,360331405596942367),(1440,544983387359035423),(1442,69517699032671230961770526),(1446,1135039063197180016),(1448,9298240005716868702286),(1449,126458199982199),(1451,136354877857822),(1452,1080962878159519856),(1454,131955220422686),(1456,65425304322080),(1458,126456051982451),(1461,4464575984433388511263),(1469,138554169581598),(1475,1117024661198004336),(1476,1035927980054863896),(1478,1135035758622498832),(1479,10470228001),(1483,9150553451042148909206),(1485,15771721821),(1490,1135020366264770638),(1491,1135039057962598493),(1496,10201727009),(1498,1117024663345487984),(1515,873798945037435014),(1516,72543150100227313032085551),(1518,544999334170386519),(1520,1135039055748030576),(1523,8855473083357954695207),(1529,4868288397835182769109429019312264),(1537,1035945574254034994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8fc43c84f91629 0xc039817502d2 0x131c04e84d116ca 0x140668153059a) (w 0x13445b28003009a 0x54c16684c7013a 0x276c5f9404d800a 0x18e409a8031058e)) (q (w 0x8ec0ec85e10506 0x2642bb40c98006 0x2664cb84c716ca 0x79404c80a90dd5) (w 0x66c2e980670192 0x5d40b481c910f2 0x134025801b00e6 0x134404e84c7132e))) (q (q (w 0xb3408281070212 0x54c0028b650006 0x6c083810a809b 0x54c0028165059a) (w 0xc026867702ea 0x93c02081da80e7 0x19ea020c1e50256 0x4cc0208099898e)) (q (w 0x19a4339866108f6 0x13433b817500e6 0x248a020cb650006 0x41c13c803507c2) (w 0x1a2436b403582ca 0x182409e82cf0c52 0xd40cd81a50892 0x41c34280030106)))) (q (q (q (w 0x2dc00140358212 0x1b4c01a86c1009b 0x1043678667098e 0x2d94174800502a6) (w 0xa020c4c9006b 0xffc077407393ee 0x68c0dd83950b0a 0x50c13488550aee)) (q (w 0x12c09c804d0d82 0xc0df85450b52 0xd402080250866 0x10601a84cf00a6) (w 0xc2a026c31b0dd9 0x191a029c03503f6 0xfe418683ef0af2 0x27636386430d32))) (q (q (w 0x299c26486d90da6 0x10402980350006 0x10418d86d88153 0x2a40eb804b0a8a) (w 0xd60298083006a 0x1a1a020c2151101 0xdbc11786991736 0x150c232860306ba)) (q (w 0x1b9c36e82f5086e 0x133c0c9802f0dc6 0x28a029c0350006 0x8bc3f3808384ba) (w 0x1ce40c382490f2a 0x64c00d801d0c06 0x150c23240a98006 0x3de1cb85d70193))))) (q (q (q (q (w 0x61c3ca822f0106 0x2a40018193132e 0x14e01a84cf00a6 0x20e37180c90db9) (w 0x15940c383150969 0x65c06e853708ee 0x2b8c07b825d04a6 0x14c04580030326)) (q (w 0xc5a029c035099e 0xbfc1b780ef058e 0xbc36e86eb01d2 0x14c00d860300e6) (w 0x166c0df84cf006a 0x6fa00dc4cf00a6 0x166c01a801b003a 0x166c19c84cf00a6))) (q (q (w 0x18aa00dc4cf00a6 0x1b7436f8a3b04be 0x762c4802f0dc6 0x12cc45f8ad30ab5) (w 0x2a2404f4053834a 0x65c5eb80030e72 0x2f5c0118335006a 0x2b8c00e8053032e)) (q (w 0x133c01a801b0006 0x1ca403b84ac803b 0x743a487570e36 0x133c00182390ace) (w 0x138c36f401d8036 0x8e37386dd0dd6 0x38c12d8a4b0791 0xc29181dd042e)))) (q (q (q (w 0x110443e8bdc80a7 0x1c6438583bb083a 0xc0f280530e22 0x2692011c02f0046) (w 0x1d0c564839f0452 0x1c543aa87230f1e 0x133c01a80030046 0x16240df801d0036)) (q (w 0x102a011c4cf0036 0x159c5f0871b02c2 0x162400e8023037e 0x19a200dc4cf0036) (w 0xc01a802f0076 0x26f4343401b8036 0x102c1db87a70146 0x13a40df401d805e))) (q (q (w 0x7412e84ea8047 0x1b7401184650106 0x8ba00ec025005e 0x2d840df402393c2) (w 0x7400181e5004a 0x7600d8003006a 0x6440b680230669 0x4e40448b590146)) (q (w 0x10cc00189b904ba 0x6c012803503e2 0x9400e8201003a 0xa1410640238036) (w 0xbdc12f86388077 0x1b9a029c733033a 0x14a041c02f041a 0xa14041405381fa)))))) (q (q (q (q (q (w 0x1d5c34b873300a6 0xc01786e703be 0xbc37381cb0e2a 0x14c0bd875480a7) (w 0x6c01a8023003a 0x1a644008ade803b 0x19ec001802f0cd2 0x203c3404023806a)) (q (w 0x19e43378b5d0046 0xd401786690036 0x6e001801d0cf6 0xbc03d401d8992) (w 0xfc1464023804a 0x9741298aaf0972 0x43c2a181e30c2a 0x7400d84c70046))) (q (q (w 0x8c0e58003006a 0xd400d84c7003a 0x4040ef803a807f 0x97c31a81cb0077) (w 0x150c348872b0e92 0x94011832d021e 0xc00e803f098e 0x6a011c01b006a)) (q (w 0x742cd82e9098e 0xd425b801b8046 0x8e26a801a803b 0x64c2eb80430035) (w 0xd402d85430006 0x7401185890036 0x1fc011828e803b 0x6e00e80350036)))) (q (q (q (w 0x7600d808f0169 0x6c08f85450205 0x151418d8a6c8047 0x4140088165023e) (w 0xd600d8023000a 0x8c002808f0035 0x15140264005806a 0xbc00e801b023e)) (q (w 0x1600d812d000a 0x142b3801d0d01 0x740f6801a803b 0x1a042b38120803b) (w 0x1408f801102ca 0x732002c01d0036 0xb54058401b9352 0x8e18c8874803b))) (q (q (w 0x124c1f684c10501 0x1426185810922 0x300c09d8628806b 0x215c5ec803f92b2) (w 0x12c3b0800303aa 0x141c4820f16a6 0x1360028563029e 0xbcc026821b0069)) (q (w 0x3840c24035800a 0x154c2e2814f032e 0x1360028003099e 0xd602684c70069) (w 0xac26789f7062d 0xc3138035000a 0x14e5f38a8e809b 0xc5c4fb867b0da6))))) (q (q (q (q (w 0x13402584cf0c4e 0x13626380350006 0x19a436082af0dc5 0x2bec51d405b8c56) (w 0x19ec31c87230e86 0x189c18b80730056 0x131c2678005045a 0x3aa01ac035009a)) (q (w 0x1b4a026c62b086e 0x2cdc0f28755008a 0x16a022c00308ca 0x16e36086e30a96) (w 0x189c00184cf13ee 0x46a03dc0050056 0x22e0158083800a 0x18d4395803b0e91))) (q (q (w 0x23e59b829702ea 0x1b2c314803b0db1 0x2e24395803a813f 0x27c047854b0576) (w 0x23e03b8b37017e 0x239203dc4c700f5 0x1c6c14d820d0aea 0x27e001808f0c5e)) (q (w 0x27c33382430ced 0x12c3b08b530006 0xc313805b00f6 0xed203dc4cf006a) (w 0x8240ae86870b9e 0x28ec36f804708d6 0x1b8c0018005045a 0x131c04586de808f)))) (q (q (q (w 0x18ac37180470a92 0x133c002822d0cd2 0xea023c62700f6 0x16f408286210ca2) (w 0x1dc05f82410396 0x71c0018005045a 0x1cc04c408b800a 0x1ec31380470116)) (q (w 0x1c40004035806a 0xc02f8464808f 0xb441db850c80f7 0x10dc045cb3f0842) (w 0x1403d87ef029a 0x1b0433480c3006a 0x266001862b0dba 0x26402584c90099))) (q (q (w 0xa04cc6270cd2 0x10da045c0050116 0x6fc3e3808b0992 0x1b9404c86ed0ad2) (w 0x189c36e8669006a 0xaa02dc00300b6 0xc002814d022a 0x83c09280268133)) (q (w 0x140df801700ba 0x17e02f82c0813f 0xc2648b19016d 0x1194027820f0096) (w 0x1c52051c04b0006 0x27c05189f70992 0x16c3138003006a 0x14039802a813f))))))) (q (q (q (q (q (q (w 0x2a6002813e8147 0x79a058c4c90145 0x153453386c7014a 0x27c2c880b10096) (w 0x27e02d86270006 0xc3c2f6821f0679 0x2c631380b0814b 0x294c14c40b580b6)) (q (w 0x3041048b96816f 0x27c2fd850900f6 0x16c04c8005006a 0xa0a03dc005004e) (w 0x1ec31786c71352 0x29f203dc09f0006 0x16c03d87990132 0x30c07a407b813e))) (q (q (w 0x2661728003011e 0x2e2401380c3011d 0x23e00280030132 0x23c04cca7d00c1) (w 0x16c313803500f6 0x83c01f407b813e 0x12c0018465009e 0x1b1a01fcb530ec2)) (q (w 0x1d845a9803f0036 0xd4001809f00f6 0x1a0401d8a428037 0x2e5a01dc6730cc2) (w 0x142400b8399029e 0x6fc00285fb08fa 0x19dc0ba81cd0182 0xc01a803b016a)))) (q (q (q (w 0x16c333866f0c4e 0x75201fc01b0c46 0x13e0028003029a 0xc5118adf0055) (w 0x1a04264807b800a 0x1f7c2a58677009e 0x199c3378035007e 0x74201fc01b00b6)) (q (w 0xec33d803d00be 0xfc3b087c913ee 0x6c311866f0cce 0xc01a862700b6) (w 0xee0f486ec8037 0x2dec0e9403f8dca 0xd404a801a80b7 0x13240a68a7680bf))) (q (q (w 0x14116808b086e 0x13426486e2811f 0x23c026c6df0a92 0x23e02f86270036) (w 0xac04aca050799 0x55204fc0050442 0x145c2618a0512d6 0x13245da40b5845a)) (q (w 0x27c05a8793017f 0x1400d808f00e6 0x19ea047c05f0c4e 0x2d5c04fc9f70992) (w 0x17c3138003009e 0x752027c08f0cd2 0x13c0d787db0992 0x17c0028003011e))))) (q (q (q (q (w 0x280c11083cc809f 0x8b401a808b086e 0x22e00d8627000a 0x55c0d985cf0765) (w 0x158429985ab036a 0xc2e28a050a5e 0x17ec0fc408f800a 0x1cc015808f0162)) (q (w 0x13c11080350116 0x22e00d8627000a 0x136045804d00bd 0x2e9c047c1050b79) (w 0x1cc045804f02aa 0x189c002822d009a 0x23c4ce40b18036 0x17c05884c90482))) (q (q (w 0x189c002804f038e 0x136026808b0036 0x1ee002807b0459 0x71c03d82210129) (w 0x2b7c33d407b800a 0x1ec0d784c91446 0x13c0e3804d0cd2 0x8b401a800300be)) (q (w 0x1a4a00dc0050036 0x1a2437540358812 0x13e268801a809b 0x18e43aa8be70541) (w 0x2bc375405f8da6 0x27dc31586c10dc6 0x135400d407b8096 0x1b040f786e28117)))) (q (q (q (w 0x1400d833b045a 0x17ec261852a811f 0x256002804f0116 0x27dc315804d0dc5) (w 0xac04580950006 0x13600d84cb000a 0x9bc14983b70b4d 0x5f4089858307be)) (q (w 0x13c2fd80890986 0x6c19d822d0116 0x1ec02f4089800a 0x12c001808b0112) (w 0x6c19d822d009a 0x132c00d404d800a 0xa6a026c627009a 0x17e00189f7169a))) (q (q (w 0x6f424e407b8a9a 0xb9c27383130696 0xf345108485030e 0xcec116820904fe) (w 0x23a044c043000a 0x23e02686e50222 0x1ec369806d0641 0x2240258b53011e)) (q (w 0x8b4001804f0bf6 0x134002801b0676 0x1ee00d84cb0116 0x30c04582a70dc5) (w 0x19a431586c10fde 0xcec116807b0006 0x502047c0050036 0x22c026804f0bf6)))))) (q (q (q (q (q (w 0xa6a04ac00500f6 0x1e6400180af853e 0xb94002833b045a 0x13404a804b009e) (w 0x1ec0458799011e 0x1400d833b045a 0x8c45b85cc809f 0x6fc5bd80430412)) (q (w 0x5d40e680c10ec2 0x1e6402786670cee 0x8b4001807b0116 0x134002801b0676) (w 0xc04388401b8c4e 0x19fa011c0030cee 0x122c295404d8506 0x18f2027c1650b02))) (q (q (w 0x14640ba80bd009a 0xc1048023009e 0x53c3cc84c70056 0xbc00284cf02ca) (w 0x95436b404d8036 0xbc02686c70c52 0x133c0a784c70056 0x136002801b02ca)) (q (w 0x6dc22e849904f1 0xc1406f84e7115a 0xf743ba83a9116a 0x28840a38b970262) (w 0x1b6c02082090212 0x50c14e802f014a 0x2a41a484db0006 0x1400d84c902ca)))) (q (q (q (w 0x139c049404f809a 0xd8c09888b500ce 0x288401e8377090a 0x14ac1e68109028e) (w 0x2940208209004e 0x594284827f005e 0x6c0c0808d053a 0x13c4dc85fb000a)) (q (w 0x9fa020c04d0006 0x28845468417092e 0x6c01785e70a52 0x2542026c0050412) (w 0x1341db81870be6 0x1c62026c0050412 0x1e6422784610106 0x7c212800302ea))) (q (q (w 0xbc10484ed0046 0x131c01584cf0082 0x9c02680050036 0x13600d802f000a) (w 0x13e1de82370d25 0x239430781491749 0x13c38a8a4d00aa 0x2d4c0df804b000a)) (q (w 0x682027c01b005e 0x18d403b869907de 0xc027862f0c72 0xbc5a981bf0096) (w 0x204450e404f8036 0x28ec36740558c46 0x15402786c70c52 0x1d840258041098e))))) (q (q (q (q (w 0x6c017804d16a6 0x74001404d899e 0x13240ff802a803b 0x13e002800300ee) (w 0x153423280811699 0xbc001804f0096 0x6c264804d0082 0x28841b5864c809f)) (q (w 0x29436d8209020a 0x13400d802f000a 0xbc07380410e36 0x13402083a30036) (w 0x140ff404f809e 0xbc073800300ee 0x18bc14c86390036 0x13240268041009e))) (q (q (w 0x8243eb8a20809f 0x1400d802f0db6 0xbc024866f009a 0x19ec33786230036) (w 0x9c02540498992 0x1b4c002835301d6 0x12402786c70c52 0x12600d802f0992)) (q (w 0x82429585611441 0x14027c27f005e 0x6c02680490bf6 0x119401a80b880ab) (w 0xbc02a804b16a6 0x12402680410036 0x13c00d40358006 0x1d22027c5fb000a)))) (q (q (q (w 0xd404c4055877e 0x134020801b005e 0x13c19140358092 0x104017803500da) (w 0xd6026801b0092 0x2dec00d802f01e5 0x1340208049006a 0x6fc05b8016806b)) (q (w 0x13e00d802f0f32 0x104027806d08c9 0x1243cc8003009a 0x18400d802f006a) (w 0x1243cc804d0082 0x57c00d802f006a 0x13401a80490f32 0xd600d802f0082))) (q (q (w 0x17ec044404189aa 0x12600d816509a2 0x1e640018ab9047d 0x83c0bb802f009b) (w 0x142410480630182 0x1400d81650bf6 0x82451083b7002e 0xbc0b285fb04fe)) (q (w 0x10402483490a32 0xd400284d10996 0xbc048404f8036 0x6c01a8049009e) (w 0x4340cf404f8082 0x1b5a030c01b0006 0xedc02786cf0aaa 0x146403084df1442)))))))) (q (q (q (q (q (q (q (w 0x17ec13f80490692 0x59426884cb0056 0xd400d802f000a 0x83c4ac40498082) (w 0x83c4498054809f 0x2dec00b82990186 0x12402080030b22 0x6fc030c03509a2)) (q (w 0x1ee0448b5280cf 0x13442fd802f00ce 0xb94020801b006a 0x6c01a84d1005e) (w 0x13442fd807b0092 0x10401a801b005e 0xbc020809100cf 0x1a030c0610036))) (q (q (w 0x1344036407b8bba 0xbc0248061006a 0x19c3cc81bf0036 0xd600d802f0082) (w 0x2e3c5d880050291 0x14d200dc01b006a 0x1413283ab0966 0x6c00280d30036)) (q (w 0xfbc34c8396806b 0x134418e84ed0083 0xf5410480f90056 0x126002801b018a) (w 0x19ea030c1f70db9 0xdb417f405380a6 0xc17a86dd0016 0x133c005c0030312)))) (q (q (q (w 0x178c155869880cf 0x19bc1698b150856 0x19c33986810cee 0x12c001800508f6) (w 0x133c01a804916a6 0x103c0238b1480cf 0x32c067866f16ba 0x1403380cd0826)) (q (w 0x12c267800308f6 0x14c00140478092 0x124025804700a7 0x299c04e4047899e) (w 0xc02386d90da6 0x6a01ac4d1006a 0x131c01a404784be 0x10418e4035808e))) (q (q (w 0x1410484ed0a52 0x35c2c683b48083 0x12600f8015084a 0x4d41e983150596) (w 0x28427680230082 0x6c00282090056 0x133c00180350f32 0x14c005815880cf)) (q (w 0x133c3cc80670096 0x299418f400b806a 0x9c36386cf14ce 0x133c00280030016) (w 0x1a005c4c709a2 0x21c12d82510aa6 0xd4005846b0b8a 0x1e00d8005099e))))) (q (q (q (q (w 0x2542005c0610dcd 0x284020813507fe 0x6c00282090056 0x299c532840e806b) (w 0xa029c6c70d9e 0x33400e40618536 0x88c17a84ac803b 0x13443b8811f0006)) (q (w 0xb0a033c007099e 0x4b40038067098e 0x66c0534067800e 0x133c08280030502) (w 0x19dc0ba80db041e 0x2c52036c4cf0006 0x1d403680cb0002 0xb0c5ae840f00e2))) (q (q (w 0x19dc334811f08f6 0x2b40018065099e 0x2282000c005000e 0x4257826d04ca) (w 0x2b400d84d10446 0x603380071106 0x14641b684250795 0xc567818d162a)) (q (w 0x1834107854d000a 0x5d433484d10446 0xc03284cf0cee 0x47c00082f10776) (w 0x170a000c067000e 0x6c00280d101aa 0x140c128817080cf 0x5e40d581a500ce)))) (q (q (q (w 0x2b4000801b000a 0xffc2af4001800e 0x6c00280ab052a 0x2c0e781ea800f) (w 0x6c00386ed0ad2 0x2e26480010dca 0x414002801900d5 0x1b94003803a8033)) (q (w 0x2c00c87c70002 0x12c06680da8017 0x130c292852b041e 0x5d400085fb000a) (w 0x1b9401d80030dc6 0x8ca01dc9e30002 0xf40be83ab07b2 0x1b6002851d0036))) (q (q (w 0x304066830f0095 0x2e005803a80e3 0x1c6a01dc3010005 0x1c4c1448ba51052) (w 0x73c104802b0076 0x1d6003801b000a 0x12c2a6829f037d 0x190a03ac4c900ea)) (q (w 0x1de03b8699024e 0x2d3403b84d50745 0x153414d80070006 0x1d400c804b0006) (w 0x1c402740198992 0x14940be8113010a 0x101a027c5fb000a 0x1c608c895b0652)))))) (q (q (q (q (q (w 0x6c0628209025e 0x1d60fe80050176 0x5d403a82fb0095 0x164400b8055041e) (w 0x6402780030bf6 0xf34038848480eb 0x6c062820901f2 0xc8c038c0050176)) (q (w 0x6402785fb00ea 0xe8c234871a80eb 0xc3404b835b16a2 0x22f4168851907de) (w 0x1434295806b082e 0xc00d83d50412 0x1ae00285fb0176 0x4140358b5300bd))) (q (q (w 0x13e00c804f00ea 0x1c408283f70909 0x17ec00d80c5079a 0x741d1405f800a) (w 0x2d4c26581bf00aa 0x13c036805f0096 0x400580190bf6 0xc0f28b368017)) (q (w 0x6636084c90da6 0x3ec01689390295 0xf6416e80370306 0x10c0c780210a3e) (w 0x45411288150d8e 0x1b64292817d0226 0x6c00186470516 0x17ec05d86d10d82)))) (q (q (q (w 0x7636980050002 0x7417284030abd 0x140138b530002 0xf6423885b4803b) (w 0x6c002817d0466 0x17ec5a9801d05ca 0x1400580270032 0x2b7c337400b8002)) (q (w 0xc8451187c9039e 0x19ec0038b7b0d02 0x2c33480030036 0xa003c4c90002) (w 0x28d200cc67b026e 0x152c00c815f007a 0x2c33380070cee 0x10c36e40078002))) (q (q (w 0x17410484790076 0x261a005c01b000a 0x2c02583bb0816 0x1fbc0df86e70dd6) (w 0x27dc02287148017 0x135406685910006 0x6600580a30096 0x6403089f7170d)) (q (w 0x2e00380030016 0x9c02584d5022d 0x2c00386d7000a 0x304031400b8992) (w 0x83c3cc89588033 0x42fd8005079a 0x1428482090032 0x2c00380010bf6))))) (q (q (q (q (w 0x83c066804c8033 0x5c1078b41002e 0x640258799037e 0x66003800b0002) (w 0x13c42e3857d04b1 0xdb422f837706c6 0x4a401c858b0c12 0x1b3c3e786d70d82)) (q (w 0x12c00380530a2a 0x17ec0018019004e 0x5c23180050016 0x2c36781a90002) (w 0x6400280270096 0x1b040398050803b 0xfa00cc01d0032 0x12c1728003015e))) (q (q (w 0x17ec00280190282 0x1c00587990002 0x2d1404f80028017 0x199c0018017041e) (w 0x1f7433480010582 0x1c005867f0cce 0x3640198502800f 0x2e00282210036)) (q (w 0x66375853f0dbd 0x1e4c00c8073017d 0x9cc42b80470016 0x1e00380010006) (w 0x100c16f81991101 0xc0a881050017 0x1c4418001015a 0x400580028033)))) (q (q (q (w 0x1c05681051106 0xc00c88568017 0x1c08f80650a9a 0x64005805a8033) (w 0x1c08f800100ca 0x3c441980668017 0x5bc0b981d90a06 0x6c00280030392)) (q (w 0x6b422d40198336 0xc2d581b50b5a 0x1a400281790036 0x220c00581790032) (w 0x14003811d015a 0x121413c40018002 0x15a003c0050606 0x2e0008165000a))) (q (q (w 0x82400589bf000d 0x14267801b0db6 0xd2003c00102ca 0x40b28011098e) (w 0x35c2424019800e 0x82400583cd00c6 0x59400285090036 0x64005c5fb0002)) (q (w 0x13540054007800e 0x6a003c00709a2 0x32005c00104d6 0x3600281090bb6) (w 0x3400a816300f5 0x14001826711fe 0x6600d8001028a 0x4244fd82670019))))))) (q (q (q (q (q (w 0x6c0008005002a 0x1c0058018801b 0x2e3200cc4cf0db6 0x16445bd8b4d060e) (w 0x1643e2401d8006 0x56c084801d037e 0x6c1048141137e 0x1b6c0148007005e)) (q (w 0xee40018863099e 0x1400084c90032 0x3945c6401d8016 0x1c0df83a301da) (w 0x401787970096 0x840f480fe8043 0x64005801d0f2e 0x401784cf0052))) (q (q (w 0xcbc4a84019800e 0x1042738031026a 0x131c276802b002a 0x1400882090142) (w 0x40a28019000e 0x148200ac00b0036 0x26c000401d800a 0x7400640218036)) (q (w 0xcaa006c9190042 0x1b4c36b86cf0f9e 0x69413c820f1632 0x4017804b0f32) (w 0x2cf45b585f6803b 0x7401081230d0a 0x41c000802f0096 0x2c00a800d0212)))) (q (q (q (w 0xc92006c0070032 0x19dc33f867b1022 0x643cc80030cce 0x3400ec001005e) (w 0xbc00a804b0016 0x6c0a289af0002 0xbc063400d8002 0x1e640df80070002)) (q (w 0x17ec00581410096 0x3400ac0050032 0x36000802f000e 0x8a010c99900dd) (w 0x28401584ed0092 0x1400880270412 0x1e6400180070036 0x401780190016))) (q (q (w 0x7d402c87108023 0x334059810506da 0xee43cc88630042 0x40178003001a) (w 0x1f400e80790032 0x44025800b000e 0x64000802f001a 0x69413383608007)) (q (w 0x21944af8881043a 0x3400d80050006 0x1c00a84c70002 0x7a001c001005e) (w 0x14268800b0b6e 0x160018043000e 0xa006c4d50005 0xeec2c5401189a2))))) (q (q (q (q (w 0x1545a680ed08c2 0x1e5c0258007037e 0x14000802f0016 0xa000c00d0022) (w 0xae4000c0010996 0x1600480008007 0x2003c2b70001 0x3c00040098566)) (q (w 0x3600980008017 0xbfa007c2b50001 0x1c1f68105047a 0x3c005800d000a) (w 0x19b42f086f10912 0x40058005001a 0x1b12009c3370023 0x150c2a5801589ea))) (q (q (w 0x660008003000e 0x1c7c1f7823d09c9 0x4138812f0f82 0x3c005800d000a) (w 0x17843788353037e 0x19b400986fb0032 0x1400580010022 0x18142864005801a)) (q (w 0xfbc263800b804a 0x1bd408f80050f82 0x164447b80010012 0x5c10782730d8a) (w 0x43368005098e 0x15342a28014801b 0xe00180070002 0x1400c84c90df5)))) (q (q (w 0x1600681bf0002 0x1f0426883ef0015 0x1400486f5023e 0x134400240078002) (w 0x6426a86fa8013 0x40028007037e 0x2414f86c4800f 0x6fc002800100fe)) (w 0x400380030cda 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h48 h79 h92 h93 h94 h95 h109 h111 h112 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577227 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1223,(R u109 Z2364 109),Z3896⟩,⟨Z345,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2709,(R Z3980 u79 79)⟩,⟨(R u93 Z652 93),(R u98 Z1837 98),(R Z2934 u185 185),Z4096⟩,⟨Z963,(R u34 Z2122 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z963⟩⟩,⟨⟨(R u65 Z125 65),(R u93 Z1274 93),(R (R u48 Z2460 48) u176 176),Z3918⟩,⟨(R u65 Z437 65),(R (R Z1629 u28 28) u160 160),Z2753,Z4015⟩,⟨Z780,(R u34 Z1910 34),Z2989,Z4119⟩,⟨Z1052,(R Z2193 u171 171),(R u63 Z3266 63),Z1052⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1364 u28 28) u155 155),(R u98 (R u82 Z2586 82) 98),(R Z3940 u79 79)⟩,⟨Z512,(R u98 Z1732 98),Z2801,Z4035⟩,⟨Z815,(R (R Z1983 u55 55) u167 167),(R u63 Z3025 63),Z4153⟩,⟨(R u82 Z1121 82),Z2233,Z3495,(R u82 Z1121 82)⟩⟩,⟨⟨Z288,(R u92 Z1432 92),Z2652,(R Z3961 u79 79)⟩,⟨(R Z560 u79 79),Z1781,(R (R Z2881 u55 55) u184 184),Z4072⟩,⟨(R u82 Z902 82),Z2044,(R u92 Z3113 92),(R u82 Z902 82)⟩,⟨Z1189,(R u109 Z2309 109),Z3765,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1228,(R u63 (R u48 Z2388 48) 63),Z3901⟩,⟨Z353,Z1516,(R (R Z2722 u55 55) u181 181),Z3992⟩,⟨(R u109 (R u93 Z664 93) 109),(R u98 Z1841 98),Z2947,Z4102⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),(R u63 Z3232 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2512,Z3923⟩,⟨(R u65 Z447 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2778,Z4020⟩,⟨Z785,(R u98 Z1936 98),Z2995,Z4123⟩,⟨(R u93 Z1064 93),Z2205,(R u63 (R u48 Z3270 48) 63),(R u93 Z1064 93)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1370 92),Z2609,Z3946⟩,⟨Z524,(R u98 Z1739 98),(R u127 (R u119 Z2837 119) 127),Z4039⟩,⟨(R (R Z826 u79 79) u112 112),(R u119 Z2000 119),(R u63 Z3035 63),Z4157⟩,⟨(R (R Z1153 u55 55) u151 151),(R u48 Z2241 48),Z3559,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z300,(R u92 Z1438 92),Z2671,(R Z3966 u79 79)⟩,⟨Z565,Z1792,(R u119 Z2886 119),Z4076⟩,⟨(R u82 Z909 82),(R Z2061 u112 112),(R u63 Z3126 63),(R u82 Z909 82)⟩,⟨Z1197,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3799,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1239,(R u63 Z2401 63),Z3907⟩,⟨Z401,(R u63 Z1562 63),Z2732,Z4005⟩,⟨(R Z718 u94 94),(R Z1877 u45 45),(R (R Z2960 u123 123) u125 125),Z4108⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2154 98),(R u63 Z3237 63),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z172,(R u92 (R u82 Z1316 82) 92),Z2538,Z3929⟩,⟨Z455,(R u34 (R u1 Z1669 1) 34),Z2787,Z4026⟩,⟨(R u48 Z790 48),(R u98 Z1943 98),Z3004,Z4144⟩,⟨(R u18 Z1081 18),(R (R Z2219 u111 111) u123 123),(R u63 (R u48 Z3274 48) 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1423 92),(R (R Z2619 u55 55) u179 179),Z3953⟩,⟨Z541,Z1746,(R u127 (R u119 Z2846 119) 127),Z4045⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2016 48),Z3071,Z4161⟩,⟨(R u119 Z1168 119),Z2257,Z3633,(R u119 Z1168 119)⟩⟩,⟨⟨Z316,(R u92 Z1442 92),Z2690,(R Z3970 u79 79)⟩,⟨(R u92 Z599 92),(R u34 Z1803 34),(R Z2911 u128 128),Z4080⟩,⟨(R u82 (R Z916 u66 66) 82),Z2093,Z3183,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1211,(R u48 Z2341 48),Z3847,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1265,(R (R u48 Z2456 48) u176 176),Z3914⟩,⟨Z405,(R u63 Z1573 63),(R u119 Z2739 119),Z4010⟩,⟨(R Z722 u94 94),(R u109 Z1892 109),Z2965,Z4112⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),(R u63 Z3243 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z184,(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨Z497,(R u98 (R u65 Z1695 65) 98),Z2794,Z4030⟩,⟨(R u48 Z795 48),(R u98 Z1950 98),Z3017,Z4148⟩,⟨(R u82 Z1108 82),(R u48 Z2228 48),Z3328,(R u82 Z1108 82)⟩⟩,⟨⟨Z276,(R u92 Z1427 92),(R u119 Z2633 119),Z3957⟩,⟨Z548,Z1770,(R u127 (R u119 Z2852 119) 127),Z4049⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2025 48),(R (R Z3094 u28 28) u188 188),Z4165⟩,⟨Z1182,Z2269,Z3641,Z1182⟩⟩,⟨⟨Z329,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2699,(R Z3976 u79 79)⟩,⟨(R u92 Z611 92),(R u98 Z1827 98),Z2930,Z4091⟩,⟨Z948,(R u109 Z2103 109),(R Z3199 u190 190),Z948⟩,⟨Z1215,(R u48 Z2345 48),Z3856,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,(R u109 Z2365 109),(R Z3897 u79 79)⟩,⟨(R Z350 u79 79),Z1512,Z2710,Z3982⟩,⟨(R u109 Z653 109),(R u98 Z1838 98),(R Z2935 u185 185),Z4097⟩,⟨Z964,(R u34 Z2128 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z964⟩⟩,⟨⟨(R u65 Z126 65),Z1277,(R (R u48 Z2461 48) u176 176),(R Z3919 u79 79)⟩,⟨(R u65 Z440 65),(R Z1630 u160 160),Z2755,Z4016⟩,⟨(R u48 Z781 48),(R u34 Z1916 34),Z2990,Z4120⟩,⟨(R u93 Z1057 93),(R Z2195 u171 171),(R u63 (R u48 Z3267 48) 63),(R u93 Z1057 93)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1366 u28 28) u155 155),(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨Z518,(R u98 Z1735 98),Z2802,Z4036⟩,⟨Z817,(R (R Z1984 u55 55) u167 167),(R u63 Z3029 63),Z4154⟩,⟨(R Z1126 u94 94),(R u48 Z2235 48),Z3496,(R Z1126 u94 94)⟩⟩,⟨⟨Z293,(R u92 Z1433 92),Z2653,(R Z3962 u79 79)⟩,⟨(R Z561 u79 79),Z1782,(R (R Z2882 u55 55) u184 184),Z4073⟩,⟨(R u82 Z903 82),Z2053,(R u92 Z3117 92),(R u82 Z903 82)⟩,⟨Z1190,(R u109 Z2311 109),Z3773,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1229,(R u63 (R u48 Z2390 48) 63),Z3903⟩,⟨Z381,Z1520,(R u119 Z2727 119),Z3993⟩,⟨Z671,Z1850,Z2948,Z4103⟩,⟨(R u18 Z973 18),(R u98 Z2148 98),(R u63 Z3233 63),(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),Z2513,Z3925⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),Z2781,Z4021⟩,⟨(R u48 Z786 48),(R u98 Z1937 98),Z2997,Z4141⟩,⟨(R u93 Z1069 93),Z2211,(R u63 Z3271 63),(R u93 Z1069 93)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1375 92),Z2614,Z3948⟩,⟨Z528,(R u98 Z1740 98),(R u127 (R u119 Z2840 119) 127),Z4042⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2006 u111 111),(R u63 Z3036 63),Z4158⟩,⟨(R (R Z1154 u55 55) u151 151),(R u48 Z2242 48),Z3603,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z308,(R u92 Z1439 92),Z2673,(R Z3967 u79 79)⟩,⟨(R (R Z588 u28 28) u140 140),Z1793,(R u119 Z2889 119),Z4077⟩,⟨(R u82 Z910 82),(R Z2062 u112 112),(R u63 Z3135 63),(R u82 Z910 82)⟩,⟨Z1200,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3813,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1251,(R u63 Z2402 63),Z3911⟩,⟨Z402,(R u63 Z1563 63),Z2733,Z4006⟩,⟨Z719,(R u109 Z1880 109),(R (R Z2961 u123 123) u125 125),Z4109⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2157 98),(R u63 Z3239 63),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z173,(R u82 Z1322 82),Z2539,Z3933⟩,⟨Z471,(R u98 (R u65 Z1689 65) 98),Z2788,Z4027⟩,⟨(R u48 Z792 48),(R u98 Z1944 98),Z3013,Z4145⟩,⟨(R u18 Z1087 18),(R (R Z2221 u111 111) u123 123),Z3317,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1424 92),(R (R Z2620 u55 55) u179 179),Z3954⟩,⟨Z542,Z1751,(R u127 (R u119 Z2847 119) 127),Z4046⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2019 48),Z3085,Z4162⟩,⟨(R u119 Z1171 119),Z2258,Z3635,(R u119 Z1171 119)⟩⟩,⟨⟨Z317,(R u92 Z1444 92),Z2691,(R Z3973 u79 79)⟩,⟨(R u92 Z607 92),(R u34 Z1810 34),Z2912,Z4081⟩,⟨Z917,Z2094,Z3185,Z917⟩,⟨Z1212,(R u48 Z2342 48),Z3848,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u93 Z1267 93),(R (R u48 Z2457 48) u176 176),Z3915⟩,⟨(R u1 Z414 1),Z1606,(R u119 Z2742 119),Z4011⟩,⟨(R Z723 u94 94),(R u109 Z1893 109),Z2966,Z4113⟩,⟨Z1023,Z2170,(R u63 Z3246 63),Z1023⟩⟩,⟨⟨Z185,(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨Z498,(R u34 (R Z1729 u2 2) 34),Z2795,Z4031⟩,⟨(R u48 Z796 48),Z1958,(R u63 Z3019 63),Z4150⟩,⟨(R u82 Z1109 82),(R u48 Z2229 48),Z3488,(R u82 Z1109 82)⟩⟩,⟨⟨Z277,(R u92 Z1428 92),Z2636,Z3958⟩,⟨Z554,Z1777,(R u119 Z2855 119),Z4066⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2028 48),(R (R Z3096 u28 28) u188 188),Z4166⟩,⟨Z1184,(R Z2271 u112 112),Z3644,Z1184⟩⟩,⟨⟨Z330,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2700,(R Z3977 u79 79)⟩,⟨Z613,(R u98 Z1828 98),Z2931,Z4092⟩,⟨Z949,Z2106,(R Z3201 u190 190),Z949⟩,⟨Z1216,(R u109 Z2361 109),Z3866,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1225,Z2375,Z3899⟩,⟨(R Z351 u79 79),Z1513,Z2720,Z3984⟩,⟨(R u109 (R u93 Z654 93) 109),(R u98 Z1839 98),(R Z2938 u185 185),Z4098⟩,⟨Z965,(R u34 Z2131 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z965⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1280 93),Z2488,Z3921⟩,⟨(R u65 Z443 65),(R (R Z1631 u28 28) u160 160),Z2767,Z4017⟩,⟨Z783,(R u34 Z1922 34),Z2992,Z4121⟩,⟨(R u93 Z1058 93),(R Z2196 u171 171),(R u63 Z3268 63),(R u93 Z1058 93)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1367 u155 155),Z2594,Z3943⟩,⟨Z519,(R u98 Z1736 98),Z2805,Z4037⟩,⟨Z820,Z1985,(R u63 Z3030 63),Z4155⟩,⟨Z1129,(R u48 Z2236 48),Z3500,Z1129⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1436 92),Z2664,(R Z3963 u79 79)⟩,⟨(R Z563 u79 79),Z1789,(R (R Z2883 u55 55) u184 184),Z4074⟩,⟨(R u82 Z906 82),Z2056,(R (R Z3118 u123 123) u128 128),(R u82 Z906 82)⟩,⟨Z1191,(R u109 Z2320 109),Z3774,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1230,(R u63 (R u48 Z2392 48) 63),Z3905⟩,⟨Z394,(R Z1521 u29 29),(R u119 Z2729 119),Z3994⟩,⟨Z690,Z1852,Z2958,Z4106⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),(R u63 Z3235 63),(R u18 Z974 18)⟩⟩,⟨⟨Z139,(R u18 Z1305 18),Z2525,Z3927⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),Z2782,Z4022⟩,⟨(R u48 Z787 48),(R u98 Z1938 98),Z2998,Z4142⟩,⟨Z1072,(R (R Z2217 u111 111) u123 123),(R u63 (R u48 Z3272 48) 63),Z1072⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u179 179),Z3949⟩,⟨Z531,(R u98 Z1742 98),(R u127 (R u119 Z2841 119) 127),Z4043⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,(R u63 Z3037 63),Z4159⟩,⟨(R (R Z1155 u55 55) u151 151),Z2252,Z3613,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z309,(R u92 Z1440 92),Z2678,(R Z3968 u79 79)⟩,⟨(R (R Z590 u28 28) u140 140),Z1795,Z2897,Z4078⟩,⟨(R u82 Z912 82),Z2064,Z3177,(R u82 Z912 82)⟩,⟨Z1202,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3816,Z1202⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1260 u29 29),(R u48 Z2440 48),Z3912⟩,⟨Z403,(R u63 Z1571 63),Z2736,Z4008⟩,⟨(R Z720 u94 94),(R u109 Z1886 109),(R Z2963 u125 125),Z4110⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z2160 98),(R u63 Z3240 63),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z174,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨Z486,(R u98 (R u65 Z1692 65) 98),Z2789,Z4028⟩,⟨(R u48 Z793 48),(R u98 Z1948 98),Z3015,Z4146⟩,⟨(R u18 Z1089 18),(R (R Z2222 u111 111) u123 123),Z3324,(R u18 Z1089 18)⟩⟩,⟨⟨Z244,(R u92 Z1425 92),(R u119 Z2621 119),Z3955⟩,⟨Z546,Z1763,(R u127 (R u119 Z2849 119) 127),Z4047⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2020 48),(R Z3092 u188 188),Z4163⟩,⟨(R u119 Z1174 119),Z2259,Z3637,(R u119 Z1174 119)⟩⟩,⟨⟨Z319,(R u92 Z1446 92),Z2693,(R Z3974 u79 79)⟩,⟨(R u92 Z608 92),(R u34 Z1813 34),Z2918,Z4082⟩,⟨Z935,(R u109 Z2096 109),Z3187,Z935⟩,⟨Z1213,(R u48 Z2343 48),Z3854,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u93 Z1268 93),(R (R u48 Z2458 48) u176 176),Z3916⟩,⟨(R u1 Z420 1),Z1620,Z2745,Z4012⟩,⟨Z777,(R u109 Z1898 109),Z2977,Z4117⟩,⟨(R Z1048 u29 29),Z2178,(R (R u63 (R Z3247 u55 55) 63) u191 191),(R Z1048 u29 29)⟩⟩,⟨⟨(R Z191 u66 66),Z1341,(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨(R Z509 u66 66),(R u98 Z1730 98),Z2799,Z4032⟩,⟨(R u48 Z797 48),(R (R Z1979 u55 55) u167 167),(R u63 Z3023 63),Z4151⟩,⟨(R u82 Z1114 82),(R u48 Z2230 48),Z3489,(R u82 Z1114 82)⟩⟩,⟨⟨Z281,(R u92 Z1429 92),(R Z2644 u123 123),Z3959⟩,⟨Z558,Z1779,Z2859,Z4067⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2031 48),Z3111,Z4167⟩,⟨Z1186,(R Z2275 u112 112),Z3661,Z1186⟩⟩,⟨⟨Z332,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2705,(R Z3978 u79 79)⟩,⟨(R u93 Z650 93),(R u98 Z1829 98),Z2932,Z4094⟩,⟨Z951,(R u109 Z2109 109),Z3220,Z951⟩,⟨Z1217,(R u109 Z2362 109),Z3868,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1227,(R Z2381 u112 112),Z3900⟩,⟨(R Z352 u79 79),Z1515,(R (R Z2721 u55 55) u181 181),Z3988⟩,⟨(R u109 (R u93 Z663 93) 109),(R u98 Z1840 98),Z2946,Z4100⟩,⟨Z966,(R u34 Z2135 34),(R (R Z3228 u94 94) u125 125),Z966⟩⟩,⟨⟨(R u65 Z128 65),Z1285,Z2499,Z3922⟩,⟨(R u65 Z446 65),(R u92 Z1649 92),Z2768,Z4019⟩,⟨(R u48 Z784 48),(R u98 Z1932 98),Z2994,Z4122⟩,⟨(R u93 Z1063 93),Z2200,(R u63 Z3269 63),(R u93 Z1063 93)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1369 92),Z2604,Z3944⟩,⟨Z522,(R u98 Z1737 98),(R u127 (R u119 Z2834 119) 127),Z4038⟩,⟨(R (R Z825 u79 79) u112 112),(R u119 Z1990 119),(R u63 Z3031 63),Z4156⟩,⟨(R (R Z1151 u55 55) u151 151),(R u48 Z2240 48),Z3517,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1437 92),Z2670,(R Z3964 u79 79)⟩,⟨(R Z564 u79 79),Z1790,(R (R Z2884 u55 55) u184 184),Z4075⟩,⟨(R u82 Z907 82),(R Z2058 u112 112),(R u63 Z3125 63),(R u82 Z907 82)⟩,⟨Z1192,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3794,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1235,(R u63 Z2399 63),Z3906⟩,⟨Z400,(R u63 Z1560 63),(R u119 Z2730 119),Z3996⟩,⟨Z704,(R Z1874 u45 45),(R (R Z2959 u123 123) u125 125),Z4107⟩,⟨(R u18 Z983 18),(R u98 Z2152 98),(R u63 Z3236 63),(R u18 Z983 18)⟩⟩,⟨⟨Z141,(R u18 Z1306 18),Z2537,Z3928⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),Z2783,Z4023⟩,⟨Z789,(R u98 Z1942 98),Z3003,Z4143⟩,⟨Z1076,(R Z2218 u111 111),(R u63 Z3273 63),Z1076⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1421 92),(R (R Z2616 u55 55) u179 179),Z3950⟩,⟨Z532,(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2843 119) 127),Z4044⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2013 48),Z3042,Z4160⟩,⟨(R u119 Z1159 119),Z2253,Z3632,(R u119 Z1159 119)⟩⟩,⟨⟨Z310,(R u92 Z1441 92),Z2681,(R Z3969 u79 79)⟩,⟨(R u92 Z594 92),Z1796,Z2898,Z4079⟩,⟨(R u82 Z914 82),(R u109 Z2091 109),Z3182,(R u82 Z914 82)⟩,⟨Z1210,Z2329,Z3823,Z1210⟩⟩⟩,⟨⟨⟨Z88,(R u93 Z1262 93),(R u48 Z2448 48),Z3913⟩,⟨Z404,(R u63 Z1572 63),(R u119 Z2738 119),Z4009⟩,⟨(R Z721 u94 94),(R u109 Z1887 109),(R (R Z2964 u123 123) u125 125),Z4111⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2161 98),(R u63 Z3242 63),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z176,(R u92 (R u82 Z1328 82) 92),(R u34 (R u18 Z2557 18) 34),Z3935⟩,⟨Z489,(R u98 (R u65 Z1694 65) 98),Z2793,Z4029⟩,⟨Z794,(R u98 Z1949 98),Z3016,Z4147⟩,⟨(R u82 Z1103 82),Z2223,Z3327,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R u92 Z1426 92),(R u119 Z2632 119),Z3956⟩,⟨Z547,Z1768,(R u127 (R u119 Z2850 119) 127),Z4048⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,(R (R Z3093 u28 28) u188 188),Z4164⟩,⟨(R Z1176 u95 95),Z2265,Z3639,(R Z1176 u95 95)⟩⟩,⟨⟨Z320,(R u93 Z1490 93),Z2696,(R Z3975 u79 79)⟩,⟨(R u92 Z610 92),(R u98 Z1826 98),Z2919,Z4090⟩,⟨Z940,(R u109 Z2102 109),(R Z3198 u190 190),Z940⟩,⟨Z1214,(R u48 Z2344 48),Z3855,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u93 Z1273 93),(R (R u48 Z2459 48) u176 176),Z3917⟩,⟨(R u1 Z426 1),(R (R Z1628 u28 28) u160 160),(R Z2751 u125 125),Z4014⟩,⟨Z778,Z1901,Z2978,Z4118⟩,⟨(R u93 Z1051 93),(R Z2191 u171 171),(R u63 Z3265 63),(R u93 Z1051 93)⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1363 u28 28) u155 155),(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨(R Z510 u66 66),(R u98 Z1731 98),Z2800,Z4033⟩,⟨Z814,(R (R Z1982 u55 55) u167 167),(R u63 Z3024 63),Z4152⟩,⟨(R u82 Z1115 82),Z2231,Z3493,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,(R u92 Z1430 92),Z2647,Z3960⟩,⟨(R Z559 u79 79),Z1780,(R (R Z2880 u55 55) u184 184),Z4068⟩,⟨(R u82 Z901 82),Z2041,(R u92 Z3112 92),(R u82 Z901 82)⟩,⟨Z1187,(R u109 Z2307 109),Z3756,Z1187⟩⟩,⟨⟨Z333,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2708,(R Z3979 u79 79)⟩,⟨(R u109 Z651 109),(R u98 Z1836 98),(R Z2933 u185 185),Z4095⟩,⟨Z960,Z2114,(R (R Z3224 u125 125) u128 128),Z960⟩,⟨Z1222,(R u109 Z2363 109),Z3895,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16242221170) (lf 155655) (lf 155655)) (lf 1026919682631073954) (lf 15638012103) (lf 3227907)) (node (lf 3154255887) (lf 97318524477583) (lf 6241853525) (lf 3178821)) (node (lf 819742003734659206) (lf 3825655859) (lf 9298167940976408625308) (lf 3375485)) (node (lf 88521357615247) (lf 95509714816837451367415836) (lf 64329148424243) (lf 12215148598))) (node (node (lf 4764917767) (lf 7046766631) (lf 7315497035) (lf 3211543)) (node (lf 783713206245908618) (lf 4362477609) (lf 53332287234073) (lf 3293523)) (node (lf 50029859659795) (lf 1515577) (lf 860261) (lf 119856431841296)) (node (lf 35736342749201) (lf 139100905906333) (lf 1126033512673722546) (lf 100067235512366))) (node (node (lf 109962438189190) (lf 3959808043) (lf 183623408467982) (lf 3326245)) (node (lf 1812127763) (lf 32439284441139) (lf 53332555817037) (lf 3195235)) (node (lf 102815008776331) (lf 33539064422427) (lf 130857454813350) (lf 827416)) (node (lf 106113677910161) (lf 106115490054304) (lf 16443580601) (lf 15369420854))) (node (node (lf 13624500363) (lf 11611234445) (lf 123159329734800) (lf 3211577)) (node (lf 99516339626131) (lf 1482805) (lf 121510733455517) (lf 3441009)) (node (lf 85837127663781805736280076) (lf 1126003273486385306) (lf 8389500973) (lf 10603487262)) (node (lf 1368227) (lf 1876173) (lf 1711436585662906428) (lf 133053792796736)))) (node (node (node (lf 1204359) (lf 100617059377319) (lf 1663051) (lf 3482023)) (node (lf 2080497671) (lf 8781442908838841073806) (lf 14295916693) (lf 3293509)) (node (lf 84626873552489231146975240) (lf 3691405351) (lf 1585320401323032608) (lf 3506557)) (node (lf 87971601793174) (lf 139101174472891) (lf 138005152948451) (lf 12886237248))) (node (node (lf 10134560903) (lf 11879653543) (lf 13758980237) (lf 3522845)) (node (lf 82209907429036952849072136) (lf 97318524526737) (lf 1558296054712647706) (lf 3391835)) (node (lf 85231410240267290920763402) (lf 35737953542169) (lf 1908965) (lf 138548129792016)) (node (lf 35736342732825) (lf 1581121) (lf 13724904574675183108148) (lf 119858445107246))) (node (node (lf 5033287691) (lf 102815948431499) (lf 6510223433) (lf 3326247)) (node (lf 82814444134824463330082835) (lf 92487031301390908245950482) (lf 68725987057749) (lf 3178857)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 1908841) (lf 86871887822876)) (node (lf 123705863938193) (lf 614467) (lf 16376463544) (lf 12482797626))) (node (node (lf 95117487743115) (lf 15906250925) (lf 63228026183699) (lf 3506491)) (node (lf 17044108140563) (lf 4094107701) (lf 139103322218709) (lf 3539313)) (node (lf 121508719763613) (lf 35738222026797) (lf 138554371768492) (lf 102265185058846)) (node (lf 368675) (lf 1468213065706651654) (lf 139104664395965) (lf 16241279043)))) (node (node (node (lf 1335443) (lf 100617059360903) (lf 6107521035) (lf 3424519)) (node (lf 96216999387275) (lf 1450033) (lf 1098999269653364884) (lf 3260743)) (node (lf 17044376608779) (lf 101717107957927) (lf 15101296800) (lf 85771570872336)) (node (lf 1318945) (lf 139100906021037) (lf 134706483585203) (lf 14631067738))) (node (node (lf 11208417415) (lf 15637815465) (lf 15906611405) (lf 3473695)) (node (lf 114910844690577) (lf 106114751766673) (lf 121510733439131) (lf 3244381)) (node (lf 120407194837147) (lf 12416639157) (lf 15638225095) (lf 1335320)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 139104664576213) (lf 133052584837166))) (node (node (lf 9597722763) (lf 1417261) (lf 663569) (lf 3408175)) (node (lf 10403111059) (lf 133603213615283) (lf 68725987057693) (lf 3359083)) (node (lf 8043618172539944263818) (lf 138001394393259) (lf 7315480619) (lf 102265050841116)) (node (lf 1008894837821505680) (lf 630851) (lf 16980598971) (lf 15369453626))) (node (node (lf 112711552868493) (lf 8707709976289488486540) (lf 14295916691) (lf 3350935)) (node (lf 10256632912558071889926) (lf 12685058227) (lf 139103322218653) (lf 3211639)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 202317388120112) (lf 123155906297886)) (node (lf 10773348927599370633250) (lf 1646665) (lf 1139548160517701820) (lf 15369715802)))) (node (node (node (lf 1543626759) (lf 6715398561535624495238) (lf 13691871370) (lf 3490065)) (node (lf 96217938911371) (lf 4362477615) (lf 14094483606) (lf 3457359)) (node (lf 50029725442067) (lf 101167352135846) (lf 1859683) (lf 100065222246416)) (node (lf 53328528793629) (lf 106115557073053) (lf 1126034063570518226) (lf 16241279011))) (node (node (lf 22541666230281) (lf 8560118009301034123400) (lf 5436432399) (lf 3195173)) (node (lf 7674638256168252850316) (lf 864788446912544912) (lf 1126020867820175514) (lf 3473761)) (node (lf 120407060603019) (lf 12953526453) (lf 16040878279) (lf 12885426200)) (node (lf 53330676293649) (lf 106115557171361) (lf 16443416757) (lf 12214362166))) (node (node (lf 11476787339) (lf 7315267629) (lf 123709085556881) (lf 3162419)) (node (lf 14161240211) (lf 133603213598867) (lf 123709890977997) (lf 3539307)) (node (lf 51129237069837) (lf 138001260044443) (lf 199018181902378) (lf 123155772080156)) (node (lf 319523) (lf 1679561) (lf 2072701) (lf 119859653066816))) (node (node (lf 1140973579) (lf 1360113478899417102) (lf 133605361344659) (lf 3473729)) (node (lf 100615985488007) (lf 12416622741) (lf 8265136760400524181660) (lf 3342711)) (node (lf 1288047087694594062) (lf 35738221912093) (lf 7852679267) (lf 138549069316126)) (node (lf 1417385) (lf 7047159881) (lf 2048238) (lf 15369764960))))) (node (node (node (node (node (lf 548871) (lf 16912449637) (lf 548871) (lf 548871)) (lf 1368103) (lf 15638077641) (lf 3293443)) (node (lf 25840603750411) (lf 96218744414351) (lf 7852433429) (lf 3195205)) (node (lf 48929945346057) (lf 3825655847) (lf 1843297) (lf 3391869)) (node (lf 88521357582479) (lf 106115557187765) (lf 7718330451) (lf 12482723875))) (node (node (lf 4765048839) (lf 3825606697) (lf 7315628109) (lf 3424537)) (node (lf 783713206245908614) (lf 3288670225) (lf 1549287205720621080) (lf 3342675)) (node (lf 32437673615371) (lf 35737953558581) (lf 893029) (lf 123154966773776)) (node (lf 53328528793617) (lf 7084401006900703232156) (lf 2007157) (lf 102266258800686))) (node (node (lf 1138699) (lf 90067113590792198824411146) (lf 1712209) (lf 3162407)) (node (lf 3422773267) (lf 63225878454323) (lf 68725987057755) (lf 3260771)) (node (lf 120407194820747) (lf 1414163272303001642) (lf 127558517047462) (lf 1875992)) (node (lf 123705863954577) (lf 106115489988768) (lf 1999080) (lf 133053121708086))) (node (node (lf 7453250302387237781643) (lf 15906218155) (lf 123159329702032) (lf 3359035)) (node (lf 98966516703378) (lf 4094074931) (lf 139103053766861) (lf 3457393)) (node (lf 103914654638235) (lf 1126002723126591642) (lf 8389501005) (lf 10940039198)) (node (lf 1400995) (lf 1876181) (lf 1711436585126035516) (lf 138551351017536)))) (node (node (node (lf 1335431) (lf 11745435815) (lf 6107537483) (lf 3514795)) (node (lf 3154239495) (lf 1071953480082866318) (lf 16443482325) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 3691405335) (lf 1585320401054597152) (lf 3539325)) (node (lf 87971601793166) (lf 103916399665309) (lf 138005152948435) (lf 548899))) (node (node (lf 10134610055) (lf 12416524455) (lf 14832771277) (lf 3359007)) (node (lf 82209907429036952849055752) (lf 106114751783081) (lf 1558296054712582170) (lf 3473755)) (node (lf 87421711769747) (lf 35737953443865) (lf 1941733) (lf 10469212184)) (node (lf 53328528777241) (lf 35738221944865) (lf 16980549875) (lf 123156980039726))) (node (node (lf 2885902347) (lf 102816082649227) (lf 663625) (lf 3244331)) (node (lf 10134659219) (lf 102816619602099) (lf 53332555767837) (lf 3211625)) (node (lf 6862900449933387776138) (lf 103916399648939) (lf 1621353596925313064) (lf 10940022812)) (node (lf 123708011454621) (lf 680003) (lf 1900728) (lf 119859250413626))) (node (node (lf 95118293049483) (lf 12684992653) (lf 12470512450370236071954) (lf 3522875)) (node (lf 17044108140551) (lf 7852204085) (lf 123709890928797) (lf 3277173)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 130307430383788) (lf 105563719991326)) (node (lf 434211) (lf 1646791) (lf 1139548161054703836) (lf 16912449603)))) (node (node (node (lf 89070240874630) (lf 12282355879) (lf 614411) (lf 3326217)) (node (lf 87420906365063) (lf 3288719405) (lf 14161600663) (lf 3342663)) (node (lf 32437673631771) (lf 101717107957911) (lf 123709823778976) (lf 86871082516496)) (node (lf 18144022470681) (lf 139100906021021) (lf 138005018599635) (lf 15033172003))) (node (node (lf 13355901063) (lf 12416524425) (lf 14832738445) (lf 3490079)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 1126020867820241098) (lf 3318163)) (node (lf 102814874558611) (lf 106115288719529) (lf 16040927431) (lf 11677319192)) (node (lf 35736342700049) (lf 1441187618644951072) (lf 139104664576181) (lf 138550143057966))) (node (node (lf 10403029131) (lf 3288703019) (lf 6510223437) (lf 3457327)) (node (lf 12013723795) (lf 102816619585683) (lf 68725718556701) (lf 3391851)) (node (lf 8043618171440365453450) (lf 102816351084699) (lf 199018853187658) (lf 105563585773596)) (node (lf 1008911880453079196) (lf 696387) (lf 16846315739) (lf 133053390143546))) (node (node (lf 112711552966797) (lf 1433647) (lf 16309248211) (lf 3375425)) (node (lf 100615985488019) (lf 12148170901) (lf 139103053717661) (lf 3252619)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 202317387923504) (lf 10604027934)) (node (lf 1384611) (lf 5973286983) (lf 9335178535360133824700) (lf 133055537627226)))) (node (node (node (lf 2617368583) (lf 1384489) (lf 14631395466) (lf 3522833)) (node (lf 96217938911367) (lf 3288719377) (lf 1622166) (lf 3490127)) (node (lf 50029725442059) (lf 101167352135830) (lf 13060808269526108487714) (lf 102264245534736)) (node (lf 18144022437905) (lf 139101174472877) (lf 1126034063570518194) (lf 16241680498))) (node (node (lf 40133852274697) (lf 1400875) (lf 183623811153990) (lf 3227941)) (node (lf 7674638256168252833928) (lf 864788446912512144) (lf 1126020317460381850) (lf 3490145)) (node (lf 120409073885339) (lf 12953526441) (lf 16040878247) (lf 548888)) (node (lf 88521357631633) (lf 106115288670369) (lf 9298262528114529304756) (lf 119858981978166))) (node (node (lf 13624270987) (lf 7315365933) (lf 123709085524113) (lf 3309875)) (node (lf 14161436819) (lf 6863008549520194945170) (lf 139103322218715) (lf 3285391)) (node (lf 51131384602653) (lf 846779546229620890) (lf 1941613) (lf 15369207836)) (node (lf 352291) (lf 1745097) (lf 68726792364093) (lf 123158187999296))) (node (node (lf 1140973575) (lf 1360113478899384334) (lf 1089990970819895442) (lf 3506497)) (node (lf 10671546503) (lf 16443187381) (lf 9298167940976811344028) (lf 3449251)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 7852679251) (lf 11677319203)) (node (lf 1482921) (lf 5973286921) (lf 3162371) (lf 133055940280416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16913309820) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724216359) (lf 14027399305) (lf 3326211)) (node (lf 2080497675) (lf 792729753094504590) (lf 14832804051) (lf 3227973)) (node (lf 48932092846103) (lf 3825655831) (lf 1585320401323098192) (lf 3416479)) (node (lf 87421577519247) (lf 106115557187757) (lf 7718330419) (lf 12483584058))) (node (node (lf 79187223900077411688054791) (lf 7046832169) (lf 14027432139) (lf 3522841)) (node (lf 1187857) (lf 4362477585) (lf 1794139) (lf 3211609)) (node (lf 50029859659787) (lf 35737953558569) (lf 958565) (lf 15369109520)) (node (lf 53330676293663) (lf 9298010295745849426076) (lf 68727329415253) (lf 105564793733166))) (node (node (lf 1812062219) (lf 102816082665643) (lf 6510223437) (lf 3211559)) (node (lf 5570256915) (lf 63225878470707) (lf 53332555816989) (lf 3309923)) (node (lf 120409073901723) (lf 1414163272303001626) (lf 130857454583974) (lf 16241279000)) (node (lf 123708011454623) (lf 106115221553312) (lf 16376463544) (lf 138550679928886))) (node (node (lf 1155085) (lf 12685025453) (lf 1728595) (lf 3391803)) (node (lf 116560313360530) (lf 3557187605) (lf 121510733389981) (lf 3482023)) (node (lf 121506840682651) (lf 1548349) (lf 139104127393965) (lf 95668115193886)) (node (lf 1466531) (lf 125358554317000) (lf 139105067245789) (lf 14630469699)))) (node (node (node (lf 1204363) (lf 100616656707719) (lf 630859) (lf 3547567)) (node (lf 3154370575) (lf 1071953480082833550) (lf 14832803989) (lf 3162439)) (node (lf 1269787) (lf 3691307031) (lf 123709890896033) (lf 3383707)) (node (lf 87971601760398) (lf 139100906021045) (lf 138005152948403) (lf 1335363))) (node (node (lf 11208351879) (lf 12416589993) (lf 15906513101) (lf 3408159)) (node (lf 97316511015053) (lf 97318524493969) (lf 1558295504352788506) (lf 3490139)) (node (lf 87421711769739) (lf 11511025036863824265240) (lf 2007269) (lf 10603446296)) (node (lf 35736342732817) (lf 1441187618913452080) (lf 16443662549) (lf 11677769774))) (node (node (lf 5033385995) (lf 783720904639398026) (lf 794705) (lf 3309867)) (node (lf 12013707411) (lf 133602945179827) (lf 68725987057741) (lf 3309929)) (node (lf 8043492070650799079562) (lf 103916399648923) (lf 1908937) (lf 95667980976156)) (node (lf 123708011454609) (lf 811075) (lf 16980599027) (lf 123157785346106))) (node (node (lf 112710479093899) (lf 15906349229) (lf 14698586323) (lf 3277117)) (node (lf 30238650343447) (lf 4094074901) (lf 139103322218701) (lf 3342709)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 1958063) (lf 10603749406)) (node (lf 368681) (lf 13490512007) (lf 1139548161054703804) (lf 123159932829786)))) (node (node (node (lf 1105927) (lf 11745419399) (lf 120410282221707) (lf 3375377)) (node (lf 96216999387271) (lf 3288719401) (lf 1720518) (lf 3359055)) (node (lf 50029859676187) (lf 101717107859607) (lf 15101198496) (lf 10939924496)) (node (lf 18144022470673) (lf 106115557138589) (lf 138005018468531) (lf 15033720928))) (node (node (lf 13356032135) (lf 15637881001) (lf 15906480269) (lf 3522847)) (node (lf 7674566190327676371080) (lf 864788446912544936) (lf 990912328639266970) (lf 3375457)) (node (lf 120407060603027) (lf 12953526455) (lf 16040927399) (lf 12214255640)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 16980549845) (lf 102266795671606))) (node (node (lf 11476770955) (lf 4094009387) (lf 6510223433) (lf 3506479)) (node (lf 14161207443) (lf 133603213631667) (lf 105181121517887267174711324) (lf 3457387)) (node (lf 1286173) (lf 138001260109995) (lf 199018853187626) (lf 10469531676)) (node (lf 1008911880453079184) (lf 696393) (lf 16846315707) (lf 138550948364346))) (node (node (lf 918828891648401546) (lf 26941189349391) (lf 14698569875) (lf 3408193)) (node (lf 10671546515) (lf 16443154611) (lf 139103053652125) (lf 3277175)) (node (lf 1302559) (lf 68723570860061) (lf 202317119488048) (lf 15369224222)) (node (lf 1417379) (lf 7047028807) (lf 1139544861982818492) (lf 138553095848026)))) (node (node (node (lf 4764852231) (lf 3288670247) (lf 1679437) (lf 3424531)) (node (lf 711647915559436422) (lf 4362477613) (lf 14094483606) (lf 3539279)) (node (lf 50031738724379) (lf 101167352037526) (lf 133056209641634) (lf 105562780467216)) (node (lf 35736342749209) (lf 139101174472861) (lf 1126034063570387122) (lf 16912449571))) (node (node (lf 9740205152083120300038) (lf 3154485291) (lf 183623811153934) (lf 3260709)) (node (lf 1204243) (lf 864788446778294416) (lf 1810525) (lf 3514795)) (node (lf 102815008776339) (lf 864792845495992488) (lf 16040648871) (lf 14630469656)) (node (lf 106113677910173) (lf 869298094524989600) (lf 942135) (lf 123157516910646))) (node (node (lf 11476885643) (lf 11879686315) (lf 123159329734856) (lf 3326259)) (node (lf 29138736029715) (lf 8929043885775664726162) (lf 123709890977949) (lf 3375473)) (node (lf 51131384569869) (lf 1126003273486450858) (lf 1024109) (lf 133051376877596)) (node (lf 417827) (lf 1876169) (lf 1711436585663037532) (lf 12885729344))) (node (node (lf 25840603766799) (lf 1360112928808026126) (lf 1744981) (lf 3522881)) (node (lf 12282224791) (lf 16443220149) (lf 9298167940976811278492) (lf 3187075)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 7852679219) (lf 11678277678)) (node (lf 1482925) (lf 7047028745) (lf 3187075) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 138554706460786) (lf 1138823) (lf 1138823)) (lf 10846928731713944436742) (lf 15638012041) (lf 3350935)) (node (lf 25840603750407) (lf 1071953480082866342) (lf 16443416787) (lf 3260741)) (node (lf 48932092846089) (lf 30239992635415) (lf 1585320401323098144) (lf 3473789)) (node (lf 720663361889681550) (lf 106115557187741) (lf 7718199347) (lf 12885426211))) (node (node (lf 9597689991) (lf 7046897705) (lf 14832738507) (lf 3244315)) (node (lf 82209907429036952849072140) (lf 106114751783085) (lf 1558296054712647754) (lf 3359067)) (node (lf 50031738740763) (lf 35737953558553) (lf 1876195) (lf 133050571571216)) (node (lf 18143888220177) (lf 9298023808193998979228) (lf 68727329415221) (lf 11677491246))) (node (node (lf 2885804043) (lf 96218878664843) (lf 663629) (lf 3309863)) (node (lf 5570453523) (lf 63225878437907) (lf 68725718605853) (lf 3342691)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 130857051930790) (lf 16912449560)) (node (lf 106113677893777) (lf 581699) (lf 1999032) (lf 105565599039546))) (node (node (lf 86321394720907) (lf 11879686285) (lf 63228026200147) (lf 3473723)) (node (lf 1237015) (lf 7852171315) (lf 139103053766813) (lf 3506545)) (node (lf 121508719730843) (lf 35738222026805) (lf 138554371768524) (lf 100066161770526)) (node (lf 1859747) (lf 1630279) (lf 139104664527069) (lf 15033172035)))) (node (node (node (lf 1335435) (lf 12282306727) (lf 745547) (lf 3383707)) (node (lf 87420906365067) (lf 1071952929991475342) (lf 16443416725) (lf 3211591)) (node (lf 17044376608787) (lf 11437233557518980268054) (lf 15101296848) (lf 9663873040)) (node (lf 87421510402190) (lf 103916399599773) (lf 134706483716307) (lf 14630469667))) (node (node (lf 13355835527) (lf 11879653513) (lf 14027432077) (lf 3440927)) (node (lf 114909770817679) (lf 106114751783057) (lf 121510733439179) (lf 3539291)) (node (lf 102815008792731) (lf 106115288719541) (lf 16040927459) (lf 286744)) (node (lf 53328528777233) (lf 1441187618913452064) (lf 16443662517) (lf 15369355310))) (node (node (lf 5033517067) (lf 837764100167843978) (lf 6510223377) (lf 3359023)) (node (lf 14161191059) (lf 102816485367955) (lf 53332555702301) (lf 3342697)) (node (lf 8043618172539944263826) (lf 138001394393267) (lf 1908905) (lf 100066027552796)) (node (lf 864779649745649808) (lf 598083) (lf 16980599003) (lf 12483076154))) (node (node (lf 112710479126669) (lf 15906218125) (lf 16309199059) (lf 3326269)) (node (lf 30238650327047) (lf 12416622771) (lf 123709890863261) (lf 3162487)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 202317388120144) (lf 119857371365406)) (node (lf 434217) (lf 1630343) (lf 1139548161054572732) (lf 14630559834)))) (node (node (node (lf 4764803079) (lf 12282290311) (lf 14631403723) (lf 3457297)) (node (lf 96217938927759) (lf 35737416622097) (lf 1720470) (lf 3408207)) (node (lf 32437539397651) (lf 100617327796375) (lf 123709823778976) (lf 95667175669776)) (node (lf 35736342749213) (lf 139101174472885) (lf 133605898215603) (lf 1876131))) (node (node (lf 13745036271623) (lf 15637749897) (lf 8707854109071898132620) (lf 3178789)) (node (lf 7674638247921714299016) (lf 797232803100295312) (lf 1126020867820241050) (lf 3408225)) (node (lf 102814874558603) (lf 12416639145) (lf 15637995687) (lf 12482723864)) (node (lf 53330676293657) (lf 106115557171377) (lf 16980549813) (lf 105565330604086))) (node (node (lf 10403045515) (lf 4094042157) (lf 6510223377) (lf 3522863)) (node (lf 12013756563) (lf 133602945163411) (lf 123709890978005) (lf 3506539)) (node (lf 33537051025421) (lf 138001260109979) (lf 199018852991018) (lf 119857237147676)) (node (lf 1008911880453062800) (lf 11953940565911115726914) (lf 16846119099) (lf 12885450816))) (node (node (lf 1171471) (lf 1360113478899417126) (lf 16309182611) (lf 3440961)) (node (lf 12282159251) (lf 12685090997) (lf 9298167940976811344076) (lf 3309943)) (node (lf 1288047087694594070) (lf 68723839311925) (lf 1990771) (lf 133051511095326)) (node (lf 1482915) (lf 7047094345) (lf 2056431) (lf 15033213024)))) (node (node (node (lf 2617434119) (lf 3825541159) (lf 6241755211) (lf 3326229)) (node (lf 783705509597364358) (lf 3288702993) (lf 53332287332377) (lf 3277139)) (node (lf 32437673615379) (lf 100617260679318) (lf 827491) (lf 9664225296)) (node (lf 53328528793625) (lf 139100905971869) (lf 1099011914909499570) (lf 16912769148))) (node (node (lf 109960827576454) (lf 3959791659) (lf 183623811121166) (lf 3309861)) (node (lf 1812111379) (lf 1466419) (lf 53332555817045) (lf 3539297)) (node (lf 120407194820755) (lf 1531963) (lf 130857454813382) (lf 15033171992)) (node (lf 123705863954589) (lf 106115490054320) (lf 25099649078) (lf 12214640694))) (node (node (lf 13624369291) (lf 12684992683) (lf 114912656949392) (lf 3359031)) (node (lf 10182981059645553156114) (lf 8929061900174174208146) (lf 139103053766869) (lf 3408241)) (node (lf 85837127663781805736280084) (lf 1126003273486450842) (lf 893005) (lf 138548935098396)) (node (lf 811043) (lf 1745101) (lf 1711436585663037500) (lf 15369502784))) (node (node (lf 2080514063) (lf 97318524510375) (lf 5973385299) (lf 3547567)) (node (lf 12282159239) (lf 1499191) (lf 9298154428528259072156) (lf 3219847)) (node (lf 88521357615255) (lf 68723570810909) (lf 64329148555315) (lf 12214255651)) (node (lf 1876141) (lf 14027399367) (lf 3195139) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eaa404c4730929 0x1e92405c7230536 0x1c72406c29b054a 0x203e40687170532) (w 0x9e2408c44d0875 0x1c34315481380fa 0x5dc40bc673102b 0x206e38686729033)) (q (w 0x5da40ec8170761 0x183433e481f824e 0x19ea410c3b30cfb 0x208e31983b30c16) (w 0x193a412c1270f99 0x69428548278e1a 0x20ae40a86b49053 0x1c34331482d82f6))) (q (q (w 0x20be22b87128cc7 0x12ca418c81b0c9d 0x1c3436e483388e6 0x20de3068634906b) (w 0x1b9c30cc6bd0c31 0x20ee11d83609073 0xeca41ec8270db9 0x1b94318483f8532)) (q (w 0x6d428548418ca6 0x49c0bc484388ae 0x211e1208278908b 0x1c8a424c7650ed2) (w 0x4a425c1a50342 0x632426c1e505b2 0x1bf432c484f8386 0x19660f882c90c6e)))) (q (q (q (w 0xeb2428c0fd031d 0x21040bc485386da 0x67c076817a90ab 0x216617782da90af) (w 0x216e12f82630bd9 0x63242ec6630ce5 0x136c3f1485f838a 0x9ea430c7d90fb6)) (q (w 0x18c4431c6090ca6 0x84c2a0486582f6 0x21a62d5859c90cf 0x21ae1d8881702f5) (w 0x21b638187050d6d 0x1e7c3d980990025 0x21c6307870090df 0x19ec439c6bd0d75))) (q (q (w 0xec443bc50910eb 0x1a66372869890f3 0x195434dc6bd0d35 0x21f6415850890f7) (w 0x21fe38187050ce9 0x220609a81390025 0x1ad4441c70d0d4d 0x19a63058668910b)) (q (w 0x18b4443c7050cc9 0x19a633486ac9113 0x22063c288810f95 0x4dc3c8c7910025) (w 0x2206440813b0266 0x4a445c8830e01 0x1e24009488d8f3e 0x1e563ca80128f13))))) (q (q (q (q (w 0x1a2a3c2c7850025 0x223e32083d70c0e 0x224627684e907c9 0xe6c2f882690785) (w 0x225610982869127 0x194a44bc8750761 0x218c33c46538c12 0x183c327827a90c7)) (q (w 0x544006814e8c9f 0x5463cb8012829f 0x1c3432f479787ca 0x18ae41a862a8cbf) (w 0x22662ba860d0dd1 0x195a3c0c7810025 0x91c145489b8c1a 0x227e15383c2913b))) (q (q (w 0x84c18f48a18736 0x22962b685f89147 0x1c0a453c4e307c9 0x182c31947038e0a) (w 0x1ecc15382008c17 0x1eca319c8050f3e 0xf5a319c6330556 0x14b42f648a98d02)) (q (w 0x1e7c10048ab8a56 0x181c320479f900a 0x15c147460783e2 0xd7406b83110026) (w 0x62a320c24506c2 0x16ac2e348ad8132 0xefc12e835c915f 0x14b42cd48b1870a)))) (q (q (q (w 0x22d61c4835e9167 0x62c45bc05906c5 0x11d424b48b98282 0x7840f2831e9177) (w 0x50409e8790917b 0x2640c748bf828a 0x166a461c1411183 0x21c434a48c58b56)) (q (w 0x231e2e785f890e3 0x622464c8630761 0x1c3434a48cb827e 0x10fc467c6b5119b) (w 0x234e38286a891a3 0x18c246ac5ab0b85 0x236621f88d78d32 0x109c26c814f00c5))) (q (q (w 0x84c2b6854491b7 0x237e109828e91bb 0x23861b6836b0ebd 0x238e3ae836b0fa5) (w 0x23963a6837d0f65 0x4a473c82302f5 0x22f400948e98efa 0x1d6408a87ec917b)) (q (w 0x149c296859891d7 0x23be125828a91db 0x23c627a83a102e1 0xb7a479c471092d) (w 0xd7247ac2f50b1a 0x171247bc3830596 0x1b8a47cc5290a5a 0x23f62ba88fb8c12)))))) (q (q (q (q (q (w 0x1d643fe84c70fd9 0x1c3638686d091ff 0x24061ba8241068d 0x1b42481c8630765) (w 0x109c20c46d1906a 0xeba482c4b70976 0x1c34380490790fe 0x3ec07a80129213)) (q (w 0xbbc17b835e9217 0x243e42e8344921b 0x1bf42fd4911875e 0x7c400286371227) (w 0x245e120827c922b 0x246613c88310761 0x17ee2fe85fb0009 0x1e522fec7030dbd))) (q (q (w 0x974127491b827e 0x19943828650923b 0x247e42e83ae8ccb 0x20ea490c85d068d) (w 0x1834335483b86ca 0x19ae1ba87568c1b 0x1772491c6630e01 0x20d434a492589a2)) (q (w 0x1b8c30486788d2b 0x1b8e26f88a68c13 0x1b5241ac147096d 0x249e33388a78dca) (w 0x155a494c2290515 0x249c1a3492b8482 0x1c1436949278aae 0x20f641e82788da7)))) (q (q (q (w 0x178a496c1c50311 0x11cc25d492f8aba 0x15742b949318ba6 0x24d626c83e49267) (w 0xaf249bc3750ea5 0x9043e3493983fa 0x24f624283e49277 0x170c2e582fb0b75)) (q (w 0x24d626b8934927f 0xae615d81f90571 0x152415dc5a30b85 0x250e2a485ca9283) (w 0xbbc19e49458642 0x252611885ca928f 0xa3c12382bd045a 0x226432b494b851a))) (q (q (w 0x1cc639880128caf 0x22661e282f70785 0x183e30787010bc5 0xf5c00289130d01) (w 0xb6c17883c08d03 0x1214288491390b2 0x7cc009494d892e 0x170c296893e83e7)) (q (w 0x2546047818a929f 0x14424a9c2d5063d 0x217a4aac5150856 0xd8a4abc18b01a2) (w 0xd824acc5f705aa 0x7c24adc5f7070a 0x9941e0488f911e 0xd942f8495d878a))))) (q (q (q (q (w 0x23c0e1818a92bf 0x13ec1ef84fc92c3 0x13f622b850a89f7 0x125a373c6bd0dcd) (w 0x122c2cc496388e6 0x170c11a85c692cb 0x10ac21980b692cf 0x25ae157828a92d3)) (q (w 0x25b625d8427096d 0x1a02382c7050c59 0x1512208c40b0822 0xd1a340c40307fe) (w 0x17c20c496f9112 0xeba4b8c4b70966 0x72422f497386fa 0xf7c1ed850f0a22))) (q (q (w 0x183e30786a692eb 0x233c2824977894e 0x154a4bcc44d087a 0x1c14354497b8aba) (w 0x49c255881f0d53 0x103c08a84aa8e0b 0x1b5437286aa92fb 0x103c2ac84a70dab)) (q (w 0x4c123820092ff 0x142a4c0c2150416 0x260e0bc882b9056 0x17e24c2c11302ed) (w 0x17342f549878baa 0x2e401380409313 0x130c25540278176 0x24a6494828e9317)))) (q (q (q (w 0x1aea4c6c80f0765 0xb542cd46bb8dce 0x263e098818a8dcf 0x10ea4c8c19f0e65) (w 0xd824c9c50b119e 0x20ac0bb499586ca 0x265e226856e9057 0x1d324ccc39d0781)) (q (w 0x130c26287b30726 0x26764c887649337 0x1cca345c68b07ad 0x131c3a6499f836e) (w 0x268e0c8818a9343 0x269624a8033092d 0x14124d3c3750689 0x15ba4d4c56f0d76))) (q (q (w 0x113440889ab8d2a 0xd4019831c935b 0x26c619b85ca935f 0x14224d9c44d0ae5) (w 0x10b428749b5910a 0xc724dcc431136f 0x35418d49bb845a 0x150411585ca937b)) (q (w 0x83c2a049bf8a9e 0x1a1634283d69383 0x270e2b785fd0bb9 0x27163d283350639) (w 0x14224e3c5ab1311 0x242c4ce49c98d6a 0x49c1a4477d8efa 0x71447287a49217))))))) (q (q (q (q (q (q (w 0x143c28a84ef133b 0x14440df899c9397 0x1c5a4cec9cb0856 0x49c25549cb8392) (w 0x11444e58516939b 0x1a241eb49cb8886 0x273e0e289548d13 0x19fc073863502f5)) (q (w 0x274646785088c6b 0x68c03f89d3887a 0x234428549d5889e 0x1ab635e86ac91a3) (w 0x2622353c81b0d4d 0x248c2f046bd89be 0x1e940e687169037 0x276603f817893af))) (q (q (w 0xeca4edc3e7087d 0x23640bc49dd864e 0xcd42e348d980fe 0xb7e0f282de93bf) (w 0x16ea10cc1e10431 0x79c28e45bb8a5a 0xb760f282dc8a3b 0x932127c1e3049d)) (q (w 0x79416d424d83c6 0x15ae295856a85b7 0x15a22b3c52b0acd 0x79442c45698a56) (w 0x23d60f288f490b3 0x24724f0c3a9101d 0xf1c1f4491d83c6 0x152e290854a87d3)))) (q (q (q (w 0xb22292c5250b51 0xf2c23542c983ba 0x90e0ed824288d7 0x146a103c1d9040d) (w 0x1cc478451b83be 0x16a60f2891280e7 0x25d232cc1dd0cb1 0x78c4c048f189d6)) (q (w 0x236e27788da9227 0x1902208c3c90821 0x2644a5464183ea 0x180e30180049297) (w 0x12302c6050009 0x180400245ff8bfe 0x963088024800b 0x7c2064c61d0191))) (q (q (w 0x18e40f846018c6e 0x187631d81f08c23 0x7c231bc63d03e1 0x1a0c1eb41f18c7e) (w 0xf5e34383d68c73 0x16fa31dc6f50b7d 0x1bdc2df463d8de2 0x1a0e37c85be8c7f)) (q (w 0x188a2dfc6ef0b7d 0x1bec01246238df6 0x32637d80c8804b 0x186a30bc6e50c2d) (w 0x19fc312461b8cfe 0x18a633f86288c4b 0x190a33fc6fd0d19 0x1bf42df46438dfa))))) (q (q (q (q (w 0x1a1e37f86c08b7f 0x18422ffc6ff0bfd 0x1bfc31c46118dfe 0x1637980048c73) (w 0x1a1230ec6f30c39 0x1b6c36146858de6 0x1a4636d86908d1b 0xf5a31bc6db0c6d)) (q (w 0x1acc35043d78db6 0x180e35986028d43 0x184a344c6b30d11 0x19c430f46138ce2) (w 0x192633886488c3f 0x19ba32ec6710cb9 0x19c4302466f8ce2 0x7860f080128c0b))) (q (q (w 0x4a0fbc1f70025 0x78c00941e783ce 0x7960f2801283c7 0x4a0fac1f50025) (w 0x1d8c00946718f1a 0x1b063cd80128d67 0x4a361c74b0025 0x2c10040138e2a)) (q (w 0x3e00782008017 0x146a008c0110401 0x1472100c51f079a 0x10cc46d451b8a4e) (w 0x1b6e46986968a3b 0x2162372c11d134d 0x17342fc46ef8626 0x3c00581e48de3)))) (q (q (q (w 0x1bd602e824c8de7 0xd8c1af825f0499 0x1be600680d90def 0x15ca1a0c3410aad) (w 0xdb437dc3b10c12 0x1bfe24289648dfb 0x110438ac8d702f1 0x1d3403f81150e97)) (q (w 0x6440e681cb0e2e 0x1dc086818a8ec7 0x125429c85f88f1b 0x236e24286ff0f37) (w 0xf943cd85ad0b31 0x12b24b2c7af0f37 0x9b42b549758d52 0x11bc4b249818bde))) (q (q (w 0xd7a4b2c7af07ca 0xdec30349a7825e 0x178c44584aa93c7 0x27961ba84c7023a) (w 0x15744f288f10e99 0x174c3d4840f0f46 0x25942ea85cd0f66 0xf0a4b2c7af07ca)) (q (w 0x18241d849e78732 0x131c4be49e986da 0x27b647d857293d7 0x203c38389ef88a2) (w 0x26740e185e30e2e 0x26764aa85d9139e 0x26864aa81bf1342 0x178c03f837d13ad)))))) (q (q (q (q (q (w 0x220c41b870102f2 0x1d9408a897d0d5e 0x25540c8855d133a 0x2676277874d097a) (w 0x15cc3a681cb1019 0x233446986dd13d6 0x1d9403f843d0d2e 0x116438b855d1342)) (q (w 0x25544ce850f0886 0x14642a9480d881e 0x183c4be49a18e1a 0x17643a688e5098e) (w 0x203640689648c1f 0x16824e5c9cb0e99 0x181436349d78a32 0x16412649f18402))) (q (q (w 0xdf422886fa93e7 0x70c3d28717101e 0x177a4fac191038a 0x183c3d249f78bfa) (w 0x1814351460f8eca 0x4400588e893f3 0x1c5421e49fb801e 0x54a4fec07f0e2b)) (q (w 0x114438a49ff8012 0x11944eb4a0180fe 0x26dc4e349d7857e 0x259440687b309da) (w 0xb5c079831a901b 0x280e1c485f0936f 0x1d32419c4251065 0x143a4fac1bf13ea)))) (q (q (q (w 0x20ce26c85d31066 0x20364b2880d0f52 0xf0a4b2c3ef0939 0x281e1488a0586ca) (w 0x1042504c7030bc1 0xf9c21d441188d2 0x283644584a89417 0x103c2ee88710875)) (q (w 0x103c4bb48718aba 0x14cc2fc49778aba 0x47450685e0941f 0x3f43b24a0d86ea) (w 0x284e34c84409423 0xed6385867d0769 0x178437285810951 0x285640b83ae8b03))) (q (q (w 0x1a5421d4a1782ee 0x7343074a198ade 0x145438b860f8386 0x103c50c844308a2) (w 0xf9c2e185490aba 0x13a43d98485092a 0x122c26b87a909d6 0x125250dc7af07ca)) (q (w 0x39c24d4a0b9416 0x287e01681e0943b 0x632510c6890d99 0x3444744a238126) (w 0x23a2512c497134a 0x12cc25b80d100be 0x11b402fc497134a 0x1d9408989d8944f))))) (q (q (q (q (w 0x72c0e287170e9a 0x2832514c191039a 0x99415b4a0d898e 0x23a2515c3c50782) (w 0x177a516c143027e 0x15742b74a2f8e06 0x28ce50d85109463 0x161c2bd881b0dc9)) (q (w 0x1574307457b898e 0x286c287845f11e2 0x183e51987af07ca 0x16d440dc9810bd5) (w 0x286c30787b31303 0x28ce3d487af07ca 0x28d6204810d0971 0xf9450d8a271465))) (q (q (w 0x119424b4a338f5e 0x28e62d185c6946f 0x161c2564a3b8642 0x19cc3318883068a) (w 0x1e9408a836b075e 0x70c0e6874d0eca 0x20343d8845f11e2 0x286c288850f0322)) (q (w 0xc8420785d10f46 0x183c3d985b50b8e 0x161e51987af07ca 0x28e2307c5a31385) (w 0x4742c04a39866a 0x18242ba4581898e 0x15f42ef4a3d8766 0x18b44438703068a)))) (q (q (q (w 0x11b424b80e702ee 0x1d943d2811306fa 0x15740e181cd0e9a 0x20343d8845f11e2) (w 0x175c3d181910a1e 0x286c3d783e50a22 0x161c3d485cf0f66 0xc542a045879466)) (q (w 0x45426384a89437 0xf9c23284949467 0x27ea520c4a7147f 0x290421d49fb8f5e) (w 0x129a521c8cd1106 0x266c2f84a45881e 0x741f4499b897a 0x113421e8811148f))) (q (q (w 0x292e10185409493 0x11400e86050d25 0x204421e8a4908d2 0x292622684a70956) (w 0x13ce27984f507c9 0xeba27ac67d0d39 0x15742ee4a4d836e 0x29065208810949f)) (q (w 0x126c24a80d508f5 0x294e23284a894a3 0x1b1252ac3eb0a7d 0x314100846b0d42) (w 0x1c344c584a70aa6 0x1a862ee87011106 0x1b1621e8a470875 0x11400e80c513e1)))))))) (q (q (q (q (q (q (q (w 0x10f425584a70aa6 0x291e2d9859a93e3 0x10ec02480190c09 0x71c1e14a57887e) (w 0x1a1435884d494b3 0x11d409c88e889ab 0x3a342c4b30972 0x3fc4b246b1872a)) (q (w 0x296e23a88e892cb 0x17e2e9847300bd 0x125252ec6070d9d 0x10042a04a5f87d6) (w 0xe441264a618a8e 0x25644c34a6386c6 0x29961c4836092b3 0xb72533c3ef0935))) (q (q (w 0x29a61b1836105e2 0xd82535c87d02ed 0x36c37c4a6d826e 0xd7c12e86f48df3) (w 0x29c6407893294df 0x29ce1ed83ff14a1 0x29d61ed83eb14a1 0x12e253bc47314bd)) (q (w 0xb5418c4a798812 0x29f646b843c94f7 0xf9253fc3db127d 0x299a272c4e509c2) (w 0x25945164a8181f6 0x6d438b4a838962 0x62c3be8733011e 0x2a160c887650312)))) (q (q (q (w 0x152a1f6c3ed0935 0x1a542b94a219442 0x1dc4078a87887a 0x63c20481bd0376) (w 0x2a2609884b90312 0x1e94545c335077d 0x178c148836511ca 0x1adc47d87030ae6)) (q (w 0x1d3426885090d72 0x16f43d080fd1512 0x1ea43d9844d0aba 0x203c37e4a898eca) (w 0x1bf60de81bb0f4a 0xdd4284886d0bc5 0x1bf40c44a8d89a2 0x3f4546874d0262))) (q (q (w 0x11342ae85bd0f42 0x1e8c3d987ab0f62 0x1ea43d88a890bae 0x271237ec7650f56) (w 0x6344cf8a2d005a 0x16f43d080fd0312 0x1ec437e81910eca 0xb7a37ec7ab0f52)) (q (w 0x267e18f831d05de 0x23a24e2c0f9042e 0x63c23a805b14ce 0x2712544c4b70972) (w 0x2a240a28a2d027e 0x1ec42de87a101fa 0x1d9437e87a90b9e 0x2a34272874c8dfb))))) (q (q (q (q (w 0x104c2a5824307e2 0x25ec2aa86cf0c96 0x169c2bc86070c3a 0x17742f1822504ae) (w 0x1ebc2ae856f0ae6 0x1ad4386877b0f5a 0x1adc38186b911f6 0x2a121f8c4bd0a12)) (q (w 0x16f43d083f11506 0x104e3d98765089a 0x3f430ec3eb0935 0x104c37185bd0f42) (w 0x1eac3d887af0dfa 0x276a209c7a90eca 0x192e0c7849b00ee 0x299a37ec54d14a9))) (q (q (w 0x122c49f4a5581fe 0x2a162a6893e9507 0x6643a684e109ca 0x12bc50544e18f5e) (w 0x296c24a44af8812 0x26b41f283e7082a 0x24fc20485490a9a 0x282e3d78a270d0a)) (q (w 0x1fc054810302f5 0x71c39982910e2e 0xdb43d283c1077e 0x171c2d185df06ca) (w 0x1c0c374861b106e 0xdb41d741038dbe 0xc8419a87a514b7 0x40e374867d0206)))) (q (q (q (w 0x2882544c6cd0a95 0x15bc2b983f9044a 0x282c2eb87a30206 0x134426484cd0e9a) (w 0x1e9c3d685090a16 0x11342de87a114aa 0x286a081c7b10f66 0x11b451384970bee)) (q (w 0x15bc2a4893f0b96 0x264408186b911f6 0x1ebc22685bd0f42 0x4d425b41038f62) (w 0x1a1420a88e908ea 0x1ecc2ae81028d0b 0x282e1b683b08207 0x1eac3d4851b0205))) (q (q (w 0xc5410c41038826 0x126c2a180310456 0x12dc20a8a249437 0x1040594a218966) (w 0xe6c135880f03a6 0x17ac2f885b713f6 0x15bc2ba855b0522 0x28963d5844d02ea)) (q (w 0x39c507ca0f0935 0x1ba43d18837130a 0x12e402b8a250292 0x288423a88e9082a) (w 0x153c1f286850e9a 0x289c3d785490a9a 0x1eac4c88a550b9e 0xc7c1c882de8d0b)))))) (q (q (q (q (q (w 0x159423a84930be2 0xfac29e83e51442 0xbec50d833713f6 0x1a142e585c30bf2) (w 0x1ebc2de87a1144e 0x173c28d84130f62 0x1712081c7a90206 0xfc2342c5b70662)) (q (w 0x1ecc3d8844d09c2 0x138650d85ca87e3 0x1b8c2a68a2187d6 0x1ebc28d810307e2) (w 0x40e20987ab0f52 0xd741b080d705b9 0xf6c201893e87e3 0x27644fa87648827))) (q (q (w 0x4342b786e9106e 0x24fc38b84b90a92 0x161c1ef8459084a 0x14440c887af0826) (w 0x1ecc2ae850f0886 0x282a4fac1030f52 0x20dc51487a5101e 0x15242b786e90cfa)) (q (w 0x161c1ef8459127e 0x27d42eb84130f46 0x143c0c884430aba 0x1ea408187af0a22) (w 0x2a142c347a38f66 0x1ea43d184d709b2 0x299a3d1c7af0206 0x27ea4faca2d02fe)))) (q (q (q (w 0xcd41cd85cb0a9e 0x27d42de87a1039e 0x17c425c85b702c6 0x116421684250bd6) (w 0x143c28885cf0f62 0x40c3d487a309b6 0x100c1ff84e082c7 0x143c28d81630b0e)) (q (w 0x1ea408187a309b6 0x58e03f88e68207 0xc7a212c5490a7d 0x27d607b87a385a6) (w 0x23ec2ee89410add 0x250635b87030d72 0x16ea512c3310b8d 0x16d42e14a2785fa))) (q (q (w 0x26c62a789b09453 0x2a3e1ed83df0b0d 0x15d2548c6690951 0x26343d249e993d2) (w 0x15e4386897a931b 0x15742b789c30dba 0x103c3d88549089a 0x1422549c1030986)) (q (w 0x11342ae8a959282 0x1ccc3d281b7152f 0x16f42e587a1066a 0x2a4c08184c30f62) (w 0x266a549c7ab0f66 0xe844fd499b8ba2 0x16d4528439f873e 0x5c4035856a9533))))) (q (q (q (q (w 0x122423883df11d2 0x43424a8a5114aa 0x1c342a98583095a 0x15bc1f386dd1106) (w 0x103c252855b135a 0x11343d885bd0f42 0xc6407b88f48913 0x17045288537063a)) (q (w 0x266c2f885f50b6a 0x13143a6839f0912 0x1e842a484a5097a 0x12263d8854f0b7a) (w 0xfcc46688831491 0x26b42b789a90dba 0x125a474c44d081e 0x142423289911422))) (q (q (w 0x1a6446986b9094e 0x11f452849918d2e 0xfcc362868f0c72 0x290446986b70a0a) (w 0x157c4c8881107ce 0x1e84226848911d2 0x1e9c3d685490b7a 0x103c3d884a50ef6)) (q (w 0x122654987ab0206 0x11ec06c80cf00e5 0x17dc2a08315092e 0x29d41f285650be2) (w 0x16dc4d8839f13f6 0x170c2e587a10b6a 0x12f4262874d0b7a 0x40c25287b10f5e)))) (q (q (q (w 0x122454987ab0a36 0x33e4418a4080e7 0x113428489910d6a 0xcd439987a5036e) (w 0x1ec42e585bd0f42 0x12243d58103081e 0x131c4e5407380e6 0x110c50c4315897a)) (q (w 0x2674528850f07ce 0x24fc2c385490aba 0x103c25287af150a 0x1ecc0398a8f0206) (w 0x7143b187648913 0x233436e8575101e 0x110c22c83e70876 0x2244287851114a2))) (q (q (w 0x1ebc2a4854d0b0e 0x2a3c081840f094a 0x1a723b1c48900e6 0x116421d880f1042) (w 0x255428781910886 0x161c44887a507ce 0x1e8453a83351436 0x1d8c2e583210b7a)) (q (w 0x146c25287b10f5e 0x12240398103081e 0x40e233841080e7 0x1252208c10d0311) (w 0x16bc51244678802 0x161e48385e08913 0x170a23cc4790b41 0xe7c3a647638a9a))))))) (q (q (q (q (q (q (w 0x1e8625e84c50bde 0x33a3d6c26d0bdd 0x15bc36e80cf919a 0x130c207844d0aba) (w 0x1aec28448218a92 0x220c23f84a691d3 0x177428287010d42 0x103c226855d1282)) (q (w 0x20842e185a30986 0x1a8603985770f66 0x1e92410c0cf0d69 0x27ec3a6839b0362) (w 0x1bfa1cfc2f7073e 0x15bc1f286dd1342 0x17bc2f6855b0862 0x15344108509073e))) (q (q (w 0x173420787af089a 0x170c2a489670b8e 0x1e8435080730b56 0x1a842d585cd12ce) (w 0x152a1cfc7ab00e6 0x1bac365852507aa 0x5da1eac6370c22 0x157430746a181da)) (q (w 0x152422685310b32 0x183e24a84bd0f66 0x28b43a681990ec9 0x233425789310272) (w 0x14242ee877d0e02 0x12f42e189410b46 0x11cc24b89a500be 0x183c3d9855d089a)))) (q (q (q (w 0x12be2e9805f08e6 0x1ca307c2d506bd 0x119c37144af895e 0x170c3d7805f08e6) (w 0xe7c3d484af0b56 0x28c21cfc7ab00e6 0xb442ce4467889a 0x153440644af8b5e)) (q (w 0xefa375c073073e 0x1a7421f4765870a 0x220c38689f08efb 0x21c42ee8701119a) (w 0x1dec3d3855d081e 0x170c2d187b30aee 0x1dee3d480730dd6 0x1e863d288e50b0d))) (q (q (w 0x1dec0398a771019 0x7343d0477b873e 0x1c5c28a81910392 0x1ecc3bd844308a2) (w 0x172c19085c30b46 0x26323bdc39f0dd6 0x144422d81910396 0x203c4f647a18a1e)) (q (w 0x1e8422d81cb0cf2 0xc842ae850f0a22 0x12f418a86eb0b96 0xe7c40684c70e9a) (w 0x1dec3d987a900e6 0x1cc3bd84bd00be 0xc56003810080bf 0x17c375c5ab0ec5))))) (q (q (q (q (w 0x17e039839f101a 0x62a039c3750b01 0x289c1e0439f8376 0x1d3628d85468b03) (w 0xf923bdc5b90b8d 0x26041f247a18b6a 0x1ebe069835e8f57 0x15ca3d9c3210b91)) (q (w 0x139425c48218d76 0xa74150860690e3 0x241e0e383c091cb 0x125a4c0c3350781) (w 0x125a4c6c47701ee 0xbc416d499188ee 0x26761b685e09337 0xd8a4d0c1bd0785))) (q (q (w 0x1aec28549a985b2 0xac53349cb8ade 0x866114821893db 0x13f44f8c6bb0ae9) (w 0x21341af49fb88ae 0x286607981889423 0x17e2334c669068d 0x17442fc4a258ba6)) (q (w 0x29062db85c6945b 0x17b2524c5d3127d 0x122c5134a7784d2 0x13f2542c5c70782) (w 0x142a410c4571042 0x8ec2aa49f193e2 0x2a4e08e84a8951f 0x78254dc5490ae9)))) (q (q (q (w 0xa3254ec03101aa 0x6cc39a4a9f842a 0x19cc466843e9543 0x23344ed849a9547) (w 0x2a9602e81e293b7 0x2a9e26188771415 0x1cd2554c1ab0e69 0x18244994aab8352)) (q (w 0x2abe20787ba955b 0x1812558c83104f1 0x1782559c11f0246 0xbae1bb83af05d6) (w 0x2ad61b689211415 0x2ade09081250c05 0x2ae627784eb07c9 0xca41d74abb8a1e))) (q (q (w 0xbc41b14abd86ce 0x3c3c04abf86c2 0x862560c7c10022 0x2b0210cc02d0502) (w 0x146421242818016 0x2b0604a828c884b 0x2476146891d051d 0x12ca41ac5d71069)) (q (w 0x1502561c4b901b2 0x6fc0c54ac58416 0x1e02564c12f158f 0x10f2565c141027a) (w 0x1f0414048cf919e 0x279e15889e68503 0xf02566c2d906bd 0xe541404acf872a)))))) (q (q (q (q (q (w 0x101c0134ad18732 0x11e211bc0bb046e 0x166a203c781109a 0x126a23cc2d10b5e) (w 0xf12569c18d005e 0x82c1434ad58382 0xe141c1828095af 0xd8406b835c95b3)) (q (w 0x2b7608a817895b7 0x2404491c923125d 0x1b8c25b4adf86ea 0x80c13d4ae18b9e) (w 0x2a0e54185c295c7 0x126a572c55b0ae5 0x792573c495153a 0x9ea574c0d30056))) (q (q (w 0x90441e46578cae 0x24841d8483d9266 0x2bae07d87949243 0x177a576c0d303c9) (w 0x3d44654aef8ac2 0x2bc623985a09197 0x11cc2cc82f50b41 0x2bd612a891495e7)) (q (w 0x11cc57982db0b41 0x2bde1258a6895e7 0x2ab61528aad1415 0xc7220cc4190969) (w 0x7841474af98426 0x3d43c84afb83c6 0x6dc39e4afd81f6 0xdac0d683b095ff)))) (q (q (q (w 0x246e0a1891a9603 0xd841b1838305b9 0x19941a14b038bae 0x2c1607a81888ccb) (w 0x62a583c0f50e61 0x139c0b74b098286 0x2c361f583e49617 0x13e2579c5d315e5)) (q (w 0x2c3e2f785ed0862 0x15c2588c29b0e35 0x171c2a485a313ee 0xa644ee49f78b96) (w 0x20c641882769627 0x2c561e6851f1229 0xcf258bc4010935 0x171c4b382f70772))) (q (q (w 0x17a62f48a269633 0x2c6e016802f0a8d 0x125a58ec5d706c1 0x298c1af4b1f81b6) (w 0xc6407c8aec94c7 0xdc41a14b21863a 0x15942f842c18582 0x2c96096818a9647)) (q (w 0x1b9e2e885ab0dcd 0x2c9e040808d0e25 0x272a594c4510ae9 0x233c28549cb889a) (w 0xa6447348cf889a 0x2cb61be87589657 0x1f6c3b581a30e39 0x2cc607688e6965f))))) (q (q (q (q (w 0x1daa599c44d0879 0x180c3264b35811a 0xabc3f042438486 0x1744501464d8e4e) (w 0x3c00586c09407 0xa9c0054b379002 0xa9c3794b398556 0x2c3c24b3b8556)) (q (w 0xd8a59ec7d1001e 0xa2a59fc1450bae 0x1b6c21e4b418ada 0x7841434b438956) (w 0x2d16007800b03c6 0xa2c1438057143d 0x276e4ed86b4943f 0xb7259ec0111679))) (q (q (w 0x2d1e1b0835b0baa 0x11ea5a2c0111689 0x1aca258c4b1090a 0x2d263ba800b001e) (w 0x2d2e49986950879 0x2d3e2288b4d881e 0x2d263ba80111691 0x6b426383b5125d)) (q (w 0x443c443b586fa 0x2d463ef800b001e 0x7da5a9c09b0f11 0x2d4a5aac0990136) (w 0x5043c44b538132 0x103c4e94b57827a 0x2d6e17b835c96b3 0x2d76116822b050d)))) (q (q (q (w 0xfc25afc3e70a8d 0x10c42b54b618722 0x216c5b1c5ef0bda 0x98c2b54b658bee) (w 0xf7c24585f116cf 0x12e25b2cb650bee 0xbbc5ad4b698bae 0x8b4115828496b7)) (q (w 0x130c262875e96d7 0x50409e879496db 0x23a42ba4b6f8f9a 0x2dc61dd833c91d3) (w 0x8025b9c8cd0879 0x10ea363c6070d8e 0x103c21e4b75881e 0x2de60958b0496ef))) (q (q (w 0x13bc289842f02e5 0x2c1609e8b0496f7 0x26c04b80990025 0x2dfe01a849a96fb) (w 0x2e0607d809b031d 0x78c5c1c4751209 0x92c0a285d71702 0xf9c50986aa9703)) (q (w 0x3f445e4a13894e 0x2e1e108831e970b 0x2e2619c833b0015 0x3f404780931179) (w 0x2c760a28b1c9717 0x2e3624d802f031d 0x2bb45c7c09f031d 0x2b362ea8acc9723))))))))) (q (q (q (q (q (q (q (q (w 0x2db43ab84d10fe9 0x62c02c836096db 0x255427f4b938282 0xbbc1ad4b958a22) (w 0x62c574835e972f 0x2e662d585ec95d3 0x2e6e1ad80d3168d 0x1c62574cb9315d1)) (q (w 0x20438c4b93834e 0x2e7e1c183c0973b 0x2e862fc8359051d 0x5ac0b6843300e9) (w 0xf641ed84fe9747 0x23fe5b688fe974b 0xf125d3cba50a21 0x26940804ba98676))) (q (q (w 0x2c6c54f4bab892e 0x25404886b2953f 0x175428d8540975b 0x116422d83e4975f) (w 0xac018828c9763 0x11841ec84629767 0x118e226850888c3 0x2ed61468059049d)) (q (w 0x8b411581f916ba 0x2a4608e8a9096bb 0x1d9a5dbc5310929 0x2eee3bb8bb98b7a) (w 0x17125dec1b70e59 0xcec2e24bbf85ee 0x16dc5df85f49783 0x2f0e207876e977f)))) (q (q (q (w 0x2e525e2c40f0955 0x12da5e3c5110916 0xb225e4c13b0bae 0x191c32d820703de) (w 0xd1c00d80c30c06 0x198c13b82790686 0x9041d68673104e 0x9e402283468187)) (q (w 0x30c33988270cc6 0x1552061c241075a 0x130c3b741ef8482 0x1d240d5872c8c8f) (w 0x2f2e2a785408cb7 0xf925e6c4bd0be1 0xcd43b24bcf8a9a 0x13cc1d085f497a3))) (q (q (w 0x23162e688c497a7 0x2b9a5eac3350631 0x172a5ebc007006a 0xccc1e24bd9866a) (w 0x164406d82de8667 0x23ec5944bdb85ea 0xf6c1ef845e97bb 0x24fc5f0c50f17bf)) (q (w 0xbd418c4be39506 0x2f9e5ed831a97cb 0x1aca46fc56d11bd 0x3c0f04be981ee) (w 0xa9c1cd83be97d7 0x2fbe02c828697db 0xc7418c80d305bd 0x13a42b585f497e3))))) (q (q (q (q (w 0xe545a44bf387be 0x2fbc1464bf58732 0xcec19c8b4897df 0x2fe607a8afa97ef) (w 0x21440a0813d1179 0x64c3504bfb81fa 0x125420085ca8d43 0x2e662e68b9897fb)) (q (w 0x2bb25ffc09911dd 0x30061af83610496 0x190c31c8003040d 0x8842a586c90d96) (w 0x6e43b840038a42 0xa02425c84b0e26 0x1442601c2b10566 0x2ec415b4c0589ba))) (q (q (w 0x3026226850a980f 0x21e2585c1311615 0x17c243cc36b0362 0x302e21a806f0746) (w 0x12c22f4c48b0bd1 0x212c59744b181b2 0x2bc62e98af09097 0x26a235ec5b10d79)) (q (w 0x4437949a98baa 0x11e62ea84788de7 0x2eba56bc56d15ad 0x3fc5c34b2f8bee) (w 0x2c560ef8b14970f 0x90a4e2c0091389 0x7fc5e9424383b6 0x101e2ea8406975f)))) (q (q (q (w 0x28a038c0711815 0x2992050c0a1000e 0x173c52440a38ba2 0x29960068af69493) (w 0xed22bdc3750af5 0x10cc03843b5854a 0x2bde3e88b3c80e3 0x52a59ec211133d)) (q (w 0x161a0a5c0070012 0x4ac5d14bd386fa 0x2e8e006839501c2 0x1ca24ffc00713fd) (w 0x98c1274c0b889e 0x2792606c28717de 0x173c25c4c0f881e 0x304e178831a9823))) (q (q (w 0x24ba60ac02b0639 0x306635b8c178e06 0xc7a60dc12b1431 0x2d4c60ec0f305ae) (w 0x30862ae8554983f 0x287a611c1ab0ea5 0x7343894c2580ba 0x11342288c278ee2)) (q (w 0x30ae04c8b249853 0x143a135c26b0785 0xf6c1ef848508be 0x30be03d80a8985b) (w 0x152a4ccc1bd1331 0x14ec2cd4a5d94ba 0x30ce0de8ace9863 0x213a61ac4510e45)))))) (q (q (q (q (q (w 0x6d4396484f812e 0x30e61098318986f 0x3c61dc01115f5 0x2ce615382ab1672) (w 0x156261ec40f0959 0x17345234c3f881e 0x310626187e2948f 0xa345f7802b0139)) (q (w 0x29f62078a7c9887 0x7f447b86f506bd 0x17541ae48f78706 0x311e36a8558988b) (w 0xd72624c40f16e5 0xa2c2fb82850622 0x20e641c80a8850b 0x312e157809d1671))) (q (q (w 0x2c007801103cd 0xb2c37945278a4e 0x313e00881e0989b 0x16ea628c2a70ec9) (w 0x11443934c53890e 0x315e2eb85f898ab 0xefa31bc6370cd9 0x2692336c33b0556)) (q (w 0x43c3024c5988e6 0x3064231410f8222 0x306607586048223 0x316e2eb813b0971) (w 0x17f649785fd1265 0xd8c1b0838f1899 0xe2c165835a98bb 0xac41598c4c98bf)))) (q (q (q (w 0x311616a8c4498c3 0xc6a631c13306b5 0x319616a8a7b0062 0xc41068c4d0635) (w 0x17b62e885ec98cf 0x24ca634c0570d65 0x2e1c5f44c6b88a2 0x30560168c1497d3)) (q (w 0x16ea636c4030b95 0x31a2637c2d50596 0x11442fe4c698056 0x31ce14d871298e3) (w 0x313263ac0f70635 0x31de18d831d041e 0x172a63cc6dd1265 0x31f619d8c7b8a9e))) (q (q (w 0x31fe1c283831692 0x149a640c0fd15f1 0x2f062e28bc10672 0x320e19883370a4d) (w 0x32162e8838d06bd 0x321e02e80611261 0x2c1a644c33d0b8d 0x443984b0781f6)) (q (w 0x1d0c0058743001e 0x32361228ada9917 0x323e008800b03c5 0x2114648c1130ead) (w 0x17441ae4c9382f2 0x325e1208342992b 0x249a64cc5ab0b89 0x103c3f649278482))))) (q (q (q (q (w 0x32460938c909937 0x1c1264ec5bd0501 0xe2464a4c9f881e 0x32861c485ec992b) (w 0x2692651c23b050d 0x9043da493d927a 0x329e2de87ba994b 0x1e52654c5bd0f79)) (q (w 0x32ae00780110016 0x32b60d781ab0e1d 0x5cc0b6805300e9 0x474093874880eb) (w 0x32be08a875082db 0x32c60cd819f0e45 0x32ce13c88411089 0x32aa65ac00f0025))) (q (q (w 0x4459b4cab8ff2 0x9e443d843c966f 0x32de120834890f7 0x2022659c07d1965) (w 0xffc4044cb98802 0x1bfc29888089977 0x12dc4b68cb907ca 0x20b265cc4730ba6)) (q (w 0x110265ec463011a 0x44c3504cbf811a 0x330e0e083c29983 0x622662c22d1955) (w 0xa641d84cc78056 0x332e0ce873e9993 0x3336193819d075d 0x2192667c2210a95)))) (q (q (q (w 0x1f44734cd1811a 0x19743764cd3852e 0xb2617382c90a4a 0xb9e29685290b85) (w 0x149628885e5178d 0xad22f2c55d03dd 0x8be05c80b5045e 0x125a15ac2d50b39)) (q (w 0xac41e1465d81a6 0x19a633484aa8ddb 0x9be13782690171 0x32ca5e3c1c50315) (w 0x13243444cb38482 0x278e1bb89e299ab 0x1a2a574cae90311 0x335266bc4cd0992))) (q (q (w 0x199413b4cd5899a 0x33662bb8bf08ccb 0x9dc13c801b040d 0x15bc1fc850a8037) (w 0x1134499445588aa 0x336e1d8867911f6 0x190e30086430035 0x62a66ec0e702ed)) (q (w 0x2444774cdf812e 0x3386261850891df 0xfa2671c60519ad 0x19d2672c6050d26) (w 0x4b44a84ce7945e 0xd1c51a855899d3 0x2ba251ac6630e1a 0x33ae1c3812f037a))))))) (q (q (q (q (q (q (w 0x2f2a676c1230bf5 0x13ac5d84bcb8416 0x2ca2677c5150a22 0x15442554cf1854a) (w 0x8ec4b54cf38bc6 0x33de444817c99eb 0x16bc67cc3390b8d 0xc6018891c99f7)) (q (w 0x30ca670c45719c1 0x2ec428a4cfd8672 0x340618283ae99ff 0x29aa52cc2af14b1) (w 0x2f32681c1270986 0x21cc2b985090ab6 0x2f3633c867b11f6 0x17ba682c6a912f9))) (q (q (w 0xd12683c5cd0b56 0x33e2684c3af0602 0xc241a14cf98b6e 0x342e413866304ee) (w 0x214c18083030cc9 0x19961b68d0b0ce6 0xf02676c11f19d9 0xc241a44d0b8672)) (q (w 0x21c04186029a1b 0x21e06d82da8107 0x15cc2b883f70a95 0x2ca2687c25704b6) (w 0x22442884d118dba 0x345628d85429a27 0xd1a68bc84104f1 0xf5c31d4cf399e6)))) (q (q (q (w 0x18e435284a287af 0xdb414c8cda8947 0x2fbc5d98aec8d4b 0x336e1098af90632) (w 0x291a4e0c2351381 0x11342ba4a47859a 0x346e207887a9a33 0x347617882f70631)) (q (w 0x11aa68fc08d1089 0xa9449946a38d46 0x24ae207892a9a43 0x2fc2691c20917e1) (w 0x116c4484d258b6e 0x34a604082789a4f 0x29b2416c82d0a15 0x97c1d34a6d8496))) (q (q (w 0x9f2695c35f06c6 0x17a696c17b1082 0x18dc1c04d2f851a 0x28262d18a088c6f) (w 0x31ba698c54f0a89 0x20468d4d338916 0x914154828a9a6b 0x34e604687669a6f)) (q (w 0x323a69dc08d02f5 0x14ac2f64c8f801e 0x3c0a6452b8a5a 0xe34655452d8022) (w 0x17fc31045ed8722 0x200459b40f181e2 0xa5c04089188bff 0x26ce14c89b28c43))))) (q (q (q (q (w 0x2c00781e10631 0x34f6040871c966f 0x26cc69fc6bb08c5 0x118c35d89969a83) (w 0x351614c8b349a87 0x262a474c44d11d1 0x130c3904d47881e 0x191c3bc4d498e52)) (q (w 0x118c43a883e8c8f 0x1bcc64783629a97 0x353e6828adc9a9b 0x2b726a8c4bd0a11) (w 0x19841964d53906e 0x19862a489fa865b 0xc726aac20f17e1 0xecc1018d578642))) (q (q (w 0x240a64d5984f6 0x31346424d5b800e 0x4465a4d5d801e 0x13443ae4cb58016) (w 0x35861b282709abf 0x171a6b1c1270f69 0x1bcc59b4d658b6a 0xc0c1828cd0966f)) (q (w 0x19cc186864e9acf 0x221c3398d088c9f 0x1d2a684c62d102a 0x4a26b4c3c70792) (w 0x1606280050c4e 0x119a094c6a7094d 0x40c25446278a92 0xb441af41038956)))) (q (q (q (w 0xe3c1c58b488d4f 0x2a6e36e8a9a9ad7 0x3c00580110d85 0x1e3c3f2888e9adb) (w 0x16bc2e2488f8fde 0x242e120890a9adf 0x311e1208c471399 0x323a6b8c88b0bb9)) (q (w 0x16f43604d7384ba 0xa04005800f0022 0x35de08981789aeb 0x1aba6bcc2b315ed) (w 0x4545004d539aa6 0xe5c2934d7b881e 0x21f456e4d7d8736 0x153c6be4d7f898a))) (q (q (w 0x7f41cb8b629b03 0x1c6c41e87289b07 0x1f5442287789b0b 0x30d4040883c9b0f) (w 0x354c4f54d898e46 0x2cde0088b369aa7 0x362e0fd81fd056d 0x1de26c6c08d0ed1)) (q (w 0x26126c7c769107a 0x80c11c4d918332 0x364e26884628473 0x1bb26cac701125d) (w 0x2fd41e04d97870a 0x6940cf87389b33 0x2ef60d28bbc9b37 0x44007800b0f21)))))) (q (q (q (q (q (w 0x1c3c1588c8a9b3b 0x1caa6cfc1a3033e 0x196c6d0c19f0332 0x36763f88d9c8cb7) (w 0x330a6d1c3311481 0x323c64a4da58562 0x1c963928cb49b4f 0x32b439581b50e21)) (q (w 0x322c0d58d6c996b 0x36ae1cd8da49b53 0x2ea26c9cd930e55 0xf126d6c2b3038e) (w 0x8c45ec4daf838e 0x1d7c0468adc9b63 0x68e0d18c369b67 0x68c389819f0e1d))) (q (q (w 0x36d60408720986f 0x1d6a6dbc12f06c1 0x36a66d48c8b0356 0x2f126dccd1d17e1) (w 0x36f60bc8dbb8d52 0x12340724dbf821a 0x1bca072c16b02de 0x71c4ae448d91f2)) (q (w 0xe641ca8d9c92bb 0x241e1ce89069b83 0x35526e1c6f31189 0x14ec2d04d5583f6) (w 0x371e29e849c9b8b 0x20f26e2cdc50631 0x372603e84570536 0xf041df82b303a1)))) (q (q (q (w 0xe960fc81fb074a 0x5c26e5c4c31979 0x7441cc83bf04ce 0x373e29a8bd89b9b) (w 0x2f6c4ef4dd197aa 0x12525edc5f91ba2 0x37565ec8dd38a66 0x1fd25edc5f917b6)) (q (w 0x162c4ef4d879b0e 0x125429b8bd89baf 0x12726ebcdd717aa 0x16344ef4dd98a6e) (w 0x2f6e5ed858d9bae 0xe961598daf0749 0x375e3ea81270fe9 0x71c1e0839517d5))) (q (q (w 0x71c4f34beb92ba 0x261c16a8dd093cf 0x372c3c84bdb97b6 0x373c2fc4dcb911a) (w 0x376e17e89de9ba3 0x9f412084670fa9 0x5ec31888fb0ca6 0x80c5ec8549011a)) (q (w 0x2b7a6eec0e717aa 0x37726efc4d10226 0xbd44ef4ddd833e 0x2f6c6ee80d305be) (w 0x1ac61cc86b09bbb 0x126a6f0c44f0e4d 0x378e18e8bd90a6e 0x233a6eecddd066a))))) (q (q (q (q (w 0x9043ea48cf811a 0x234226882c9bcb 0x23de16588f6905b 0x379e6268c6117a1) (w 0x37a619a88f917aa 0x37ae35a844f16e5 0x23dc2dd84871ba9 0xcd42e382730bf2)) (q (w 0x37b629b8a509bab 0x31340078bd50b72 0xcd42e38bd911f2 0x74409b81708b73) (w 0xac4133848b091e 0xe145e885bb1302 0x3dc6e585b903fa 0x39c6ea85d714aa))) (q (q (w 0x16e619a85c70a06 0x31bc515848f1b99 0x37446f383571a66 0x16e418e831b18ee) (w 0x9cc19a88f90b8e 0x2f6c0cf83578a06 0x313a2dccc7d1bba 0x22ba515c00f0016)) (q (w 0x313e2dc8bdb866a 0x349253bca7716c5 0x34965ec85c70a6a 0x16d44638ded17e1) (w 0x2f642e38d250b6e 0x313c2dc83351a4b 0x31740b28a02989f 0x31340e8825d04d2)))) (q (q (q (w 0x2f6429a8bd51bd2 0x1744545898118fa 0x372e51683890a56 0x16e46278dcd8a06) (w 0x31cc6d787488b73 0x15744998a8d0522 0x11343bc8769066a 0x313e35c88fb0b72)) (q (w 0x2fd64c08dad17e9 0x11346398b271b1d 0x313e62784629b5f 0x36bc5fac1c717e9) (w 0x1de462784d10e92 0x2fd43894c4f8b72 0x16e4627865b0346 0x68c5ed8d248347))) (q (q (w 0x34455241a3866a 0x31fc1af835d0636 0x2a962ea82d518ca 0x2f2447b846d0b75) (w 0x12f432387490bae 0x168c3bc85dd124a 0x2f2647d84668b77 0x15242ae85bb0e0e)) (q (w 0x1de41398bd90b8e 0xcd42dc81a3154a 0x68e28181a31b96 0x322a2dcc1150f95) (w 0x1cac4ae81c7159e 0x1d1c6e48ddf0e1e 0xbf454545bb8e6e 0x3724387495d9b16)))))))) (q (q (q (q (q (q (q (w 0x16ea552c7370e8e 0x68c5528503074a 0x16ee22b8932874b 0xcd40d183a50e59) (w 0x2f62552c8af074b 0x80c13d88271536 0x2a9422b807d17e2 0x241c148870f1b16)) (q (w 0xe743968273077e 0x241e19a81a3074a 0x277a552cbdb0749 0x7441588c8b0b6e) (w 0xe9428183c1077e 0x2a940d18d55120e 0xe6c1cb8c8a83a3 0x2a941d28d5503a2))) (q (q (w 0x27ea0e8c3350346 0x207c3ab43a58536 0x22c46454907930a 0x175416a8c7d11ee) (w 0x36c41ab49fb866a 0x27ec19a8387077e 0xd5e0d181d104e6 0x15746c9844d1281)) (q (w 0x1d1c1ab872b09a2 0x3c54e43578346 0x261c45888f71b8a 0xb5418d85d511f2) (w 0x2602458ca7b041e 0xd5c0c88da1070e 0x8c42a0435783a2 0x215413c48f7841e)))) (q (q (q (w 0x27ee3ad8d6c90ab 0x1cb40e88dcd06ad 0x3f40c441a38346 0xd5e2ae8a8c83a3) (w 0x1b92546c375125d 0x23c5844a919522 0x159c216826e953b 0x3e4511426f8ad2)) (q (w 0x2a9607e818c8ad3 0x15c04f4b099716 0x2e4202804097b7 0x16c04f40b98166) (w 0x6245ed818c880b 0x2043934bdb81fa 0xad62ea82b497eb 0x31a2627c273101d))) (q (q (w 0x14a465c4c69830a 0x29261738a4898ff 0x12ba433c56d10cd 0x6ec67444af8baa) (w 0x2e8e0fe8ba29973 0x336a5f4c0fd17d1 0x367c6cd4cdb8ada 0xf761ee841299d3)) (q (w 0x304a209c5d114c5 0x148452e4a6385ee 0x304e0d08cd294bb 0x343a669c1951af5) (w 0x6f44c74d0f83da 0x31a60688c689a4b 0x2e8a4abc1c512ad 0x6646bf4ba3837a))))) (q (q (q (q (w 0x35ee227843c9adb 0x256e3b2825d12b5 0x35fe07c80f303c5 0x364e19a80fd1bc5) (w 0x98c64741a38346 0x36863798da69b3f 0x35ee38d80811af5 0xcca6d3c25d0499)) (q (w 0x32e43ca43338566 0x37161c28da49b5f 0x1d426e4c11d0ebd 0x2b726e5c7cb098e) (w 0x1fd43af807d032a 0x1d7a0cac7790e52 0x17fa6e6c7790326 0x32aa6e8c3850706))) (q (q (w 0x7845ea4dd5872a 0x1234005800f0022 0xcd447c83831b62 0x2fd44234ddd84ca) (w 0x1b1e28f86c69bbf 0x2b7a6f1c4511079 0xb4c0f24de7823a 0x37be66d805e9bd3)) (q (w 0x28126f8c56d00bd 0xe6444f4a05855e 0x37366e68746913f 0x28726f9c1930eb1) (w 0x39c69d4a1d87ce 0x348e0fd8d229beb 0x1f326f1c29b1bc5 0x174c2594df79b12)))) (q (q (q (w 0x11446c74df988e6 0x363e5938c730e26 0xdd46fdc1130689 0x1dbc2638de69bfb) (w 0x1d726ffc7690e92 0x2ec2700c7450326 0x17dc618494d929a 0x1ca466987f49863)) (q (w 0x3622701c75f0ef2 0x38163e687fd1016 0x2c3252fca5f07c9 0x2b3a703c49b12aa) (w 0x4103432f865e 0x77430886590c8a 0x147c29181ee83bb 0x95c171821d03ba))) (q (q (w 0x211c485834704fa 0x221c36986530482 0x776093862d0c62 0xa1a103c2bf1215) (w 0x22145e2421d976a 0x95e08e84c508c6 0xb8e0b68c910edd 0x147e0408c9b10f5)) (q (w 0x77604681dd1a3d 0x346a322c39b0dd9 0x1c4c639876f08a2 0xb4c63a4659964e) (w 0xb4c1658b3a8ddb 0x242e109831919b6 0x2e245dc0f71175 0x1daa130c28b04c2)))))) (q (q (q (q (q (w 0x1c72567cd9b177a 0x351413e4bb5836a 0x6dc39b4d1b84ee 0x6ec50c4d458f8e) (w 0xc7c06d899e9433 0x38262268b749b37 0x17441b083911ab9 0x8245b58a7a9c17)) (q (w 0xe440a480570a5a 0x92c6228363071a 0x35725b5c2d50ba2 0x17ca6aece0b0492) (w 0x4dc3a445f38ab6 0x4bc3614e0b8282 0x20c41d84e0d827a 0x383e304883e9063))) (q (q (w 0x2e125dacbb50e71 0x11bc2ce4e11827e 0x385661e87d89c27 0x2dd270bc09910a1) (w 0x123c0b84e198db6 0x386e0f28412891f 0x1d4a4dec0db1379 0x384270ec7e309a2)) (q (w 0x6dc3874e118286 0x1644284e1f8372 0x90455a4e21963a 0x388e0df818c956b) (w 0xd8a712c2bf192d 0x105425c4e278496 0x384e2d88e129c53 0x227659c889d001d)))) (q (q (q (w 0x51c59cc2d30825 0x38b620a84b29c57 0x38a2717c3dd08bd 0x52425c4e298286) (w 0xa644314e31882a 0x11d441a4863907e 0x38b67168970906b 0x12e2719c2990ae1)) (q (w 0x10162fb856d080a 0x2fec16a8141116d 0x165429b831e916f 0x12d271ac4970936) (w 0x355271bc91d00ba 0x2c245ed4d559382 0x34068841897b7 0x38e624b81010833))) (q (q (w 0x28f2651c2911945 0x11445564e3b854a 0x1f1438c87b51c7b 0x39060408de29c7f) (w 0x1c3a721c14515d1 0x3ec5114e45835a 0x6a40d987109447 0x264607a89909c8f)) (q (w 0x17f2722ce450e55 0xdf44974e49854a 0x1cc40d980129c97 0x2c3658688089c9b) (w 0x170c19085a30b0d 0x21642cf45878b96 0x393e2d6846f0b8e 0x171c4b389470b35))))) (q (q (q (q (w 0x39466788718928f 0x394e3a88e4b0fa9 0x39562d58b191a0d 0x395e242848b0b3d) (w 0x2b4a72cc1c50a21 0x50c3604ad381f6 0xa941938a3c9cb7 0x397e1be8e489cbb)) (q (w 0x2582730c10d0689 0x27a43da4e638282 0x237c02f4e658f8a 0x394c6da88469ccf) (w 0x209c44187030952 0x39a641f86730cea 0x1f1c3a98adf0fc5 0x252c02f8c4f1cd2))) (q (q (w 0x171c2e183210a6e 0x119423b858b02a6 0x7140bf84970936 0x14540c881bf0386) (w 0x17542e685f7097a 0x3d4479494b821a 0x39ae5ca81531cd3 0x103c120836d0cd1)) (q (w 0xa5c39087290e36 0x39b6148828b00be 0xeb2722ce471c89 0x1d42487c8e1121e) (w 0x34d2737c7370352 0x34d639487f51bca 0x1f2c70cce191789 0x1f1456f874e9ce3)))) (q (q (q (w 0x39d65e287f49ce7 0xffc2e1858b0929 0x3f47274e778806 0x3424b84950a62) (w 0x149473584850b86 0xb9c73b8ab907ca 0x17344a5850d0856 0x39b455a450d8baa)) (q (w 0x1e24446811d00be 0x1e140f186c315f6 0x60c07a80fb15fa 0x2e3445e45258322) (w 0x395a4a5c0fd131a 0x3d407d8aed03ce 0x2bf62e68189172a 0x171c4b381f70679))) (q (q (w 0x63c23b858b005e 0x71429284970936 0x17dc25e8afd0386 0x14344a585d50b9a) (w 0x78434087968a4b 0x14540c480f501f6 0x14940df84eb09de 0x1fd2292c50d0bee)) (q (w 0x109c20b46819b92 0x1f541da8750882f 0x211a1dac7cb0e36 0x99c15e4427904e) (w 0x1e5e031828b1252 0x19d248fc91f068d 0x1a041d7894b982e 0x23843cb823b123e))))))) (q (q (q (q (q (q (w 0x58603281608f2f 0x247e4708241123d 0x1c0c48f892f0d01 0x20344f083ad0cea) (w 0xed44b088e10f2e 0x38f439b43ad92c2 0xeb419387470e1e 0x17542fb84bd1c7e)) (q (w 0x17345d28961082e 0x143429281c50322 0x18a40b08062875b 0x2f1433486af0476) (w 0x1f8c08e8375081e 0xeb43e387d90ea6 0x105c2ea85cd097a 0x7140c885250a1a))) (q (q (w 0x2384120891882c3 0x379c3f143ad876a 0xeb43e387d90ea6 0x162c2e38321189e) (w 0x60c04c8497101a 0x175425e816100ee 0x6442e68ba512c2 0x5862868525038a)) (q (w 0x125c2c58e350b85 0x117a0b0c16101fa 0x2e940b0851512aa 0x143429289610b9a) (w 0x103c120887a82c3 0x234c4978e74875b 0x164c29f43b58e06 0xffe20183ff092a)))) (q (q (q (w 0x6fc277851508be 0x1434292896102c2 0x14dc57341618bee 0x324414c8ab48a1b) (w 0x143448e805f1bfe 0x23840c885f70b0e 0x1c1433e8d008a4b 0x1a0473a840f0d5e)) (q (w 0x14943bc87c50fea 0x303a292c19111c2 0x1f643f187978aba 0x2f143ab491f8ea6) (w 0x221c469834706ea 0x2ad664889070c5a 0x2bf63b787970e91 0xa2c073823b1569))) (q (q (w 0x172c23b83bb092e 0x24745eb850d03c2 0x14360c885d50bee 0x9f455a83070691) (w 0x18c444386530482 0x2c9c7398c930c5a 0x2bf4648850d00be 0x73470181910b9a)) (q (w 0x17542e68525123e 0x18b447083b4860f 0x2bf46488c930a1b 0x39d43548d868a4b) (w 0x73448f85250d02 0xc1c03b89ed013a 0xc1e2ea81910b9a 0x1abc41b86a10e6d))))) (q (q (q (q (w 0x1d4408a897d1a03 0xc1c3b487b50f96 0xc1e2ea8161097a 0x147611d851d09fd) (w 0x234c1da84a90cd5 0x14744918346876b 0x23845d5851d890a 0x342ea85cd097a)) (q (w 0x17a335cafd1922 0xeec6498bef164e 0x171c2e185370c5a 0x11942c5849b076a) (w 0x17dc0e68bab0202 0x3400381910b9a 0x19aa1dacafd1922 0xed448f852500ee))) (q (q (w 0xed60c885cd097a 0x1c141ddc0ed0e8d 0x1de43e287f5081e 0x6442e684bd076a) (w 0x27ac08a8d00876b 0x1ed43e587d50ea2 0x173418383b50ed2 0x1e42183c1610baa)) (q (w 0x39c07f86b3193e 0x16545eb831e876b 0x26341da8497117a 0x1de464f87f4876b) (w 0x39c28e84968cd7 0x149403b850d120e 0x17542e684bd11c2 0x247a28ecafd1922)))) (q (q (q (w 0xed42e6851d0b1a 0x228a1dac4bd0322 0x36cc24b805f0b2a 0x1abc382883701ce) (w 0x1fd43408e75081e 0x58425e83b50ef2 0xed618381910b9a 0x15743e38a390bb9)) (q (w 0x25f444187011ca6 0x1da43e587d50ea2 0x175425e8307076a 0x17a183c5cd02c2) (w 0x10fc03b808d12d6 0x143411d8699123e 0x32444838ab50c62 0x1cf21dac66b15fa))) (q (q (w 0x143657e81930f2e 0x1f2c3a881151ce1 0x38643ab451d8ed2 0x373457e8c910a1a) (w 0x39c28e845f076a 0x121424a849707ce 0x14544aa8b950886 0x17dc25e8ba5060e)) (q (w 0xc1e0b085d50b9a 0xed63898e3d0ed5 0x1bf2286cc9f0fe1 0x2ae41f584950b26) (w 0x17dc25e80e70a1a 0xc1c0e581c9076a 0x2ae21dac1610322 0x162c17385c30802)))))) (q (q (q (q (q (w 0xc1c1da84970936 0x14361738ab8876b 0xc1c1da85151cee 0x7245008728876b) (w 0x1fc394451d8322 0x110c5d8843d0a4b 0x1aac34c851d0a2a 0x1fd420781270956)) (q (w 0x12f41da88050ef2 0x58418384eb0b9a 0x3b41938162876b 0x1f1c39b871b054a) (w 0x58e0c881cb0392 0xa9403f84511695 0x72c0e487c70e36 0x14741ff85148a3b))) (q (q (w 0x1f2c3ea8ab9081e 0xc1c1da87d10ed2 0x17542e685f702c2 0xc1e120866482c3) (w 0x14221dac40f1485 0x6e428443ff8322 0x223228ec7fd0fc6 0x163665c8ad31322)) (q (w 0x1dc22cac3951a15 0x177661b873f1962 0x3862332c1a50fb1 0x30d4556466b824e) (w 0x248e3ed87058e46 0x11344b5c3b51391 0x2ab2491c9231393 0x1fb439087d9089a)))) (q (q (q (w 0x27243ca49239246 0x6ec65c8ad30f22 0x30d472449239246 0x27263ed872306da) (w 0x203a51cc36d125d 0x1e24499812d115a 0x64436e87011472 0x1c840dc87d89487)) (q (w 0x2b4c1da8a42956b 0x27242268ab50322 0x290e1da8d949393 0x1e5455ac44d06da) (w 0x272465c87910f12 0x2644491819115a6 0x5842e684fb097a 0x2734445892e9247))) (q (q (w 0x1fb464d877106da 0x2bf654b89c98fb6 0x2972521c44d1485 0x94c11283f506e2) (w 0x24cc2338557125e 0x19ac47d88a70e02 0x11342ae86ab1106 0x2ad43b58787139a)) (q (w 0x19943b74225881e 0x272457e82250ccb 0x8960b084bd1246 0x694394858d0ef1) (w 0x11344b581910372 0x8943fe87f50fc6 0x17340b084fb097a 0x17c03b8de28373))))) (q (q (q (q (w 0x22b45928723044b 0x16363ca812d1972 0x26440de8ad3152e 0x1dc67a805e8cd7) (w 0x1c8c4228d1f0aae 0x1aac5008837114e 0x15744e681270d5e 0x248e3f68c9b0ee2)) (q (w 0x19ac49184bd152d 0x173427d85f7097a 0x248e503892e8cd7 0x157436e87010ae6) (w 0x22b411287209393 0x1e440968cb9164a 0x113456989c9076a 0x6444c88ad30b1a))) (q (q (w 0x30d4502805e844b 0x1c044e4892b125e 0x27343558883114e 0x1fb464d87710aba) (w 0x11341da89c88b1b 0x67c39e49cd8322 0x16344e68a058ede 0x12f43358191044a)) (q (w 0x34d2112c5cd09f6 0x2c94394886f0536 0x2644569888d1972 0x1d1a2c6c5d50b9a) (w 0x1634335c779033e 0x1fd4226896b0322 0x12f40dc82250ffa 0x6e62e6816109f6)))) (q (q (q (w 0x24cc49783ab0f8d 0x64436e87011392 0x1f54226896b076a 0x5840dc87cd0f96) (w 0x5862ea85cd097a 0x220c21e878d1789 0x2ae20dcc40f119a 0x1daa112c91f0fbe)) (q (w 0xed63a987390326 0x19a22c6c19d0e55 0x1e36207811d06ea 0x1d1a4b5caff0fb1) (w 0x28e43ec49cd836e 0x277615289dc940f 0x2f1251cc08110f5 0x1c34441840f0682))) (q (q (w 0x248e49189328683 0x27aa55ac0fb15d9 0x1f543a88e531116 0x24044448c9295a7) (w 0x206257ecc91011a 0x17e240ccccd01da 0xf6c27b4aff82c2 0x275c2534b4b87b2)) (q (w 0x103c1208c970ab2 0x275e38688830cc6 0x113c0408deb0a11 0x1cfc0d98722986f) (w 0x14743944c9f9c3e 0x347a28ec7fd1816 0x302e02f8673102a 0x21761a2885d14b5)))))))))) (q (q (q (q (q (q (w 0x32aa658c8991955 0x23b452f4cf58b2a 0x297e0ce870e91db 0x2dd2680c8a500bd) (w 0x229c4954d3587ce 0x365622d85149b0f 0x170a6e4c47705b5 0x13ac27782e7179e)) (q (w 0x275e4eb87009b9b 0x8941b68de3925e 0x1382112c4bd174a 0x23b42a683eb0b1e) (w 0x13ac2778dcd1572 0x584452805f044a 0x15b450d422585ce 0x163c6f5c5cb0a7e))) (q (q (w 0x2ae4476854d07d6 0x27da701c4ef1b9a 0x378c02f49f78aba 0xfe452e4de3914a) (w 0x24cc282856f052a 0xd0422686b50dba 0xdcc3c387db0aba 0x17c6f1836d06e2)) (q (w 0xf9c2124341914a 0x23ec5ba855308ce 0x1c0438388cd0e1a 0x103c497855d089a) (w 0x12f41128340884b 0x34c377422582c2 0x15746b88bc48683 0x15be05080628a0b)))) (q (q (q (w 0x1bbe497888b1789 0x122c37f852f0b85 0x31b42c78a1a9117 0x37346b8c54d07d6) (w 0x222c27f83e511da 0x273c28a82e7114a 0x58411285f9038a 0x16a4297859a9bc7)) (q (w 0x178270cc9df0b86 0x43428249d793ae 0x168c4eb836501ca 0x17c27b84331c32) (w 0xcfc25e88a51116 0x6f40b085f91322 0x8946f184fb19fa 0x15746c386aa9117))) (q (q (w 0x222c25e816d178a 0x275e0b088a500be 0x37344768d710a29 0x13ac27781cb1572) (w 0x58445289d71ae3 0x8da4ebc22505ce 0x16626c3c42b0866 0x21126f1c5c30a62)) (q (w 0x363c59381271b76 0x229402f8191038e 0x1b443134dbb867e 0x1b463b8855d1256) (w 0x146430682070b35 0x103c5e28c470d5e 0x81e2e186d1024e 0x363c5a482b1004d))))) (q (q (q (q (w 0x49c28246d1867e 0x67c0768cbc988f 0x10cc62386d09b1f 0x122c2d784f70856) (w 0x17c6dd82070b46 0x31f40b084bd114a 0x8944eb8b4b09f6 0xce46e442079116)) (q (w 0x277c2e385990b36 0x1b46046805e844b 0x2ea2445c1cb0a29 0x35c24a4c33b1292) (w 0x34024ebc8a505ce 0x282e0c88a0b0532 0x282a623cde30929 0x2e54503870b0cfa))) (q (q (w 0x236c70187d9097a 0x282e10387f102c2 0x1c24439896b08c5 0x12f450587ed140e) (w 0x2bf46ff4709840e 0x2e5402f89cf0322 0x22945d2875707ca 0xcfc0b089d711b6)) (q (w 0x282e38482070fe2 0x3674133812d01c9 0x2a0467e83c30f22 0x281463e8dc11322) (w 0x15744a084630322 0x113427d8709097a 0x81e1038a0b0fda 0x21bc073817d0ef1)))) (q (q (q (w 0x263446f831f00ee 0x2e520beca550426 0xc0446d83af0322 0x17c15f817d0f8a) (w 0x183411d8de5068a 0x1abc334867d106e 0x1a044708e75081e 0x1fd419f8161097a)) (q (w 0x15b437e417d840e 0x380a334c5cb1436 0x20140b0817d09d6 0x2734231417d840e) (w 0x1ff420780cf0d6a 0x1f8c3fa84bd02fa 0x7340ca417d840e 0x1bfc1f28b95139e))) (q (q (w 0x20dc45385590a32 0x379420786af0d56 0x12f45d286811cea 0x229402f87f5100a) (w 0x81c0b089d7067e 0x6d43a3417d82fa 0x2a044468cb90e52 0x1ad4231866b1322)) (q (w 0x13ec3fe840f019e 0x81c3fa84bd02fa 0x5f60cb858c819f 0x2ea20cacc1b1611) (w 0x20400942078556 0x19ae2ae892a8b1b 0x1dc2384c40f12f5 0x18824e6c7ed1a3e)))))) (q (q (w 0x332c3b849d786d6 0x282e5678a058fb6 0x22421f6c0ff07d9 0x170c1738afd8a9a) (w 0x3f45074c1b8b56 0x2c3c17b833c941f 0x22bc50788591c26 0x26442d589670b86)) (q (w 0x361c2b781f490b3 0x74c19e8a55114a 0xe8c132885b0866 0x121427c8b0f05ee) (w 0x105c4b38c4708ee 0x53c2d585c3115e 0x5840678c1b10b2 0x14f867e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874194599633979097127),(2,1683603422718953213516427619811334),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,91284746309640615218200616),(18,127242025229758921382625287),(19,62871522110316105037914252),(24,71937949244078813296541831),(47,1425454),(56,626473225306158197038409457805),(57,940939013525403965817992208413),(58,544755279439118145865691332752),(65,122406174417886809864421391),(67,950361788171845811),(80,95668115996815),(81,1139516821147566234),(92,53198934889708114599313542),(97,18942837739919233370488918268981927970),(100,127242468005662085500534803),(103,1135040711592984635),(114,56826155070416369027793036),(120,163424406938721689829441093638),(129,7017998479299053705291418459914246),(135,123615100178952994481725446),(136,563003285909766176),(148,1445706064028385354),(165,837756402579759239),(167,8966113035200144572475),(168,125903880405126),(176,138005018550490),(177,68008940267284166592618527),(182,711654509138894875),(190,85766269313055),(202,824246703410618513),(209,106115153797167),(220,15237731268241818083408),(232,100616052662426),(238,34457743432180414600708127),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(247,1630362445313171503),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(251,99515601338502),(256,23757471843),(259,106114617516192),(268,100067437764751),(270,8781487945385206186150),(274,9224471048769685168314),(279,515041091202301341315915432076),(283,8597119583838905966732),(284,8560118009301033877543),(289,163425616307353245215308726278),(294,95669055742090),(295,102266125508746),(299,436899195593687069),(304,4827649293459813953038448256467078),(309,869291496716894349),(311,1135037408963862670),(320,819754099772031030),(322,465521978879489530049099808910),(346,1099011913835569335),(348,105564995960976),(349,1900661),(352,11585118260682304167978),(356,4317051569788667977746),(365,837769598330101906),(366,1089971177462849682),(367,1089973376486105234),(369,981871590654828571),(371,229),(373,114859759342597481028821024),(387,4611978784842451386415),(394,819742003734659211),(406,14462504088657352523800),(407,869295345544462493),(409,869295344739156113),(416,102266997989527),(427,4612122911575667638301),(463,716158662750642318),(466,3837359664877107675153),(470,3357667741824142663694),(474,864778000343236641),(477,1134975279509528599),(490,289712427452904645289872523298),(491,34458075586175828362805302),(494,138554707157193),(500,179225227747334),(502,13490380935),(504,75566792796825545340256426),(511,1585355586030764112),(514,72241435275739515845730438),(515,601707171482019217629267410998),(520,87971601760283),(521,9334894772295564476554),(523,14832845003),(524,8117553796213009211539),(530,8781213182371656589372),(531,1860019084918644750),(554,13578388964699202461728),(560,15034097808),(561,193520556802080),(563,202318528970849),(565,1522279351851835410),(572,133605830910133),(580,16308953269),(582,828761299496566952),(583,74054823978158554413744268),(593,30226429389155004641198104),(599,133604757168309),(600,133055739748507),(618,2515266406971510306941989988876316),(624,127558517047470),(626,1026942225773822109),(633,1139536064882999453),(634,2744641),(637,1135030266232520860),(638,1585320401054203921),(642,563013731270483994),(646,123709890822301),(653,1982691),(654,106394770294012396300107868),(655,554663027599154536958686216209),(658,1134986279256317967),(659,124806650757288),(661,139103590383803),(662,564566551012904980684949651611),(677,197919140020264),(691,16913375436),(692,824246703410520199),(693,15906472108),(701,4612203982417885093917),(704,76171366630305426696503456),(707,8559852250736550707232),(710,5387097863744825712655),(714,106115020095645),(724,7121280982050149761170),(732,8043618117555973234715),(733,1657393388859031569),(735,26106282038),(750,123155906691105),(754,1630371791162007599),(756,134706416558269),(758,9335061411529963667552),(761,9335178535359059820653),(765,14351864145614343323654),(766,563000536325390384),(767,1089970077414260850),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,3023169),(773,3514655),(774,3547451),(775,9224466514930870706330),(776,14499591230488700059682),(777,3350793),(779,3481873),(780,3514641),(781,3547409),(782,1646742),(783,3350805),(784,2398346971401226027025),(785,3449113),(786,3547417),(787,202325776900193),(788,3547421),(789,3023135),(793,9298028306845622304814),(794,1950141653927059470),(795,2515266397298923014271456770277404),(796,14499591248083033849922),(797,26844479542),(798,26307608630),(799,27112914998),(800,5071191717198030884435351511081094),(801,50180385215554181418736295569766285346),(802,1139516820207960209),(803,9298140884736309698590),(804,3350823),(805,1504289697052147792),(806,8929021365024385925136),(807,11843057419692470886414),(809,3481903),(811,3837283081693209870350),(812,8043492064046480703518),(813,86871888371745),(814,14094327955),(815,3383607),(816,8596619635894239100945),(817,3383611),(818,8043645194133748531233),(820,127558517072070),(821,1630371790692245551),(822,106115489980585),(823,3350845),(824,80273610948675),(830,3547457),(831,3187015),(832,9298140883638609731611),(833,27381350454),(834,139103791669429),(835,3219811),(836,14942313105852063088706),(837,15052993570294320398402),(838,3285347),(840,3285319),(842,3023183),(844,3481935),(845,3514703),(848,10551785325185745502233),(849,1837531325767770130),(850,4612122903329330552864),(851,9224466514930870689946),(852,2842911),(854,3514715),(856,8412584596254762442891),(857,711649014735487006),(861,3023201),(862,1139544312226996437),(864,1089951383434608754),(865,702641815480746012),(866,1504381501306388552),(867,4206303533759142887458),(872,11677196303),(873,3416427),(874,2974043),(877,2842959),(881,1139536064883155144),(882,11585118278274758623261),(883,1139544311555645623),(885,16980533449),(886,102816686727315),(887,563000537063587866),(888,16980533486),(889,1026919683100868776),(890,95669055742107),(891,9224214307853307166858),(892,1126015917870137491),(893,3984857043629607616544),(894,15973761225),(895,1126033512673812693),(897,3416445),(898,67705159123715196476416032),(900,199019994038363),(902,3383659),(906,2951812335760220307470),(914,810742502202146832),(920,80273610948632),(933,2730433392477196206094),(934,133056880492710),(945,1999049),(946,869297544769175725),(957,14295695541),(958,237499880882190),(960,819735405792378934),(962,837749804301860922),(964,864771402066083904),(966,4612100399624844820509),(968,981864992377716826),(970,1008886590141939808),(971,68725584125981),(973,9224466536922646937800),(975,1135006073687965820),(976,1139545411201630408),(977,842273746773524627),(981,9335178526562966929608),(982,9335178535360200933549),(983,9224218816399394660499),(985,16376463417),(1028,16309248198),(1029,1008901983707070513),(1030,1094498417932353582),(1031,105564794388529),(1032,183624952004678),(1033,11142049619144025038865),(1034,3383583),(1035,2629919),(1036,19647258425742143007178777),(1037,1139548161054572748),(1038,1292568831210160160),(1039,10551947470165694996502),(1040,3984933617466851196945),(1041,1292568830941724704),(1042,8264979067335235330075),(1043,3383599),(1044,12986944725439260139551),(1045,29319698112917294823981078),(1046,3579064692907532607510),(1047,711647912471961630),(1048,19647258394225192691089440),(1049,133605764063437),(1050,120960977428627),(1051,3547423),(1052,111526358554691710335696904),(1053,1126002721515085867),(1054,4612046338836392173582),(1055,1441187618644942880),(1056,2482463),(1057,1585320401054146577),(1058,10551947470165694996494),(1059,1360119526280519694),(1060,91280762353413122446049294),(1061,1008911880251637793),(1062,1094477525801844870),(1063,1013406134097330321),(1064,100615985512590),(1065,11806479192865622130736),(1066,14508844018487257410519054),(1067,10551974489564368805902),(1070,309504657079788838461712367642),(1071,1013416029701980302),(1072,8154325639884241059904),(1073,2398328957002448109582),(1074,14508844000472858901004302),(1075,127558516924591),(1076,1139548160987381938),(1077,19647258394216945615552526),(1078,3121505),(1079,76168193357941247314985006),(1080,75566276427611317466275994),(1081,3514721),(1082,2892097),(1083,1445708812874547232),(1084,29319845686888028321480733),(1085,2951812344557387202574),(1086,1292586425543950368),(1087,3121473),(1088,707150362641645626),(1089,3383643),(1090,2892123),(1091,3416379),(1092,2580767),(1093,123709018349725),(1094,1134987379708313724),(1095,539769061058762446553242501160),(1096,1139536065151606984),(1097,9335178522163108225184),(1098,1071957328440713386),(1099,1589806406616612896),(1100,106115020226720),(1101,3547439),(1102,589328374592813001318297878667),(1103,869290946961080477),(1104,1139516820342284448),(1105,100617260753046),(1106,2048175),(1107,3481963),(1108,14315123807345938333762),(1109,139105000005820),(1110,788217906391629963),(1111,16980533432),(1112,8965986917367611318446),(1113,1126033512875180210),(1114,9335178507319298637978),(1115,75566829685807892564893830),(1116,9224214307852367683723),(1117,14698340499),(1118,824241204979908742),(1119,842260551895662682),(1120,788217356300238987),(1121,842269348257251467),(1122,139104530219186),(1123,16980492507),(1124,19647258394225192422604814),(1125,120407261962387),(1126,3383631),(1127,3579064707751946223647),(1128,3579064711052024610830),(1129,3416411),(1130,16980533480),(1131,2744607),(1132,2951794321361710825489),(1133,137455262736597),(1134,127556637876399),(1135,100617059385486),(1136,1134992872366907451),(1137,8929061886975671803965),(1138,15089887047994768236578),(1139,19647110820264355939139598),(1140,468427693734887456),(1141,8265123215508995563547),(1142,1126033511734198476),(1143,8781492448984833335435),(1144,15101239453),(1145,14295416979),(1146,1130538209128112274),(1147,1071980968410489001),(1148,1876152),(1149,3481969),(1150,233653200879664),(1151,1135030266030686301),(1152,11585118260681767100442),(1153,19647110820272602746191886),(1154,1126020317459988618),(1155,86446239585456102966550550),(1156,3121515),(1157,8412584595156324769967),(1158,1126002723596443802),(1159,623968930305139101836910133274),(1160,19647258443769736931311642),(1161,8412526041763226640530),(1162,2028404384168011861222355525255174),(1163,1360119526213337102),(1164,19647258394225192691040270),(1165,8265127720761850642528),(1166,8781487944834846146698),(1167,9298140903431966556219),(1168,19647258443765338347929626),(1169,114861530536310719229165648),(1170,14020088509751603503133),(1171,3984830019282997207066),(1172,1071952929991499918),(1173,1630362444843409455),(1174,1013416029702013078),(1175,208915598639164),(1176,133605361270938),(1177,202318528774192),(1178,1026944424931451080),(1179,7084252354570109820987),(1180,864790646137094288),(1181,864793387331870763),(1182,1026942224767189127),(1183,1135040162575450324),(1184,1589839395187032144),(1185,1507433),(1186,860217),(1187,9224471048769685160118),(1188,12953395360),(1189,176480005619772),(1190,8412728722437417648273),(1191,138554707345620),(1192,720663361889640587),(1193,1094477526070509718),(1194,15101173920),(1195,1013416029701955726),(1196,1094477526070542490),(1197,8818412964777934823578),(1198,9039773891463224869008),(1199,1139548160517701693),(1200,1013397337668722827),(1201,16309248150),(1202,14094360711),(1203,1999017),(1204,8154384215269987958920),(1205,981890278393331745),(1206,1126020317460406426),(1207,1292566082363932698),(1208,1126020867820241100),(1209,11806479192865420607517),(1210,1292583126337929242),(1211,563000537063768124),(1212,436899747296002062),(1213,199019994038346),(1214,1558296054712229917),(1215,441403347124764714),(1216,106115490046112),(1217,29319698112917294823981070),(1218,10551803340134145040406),(1219,16309403835),(1220,1139544862452711644),(1221,12765709902292852490266),(1222,16308953235),(1223,986376289995956366),(1224,16308756627),(1225,3579064711052293357600),(1226,1126002722589589565),(1227,202317388120161),(1228,1139516820946149533),(1229,851282596369686674),(1230,14020088509750529499195),(1231,8929061901822569136274),(1232,869298093987979421),(1233,87421510336545),(1234,1720455),(1235,9224218816401005338781),(1236,1094477525197996179),(1237,184175446261840),(1238,486445940870824006),(1239,109413756493959),(1240,1499305),(1241,1657384043010334767),(1242,1562802403186180128),(1243,1094475876803010707),(1244,15906644173),(1245,824256049930616982),(1246,116010826260627),(1247,15973761193),(1248,1071980968544755881),(1249,4612208495364770857040),(1250,1089973376687267975),(1251,139104530301148),(1252,15200986399434072621136),(1253,486445940870938656),(1254,708169410360627974135089586208),(1255,123708817023135),(1256,1508759207657734176),(1257,3579082725450802528270),(1258,436899746356125713),(1259,19647221496230696194383889),(1260,1288047087694594065),(1261,194073869287438),(1262,11806208971388609568785),(1263,16376144055),(1264,95667175825457),(1265,123617277192009961460531234),(1266,4612172457219889520669),(1267,106114483200145),(1268,37782769146048201573662752),(1269,1558314196654088221),(1270,1171591),(1271,233653469052945),(1272,3837359664879322398752),(1273,95669055742095),(1274,102816619479187),(1275,101163458854960),(1276,12507189738243388162054),(1277,810742502202245148),(1278,2951812335760220307473),(1279,981886983818403975),(1280,333283966692048913),(1281,1139540462862344379),(1282,1008911880251244577),(1283,114855996508565763068215355),(1284,1878135743177261116),(1285,123158188507169),(1286,4612208486017445355549),(1288,75566829690313690879967366),(1289,7342218522535402225678),(1290,1292568831210225696),(1291,19647258430245742634549270),(1292,6752224489640446550161),(1293,1044959371652964526),(1294,581655),(1295,8781442908838840983698),(1296,127558517072046),(1297,87971601719431),(1298,16309403867),(1299,1135041812513849533),(1300,16980443349),(1301,1026919682631073959),(1302,16980492475),(1303,1878069771875745852),(1304,202318528970832),(1305,12765709898993713274909),(1306,1022614038431003756020789370922),(1307,1228883),(1308,2951812344557387202577),(1309,958521),(1310,3837283091039662768160),(1311,680007),(1312,16980050101),(1313,563003285910020156),(1314,190221686366290),(1315,1139544311555612853),(1316,138004280336596),(1317,130857454813223),(1318,11806353092076122865689),(1319,208915598835804),(1320,133055538430150),(1321,1558361475721682970),(1322,1499271),(1323,1012735900393173226457181380626),(1324,869298093920854161),(1325,11806479192865622130720),(1326,3874140543242431954978),(1327,648554082684100624),(1328,130857051955366),(1329,103916131229846),(1330,75566792792319196463841419),(1331,1228935),(1332,75566792792319196128297106),(1333,29319845686869884500394006),(1334,9224218816400803995787),(1335,75564800543957036943392939),(1336,13577668425045861441616),(1337,133055538405577),(1338,16242131145),(1339,1139548161054310577),(1340,1126020867819782219),(1341,1094477526137757862),(1342,157786026147854),(1343,1135040162575450313),(1344,1302663),(1345,1135040162575450333),(1346,9298249005768426061984),(1347,486432745187573774),(1348,222108395831336),(1349,106115490046128),(1350,1711436584052023325),(1351,199023081128034),(1352,37782326473739374294351901),(1353,12765561280206010277917),(1354,4612172460519632535584),(1355,68725987049504),(1356,1139545412141269190),(1357,226515032342576),(1358,986376289995858059),(1359,1071980967940710535),(1360,819690869933482001),(1361,176476985540622),(1362,100616052662414),(1363,309514329630138468605683433504),(1364,819708462119526429),(1365,819690869933482013),(1366,4612046342135665131537),(1367,119858981855286),(1368,1445681871819456526),(1369,123615100291544634567647238),(1370,98416962232458),(1371,122407096840658888262115334),(1372,1026944424931295389),(1373,1026944424058880157),(1374,11806208973589042167833),(1375,1126002723327918234),(1376,8781442908838572466311),(1377,1126020867820175507),(1378,1071984269831037097),(1379,1013397337870123150),(1380,1013412731167154318),(1381,6899902026121131114550),(1382,1094478076094660755),(1383,105563720261665),(1384,7121294492848293650486),(1385,623978000606242271001022251039),(1386,869295894964723857),(1387,96768768688297),(1388,7121294495598012334134),(1389,1126003273486385299),(1390,10551947455322220896270),(1391,4612100382031853363226),(1392,9335079442422691332250),(1393,1360178899908419598),(1394,202326044966960),(1395,13288923274),(1396,9224218816399797379226),(1397,8264857500385557954656),(1398,98416425255046),(1399,1711436585662644269),(1400,133605831172274),(1401,8966135553747634798738),(1402,16616688737389691836617105506075492358),(1403,837768498281513018),(1404,101167352111254),(1405,8781438389294415822982),(1406,1139538814132035805),(1407,133606636495066),(1408,11806208973588706598929),(1409,599229174824033439647664390290),(1410,102815075917971),(1411,87421308977176),(1412,824246703410528401),(1413,76472638611294281631244428),(1414,1094500068475175116),(1415,626473226745148367570164220060),(1416,837748699420827695),(1417,11806208971389616259097),(1418,29922832695026112912244742),(1419,15638012054),(1420,134153103655073),(1421,130857051480199),(1422,986391685037899935),(1423,12013715603),(1424,828762947891486858),(1425,9335178522163913654445),(1426,720663362090942603),(1427,86871082655759),(1428,202317119225873),(1429,19647110815760756311769102),(1430,8264843975289668640829),(1431,138004280074406),(1432,160949132097932079029763121166),(1433,183624952004622),(1434,864777994169081871),(1435,8412544060560386654376),(1436,76471457997163262328856714),(1437,68915892971992665942253714),(1438,73146875099735434166681735),(1439,986391134678106271),(1440,96768768688270),(1441,3394610781114079592462),(1442,71939498793112749145948328),(1443,56826413423925238221193362),(1444,810742502202261534),(1445,1135030266232520905),(1446,562999986569478158),(1447,562999984421740558),(1448,864790096045736000),(1449,7084337941660231131200),(1450,815247750492995727),(1451,7084391984856363483200),(1452,3579082731498519134222),(1453,1126002723596443818),(1454,1071958978312134825),(1455,130857051668551),(1456,626473226671194738295756398762),(1457,1139548161054310572),(1458,1139542111659983019),(1459,15906472107),(1460,990912328102273178),(1461,5132051337498636936644635561001099),(1462,1135026963334570077),(1463,8264857502583775559738),(1464,6826115061372641673377),(1465,227054520451086),(1466,183624549400646),(1467,183624549400590),(1468,87971601817747),(1469,8301958174457740894356),(1470,788217355763310608),(1471,11208409223),(1472,986391134476787871),(1473,1126020313701834890),(1474,824246152782233734),(1475,100617260753031),(1476,1026926830329102471),(1477,824246152782291087),(1478,87421510402183),(1479,52594139911488624389079174),(1480,54105850610849319304118406),(1481,6715263390865646919705),(1482,9298172442926768193692),(1483,6936818046562083356826),(1484,139104530301116),(1485,56826413423925238221193367),(1486,819734300642893839),(1487,869297544769216672),(1488,8781492448434473623694),(1489,7121258451406152687760),(1490,1135028616763613340),(1491,9298172442926029996188),(1492,106114684625056),(1493,115460936024210),(1494,6457072074813548388382),(1495,9335151509361906786461),(1496,1026944424327389329),(1497,1071953480082710663),(1498,864770299802419233),(1499,15638225106),(1500,100066162270238),(1501,133053122068510),(1502,86867928686625),(1503,1139540463667871925),(1504,1099005867662516396),(1505,119857371242526),(1506,190221686366234),(1507,1013416029702013070),(1508,233654610362465),(1509,130857051742377),(1510,794833979003523528696942428192),(1511,128108407193804),(1512,869297544702066861),(1513,37783211921949165929889821),(1514,106115154460838),(1515,1368199),(1516,15570837687),(1517,6752292045284460085382),(1518,233653200617489),(1519,14295900304),(1520,123709823819920),(1521,9298249011818089160848),(1522,1103483076057931942),(1523,9039854957905986379926),(1524,6752310067928769839134),(1525,4624867290104531573915252033724550),(1526,1139516820946280621),(1527,1071953480082833547),(1528,8929061902373466046630),(1529,9335151503315465371820),(1530,1089950282311655439),(1531,869296444452093982),(1532,71937543343651597648478342),(1533,842273746303697030),(1534,14094508216),(1535,8781492448984833450123),(1536,75564800543955386132258950),(1537,7121262966551994310710),(1538,123709756276893),(1539,564568667813847565138505597096),(1540,193520556769312),(1541,11843593371688433352735),(1542,8781717634463827353766),(1543,563009333156601885),(1544,1139531666702287002),(1545,2398328957001978265617),(1546,101167351849095),(1547,229256563753020),(1548,1012654900665982928595003260938),(1549,139104530211037),(1550,1094475325906346131),(1551,601696894284332867983982583872),(1552,199019994038314),(1553,7084252339176946802713),(1554,8781442908837834277003),(1555,7121168378859754864656),(1556,869283249372405790),(1557,788217906391654539),(1558,123709354041488),(1559,82209907429036952849022983),(1560,1099011915781652647),(1561,869295895300268189),(1562,123154966773841),(1563,3579082722150455705617),(1564,101167352135855),(1565,4827778040735130712100415426609286),(1566,190221619183642),(1567,199018182041642),(1568,9298023757610624966720),(1569,71937580309205586516566160),(1570,1094478076094898346),(1571,137455330025682),(1572,227055258697742),(1573,4827778044664324115810544841212038),(1574,8412557571359201657000),(1575,105562780344367),(1576,869297544769167533),(1577,1135041812513841332),(1578,133050571571281),(1579,15973703867),(1580,16309248135),(1581,990912328102273181),(1582,619038935314314707081465405594),(1583,6899906541816393212058),(1584,68915893003520062491336849),(1585,6936818042713054355603),(1586,1094477526137757831),(1587,68915671629080378624761991),(1588,85222285762590),(1589,202318528512017),(1590,14027399352),(1591,9298262511619103187123),(1592,563000534983114769),(1593,711647909250457630),(1594,101167352135827),(1595,8412557571909225906326),(1596,226507784585264),(1597,1507497),(1598,1581225),(1599,133606300934298),(1600,101167352111263),(1601,124806986391724),(1602,1139513522210095258),(1603,133605361016971),(1604,1098983874409955496),(1605,98967590600728),(1606,9224218816400804126867),(1607,1026919682631098536),(1608,981870484633411611),(1609,86446239585456102966550542),(1610,1139516821147631786),(1611,1414163272303001647),(1612,139104530268344),(1613,123159932829771),(1614,819754099772031091),(1615,123154966519841),(1616,1139544861982597307),(1617,1071952929722081323),(1618,837769589873303595),(1619,119858982183002),(1620,123157517066336),(1621,1008905284121591904),(1622,79171347030045),(1623,6862891406993494630427),(1624,67706967134359789363265632),(1625,27505239328232134236430353),(1626,85771571437601),(1627,1414162721943183386),(1628,87421711687819),(1629,133605361328329),(1630,3579082707306042089494),(1631,1504242962169978911),(1632,10551803352778528759833),(1633,869298093987979409),(1634,8264974609920868843616),(1635,720663361889624199),(1636,1441187618913378336),(1638,11806208974138932191257),(1639,197919140020263),(1640,1771099121151472033814),(1641,50029859676177),(1642,122408351372412926619615298),(1643,123315045737123898500644930),(1644,6863017558368784269427),(1645,101167352119471),(1646,1288112508703596570),(1647,788217906391629969),(1648,12987070831177366765585),(1649,20771215915288153484462596383238602758),(1650,21763284487978060213207046),(1651,1445724207648178236),(1652,6641625096034969722911),(1653,1126006022265364637),(1654,117570471193471488694116358),(1655,1026944420837302417),(1656,202317119365137),(1657,7708172398800109184398200809152538),(1658,67706967116343191293632608),(1659,1418650926796947470),(1660,16980123829),(1661,16309035189),(1662,106115020087453),(1663,1026944424326987921),(1664,2048046),(1665,309514329630138465305336471574),(1666,1292583676697370653),(1667,139104530170044),(1668,86742825904327642453377050),(1669,106115490029728),(1670,11584821020907001929754),(1671,202334299201581),(1672,226506375036945),(1673,1139536065151434912),(1674,133056477839526),(1675,1292559484488859662),(1676,202317119627312),(1677,11142698198513597366310),(1678,103916131229862),(1679,10551947470166701637663),(1680,1657393387718320145),(1681,8929061902373466005673),(1682,986394431937814670),(1683,9335079445721964486801),(1684,1360113478899417105),(1685,623997344747949569275357003930),(1686,14206428078128464511811598),(1687,1071953479478657070),(1688,130855172645030),(1689,9298262516566905512115),(1690,183631797248080),(1691,8781492448434943303822),(1692,819741997224288271),(1693,1288055334098952214),(1694,864770297587687439),(1695,202866405638176),(1696,3984933619667015426080),(1697,486445940870971424),(1698,864793389546553377),(1699,1558314197057232922),(1700,9298140877039728304144),(1701,3579082717203257483296),(1702,75566276283484032883556506),(1703,3394610754722914869262),(1704,1585388571379499040),(1705,4612095863587745275918),(1706,8929296112644034846889),(1707,100616455241785),(1708,6491118844266153468700924303376398),(1709,981871590655615111),(1710,76472970648196653763477643),(1711,8928926761944420720733),(1712,8707655931444491026493),(1713,6863008500583537827867),(1714,16980287672),(1715,2103176548773827706911),(1716,301758769300455438),(1717,6973711525362110013470),(1718,3579078221848289452046),(1719,133606233538741),(1721,1026919682966642856),(1722,8929251052458102587560),(1723,10551803340134145040398),(1724,58337533795946528882434106),(1725,100952168775188633662996527),(1726,1139535513248047272),(1727,824252750724522122),(1728,1139538814064664765),(1729,1139548161054351541),(1730,623978000163466346395756265486),(1732,67705159123715196073672751),(1733,99517682008208),(1734,837756396002205711),(1735,3579082711705095233561),(1736,10551974491763392094230),(1737,12953510047),(1738,123708548317329),(1739,869297544030847121),(1740,58337459954917691727519774),(1741,8929174493463661822102),(1742,981883686357368922),(1743,1067478468093370536),(1744,76472970675220451356410024),(1745,16980041909),(1746,869298093786652817),(1747,97318457401482),(1748,6641602578040792817697),(1749,1139516820207952017),(1750,106114214764689),(1751,67705712670180088998838368),(1752,106115154452649),(1753,708177870553815886262413033503),(1754,981863889644150799),(1755,9224218816400468467869),(1756,8929075414271926919334),(1758,3394610754722914844686),(1759,5718905044045605888014),(1761,76473524235190090077667496),(1762,869297544030838929),(1763,131405733748886),(1765,8043618171438351753274),(1766,134155519893661),(1767,131404593029287),(1768,8929093430319905046642),(1769,16040927442),(1770,67706967192906584519057504),(1771,9298140900131283918875),(1772,128107198865558),(1773,106115557154997),(1774,869298644482187441),(1775,91282828253617200577249327),(1776,1089950282312065105),(1778,1135009369000632363),(1779,4612100399624844861469),(1780,842273747645841542),(1781,15571108038),(1782,1089999217559765159),(1783,101167352119342),(1784,1957934),(1785,8264843959342521901081),(1786,1288112509710237727),(1787,67706708735801725997678639),(1788,133605428519114),(1789,11584825526706189361181),(1790,11585118260681968443421),(1792,1089956879381307423),(1794,76170591614831857752604719),(1795,1026944424326987926),(1796,183624952143942),(1797,842258351797813276),(1798,6899798441129537486876),(1799,1661864000386097184),(1800,986388934379659398),(1801,1139548160987406514),(1802,12766128789284396204058),(1803,824254949747802251),(1805,76471457956619870029299846),(1806,9298023790046486437952),(1808,66195625441946408410366091),(1809,1013397337870090382),(1810,1414228693312036911),(1811,9224214307853374275723),(1812,9224362949183079178379),(1813,76472638606803327394144394),(1814,1126020867820241035),(1815,1135040161031749776),(1816,9224362949183079407755),(1817,1657384043480096815),(1819,39548995546995263852230228404205830286),(1820,66499000698576973541392518),(1821,3837283091039662637073),(1822,562985691508899857),(1824,68723436544017),(1825,9224358428539813626015),(1826,85771571175457),(1827,702640711069343769),(1829,1711436584052072477),(1830,5387097863744825860129),(1832,13577623372554228473910),(1834,1139544311152951457),(1836,123709823656095),(1837,73148092476746912555384946),(1838,31435023081796366567153681),(1839,4612100393577933414417),(1840,1414215499172503602),(1841,1013412731167056011),(1842,5111627788824797183853636775968800),(1843,100616723611694),(1844,14295490707),(1847,837755296960430113),(1850,12766281925968196763674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c0a7854d09e5 0x53e06785ab0b86 0x1f6a27cca151309 0x36522b7cc9f176a) (w 0x121424a4859839a 0x10c42a6853107ca 0x259c1128d7d1732 0x53c2d582e70b86)) (q (w 0x33e067833f02c2 0x36ca0a7c2b31751 0x216e3af87791a0a 0x6b43988e630e1d) (w 0x25847234a0f8352 0x283c39586c31c16 0x6a43a44a0f82ea 0x24c7224a158e5a))) (q (q (w 0x2c1450780fb031a 0xed40be8a14941f 0x125429c8afe82fb 0x28561908cda876b) (w 0x1da257fca1d0881 0x397a569c7c715a6 0x1f1c38d8bb588a2 0x28e2665c7d50ea2)) (q (w 0x1c74682c40f08a2 0x34143884d71989e 0x18c11d8d7117a6 0x172c2d08b910642) (w 0x14cc29c818302fe 0x311c24a84970b46 0x17e46278a810322 0x19cc4418a449723)))) (q (q (q (w 0x25da5e9c37d0762 0x2f4c5ab8d711076 0x4a441f483b989e 0x1d3c395840f064e) (w 0x2e44232883b0ea6 0x19ca094ca810322 0x2c4c228808116e6 0x1f143a38729081e)) (q (w 0x4a60c881290fc6 0x4a407e88b71179 0x70c4c88a811996 0x282433a4129914a) (w 0xdf423283b1188e 0x2d3c388483b97a6 0x1dac669871c9413 0x313c5938a091076))) (q (q (w 0x45440c483b90b6 0x2d3e1be8cc89033 0x178423285a3188d 0x19d44418703148a) (w 0x2dce1be8b4f0ce6 0x23407683271655 0x2dcc3a4874f0e56 0x1dac59a8d529657)) (q (w 0x2cae42d8b2b0ea6 0x1744b482651889 0x1040a6852d00ae 0xb544c68a551a56) (w 0x20ec59589b10912 0x2294406812915a6 0xb9c5d280cf097a 0x13fc2198191082e))))) (q (q (q (q (w 0x4a60b084fb11b6 0x203420bc87f1991 0x1f64452837d1c96 0x12f409487f50eae) (w 0x64427d8ba502c2 0x1da4669871a8253 0x8ec4d4483b8ea2 0x119408686591756)) (q (w 0x19665228bc512fa 0x1a6456e8c290879 0x196435786ab106e 0x19660c88b27081e) (w 0x1964388829b1411 0xcd44584659964e 0x64442d883b0cb2 0x5e40ab80a68cb3))) (q (q (w 0x17f437488370c36 0x1574228829b0ae6 0x1fd43ab876f0e42 0x22944068b270cb2) (w 0x4a44e781cd0322 0x12f446d84ff172a 0x13ec5d280cf02c2 0x55e2078c368253)) (q (w 0x13ee16882450de5 0x284232cc65d1755 0x1ec002465d94da 0x10f42538bc5008a) (w 0x142435a88cd1106 0x1c4c002c40f089e 0xd7a406c76d0ec2 0x2b0227dc36109f6)))) (q (q (q (w 0x55c38e485b842a 0x22c642686f690ff 0x125c24d84651425 0x85c07f895291b7) (w 0x17409981e292d3 0x1f324becc450c1e 0x229c38449a99a8a 0x4cc0f34a098d56)) (q (w 0x15341f586689423 0x23b4173858f1572 0x13be27584ef1b9a 0x1b7423183ab1265) (w 0x113436b870d10e6 0x1c24484892e8757 0x82c698458f8ffa 0x8542a346698ada))) (q (q (w 0xd72476c56d07de 0x284e426813303c6 0x2f2a32eca6d0cba 0x5844524a458ada) (w 0x11341d585fc94db 0x1f3402f87090532 0x28421d5c7d50f8e 0x103c2204a11826e)) (q (w 0x2b4e38487789583 0x1dc2508ca1106bd 0x2c9c41b8179101a 0x12a405a86af1096) (w 0x55425e810d02ca 0x27b4014835f15bb 0x2cae02f8a8114ce 0x28425b9c55d0ff9)))))) (q (q (q (q (q (w 0x13dc21584331656 0xed423284850b2e 0x13bc53685190756 0x12f406781610252) (w 0x1ad4521851c876b 0x12541f38ac1119a 0x27cc65c83630b2e 0x26440c581e700ee)) (q (w 0x1bda28ec5190b1e 0x163e5d58659001a 0x165c1b1823b12fd 0xeac0b0858f08ca) (w 0x147425e8519019e 0x146406783ab02c2 0x83c18c451d897a 0x147432cc2d51906))) (q (q (w 0x12f406785190756 0x149c0b4816706ca 0xeac1da838f0716 0x58409484ef0a32) (w 0x147653684bd019e 0x1c37b85971349 0xeac1da81670a3a 0x13bc06784bd0a32)) (q (w 0xeae53681610252 0x17c2ae8d451a81 0xed63ea87c70f9a 0x25f220bc417125d) (w 0x30d451c451d92d2 0x8e24bec723081e 0x226c1d982770642 0x11341ff86bf0cfa)))) (q (q (q (w 0x35c4647854f12fa 0xfc426823b0492 0xd840c882b9189e 0x4bc57481bb06be) (w 0x4dc509403f80be 0xffe2c889468473 0x2b341af85919756 0xc0c1d949478472)) (q (w 0x11e401f894692ff 0xf8425e84ef076a 0x2b741ff835e807f 0x299c4f684650052) (w 0x17c01f8a81134a 0x13bc1da84330856 0x13bc1da851d097a 0x327c20b4029897a))) (q (q (w 0x21fa01fc7fd0fb6 0x1f8a1ffc509112e 0x11341ff8c9f1486 0x213465c8c4f007e) (w 0x17c0c589f306c6 0x25dc232858e807f 0x290c39443ff8ffa 0x8ec02c8621045e)) (q (w 0x342c883628b1f 0x35c4425858e8b23 0x164411d8059045e 0xfc02f83ff1162) (w 0x3a01fc38f06ca 0x11e401f88b11362 0x153c2a1403f871e 0x1c1f7800b15ce))))) (q (q (q (q (w 0x59c1c78169007e 0x10cc21583e10052 0x12f427783b508f2 0xfe11c88b08053) (w 0x2dda0b3c0ed1a75 0xa427b4169811a 0x2d2c53683ab0dfe 0x4a4067816109de)) (q (w 0x265c3328d3e8053 0x151427d8549025e 0x19741f782150cd2 0x2a3a117c56d0fe2) (w 0x291438682870a32 0x367438082910416 0xe2c1c7892f0bfa 0x15742b6822f06ca))) (q (q (w 0x25ac6a0420b889a 0x13bc3f6820b0f52 0x1fd43e587d90aba 0x33c0b084bd0052) (w 0x23346bd40298252 0x24cc57b86dd13ce 0x26841e08291045a 0x82e22681bd19fa)) (q (w 0x8be3b48d8f0e6d 0x17f457b8dad1621 0x33f410583650732 0x17c0d187b5045e) (w 0x1f34207844d114a 0x202c4be420b8faa 0x11345938b58845f 0x6440e3822f0757)))) (q (q (q (w 0x8ec02a82d101ca 0xfc1b08acd06be 0xfe02f83870472 0x71c1b0823b045d) (w 0x36fa02ac38702ca 0x9744f383610bba 0x1541e183c11712 0x12f43fc8771011a)) (q (w 0x71c1d54055870e 0x20320b2c4bd0322 0x8be59385dd02f2 0x365c22689330f3d) (w 0x1aac41b88fb045e 0x8b41488bc50d5e 0x369c1b0422f8672 0xf0c1e0822f021a))) (q (q (w 0xfc003805502ca 0x17c1c38155097a 0x12f410588a519d6 0x33ac3b7403f89de) (w 0x1cf43d487bb1b1e 0x1fb41c388a50a3a 0xa4277803f0f96 0x4a40678161097a)) (q (w 0xfe12581e28053 0x1560db83271a95 0x3222094c36501c9 0x121424584af12ce) (w 0x352c4a288e882cb 0x8be60d80288417 0x22bc1908d4b1a01 0x1f3425e87510362))))))) (q (q (q (q (q (q (w 0x1d8c27942398f8e 0xa40b085ab0472 0x33e067822f0fa2 0x1bc42e1852f0449) (w 0x33c01481610b56 0x118c07389da844b 0x1452117c44d197a 0xeae22d82398386)) (q (w 0xed603f82a511cd 0x259a1ffc191141d 0x15464544338b56 0xe345a885ed0502) (w 0x59458784330722 0x306c2d58225097a 0x29b402f81610052 0x122e2938dc282cb))) (q (q (w 0x22446ad8101162d 0x121462344af838a 0x2b6c1e184af161e 0xce46cf8a770146) (w 0x22ac45785c312ce 0x5840b283891942 0x59601485ab044a 0xe4c45586eb09e5)) (q (w 0xa40b0822502ca 0x183c02e8c4482cb 0xe4432c8526844b 0x25a40f38225071a) (w 0x16ac15a84770dce 0xad44ef80ce856b 0x58401481650b56 0x33e53a8ab88053)))) (q (q (q (w 0xc7c5c380f703c5 0xc8415f891082c3 0x5961098af9063e 0x1d4a15ac3390ef5) (w 0xb3424644af837e 0x39d434087d4891b 0xcec19c8b4489df 0x5dc40f8cae89ef)) (q (w 0xcd45f389de89f7 0x14b62968d4c8a3b 0x377a2a2c07f02f5 0x2942b687b10536) (w 0x15cc12d8a5c8b1f 0x315c3f945918aea 0x15b408981150fa6 0x363c226805f14d6))) (q (q (w 0x2eec3ae874501da 0x7340e081c70ff6 0x1f4a32cc19105fe 0x231c2eb8807151a) (w 0x15ca32ec56d114a 0x1ec414d82790aa2 0x6f43ae865d0ccb 0x197402f4669887a)) (q (w 0x1d74052866917ea 0x33843fd4681837a 0x239a375c191038a 0x359c14c883f0c9e) (w 0x1fea327c08d0532 0x1d8e221844d0a2a 0x13443f988c7100d 0xc14488477b898a))))) (q (q (q (q (w 0x44c68489850616 0x1ea63e9875d11c6 0x10fa3e8c5d116c1 0x1214703480d943a) (w 0xa94435484d8a22 0x136c539487f80fe 0x144428a8891112f 0x174445249119002)) (q (w 0x36402b86c0928f 0x33a4b3c18d0312 0x25f640080cf89ba 0x7244edc3b50e4d) (w 0xc9c076897d0a22 0x2062507c745033a 0x175c40387f306fa 0x1ea43ae88a5128e))) (q (q (w 0x1ea63a2819d141e 0x6743d4864f0f61 0x67432747a98e8a 0x37408448198e8a) (w 0x184c4728605007a 0x22424f84a10d16 0x21cc42b8829010a 0x19dc33d88150c46)) (q (w 0x67419380ed0ce6 0x1a2a507c2a1089a 0x2452508c49f0942 0x21404482ed017e) (w 0x20dc31288570216 0x3b4415850b0d7e 0x201c4a387d28217 0xbb647289e306ce)))) (q (q (q (w 0xcf4344821b1511 0x108c24f84a10437 0x15cc231882905f6 0x23ec43985cb0b86) (w 0x28f433c867b0a92 0x11340ce83a90766 0x28441768ccc8c4b 0x206402f8799141e)) (q (w 0x1ea43fd86250542 0x1fa417f8745064e 0x146c4df42ed8ffe 0x158c54a49158ada) (w 0x265a4dfc9e319ae 0x233447d86c50842 0x283e22686b50d72 0x107c21189ab0d89))) (q (q (w 0x1b3c2a58a0f08c6 0x1f42349c44d0d26 0xd9c6ba87d3048a 0x333448a89bf100e) (w 0xb84226881900be 0x674150869311ca 0x1fec40086250f32 0xbfc3a283270f52)) (q (w 0x422170c7ff0fd2 0x224302803d017e 0x188c42b8177010a 0xb843398677102a) (w 0x128417686930c26 0xa840ce80ed0f32 0xc9c3d487fb0c4a 0x1ffc3f482ff0e8a)))))) (q (q (q (q (q (w 0x1afc33e8ccc807b 0xa8401e850b0216 0x2942268625053a 0xc9c3cc87e90ffe) (w 0x1ea43fd8745033a 0xcf201ec2ff1776 0xf44ed40bf85f6 0x2eec0768327033a)) (q (w 0x144201ec74505fe 0x24fc1ef845d039a 0x27e2085c3dd1506 0x10fc23580490112) (w 0x234c34c84a90956 0xf9c350862d0c62 0x40424a8115017a 0x24d449e84850fe6))) (q (q (w 0x2534288875d097a 0xf940e688f108fa 0x1e643f4880108ba 0x2eec01e87e10e8a) (w 0x2e2024c44305fe 0x23402f864d10b6 0x18c2170c72700ee 0xbb60cf817b1792)) (q (w 0xd9e0e38d5f0cb1 0x17c1b3856d05c1 0x10bc3fd82ed011a 0x42c2a4804908b2) (w 0x1d14076880107ba 0xbfc63e87271776 0x126403803d0fc2 0xf1442d826109ed)))) (q (q (q (w 0x23402f856d0c9a 0x1c9c3f0880100ee 0x9c11b8a7e8217 0x171c51383bc804f) (w 0x9ac6ba8339056a 0xbfc63e8801004e 0xad42c085c6804f 0x9c1588d750672)) (q (w 0x1c9c17f8c7d1002 0xd9c3fd40278fc2 0x201c0248027039a 0x9e393803d0fc2) (w 0x404347801507d1 0x126c56186390093 0x142c1f384090942 0x1a6435a843f087a))) (q (q (w 0x23469d8631102a 0x1fcc2e788a50f62 0x133c26284cb089a 0x19643fd875d097a) (w 0x1ffc0c881cd038e 0x1f843a280ed0fd2 0x8de17f8bbb007a 0xa542a58551132d)) (q (w 0x13da135ccd11a5a 0x15b432683c51142 0xfa4011826b00be 0x1a2431c86cd0d1e) (w 0x142c20f849f0942 0x1ad421f843d08c6 0x18c440a88fb0d32 0x42c3fd8857033e))))) (q (q (q (q (w 0x9c11b89110ec6 0x1fa43ff880118fa 0xf43f0874501da 0x9e39382ff1776) (w 0x354080851b11d9 0x10fc1f384950936 0x66c0bd86310d32 0x114403f874501da)) (q (w 0x199417f8bbb004e 0x23ec3298699087a 0x11440cd817b0c62 0x2eec076802700fe) (w 0x2922013c74505fe 0x12e4233846d0a92 0x4c43628409096a 0x18e43ae87f30d1e))) (q (q (w 0x12f426884cd0986 0x142c231849f0942 0x1fa43ff86bf0dd2 0xf622680270e8a) (w 0xa94097839f0e4d 0x25cc1d987d30eba 0x9c3a2832714b6 0x3ec07a86c08217)) (q (w 0x8de0de8b25031a 0x57c30284830d45 0xdd437280c70bc2 0x5043f987d30952) (w 0x43436080430286 0x6340c580fb01ea 0x31e01387990fd2 0xa8c1bf81191629)))) (q (q (q (w 0x2f142078553053e 0x1fcc2ae8933125e 0x196439380790d02 0x1c3447d8703018e) (w 0x1ad435c86b71106 0x8dc3ae84d10a12 0x18a4306810b0fc2 0x9c01e867d1136)) (q (w 0x263a01ec44d00ee 0x130c3ae87f30376 0x9846ba407989a2 0x193463e81c11132) (w 0x1afc33e810b0fc2 0x17c2b680790a12 0x5403d808b0e4e 0x9c17f8801007a))) (q (q (w 0x63201ec44d00ee 0x32e40f0807981ea 0xf9c3ae85470376 0x23b43f98b7504ae) (w 0x22943e9851b0b9e 0x57e226856d128e 0x1fcc3ae82570fa5 0x1b040a18cb90282)) (q (w 0x6340c580fb01ea 0x2efc10d85ca84c3 0x26cc285855b0942 0x133c47d88730a92) (w 0x19ec51e84bd0996 0x2c4c14c80550cf2 0x7043ae87e1064e 0xbfc3f487ff0376)))))))) (q (q (q (q (q (q (q (w 0x15622680270e8a 0x9c0af87b104c2 0x86e72e87e082bf 0x1d7429f82370a92) (w 0x1fcc5ba825707ce 0x22943e9851b0b9e 0x2fd402f856d128e 0xf4403815f0e4e)) (q (w 0x1dc0138745089a 0x143c5ef8a50807b 0x29d45ba889107ce 0x57e40085cf0fe6) (w 0x7144e78e2f0a29 0x2f8c2a4821b04d7 0x20402f88a502be 0x1d1440080a508a2))) (q (q (w 0x57e01e87fb004e 0x12143f98d350929 0x14542888bb1126a 0x1c9c0e183ab0ec6) (w 0x200401e87fb02be 0x22c3d8403d804e 0x2e4263864d018e 0x1b040a180530fe6)) (q (w 0x6340c580fb01ea 0x31f411b81c10eba 0x9c403810b0fc2 0x1834314867d00ee) (w 0x1a5c38188d30d3a 0x1fea045c727007a 0x1dea0afc2611222 0x1d7423180551be2)))) (q (q (q (w 0x57c0e181bb0ff6 0x1ad403b80270116 0x156393803d119a 0x2f143fd84bd1cb1) (w 0x1f4c3f9811d04ae 0x22e2b68947118e 0x18a437584c7018d 0x233435a87030c1a)) (q (w 0x1d74045880700f6 0x27743f08077046e 0x19f402a808100be 0x1a5c46987450d3a) (w 0x1fea03dc027007a 0x197425e84d11cb2 0x22c403807b0fe6 0x27743f082370eba))) (q (q (w 0x1c0c02a808100be 0x1a7434b867d11a6 0x9c3a28077007a 0x62c07d8e5a807b) (w 0x1fea02ac8cb031a 0x10143bd88c704d6 0x232c25e86c10286 0x15405289ed00aa)) (q (w 0x24c360407b804e 0x15403d8727153a 0x1fea03dc0271196 0x1ec3f984c50a22) (w 0x23c059407b897a 0x35d436080690562 0x253402082b501ea 0x252453a83e508be))))) (q (q (q (q (w 0x20044e785151502 0x2d62045c02705fe 0x1fcc04587fb089a 0x150a063c07b007a) (w 0xf0453b82190b82 0xa445d4415f8786 0xe6c3e98d75108e 0xbfc40083970712)) (q (w 0x8642e7815e8433 0xf9c3d88923100e 0x23ec381843f0cba 0x1ae435b889b119a) (w 0x113423186bf0d6a 0x146c02a807b007a 0x1ee17f8027018e 0x244428883dd1269))) (q (q (w 0x1ec3fd815f8a2a 0x39203dc801018e 0x55a063c1311196 0x22c3fd81578986) (w 0x268413380c70fe6 0x279c1cc87b10e4e 0x201c63e8d75113e 0x1d7467e82ff1002)) (q (w 0x1f4a063c02700f6 0x2c2c3e887f3075a 0x99c12e87b118aa 0xa446ba88a10c8a) (w 0xe744cc89a10676 0x1ec3ae8cfd018e 0xf401382ff1002 0xf42628b5880f7)))) (q (q (q (w 0x70462a81bd0eba 0x9c03d81c50ff6 0x23ec3818668818f 0x1ae435b889b119a) (w 0xf423186bf0d6a 0x1fec0e08c550e4e 0x126a10cc027038a 0xf9c20484b902fe)) (q (w 0x5fe013843f087a 0x15cc3e9855b1405 0x233444d86dd0b1e 0x1ec414d817f0d3a) (w 0x1dec40385f70ada 0x1fcc10c84bd09a2 0x1c9c62a87fb018e 0x6f40e081c50eba))) (q (q (w 0x1ee01e802700f6 0x2e04063c1bb11c5 0x15b404b828b00aa 0xecc02f87270522) (w 0x9c58983af13ba 0x1d1403d87e1064e 0xb943bd80de80ab 0x12e4084830f0bee)) (q (w 0xfa400080170046 0x2844454861f0cfe 0x1fa43ff84bd083e 0x1d14250849f0812) (w 0x2a04360814301ce 0xf9c24d849501aa 0xc9c2858463004e 0x197c3a2807b0fc2)))))) (q (q (q (q (q (w 0x19ec43986770c46 0x19cc466843d087e 0x37aa000c03d00aa 0x25843938cf10a92) (w 0x146c06a86c10286 0x1fec54084950936 0x9c21f83e70002 0x233403d87e1007a)) (q (w 0x15433c88fb0ce6 0x113411c87fa8003 0x2e200bc44318aa 0x2584011c29100a6) (w 0x153c3608a3d011e 0x253454180f50a92 0x70c28a89110a22 0x1f8419380171002))) (q (q (w 0x9c540874500f6 0x170c1f38a9880ab 0x23342a4843f17c6 0x27741528673147a) (w 0xf440080550e4e 0x1d1403d87e1064e 0x15601380170002 0x277406fcc490ce5)) (q (w 0x9844a380c68213 0x17c04b810b100e 0x1c9c1938b13075e 0x1fcc02a87fb0212) (w 0xf403d87e10002 0x37c3a28027002e 0x5c00087f3007a 0x25f42884001804e)))) (q (q (q (w 0x6a43fd803d8eba 0x22a02ac191036e 0x1f840c8880102be 0x1ee3a2800100aa) (w 0x33f46d689e71ae9 0x6d40d587270eba 0x1543f0807b0ff6 0x1d1417f88010002)) (q (w 0x205c52d4001804e 0x152451e4055908a 0x1ee2e385c30642 0x22e19082911bdd) (w 0x31e148829b1bdd 0x37446dc8ae30f61 0x1f0c19a8a8b19b6 0x22c1d740df8002))) (q (q (w 0x1d12045c3b11992 0x65c01e4109833a 0xdf4435403d8322 0x25344be80e70eba) (w 0x14444aa88071c5e 0x23440089110a2a 0x42e3bb803d0532 0xba41bc832b0c0d)) (q (w 0x21520afc86b11ce 0x18141f3874b009e 0x3ac074849b021e 0x1d14046815f01ce) (w 0x1ffc4be804f8eba 0x1a0c14c87990fd2 0x43e3bb803d0002 0x1e643f487ff009d))))) (q (q (q (q (w 0xf400086830532 0x9541d8404f8eee 0x19f444d86070036 0x28f437483290656) (w 0x57e324829919e2 0x233424d83e714ad 0x304c33980e701d2 0x15242e583210766)) (q (w 0x7243a2872702be 0x43c2878443009e 0xa64341803d0216 0x43cc87e90ffe) (w 0x146c433403d8eee 0x42e0738544809f 0x1ba4190883715f2 0x13c2a48cf1147a))) (q (q (w 0x43e1872718aa 0x43e01e805f0eee 0x3dc1548c4d11e9 0x2be466d85c70632) (w 0x2c7a0afc9b10426 0x1b040b0817f81ee 0x43e18bef050e 0xaa419885fe832f)) (q (w 0x65c148810f02be 0x20044528a551362 0xf402f82130ada 0x171a01ec0010f86) (w 0xf2087c33117ca 0x18c201ec7770212 0x17140bd854917ba 0x193417a807f0336)))) (q (q (q (w 0x2fc45ea80e70522 0x242c1098af919b6 0x1f0c3f083351002 0x152468841098002) (w 0x257406f85c5104e 0xcd405280c71b16 0x37e0fd80010f86 0x298c0738e0119a1)) (q (w 0xcbc68e82910406 0x1c9c0e68981078a 0x1ec4046833501be 0x1f0c3f087450212) (w 0x37e3bb803d0002 0x26041e282650bfd 0x57e19a81cd0666 0x80c41b810b0639))) (q (q (w 0x23459486570dd2 0x42c2a48bd88217 0x3154063819b0217 0x1ec406f815f0e4e) (w 0x1f8419a87450212 0x1ddc00087c3007a 0x14dc6ab8a3c807b 0x2fd455140df8a92)) (q (w 0x13c19087b10766 0x1c9c15280df0b96 0x7140e180170fc2 0x125c42683e70322) (w 0x1f0c40080fd0936 0x1d1200bc03d0002 0xa941908a3d0366 0x1ec45fa8656807b))))))) (q (q (q (q (q (q (w 0xf418e8af90406 0x1c9c00087c3054a 0x2fd413d403d98aa 0x1f0c10182130f62) (w 0x154421e404f8002 0x15cc5fa827901bf 0x19e441388cd11f6 0x1c9c1528c550ce6)) (q (w 0x57e406817a8213 0x1f820cbc0f711e5 0x43e181a30532 0x2fc210cc0170ff6) (w 0x108c2b9421b821e 0x114c35a86dd0a12 0x9560468776846f 0x7c412d89430ae1))) (q (q (w 0x1a2419083290656 0x1b7411b883f1992 0x1e643f487ff0ce6 0x43e181a30fc2) (w 0x23f211bc0170ff6 0x22a433c8ccf08a6 0x12c2fd83b30d92 0x9e407480eb020a)) (q (w 0x9540bd827b02f2 0x1d1411b8815104e 0x6943cc87e90ffe 0x43e181a30fc2) (w 0x95600b87fb0eee 0x1422130c08d087d 0x86a135c4450982 0x17c40082131216)))) (q (q (q (w 0xcd400b87fb0346 0x86e00087c30fc2 0x142a170c0f70d81 0x185c35a80a9020e) (w 0x18c440a82a5076a 0x2440bd87271bc2 0x86c00b87fb00ee 0x457c87c285cb)) (q (w 0xbb600087c301fa 0x1d32170c0ff05c1 0x84c18c8aed0066 0xc3e00087c30ada) (w 0x237c125810f05bd 0x694109831905ca 0x5c3fd821b0eee 0x39c1878745001a))) (q (q (w 0x2be400087c305da 0x125a172c0010f86 0xb9418983111b36 0xc7a176c0010f86) (w 0x84c00087c305c2 0x43e182ed05c3 0xc3e5e683b285db 0xa9414280950e4d)) (q (w 0x1b04226830f0522 0x9141c885d1191a 0xcc42ff832105da 0xb943a281b7066e) (w 0x5c3fd80010f86 0x15b432042858436 0x17fc00383910ba2 0x1f0c17283370662))))) (q (q (q (q (w 0x3943ae42ed8002 0x1446f081d51ada 0x5c3fd80770122 0xb94198821b0752) (w 0x1ddc00680010f86 0xecc6f08bcc861f 0x17fc19082910552 0x1d140db83370662)) (q (w 0x1fec00087c305ca 0x2252197c21b002e 0xcdc19885ff048e 0x15b400087c305ca) (w 0x1f0a197c285065e 0xc3a1b3c00111be 0x1fcc1b380570132 0xa14123832f0b9e))) (q (q (w 0xb9419b83310bfe 0x1dda187c0010f86 0x237c03b80991aee 0x29343ae8673102a) (w 0x1f4c18783650742 0xc84142824705da 0x6dc19b83310bfe 0x43e182e50e8a)) (q (w 0xa1610d80170ff6 0xcc42ff824711bd 0x43e182e5066e 0xebc094875c85db) (w 0x1fec3a281b712e6 0x338a094c21b002e 0x142407480eb0942 0x205443985450a16)))) (q (q (q (w 0x1ddc09486730cf6 0x26439381d51bc2 0xbb4048805700a2 0x1fa43ff800d0086) (w 0xcc419083a90f32 0x1f0c1728745036e 0x86c00b87fb0002 0x1812094c285100e)) (q (w 0x128466b82ed81d2 0x14240bc817b009a 0x37843bb843d0a16 0x1ffc00a809b012a) (w 0x1fec0db87990fd2 0x205403b821b002e 0x19ec4398673119a 0x3cc6f0864a802b))) (q (q (w 0x1fec00087c3013a 0x1b0433988cd002e 0x335c0268604861f 0x12842268509087a) (w 0x6dc3cc87e90ffe 0x86c00b87fb0e8a 0x18fa197c285100e 0x20a4283844919aa)) (q (w 0x5e40bd80eb065e 0x1fa43ff80970eee 0x86c00b87fb036e 0x19cc466881500ee) (w 0x1b0405e867b10e6 0x1d141428807002a 0x142205ec1290002 0x4ac09f8de111fe)))))) (q (q (q (q (q (w 0x1b0405e809d061e 0x6dc33d8873002a 0x86c00b87fb0e8a 0x560948285100e) (w 0x1c9a05ec2d318c5 0x2f43608095054a 0x1d743e98365048a 0xecc4b98a5b075e)) (q (w 0xcc42ff8321002a 0xb943a281b7066e 0x5c3fd80010f86 0x4a414288070436) (w 0xafc170401586ce 0x296c33986630686 0x8ec12287d306da 0xa144038129002a))) (q (q (w 0xcdc19885ff0642 0x1f0c1728745036e 0x86c00b87fb0002 0x25609d8c5c802b) (w 0x5ea05ec22d1a45 0x6dc3a241299a2e 0x86c00b87fb0277 0x1f0c07e8776850b)) (q (w 0x87c13b42e18002 0x128424f825485cb 0x543d880170ff6 0x5404687b084ab) (w 0x127c1eb430f85c2 0x142420f84a1065f 0x1ffc226843d0a16 0x1d1400b87fb0fd2)))) (q (q (q (w 0x1ad431886990002 0x39c187817b102a 0x2bd2142c2e1050a 0x304025801f043e) (w 0x5ec0bc827b04f2 0x87e17488371136 0x30400f804b0c09 0x34ec0bc827b04f2)) (q (w 0x7e0468815104e 0x622025c2550e89 0x1f4a12ac12f0376 0x96c63b86430482) (w 0xec419082e9044e 0x1afc33e889b0766 0x200427e83a51042 0x43e187990ffe))) (q (q (w 0xa1410d80170ff6 0xb8600a87b10432 0xff413880650155 0xd9432185910476) (w 0xecc1d882e9044e 0x19f444d861b11f6 0x208435f86b90ab6 0x94422b84fd074a)) (q (w 0x209c36e85908157 0xf402783f9044e 0x43e18799063a 0xecc1748321050a) (w 0x1c9c22b81090762 0x1ec410c80170ff6 0xb8201ec21b002a 0x1c9c15c803d0156))))) (q (q (q (q (w 0x1fec00087990ffe 0x86410d83a9002e 0x180201ec0150f62 0xba4113825b0b7e) (w 0x23ec1d983b10ae6 0x142c35f86b90cfa 0x43cc87ff13e2 0x86410d80170ff6)) (q (w 0x2972027c0150f62 0x17442f840ab844e 0xb8617286428213 0x5c3fd844d009d) (w 0xb961018902809f 0x23346a084210d89 0x127c1978237099e 0x6ec3ae87450942))) (q (q (w 0x18ec24b869112ce 0x86c3f487ff1502 0x864025803d050a 0x113402780150f62) (w 0x600080170ff6 0x19f41d9821f0761 0x19f444d8d58802b 0x86c09d8000807b)) (q (w 0x3092000c0170ff6 0xeac55c4017801a 0x1134468404b8a22 0x26cc1b285f2809f) (w 0x1ae433e88fb0762 0x113414c850b0d7e 0x86614d88128277 0x129a10dc14516d1)))) (q (q (q (w 0x24469b421f8986 0x51c06a8904846f 0x1a5421f42858bae 0xcbe50489ea861f) (w 0x130c3ed84c7095d 0xd9e10985468687 0x1a821bccba1031d 0xf9c130439f8d52)) (q (w 0x171c17b85ee874b 0x6743a343b58b6e 0xf5e13d805e877b 0xff6007800b1875) (w 0xcf458c81fd17e5 0x10865ad83f0880b 0x25c2217c5cd0b31 0x2ec428944498b9e))) (q (q (w 0x72428844538386 0x344a23ec4f108bb 0x2fc2241c1c30756 0x6fc28844af8b82) (w 0x110c21e44cb89e2 0x18c425e86990a1e 0x133e20781791b7a 0x1f2a27bc1411ab9)) (q (w 0x1f6a27dc90709f6 0x171a27eccb5193e 0x28f2283c5b716b6 0xa941d8453f8532) (w 0x163e15285728b03 0x183a2c8c3911645 0x175c72145998baa 0x17fe1c38b468be7))))))))) (q (q (q (q (q (q (q (q (w 0x20fa307c40f13a9 0x95c3b746138ce6 0x187e3a487690ee2 0x9da311c5310b85) (w 0x19f444d83b30606 0xdf426384168c4b 0x18ee19c8d6e8c53 0x2fe2e180bf0b95)) (q (w 0x2ac2320c339077d 0x190e14c883f011a 0xb72326c4c308c5 0x115c284465981b6) (w 0x9a45cc84208cbb 0x12aa210c5d104ba 0x19b4647465f898a 0x19961228b6305ea))) (q (q (w 0x19a60fe85b716c5 0xd722ddc2a50b75 0x2d12336c35f0dea 0x1eda33bc38f0716) (w 0x90458846819ca2 0x1a2a347c27b04fa 0x35ca348c44b088e 0x1a4e1e183c1045a)) (q (w 0x151232fc11d0cbd 0x1a8640a88cd15fe 0x1a8e58b8963129d 0x1aa62b68b1b11bd) (w 0x2fbc14780910579 0x84c53d46c18496 0x1bae14c82768dcb 0xcd44c08ddd0789)))) (q (q (q (w 0x1d164448dfc8deb 0x33da3a6c2c51982 0x26ca3aecdfd0226 0x15b446347638c12) (w 0x51c37c89048eef 0x3443d74147801a 0x1d8e3b18cc88ef7 0x36da3ccc3271661)) (q (w 0xe4c4d347a98726 0x1ec659987fc8f5f 0x1f0e152881d13b1 0x2823e9c1a110fd) (w 0x1bcc3b28c5118c2 0xc4c47c82cb1362 0x1d245da87128143 0x30d23b2c76b0ef2))) (q (q (w 0x23ec2ba87e9889a 0x23fc3b2817b0c62 0x2cbc2eb80e50a92 0xa441328c0103aa) (w 0x39c2b68cdb0d82 0x14402b802b00ee 0x26c404880991096 0xc5c18982cb05a6)) (q (w 0x31ba050c0990142 0xc4c2e38d3317c2 0x172a050c0910142 0x31841e246c18a9a) (w 0x1d960c885dd1416 0x24ca3f9c0ff1bd1 0x15744e147fb8532 0x1dbc3bc8749098e))))) (q (q (q (q (w 0x117655c845c8fff 0x20063bc855d0ae1 0x13b627685d10b21 0x123e699848f18dd) (w 0x17a2c8c37d082d 0x92c46f4807851e 0x357240cc7f31027 0x206402b80a1148a)) (q (w 0xc4c47c87f30a36 0x121c23d40a185aa 0x286050805e890f 0x5bc1b0843516cd) (w 0x5f427881370212 0xf0407e87f30ba2 0x145a40cc3130322 0x5bc03680671c5e))) (q (q (w 0x15340be81371572 0x1fcc16a88190b96 0x6441e080fd11f2 0x23e407e87650626) (w 0x26c437940678626 0xc4c47c82cb0aca 0x172c2e385b5179e 0x5be084831311f2)) (q (w 0x23a43b88dbd0fd9 0x23447487708a2f 0x9c414885178a2e 0x52402989b10de6) (w 0x15240338361021a 0x171c2f384bd0b96 0xc4c050816f11f2 0x1fcc07e85d10596)))) (q (q (q (w 0xd4c4d88d5c8bcf 0xc4c47c87f30bce 0x9c612482708bcf 0x31ea247c48f0b8d) (w 0x8bc47547658626 0x1dc422687fe845f 0x1d2c65e8c9a8fff 0x23fc3ff808d045e)) (q (w 0x14cc2e38c570b46 0x8be2a480e707ce 0x9c40e9826f189d 0x23fc28b8291077e) (w 0x43402b814900a6 0x8bc2a385f706c2 0x146c2e582490a92 0x4dc035848e845f))) (q (q (w 0xb543b286f3045e 0x3f43f983170596 0x19c050831311f2 0x110c287406b8bce) (w 0x9be14c87e2845f 0x143c24a84430749 0x39c69d86310d32 0x143a1d2c5c718a6)) (q (w 0x23e41df8c611c5e 0x171c63783df1a66 0xefe18982d500d6 0x1de41be829913ed) (w 0x2841d2876b0e92 0x1ac2e38d3300ce 0xc4c16a82cb01fa 0x171c63788f1077e)))))) (q (q (q (q (q (w 0x5bc033c06b0626 0x28436088908143 0xc4c47c806b00ce 0x1ae2f485c680cf) (w 0x26c42e38d5d18a5 0x171a050c8f9096e 0x17e42e58dd3090e 0xd341a7806b0142)) (q (w 0xb4c16587f300ce 0x1dc2033c31305aa 0x235c65f406b8c8e 0x2cb43ed40a19a76) (w 0xb2e1c9817c82df 0x1a600380690171 0x2cda189c40f0e29 0x1d621a6c33511f2))) (q (q (w 0x1f343f687fd1bce 0xb9c67f43a591fe 0x123e0e18b08877f 0x17a28bc81519b9) (w 0x114421f45e78552 0x15c41fb80aa8bd3 0x8ac4868c8e87ef 0x2b540e2880a8d83)) (q (w 0x12346dc4765878a 0x70415982b11302 0x1fce5ea833515aa 0xf146dc82650919) (w 0x2f5419a83331302 0x17342d58a768667 0x1d163a28984891b 0x1d1228ec51d092d)))) (q (q (q (w 0x2f5418e82bf01ce 0x324c42447ff866a 0xc7240cc89b106e 0xcd45ea881d80ce) (w 0xd401989529043 0x1b0429388b28067 0xb542ea895904be 0x78a01ac2f70456)) (q (w 0x1b062ea8c450ef6 0xc6c18f80350b31 0x7f43e8403585aa 0xc622cccb670ad6) (w 0x3471547d1903a 0x21261f683e4903b 0x83610683370fa1 0x9a425c1a90e8d))) (q (q (w 0x50470640278b7a 0x8962ea8224909b 0x1ea2217c5ab085d 0x17443d747a98ba2) (w 0x215e2e68e128f5f 0x286243fc4d91c51 0x175c71848958256 0x216e2b6885a9167)) (q (w 0x2b12360c2250d81 0x1c45b48d18ada 0x1e36263878c916f 0x252142c00d0509) (w 0x3459c40958bae 0x1e660ce879891af 0xcca034c1f900d1 0xb9c54143338dea))))) (q (q (q (q (w 0x106606a841891c7 0x51a283c5d10a0d 0x99421041478bae 0x159e2cc85668843) (w 0x22c22ccc1411c41 0x6ec02548b18baa 0x1d9614887648097 0x22da350c07f0d41)) (q (w 0x130c21248b78baa 0x19962e88664884b 0x149a002c60f0009 0x389a307c391071a) (w 0x10c45cc48eb8292 0x153430783e50bde 0x7d2218c5ab0a9e 0x183e4f9805913da))) (q (q (w 0x14421b9c37315dd 0x4743ac48f18396 0xe242958da091e7 0x23d602880e48a57) (w 0x30a22dccc910b71 0x231a47ecc35038a 0x2fc429b8a510a6a 0x35942e58da3115e)) (q (w 0x14943bc4907866a 0x1ff40e281cd0a4b 0x24466e78c569217 0xf141328ddb0699) (w 0xf146d88981066a 0x15742ef4915866a 0x15143a4877906ea 0x1ba436f88370e06)))) (q (q (q (w 0x39c2d185491652 0x14744ef85cb018e 0x72c0e28191066a 0x174c452451d922a) (w 0x644085805e927b 0x1da419a80c708a2 0x2cea063c915038a 0x336c069810b821e)) (q (w 0x31c1098c3915f2 0x31e19a88f90a3a 0x35dc31886530d1d 0x80c109805f164e) (w 0x1c6c3948c270ffe 0x64428180c70e22 0x24540e581cd038a 0x147629a85ca818f))) (q (q (w 0x1f446a9872118ae 0x1c5c5938729066a 0x6442818711184e 0x24540e581cd038a) (w 0xcd406387d10426 0x9ec4138d108e2f 0x2f642a487170406 0x1f44109805f164e)) (q (w 0x7140e68335018e 0xe0c1a64717922a 0x1c5a1a6cbd11516 0x1f44107834d0522) (w 0x28b2063c335018e 0x1c5e19a87d10a3a 0x241c06347ff818e 0x1c5c48340c78ffe))))))) (q (q (q (q (q (q (w 0x1c8c0e383328e2f 0x2343ae87591c82 0xafc3e680e70ee2 0x2f54410831d1642) (w 0x17c0d187fd066a 0x2f623aec717018e 0xcd44de83171bb2 0x1d7410b879518ea)) (q (w 0x31c19a805f0346 0x2bb460a891c862f 0x15b461c8af91042 0xd5a3aec3350426) (w 0x1d7418b47ff889a 0x326c09389fc862f 0x1d143ac475d8fda 0xafc07381c7184e))) (q (q (w 0x2f5418e83330fe6 0x6443e680a5066a 0x37da199c8210666 0x68c3fe83331016) (w 0x208438b80c700be 0xccc0858cda8667 0x3419a88f917aa 0x68c702410b862e)) (q (w 0x1c5c085821300be 0x15fc1644333818e 0x24bc2ef811709a6 0x1c0c4808c970bca) (w 0x45e1ba88870da6 0x1d94164c08d0ee1 0x45c328827704fa 0x2fac3ac855d0482)))) (q (q (q (w 0x23e417f87cd0666 0xc5c0068007066a 0x68c3fe820f0406 0x31c085821300be) (w 0x24443f641178e2e 0x6443fe808d1aa6 0x84c02f81a30dea 0x45c08580c70e2e)) (q (w 0x1b7461a89328667 0x9ec3ac882717d6 0x364c3b8808d0666 0x1ff408b834d0522) (w 0x83c109805f0346 0x1c006810b0406 0x23e40638717062e 0x70439440c7866a))) (q (q (w 0x42e04680810ef2 0x167208bc75d0e45 0x3dc0fa41a38682 0x37cc39f431781fe) (w 0x3b43dd43338cb6 0x8c456b43358e7a 0x34dc02f434d91a2 0x1ca4553872089a7)) (q (w 0x30f22bfc71b0e3a 0x1eb42f546f5824e 0x6445d48ace8e2f 0x1d145d48a048e8b) (w 0xb642d047458322 0x8a44dd42d988ee 0x1dc408b87cc8453 0x106e02d841a822f))))) (q (q (q (q (w 0x1686004800d0139 0x2c9c02f8245051d 0x103c3fa475d80ee 0x1d7404684d28ecb) (w 0x1d943d8475d80ee 0x271c13686f28f5b 0x1fb23d8c8c51a0e 0x1dc23f9c7710626)) (q (w 0x30d44fe48218c86 0x1fb420787710e46 0x2c9c627885491a3 0x341c13689c691f3) (w 0x10f45998c3484db 0x1c8c226857e920f 0x1e663cc873e8aff 0x30fa488c1dd00bd))) (q (q (w 0x24563b787690482 0x28ca3ccc7990f79 0xdf43ea493f88ca 0x1f624aec8e10ea2) (w 0x6ec2b449679882 0x50c09f878892fb 0xfb61f681f49303 0x35e06c80d710d1)) (q (w 0x178c17582590c01 0x88e1d883af0446 0x966112824d1889 0x5aa165c3890595) (w 0x2c32179c35b05e6 0x1dd401484d909ae 0x178e4a5808a89b3 0x1dac1be84bd02fa)))) (q (q (q (w 0x1de455c8749018e 0x2eea3bac7751122 0x15aa26cc77509b2 0x11741d147759372) (w 0xedc17b85d1057a 0x14a42e085f50bd6 0x273c62543a38462 0x2ec460382bd0ada)) (q (w 0x8c4294800b001e 0x29046b283e50a1e 0x153429488910746 0x2c9c40c877c8747) (w 0x16e446c43b79076 0xedc3b787570e42 0x23c44e782a700be 0x2c40c884430522))) (q (q (w 0x1c621dbc50f0a22 0x219a22ec74f19a6 0x7f428d8213095e 0x121c5d544af8572) (w 0x2fc6f6828f0b42 0xf7c12e81f9095e 0x2c02257c0b10572 0x1c643da86810c12)) (q (w 0x42de87b70e9e 0x32022dcc0bf0a92 0x132c2dc88670b82 0x7e414882b9095e) (w 0x146c2e785f70212 0x17342fa85110162 0x99413485f10a1e 0xedc1f38a50895f)))))) (q (q (q (q (q (w 0x173c08483df095e 0x99413485f10b9a 0x7fc20187a0876f 0x7f45b885ca895f) (w 0xedc257851103f2 0x99413485f50a1e 0x31c43382b88b73 0x17d41db84af0b72)) (q (w 0x144405885cd0a36 0x99413485f10a1e 0x29441f588908163 0x99413481ff1732) (w 0x2c605884db09d2 0x1f2c08a816d0ea1 0x2c41e1416d9922 0x2bf446a42698736))) (q (q (w 0x12be0d087c2876f 0x19ca274cd630f75 0x11442c745178a2e 0x1c5c24384968b1f) (w 0x98c1ae806715b6 0x16e62e883910be2 0x16e40a483ed0f55 0xd8456d84ed03fe)) (q (w 0xe442e885f104c6 0x13b614c857287db 0x7fc2dcca751121 0x2e621f6c3ed09b6) (w 0xe441f68c4504c6 0x1c746278c6a87db 0x182649880288bd7 0x46412982750485)))) (q (q (q (w 0x155c499801d0236 0x1c3447d8b75178a 0x1ad435c88cd1106 0x1c7c3f4855d08c6) (w 0x3124207872309a2 0x1fa423182570d6a 0x1a4a08cc72309a2 0x17541af836105a2)) (q (w 0x1c8c65681188237 0x129401485108233 0x1c642de87270232 0xe7c4f54243818e) (w 0x714389870f022a 0x31c38c81190486 0x131c08e86ee8233 0x90e08c871d06fa))) (q (q (w 0xfe41fd88390ae9 0x19740ac80a684a7 0x56622b861910e6 0x10cc17382f70915) (w 0x22a168cd07115e 0x214c4d4439f90ea 0x6c439c44338766 0x1d6232ec72b0e7e)) (q (w 0x16f43db47178352 0x129c2c18c3e8e4f 0x194420788d30da6 0x235c3f1827d0686) (w 0x27d4101828300be 0x62411d805903c6 0x63c39389ed00ee 0x70c21287da8b07))))) (q (q (q (q (w 0x84c1b2800d013e 0x17442eb87e30fb2 0xb4c1ad83630bee 0x214401680fd0312) (w 0x103c1a188da8e4f 0x313c63847a18fb2 0x86c2cc84bd06ca 0x7e46ae87e30f42)) (q (w 0x3f403b81890fbe 0x17c016878900b6 0x1c9c5c5871d16a6 0xc4463b459990a2) (w 0x3f43ef85d706c6 0x83c6ae87e28623 0x1e242cc83110f42 0x6243ef802d0e4e))) (q (q (w 0xb6428807701fa 0x1e243f1833709ed 0x3f43ef89ed0f42 0xcdc626431180ee) (w 0x16663ef87e30722 0x86c0eb86a31269 0x27b4236878900b6 0x176419b8095092e)) (q (w 0x2e2c1888b1d0b32 0xb43d1831f063a 0x3f40c488510fbe 0x86e02d8788805b) (w 0x2e0437b82d30c1d 0x1642c187d90bae 0x214401a87e1005a 0x9b4168402d81fa)))) (q (q (q (w 0xb4e1c186a685a3 0x74022846919c9 0x2ddc21d8bc5094e 0x7620788cd1106) (w 0x1162e985cd12cd 0xc460988cc7131d 0x24ca2c1c1270959 0x1f400a4599989e)) (q (w 0x8d4626407d852e 0x8d6294831d063e 0x14a652d8817103d 0x3582307c0091679) (w 0x1a8e1d983af0522 0x1452353c29913e1 0x5f2393c2e7129a 0x2a7436147a1818e))) (q (q (w 0x1f860fd89388f87 0x205e41f88751811 0x240ccd811781 0x2045bb4839944a) (w 0x15b4378483b88a2 0x21a64c8800090a7 0xa4454d48758b7a 0x10f45a28541119a)) (q (w 0x7d40f984510ada 0x2df40f38b5503c2 0x21d604f887502a2 0x22be36e829b1265) (w 0x166408c81bd0e21 0x1fa22ccc6dd115e 0x1c42457c4430a1e 0x236c1a184c71a42)))))))) (q (q (q (q (q (q (w 0x233436e81c5037e 0x129401488af087a 0x21d21a1c5bd0002 0x8ec476828b0132) (w 0x24cc2ab85190522 0x1b4c5b9856d12f6 0x17c2ec86dd0d2e 0x22bc21e88cd0b32)) (q (w 0x16f400084a50052 0x1ad40c8864d0686 0xa4457843d119a 0xd0e2de8001094a) (w 0x12aa2ccc4c311b5 0x10f434b88d30822 0x42528029115e 0x32aa208c3430b7a))) (q (q (w 0x1f6c522863b113e 0x163c28c85491016 0x23fc3848a311266 0xa4457872316e6) (w 0x17642de8001094a 0x1b4c1a184110a22 0x10f446686dd0d2e 0x42528029115e)) (q (w 0x1f8a1a1c5990b7a 0x64402f84119626 0x1d1c08688c1139e 0x12b444683e50a22) (w 0x119423783ef07d6 0x125c24d88050ffa 0x16f4000899105a2 0x1a5c469869d0cfa)))) (q (q (q (w 0x129401488af087a 0x63a2ccc5bd0002 0x2a1c2ad84370836 0x2304036805f0536) (w 0xf94256888d021a 0x119423783ef07d6 0x126c394880516da 0x264416888db092e)) (q (w 0xd0c2cc850308c2 0x22bc21e869711a6 0x16f400084a50052 0x15d4667827a8687) (w 0x27743f1441b8536 0x106c02f88ad037a 0x2db4344812d0d9a 0x9ac23184810942))) (q (q (w 0x22343a381b51086 0xb4439488030fd6 0x1ad434e889b0cfa 0x22bc21e88cd0dba) (w 0x16f400084a50052 0x1f8c470858084d7 0x6440e281bf0faa 0x15b42fc85110baa)) (q (w 0x16f400087290ffa 0x106e2de800110a6 0x16f421bc2d10001 0x6440e2841088c3) (w 0x11843fe87470a22 0x19f4135841b00be 0xa4457843d0d3a 0x9ae2de8001094a))))) (q (q (q (q (w 0x104628881c514e1 0x22bc208880b1265 0x155c11d8b408823 0x60c49982910aba) (w 0x33ec489441b8a22 0xa94146828b0fb6 0x24cc2b687f90522 0x106c39187950132)) (q (w 0x1a5c36985bd0002 0x1b7420880f501f6 0xa2e457843d119a 0x3ec58381b50025) (w 0x804384441181ea 0x314235869f0d1a 0x262c4bc84a708fe 0x3d4135828b0986))) (q (q (w 0x234c369834301f6 0xa4457843d0d2e 0x3162de8001094a 0x2172135c36d1a11) (w 0x9ac40f830b060a 0x68c2e3428b86da 0x171c1a0859e8617 0x16b418584968683)) (q (w 0xd0424b430b88de 0x266a1a1c46f0b5a 0x1734217859b08ee 0x3b440f441b8b56) (w 0x3d40a181e688c3 0x11cc4b1896d01f6 0xa94394446b8ba6 0x341a23fca5b0766)))) (q (q (q (w 0x1a943c4441b8836 0x344824581911a 0x174c2398af3027e 0x32e45fc818c827f) (w 0x1ff22ccc0970376 0x1664382459f8de2 0xdb43f6897711fe 0x1a362b6859f0fb6)) (q (w 0xd5c3ab85990e41 0x2a042268425155a 0x31234fc36d0ada 0x1dc04b80c5881e) (w 0x2a52382cafb0f22 0x6f45924843889a 0x2644218b6d008a 0x2644540869f0e0a))) (q (q (w 0x22942b685bd0002 0x419f813f0aba 0xa3a022c2ff0b7a 0xff405f82470a6e) (w 0x12541a085af113a 0xb9c522856d092e 0x33ec44e42478132 0xcf417c81708683)) (q (w 0x2c9403681bd1632 0x171c12b875f025a 0x21bc123858b0052 0x2a0402287f5111a) (w 0x291409f82731322 0xcfc1a183e5114a 0xbfc2b686fd05ce 0x1c42022c5bd0002)))))) (q (q (w 0x1ca4036c7210486 0x6fc48f8a3d054a 0x143c4aa84530886 0x26401483410d1a) (w 0xf94522813f1502 0x1bf4173833f0686 0xc8423280450ada 0x162c2e185490b8e)) (w 0xbfc45285bd0002 0x2a044c8856d0e0a 0x16f4000833f027e 0x4585fe)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,3874194599633979097127),(2,1967621540026938168771480431853585),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,71946493676246668789299004826024402958),(11,1071953480082743435),(13,91284746309640615218200616),(14,1022573232461648808769395114018),(15,1022662087549966119252370128927),(17,415996215951816120403678511153),(18,127242025229758921382625287),(19,16241639479),(20,16309264602),(22,7084391998050771615808),(24,71937949244078813296541831),(25,1094484123408851079),(26,1094477526070411414),(30,1072111387911702669827462397966),(31,842269349062525062),(34,623990091893954101552884408352),(36,118481445648728253448912967),(37,1026944420770193553),(39,436897547064442894),(42,309512515282083774287235506190),(47,1425454),(51,102816619585687),(52,6494033124651959435403),(53,9298167939323516395550),(54,8043483056852460593168),(56,626473225306158197038409457805),(57,940939013525403965817992208413),(58,544755279439118145865691332752),(60,87971601735822),(61,1098922293905981472),(62,8782530966338704681682979587874833),(65,122406174417886809864421391),(67,950361788171845811),(69,1441252490435067936),(74,68916852234211894783967389),(80,2730433400723600564246),(81,1139516821147566234),(85,3874140545991747928098),(88,139103321858221),(92,53198934889708114599313542),(94,8929061901823307538601),(95,127556235215016),(97,18942837739919233370488918268981927970),(98,716151511696465934),(99,1581239),(100,127242468005662085500534803),(103,1089996469250531485),(107,1139548160986931347),(111,1504262204294520846),(114,56826155070416369027793036),(120,163424406938721689829441093638),(129,7017998479299053705291418459914246),(132,1139540462862303419),(133,9298028296396704440335),(135,12282405030),(136,563003285909766176),(139,554663030919919803777187184672),(140,7121091799523812155408),(141,73450656126184428645122202),(148,14508844018487257410486286),(157,5132068673496107308178462726283296),(159,8966135553747634798751),(163,120409074024595),(165,837756402579759239),(167,106114214789265),(168,125903880405126),(171,4612122917622176284689),(172,1062181871929013492829858701326),(175,12323713114714021289998),(176,6752310067930112245898),(177,68008940267284166592618527),(178,453138950417373309717425946650),(179,10551785333982039891993),(180,1504252308689903647),(182,8043618172539943247899),(183,8265006121920630620221),(190,105563720744993),(191,12282388627),(202,824246703410618513),(203,14295687315),(209,75566866831512464336035991),(220,15237731268241818083408),(232,100616052662426),(238,34457743432180414600708127),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(247,1630362445313171503),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(251,99515601338502),(256,23757471843),(259,106114617516192),(261,3579082717202720612384),(262,102816619503751),(268,1360112928807968785),(269,7490242865328479584320),(270,8781487945385206186150),(271,12765709902292852555850),(273,64475265903537215234865257122017591328),(274,1094478076094898315),(276,100617193595030),(279,15101296721),(282,8597025012095827361942),(283,8781492448434943303819),(284,123709018071185),(289,5313225293213510901776),(291,601707171149973320705351344267),(294,95669055742090),(295,102266125508746),(297,26901551294266455890206734),(298,842260552030011537),(299,436899195593687069),(300,8965964399369407283372),(304,1504246260704862239),(308,1139534413736288416),(309,86745039536134485736423450),(310,139104530170029),(311,1135012667535532079),(312,71333560175304735051579531),(320,819754099772031030),(322,120409073836179),(325,309512515282083773737479692314),(346,14295769269),(348,105564995960976),(349,1900661),(352,11585118260682304167978),(356,1008893184392421391),(357,1139514622124212257),(360,16980533468),(361,9224466517679649759386),(364,1126033512673534099),(365,837769598330101906),(366,1089971177462849682),(367,1089973376486105234),(368,50180385222982426264936842372453842978),(369,981871590654828571),(370,50475051297868320851886094),(371,229),(373,114859759342597481028821024),(374,1012654900665982928595003195398),(377,465521978731857021866966466700),(387,4611978784842451386415),(389,137455262671034),(391,202865264607246),(392,986376289995956359),(393,3357667726979594665998),(394,819742003734659211),(395,100616925012106),(406,14462504088657352523800),(407,563003835598233629),(409,1008893188418838559),(410,981884780364947479),(417,133605831123130),(422,124256559382697),(427,4612122911575667638301),(435,1071980969417171119),(441,1711436585662636077),(444,71937986137575208193802382),(463,1589871278138294304),(465,9335115478917298135212),(466,76170591758953643703533615),(469,123708548309137),(470,3357667741824142663694),(474,139104999932085),(475,1139544311690174685),(477,1134975279509528599),(478,1134975280180633631),(479,123709286514833),(490,289712427452904645289872523298),(491,1360182748199043086),(494,138554707157193),(500,179225227747334),(502,1139534413333717165),(504,75566792796825545340256426),(507,911156512899798751023703883810),(511,8301877093721260433441),(514,5132053812472980413923942190088353),(515,601707171482019217629267410998),(520,5866744738157469376545),(521,9334894772295564476554),(523,4612100385331260809248),(524,990912328236195987),(525,9335147000266063560886),(528,9334894776144392233133),(530,1071925437301219388),(531,1860019084918644750),(535,139104530219218),(536,626473226708295417317956419771),(537,792349332072929257728221052976),(539,16980344946),(548,1139531666702352588),(553,8412728728488221335697),(554,13578388964699202461728),(558,6715317483543091134495),(560,86441553675610017862246425),(561,193520556802080),(563,202318528970849),(565,1094499518719303839),(572,133605830910133),(574,139103321694353),(575,96723363376737568019644448),(577,1139536065151099025),(579,1103514964244193426),(580,16308953269),(581,9335147001362890719400),(582,139104529907889),(583,1013410532143808657),(593,30226429389155004641198104),(599,292766963208503313),(600,133055739748507),(613,139103321710749),(615,8301444678329655574542),(617,8781492447333552603182),(618,2515266406971510306941989988876316),(620,1013431425616298014),(624,127558517047470),(626,1026942225773822109),(628,8043618185727237677083),(630,1657384041869484079),(631,104581381537565557044248668),(633,1139536064882999453),(634,2744641),(635,76472970648196653763518603),(636,160950341171361675045633237014),(637,86446239720617418101612566),(638,1008911880117420065),(642,563013731270483994),(643,139100771754154),(646,123709890822301),(651,1445738495661563930),(653,1982691),(654,16040525991),(655,554663027599154536958686216209),(658,1134993977180651535),(659,124806650757288),(660,309512515282083774287235506198),(661,9334921798841533825192),(662,5071166967464188801415526418202780),(671,3837283091039662759968),(674,1288047087694561297),(677,197919140020264),(691,1090001415643291830),(692,824246703410520199),(693,15906472108),(695,123158188392481),(701,4612203982417885093917),(703,5111721883151362353668155370635280),(704,5111642633226190853694257642201120),(705,12765556771658043711519),(707,8559852250736550707232),(710,5387097863744825712655),(711,202317387800593),(712,4612100385330388271133),(714,106115020095645),(716,8781438396442248093830),(719,1094505566368137312),(720,86871284777103),(724,7121280982050149761170),(732,9335142497766283649242),(733,1657393388859170833),(735,26106282038),(750,123155906691105),(753,6752071331513014648864),(754,1630371791162007599),(755,97318390079534),(756,183623139598350),(757,13577668408551911456815),(758,9335061411529963667552),(761,986391685037818015),(765,14351864145614343323654),(766,563000536325390384),(767,477901379161649354257208656018),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,133605495488666),(773,3514655),(774,3547451),(775,8929061901823173116039),(776,14499591230488700059682),(777,1855518784363028512),(779,3481873),(780,3514641),(781,3547409),(782,1646742),(783,67707889516591773726801950),(784,2398346971401226027025),(785,16376422599),(786,130868618297737561342558240),(787,202325776900193),(788,4612095881730760900637),(789,3023135),(793,9298028306845622304814),(794,1950141653927059470),(795,2515266397298923014271456770277404),(796,14499591248083033849922),(797,133606233612469),(798,26307608630),(799,27112914998),(800,106115490029744),(801,2398328957002716545055),(802,1139516820207960209),(803,9298140884736309698590),(804,3350823),(805,1504289697052147792),(806,1585335794821455904),(807,292764215503224863),(809,3481903),(811,3837283081693209870350),(812,1089987120515678387),(813,86871888371745),(814,1008911880116510744),(815,12765583798203610259485),(816,8596619635894239100945),(817,3383611),(818,626466575771410444960098803883),(820,139104999669941),(821,1630371790692245551),(822,9224218816401005461676),(823,3350845),(824,80273610948675),(827,589328374445270574476238848157),(830,3547457),(831,3187015),(832,13577668429443907780662),(833,27381350454),(834,139103791669429),(835,3219811),(836,14942313105852063088706),(837,15052993570294320398402),(839,11142671169219251716110),(840,1837523629186359362),(841,8412584595705812050080),(842,3023183),(844,3481935),(845,3514703),(848,1860027330181980177),(849,792352958149339777467081490464),(850,4612122903329330552864),(851,31435650374691410231549984),(852,1017914132845117575),(854,3514715),(856,8412584596254762442891),(857,711649014735487006),(861,3023201),(862,1139544312226996437),(864,8965964399369407094918),(865,702641815480746012),(866,1504381501306388552),(867,4206303533759142887458),(872,11677196303),(873,3416427),(874,2974043),(877,2842959),(881,1139536064883155144),(882,1094477526137757871),(883,1139544311555645623),(885,1360122824748253222),(886,102816686727315),(887,563000537063587866),(888,16980533486),(889,1026919683100868776),(890,1558295504352665631),(891,9224214307853307166858),(892,1126015917870137491),(893,3984857043629607616544),(894,15973761225),(895,1126033512673812693),(897,3416445),(898,589325351614086586554710540343),(900,199019994038363),(902,3383659),(906,2951812335760220307470),(907,8264843959344669401113),(914,810742502202146832),(915,123705796771985),(920,80273610948632),(930,1008903084896927777),(933,2730433392477196206094),(934,37783174879836731571675161),(942,71937986128568008870977551),(945,3984933604823272906784),(946,138553095848011),(954,15906644140),(955,16980336815),(957,1126003273486229651),(958,237499880882190),(960,819735405792378934),(962,837749804301860922),(964,864771402066083904),(966,562999985160142877),(968,981864992377716826),(970,1008886590141939808),(971,68725584125981),(972,67706560945643365637283854),(973,9224466536922646937800),(975,1135006073687965820),(976,100615918420001),(977,842273746773524627),(980,1139513521471742109),(981,9335178526562966929608),(982,12323560071504010903566),(983,1139513522008613021),(984,76473524235190092762087592),(985,16376463417),(993,542266100106548402828392579100),(1000,102816686727334),(1001,292766963208470545),(1008,105565264421008),(1012,15033565265),(1017,554663029886622877283887824910),(1021,1657393387718320175),(1023,563003283694944285),(1024,13577938632224725663774),(1027,1071950180943773742),(1028,16309248198),(1029,1008901983707070513),(1030,183623810736142),(1031,105564794388529),(1032,183624952004678),(1033,842273747377438859),(1034,3383583),(1035,3579064702804748001312),(1036,9335151504413634830508),(1037,1139548161054572748),(1038,9335038892432046801043),(1039,10551947470165694996502),(1040,554644893711792767924701577248),(1041,1292568830941724704),(1042,8264979067335235330075),(1043,3383599),(1044,12986944725439260139551),(1045,29319698112917294823981078),(1046,3579064692907532607510),(1047,711647912471961630),(1048,19647258394225192691089440),(1049,133605764063437),(1050,120960977428627),(1051,3547423),(1052,15973703794),(1053,183624549130257),(1054,4612046338836392173582),(1055,1441187618644942880),(1056,2482463),(1058,10551947470165694996494),(1059,1360119526280519694),(1060,1026937276964724871),(1061,1134975280180633629),(1062,842260551895662620),(1063,1013406134097330321),(1064,100615985512590),(1066,14508844018487257410519054),(1067,139104530112690),(1068,123708548587665),(1069,96768768483463),(1071,1013416029701980302),(1072,8154325639884241059904),(1073,2398328957002448109582),(1074,14508844000472858901004302),(1075,127558516924591),(1076,10671513714),(1077,19647258394216945615552526),(1078,3121505),(1080,75566276427611317466275994),(1081,3514721),(1083,1445708812874547232),(1084,29319845686888028321480733),(1085,2951812344557387202574),(1086,1292586425543950368),(1087,9224385467181216030859),(1088,707150362641645626),(1089,3383643),(1090,2892123),(1091,3416379),(1092,2580767),(1093,123709018349725),(1094,1134987379708313724),(1095,539769061058762446553242501160),(1096,1139536065151606984),(1097,9335178522163108225184),(1098,824246153520504977),(1099,9335142496116747673801),(1100,106115020226720),(1101,3547439),(1103,869290946961080477),(1104,1139516820342284448),(1105,100617260753046),(1106,2048175),(1107,3481963),(1108,14315123807345938333762),(1109,139105000005820),(1110,788217906391629963),(1111,14765129809),(1112,8965959888621007880326),(1113,990912328303599755),(1114,9335178507319298637978),(1115,1094477526070452363),(1116,9224214307852367683723),(1117,14698340499),(1118,824241204979908742),(1119,842260551895662682),(1121,842269348257251467),(1122,139104530219186),(1123,16980492507),(1124,19647258394225192422604814),(1125,120407261962387),(1126,3383631),(1127,3579064707751946223647),(1128,67707889390483283552501786),(1129,3416411),(1130,16980533480),(1131,9334894775044343546003),(1132,2951794321361710825489),(1133,675590527747964942),(1134,127556637876399),(1135,100617059385486),(1137,138554707345629),(1138,15089887047994768236578),(1139,19647110820264355939139598),(1140,468427693734887456),(1141,9224358427989453955211),(1142,15168036999),(1143,8781492448984833335435),(1144,123709823656093),(1145,8264843959346414444571),(1146,465519862336850895075680575627),(1147,1071980968410489001),(1148,475416732968334788916393795610),(1149,3481969),(1150,7121168371163173888030),(1151,1135030266030686301),(1152,11585118260681767100442),(1153,19647110820272602746191886),(1154,1126020317459988618),(1155,1504325430508339214),(1156,3121515),(1157,9298028296396704841743),(1158,1126002723596443802),(1159,623968930305139101836910133274),(1160,52592479420745180185362463),(1162,109415830293296476361973790),(1163,1360119526213337102),(1164,19647258394225192691040270),(1165,8265127720761850642528),(1166,8781487944834846146698),(1167,9298140903431966556219),(1168,19647258443765338347929626),(1169,114861530536310719229165648),(1170,14020088509751603503133),(1171,3984830019282997207066),(1172,1071952929991499918),(1173,1630362444843409455),(1174,1013416029702013078),(1175,208915598639164),(1176,133605361270938),(1177,202318528774192),(1178,1026944424931451080),(1179,7084252354570109820987),(1181,864793387331870763),(1182,16309248175),(1183,12766097227253968789533),(1184,1589839395187032144),(1185,1507433),(1186,860217),(1187,16980074671),(1188,12953395360),(1189,176480005619772),(1191,138554707345620),(1192,720663361889640587),(1193,1094477526070509718),(1194,15101173920),(1195,1013416029701955726),(1196,1094477526070542490),(1197,8818412964777934823578),(1198,1135009371148263485),(1199,1139548160517701693),(1200,1013397337668722827),(1201,16309248150),(1202,14094360711),(1204,133603213631623),(1205,981890278393331745),(1206,1126020317460406426),(1207,1292566082363932698),(1208,1126020867820241100),(1209,11806479192865420607517),(1210,1292583126337929242),(1213,199019994038346),(1214,824246153520488583),(1215,11806208971389683425312),(1216,8080538682834816122944),(1217,29319698112917294823981070),(1218,10551803340134145040406),(1219,16309403835),(1220,1139544862452711644),(1222,16308953235),(1224,16308756627),(1225,3579064711052293357600),(1226,1126002722589589565),(1227,202317388120161),(1228,1139516820946149533),(1230,14020088509750529499195),(1231,8929061901822569136274),(1232,869298093987979421),(1233,87421510336545),(1234,1720455),(1238,486445940870824006),(1239,109413756493959),(1240,1499305),(1241,1657384043010334767),(1242,1562802403186180128),(1243,1094475876803010707),(1244,15906644173),(1248,1071980968544755881),(1250,1089973376687267975),(1251,139104530301148),(1252,15200986399434072621136),(1253,486445940870938656),(1254,708169410360627974135089586208),(1255,123708817023135),(1256,1508759207657734176),(1257,3579082725450802528270),(1259,19647221496230696194383889),(1260,1288047087694594065),(1264,95667175825457),(1265,123617277192009961460531234),(1266,4612172457219889520669),(1267,106114483200145),(1268,37782769146048201573662752),(1269,1558314196654088221),(1270,1171591),(1271,233653469052945),(1274,102816619479187),(1277,810742502202245148),(1278,2951812335760220307473),(1279,981886983818403975),(1280,333283966692048913),(1281,1139540462862344379),(1283,114855996508565763068215355),(1285,123158188507169),(1286,4612208486017445355549),(1288,123314123386405014953541657),(1290,100617126535225),(1291,19647258430245742634549270),(1293,1044959371652964526),(1294,581655),(1295,8781442908838840983698),(1296,127558517072046),(1297,87971601719431),(1300,16980443349),(1301,1026919682631073959),(1302,16980492475),(1303,1878069771875745852),(1304,202318528970832),(1306,1022614038431003756020789370922),(1307,1228883),(1309,958521),(1310,3837283091039662768160),(1311,680007),(1312,16980050101),(1314,15168037033),(1315,1139544311555612853),(1316,138004280336596),(1317,130857454813223),(1319,208915598835804),(1320,133055538430150),(1321,1558361475721682970),(1322,1499271),(1324,869298093920854161),(1325,11806479192865622130720),(1327,648554082684100624),(1328,130857051955366),(1330,75566792792319196463841419),(1331,1228935),(1332,75566792792319196128297106),(1333,29319845686869884500394006),(1335,75564800543957036943392939),(1337,133055538405577),(1338,16242131145),(1340,1126020867819782219),(1341,1094477526137757862),(1342,157786026147854),(1344,1302663),(1346,9298249005768426061984),(1347,486432745187573774),(1352,37782326473739374294351901),(1353,12765561280206010277917),(1355,68725987049504),(1358,986376289995858059),(1359,1071980967940710535),(1360,819690869933482001),(1362,100616052662414),(1363,309514329630138468605683433504),(1364,819708462119526429),(1365,819690869933482013),(1366,4612046342135665131537),(1367,119858981855286),(1369,123615100291544634567647238),(1370,98416962232458),(1371,122407096840658888262115334),(1372,1026944424931295389),(1373,1026944424058880157),(1374,11806208973589042167833),(1375,1126002723327918234),(1379,1013397337870123150),(1380,1013412731167154318),(1381,6899902026121131114550),(1384,7121294492848293650486),(1385,13356577703339808743454),(1386,869295894964723857),(1388,7121294495598012334134),(1391,4612100382031853363226),(1392,9335079442422691332250),(1394,202326044966960),(1395,13288923274),(1397,8264857500385557954656),(1398,98416425255046),(1400,133605831172274),(1401,8966135553747634798738),(1403,837768498281513018),(1404,101167352111254),(1405,8781438389294415822982),(1408,11806208973588706598929),(1409,599229174824033439647664390290),(1410,102815075917971),(1411,87421308977176),(1412,824246703410528401),(1414,1094500068475175116),(1415,626473226745148367570164220060),(1416,837748699420827695),(1417,11806208971389616259097),(1421,130857051480199),(1422,986391685037899935),(1423,12013715603),(1426,720663362090942603),(1427,86871082655759),(1428,202317119225873),(1433,183624952004622),(1434,864777994169081871),(1439,986391134678106271),(1441,3394610781114079592462),(1442,71939498793112749145948328),(1443,56826413423925238221193362),(1444,810742502202261534),(1446,562999986569478158),(1447,11806479192864816627741),(1448,864790096045736000),(1450,815247750492995727),(1451,7084391984856363483200),(1454,1071958978312134825),(1455,130857051668551),(1458,1139542111659983019),(1461,5132051337498636936644635561001099),(1462,1135026963334570077),(1463,8264857502583775559738),(1465,138553498378336),(1466,183624549400646),(1467,183624549400590),(1468,87971601817747),(1469,8301958174457740894356),(1470,788217355763310608),(1471,11208409223),(1472,986391134476787871),(1473,1126020313701834890),(1474,824246152782233734),(1477,824246152782291087),(1478,87421510402183),(1479,52594139911488624389079174),(1481,6715263390865646919705),(1483,6936818046562083356826),(1484,139104530301116),(1485,56826413423925238221193367),(1486,819734300642893839),(1487,869297544769216672),(1489,7121258451406152687760),(1491,9298172442926029996188),(1492,106114684625056),(1493,115460936024210),(1494,6457072074813548388382),(1495,9335151509361906786461),(1496,1026944424327389329),(1497,1071953480082710663),(1498,563000535318503441),(1499,15638225106),(1500,100066162270238),(1501,133053122068510),(1502,86867928686625),(1504,1099005867662516396),(1505,119857371242526),(1506,190221686366234),(1507,1013416029702013070),(1515,1368199),(1517,6752292045284460085382),(1519,14295900304),(1520,123709823819920),(1521,9298249011818089160848),(1524,6752310067928769839134),(1526,1139516820946280621),(1527,1071953480082833547),(1531,869296444452093982),(1533,842273746303697030),(1534,14094508216),(1535,8781492448984833450123),(1536,75564800543955386132258950),(1537,7121262966551994310710),(1538,123709756276893),(1539,564568667813847565138505597096),(1540,193520556769312),(1541,11843593371688433352735),(1542,8781717634463827353766),(1543,563009333156601885),(1544,1139531666702287002),(1547,229256563753020),(1548,1012654900665982928595003260938),(1549,139104530211037),(1550,1094475325906346131),(1551,601696894284332867983982583872),(1552,199019994038314),(1553,7084252339176946802713),(1555,7121168378859754864656),(1557,788217906391654539),(1558,123709354041488),(1559,82209907429036952849022983),(1560,1099011915781652647),(1561,869295895300268189),(1564,101167352135855),(1566,190221619183642),(1567,199018182041642),(1569,71937580309205586516566160),(1570,1094478076094898346),(1574,8412557571359201657000),(1575,105562780344367),(1579,15973703867),(1580,16309248135),(1581,990912328102273181),(1583,6899906541816393212058),(1586,1094477526137757831),(1587,68915671629080378624761991),(1588,85222285762590),(1590,14027399352),(1593,711647909250457630),(1596,226507784585264),(1598,1581225),(1599,133606300934298),(1602,1139513522210095258),(1603,133605361016971),(1605,98967590600728),(1607,1026919682631098536),(1610,1139516821147631786),(1611,1414163272303001647),(1612,139104530268344),(1613,123159932829771),(1614,819754099772031091),(1615,123154966519841),(1617,1071952929722081323),(1618,837769589873303595),(1619,119858982183002),(1620,123157517066336),(1621,1008905284121591904),(1624,67706967134359789363265632),(1625,27505239328232134236430353),(1626,85771571437601),(1627,1414162721943183386),(1628,87421711687819),(1629,133605361328329),(1630,3579082707306042089494),(1631,1504242962169978911),(1632,10551803352778528759833),(1633,869298093987979409),(1634,8264974609920868843616),(1636,1441187618913378336),(1638,11806208974138932191257),(1639,197919140020263),(1641,50029859676177),(1642,122408351372412926619615298),(1643,123315045737123898500644930),(1644,6863017558368784269427),(1646,1288112508703596570),(1647,788217906391629969),(1648,12987070831177366765585),(1650,21763284487978060213207046),(1651,1445724207648178236),(1652,6641625096034969722911),(1653,1126006022265364637),(1654,117570471193471488694116358),(1655,1026944420837302417),(1657,7708172398800109184398200809152538),(1658,67706967116343191293632608),(1660,16980123829),(1661,16309035189),(1662,106115020087453),(1664,2048046),(1665,309514329630138465305336471574),(1667,139104530170044),(1669,106115490029728),(1670,11584821020907001929754),(1671,202334299201581),(1674,133056477839526),(1676,202317119627312),(1677,11142698198513597366310),(1679,10551947470166701637663),(1681,8929061902373466005673),(1682,986394431937814670),(1683,9335079445721964486801),(1684,1360113478899417105),(1685,623997344747949569275357003930),(1687,1071953479478657070),(1692,819741997224288271),(1693,1288055334098952214),(1694,864770297587687439),(1696,3984933619667015426080),(1697,486445940870971424),(1699,1558314197057232922),(1700,9298140877039728304144),(1701,3579082717203257483296),(1703,3394610754722914869262),(1704,1585388571379499040),(1705,4612095863587745275918),(1706,8929296112644034846889),(1709,981871590655615111),(1710,76472970648196653763477643),(1714,16980287672),(1716,301758769300455438),(1717,6973711525362110013470),(1718,3579078221848289452046),(1721,1026919682966642856),(1722,8929251052458102587560),(1723,10551803340134145040398),(1724,58337533795946528882434106),(1727,824252750724522122),(1729,1139548161054351541),(1730,623978000163466346395756265486),(1732,67705159123715196073672751),(1734,837756396002205711),(1735,3579082711705095233561),(1736,10551974491763392094230),(1739,869297544030847121),(1740,58337459954917691727519774),(1741,8929174493463661822102),(1742,981883686357368922),(1745,16980041909),(1746,869298093786652817),(1747,97318457401482),(1748,6641602578040792817697),(1749,1139516820207952017),(1750,106114214764689),(1751,67705712670180088998838368),(1754,981863889644150799),(1762,869297544030838929),(1763,131405733748886),(1765,8043618171438351753274),(1770,67706967192906584519057504),(1771,9298140900131283918875),(1778,1135009369000632363),(1780,842273747645841542),(1784,1957934),(1786,1288112509710237727),(1788,133605428519114),(1789,11584825526706189361181),(1790,11585118260681968443421),(1796,183624952143942),(1799,1661864000386097184),(1800,986388934379659398),(1802,12766128789284396204058),(1803,824254949747802251),(1805,76471457956619870029299846),(1806,9298023790046486437952),(1809,1013397337870090382),(1810,1414228693312036911),(1814,1126020867820241035),(1815,1135040161031749776),(1817,1657384043480096815),(1819,39548995546995263852230228404205830286),(1820,66499000698576973541392518),(1821,3837283091039662637073),(1822,562985691508899857),(1824,68723436544017),(1826,85771571175457),(1827,702640711069343769),(1829,1711436584052072477),(1830,5387097863744825860129),(1834,1139544311152951457),(1836,123709823656095),(1840,1414215499172503602),(1842,5111627788824797183853636775968800),(1843,100616723611694),(1844,14295490707),(1847,837755296960430113),(1850,12766281925968196763674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b402282470e09 0xcfc09f8a811322 0x11617f85bd0002 0x164c2c486230929) (w 0x68c2e44247914a 0x1bc412380448347 0x1162de80010ada 0x1a604781c100d1)) (q (w 0x91e2378bb70685 0x308416081df0d8d 0x1ba430685bd0482 0xd9a0efc6dd0e1a) (w 0x70c66f433d8ada 0xd0e44f8af68683 0x6340c781bd13fd 0x6f45bc436781f6))) (q (q (w 0x162634a8b2887fb 0x33ba01bc037185d 0x174445a45af8392 0x188e68586928b93) (w 0x274a0b5c2f902d5 0x12ec25b8409097a 0x1ad46a884b28d1b 0x5e438a88150812)) (q (w 0x35da259c68d021a 0x228a349cdfd1112 0xbb4508469585de 0x1a7e10987a285db) (w 0xe8a02ac07f00a9 0x171a1d1c0b10eea 0x1ba433e89730642 0x15742ef85a31462)))) (q (q (q (w 0x12f4288819106fa 0x15242e146c79c96 0x15742ef85a30d8e 0x24d401446c786fa) (w 0xb9c2d68bb08e0b 0x23ec51885490b86 0x28c2363c6c70e0e 0x19f447d83af128a)) (q (w 0x644725870b0e0e 0x1b1c2878515097a 0x2d5c01646c786fa 0x14c424c402d818e) (w 0x7d45768b1e8933 0x146c02c8b1b049e 0x93e06387a50ada 0x31c3d28213021d))) (q (q (w 0x210e0cd85448e0f 0x93c14687071ae5 0x15b410987df1aaa 0x93e06387a50a36) (w 0x8d460088f71765 0xd541a58353189a 0x84c3ef824f048a 0x1e9428d88670ada)) (q (w 0x2fbc0b0424f818e 0x84c3ef83311ae6 0x146c1278c391382 0x93e06387a50ada) (w 0x1c741a5c5890bd1 0x3dc3c4809106a7 0xcf41f388670a92 0x237c03b851b0d52))))) (q (q (q (q (w 0x84c12782870522 0xd5606387a50ada 0xbbc5a882a906a5 0xa441aa8af91146) (w 0x237c143834d00ee 0xcf42a483e7049e 0x15b4109851b10ce 0x307a127c0c70f4a)) (q (w 0x165c24c4353818e 0x2a7c01788a311ba 0x84c5f787891766 0x31c12787a50ada) (w 0x2ddc40487d8805f 0xd2c36e83e7119a 0x1c7422885491652 0x24cc37887e286ab))) (q (q (w 0xf9c2f488cd0dba 0x15b4148835511ba 0x1c7422887a5049e 0xd4c2d0802f018e) (w 0x31c3d28213049e 0x30fc49887d8805f 0xf9c2f486970da6 0x26bc576805d00c2)) (q (w 0x8b428c88dd1872 0xaf447b82290462 0x97411d871d049e 0x84c017828d11be) (w 0xbe06387a50ada 0x8c607e807f0ed5 0x1dc14680c70452 0x228a114c56d0426)))) (q (q (q (w 0x8a45a882cd0462 0x1dc46f828d04ba 0x15b4109871d005e 0xbe12780c70f4a) (w 0x93c16683311871 0x1e9415482ad16a2 0x582114c02f018e 0x2fbc42d878905ae)) (q (w 0x93c0178229050e 0x31c3d282130ada 0x8a647a818a805f 0x211a118c11d0ea5) (w 0x30e2127cd3d189e 0x295439842cd857e 0x1cd407e88c30d3e 0xd4e2de800085af))) (q (q (w 0xb5c1aac8a50baa 0x1266540873085af 0x2404f4589827a 0x2c1c0528589031e) (w 0x27b439846a985ae 0x2c1c2c4818f0d52 0x288c58287308b13 0x16262c4870f0386)) (q (w 0x16f400086090a21 0x62402d80fd0e6a 0x1aa62c481410316 0x1b744998e550e8d) (w 0x192c00088cd0c12 0x1ce414c87350b7a 0x1a74325470788a2 0x114438387a5807a)))))) (q (q (q (q (q (w 0xa6403b805b0306 0x60e0c881410e72 0x19e4383c97f04f5 0x29c30a8617104e) (w 0x1cd439c829908a2 0x18e03180650102 0x1a7433e889b0e0d 0x10242288081087a)) (q (w 0x1cd439c829900c6 0x2045bb873c80c7 0x434e893108a2 0x1cd414c85bd0c4a) (w 0x2fec031823b00c2 0x1c3c35481910306 0x1624003814112c2 0x18e39c82d70e66))) (q (q (w 0x1d1c032c3b705a1 0x43998299060e 0x1ce43a185bd008a 0x60e39a80630e6e) (w 0x60a16bccbb1269 0x1e5c3a341839346 0x1cf439b856d0de2 0xc1c3a343b78e56)) (q (w 0xa6401485111caa 0x16f400083b70e66 0x1cd40c18143025a 0x60e03187370e72) (w 0x143c22185510df5 0x220c2568a93097a 0x2c041b586731242 0x119439e872b054a)))) (q (q (q (w 0x50c096870f0322 0x123c0c68497021a 0x1ce40c180fd10a2 0x60e00680630e6e) (w 0x192c0c8803d0d39 0xd4a1dbc0fd0312 0xeb439e448f9262 0x11441db8735091e)) (q (w 0x15c387873313c2 0x1dc02d808f0132 0x18c39b87390306 0x6240e1809e8307) (w 0x9cc0c18b0713da 0x19cc466864a876f 0x6fc228872b1602 0x17c1a081890e1e))) (q (q (w 0x18c39b8739076e 0x63c031c183160e 0x60c5838739054a 0x61c14c8062876f) (w 0x1c3c42781c30e66 0x60c5838739076e 0x125c06c849880c7 0x18e0318183160e)) (q (w 0x6440be80cf0a21 0x3c20c1c0630e86 0xd1c00c8047058e 0x26146bb8dfd0033) (w 0x15245f140478226 0x143c152844313d2 0x1cac2d780cf0e1e 0x19cc40a8663008e))))) (q (q (q (q (w 0x1cbc3a3836d0116 0x1cb439c87430e76 0x60c2de873500c6 0x32cc39e40478002) (w 0x219c2f88a490e66 0x15cc2a4855b1452 0xa94031872d0aea 0x285402f40f18e72)) (q (w 0x1ba433e807d0766 0xa94221851b01e2 0x13c41d0870f0a1e 0x1d0439d872f0b5e) (w 0x18c39687390e86 0x368c64580b10306 0x641a240b19362 0x205433189851aee))) (q (q (w 0xdac089808b0ce6 0x60c02380b10e56 0x1cec39785bd0e6a 0x4031872d0e72) (w 0x1d0c2d740198e6e 0x5f439681a10e1e 0x1d1a023c73900c6 0x153438240b185a2)) (q (w 0x3c61b684bd0b0e 0x102408689310e79 0x19cc35084af00aa 0xc845d883af0e1e) (w 0x1d0c2e185cb0b5a 0x6402380630e5a 0x143c39c873706da 0x2ec4152870e80ab)))) (q (q (q (w 0x1542a4824713d2 0x1d1c078850f0886 0x1cdc39c874300ca 0x18b200cc019008e) (w 0x1cd2023c177182e 0x12f43774055804e 0x11a078c7470e7a 0x5f41f5849b01ce)) (q (w 0x1d0c07884dd126a 0x1d1c25e80630e5a 0x12f42f18054808f 0x1ce426e817d0e8e) (w 0x10044a740f180c6 0x1cac55c84eb14a2 0x1d0c078873d022a 0x3c602380630e5a))) (q (q (w 0x263416a88eb0e61 0x2eaa0c1cc590baa 0x28402f8183050a 0x24c41f380e70812) (w 0x1cf4404847312c6 0x1cb4395817d022a 0x60e086801900c6 0x60c0c3c4dd0051)) (q (w 0x1caa023c04701e2 0x1ce4023837d030e 0xdf439580cf0e8e 0x1ce43a18747008e) (w 0x136c3a185b8808f 0x11c26d8029008e 0x17c2078c2d1008f 0x2ec40e783930eea))))))) (q (q (q (q (q (q (w 0x143c2e880630e86 0x641f680470a22 0x17443a187aa8307 0xf7c1ed8019008e) (w 0x3c403180550306 0x16bc363872a81e3 0x3c43a387390e86 0x60e023850f0886)) (q (w 0x10242078c5b0e79 0x73c152807f150e 0x1ce42ae81830e1e 0x1d1c00c80630e5a) (w 0x3c428784430a22 0x84c3e84183808e 0x1f41d9805f0642 0xa9449986e90cfa))) (q (q (w 0xa64409805e80fb 0x65c1be87310df6 0x16bc5d880af0e56 0x29542ae807d0e1e) (w 0x6440c180270e6a 0x1cbc28785110886 0x1ce43a187410e76 0x1d1c00c80630e5a)) (q (w 0x1cf200cc04701e2 0x141c2954047927e 0xe24311894904d2 0x39544dc856680fb) (w 0x9a078c0c71406 0x1f40e280f11836 0x6406387350e86 0x714063805480fb)))) (q (q (q (w 0x1dea078c01900ab 0x258c5d58bfd0772 0x31c3a1893508e6 0x3c42ea8019038a) (w 0xa2078c0f10052 0x365c645418385ae 0x60c5428e2f0672 0x3c428a89551292)) (q (w 0x1f603e80190e86 0x3c603f880d0a89 0x6403e80550a21 0x1cf44198b0c80ab) (w 0x1cb402a8bdf19a6 0x7340e2872b0e1e 0x1f428888f10a1e 0x11a02ac0190e86))) (q (q (w 0xf9c46984951012 0x44c4ec88d90c5a 0x1cac3a3870f0e5a 0x39540c881cd038a) (w 0x1d0c0c1851111e2 0x15439b8019018e 0x225c22f40478886 0xd4a03ec42b1c5e)) (q (w 0x640638735008e 0x52c3048026808f 0x126c24a80d50202 0x1c5446c840907ce) (w 0x1cb4228807f0226 0x7340e2872b0e1e 0x143c28a888b0322 0x640638735008e))))) (q (q (q (q (w 0x22a2013c0550e6e 0x1cc2023c4bf0982 0x15665c8a2316f2 0xea432e8bbd0322) (w 0x206acc9f0e7e 0x36b4645414b95e2 0x1ce40c88d0a830f 0x33a41e1419781aa)) (q (w 0x1cb40cb81911b5a 0x35439c819100aa 0xe540c341978e7e 0x35439c81970732) (w 0x1cc402d848e832f 0xc444658d250262 0x31c39a81970bba 0x65e0c880d50e72))) (q (q (w 0x2a7451188cb0e61 0x6440cb865b196a 0xd4c39a41978e7e 0x248c0584247818e) (w 0x220c47d8701089a 0x91c0148bc50d56 0x43439f873d098a 0x288c398808f0316)) (q (w 0x11342078b428163 0x1cdc0c6811d00ee 0x13140588b0501ea 0x1ce40c8872b0cb6) (w 0x65c39e873f01aa 0x65e03f87188163 0x1fa4391880b0a3d 0x1754000424780be)))) (q (q (q (w 0xb460768026850b 0x19b21d4c00d1b4d 0x21dbc5d10712 0x29bc64a43b98de2) (w 0x10ae24680008803 0x1442200c5d10801 0x117e0e685151a4e 0x123e2e685b31b05)) (q (w 0x12664ab8153178d 0xdbe1b782c30689 0x2e7225fc029138d 0x2cfa283c0c71806) (w 0x147e2eb890501b6 0x1cc22a2c0d50e71 0x2fdc6cc4567836a 0x162648f87c68b0f))) (q (q (w 0x1c4a2dcc55d0ef1 0x68439645e394be 0x2dda0d0c5e30366 0xdb41a245e3832e) (w 0xdb41a34345824e 0x6660cc83568c13 0x185e6ce82b11b69 0x226c3068d0d04ed)) (q (w 0x2234086866b0db2 0x2de41b3818b164a 0xcfc03b8d25037a 0xacc38d46238482) (w 0xe241cd8af70102 0xfc41d482dc8c97 0xea4325848c8753 0x31c32585d10802)))))) (q (q (q (q (q (w 0x70438d43a984e6 0xea61d48d8d0102 0x20438d8da51af1 0x14aa200c64b1b1a) (w 0x10041e0822d0842 0xea6063864b0752 0x5042c680fb0319 0xd4c03b811b027a)) (q (w 0x19b42ea8d748237 0x9cc08d8da50de6 0x1fe208dc507018e 0x24cc221844d0a26) (w 0x131c25586ab11f6 0x43409789fb09fe 0x20141f183e103fe 0x17cc30b818b081e))) (q (q (w 0x46e03b82910236 0x4342268bc71955 0x27ec26386ef0bfa 0xa4408d8365070e) (w 0xac43cf81c100ee 0x27ea08dc2b30c2e 0x46c57b89e50c46 0x141c1488617081e)) (q (w 0xac4159879f0aba 0x23ec21c89328237 0x24041ba8667124e 0x62c086814515ee) (w 0x157408d8d2513f6 0x1e7c0e080770522 0x2d2408dc2b10566 0xea4040808d0e4a)))) (q (q (q (w 0x81413b41ff867e 0x90437481df1136 0x1fa447e851483bf 0x9de0ba8443089a) (w 0x185c67581190e21 0x77c38d8b1d0baa 0x20439482771266 0xa442de8001091a)) (q (w 0x99412e825103f2 0xac459381fd0a0e 0x46463e87248233 0x46a0efccfb0102) (w 0x2d2409f80290836 0x77c159852703fe 0x464063808d19f6 0xf0417e85c68233))) (q (q (w 0xce438c8bbb0382 0x16f42838081011a 0x46606381190002 0x46e0e682b5077d) (w 0x20efc339173d 0x15dc16f41f988e6 0x9762e9800083ff 0x2132c5b30001)) (q (w 0x167400042778b36 0xb7e2bb851a856b 0x21a9c5970001 0x15dc16e43a98b26) (w 0xf862bb847a85bb 0x21f1c5cd0001 0x16c400044018b56 0x10e623780008843))))) (q (q (q (q (w 0x2237c4770001 0xb5400044738b16 0x11de2d6800085ab 0x253a23dc9310001) (w 0x261c000448d8aee 0x141e4e3800089ff 0x2289c9890001 0x20cc000451b92a6)) (q (w 0x14ae2bb8a508a4f 0x22c5c9b70001 0x1af4000458d8dfe 0x165e2bb8a748b27) (w 0x27122cdc8090001 0x15dc1ee459d8aee 0x16ae2bb8a7287bb 0x22d6c98d0001))) (q (q (w 0x2bcc00044898912 0x16ce2bb899e8b63 0x22e6c6e70001 0x15dc581447988f2) (w 0x17562bb8a648ba7 0x238a203c4070001 0x15dc25845f38aee 0x17f646280008963)) (q (w 0x230bcc590001 0x3114000462398ca 0x199e53d80008c97 0x2350cb990001) (w 0x321c00046a99932 0x1b1e63f80008d7b 0x2373c9630001 0x291c00046f19a0e)))) (q (q (q (w 0x1c162bb8d748dff 0x348a383cc310001 0x215c000470f8aee 0x1cae2bb8e2e8e4b) (w 0x2397c5771b35 0x15dc6aa473396d6 0x1d0e45b80008e83 0x2014c0290001)) (q (w 0x37e4000477592d2 0x89611280008ef7 0x23cbcb0d0001 0x15dc68a47df9162) (w 0x20164ac80008ff3 0xfc205ec5770179 0x10bc00043f18aee 0x202646a8000885f))) (q (q (w 0x2406ccfb0001 0x18ec00046e58dca 0x204e49e80008c77 0x2218c4310001) (w 0x1b040004035806a 0x20ce2bb8a688d83 0x2243c577090d 0x9b400040338066)) (q (w 0x35e06b800084db 0x2245c48b0001 0x96400047b18f62 0xb6616c800084b3) (w 0x220dc41b0001 0x4fc00042d385a6 0x167e2cf8000827f 0x183a3cdc79b0001)))))))) (q (q (q (q (q (q (q (w 0x68c000460f8aee 0xc2e18580008347 0x232cc5770cb1 0x3074000446b88d6) (w 0x33e2bb80ce90a7 0x216bc2d70001 0x60c000406580ca 0x1f62bb807c8307)) (q (w 0x2247c48f0001 0x203c1eb4001897e 0x1f2c12086ea87af 0x3cc58f88a2897f) (w 0x203e04d83668aef 0xde242bc1bd1855 0xf821bcc0fb16fe 0x26c1bc43e1985a))) (q (q (w 0x19942e443798ada 0x174405183891156 0x199614288a48b93 0x175c2e985d50a3d) (w 0x60a28fc0c71702 0xb9c28885150e56 0x174e0e28341139e 0x22b458283550f01)) (q (w 0x2dd2395c0c706f2 0x350c466801d07ea 0x1f14284855d0d6a 0x1ee43bf87bd0f76) (w 0x31c28f88ff0b7a 0x7043f481bd0322 0x19942e485d30e56 0x31c2de8aca803b)))) (q (q (q (w 0x141228fc01d06f2 0x9dc44685a3098e 0xa1401f81e5192a 0x213445f81e70a3e) (w 0x74086813d0282 0x10041d3401d86f2 0x74142827706ba 0x79401f81e7025e)) (q (w 0x5041bc81f503ee 0x251c1d3451f827a 0x7d40fb812f003a 0xe9e09e814106f2) (w 0x2bec0c288bd0e09 0x7cc0fb81510bee 0x4f40a0837903ea 0xe9c1ae41518a3e))) (q (q (w 0x4f401f81e502a2 0x24120a8c14106f2 0x2e143c0418583f2 0x1ef40df874e874f) (w 0x103c46d84c3098e 0x251c2eb87c50f76 0x5440c78077114a 0x3d434f8b0501ea)) (q (w 0xde61bc8355074e 0x1ef41d884c31295 0xd543db87bb0f8a 0x742e888ad0322) (w 0xa442eb81511c2e 0xde445285f717fe 0xec4263894a8a3f 0x1edc3dd87c50e9e))))) (q (q (q (q (w 0x64428f8ac70b7a 0x742e88285115a 0x385c5ff82910bae 0x26445285f702a2) (w 0xd043f0451f86f2 0x22942fb8bff003a 0xd940068e17168e 0x5441bc824b0a3e)) (q (w 0x32e400287188b93 0x1ef41be84c30e9e 0x1dfc3db87bb0f8a 0x64400e833f0f72) (w 0x22942e885d7115a 0xde40a88e170a3e 0x229414285bd0b92 0x131c1ba8cf2800b))) (q (q (w 0x18c32e401d823a 0xb140c1851082a3 0xa44020890f016a 0x5c5d3810d1252) (w 0x2a7466f805300ba 0x1d6c3618759012e 0x6a47238327036e 0x6440028e6f02a2)) (q (w 0x4a00bc0fb01ea 0x30ac58381b30b32 0x15b407a80fb002e 0x6cc39840178322) (w 0x2640c88b7916fa 0x391c03140418136 0x63404b804109fa 0x5c200bc191002e)))) (q (q (q (w 0x1e343a9404181c2 0x2d623286f480c7 0x84c3ec84bf00bd 0x15ca070c203018e) (w 0x16f41f1415187ee 0x1d5c6778720858b 0x25ac0d481b30fda 0x1cf43ec87f10322)) (q (w 0x1e4418b8b1e86f3 0x17dc1438bef02c2 0xe8c3f48a3c82c3 0x15240b082910552) (w 0x36741bc854107de 0x1f6419087410662 0x174416287bb018e 0x17dc1f182df0a8e))) (q (q (w 0x1cbc24b41618b9e 0x190c3b780fd0747 0x1f2c0b0805f0482 0xf8c2e883210fb2) (w 0xb143dd80c706f2 0x184c02f41618b9e 0x5840708213104e 0x1f642e8832106f2)) (q (w 0x173c16287bb018e 0x172c29b852a82c3 0x156c27985f50b6a 0xda41b581510eae) (w 0x20fc6648abd06ca 0xa6437e873d06f2 0x209c02f86730dba 0xb7c2fb80e10426)))))) (q (q (q (q (q (w 0x1f2c3c787f107c6 0x1eec06387d90ba2 0x3860b085cf058a 0x584070810f19b1) (w 0x173c2e882c50f76 0x6dc06a40e187c6 0x5865a88cab01ab 0x1ed2162ca231b5d)) (q (w 0x2e4c39a43798b7a 0x12fe55587b687ef 0x22443a781ab0f79 0x1e0227ec7c109e6) (w 0xff651183fd1972 0x1d9c3db87190e9e 0x67c0db81b50356 0xeac3b3451f8322))) (q (q (w 0x1d3c0d381930e32 0x13f428f87bd09e2 0x120c3de44f18e6a 0x1d3c0c981ab0ece) (w 0x15aa27ec7350f82 0xbe42fa8173086a 0x26646618c0305f6 0x1ef20b9c39d1b56)) (q (w 0x1edc0db82fb88fa 0x1cd4278819102e6 0x67c17d417389fa 0x1cd427e81730ece) (w 0x6d447887bc82e7 0x5cc38c84f10e6a 0xbec55087b685f7 0x1cd217dc1730e32)))) (q (q (q (w 0x1c6417d874f034e 0x64c39a417382e6 0x2aa43de41938ece 0x6ac28887bc85f7) (w 0x11f63a781910e6a 0x1c9a17dc2fb0e9d 0x1264049878101ea 0x2b64140893500d2)) (q (w 0x1f0428a8ba908b6 0x64444c82fb08fa 0x46c60140699986 0x1d3c1fb82fb00d2) (w 0x1d3c25f874f0326 0x23c049878080d3 0x64e3e085ae8237 0xbee4d08ba915a1))) (q (q (w 0x1c0c52784030575 0x144436f84bd1572 0xa443e284431266 0x1a40c881730a2a) (w 0xbec3db42bb8f82 0x1f0402587190366 0x12e39a80690322 0x1c644f389490501)) (q (w 0x1d9c0ce819b0f6e 0x1a40c882bb0096 0xff438c404b8e6a 0x6440cf8767036a) (w 0xaee3de81b70f6e 0x12e03487350096 0x1a217dc3951341 0x1a215dc7350576))))) (q (q (q (q (w 0x217a1fbc19107fa 0x2d543c08ac90062 0xaec0c8856d1856 0x1452018c04b00d2) (w 0x1d42758031180e 0xbe45bd83f71746 0x6443e083951866 0x12c0fe81fb00d2)) (q (w 0x16bc38c40318576 0xc403ac7b70366 0xaec39a80690f82 0x1a43e080748063) (w 0xc417d82bb0e6a 0xaea018c04b00d2 0x1d9c0cd87190326 0xc603487350062))) (q (q (w 0x3012025c0810759 0x6e43804069837e 0x1f1425e8443149e 0x168c03487bb0996) (w 0x144455c84030b86 0x1a63e081bf0a2a 0x1d640a88cd01e1 0xeca0d9c5490d01)) (q (w 0x6cc2e58321054a 0x1edc03a86730dba 0x143c38c88f10886 0xc43e08193019e) (w 0xa20dcc0690ece 0x14440dc82bb89ba 0xecc4a2868085f3 0xc403a86730dba)))) (q (q (q (w 0x1edc15280690ece 0x1c6422882f90396 0x6dc2a240698326 0x8c611887d88327) (w 0x1dc217cc8f30fd9 0x5ca17dc3330cb6 0x32aa0b9c0c70b7a 0x288c3c443338672)) (q (w 0x1e521cacb791972 0x6441b3818d0822 0xfde07a8aea86cf 0x1f6a1fec1b70e2d) (w 0xff62a283fd1846 0x288c54e88cb0f29 0x116e1cb8caa8807 0x16c40a580d30dcd))) (q (q (w 0x9744b6879681a7 0x101a0a5c7c103f2 0x34c203c1490c2e 0x9742c6814a88fb) (w 0x101c25b414b88fa 0x7e412e80d30296 0x166c29c88388297 0xba431b414b8296)) (q (w 0x3324353825b044e 0x19f422689b3107e 0x302435c88fb0d7e 0x96e2a48a30844f) (w 0x101e09a81390f01 0x11f64ae89370fc5 0x183a25fc86700bd 0x12f423144cb81fe))))))) (q (q (q (q (q (q (w 0x130c2ae8d4089bb 0x207c093897489d7 0x11f44ae87c689e3 0x1c8c6a4850888fb) (w 0x147e2de87c489fb 0x13c63fa84f10fa9 0x1f6c3e383570fc5 0x1aec67045398ea6)) (q (w 0x1f122b5c4571266 0x1ef43dd87b51a06 0xc522c6c7670062 0xb9c3584315818e) (w 0x16c60638b9a8b33 0xf922d7c2e70b5d 0xb9c44843e585ce 0x174e17386e28b93))) (q (q (w 0x3a008c2e70021 0xb9c005400f85ce 0x17d617387aa8017 0x2aea272c2e709c9) (w 0xb9c279460f85ce 0x184e17386f289e7 0x2ec231bc2e715c1 0xb9c5a2465d85ce)) (q (w 0x1ac61738c4c8d03 0x323a35dc2e718cd 0xb9c43846e385ce 0x1bd61738d5c8de7) (w 0x24d2380c2e70f2d 0xb9c296470585ce 0x120e17384828a5b 0x252229c2e708a5)))) (q (q (q (w 0xb9c27b409585ce 0x19de173867689ef 0x28aa38bc2e71ae5 0xb9c218472b85ce) (w 0x1cc617388488863 0x1ec2245c2e70915 0xb9c677474185ce 0x1e36173879a8eb7)) (q (w 0x117a032c2e700c9 0xb9c067445f85ce 0x60e1738182819f 0x1cca16bc2e705ad) (w 0x215c3ac42e785ce 0x167c43489e50f2a 0x16f441c880f0fda 0x1ef400287cd0ada))) (q (q (w 0x1fb45b9840f018e 0x16f42b688390772 0x116a399c0c70f7a 0x2fb41e283c10556) (w 0xf041558dd488b7 0xcca3cbc89f078a 0x1d6444f879716ba 0x1fb414287cd003a)) (q (w 0x16f42b688390bf2 0x1b7c30688830e06 0x31c3de86e90dba 0x20e43f643338ffa) (w 0x234c381856d003a 0x1d34660862d110e 0xf0c3ac83850f9a 0x1cfc65582a7113e))))) (q (q (q (q (w 0x31c3de83390676 0x15242de863a803b 0xaac15385711956 0xccc00e83c50522) (w 0x31c3de87fd16e6 0x32aa00ec7330ee2 0x116c45083390676 0x1fc483401d803a)) (q (w 0xd543de42a78e46 0x71c3ac42ab818e 0x326c09389e511a2 0x167c41c855d0fda) (w 0x1f342de81910ee2 0x1ccc06387bd0556 0x1f4200ec56d003a 0xaae0fe83310d76))) (q (q (w 0x28c3eb89951991 0x8ec12087c90ba2 0x5e43f5810d0ab2 0x1b4c305867312f6) (w 0xf243288655104e 0xcdc18e4333879a 0xd8c55f83910c26 0x39c18687b906c2)) (q (w 0x21aa18ec5d10406 0x28c3eb831d132a 0x4346b440a38ba2 0x211c3e4827b0146) (w 0x28e19982790476 0x5ec2b8830d0005 0x1b6438688370dba 0x28c3f5855d12f6)))) (q (q (q (w 0xf341e4833304f6 0x28e1e983cf07a2 0xc761e583c90b05 0x87e1e583c9043d) (w 0xecc11e837702a1 0x19f431286dd0762 0x25ec2ae86d90e1a 0xa643c583cd0792)) (q (w 0x110c11c871e8667 0x10ec3b680810fce 0xf1c65f84411022 0x138c38042398792) (w 0x156c28980010b26 0x8e434b86d30aa6 0x8e61e683c90802 0x10ec3f384430a29))) (q (q (w 0x1b5c0c8869b1022 0x8e43f5897b0666 0xf241e387d70b7a 0x1452199c7a7079a) (w 0x1f9c221871f039a 0x1104408843b0102 0x25ea19cc3c9078e 0xf2419dc6970da6)) (q (w 0x8e219cc339079a 0x1e9c19c87eb0b7a 0x6c44e842398666 0x1f9c3aa8811089a) (w 0xf1c25e84db09ce 0xf8c45243338792 0xd5645282388673 0x1f944bd86d5043d)))))) (q (q (q (q (q (w 0xd541f1825d0fd6 0xd562de83cd0792 0x143c221833b0875 0xf341e483c70052) (w 0x1f9c2de80650fd6 0x8e42de881306aa 0x19c43828e2c8473 0x25942cd88bb07d6)) (q (w 0x97411c87b903f2 0xd561b589208677 0x19c21b0c4df0be9 0x1fac1998e2d0b5a) (w 0x97406387d712f6 0x20444b286970da6 0xf1c1e4833b0fce 0x7e411c87b9079a))) (q (q (w 0xcee07e86e68667 0x25ea1e2c4bd1c59 0x43425686ab114e 0xf2c1e683c9006a) (w 0x1f943f582390f72 0xfc46f43cf8666 0x28438f87a70122 0x1db41b2819d0fa6)) (q (w 0x3f4360873b0ce2 0xf3c07380ff01ee 0x31c3eb83c9078e 0x1e9a0cec2390f72) (w 0xe4c16582e70142 0x3f436086710eda 0xf241e380ff01ee 0x39c0ce82390f72)))) (q (q (q (w 0x146c29d83b88597 0x1cac1c8822485cf 0xb9c16c86ff0ce2 0x8ac0ce8285042e) (w 0xb2c28d82d50636 0x18220cec2390f72 0xce446f87eb0476 0x183409380c70fae)) (q (w 0x1a6465f87a70d5e 0xccc3f2831d0d56 0xf241e3819d0f92 0x2c02115c2390f72) (w 0x1c7c35782a50cfa 0x6fc0e184ad0eaa 0x3f4428818d021a 0x31c3eb83cb0792))) (q (q (w 0xccc3f2819d0f92 0x8ac3b682390f72 0x12b408688508597 0x1f9c408869711a6) (w 0x1f941e583c9078e 0x1ee4115876d0666 0x742115c2cb0472 0x4743aa810d037e)) (q (w 0xc743b683cb095a 0x1dc220869711a6 0x1f941e483c70456 0x1ee40ce87c90666) (w 0x10dc3f5419d8472 0x12f40ce87e7043e 0x110434b88d3094e 0xccc3f2822b00ee))))) (q (q (q (q (w 0x6761e583c9078e 0xa9405481070765 0x8e43dc80c70fae 0x110434e861b0cfa) (w 0x113c4c983c9078e 0x1cec0c881bb0e3e 0xf1c428818900ee 0x8e43dc80fd0792)) (q (w 0x16cc5bf8670820f 0x674097812d0256 0x41c11c87b901fa 0x1dc5fd41078fce) (w 0xa6434e803d14aa 0x1f5c1e483c71022 0x8e43dc80fd018e 0x22a0e8c0050f4e))) (q (q (w 0x1f241b5881109ea 0x6c41e483c703a2 0x31c3eb81070eaa 0x41e3f382390f72) (w 0x28a0d8c36b1bf5 0x41c3b681a50532 0x8e43dc80c70fae 0x41c3b6808d0fce)) (q (w 0x156465185748147 0x1a5c46686d30dba 0xf241e38811089a 0x15b410987e7079a) (w 0x67416f88670a92 0x28c3d382390f72 0x41e14c803c8147 0x8e43dc80c70fae)))) (q (q (q (w 0x1a7405080e7034b 0x2861e483c70882 0x2843b680fd0349 0xf241e384410d3a) (w 0x2a92050c2390f72 0x2043b6871f0386 0x28c0508077011a 0x1c7a050c2390f72)) (q (w 0x1e840d680fd0e4e 0x1f5c28880cf0eaa 0x8e43dc819d018e 0x2840d2c0a30322) (w 0x6b600280a18f4e 0xa9414680af0e3d 0x33641908a3d0522 0x144408784430322))) (q (q (w 0x29842a485c90a1e 0x31c3eb82df10ce 0x1ee410980a3033a 0x2be050856d0472) (w 0x1b6433e81a50115 0x1f5c1e683c912f6 0x69611c87b9018e 0x1f5c05787eb06da)) (q (w 0x8e43dc87c9018e 0x7464578b4c815f 0x1d7411b8291019e 0xdf40078bef0eaa) (w 0x19c44d8810f0fca 0x1db462b87eb034a 0x6b44a389f514aa 0x31c3eb82130ada))))))))) (q (q (q (q (q (q (q (q (w 0x1ee405080a3033a 0xf92050c0af0472 0x14044b840a387d6 0x2140928178815f) (w 0x2840748c18824b 0x25f465c8788833b 0x43f141a5912a 0x6b6252824100c6)) (q (w 0x10843b58453049d 0x12f40ad82b51a3e 0x12ac15f87db08ca 0x1ab41a4865f1c2a) (w 0x1b5c44d88370c1a 0x156c49589270db2 0x1d4c20783e3035a 0x18c3f184a50462))) (q (q (w 0x13467240638482 0x260c060802107ea 0x234467882d009e 0x2a010c0a1089a) (w 0x208c0bc400b841a 0x13e23683e4809b 0x30607d80f51119 0x1dc3598afb0da1)) (q (w 0x6b6236865c82b7 0x5da0cac1bb0329 0x66c3b5420d92de 0x66e0d087390e3a) (w 0x340048895171d 0x2a095c0f30256 0x36424b400b8556 0x364444481b0843f)))) (q (q (q (w 0x35e1f180d68457 0x337a118c21310a5 0x21dc52d42378376 0xc8417242398986) (w 0x5dc092819c849f 0xad605086028557 0x135215fc0a10c09 0x28434442cb8142)) (q (w 0xb9605088a885b3 0x18e2173c0a10d15 0x2842fd431d8142 0xf1e0508ab68667) (w 0x30a1e4c0a11565 0x28466a40c38142 0xf360508cd68797 0x33b2041c0a10105))) (q (q (w 0x28400a43cf8142 0xf460508a10802b 0x128a00fc0a1003d 0x28434843d38142) (w 0x11e05080468843 0x2b42050c0a105d9 0x5d40b642ed818e 0xb4e14282d282db)) (q (w 0x69218ac00d0629 0x31c2d441a5818e 0x5660d781588883 0x8a20d7c3e30861) (w 0x5d447c4229801a 0x114e19885ca8863 0x1ed43e28aad0e31 0x6643de445b8f6e))))) (q (q (q (q (w 0x6663da874f0f8a 0x1dac3bc8b4f0e91 0x9740fc84b68947 0x12ae14b8d28894f) (w 0x1e7a07fc0ff0b65 0xef43f144ad866e 0x20c31f43bd818e 0x1d1c13780e9009a)) (q (w 0xbfc3ce8321142e 0xec2041c0c70fc6 0x5dc40a867304de 0x434041831b01ce) (w 0xa140fe838f1a56 0x17c06387e305aa 0x1c1c27f408386ca 0x199c107879f05fa))) (q (q (w 0xbdc25640e985aa 0xc6a041c08301d2 0x3a616a86230d82 0x17c06386430fc5) (w 0x3a432583210476 0x83e37280838106 0x43450b80e71145 0x9141ae880506ca)) (q (w 0xc8419883370f3e 0x1f8c16a8285041e 0x126a041c083018e 0x50409e888d0066) (w 0x83e0418779006a 0x22341c781411a55 0xa1407980f90d82 0x1e7c10782d5018e)))) (q (q (q (w 0x20c3bc8331066e 0x17c137883081f3 0x5041b1823b0496 0x3a4101888d06ca) (w 0x3e42c586670c46 0xb5414280830ef2 0x2232041c0c70fc6 0xa142c586231172)) (q (w 0xef43bc819105aa 0x6dc3fe40f98106 0x16469587471592 0xd8c01a890d1afe) (w 0x31c3f182d5050a 0x3e404183bd0ef2 0x4bc425875e81f3 0x20c1de877901f2))) (q (q (w 0x1a32041c0c70fc6 0xb6436640f983f2 0x17404c88de841f 0x1f1400b804484df) (w 0x9bc0a087d50fc6 0x18cc2de880c802f 0x9bc3e28273002e 0x342b68a1e802f)) (q (w 0x21aa00bc01700ba 0x159c009426f81ce 0xbde199860085b3 0x350a17ec44d0965) (w 0x21f442243bd8aba 0xfe405544ad8986 0xec41d98c0905d2 0x2be2055c6730d6a)))))) (q (q (q (q (q (w 0x1dc02644d58d2a 0x336438b832111be 0x2f610980bd0522 0x28433781eb0701) (w 0x3ac26184c107a2 0x102c33f82e483d7 0x233421f843d07d2 0xa740f585090d6a)) (q (w 0x3ac08283b3075e 0x20dc092884502f6 0x35b4250849f0cfa 0x1a745bb41eb889a) (w 0x2dd20f5c44d03d6 0x207c1c042e58d3a 0xec41d98329020a 0xb96172867d106e))) (q (q (w 0x4842ba862b02ed 0x7b40ce82bf0a96 0x1b2c1f482e503d2 0xf4418e867f0cde) (w 0x130c26284c1008e 0x21422684a1093e 0x40a0f4c1eb0112 0x18ba081c509110a)) (q (w 0x10fa064c0dd0192 0x49c3e340dd889a 0x130c3c841ed8fb2 0x352465c8a23111a) (w 0x16c0f342bf96f2 0xc4467584bb01a6 0x97406381311a4a 0x1f0a172c8cb03f2)))) (q (q (q (w 0x2fda188ca231196 0x36621c0c5dd13ce 0x196c1c0840b9b5a 0x77c6d443818bba) (w 0x6440a787511b8a 0x2bdc09785fe8977 0x33f45bc89e70dc6 0x53c0d580c70976)) (q (w 0x2b407244bb8322 0x242433540ad9342 0xb943c882bf125e 0xd941ce888d0b7a) (w 0x62c11b805f015a 0x288c5bc8cb919fa 0x2f1444189c8846f 0x122c44682bf089a))) (q (q (w 0x2de43c88cfd0b7a 0x8dc086813109b7 0x31c01889e71972 0x6440a78a23036a) (w 0x4641d644df8976 0x2e414882af00be 0x1b0c047818b00a6 0x1d5c2de844d10d2)) (q (w 0x53c25d84df0622 0x31c01881911446 0x2c94208414f8356 0x1c820d5c191031a) (w 0x1dc2de82e5018a 0x6440a78cb50356 0x3160da80c70062 0x53e4f38bf70815))))) (q (q (q (q (w 0x6440cf80c50701 0x6442ca40c58a06 0x196c2ee81870cb6 0x17744f38503018a) (w 0x32d20c3c65b0a06 0x8a2058c5030162 0x322c16c839900ae 0x6ac5bc894913da)) (q (w 0x2c467e819100aa 0x1cfa058c0c5030e 0x2de416240c5804e 0x1440b58228830f) (w 0x26640c4818b07ee 0x39043e6416b873a 0x1e544f68366833f 0x2de40978131025a))) (q (q (w 0x6ae0588191030e 0x1ff40c3819f0e45 0xfdc615805f02d6 0x2c40c881ab0312) (w 0xe1c1798b4682d7 0xfdc02c805102d6 0x2de40d581890316 0x5ae05880c70322)) (q (w 0x2c145b789510f29 0x2b7a0d5ca23067e 0xbe43f68759098e 0x99458741b58f9a) (w 0x1ff40b9872507c6 0x110402f80b1036a 0x6440fd80b9055e 0x3143ac81a70e46)))) (q (q (q (w 0x33141e041738162 0x6d43fe8dab1986 0x6ac2018a2302e6 0x23c0c58053001a) (w 0x1c8c00e805f0322 0x3140b58759034e 0xe5c3fe41738162 0xacc1588cab036a)) (q (w 0x2cc1198ad4836b 0x17c0b981b50172 0x23c0c58053003a 0x1c8c0d584031446) (w 0x3140b58759034e 0xe92029c1910162 0x25c02f85bd01ae 0xfdc3ca818d0312))) (q (q (w 0x288c20181ab00a6 0x5ac3ac81a70e46 0x31406380310322 0x31a410f40538162) (w 0x2ce0ba849902a6 0x79c05cc5bd01a5 0x35e01881911196 0x31c06b85af0165)) (q (w 0x2ce0c88a2300a6 0x16f406bc0291cb1 0x3d40f380b902d7 0x31c01880b3125a) (w 0x2ce0c88a2300a6 0x51459f8ab51259 0x288c58281e302d6 0x31c01881910166))))))) (q (q (q (q (q (q (w 0x16f401440b380a6 0x2cc54e816a8173 0x14c06380310322 0x145403e81828167) (w 0x2cc02981911cb2 0x6444f38cb080a7 0x14c3a240b38162 0x33d2059c5af0166)) (q (w 0x2cc15982b10b5e 0x1362058c0b10322 0x60a059c51110b2 0xc428885150b7a) (w 0xbec0c88173818e 0x1772058c0530162 0x64402980b102e6 0x2c620a86f280a7))) (q (q (w 0x29408684db02a5 0x69c3a941739446 0x66a0c1ce450e3a 0x14c0c6c17d0b5e) (w 0x2a040298a0b1502 0x14c0c68a0a834f 0xa3c1168716831b 0x4d425a41b5851a)) (q (w 0x197403e413588ea 0x144428a84d705ae 0x64c3c441fb8322 0x232c0d380530f2a) (w 0x64e0c681fb0322 0x64c0c88a9d0add 0x64e0c681fb00a6 0x61a0fdc05307f9)))) (q (q (q (w 0xe52132c1fb0322 0x7ec029819101aa 0x356029856f04ca 0x144401485ab0a19) (w 0x60e0c1802684cb 0xa360c8805304ca 0x14520c1c0530305 0x64c146828f8322)) (q (w 0x1d6c4fd428d81aa 0x7dc0fa81f30352 0x69c02981910f12 0x20f203cc19100f2) (w 0x1e243c2888d0532 0x1dc04b805f1cd2 0x14c32e848300f2 0xa3c0138443034e))) (q (q (w 0xc1a03cc28d01aa 0x2e428841a98532 0x2c2401881930322 0xa3403c8191001a) (w 0x16bc0be407981aa 0x14c0cd807900a6 0x1e40298a0b00f2 0x16f415d851080f3)) (q (w 0x3f401889610306 0x64403c81410312 0x39343c440b9831a 0x64403c818d160a) (w 0xffa06ac1a700a6 0x63458287890b5e 0x69c029819100f2 0x145203cc0b901aa))))) (q (q (q (q (w 0x1e40fd40b984ca 0x61c0db839481ab 0x1e406a85450ade 0x14e0c88053031a) (w 0x17c02982bf1a95 0x2c140f187a9000a 0x2ad459f4079864e 0x1e0403c805481ab)) (q (w 0x78c06a80a5032a 0x95407d81bb160a 0x2e5c1e040559972 0x1541ca8387015a) (w 0x3ec65c818b03c6 0x954582812f0356 0x4fc0b940558376 0x2942de8dad046e))) (q (q (w 0x1e140ca878103ce 0x32e40dd8a2316f2 0x2a9c446407993ce 0xa6422687910e82) (w 0x34c01481f703e6 0x1e143c080530b7a 0x1e41ca805f03ce 0x6ec5118b791972)) (q (w 0x1e043c28045032a 0x288c5bc81871972 0x1540ca81bb00a6 0x2b616487f280ab) (w 0x35623a80f5092d 0x1c5eb89ed1239 0xf6c380412f8bee 0x8a20b9c78d027f)))) (q (q (q (w 0x60e0de8599025a 0x17a0c6c54d0ba5 0x52437a4191848a 0x10dc0c688088293) (w 0x64e1b483b0831b 0x1a9a0cdc2910439 0x10ac1e141a78a92 0x20943f641b78736)) (q (w 0x76c0ec827c8377 0x22c28b816483c7 0x2be20f9c75906d6 0x1ffc3a741f5836a) (w 0x13540fa41fb8f6a 0x2d424b41f58426 0x8766a387cc816b 0x16ca114c0e702c9))) (q (q (w 0xc8416642378b42 0x18b44438529068a 0x49c1b68229103e 0x285a122c05f0453) (w 0x15d212ac16d08fa 0x7d2055c44d0156 0x17c03b81f58ada 0xbfc20781dd0e2a)) (q (w 0x39c0fa4265824e 0x148c2b8427d80ee 0x8dc0fa428d8a42 0x133428442378426) (w 0x1b74055428f888a 0x64e33981930157 0x13a158c33d00bd 0x2c609c84b70162)))))) (q (q (q (q (q (w 0x247209cc4930e5d 0x265a159c8df00c2 0x5da15dc5210a46 0x1af448e426b84d6) (w 0x17c2b6821311be 0x7e425980771b1a 0x5215fc25d02ea 0xb1602f808d0532)) (q (w 0x5ea166c81300bd 0x146413b40ef81de 0xdcc2b085a30aaa 0x764375423f847e) (w 0xf3c3f7860085af 0x339c1d742d9824e 0x43460881ec85e7 0x21842e785f085f7))) (q (q (w 0x38ea188c7e30fb2 0x30f43dd434588ae 0xdce517862c86cf 0x18b44698a370951) (w 0x23ec0d943818986 0xe5628485bd0d72 0x1c641cbc0750db9 0x16f466c83998366)) (q (w 0x29042da852b0a6e 0x84c0da439d8b8e 0xe621d7c56d1b46 0x1dc1d783998b7a) (w 0x1c8420781270e2a 0x28f41a289e10e36 0xd162a4839d0642 0x80c0738139092d)))) (q (q (q (w 0x2784593886311ce 0xc840ba886700be 0x1c6427488d8873b 0xf9c1ce85bd075f) (w 0x170c2da82df0a56 0x5d408b83450b96 0x78c00a41178fd2 0xc8451e41e39136)) (q (w 0x310c14887e119b2 0x8de0ba8213046e 0x27842bf83970ae9 0x8dc1cc43458fd2) (w 0x152408b87e9068a 0x1ff41b684ae846f 0xe5e3e681bb0e46 0x152411b856d0689))) (q (q (w 0x12b43da4237822e 0xe663e281970f76 0xf4c481810510c9 0x108c1fc84810006) (w 0x1ba427688290a12 0x2c9c29081e30d7e 0x5d402f89e1068a 0x219a1a2c7e9072e)) (q (w 0xe641a2839d85be 0x45c1cb82370b7a 0x17045d741178fd2 0x7cc05e8cd9181a) (w 0x1f342a6856d0426 0x215205ec54f1956 0x17c16482990482 0x1f340ba8da3017a))))) (q (q (q (q (w 0x2f62268ca90376 0x17c16482990099 0x5d422681bb073a 0x2f605e85cb0642) (w 0x2f605e844d1951 0x39c18b819b11cd 0xc8403b8091092e 0x33640da85470272)) (q (w 0x66e2b6821305be 0x1e0c39b81eb044d 0x347a0f9c08d0f9e 0x17646b681f314fa) (w 0x90409441f3811a 0x1a9c29f8299020a 0x2340f987cb0e7a 0x1a7433e883e820b))) (q (q (w 0x16d429583e704c2 0x15242e585c30642 0x6ec0564105820a 0x368c0cd805f020a) (w 0x16f427440ad82ea 0x11a416380c8820b 0x28419982ab11ca 0x7a4260804705ce)) (q (w 0x127c04280890206 0x1cd4042c4a103d6 0x1efa050c5bd0efe 0x220c05a40c98b7a) (w 0x20a441586b501ce 0x41465380c90142 0x45c05e80ad06f2 0x45c05e80ad1952)))) (q (q (q (w 0x8a4605808a8143 0x1f343f687fd06da 0x2d615083b2815b 0x23ec162825b0739) (w 0x130c28486bf0d72 0x1f3c3c187cb0faa 0x20ac13e8982817b 0x32404287468193)) (q (w 0x49c11488030f3a 0x20543ce8192810b 0x17c14c8d1f154e 0x2240bd4085810a) (w 0x32609183c9033a 0xf440648cdd02c9 0x3263f7878f0e7a 0x9844f483f50799))) (q (q (w 0x32402f8299003e 0x21cc4148509051e 0x19cc33d8815119a 0x1fbc3fa836d0116) (w 0x113405e80850f1e 0x220c5294085815a 0x142407386b5092e 0x2f609384c31a06)) (q (w 0x329a064c32305b1 0x11341bc851f017a 0x21605080851952 0x2861f188a51221) (w 0x1c2205ec029086d 0x1a1c35a82010e1a 0x1f54261863d0a12 0x1284023410385fe)))))))) (q (q (q (q (q (q (w 0x20ac53587471006 0x99409380e71a06 0x40e08182ff0b7e 0x18f418e83f91461) (w 0x20a4284828f0992 0x19e433d88fb10e6 0x1fbc3fa836d0116 0x2b422681030f96)) (q (w 0x2b604280bd05fe 0x88a05ac3250169 0xccc36681f11a1e 0x40e09082eb078e) (w 0x872077c08901dd 0x49405a80ef0206 0x20dc44188fb0e06 0x1ad435c86b70cfa))) (q (q (w 0x1ed426185090d7e 0x2d63e787830faa 0x1f141b684c30ddd 0xc146814103824e) (w 0x28fc21d41058472 0x18c434c876509e2 0x4141dd8105103e 0x2f422680b50206)) (q (w 0x14244368a06816b 0x22401286e08207 0xb641f983fb08aa 0x3334191830307a6) (w 0xb9a012c36d14b6 0x23ec07784550792 0x943398679102a 0x3bc06440259052)))) (q (q (q (w 0x1afc33e883714b6 0x1334264826b004a 0x1bec150829d0206 0xdb43f7878f0aba) (w 0x1fd43dd83350f96 0x21405e844d016a 0xa2c3de4025815a 0x1f343f681bb0ffa)) (q (w 0x21405e80ad004a 0x1afc41b815e804b 0x1382042c6b5119a 0x9842ba83e70a92) (w 0xa6400a869d0dd2 0x173c452805f1b1a 0x2b63c187cf02ea 0xcf412d83e7061d))) (q (q (w 0x5437440b590ce 0x2d402f82990ff6 0x12d205ac7830f9e 0x4e402e83bd097a) (w 0x237c159891d0a92 0x15b41098867067a 0x2d403b8d8d00be 0x5d416f80ad0faa)) (q (w 0x113415f8025089a 0x231c01240ad804a 0x19cc190883e816b 0x34ec087881519b2) (w 0x2d429a85b301ce 0x23422684b308ea 0x942e788a500be 0x2f629e8138816b))))) (q (q (q (q (w 0x1cac464856512bd 0x17e405e85430406 0x17d422684b30532 0x2d43428a210ba6) (w 0x17c04682df1362 0x2d601285cf114a 0x1394231847d073d 0x78c37440bd897a)) (q (w 0xa644f485751006 0x18d424b40c9811a 0x3be226843f0d3a 0x1dc46f82b31c6d) (w 0xf9c09c80bd01de 0xb7c2b68213067a 0x4e42a341038a9a 0x17c22680c8820b))) (q (q (w 0x2b401285490206 0xf9c2704103816a 0x14840f1869d04c2 0x23422682990192) (w 0x40c16f886700be 0x2f2056c0ad016a 0xf6409f40b5831a 0x15b410982b2817b)) (q (w 0xbf403b808d00be 0x7e412e80b50ef6 0x2b601280ad017a 0xbda05ac3370e1d) (w 0xda4091811f01d6 0x215409483290656 0x1cfc12088211232 0x229402f82c90532)))) (q (q (q (w 0x1fdc3c981750b9e 0x15c4472842081d7 0x15242d285a71462 0xb7c5b988670bbe) (w 0x19d438187f70f26 0xdb4045867911f6 0x1f3401280eb0ffa 0xa644234103815a)) (q (w 0x209c081805f0592 0x1ff41b6808b0ce6 0x1f34012817501d6 0x12f43bd40eb815a) (w 0x8044bd892f0812 0x19d4343870d0e06 0xdb4045863d0ce6 0x1f3417f818d0ffa))) (q (q (w 0x2b601280ad01d6 0x1d40c940eb86f2 0x28744084103854a 0x2054466855102ee) (w 0x45e0c986fb1242 0x239430883d10659 0x8ac50b882b0586 0xad208fc2a10226)) (q (w 0x6c404481f1058e 0x2054331817906de 0x172c19086a30ce6 0x10c04882890a6e) (w 0x125c24d84750f02 0x45c150811f01ce 0xe8412f874f0226 0xaa42b285f106ca)))))) (q (q (q (q (w 0xed464e807104a2 0x1bf42e985f5083a 0x1efc2b68a4511da 0xb7c3bf81030e32) (w 0x64a038c5bd0b9e 0x17c14c808d084e 0x16f43bf844d00e2 0x1c601280ad01d6)) (q (w 0x118c1fc84c90005 0x21401088c90ac6 0x23406482990ec6 0x11b471c408986da) (w 0x177a064c4e507ca 0x19f43818a5b1476 0x152423386e90dbe 0xf7c2ae836d091a))) (q (q (w 0x1bf447681990192 0x22402f856d05be 0x1ed43bf87c5089a 0x5d40568071004a) (w 0xf140f340718b7a 0x25b408680d114d6 0x14c40d184770e02 0x974373859b01ce)) (q (w 0x1134044c61703f2 0x25b43068e608193 0xbcc380870b0602 0x68c2d184770bbe) (w 0x974373859b0a62 0x34a075c36d03f2 0x1c405680250192 0x13ec0e580b88193)))) (q (q (q (w 0x216438240b985a2 0x2a42081c1cd0a22 0x45e50684c70afa 0x117c2e488af075d) (w 0x11941f381170f8a 0x1d3c3dd84970936 0x47e06387b50372 0xebc5ef83e70a55)) (q (w 0x117c2e488af0a1e 0x234c38180730f8a 0x39c27d862d110e 0x1ed43a78597023e) (w 0x31c2de81b90f76 0x1254237810080e7 0x90c485411f8936 0x10fc46c87110e42))) (q (q (w 0xea45eb85468243 0x32da091c4950bee 0x17c046868f0612 0xf9c08f8123114a) (w 0x31c03285030242 0x5b4287844302ea 0xa428881cd11e2 0x1a64329862d110e)) (q (w 0x48603980b90c62 0x1f2c3ea89eb0ea1 0x23c431688d30242 0x1cc01480b900ca) (w 0x173 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139104060391538),(1,3874194599633979097127),(2,12550791327),(5,102816619528327),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,8782530966035846037480816169443342),(11,9297947230505981272188),(12,15101067288),(13,91284746309640615218200616),(14,123158255755360),(15,124836680528061379620634655),(16,31737881829576923502870559),(17,415996215951816120403678511153),(18,67707889543628758546907167),(19,1843224),(20,14832844914),(22,842273746303631424),(23,12281446446),(24,12214255649),(25,896319142465953906),(26,842273745968218226),(27,82209907429036953385967623),(30,1072111387911702669827462397966),(31,842269349062525062),(32,66497856869814173953056908),(34,788217349924118560),(35,14315123814493904920648),(36,118481445648728253448912967),(37,3357667741824142663697),(38,19647110820264355939172366),(39,120410684883144),(41,33),(42,123155973906577),(47,1425454),(49,58034195239113587360751663),(50,16980385906),(51,102816619585687),(52,123707273224246),(53,9298167939323516395550),(54,8043483056852460593168),(56,554655172901898628062970642463),(57,68010121003036018823397407),(58,1860030628716863505),(60,7121280969404289523809),(61,1098922293905981472),(62,1013431426220163187),(65,1135009922716500082),(66,1589814651074633742),(67,950361788171845811),(68,562090973386888804860673916959),(69,1441252490435067936),(74,8080516178031825715357),(80,76468764358134106385809439),(81,14228750535),(85,124522938381417471658967072),(86,67706930285913678618558495),(87,623997345928685322775178084508),(88,9224362949182743617675),(89,8301904115868915343390),(90,837770147750289523),(92,68010121003036014796865567),(94,14698487922),(95,127556235215016),(96,1134994527406342268),(97,2312355645157461790017128048746530),(98,786456),(99,1581239),(100,67706930285866399618564127),(103,123709890470003),(105,1017933924792713330),(106,14698143891),(107,1013429775879102578),(110,183624951971854),(111,1504262204294520846),(112,16980598874),(114,56826155070416369027793036),(116,846779546632380530),(117,37721286688651665361836862511291752480),(119,7748069398606921326606),(120,12323713114714021290001),(124,619036214013424676788622327822),(127,6863013045421026107507),(129,123709756547217),(130,71939425145753540851187827),(131,130872972157190267245690894),(132,1139540462862303419),(133,9298028296396704440335),(135,12282405030),(136,563003285909766176),(139,4612203982417817985053),(140,106114750734351),(141,6715330995445109481526),(143,891812792381784178),(148,14508844018487257410486286),(149,824254399992012947),(151,138001192968327),(154,990912328102027411),(157,5132068673496107308178462726283296),(163,120409074024595),(164,9335038892432046751883),(165,120408737988662),(167,7121163875264222076958),(168,111225160157999574620143650),(171,4612122917622176284689),(172,129660873038208005484716046),(173,8781361828100482056207),(176,8265006135117924859937),(177,68008940267284166592618527),(179,10551785333982039891993),(180,1504252308689903647),(181,1013429775879102519),(182,981886983817388059),(183,8265006121920630620221),(185,1126020317460398194),(190,105563720744993),(191,12282388627),(193,7121253952754461941899),(194,1126020313701761138),(195,8264862008383970091104),(198,16980336754),(200,102815948431406),(201,124522938381423519241355296),(202,100615985537169),(203,819734300642762767),(205,3772981326741708044204085273165855),(206,15089589791725851959306),(207,8264979083278489608209),(208,86871082803233),(210,824246153520488512),(211,70423508057263201115824160),(212,562985691509088303),(213,8264983606123799126112),(214,1013430326843285649),(215,9335101964819008807026),(217,13577853082528738574390),(218,8781483443984602022030),(219,1139516820207960178),(220,1013409982253522998),(221,8265123232001669980187),(232,8117215979504128098318),(238,34457743432180414600708127),(239,106115422920864),(240,91819019944070),(241,1072086299564922611997035716622),(242,98416089710726),(243,124804368777350),(246,8043645209524696244251),(247,1630362445313171503),(250,100617059221646),(251,99515601338502),(252,14698569842),(253,56221765929553354757160992),(255,837768498751094899),(256,23757471843),(259,106114617516192),(261,3579082717202720612384),(262,18136064199188913963876374),(263,1625854446699905096),(268,1360112928807968785),(269,7490242865328479584320),(271,10403102867),(274,846779546564911218),(279,15101296721),(280,824254949747744882),(282,8597025012095827361942),(287,940943846867737879179220705325),(290,453123836667912325604386799647),(291,8265123225407821971498),(294,95669055742090),(295,55918980662457585532928014),(297,26901551294266455890206734),(298,41875103907943641952497364479131246614),(299,436899195593687069),(300,6936818045462101983346),(301,202325776900176),(302,16846119026),(304,1504246260704862239),(308,1139534413736288416),(310,139102986281074),(311,45639348037424201655902222),(312,71333560175304735051579531),(315,1126034062429274226),(320,819754099772031030),(322,16845856882),(326,24696889392),(327,1585335794821341216),(339,12323433926725791727647),(341,1012721393689004072250210730009),(344,124258102992942),(348,105564995960976),(349,24696889441),(352,11585118260682304167978),(357,307039356319764441765379637276),(358,14697775150),(360,123698749366295),(361,869297544567668850),(362,102816619585650),(363,1360122824748253219),(365,837769598330101906),(366,819754100241612915),(367,1859699),(368,50180385222982426264936842372453842978),(369,981871590654828571),(370,8080543186984467931250),(374,869298643206905910),(377,37783211994006760236449824),(380,8265123215508995792923),(381,626464158251830622869556289563),(382,75565944345627858412232718),(387,4611978784842451386415),(389,137453249183858),(392,71333707753732331885248576),(393,3357667726979594665998),(394,106113476518027),(398,1769969634775760968),(407,563003835598233629),(410,981884780364947479),(412,16979976306),(413,120408805466226),(416,1013406134097363089),(417,477901076856384955207629643834),(421,468412847374868494),(422,124256559382697),(425,124808731189362),(426,19647221500734295821754394),(427,4612122911575667638301),(432,9335178521614694842568),(435,12766128783786837983258),(441,1292601820317581372),(448,10589106706979375243290),(458,4726276861637362767531416249565216),(462,127555631177843),(465,837770147146154099),(466,76170591758953643703533615),(467,716152614362857526),(469,123708548309137),(470,3357667741824142663694),(475,9334921798841399623852),(476,16980492402),(478,563007134536269856),(479,123709286514833),(485,14942425704640249831496),(487,14351832620417824284678),(488,15052993577442018426905),(490,289712427452904645289872523298),(491,11142698207316199915534),(494,138552492499059),(496,8302016733896340799603),(497,16980598898),(498,14228750536),(500,179225227747334),(502,1139534413333717165),(504,75564800543959236167942259),(512,16980549746),(513,8265127721311874981984),(514,5132053812472980413923942190088353),(515,8080493645739030790198),(521,9334894772295564476554),(523,4612100385331260809248),(524,990912328236195987),(525,9335070435771581644914),(530,1071925437301219388),(531,1860019084918644750),(535,139103389237362),(536,58033752215487703115096090),(537,792349332072929257728221052976),(539,16980344946),(540,14295916658),(544,869296994677686418),(548,1139531666702352588),(553,15570755765),(554,13578388964699202461728),(557,623979815102181690471885488160),(558,6715317483543091134495),(560,86441553675610017862246425),(561,193520556802080),(563,202318528970849),(565,1022437525694963826),(567,14161174642),(569,138005152686194),(571,16443416690),(572,124257364779122),(573,120410080493682),(574,1135012671697158205),(575,96723363376737568019644448),(577,139103321710737),(579,1103501769634365555),(580,12282404978),(581,1139509673315336306),(582,138554036093043),(583,139101174407282),(593,792357794553540476384099696670),(595,120960977158258),(597,1360122824748253201),(598,309514329630138465305336471566),(599,292766963208503313),(600,121510196109427),(607,127558516924462),(613,837770147750010995),(615,8301444678329655574542),(617,8781492447333552603182),(622,193528878342176),(626,121510733349021),(628,8043618185727237677083),(629,4612122917623384367136),(630,1657384041869484079),(631,104581381537565557044248668),(633,139103053611165),(635,9334894775043940933771),(636,160950341171361675045633237014),(638,871585958248666644077842006032),(642,563013731270483994),(643,139104060407922),(646,123709890822301),(653,842273746773524594),(654,16040525991),(658,1134993977180651535),(659,123709756645490),(661,119860996128883),(662,619035912999752160809158164636),(668,623989486730117557385377087520),(671,3837283091039662759968),(677,197919140020264),(692,824246703410520199),(693,4612122917622243393553),(699,100617059295379),(701,4612203982417885093917),(703,5111721883151362353668155370635280),(704,5111642633226190853694257642201120),(707,58337017233059922698280990),(708,9298140903433980575808),(710,5111721883151140974732571075592214),(711,202317387800593),(712,4612100385330388271133),(717,14698463346),(718,837770146676269171),(726,12282126450),(727,15100780689),(728,58337607614449670245531799),(729,6863013045421294633075),(732,138549069193246),(733,1657393388859170833),(740,139103322218696),(742,1139534963089530994),(745,139103053766856),(746,75564763627949240576204915),(753,100952021201232745854320671),(754,1630371791162007599),(755,97318390079534),(756,183623139598350),(757,13577668408551911456815),(758,9335061411529963667552),(761,138554036166771),(762,1139548159443828936),(766,139103388975218),(771,15089887040847405711394),(773,3514655),(775,123709018407069),(777,98968060395688),(780,3514641),(782,1646742),(783,67707889516591773726801950),(784,2398346971401226027025),(786,130868618297737561342558240),(787,202325776900193),(788,4612095881730760900637),(795,1139531116342476954),(798,26307608630),(800,106115490029744),(802,1139516820207960209),(803,9298140884736309698590),(804,3350823),(806,1585335794821455904),(807,292764215503224863),(809,3481903),(811,3837283081693209870350),(812,950359589014364275),(814,123709286916241),(816,8596619635894239100945),(817,3383611),(818,12550791282),(819,842274297670320242),(820,139104999669941),(821,1630371790692245551),(822,9224218816401005461676),(827,71938059978600197192482973),(830,3547457),(831,3187015),(832,8781460923787441963176),(833,27381350454),(835,3219811),(841,37781108803955435071840270),(844,3481935),(845,3514703),(847,842273747377504403),(848,139104060145778),(850,4612122903329330552864),(852,139103791677554),(856,842273747646120104),(857,711649014735487006),(865,702641815480746012),(866,1504381501306388552),(867,128107802738802),(873,3416427),(877,2842959),(881,98967590625448),(883,14698070130),(885,1360122824748253222),(886,102816686727315),(887,563000537063587866),(888,139102986403954),(889,9224358436237267411098),(890,9334894775043940892811),(891,9224214307853307166858),(892,1126015917870137491),(893,3984857043629607616544),(894,15973761225),(897,3416445),(898,123709890977992),(900,199019994038363),(902,3383659),(906,2951812335760220307470),(914,139102516559986),(915,123705796771985),(917,98967590600871),(920,116561924251783),(929,842273746303672434),(933,2730433392477196206094),(941,123705796829329),(945,3984933604823272906784),(946,138553095848011),(954,102816619225202),(955,16980336815),(958,237499880882190),(960,819735405792378934),(962,837749804301860922),(964,864771402066083904),(966,1126015369255387250),(970,1008886590141939808),(972,67706560945643365637283854),(977,842273746773524627),(978,30409315688037800978176479540589887502),(982,12323560071504010903566),(983,1139513522008613021),(985,16376463417),(1000,102816686727334),(1007,6899865994574192230514),(1012,15033565265),(1020,127556637737075),(1021,1657393387718320175),(1023,563003283694944285),(1024,13577938632224725663774),(1026,842273747041992818),(1027,1071950180943773742),(1028,16980443250),(1029,1008901983707070513),(1030,12953493618),(1033,14698274930),(1034,3383583),(1035,3579064702804748001312),(1036,9335151504413634830508),(1037,1139548161054572748),(1038,9335038892432046801043),(1039,10551947470165694996502),(1043,3383599),(1047,711647912471961630),(1048,19647258394225192691089440),(1049,75564763627946491797192819),(1050,120960977428627),(1051,3547423),(1053,183624549130257),(1054,4612046338836392173582),(1055,1441187618644942880),(1056,2482463),(1057,1288046537536094225),(1058,10551947470165694996494),(1059,1360119526280519694),(1062,842260551895662620),(1063,1013406134097330321),(1064,100615985512590),(1066,14508844018487257410519054),(1073,2398328957002448109582),(1076,10671513714),(1077,19647258394216945615552526),(1081,3514721),(1084,29319845686888028321480733),(1085,2951812344557387202574),(1087,9224385467181216030859),(1088,707150362641645626),(1089,3383643),(1091,3416379),(1094,1134987379708313724),(1095,539769061058762446553242501160),(1097,9335178522163108225184),(1101,3547439),(1103,869290946961080477),(1104,1139516820342284448),(1106,2048175),(1111,14765129809),(1113,990912328303599755),(1117,14698340499),(1118,824241204979908742),(1119,842260551895662682),(1124,19647258394225192422604814),(1126,3383631),(1131,9334894775044343546003),(1132,2951794321361710825489),(1139,19647110820264355939139598),(1140,468427693734887456),(1142,15168036999),(1143,8781492448984833335435),(1144,123709823656093),(1149,3481969),(1151,1135030266030686301),(1152,11585118260681767100442),(1154,1126020317459988618),(1162,109415830293296476361973790),(1163,1360119526213337102),(1165,8265127720761850642528),(1167,9298140903431966556219),(1168,19647258443765338347929626),(1169,114861530536310719229165648),(1170,14020088509751603503133),(1173,1630362444843409455),(1174,1013416029702013078),(1175,208915598639164),(1177,202318528774192),(1181,864793387331870763),(1184,1589839395187032144),(1185,1507433),(1186,860217),(1188,12953395360),(1197,8818412964777934823578),(1200,1013397337668722827),(1206,1126020317460406426),(1213,199019994038346),(1216,8080538682834816122944),(1230,14020088509750529499195),(1234,1720455),(1238,486445940870824006),(1240,1499305),(1241,1657384043010334767),(1242,1562802403186180128),(1253,486445940870938656),(1254,708169410360627974135089586208),(1259,19647221496230696194383889),(1260,1288047087694594065),(1265,123617277192009961460531234),(1266,4612172457219889520669),(1267,106114483200145),(1270,1171591),(1271,233653469052945),(1274,102816619479187),(1278,2951812335760220307473),(1280,333283966692048913),(1281,1139540462862344379),(1285,123158188507169),(1293,1044959371652964526),(1296,127558517072046),(1297,87971601719431),(1302,16980492475),(1304,202318528970832),(1306,1022614038431003756020789370922),(1310,3837283091039662768160),(1314,15168037033),(1316,138004280336596),(1317,130857454813223),(1319,208915598835804),(1322,1499271),(1324,869298093920854161),(1328,130857051955366),(1331,1228935),(1333,29319845686869884500394006),(1340,1126020867819782219),(1344,1302663),(1347,486432745187573774),(1355,68725987049504),(1363,309514329630138468605683433504),(1366,4612046342135665131537),(1367,119858981855286),(1375,1126002723327918234),(1381,6899902026121131114550),(1385,13356577703339808743454),(1394,202326044966960),(1395,13288923274),(1398,98416425255046),(1408,11806208973588706598929),(1410,102815075917971),(1416,837748699420827695),(1417,11806208971389616259097),(1421,130857051480199),(1422,986391685037899935),(1427,86871082655759),(1428,202317119225873),(1433,183624952004622),(1434,864777994169081871),(1443,56826413423925238221193362),(1444,810742502202261534),(1446,562999986569478158),(1448,864790096045736000),(1451,7084391984856363483200),(1455,130857051668551),(1458,1139542111659983019),(1462,1135026963334570077),(1465,138553498378336),(1466,183624549400646),(1467,183624549400590),(1468,87971601817747),(1473,1126020313701834890),(1474,824246152782233734),(1477,824246152782291087),(1478,87421510402183),(1485,56826413423925238221193367),(1493,115460936024210),(1494,6457072074813548388382),(1495,9335151509361906786461),(1498,563000535318503441),(1500,100066162270238),(1504,1099005867662516396),(1505,119857371242526),(1506,190221686366234),(1507,1013416029702013070),(1517,6752292045284460085382),(1520,123709823819920),(1524,6752310067928769839134),(1527,1071953480082833547),(1540,193520556769312),(1543,563009333156601885),(1555,7121168378859754864656),(1569,71937580309205586516566160),(1575,105562780344367),(1579,15973703867),(1581,990912328102273181),(1583,6899906541816393212058),(1588,85222285762590),(1590,14027399352),(1593,711647909250457630),(1596,226507784585264),(1598,1581225),(1602,1139513522210095258),(1611,1414163272303001647),(1613,123159932829771),(1614,819754099772031091),(1618,837769589873303595),(1621,1008905284121591904),(1630,3579082707306042089494),(1631,1504242962169978911),(1636,1441187618913378336),(1639,197919140020263),(1644,6863017558368784269427),(1648,12987070831177366765585),(1653,1126006022265364637),(1660,16980123829),(1662,106115020087453),(1664,2048046),(1665,309514329630138465305336471574),(1676,202317119627312),(1677,11142698198513597366310),(1687,1071953479478657070),(1692,819741997224288271),(1693,1288055334098952214),(1694,864770297587687439),(1696,3984933619667015426080),(1701,3579082717203257483296),(1703,3394610754722914869262),(1705,4612095863587745275918),(1709,981871590655615111),(1714,16980287672),(1717,6973711525362110013470),(1723,10551803340134145040398),(1729,1139548161054351541),(1730,623978000163466346395756265486),(1732,67705159123715196073672751),(1734,837756396002205711),(1735,3579082711705095233561),(1742,981883686357368922),(1745,16980041909),(1750,106114214764689),(1763,131405733748886),(1765,8043618171438351753274),(1771,9298140900131283918875),(1778,1135009369000632363),(1780,842273747645841542),(1784,1957934),(1786,1288112509710237727),(1796,183624952143942),(1799,1661864000386097184),(1800,986388934379659398),(1805,76471457956619870029299846),(1806,9298023790046486437952),(1809,1013397337870090382),(1810,1414228693312036911),(1814,1126020867820241035),(1817,1657384043480096815),(1822,562985691508899857),(1824,68723436544017),(1836,123709823656095),(1842,5111627788824797183853636775968800),(1843,100616723611694),(1850,12766281925968196763674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd4090c4c70ddd 0x17c45283e30f8a 0x1ed4034874f03ba 0x1cc05c87bb09d2) (w 0x149c0b94073818e 0x1cc05cc25d03f2 0x1c52092c5bd0247 0x12f428784430aa2)) (q (w 0x15f410685e10bbe 0x1d3c089869306ea 0x329410c41398372 0x18c4329877700be) (w 0x44c081871913b2 0x31c3da81b90e9e 0xf9c457843e827f 0x39c2f0849b097a))) (q (q (w 0x1a4c1ba81390afa 0x1c0c34c813f0f8a 0x65c4ec862d0c62 0x1d3c08181130e32) (w 0x48c09281b90f6a 0x29aa039c0c700e6 0x47a091c16d11fe 0x13f434c85e907ce)) (q (w 0x31c0bd80850c62 0x340c390412582ea 0x1fa4092807f0a4a 0x48a092c01d02ea) (w 0xabc34089e7089a 0x17dc097801d024a 0x1fa472084fc8247 0x23fc65e83a4824b)))) (q (q (q (w 0x279c3358d9c8273 0x1ad43d681250272 0x18c440a86d30d32 0x17c69d808d0c5a) (w 0x223a091c80d0246 0x142c284848107e6 0x326c5bb840d047e 0xf9c24a846f05b6)) (q (w 0x6ea092c43f087a 0x8140928349089a 0x90448b82c10612 0x194c34c86b50f5a) (w 0x205444386d30e06 0x34ec046862d0c62 0x31c09188a500be 0x48e63e880d00e6))) (q (q (w 0x106c378826d1031 0x2732092c0c70802 0x1954305869b01ba 0x3760ba808d122e) (w 0x1dc09383811089 0x14dc0da83350e8e 0x7423985c30b8e 0x37402f856d114a)) (q (w 0x203424b849b07ce 0x3b418680e7018e 0xa409280730246 0x1f2c2618a9681bb) (w 0x1f3401481250faa 0x17a06ec0dd00e6 0x11342c6412382d2 0x1eec0ba80a10f7a))))) (q (q (q (q (w 0x1cd2050c0c70f6a 0x4943e283810556 0x13a43dd80290d06 0x31c3de80c70efe) (w 0x1cc06e80a101ce 0x1b6c70440a18b7a 0x11941f387bb06ce 0x37606384970936)) (q (w 0x48c0638a590bc5 0x29ac262874f05da 0x207c3188699089a 0x1ed463e80dd01ce) (w 0x2843de87bb09d2 0x29e2050c073018e 0xf9c1f58cbf0ba6 0x11b405140dd8b9e))) (q (q (w 0x1cfa051c4970936 0x7e424e83e701de 0x23403980e701da 0x28412e88a500be) (w 0x17943fe41238b7a 0x63428c82fd0f9a 0x18b436981f901a6 0x1cc046812302f6)) (q (w 0x974452805f018e 0x1c62091c5bd0142 0x2fbc36e82af00ea 0x1f142a4853708ce) (w 0x15b445287771492 0x189c3e24125818e 0x43425c85cf1492 0x20dc36e84bd02f2)))) (q (q (q (w 0x21434e88cd0a12 0x49402f8d3904c2 0xf9c23a8781082a 0x28c24d849707be) (w 0x1134063817514ce 0x1ef405080e7024b 0x49e09180c700e6 0x4e608984d114d5)) (q (w 0x4d420c842902e1 0x139418a87810196 0x4e43a7840705da 0xb7c09787c50dfa) (w 0x5d42b688a50eee 0x31c63e844d0f6a 0xc7423a8048825f 0xf9c1f9841f092a))) (q (q (w 0x1a642408261087a 0x21431885090a16 0x4bc02f8d391a76 0x1efc0508175024a) (w 0x31c03987bd089a 0x48c0a581270246 0x1fe2024c0c70142 0x80c2a4807387ce)) (q (w 0x1c6c13d8b290bd2 0x14c02440a19622 0x10bc06d84408093 0x33843ea40db8bfa) (w 0x1de2091c7cb0e36 0x4963b7871319c2 0x1b12093c2910ad5 0x6dc5e0412f8cfe)))))) (q (q (q (q (q (w 0x17e406d84010a5e 0x4d62de80db87c6 0x53c3898e411a01 0x11343bc83570e92) (w 0x4e612e80490ed2 0x34c0fc846b015d 0x974063830b05ca 0x2be09a85bd0272)) (q (w 0xd9438981270785 0x187c3bc8111029e 0x49e024876f0c8e 0x3060608a671119) (w 0x4e63e581570e35 0x4e47208a810025 0x17c02283428273 0x31f40c180c10272))) (q (q (w 0x1e65bc807919fa 0x23ec381892309dd 0x1ad435c86b71106 0x1e45b6844d08c6) (w 0x1e609a80af024e 0x1c8c20181870749 0x743fe805f033e 0x12409a80790ee2)) (q (w 0x2de40c1878080f3 0x21cc26e8892815f 0x211c1d6865501c2 0xf0c02f829b0232) (w 0x19141cd88a10e32 0x113467c8c7d0502 0x1e406387bd0f6a 0x33f454080ae8183)))) (q (q (q (w 0x1d9c3de81fb18fa 0x1e406087c50092 0x390438c4079818e 0x17f4043842e815f) (w 0xee42978808810f 0x31c24780870183 0x250409241198b7a 0x390402f88130c8e)) (q (w 0x71c41787130ef2 0x1de42ae87ff0e92 0x17a092c0490ed2 0x1d7c38880451c82) (w 0xdfc1ea41278ea2 0x249449782a3053e 0x23ec3818a311266 0x115c28486b90d6e))) (q (q (w 0x1f5438d855d09a2 0x3e209ac7cf0f06 0x42c3fa825d0286 0x1fa41ab888d04ae) (w 0x114540886900be 0x7040de8127026a 0x16f408c8079024a 0x4646c487fc81f3)) (q (w 0x740e0805f1016 0x12407c87710f9a 0x82402f401d80f2 0x42e108805e81f3) (w 0x17a092c21500bd 0x9cc04f409b8136 0x4d6143805e813f 0x17a09cc2730499))))) (q (q (q (q (w 0x84c02f413f8496 0x26604c805e829f 0x17a04bc09700bd 0x24402f41578506) (w 0x57e156805e8123 0x17a0b2c2730571 0x9cc15b416984fe 0x5de13986f882e7)) (q (w 0x17a0c1c2731435 0x9cc20941878baa 0x6665f7805e832f 0x17a0cfc84f00bd) (w 0x227c02f41a397d2 0x6de1398bda8363 0x17a0dcc2731c35 0x9cc37b41bb948a))) (q (q (w 0x73613987de838f 0x235a0eec8ed00bd 0x19dc02f41e984e6 0x7c6139866c83d7) (w 0x17a0a3c273028d 0x199402f41f38eee 0x826139881c840b 0x962106c8ef00bd)) (q (w 0x2eb402f421184e6 0x8561a6805e8427 0x17a022c04500bd 0x1a7c02f42198682) (w 0x88e1398246843b 0xf5a113c273076d 0xfc02f422984e6 0x8ae2bb805e807f)))) (q (q (q (w 0x17a002c00500bd 0x9cc09542378672 0x8c6118805e8257 0x202a00bc01700bd) (w 0x6d402f423984e6 0x8fe1398a20836b 0x17a121c39d00bd 0x2d402f419b8336)) (q (w 0x91e621805e816b 0x17a0fac1f500bd 0x81c02f424b8996 0x76029801c80bf) (w 0x29c231815d068d 0x221c30c887302b2 0xa6c42386510caa 0x1d3c0f98ca50102))) (q (q (w 0x1c6422787b5037a 0x1d9c01880790382 0x31c00e87bd0092 0x29c0fd87c4814f) (w 0x1d9c0188079037a 0x31c00e87bd0092 0x5664da8bc4814f 0x29c3dd811d098a)) (q (w 0x7043a78719089e 0x1d9c3de8079037a 0x31c00e87b50062 0x16f411b401d8092) (w 0x39042de82cc80f3 0x161a053c1030e26 0x1c4c720805f0362 0x2f0c4f287490eb6))))))) (q (q (q (q (q (q (w 0x1de42ae80a70ede 0x1dbc5e189e480bf 0x390468085bd04ba 0x17c0e58c270e92) (w 0x1243b487790aba 0x17e00e81190a06 0x74053c5bd0171 0x17e00e805f02d6)) (q (w 0xa0208bc57b022d 0x31f40638cf904d2 0x47608b87ba8233 0x4643e283dd0e0a) (w 0x1a43a78e590a2a 0xb3208cc0c7038a 0x2be0638103015e 0x15740578c0f0f75))) (q (q (w 0x71408c80db0f8a 0x1ed403487670e9e 0x31c024801d00be 0x12602a871c803b) (w 0x1bca02fc1bf08f9 0x1c43b440af8262 0x36e00e87c70f9a 0x1f32039c20300e5)) (q (w 0x46600e87c70192 0xb5a0aec3db06c1 0xdec0a8416b83b6 0xbc433441b18aba) (w 0xf8c17f85fd010e 0x16f403240878b7a 0x4c609884a6837b 0x12f426887cb0ea2)))) (q (q (q (w 0x10ca0e5c111084a 0x163c19386e90cfa 0x15438d8737054a 0x4643b481cb08fa) (w 0x743e385bd0f9a 0x37c403c87d50aba 0x5b46e586ee8397 0x1f5400e816308fa)) (q (w 0x372c5da41638f96 0x70c0df871b024e 0xa428881630ed2 0x1e43ea81cb0172) (w 0x49e00e87c70b7a 0x156c43984dd0a0d 0x58e66487630cf6 0x1a8425e855b1a81))) (q (q (w 0x58e0b183650de2 0x49c00e87c70b7a 0x4c43e541cb8f9a 0x350423e84bd0986) (w 0x157408c87690ec6 0x16f43e681cb0faa 0x466093801d0f8e 0x17c37d4131837a)) (q (w 0x143c32784430ed2 0x157405c80290a22 0xa6408c81310faa 0x743e385bd024e) (w 0x20422880de80bf 0x17a06fc4ab0b1e 0x74064405f80a6 0x16f406080868233))))) (q (q (q (q (w 0x1dac0b18770810f 0x49e0c680288183 0x6f62de8131886e 0x22617f808901a5) (w 0x1f640f684c302b1 0x1143b5844d0112 0x6f43f1805f0b7a 0x566029801d0fb6)) (q (w 0x2cd404484ad0fb1 0x1f6c0ac8175089a 0x16f402f81bd0fc6 0x12429c4089803a) (w 0x2243b5844d1c82 0x1f6c0de87e300be 0x1260298159003a 0x22600e80c90ef1))) (q (q (w 0x34a08cc1190091 0x44403580d381d6 0x2241b681190aba 0x11402481bd0b7a) (w 0x92044c2ff00be 0x1ff4022877101a6 0xbfc00e808916e6 0x1240de805f0b7a)) (q (w 0x1bac1078cce804b 0x157c41383f90902 0x26cc0c98c0908c6 0x189435f86e91a32) (w 0x17c3ce88031bca 0x940248299037a 0x12402f8299060e 0x6a43fe4089804a)))) (q (q (q (w 0x6f402f80250112 0x1c72012c0530092 0x247c2d7840f1402 0x1dac05c87d903da) (w 0x16f400e8087008a 0x27f2024c02500be 0x21e3bc87290eca 0x21a044caad0e25)) (q (w 0x1c82043c7791bae 0x205416884611086 0x9c193847f0ce6 0x1e42de80250172) (w 0x21c044804900be 0x110c02280790092 0x17c05c80290a1e 0x2eaa024c5bd004a))) (q (q (w 0x10e424884970196 0x143c024865d08ee 0xbfc02280b90052 0x116012805f0b7a) (w 0x1f640f68b35099d 0x11fa024c01d0ed6 0x95440a81c90ce6 0x19400e82d11a76)) (q (w 0x12419380290a22 0x1142de805f0172 0x1de2013c025004e 0x19402480270352) (w 0x9402f85bd0172 0x37c3944027808a 0x2334413830700f3 0xec433c88fb0ce6)))))) (q (q (q (q (q (w 0x6fc627847d123e 0x2e401485110386 0x74022802700ca 0x14c012805f0b7a) (w 0x9e2dd8720804b 0x116a022c3df02b9 0x9400e871908ae 0x22600e893a80bf)) (q (w 0x9da065c2e90361 0x1e52069c1e703ca 0x1c43de40eb8b02 0x9400e87b70ece) (w 0x1d9c06487bc80e3 0x326012801d0f6e 0x1ce13d8073087d 0x8fa08cc1f905f9))) (q (q (w 0x15c01141598a9a 0xbec25c88550862 0x1e24058841503a6 0x2cd417e84750112) (w 0x1141f285d30fb6 0x8e00e876b0b9e 0x11d4011821701fd 0x26c459a85cf05fa)) (q (w 0x1c43ed802f02b2 0x8e16f801d0ed6 0x740f683130fb1 0x169c1b883728163) (w 0x3fe0ce860702f6 0x5761e88085051d 0x572010c0211395 0x3ac39c804301fe)))) (q (q (q (w 0xa4c01088bb14aa 0x1f8c2ae883d052a 0xbc59a80b10046 0x1f743b587db089a) (w 0x36c038801d0f0e 0x125c57681a28043 0x26b42ad8bae8047 0x3364207861f0b82)) (q (w 0x3842e783e71692 0xac437e810f0a92 0x37c40a782431a02 0x840568771016a) (w 0x10e16f8071003a 0x37c412581050045 0x53c0cc8023829e 0xdb437d82911be2))) (q (q (w 0xb7c02187790aba 0x2b43b8844d01b6 0x10e038801d0042 0x192429f832b0035) (w 0x127c25083d10006 0x336200dc299004a 0x205c09d83210b6e 0x174c2fa841d0036)) (q (w 0x2d6101844d0b9e 0x157c2a1801b034d 0x1dbc5ba892b07ce 0x1cb468d8203016a) (w 0x56441388cd0e1a 0xa6435287790326 0x1dc422680430482 0x8405687610ee6))))) (q (q (q (q (w 0x7416f807101b6 0x74056802e8037 0x6c11b40218192 0x1094166876e8087) (w 0x37c4021877906da 0x743b587690036 0x462010c0210ee2 0x113459a80b104ba)) (q (w 0x32400e80ad0fb6 0x1de2021c0210036 0x1dac3b886a50182 0x6c01080430ed2) (w 0xbc3db401b803a 0x4ba010c025003a 0xe540c98047119a 0x1cd405f82a50942))) (q (q (w 0x103c3a780550e32 0x1dfc3da801d04ae 0x7ea021c0250f7e 0x943e2805f00aa) (w 0xa9433040478036 0x1d3c02a8719017e 0x11c07082570086 0x1ed400e8d010376)) (q (w 0x6c010844d05be 0x41424b4021804a 0x6c07e8df1029e 0x16ca010c2df0042) (w 0x8ac021c0fd029e 0x8401287bd00bf 0x161451a40218036 0x1eec0708c97097a)))) (q (q (q (w 0x1d3c12b836b10f2 0x11c255871900aa 0x64c4138663194a 0xa6400d877f0f6a) (w 0x743db8021089a 0x11d410d4071804a 0x174c42886370972 0x21ea056c9810b9e)) (q (w 0x1d4c0d28c4f1a7a 0x2b43ec8257081e 0x7422687c70112 0x1c72056c0fd0c3a) (w 0x1f8c29c8e41034a 0x1f1c226859d015a 0x1c400d8021003a 0x11d402d83a6815b))) (q (q (w 0x173c2e986370972 0x108c2ed82ca80b7 0x15cc12981550902 0x75c464850b0a12) (w 0x2e2c10187e91b0a 0x624252801d0b66 0xf437486bf051a 0x3844428805b00ee)) (q (w 0x6c2ce80fd0c3a 0x1c40568299004a 0x292c46440b18042 0x4ac5c1847d0bee) (w 0x34642a480b1001a 0xf4374805b05be 0x74708885100ee 0x18742ce8299004a)))))))) (q (q (q (q (q (q (q (w 0x6c07e8021015a 0x233470440b180e2 0xc6c190883f0ce6 0x114c2fc81ff01c2) (w 0x126c1f385370a7a 0x87a05ac0fd0b66 0x1dc3d240c981fa 0x2d422680c910a2)) (q (w 0x1df205ac29901fa 0x21cc23140c9807a 0x23fc23e8cc90cf6 0x1dc06440db803a) (w 0x1fa409683e710a2 0x4ac0ca83a70936 0x167405880b501b6 0x9407e80ad0532))) (q (q (w 0x1c600d80710042 0xdb446482030745 0x214403b805b0ffa 0x743ed87cd1236) (w 0x16e01287bd01fa 0x1fa439180810191 0x90449040ad8532 0x1d6417c836b0163)) (q (w 0x126c1f380ac816b 0x187402d80b5032a 0x1ef43e680fd0b3a 0x1f6c14c801b004a) (w 0x860108071003a 0x16e0108237008d 0x7d404d80991179 0x16c038c0fd0462)))) (q (q (q (w 0xeb202dc01b0042 0x18c0d28c4f1a7a 0x1edc226833b0fb2 0x18e012801d0f8e) (w 0x16c0318163008d 0x9a023c01b0042 0x1ba43d68123154e 0x20401e869d0d7e)) (q (w 0x58c06d81950afe 0x11c07e833b089a 0x6c00e80630532 0x6a013c02100b6) (w 0x9401387bd00e2 0xbe41aa40478042 0x90411181950eb2 0xc6202dc2990676))) (q (q (w 0xc8410186631c4a 0x332406188310ce6 0x11a031c2410532 0x1ef43e687db00b6) (w 0x7400d8021004e 0x1fc5a6401b804a 0x1da43e5871b054a 0x9e71e806c8043)) (q (w 0x1d4a023c8af08b5 0x1f1c3b58b351aee 0x2440da405b803a 0x43c66c819b0046) (w 0x16bc23e83b905be 0xbc0a78df1003a 0x37c38d40238036 0x18c0ec883080db))))) (q (q (q (q (w 0x12a031c2410532 0xdac388875708a2 0x12e14c802500c6 0x6fc71189ed036d) (w 0xcec07e804b0256 0x1164287404b8036 0x18e30e80a30e0a 0x40428784590831)) (q (w 0x101203fc0630e0a 0x144432e8d650b6a 0x45c3e285c90a1e 0x77437e807f0f76) (w 0x37c400e82df0376 0x6c034874f0f6a 0x940a5407f804a 0x1f14100832e8133))) (q (q (w 0x1d3c31e80650d0e 0x1fc04c87bb00d2 0xdac08984af0e32 0x1ed403487670e9e) (w 0x6c012801d0f6e 0x1e1427c86c280ff 0x16bc01180910426 0x1c4a011c02f0036)) (q (w 0x91c14888e70696 0x125c07380f70046 0xac4082854907ce 0x6d403b82df097e) (w 0x92c0878cd90642 0x1fc017814f1be2 0x10e423b84908047 0x122428780e30cba)))) (q (q (q (w 0xb342d780290b5a 0x24600d807f0046 0xbc07882450e41 0x264569876e8133) (w 0x19cc40a88cd0e1a 0x804010836d0116 0x18f44578687010e 0xb3401780250052)) (q (w 0x24403f8023046e 0x7bc2ad83108043 0x133c480858506ca 0x1b4c0448349068e) (w 0x1d4c3168113110e 0x1f1c3b58b3500b6 0x8e2d78503003a 0x19cc40a8d3b0b71))) (q (q (w 0x112423e8cc90df6 0x110c32e845908da 0x18c38280e70a1e 0xa6400d85af003a) (w 0x5b4267405b8042 0x18e3b48d8d0f96 0x133a03fc2990161 0xdac3a48757011a)) (q (w 0x16c03182e300fe 0x16bc01182df02b2 0x2362011c01b0042 0x1b2433f83cf07d2) (w 0x2ca401d80390a96 0x185436e80a9006e 0x1dac38e845100ea 0xde00e87c70f0e)))))) (q (q (q (q (q (w 0x1ba407888410141 0x1c6c00a84510d3a 0x313c3c187cf0ed2 0x144201ccb27003a) (w 0x15d201dc51500fa 0x19cc36e883f128a 0x33c457842700b7 0xdc01c803b039e)) (q (w 0x640118c4f164e 0x8e00d8021003a 0x1c340b5801f1229 0xa64221805b104e) (w 0x1a1c024850f0402 0x2e431e86830052 0x8c00d8021004a 0x1c1410c8046803f))) (q (q (w 0x10c3c086fd0286 0x7406a85cf05be 0x34046f88a81004a 0x1ed2010c01f0036) (w 0x54c00b874f023a 0x16bc24180fd01ea 0x8e012819f0432 0x23ec0dd81b3017d)) (q (w 0xa94580867905be 0x1edc3da87190e9e 0x6fc02f8025003a 0x7c01080230076) (w 0x1c1428840218036 0x1ca011c1c30756 0x209c46688fb0366 0x20458086730cf2)))) (q (q (q (w 0x1ed438c874f08a2 0xde012801d0f6e 0x11b443f85371491 0x125c24d80a30b66) (w 0x6fc01b80fd170a 0x3540118c4f0076 0x7c00d8a81003a 0xa6473240398042)) (q (w 0x17cc07e85490f6e 0x145428887270886 0x9400e81c30906 0x10e010801b003e) (w 0x3406c809f10a1 0xdc07e849707c2 0x10c627803b037e 0x7454080210072))) (q (q (w 0x1d3a010c01f0036 0x11f473387bb0242 0x3440a9805d002e 0x25c12e83e3021a) (w 0x74680819f0432 0xa6403d4017804a 0x14542c484770886 0x70c00e8065077e)) (q (w 0x7c01185af002e 0x6a00bc01b0042 0x1f8a01bc0210172 0x743e3871d1c82) (w 0x1a401387c48073 0x9400e87b70f6a 0x9e68083e300e2 0x1c643a78ca513ad))))) (q (q (q (q (w 0x743db87b500d2 0x267403c4025804a 0x19e438188fb00da 0xc842d1883f0cea) (w 0x31b441388cd0b86 0x12f4286805b0a9a 0x6fc28a85110886 0x19401c801d189e)) (q (w 0x7c0108037004e 0x1b2021c0170036 0x209c46688fb0096 0x11f466486730cf2) (w 0x7403280390086 0x8401b8027004a 0x14c00f801b002e 0x5a00dc33f002f))) (q (q (w 0xb3c00b401d945a 0x861c18016803f 0x5a012c38d002d 0x51400b40278716) (w 0xe60a08016806f 0x5a021c137002d 0x4f400b404786b2 0x12e1c380168093)) (q (w 0x5a02dc133002d 0xd7c00b405d86ba 0x18e2e8801680bf 0x5a036c393002d) (w 0xd6c00b407186c6 0x1f62eb801680f7 0x5a03fc285002d 0xb5400b408786a2)))) (q (q (q (w 0x2460c880168113 0x5a04bc13f002d 0xe1400b40998712 0x2861a780168137) (w 0x5a054c249002d 0xe3c00b40ad8722 0x6e00d88808163 0x5a05ac8bf002d)) (q (w 0x5dc00b40c38a36 0x33e56580168193 0x5a068c5cd002d 0x11e400b40d59406) (w 0x3860c3801681b7 0x5a071c197002d 0x2d5c00b40eb963a 0x3fe5cd801681e3))) (q (q (w 0x5a080cb47002d 0x2c1400b41058f46 0x45e35880168227 0x5a08ecc5f002d) (w 0x321400b41218cce 0x4ae2f680168247 0x5a096c4d3002d 0x256c00b412f9ad6)) (q (w 0x4de37a80168267 0x5a09dc6ed002d 0x22cc00b413d8372 0x5064268016827f) (w 0x5a0a1c775002d 0x33ac00b4145844a 0x5560e3801682a7 0x5a0aec1cd002d))))))) (q (q (q (q (q (q (w 0x27d400b416b98b6 0x5d6402801682db 0x5a0bbc52d002d 0x315c00b418787e2) (w 0x25604a80168323 0x5a0c9c1e9002d 0x7ac00b419589ee 0x4260848016832f)) (q (w 0x5a0ccc1f1002d 0x20d400b4147828e 0x67610280168337 0x5a0cfc7d1002d) (w 0x6bc00b406780ce 0xd601a80168347 0x5a0d2c271002d 0x1ebc00b41a79066))) (q (q (w 0x6be10480168353 0x5a019c033002d 0xfb400b41b1841a 0x6e610880168367) (w 0x5a0dec2d3002d 0x1d0c00b41bf846a 0xb60168016838f 0x5a0e4c21d002d)) (q (w 0x2afc00b41cb83be 0x74e1138016839b 0x5a01fc03f002d 0x1400b41d98b62) (w 0x76e6f48016800b 0x5a005c00b002d 0x3a400b40838106 0x5260a4801681d3)))) (q (q (q (w 0x67a00bc1ab002d 0x7da07cc33701f2 0x1b8a0d5c04300b6 0x3e40488157021e) (w 0x1f45c1803e821f 0x77e1f0849682af 0x1b9a0f2c09b0201 0x2c415e41e781ce)) (q (w 0x179c08b4197832e 0x42c0ed415f82be 0x42e0af81b1026a 0x25c5738537017d) (w 0x37c42fc80870c82 0x24416f81bb0dc6 0x1f141de87bc817f 0x1bc02084bd0b7a))) (q (q (w 0x1b8c00f81230b5e 0x10604882df0376 0x1be3dd8d530e9d 0x57e2de8bb90f8a) (w 0x2ee423880ef0f79 0x16bc02083e50b7a 0xf9c03b809d02be 0x29842a38d2f0a92)) (q (w 0x1f404380bf0a82 0x48c04b8df10bf2 0x6ec371803f003e 0x23a2020c09105be) (w 0x1f143dd87bd0986 0xaf2043c2910b7a 0x2762d7850d11e2 0x45405fc5790a09))))) (q (q (q (q (w 0x1eec3a7832f098e 0x3be2de8bb90f8a 0x15240ab8087013a 0x1040b4854114c2) (w 0x37c401f801f0246 0xb7c0dd86e3012e 0x18c680401f8122 0x10616f81dc807f)) (q (w 0x7e0208053003d 0x7e00f80471a01 0x1c407086591209 0x10600f807d039a) (w 0x11e08080b11939 0x1ec07f8659092d 0x85402380110162 0x4b2008c01f05be))) (q (q (w 0x1d3c22e8d5300ee 0x2ee464e87c50f76 0xb7c10a80478b7a 0x7c01f8df10022) (w 0xbbc2e340118082 0x44013807b05ea 0xfc02080ef003e 0x9e03e8d008023)) (q (w 0x1d2a020c5bd0f01 0x1acc0ad840f16be 0x16c021801b03c2 0x854023810d1be2) (w 0x9c01f8df105be 0xcba00dc01f0022 0x1eec3a784c7017e 0x6ac2de8bb90f8a)))) (q (q (q (w 0x4408680270036 0xb7c58d4011807e 0x6e6f88125100e 0x7c00d80530021) (w 0x77c0ea4011833a 0x42c050826701ca 0x31c0e4831f037e 0xb7c25f81910bf2)) (q (w 0x6d40878175026a 0x37c40a7819f0662 0x584435401b8022 0x2c40cb812f0b5e) (w 0x39c033807b06ca 0x1dc01780c70036 0x43c07c81350522 0x53c0cf8331036a))) (q (q (w 0x1fa200dc0111be2 0x42c0e78a3d0076 0x200447380e7063e 0x5f41d9867911f6) (w 0xb7c25f85490036 0xbc063803f02ea 0x4d414880770642 0x67c19881b5021e)) (q (w 0x6e0088df1029e 0x1dc02689ed0d65 0x282c2d781a0803f 0xbc063805b003e) (w 0x43c09a82910642 0x6d400d8057021a 0x53c0cf83311be2 0x6440a6401f8022)))))) (q (q (q (q (q (w 0x5f40268c690392 0x6c0868057003e 0x1dc190802f018e 0x6d408781350522) (w 0x440a7819f0662 0x184a002c0051be2 0x360a008cdad13ce 0x7f403181d305ea)) (q (w 0x7e01086408037 0x2943b88c270165 0x3745578cbe8043 0x9e002849b07ce) (w 0xd9c3c0813f0be9 0x119406c84b1021a 0x18c5338497004e 0x1a7400282df02b2))) (q (q (w 0x17242f840278d5e 0x2ac0a887bd0ab6 0x205411e836505d2 0x5ec09488e710d6) (w 0x54374802701ce 0x1efc3bf80630532 0x5600282df02b2 0x13cc3dd8d4f0e9d)) (q (w 0x3541f284bd09c6 0xa040c3826316ca 0x7404c801b18fa 0x140ac80150f6e) (w 0x16f43b382df00c6 0x5600285bd1a72 0x152441388cd00e5 0xa6441f853f0ce6)))) (q (q (q (w 0x2ccc01087128037 0x143b78bc31076 0x12f40b5874e804f 0x2ccc23184d10812) (w 0x4fa017c6bf0d3a 0x2143c08509097a 0x39c23a8a670146 0xbf401788371a76)) (q (w 0xbe03e8005089a 0xee14c837d0df5 0x1c6414d807518f1 0x110c01d87b70206) (w 0x1d3c0ac87050a1e 0x1401787bd00d2 0x1932017c55d05be 0x1ef4226803f810a))) (q (q (w 0x1eec6a9874f00d2 0x1469c87c5005e 0x5600a85bd0ece 0x3dc082824f0275) (w 0x80c5938228805f 0x31c002819f0b5e 0x11e52a87888087 0x2ddc3ec81af0292)) (q (w 0x11a026c0c70d3a 0x5e40868193026e 0x26c4063804d106e 0x31c59a87db089a) (w 0xc8428e819e808f 0x422026c44d0036 0x174c3ca87310aca 0x19a46558149008a))))) (q (q (q (q (w 0x17ba02bc0630256 0x12542958487090a 0x326c65f83e700c6 0x1a74026812b00ae) (w 0x7416f81591362 0x140468299005e 0x20dc6fa803c809b 0xa64046804d007b)) (q (w 0x371c0b6404d800a 0x11a02bc0f70192 0x11e0028015009a 0x5ac04a80610f11) (w 0x12f470e87d90336 0x295404284630c9a 0x31c3f187db089a 0x250c32b404d811a))) (q (q (w 0x6c190819f0406 0x6e14c808d089a 0xa6446480cb10c5 0xc844f182f280b7) (w 0x8840cf85a50d9e 0x16c1018003199e 0x13b4719844b088e 0x2dcc3fe81e30dd2)) (q (w 0xa6400d87930fee 0x2344d882ff009a 0xe0238005002a 0xa64046826f063d) (w 0xd940128b510e56 0x18c0d981170332 0x6b4716401b818e 0x51c38287890a1e)))) (q (q (q (w 0x1d4c6a987d900fa 0x11e002808d0b5e 0x1c7436e845100e9 0x56452a80470bd6) (w 0x144d8801b0fc6 0xc16f8047818e 0x4fc027404d802a 0x13e03e87051c5a)) (q (w 0x110c08a860f0ebd 0x1d943fa843d099e 0x22340f1869d009e 0x16e002808d1006) (w 0x110c2a485f30a1d 0x1574038c7fb1c66 0x16c04681e30dd2 0xbc52a80050532))) (q (q (w 0x1ba414682df02b2 0x1414c808d007a 0xc4d8801b009a 0x2d22001c005002a) (w 0x156c6d18109015a 0x1ba423189b3097a 0x6e063876b0d7e 0x17424380670939)) (q (w 0x78405485c50292 0x2d2410b85350a7a 0xd941908669033e 0x6c33e808b107e) (w 0x14031801d00ae 0x544d880c70ed6 0x20fc11d82e08037 0x1d2433e889b012a))))))))) (q (q (q (q (q (q (q (w 0x1ba4035837706f6 0x1fec6a087630076 0x26c400d87790aba 0x1d8417f8771089a) (w 0x31c3b582990ee6 0x6e0028003002a 0x2d2400ec0250cd1 0x10a017c0630366)) (q (w 0x226c251883f0642 0x157403886e90cfa 0x1dac4d8802f0ef2 0x540028003018e) (w 0x33a001c0530036 0x131410540158b7a 0x1edc3a787bb0532 0x6e00285bd0f7a))) (q (q (w 0x174c09e813f07c9 0x18c0028147008a 0x1416f81590036 0x2416e80e28037) (w 0x74002801b000e 0x2a0400a400980c6 0x17d421a85f08037 0x13cc16e80cd02e2)) (q (w 0x6c00481a900da 0x7416f800502b2 0x2e12004c0630006 0x65402b802f94aa) (w 0x142fc80091362 0x1642004c0630006 0x1edc3a787c509a2 0x1402a85bd0f7a)))) (q (q (q (w 0x4e201dc0090006 0x5540d382dd03fa 0x63c07a8040807b 0x1060018005013e) (w 0x5642b580af0f75 0x16f43de87c50e32 0x18402c818b03ae 0x3416f8c4f034e)) (q (w 0x1c642b587ba8087 0x1f42de87bd0f8a 0x2400180410086 0x2a0401d8005189e) (w 0x26001801b0006 0xee03b80fd020d 0x3c0588ae50349 0x1fa437481d7023a))) (q (q (w 0x14401d8165189e 0x6dc5c2808f00b2 0xee4d88851005a 0x1dc19088630059) (w 0x414428831b0406 0x2a0401d817f01e6 0xb60048003000a 0xe4024802f0005)) (q (w 0x14c0018009005a 0xd9411d80ea8013 0x19f444d8cc904f2 0xc07d8b8c805b) (w 0x5cc00f86e2805f 0x16f408d403b98fa 0x10e06381c10316 0x3a01dc0a90075))))) (q (q (q (q (w 0x6240e581d90136 0x31c0fe81e4808b 0x5cc00f800e809b 0x10463e803b009a) (w 0xc00280c70086 0x2524022401f8012 0x27a01dc18b00b2 0x3d4089818f0382)) (q (w 0xc002801f001a 0x5200fc02f0012 0xc00f8009018e 0x560e08a228013) (w 0x260048a810005 0x188200fc09f031d 0x17c3db871906ca 0x1400e82dd0b7a))) (q (q (w 0x120c03181a70476 0x13a020c0090006 0x1403e803d02b2 0x123201ec00905be) (w 0x1f12021c5f317c2 0x1d3c3dd80458c52 0x1401e85bd0f6e 0x16f4034403d8082)) (q (w 0x7a01ec009007a 0x3408980f50386 0x24001803d001b 0x26c40ca401f800a) (w 0xf600680fd117a 0x10c1f085330321 0x2e2c07e84970936 0x7c006803d10a2)))) (q (q (q (w 0xbc00280030012 0x3d42de83a6801b 0x24b45e3802b12c2 0x27a00fc0090006) (w 0x24b401581c50076 0x240018005178e 0x14c006401f803e 0x15a45c2400d803e)) (q (w 0xe400481c30036 0x7e001800d0092 0xae001801b0019 0x240d9800b1709) (w 0xc00680490072 0x131c5da400b8056 0x5040788013111a 0x26940248039016a))) (q (q (w 0x3401b804907c2 0x7c00580090006 0x24063801a8013 0xd2001c003001a) (w 0x34ec0bc80e7021a 0x140468003000a 0xf9c2cd87d88013 0xc002826116ee)) (q (w 0x2cd43ed800b889a 0x1dac0b386310d32 0x282c00287390f6e 0xa640b18798801b) (w 0x4e002808d0006 0x4a00dc0030319 0x1eea009c00d1416 0x1ef40a5844d169a)))))) (q (q (q (q (q (w 0xc14c864f0f8a 0x345058005011a 0x30400240138026 0x383c4d9401f8006) (w 0x1de4015c0050aba 0xc9c3b88a0b003e 0x4c396800d0ece 0x4e0018064801b)) (q (w 0x8bc5bb402f801a 0x2e434c80290fb2 0x1edc59a81670c62 0x1201ac003000a) (w 0x1a4037403b8c9e 0x23401d87c50296 0xbc01a8003000a 0xbe029800d0032))) (q (q (w 0x110c2ae8e0f09d9 0x19401487790a1e 0xc9c00280030172 0x1dac02987670e5a) (w 0x2a006c00d005e 0x18c434c8005011a 0x282c00687db0012 0x10040d185c28017)) (q (w 0xc044872501a2 0xc841018120805f 0x1414c883f04f6 0x19cc00580358006) (w 0x23431888150ca6 0x282c00680050012 0x2c505801e8017 0x20543398034803f)))) (q (q (q (w 0x23400486310ca6 0xd940744035800a 0x157401587630642 0x20c3b88003000a) (w 0x7c005876b0006 0x2d42005c00d1416 0x6cc0dc80251362 0x1f6200fc003000a)) (q (w 0x11c05c85190e12 0x14c004862d0da6 0xc00f80830006 0x263b5800d0016) (w 0x51422183650df5 0x50c01486b30a1e 0x157414c85ad0172 0xc01a802f0106))) (q (q (w 0x34004800500a6 0xc09840098016 0x3ac1b281108017 0x129c0c28061097a) (w 0x14c03f803708f6 0x155c13a8932801b 0x1c3447d8b33003f 0x193435a86b9119a)) (q (w 0x157400687d9081e 0xc226800b0fc6 0x1f6c0048053000a 0x313c69e8a86801b) (w 0x103c4b0855d0886 0x3c43c487e30a1e 0x2a0403280290fb2 0xc43480050172))))) (q (q (q (q (w 0x572006c00d0012 0x2dc0c0808f0126 0x1aa4119822d0176 0x10b437d854f115e) (w 0x206c1b2848b086a 0xa42ad85ef04da 0x100400e801b0002 0xc14c805300fe)) (q (w 0x1ecc6a54001800a 0x25b41f284bd08ee 0x7e405e84a70d8e 0xc03f8005006e) (w 0x37c27e401b80a6 0x233447d887300aa 0x19e433d8b6d104e 0x14c41f8d4b0ce6))) (q (q (w 0x278c3b1401d889a 0x1efc3e286830aba 0x14193832b0efe 0x1cf2012c00300a6) (w 0x74012874709d6 0x402980050036 0x23fc01b84a68037 0x1540b78417097a)) (q (w 0x233447d80df0e46 0x2c4c3398679104e 0x6c39f87bd0ffa 0x40018053000a) (w 0x29c00dc009001a 0x1ba43fd87c4803b 0xa5c01684510026 0x1401187190102)))) (q (q (q (w 0x14c00d800d003a 0x24cc03c401d8012 0x19e441388cd11f6 0x2c4c22181c30ce6) (w 0xa428785110532 0x400180050032 0x74004800d0036 0x4c022400180a6)) (q (w 0xc4034874f0f76 0x74002800d0002 0xcc57340018036 0x554061804903c2) (w 0x1fc00281c701fa 0x400480030112 0xc09386f08003 0x7e45d540098132))) (q (q (w 0x400280c7028e 0xa542a5400d8006 0x11541e585730d9a 0x363c15d844d08ce) (w 0x205435a863111f6 0x4e2ae80ed1a76 0x36c025801100b9 0x354c28c823b0eb2)) (q (w 0x1fb4153897b0aae 0x1eb42ae80131936 0xc03f800b001a 0x1a6431686d3011a) (w 0x3b40028d3b0c62 0x96c0c140118002 0x356c0aa813306a6 0x1d9424a811f000e))))))) (q (q (q (q (w 0x5dc130843d07ce 0xa428788f10886 0x31c05c880d18fa 0xc03f80010bf2) (w 0x1a640088005011a 0x1469d863111f6 0x1cf2003c0ed0016 0x1fc042864d0232)) (q (w 0x1134002808d0006 0x2c0038747018a 0x23ec00f8026800f 0x1ad435c88cd0e1a) (w 0x343b78bc30c9a 0x2c3bc80050002 0x31cc0e8400d889a 0x84014876f164e))) (q (q (w 0x1dc400180050172 0x2c3bc85b9001a 0xfc3dd400d8002 0x46001844d0296) (w 0x1c64318829b13dd 0x1eec0f381031a76 0x1ef4034874f1aa6 0x34e43e2855d0022)) (q (w 0x2c063800d000e 0x1e0018001000a 0x2f40fc896d0f19 0x5a005c00300fe) (w 0xdc005400d8382 0x3c054804c8017 0x1463e8a8102ba 0x3e00181bd10d2)))) (q (q (q (w 0x119414d84a90e41 0xfbc3f4849d1266 0x168c069801501f6 0x23ec3818e75149e) (w 0x1ad435c86b71106 0x43401c804908c6 0x2c47f8005001e 0x24001807f02a6)) (q (w 0x1c8c0408b4c801f 0x1fb400687e90472 0x24005800f0ffa 0x160008007000a) (w 0x4001800b01ad 0x298007000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h53 h56 h59 h76 h95 h97 h107 h108 h111 h115 h117 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z3321⟩,⟨(R u39 Z310 39),Z1161,(R u34 Z2128 34),Z3632⟩,⟨(R Z559 u76 76),(R u59 Z1345 59),Z2381,Z3873⟩,⟨Z752,Z1525,Z2922,Z3984⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z974 18),(R u34 Z1911 34),Z3424⟩,⟨(R Z350 u103 103),(R u56 Z1200 56),Z2241,Z3704⟩,⟨Z631,Z1394,(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z785,Z1546,(R Z2964 u123 123),Z4017⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u53 Z1038 53),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3496⟩,⟨(R u1 Z417 1),Z1236,Z2331,Z3767⟩,⟨Z658,Z1455,(R (R u115 Z2642 115) u123 123),(R Z3932 u76 76)⟩,⟨Z811,(R (R Z1655 u95 95) u128 128),(R u124 Z3112 124),Z4043⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1108 82),(R (R Z2061 u103 103) u120 120),Z3582⟩,⟨Z491,Z1288,Z2362,Z3828⟩,⟨Z695,(R Z1497 u95 95),(R u53 Z2762 53),Z3961⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R (R Z3200 u61 61) u64 64),Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z948,Z1852,Z3335⟩,⟨(R u39 Z318 39),Z1178,(R u98 Z2152 98),Z3639⟩,⟨Z586,(R u59 Z1356 59),(R (R Z2459 u47 47) u64 64),Z3878⟩,⟨(R (R Z773 u95 95) u111 111),Z1530,Z2943,Z3988⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z997 82),(R u98 Z1938 98),Z3458⟩,⟨Z378,Z1211,(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨Z639,Z1406,(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨Z789,Z1606,(R Z2989 u60 60),Z4024⟩⟩,⟨⟨(R u1 Z207 1),Z1057,(R u39 Z2016 39),Z3506⟩,⟨Z429,Z1259,Z2341,Z3793⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2647,Z3940⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),(R u124 (R (R Z3121 u108 108) u123 123) 124),Z4051⟩⟩,⟨⟨Z276,(R u82 Z1115 82),Z2083,Z3595⟩,⟨Z513,(R u18 Z1299 18),Z2367,Z3832⟩,⟨Z713,Z1502,(R (R Z2801 u117 117) u120 120),Z3965⟩,⟨(R u18 Z886 18),(R (R Z1770 u43 43) u51 51),Z3222,Z4097⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z960,(R u39 Z1867 39),Z3343⟩,⟨Z329,Z1182,(R Z2166 u108 108),Z3647⟩,⟨Z620,Z1369,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3896⟩,⟨Z777,Z1535,Z2948,Z3998⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1009 82),(R u98 Z1948 98),Z3464⟩,⟨Z399,Z1222,Z2309,Z3745⟩,⟨Z648,(R u124 Z1424 124),(R u115 Z2623 115),(R Z3921 u76 76)⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),Z2997,Z4031⟩⟩,⟨⟨(R u65 Z221 65),Z1076,(R u56 (R u39 Z2021 39) 56),Z3538⟩,⟨(R u65 Z443 65),Z1268,Z2345,Z3801⟩,⟨Z668,Z1482,(R u53 Z2710 53),Z3945⟩,⟨(R Z825 u76 76),(R u34 Z1715 34),(R u127 Z3154 127),Z4058⟩⟩,⟨⟨Z289,Z1126,(R u107 Z2094 107),Z3613⟩,⟨(R Z536 u43 43),(R u82 Z1319 82),Z2371,Z3852⟩,⟨Z722,Z1507,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3972⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R Z3227 u128 128),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z964,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3397⟩,⟨Z340,(R u56 Z1191 56),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3684⟩,⟨Z625,(R (R Z1389 u95 95) u123 123),Z2488,Z3901⟩,⟨Z781,Z1540,(R Z2959 u123 123),Z4011⟩⟩,⟨⟨Z158,Z1021,(R u39 Z1962 39),Z3489⟩,⟨Z403,(R Z1232 u120 120),(R Z2326 u111 111),Z3761⟩,⟨Z653,(R u124 Z1433 124),(R u115 Z2632 115),(R Z3925 u76 76)⟩,⟨Z797,Z1644,(R u124 Z3007 124),Z4036⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1089 18),Z2052,Z3553⟩,⟨(R u65 Z450 65),Z1280,Z2357,Z3809⟩,⟨Z680,Z1493,(R (R (R u53 Z2726 53) u55 55) u61 61),Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z3177,Z4069⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1153 u31 31) u55 55),Z2109,Z3617⟩,⟨Z555,(R u82 Z1328 82),Z2377,Z3857⟩,⟨(R (R Z748 u31 31) u47 47),Z1514,(R u59 Z2914 59),Z3980⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4151,(R u1 Z11 1),(R u1 Z11 1)⟩,Z917,(R u98 Z1837 98),Z3325⟩,⟨Z314,Z1167,(R u34 Z2137 34),Z3633⟩,⟨Z574,(R u59 Z1350 59),Z2435,Z3874⟩,⟨Z755,Z1527,(R u59 Z2926 59),Z3985⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z981 18),(R u34 Z1922 34),Z3434⟩,⟨(R Z351 u103 103),(R u56 Z1201 56),(R (R Z2247 u43 43) u60 60),Z3706⟩,⟨Z632,Z1395,(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z786,Z1547,Z2965,Z4018⟩⟩,⟨⟨Z194,Z1044,Z2011,Z3498⟩,⟨(R u1 Z423 1),Z1242,Z2332,Z3771⟩,⟨Z659,(R (R Z1469 u31 31) u61 61),(R (R u115 Z2644 115) u123 123),(R Z3933 u76 76)⟩,⟨Z812,(R (R Z1656 u95 95) u128 128),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z4047⟩⟩,⟨⟨Z244,(R u82 Z1109 82),(R (R Z2062 u103 103) u120 120),Z3589⟩,⟨(R (R Z506 u66 66) u76 76),(R u18 Z1293 18),Z2363,Z3829⟩,⟨Z700,(R Z1499 u95 95),(R u56 Z2767 56),Z3962⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R (R Z3201 u61 61) u64 64),Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u115 Z950 115),(R u39 Z1854 39),Z3337⟩,⟨(R u39 Z319 39),(R Z1179 u95 95),(R u98 Z2160 98),Z3641⟩,⟨Z588,(R u59 Z1357 59),(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨(R (R Z774 u95 95) u111 111),Z1532,Z2944,Z3989⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z998 82),(R u98 Z1942 98),Z3460⟩,⟨Z379,Z1213,(R (R Z2300 u47 47) u61 61),Z3738⟩,⟨Z645,Z1411,(R u98 (R u82 Z2586 82) 98),(R Z3918 u76 76)⟩,⟨Z790,Z1620,(R u124 Z2992 124),Z4025⟩⟩,⟨⟨(R u1 Z211 1),Z1063,(R u56 (R u39 Z2017 39) 56),Z3521⟩,⟨(R u65 Z434 65),Z1262,Z2342,Z3794⟩,⟨Z665,Z1478,(R (R Z2671 u51 51) u60 60),Z3942⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),Z4055⟩⟩,⟨⟨Z281,(R u82 Z1119 82),(R Z2088 u43 43),Z3596⟩,⟨Z517,(R u18 Z1303 18),Z2368,Z3847⟩,⟨Z718,Z1503,(R (R Z2802 u117 117) u120 120),Z3966⟩,⟨(R u18 Z887 18),(R u115 (R u107 Z1780 107) 115),(R Z3224 u128 128),Z4101⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u115 Z961 115),(R u53 (R u39 Z1868 39) 53),Z3359⟩,⟨Z331,(R u56 Z1186 56),(R u107 Z2211 107),Z3651⟩,⟨Z621,Z1370,(R (R Z2485 u111 111) u128 128),Z3897⟩,⟨Z778,Z1536,Z2955,Z3999⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1010 82),(R u98 Z1949 98),Z3465⟩,⟨Z400,Z1225,(R Z2323 u111 111),Z3756⟩,⟨Z650,Z1425,(R u115 Z2626 115),(R Z3922 u76 76)⟩,⟨Z794,(R (R Z1631 u31 31) u64 64),Z2998,Z4033⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1077 18),(R u56 Z2025 56),Z3540⟩,⟨(R u65 Z446 65),Z1273,Z2348,Z3803⟩,⟨Z669,Z1490,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3946⟩,⟨(R Z826 u76 76),(R u34 Z1716 34),(R u127 Z3162 127),Z4062⟩⟩,⟨⟨Z293,Z1129,(R u107 Z2102 107),Z3614⟩,⟨Z550,(R u82 Z1322 82),Z2374,Z3854⟩,⟨Z723,Z1509,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3973⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z3228,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z970,(R (R (R Z1904 u97 97) u103 103) u117 117),Z3399⟩,⟨Z343,(R u56 Z1192 56),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3686⟩,⟨Z627,(R (R Z1390 u95 95) u123 123),(R Z2512 u51 51),Z3902⟩,⟨Z782,Z1541,(R Z2960 u123 123),Z4012⟩⟩,⟨⟨Z159,Z1023,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3491⟩,⟨Z405,(R Z1233 u120 120),(R Z2328 u111 111),Z3762⟩,⟨Z654,(R u124 Z1438 124),(R u115 Z2633 115),(R Z3926 u76 76)⟩,⟨Z805,Z1649,Z3016,Z4040⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1094 18),Z2055,Z3560⟩,⟨(R u65 Z452 65),Z1282,Z2358,Z3823⟩,⟨Z687,(R Z1494 u95 95),Z2753,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z3197,Z4070⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1154 u31 31) u55 55),(R Z2115 u97 97),Z3618⟩,⟨(R u107 Z556 107),(R u82 Z1329 82),Z2378,Z3861⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,(R u59 Z2915 59),Z3981⟩,⟨(R u82 Z907 82),(R u34 Z1814 34),Z3317,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4152,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z922,(R u98 Z1838 98),Z3327⟩,⟨(R u39 Z315 39),(R Z1176 u95 95),(R u98 Z2148 98),Z3635⟩,⟨Z575,(R u59 Z1351 59),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z761,Z1528,(R u59 Z2927 59),Z3986⟩⟩,⟨⟨Z113,(R u18 Z983 18),(R u98 Z1932 98),Z3439⟩,⟨Z353,(R u56 Z1202 56),Z2276,Z3726⟩,⟨Z633,Z1399,(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨Z787,Z1551,Z2971,Z4019⟩⟩,⟨⟨(R u1 Z205 1),Z1051,(R u39 Z2013 39),Z3500⟩,⟨(R u1 Z424 1),Z1248,Z2333,Z3773⟩,⟨Z660,(R (R Z1470 u31 31) u61 61),(R (R u115 Z2645 115) u123 123),(R Z3937 u76 76)⟩,⟨Z813,(R (R Z1657 u95 95) u128 128),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4049⟩⟩,⟨⟨Z247,(R u82 Z1113 82),Z2064,Z3591⟩,⟨(R (R Z509 u66 66) u76 76),(R u18 Z1296 18),Z2364,Z3830⟩,⟨Z701,Z1500,Z2799,Z3963⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3209,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z951,(R u53 (R u39 Z1855 39) 53),Z3339⟩,⟨(R u39 Z320 39),(R Z1180 u95 95),(R u98 Z2161 98),Z3642⟩,⟨Z618,(R u59 Z1361 59),Z2476,Z3881⟩,⟨(R (R Z775 u95 95) u111 111),Z1533,Z2945,Z3991⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1007 82),(R u98 Z1943 98),Z3462⟩,⟨Z382,Z1214,(R (R Z2302 u47 47) u61 61),Z3739⟩,⟨Z646,(R Z1418 u60 60),(R u98 (R u82 Z2587 82) 98),(R Z3919 u76 76)⟩,⟨Z791,(R (R Z1628 u31 31) u64 64),(R u124 Z2994 124),Z4026⟩⟩,⟨⟨(R u1 Z212 1),(R Z1072 u117 117),(R u56 (R u39 Z2019 39) 56),Z3524⟩,⟨(R u65 Z440 65),Z1265,Z2343,Z3799⟩,⟨Z666,Z1479,(R u124 (R u115 Z2681 115) 124),Z3943⟩,⟨Z823,(R u34 (R u1 Z1669 1) 34),(R u127 Z3151 127),Z4056⟩⟩,⟨⟨Z282,(R u82 Z1120 82),(R u107 Z2091 107),Z3602⟩,⟨Z518,(R u18 Z1305 18),Z2369,Z3849⟩,⟨Z720,Z1504,(R u127 (R u115 Z2850 115) 127),Z3967⟩,⟨(R u18 Z890 18),(R u107 Z1781 107),(R Z3225 u128 128),Z4124⟩⟩⟩,⟨⟨⟨Z88,(R u115 Z962 115),Z1887,Z3392⟩,⟨Z332,(R u56 Z1189 56),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3680⟩,⟨Z622,Z1375,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3899⟩,⟨Z779,Z1538,Z2957,Z4000⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1011 82),(R u98 Z1950 98),Z3467⟩,⟨Z401,(R Z1230 u120 120),(R Z2324 u111 111),Z3758⟩,⟨Z651,(R u124 Z1427 124),(R u115 Z2627 115),(R Z3923 u76 76)⟩,⟨Z795,(R Z1632 u64 64),(R u124 Z3003 124),Z4034⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1081 18),(R u56 Z2028 56),Z3542⟩,⟨(R u65 Z447 65),Z1274,Z2354,Z3806⟩,⟨Z671,Z1491,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3947⟩,⟨(R Z828 u76 76),(R u34 Z1720 34),(R u127 Z3163 127),Z4064⟩⟩,⟨⟨(R Z296 u66 66),Z1132,(R u107 Z2103 107),Z3615⟩,⟨(R u107 Z551 107),(R u82 Z1323 82),Z2375,Z3855⟩,⟨Z724,Z1510,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3974⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),(R Z3229 u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z971 18),Z1905,Z3405⟩,⟨(R Z348 u103 103),(R u56 Z1197 56),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3688⟩,⟨Z628,(R (R Z1392 u95 95) u123 123),(R (R Z2539 u97 97) u117 117),Z3903⟩,⟨Z783,Z1542,(R Z2961 u123 123),Z4015⟩⟩,⟨⟨(R Z164 u2 2),(R u53 Z1027 53),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3493⟩,⟨Z406,(R Z1234 u120 120),Z2329,Z3763⟩,⟨Z656,(R Z1441 u76 76),(R u115 Z2639 115),(R Z3930 u76 76)⟩,⟨Z806,(R Z1653 u95 95),(R u63 (R u59 Z3031 59) 63),Z4041⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1103 82),(R (R Z2058 u103 103) u120 120),Z3561⟩,⟨Z462,Z1285,Z2359,Z3826⟩,⟨Z691,(R Z1495 u95 95),(R u56 (R u53 Z2755 53) 56),Z3958⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R (R Z3198 u61 61) u64 64),Z4071⟩⟩,⟨⟨Z308,(R (R Z1155 u31 31) u55 55),Z2117,Z3619⟩,⟨(R u107 Z557 107),(R u82 Z1332 82),Z2379,Z3866⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,(R u59 Z2916 59),Z3982⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),Z3318,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4166,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u51 51),(R u98 Z1841 98),Z3328⟩,⟨Z317,(R Z1177 u95 95),(R u98 Z2151 98),Z3637⟩,⟨Z585,Z1355,(R (R Z2458 u47 47) u64 64),Z3877⟩,⟨(R Z772 u111 111),Z1529,(R u59 Z2928 59),Z3987⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z985 18),(R u98 Z1936 98),Z3445⟩,⟨Z377,Z1210,(R (R Z2297 u47 47) u61 61),Z3733⟩,⟨Z634,Z1400,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨Z788,Z1552,Z2972,Z4020⟩⟩,⟨⟨(R u1 Z206 1),Z1052,(R u56 (R u39 Z2014 39) 56),Z3505⟩,⟨(R u1 Z426 1),Z1254,Z2339,Z3774⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),(R (R u115 Z2646 115) u123 123),(R Z3939 u76 76)⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),Z4050⟩⟩,⟨⟨Z275,(R u82 Z1114 82),Z2070,Z3594⟩,⟨Z512,(R u18 Z1297 18),Z2365,Z3831⟩,⟨Z707,Z1501,(R (R Z2800 u117 117) u120 120),Z3964⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z3220,Z4085⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u115 Z952 115),(R u53 (R u39 Z1866 39) 53),Z3341⟩,⟨Z328,(R Z1181 u95 95),(R u98 Z2163 98),Z3644⟩,⟨Z619,(R Z1362 u31 31),(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z3895 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),Z1534,Z2946,Z3997⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1008 82),(R u98 Z1944 98),Z3463⟩,⟨Z388,Z1216,Z2307,Z3741⟩,⟨Z647,Z1421,(R u115 Z2621 115),(R Z3920 u76 76)⟩,⟨Z792,(R (R Z1629 u31 31) u64 64),(R u124 Z2995 124),Z4027⟩⟩,⟨⟨(R u1 Z213 1),(R Z1074 u117 117),(R u39 Z2020 39),Z3536⟩,⟨(R u65 Z441 65),Z1267,Z2344,Z3800⟩,⟨Z667,Z1480,(R u124 (R u115 Z2682 115) 124),Z3944⟩,⟨(R Z824 u76 76),(R u34 Z1714 34),(R u127 Z3153 127),Z4057⟩⟩,⟨⟨Z288,(R u82 Z1121 82),(R u107 Z2093 107),Z3604⟩,⟨Z529,(R u82 Z1316 82),Z2370,Z3850⟩,⟨Z721,Z1506,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3971⟩,⟨(R u18 Z891 18),(R u115 (R u107 Z1792 107) 115),(R Z3226 u128 128),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u115 Z963 115),(R (R (R Z1899 u97 97) u103 103) u117 117),Z3395⟩,⟨Z334,Z1190,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3682⟩,⟨Z624,Z1381,(R (R Z2487 u108 108) u128 128),Z3900⟩,⟨Z780,Z1539,Z2958,Z4004⟩⟩,⟨⟨Z146,(R u82 Z1012 82),Z1955,Z3488⟩,⟨Z402,(R Z1231 u120 120),(R Z2325 u111 111),Z3759⟩,⟨Z652,(R u124 Z1429 124),(R u115 Z2630 115),(R Z3924 u76 76)⟩,⟨Z796,Z1643,(R u124 Z3004 124),Z4035⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1087 18),(R u56 Z2031 56),Z3543⟩,⟨(R u65 Z449 65),Z1277,Z2356,Z3808⟩,⟨Z679,Z1492,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3951⟩,⟨(R Z829 u76 76),(R u34 (R Z1729 u2 2) 34),(R u127 Z3166 127),Z4065⟩⟩,⟨⟨Z300,(R (R Z1151 u31 31) u55 55),(R u107 Z2106 107),Z3616⟩,⟨(R u107 Z554 107),(R u82 Z1325 82),Z2376,Z3856⟩,⟨(R (R Z747 u31 31) u47 47),Z1513,Z2912,Z3978⟩,⟨(R u82 Z903 82),(R u34 Z1811 34),(R u127 Z3254 127),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z972 18),(R u34 Z1910 34),Z3420⟩,⟨(R Z349 u103 103),(R u56 Z1198 56),Z2236,Z3703⟩,⟨Z630,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z784,Z1545,(R Z2962 u123 123),Z4016⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R u53 Z1032 53),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3495⟩,⟨(R u1 Z411 1),Z1235,Z2330,Z3764⟩,⟨Z657,Z1447,(R (R u115 Z2641 115) u123 123),(R Z3931 u76 76)⟩,⟨Z807,(R (R Z1654 u95 95) u128 128),(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u60 60),Z4042⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1107 82),(R (R Z2060 u103 103) u120 120),Z3572⟩,⟨(R Z484 u2 2),Z1286,Z2361,Z3827⟩,⟨Z694,(R Z1496 u95 95),(R u56 (R u53 Z2756 53) 56),Z3960⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R (R Z3199 u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u39 Z309 39),Z1156,(R u34 Z2119 34),Z3620⟩,⟨(R u107 Z558 107),Z1341,Z2380,Z3868⟩,⟨Z751,Z1519,Z2921,Z3983⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z3319,Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

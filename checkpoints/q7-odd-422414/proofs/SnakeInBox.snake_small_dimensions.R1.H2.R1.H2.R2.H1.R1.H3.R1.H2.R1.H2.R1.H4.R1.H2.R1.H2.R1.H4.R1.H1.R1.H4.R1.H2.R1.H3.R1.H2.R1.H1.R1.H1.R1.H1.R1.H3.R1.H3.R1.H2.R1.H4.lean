import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138553095848026) (lf 90119) (lf 90119)) (lf 102816619602099) (lf 16711885015) (lf 3277107)) (node (lf 3422740499) (lf 8389107765) (lf 1908965) (lf 3408241)) (node (lf 1319067) (lf 7047094345) (lf 1974385) (lf 1875992)) (node (lf 12416589993) (lf 16174948497) (lf 2072819) (lf 136351119769646))) (node (node (node (lf 1368199) (lf 136354877866086) (lf 1368199) (lf 1368199)) (lf 12148170901) (lf 14698569883) (lf 3227973)) (node (lf 116560313360530) (lf 4094107697) (lf 127558852591782) (lf 3449251)) (node (lf 811043) (lf 120410282221707) (lf 64329148555347) (lf 10469810204)) (node (lf 7315267629) (lf 133605092909203) (lf 16980549853) (lf 13825949774))) (node (node (lf 15944059559947) (lf 101717107859607) (lf 16980353229) (lf 3473751)) (node (lf 118209782145159) (lf 1745097) (lf 136904835915977) (lf 3506559)) (node (lf 1368103) (lf 14832738445) (lf 68727329415253) (lf 13825064995)) (node (lf 1360121175480811558) (lf 16443449557) (lf 3187075) (lf 15435874371))) (node (node (lf 1433735) (lf 8120639513) (lf 14765654176) (lf 3457383)) (node (lf 12550627475) (lf 118211393167559) (lf 68727060930667) (lf 9664544784)) (node (lf 127005338427527) (lf 62127843434513) (lf 2039929) (lf 16643981347)) (node (lf 7583703081) (lf 119311441748119) (lf 3195173) (lf 119861129461846)))) (node (node (node (node (lf 9518817198302440800262) (lf 1876074) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816619585683) (lf 1117012018962530504) (lf 3506487)) (node (lf 14161191059) (lf 11658900734476825231388) (lf 57731273482311) (lf 3539313)) (node (lf 1318945) (lf 15638012103) (lf 13577380161132188991536) (lf 16241279000)) (node (lf 58827026571307) (lf 63228026200147) (lf 1990843) (lf 113261912113206))) (node (node (node (lf 13356032135) (lf 16643981418) (lf 13356032135) (lf 13356032135)) (lf 16443187381) (lf 51133398294557) (lf 3211591)) (node (lf 47830433718291) (lf 11806492702015303909424) (lf 62129454243913) (lf 3219847)) (node (lf 1859747) (lf 1679437) (lf 1666395641519685682) (lf 131951865233436)) (node (lf 15906218155) (lf 1089990970819895442) (lf 1139544861982818492) (lf 1876154))) (node (node (lf 95118293082253) (lf 101167352037526) (lf 139103053652125) (lf 3391835)) (node (lf 48932092846089) (lf 1876181) (lf 132506789159081) (lf 9663963152)) (node (lf 56628540153895) (lf 1504253957957607498) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 11745452199) (lf 9003002018649834406036) (lf 3449251) (lf 16643981379))) (node (node (lf 1187857) (lf 136351858475188) (lf 63229100089443) (lf 3228009)) (node (lf 14698373275) (lf 127008023109831) (lf 68726792478765) (lf 138548129792016)) (node (lf 8486322021408760414342) (lf 14027448525) (lf 13872528070710125199448) (lf 100067235512366)) (node (lf 132503030849681) (lf 118761685926038) (lf 3162407) (lf 14362165334)))) (node (node (node (node (lf 1204363) (lf 16242221170) (lf 1204363) (lf 1204363)) (lf 8929061900174174208146) (lf 12765570287955625000986) (lf 3375425)) (node (lf 12013756563) (lf 139100905906333) (lf 1612345848116068390) (lf 3473779)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 132507057856689) (lf 10940022812)) (node (lf 102816082649227) (lf 102157552558725185994768402) (lf 68727329366109) (lf 15369420854))) (node (node (node (lf 92368641532038) (lf 138554572243056) (lf 92368641532038) (lf 92368641532038)) (lf 1499191) (lf 68725718556701) (lf 3457359)) (node (lf 47832446984211) (lf 11806492700915523780640) (lf 66528037642313) (lf 3441021)) (node (lf 1482915) (lf 14027432139) (lf 16309313747) (lf 11677319203)) (node (lf 12684992653) (lf 7852433491) (lf 210015311609918) (lf 16241868914))) (node (node (lf 1187979) (lf 3825655849) (lf 6376054863) (lf 3539291)) (node (lf 50029725442067) (lf 56630151028807) (lf 9150666052578913616040) (lf 12483428368)) (node (lf 56628540137479) (lf 14027448523) (lf 136905641320629) (lf 15435874339)) (node (lf 3288719401) (lf 52232775721031) (lf 3383707) (lf 13825253454))) (node (node (lf 14026940557) (lf 12685107371) (lf 1089997568963535010) (lf 3391851)) (node (lf 103914654638229) (lf 963883583378350214) (lf 110016824881924623227781164) (lf 11677319192)) (node (lf 7046766631) (lf 16174948559) (lf 136905641238745) (lf 117659421818926)) (node (lf 1080961229026328720) (lf 48934106603545) (lf 3244331) (lf 138552827412566)))) (node (node (node (node (lf 4764917767) (lf 16913309820) (lf 4764917767) (lf 4764917767)) (lf 4094107701) (lf 121510733439131) (lf 3522881)) (node (lf 15944596496403) (lf 516151) (lf 127558852821190) (lf 3252619)) (node (lf 10805813393) (lf 50033081278475) (lf 132506990543024) (lf 10469531676)) (node (lf 1417261) (lf 118211795902611) (lf 14020102025498824900668) (lf 133053121708086))) (node (node (lf 1155211) (lf 11437260579666835947542) (lf 16980353243) (lf 3277139)) (node (lf 118209782145171) (lf 811075) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1482925) (lf 14832771277) (lf 2007157) (lf 1523747)) (node (lf 26941189349415) (lf 14564368595) (lf 8658034801) (lf 14362001475))) (node (node (lf 1695889) (lf 3825639449) (lf 14564335777) (lf 3309923)) (node (lf 12550643867) (lf 56630151012359) (lf 1630362445917470762) (lf 119856431841296)) (node (lf 100616656707719) (lf 1712209) (lf 9298276040563618513108) (lf 16107044899)) (node (lf 62125695688721) (lf 12617969311018801217558) (lf 3424537) (lf 131955220676686))) (node (node (lf 97317584773261) (lf 12550758555) (lf 860261) (lf 3244397)) (node (lf 8117414157133615939724) (lf 1646665) (lf 1135039063399366860) (lf 13825064984)) (node (lf 7046766601) (lf 132505178579089) (lf 136905574121688) (lf 126455514972206)) (node (lf 63225610018867) (lf 66526426767385) (lf 3457327) (lf 14630600794))))) (node (node (node (node (node (lf 548871) (lf 15435874405) (lf 548871) (lf 548871)) (lf 100617462112403) (lf 136903762043081) (lf 3359031)) (node (lf 3422773267) (lf 4094009373) (lf 1941733) (lf 3441009)) (node (lf 1319063) (lf 7047159881) (lf 62129722695761) (lf 15435874328)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 2072795) (lf 138550143057966))) (node (node (node (lf 1630343) (lf 138553901154406) (lf 1630343) (lf 1630343)) (lf 16443154611) (lf 990912328639266970) (lf 3260741)) (node (lf 116560313417877) (lf 4094107681) (lf 127008761233574) (lf 3473785)) (node (lf 1368227) (lf 120410416439435) (lf 64329148424243) (lf 15369207836)) (node (lf 7315365933) (lf 1089990970954121427) (lf 16980484317) (lf 14362820694))) (node (node (lf 24740957921293) (lf 100617327796375) (lf 14832738461) (lf 3490135)) (node (lf 963870385950048390) (lf 1876169) (lf 136904835915945) (lf 3539327)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 68727329415221) (lf 13825761358)) (node (lf 97318524510375) (lf 14564368533) (lf 3285391) (lf 868419))) (node (node (lf 1695879) (lf 136901614297269) (lf 14497218720) (lf 3506535)) (node (lf 14698111123) (lf 127007486189767) (lf 62129722712141) (lf 131951059927056)) (node (lf 127005875298439) (lf 62127843418129) (lf 66528306077785) (lf 16644333688)) (node (lf 7583703057) (lf 119311441649815) (lf 3260709) (lf 14362124374)))) (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 133603213631667) (lf 1794139) (lf 3522871)) (node (lf 10403111059) (lf 103916399665309) (lf 57731273252903) (lf 3359091)) (node (lf 18143888220177) (lf 14564335817) (lf 13577380161132188794928) (lf 16643981336)) (node (lf 58827026554891) (lf 63228026216531) (lf 1794235) (lf 117659958689846))) (node (node (node (lf 13745036271623) (lf 16912449642) (lf 13745036271623) (lf 13745036271623)) (lf 12685058197) (lf 68725718605901) (lf 3359055)) (node (lf 30238247673863) (lf 11806492702015303909408) (lf 62129454243881) (lf 3375485)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 12685025453) (lf 1089990970954113170) (lf 1056863) (lf 15436562534))) (node (node (lf 774704907479523466) (lf 100617260679318) (lf 9298154428528259072156) (lf 3440987)) (node (lf 84628054252200188107210772) (lf 125358554317000) (lf 136904835670185) (lf 10939924496)) (node (lf 30239724199943) (lf 1504253957957607494) (lf 112434676557187076642734132) (lf 14631067738)) (node (lf 96768768688294) (lf 1761367) (lf 3482023) (lf 16912449603))) (node (node (lf 44533509398537) (lf 136351858475176) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 8043618171440365453450) (lf 118211393151111) (lf 68727060930637) (lf 10469212184)) (node (lf 8486322024707295297670) (lf 132505178595533) (lf 13872528070710125199416) (lf 12483674158)) (node (lf 132503030833297) (lf 118761685827734) (lf 3211559) (lf 131955757547606)))) (node (node (node (node (lf 1335435) (lf 16643981413) (lf 1335435) (lf 1335435)) (lf 1482805) (lf 12765570287955624935450) (lf 3408193)) (node (lf 14161240211) (lf 1135011022429913244) (lf 1612345298024710182) (lf 3506547)) (node (lf 10805813393) (lf 1663051) (lf 132506789224625) (lf 95667980976156)) (node (lf 783720904639398026) (lf 102158438002440724053245970) (lf 68727329366077) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 31339772796967) (lf 68725718491165) (lf 3490127)) (node (lf 47832446984199) (lf 581699) (lf 66528037642281) (lf 3473789)) (node (lf 1417385) (lf 14832738507) (lf 16309313715) (lf 11678277678)) (node (lf 15906349229) (lf 6241853525) (lf 8658067577) (lf 16644522104))) (node (node (lf 11745239179) (lf 3825655833) (lf 14832836817) (lf 3318163)) (node (lf 50029725442059) (lf 43435608825863) (lf 59930565173323) (lf 9664225296)) (node (lf 88858040197222780681601030) (lf 14027448519) (lf 139104933028053) (lf 15436374118)) (node (lf 62125695688745) (lf 52232641470535) (lf 3457297) (lf 15369617486))) (node (node (lf 10805715081) (lf 102816351084699) (lf 133056209641634) (lf 3441003)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 139104396091597) (lf 12214255640)) (node (lf 3825606697) (lf 14027448465) (lf 136905641238713) (lf 119858445107246)) (node (lf 1080961229026295952) (lf 48934106505241) (lf 3309867) (lf 14630559834)))) (node (node (node (node (lf 4765048839) (lf 15435907174) (lf 4765048839) (lf 4765048839)) (lf 7852204085) (lf 14832853195) (lf 3547567)) (node (lf 46731190542357) (lf 516143) (lf 127558852821158) (lf 3375481)) (node (lf 319523) (lf 58829174300683) (lf 132506722107568) (lf 113260167282716)) (node (lf 4094009387) (lf 120410819158163) (lf 14020102025498824769596) (lf 136351656640566))) (node (node (lf 1269899) (lf 11437260579666835849238) (lf 14832853149) (lf 3359063)) (node (lf 12282159239) (lf 598083) (lf 136905372803303) (lf 3408255)) (node (lf 1876141) (lf 15906513101) (lf 68727597867123) (lf 1523875)) (node (lf 11142112670088899674150) (lf 14832804051) (lf 1056889) (lf 14630469699))) (node (node (lf 1433739) (lf 8120639541) (lf 14765719760) (lf 3359079)) (node (lf 14698127515) (lf 56630687883271) (lf 1630362445917274154) (lf 9664503824)) (node (lf 127005875314855) (lf 62127843434573) (lf 9150688575524852891828) (lf 16107462768)) (node (lf 3288702993) (lf 12617996333166656798742) (lf 3522841) (lf 133054732320846))) (node (node (lf 114910844559501) (lf 846779546229620890) (lf 893029) (lf 3309933)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 1135039063399366828) (lf 14362001432)) (node (lf 11879653543) (lf 16174948553) (lf 136905574121656) (lf 11677810734)) (node (lf 63225610002451) (lf 14564384981) (lf 3522863) (lf 131956025983066))))) (node (node (node (node (node (lf 548875) (lf 15436914790) (lf 548875) (lf 548875)) (lf 133602945179827) (lf 16711885013) (lf 3424567)) (node (lf 5570453523) (lf 8389107757) (lf 2007269) (lf 3457393)) (node (lf 1269911) (lf 14027399367) (lf 62129454063665) (lf 868376)) (node (lf 15637881001) (lf 1728595) (lf 2072763) (lf 12483739702))) (node (node (node (lf 11208417415) (lf 16107044970) (lf 11208417415) (lf 11208417415)) (lf 12685090997) (lf 1810525) (lf 3293509)) (node (lf 1237015) (lf 4094042145) (lf 1908841) (lf 3539321)) (node (lf 1400995) (lf 113263389532298) (lf 1666395641519816786) (lf 126454307012636)) (node (lf 90673421238059478307651596) (lf 981902380739747986) (lf 139104664527069) (lf 14631256154))) (node (node (lf 95118293049483) (lf 101167352135846) (lf 16980353181) (lf 3539287)) (node (lf 48930482233367) (lf 1745101) (lf 136905372803273) (lf 9663873040)) (node (lf 56628003282983) (lf 1695823) (lf 68727597867093) (lf 14362001443)) (node (lf 11879702699) (lf 16443482325) (lf 3293443) (lf 16107044931))) (node (node (lf 1695919) (lf 136901614297257) (lf 120960776274080) (lf 3539303)) (node (lf 12550627467) (lf 127008023060679) (lf 62129722712109) (lf 133050571571216)) (node (lf 6715398561535624495238) (lf 62127843385361) (lf 66528306077753) (lf 16912449571)) (node (lf 132503030849709) (lf 118211661586583) (lf 3309861) (lf 15369683030)))) (node (node (node (node (lf 1204359) (lf 16108003440) (lf 1204359) (lf 1204359)) (lf 133602945163411) (lf 52233044189259) (lf 3277117)) (node (lf 12013723795) (lf 103916399599773) (lf 1612345848116297798) (lf 3391859)) (node (lf 2214830105) (lf 15638077641) (lf 13577380161131920359472) (lf 16912449560)) (node (lf 10994466657705893576714) (lf 50033618214931) (lf 138554707230906) (lf 119858981978166))) (node (node (node (lf 22541666230281) (lf 133057014022256) (lf 22541666230281) (lf 22541666230281)) (lf 16443220149) (lf 51133398229021) (lf 3408207)) (node (lf 47830433718279) (lf 11806492702015303843872) (lf 66527500755017) (lf 3391869)) (node (lf 1384611) (lf 6241787981) (lf 16443662563) (lf 136349911810076)) (node (lf 11879686285) (lf 1744981) (lf 1056831) (lf 1523818))) (node (node (lf 918820095555379338) (lf 1515577) (lf 6376087639) (lf 3473755)) (node (lf 84628054252200188107210760) (lf 1630279) (lf 8855486620552901755048) (lf 95667175669776)) (node (lf 56628540203047) (lf 1504253957890457670) (lf 139104933028083) (lf 1335397)) (node (lf 1450033) (lf 52232775721043) (lf 3514795) (lf 117661569302606))) (node (node (lf 10035389090458612408332) (lf 136351858458792) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 51129237020685) (lf 127007486173319) (lf 68727060930605) (lf 286744)) (node (lf 1384489) (lf 14027448521) (lf 13872528070710125068344) (lf 11677491246)) (node (lf 132503030800529) (lf 118211594469526) (lf 3326247) (lf 133055269191766)))) (node (node (node (node (lf 1335443) (lf 16644874360) (lf 1335443) (lf 1335443)) (lf 4094074931) (lf 12765570287405265141786) (lf 3440961)) (node (lf 14161436819) (lf 1135011022429847708) (lf 128108608413863) (lf 3277173)) (node (lf 1319069) (lf 50033081294923) (lf 132506990739664) (lf 100066027552796)) (node (lf 837764100167843978) (lf 120410953392339) (lf 68726792364093) (lf 12214681654))) (node (node (node (lf 2885902347) (lf 138554706460786) (lf 2885902347) (lf 2885902347)) (lf 30239992635415) (lf 14832853205) (lf 3211601)) (node (lf 12282159251) (lf 614467) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 1482921) (lf 15906480331) (lf 16309182643) (lf 12214255651)) (node (lf 8707709976289488486540) (lf 7852499029) (lf 8658067569) (lf 16912957564))) (node (node (lf 1187975) (lf 8120639543) (lf 14832836769) (lf 3514795)) (node (lf 10537361555) (lf 56630687948871) (lf 59930564976683) (lf 113259361976336)) (node (lf 100617059377319) (lf 13893198023) (lf 139104933028021) (lf 868387)) (node (lf 3288719377) (lf 12617996333166656897094) (lf 3522833) (lf 126457662455886))) (node (node (lf 11879587985) (lf 12550824107) (lf 1876069) (lf 3457387)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 139104396091565) (lf 1523736)) (node (lf 7046832169) (lf 16174948557) (lf 136905641107641) (lf 11677769774)) (node (lf 1080961228892078224) (lf 66526426882073) (lf 3391789) (lf 15369715802)))) (node (node (node (node (lf 1122439) (lf 131956831289446) (lf 1122439) (lf 1122439)) (lf 12416622771) (lf 121510733373595) (lf 3178821)) (node (lf 99516339626131) (lf 4228309039) (lf 1044962122311188646) (lf 3408249)) (node (lf 352291) (lf 120410416455883) (lf 1085497268139327664) (lf 117658213859356)) (node (lf 7315234859) (lf 133605361377491) (lf 14020102025498287898684) (lf 138550679928886))) (node (node (lf 1400971) (lf 101717107957927) (lf 16980353237) (lf 3408215)) (node (lf 14429642887) (lf 11953940565911115726914) (lf 132506789404873) (lf 3441023)) (node (lf 1876149) (lf 14027432077) (lf 66528306159701) (lf 548899)) (node (lf 1360121175547961386) (lf 16443416787) (lf 1056881) (lf 827459))) (node (node (lf 1695883) (lf 3825541145) (lf 120960776274080) (lf 3408231)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 15369109520)) (node (lf 100617059360903) (lf 62127843434569) (lf 9298262528114529304756) (lf 16241279011)) (node (lf 7583703085) (lf 12617996332616565440534) (lf 3522845) (lf 136353267253326))) (node (node (lf 114910844690577) (lf 1548349) (lf 958565) (lf 3285391)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 1080994217999302828) (lf 14630469656)) (node (lf 12416524455) (lf 14027399313) (lf 136905573990584) (lf 131953073193006)) (node (lf 11289650596080848748562) (lf 136903762043093) (lf 3162419) (lf 133055537627226))))) (node (node (node (node (node (lf 548883) (lf 868453) (lf 548883) (lf 548883)) (lf 102816485367955) (lf 16711885001) (lf 3473719)) (node (lf 10134659219) (lf 8389107741) (lf 1892455) (lf 3482023)) (node (lf 10738679958) (lf 14564270279) (lf 13577380161132188991568) (lf 16107044888)) (node (lf 1400875) (lf 50033618231379) (lf 1990875) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 16241279082) (lf 13355901063) (lf 13355901063)) (lf 12416622741) (lf 68725718605909) (lf 3342661)) (node (lf 30238247673875) (lf 11806195463340117327904) (lf 66528037642343) (lf 3187075)) (node (lf 1466531) (lf 119860459298954) (lf 1666395641519816754) (lf 10469851164)) (node (lf 11879686315) (lf 1089988771796639890) (lf 139104664395965) (lf 1523813))) (node (node (lf 112710479093899) (lf 101167352135830) (lf 139103053717661) (lf 3359067)) (node (lf 48932092846103) (lf 1876173) (lf 136905372803241) (lf 85771570872336)) (node (lf 30239321546759) (lf 12322848423588720623686) (lf 68727597867061) (lf 14362632278)) (node (lf 11879702695) (lf 14832803989) (lf 3350935) (lf 16241279043))) (node (node (lf 927837190414745734) (lf 101717040857256) (lf 1859683) (lf 3211625)) (node (lf 14698111115) (lf 118210990497927) (lf 68726792478797) (lf 136349106503696)) (node (lf 8486285992611741450374) (lf 12396716465226540220488) (lf 66527500640313) (lf 16912769148)) (node (lf 132503030849705) (lf 118761685926086) (lf 3326245) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 16241279077) (lf 1335431) (lf 1335431)) (lf 8929043885775664726162) (lf 12765570287955625001034) (lf 3350935)) (node (lf 14161207443) (lf 139100905971869) (lf 1612345848116297766) (lf 3424627)) (node (lf 2214830097) (lf 15638143177) (lf 132507057856721) (lf 10469269532)) (node (lf 102816082665643) (lf 63228026183699) (lf 2072701) (lf 12214640694))) (node (node (node (lf 40133852274697) (lf 136355548954736) (lf 40133852274697) (lf 40133852274697)) (lf 9002857885867424759956) (lf 68725718605853) (lf 3440975)) (node (lf 47832447000599) (lf 11806492702015035408416) (lf 66527500754985) (lf 3416479)) (node (lf 1417379) (lf 7315529805) (lf 16443662547) (lf 138548935098396)) (node (lf 15906250925) (lf 6241820755) (lf 778303) (lf 16107651184))) (node (node (lf 918828891648401546) (lf 3825655861) (lf 6376087631) (lf 3490139)) (node (lf 1269787) (lf 47834058006599) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 56628003266567) (lf 114912858300615) (lf 136905641320661) (lf 1876131)) (node (lf 3288719405) (lf 48934106587159) (lf 3547567) (lf 119860592590926))) (node (node (lf 10035389090458612408328) (lf 12685107379) (lf 126459139874978) (lf 3359083)) (node (lf 85837127663781805736280084) (lf 127008023044231) (lf 110016382146554406048989228) (lf 1335320)) (node (lf 3825541159) (lf 132505178595529) (lf 13872528070709319761976) (lf 113261375242286)) (node (lf 797232803100295312) (lf 1777753) (lf 3162411) (lf 136353804124246)))) (node (node (node (node (lf 89070240874630) (lf 16912449637) (lf 89070240874630) (lf 89070240874630)) (lf 7852171315) (lf 14832853203) (lf 3473729)) (node (lf 7748434236364146507923) (lf 1135011022027194524) (lf 127008828350631) (lf 3342709)) (node (lf 1319057) (lf 58829979639883) (lf 132506990739632) (lf 12483526684)) (node (lf 837765199679471754) (lf 133605092925651) (lf 14020102025498824900700) (lf 131953610063926))) (node (node (node (lf 5033517067) (lf 138555109113976) (lf 5033517067) (lf 5033517067)) (lf 11437260579666835947558) (lf 14832853197) (lf 3162451)) (node (lf 14429642899) (lf 680003) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 1876137) (lf 13758980237) (lf 1099011914909499570) (lf 12215148598)) (node (lf 1433647) (lf 7852433429) (lf 1056893) (lf 13825065027))) (node (node (lf 1433745) (lf 66524279136281) (lf 14832771233) (lf 3162467)) (node (lf 10537361547) (lf 47834057990151) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 127005338443943) (lf 114363102478534) (lf 136905641074869) (lf 1335402)) (node (lf 7583703087) (lf 12617996333166656897046) (lf 3375385) (lf 13825294414))) (node (node (lf 14027071633) (lf 12550824091) (lf 827491) (lf 3506539)) (node (lf 8117414157133615939732) (lf 1035945575865442438) (lf 132507057627309) (lf 548888)) (node (lf 7046897705) (lf 14027432081) (lf 136904835801273) (lf 15369355310)) (node (lf 1466419) (lf 66526426865689) (lf 3359023) (lf 126458467762266)))) (node (node (node (node (lf 1237127) (lf 133056342933606) (lf 1237127) (lf 1237127)) (lf 12685058227) (lf 14832853147) (lf 3195205)) (node (lf 98966516703378) (lf 4228358201) (lf 1044962122311188646) (lf 3424633)) (node (lf 417827) (lf 113813212455051) (lf 1990771) (lf 119857237147676)) (node (lf 4094042157) (lf 120410953375891) (lf 16980549869) (lf 1523779))) (node (node (lf 1663115) (lf 101717107957911) (lf 14832803997) (lf 3424599)) (node (lf 14429905047) (lf 1679561) (lf 132506789404841) (lf 3473791)) (node (lf 1026919682631073954) (lf 15906611405) (lf 66528306159669) (lf 1335363)) (node (lf 1360121175547961382) (lf 14832836821) (lf 3162371) (lf 1876035))) (node (node (lf 13892968587) (lf 8120639529) (lf 14765719712) (lf 3424615)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 1941613) (lf 126453501706256)) (node (lf 127005875364007) (lf 44535523123217) (lf 9298276040562678857908) (lf 16241680498)) (node (lf 3288670225) (lf 119311441748167) (lf 3178789) (lf 138552290541646))) (node (node (lf 1204243) (lf 4094074909) (lf 1876195) (lf 3375473)) (node (lf 10805797015) (lf 5973352521) (lf 1135037413527748780) (lf 827416)) (node (lf 15637749927) (lf 132505178546321) (lf 136904768684216) (lf 133052584837166)) (node (lf 11289920812058490978322) (lf 14564384969) (lf 3195187) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b3241cc39d07cd 0x123241dc1e303ae 0x1c1a41ec2b30572 0xc2c165483f84c2) (w 0x210e41d850c9083 0x1844422c6b90cb5 0x212635c8610908f 0x1a7a30cc5cf0c31)) (q (w 0x213630a884b8d42 0x213e34f86a10d05 0x17da428c1e3055d 0xa643b448538d72) (w 0x129c2b448558536 0x174435b85b090af 0x216e35c869a90b3 0x1ada42ec2610ad9))) (q (q (w 0x211434d485f8d72 0x129c42b848d10c3 0x21962e5866090c7 0x217c34d48678926) (w 0x215c434c5b110bf 0x21b634d856a90d7 0x180a2fbc8490bed 0x5fc268485b90b6)) (q (w 0x21c6198884090df 0x1adc439c6b90cfd 0x21de0a681ba90eb 0x16c243cc1d7055d) (w 0x504125487b8d82 0x21fe14c878490fb 0x1daa421c4a71085 0x159c28648818536)))) (q (q (q (w 0x17f635385fc9107 0x133a442c255046d 0x157a443c309092a 0xcec28b455f8452) (w 0x12cc28448898a36 0xc2c1f541d383a6 0x21cc32d488b860a 0x15bc42785088cb7)) (q (w 0x22362d984e1094e 0x13843fd81e50a2d 0x12ec28b488f89be 0x224e1b885149123) (w 0x118a44ac15f0935 0x1943e6489786e2 0x226e3a380169133 0x22763b480650f11))) (q (q (w 0x1cdc44fc05b002d 0x227c3c148a18ed2 0x1744355489f8ece 0x229634386309147) (w 0x18ca453c37b08c5 0x172430246338caa 0x1ab435786128c0b 0x191a455c2ad1153)) (q (w 0x1d2c00b48ad8d72 0x200422687f08e97 0x22c63b38016915f 0x35c39dc73b002d) (w 0x171c31348b381aa 0xb2a45ac5e7057a 0x110421e88b786da 0xd5a45cc45f08c6))))) (q (q (q (q (w 0x10dc45b48bb85d2 0x1af635e85b0916f 0x22f6220843d0595 0x22fe3b980650f9d) (w 0x230622784510fc1 0x230e3a5805d0f9d 0x6fc462c5cb0bf1 0xda416548c78c2e)) (q (w 0x1e2c226878c9193 0x1f9422687f49197 0x1d3e3a78016919b 0x1ae430148cf8596) (w 0x2346426856c8c07 0x8ec469c6030c21 0x17362e6860891ab 0x18ea304c6a10c7d))) (q (q (w 0x18fe34d863b8d72 0x1afa39bc737002d 0x16c42fc88d78d0e 0x173c2fd45f9837e) (w 0x18ba2fdc1bf0b9f 0x9543f748d98c12 0x92a46ec78b11b7 0x1abc35648df82be)) (q (w 0x7fc2e1860091c3 0x1d1c09f41ff8bc6 0x187415e45c38fca 0x20643b3813e8c03) (w 0x4ac2e385e68e8f 0x179e1cf83e88b8f 0x1d9e02e805b0edd 0x238e09181270495)))) (q (q (q (w 0x3a407280e10e95 0xa6c14c889c91cb 0x23a6451862a91cf 0x2d4475c0e3020d) (w 0x23be35c862a91db 0x1922478c37b1179 0x23ce31e86498d5e 0xdd422d48f58822)) (q (w 0x154c26288bd0596 0x20c247bc57d0afe 0x1fba47cc8230976 0x15342bc48fb8b76) (w 0x1fac25d87e68a9b 0x23fe432864091fb 0xb2a480c24d0af9 0x240e23083570666))) (q (q (w 0x1a84317490586d2 0x24260af84a0920f 0x242e40f838b0fed 0x16c415688490d6d) (w 0x1e0a424c2870d6f 0x20aa486c713050e 0x1432487c727050e 0x1ccc00b465b8cb6)) (q (w 0x238e47180168e67 0xfa23a1c743002d 0x48c0b349118732 0x145c18684ce82cf) (w 0x195436049138a32 0x1204242857a8d83 0x245e1048246922b 0x2466185830f0a35)))))) (q (q (q (q (q (w 0x19ba48dc5cb0d09 0x247634d866f8d72 0x9a6135813504d1 0xaba135c1d5055d) (w 0x16bc2d581d5118e 0x1a3e350868e918f 0x145a35cc6b90d15 0xcec27f491f89be)) (q (w 0x4dc0c2851b0a2e 0x248e0c081ee9243 0x166c492c8a90555 0x24a60a688c6924f) (w 0x19fa495c8a90b35 0x228c345492d8d72 0x228e34d856e8d17 0x1a7c2cd85c90d61))) (q (q (w 0x1a7e24184fe8b93 0x165c497c8e10d39 0x1a9c2df49318ad6 0x4ac00485df1267) (w 0x62e0c4818b126b 0x1b4249bc53d0ad9 0x24ee3d0893980b2 0x197249ec6af0d19)) (q (w 0x124c346c68d0d5e 0x954414493f8a56 0x250e12986fa9283 0x17de0de85f70559) (w 0x16fe2e085bf0011 0x14a22e0c8e10d01 0x216c2b749458a76 0x954385485b8476)))) (q (q (q (w 0xdbc165494784a6 0x252e29d859a9293 0x11c24a6c14d0925 0x181a238c12908fe) (w 0x95415746078b96 0x254625388a2929f 0x18aa4a9c4a70add 0x172c30b462b90e6)) (q (w 0x1a1615785cb8d0a 0x8e2439c3c10ab5 0x19d24aac2ab11a6 0x181c33049578d0e) (w 0x19c635786708c0f 0x14524acc4bd0a29 0x1a9c31b495b89be 0x12324aec61d0c6f))) (q (q (w 0x14ec3ef495f894a 0x22de21a88b692c3 0x116a4b1c45f08c6 0x194399496586e2) (w 0x38c39d496780c6 0x16bc2d5885092d3 0x1df40ea86e290a3 0x25b61fa856e92d7)) (q (w 0x25be0db81d712d5 0x254a4b5c83b12d5 0x13842ce49538b56 0x25ce31d867e92e3) (w 0x25c11383c30145 0xb841fd82ca844f 0xbca4bac3ed07d2 0xfb41f48977860e))))) (q (q (q (q (w 0xffc17083ea92f3 0x25f6270850a92f7 0x91a4bfc6a10cbd 0xb2a4c0c16702fa) (w 0xa41f64983886e 0xefc1654985804a 0xce444583e9130f 0x262e17083569313)) (q (w 0x133a4c6c13903e9 0x263e28a85190306 0x26461fd83ff0595 0xb2a4c9c11508c1) (w 0x4cc1364995880e 0x26664c883ea932f 0xb2a430c861091d 0x8a42ae499b8776))) (q (q (w 0x260a4cec5790afe 0x105c1f4499f886a 0x268e1fa856c9343 0x4cc0f849a58a76) (w 0x60413341f183e6 0x1244303823a83e7 0x129429c85788c0f 0x26a6252857e934f)) (q (w 0x61426649ab849a 0x136a4d6c5790afa 0xdb446449af92ae 0x26c61b883569193) (w 0x26ce3a5844d1135 0x2444dac9810495 0x5a4dbc0b5020e 0x113c3fa46ef8dde)))) (q (q (q (w 0x1aac2ce49b98fa6 0x24cc30e45d18ba2 0xac30ec2bd0012 0x33404d8099005e) (w 0x123a015c10b0196 0x26e253814d0cb6 0x196e3ee844f0ffd 0x5a04dc5ab0135)) (q (w 0x113c3a1412d825a 0xdec16549338e96 0x15e4242899c9377 0x1e342278788937b) (w 0x1be422786fc937f 0x118c19c845e9383 0xafc16284091387 0x1f3c22687cc938b))) (q (q (w 0x11443e949c79182 0x114444d49c98fca 0x22d409549cb8e86 0x1184185845e916b) (w 0x1fa24e7c439139b 0x1b524e8c7d708a2 0x1dc24e9c6d708a2 0x1f624eac76f08a2)) (q (w 0x1e924ebc7eb08a2 0x1fda4ecc7a3089a 0x1dca4edc7e7089a 0x1bf24eec771089a) (w 0x1bc24efc6fb089a 0x16724f0c76904a6 0x278e2d584e1085e 0x27963f5844d0ff5))))))) (q (q (q (q (q (q (w 0xbc2237c47f08dd 0x82c12549e7860e 0x132c201857893d3 0x15e40c2857c93d7) (w 0x8e446982ae93db 0x7fe0ff812a91a7 0x15b24f7c203048d 0x14ec42fc5b110be)) (q (w 0x27ce32486ba93e3 0x18724fac5b1081e 0xfa24fbc3150632 0xa1c15549f98802) (w 0x234415549fb8b6e 0x4641c148d18b76 0xb14160845b08be 0x13fe19f84fe93fb))) (q (q (w 0x174620785d10c8d 0x146a323c4e109ad 0xe1c30e49ff8976 0x129428d438d871a) (w 0xabc500c56f039a 0x10144ca4a0384c2 0x26ee1ba89ba932b 0x146c28a81af09fd)) (q (w 0x19d4343864c940b 0xfb233ac4dd081e 0x19543494a0785d2 0x190a504c64f0a4a) (w 0x126a2e6c2390b9a 0x59a505c15b097e 0x1b043214a0d82f6 0x1aec2d846c18b62)))) (q (q (q (w 0x1ab435786ba941f 0x165c508c5b10d77 0x189e31382bc9427 0x198250ac3f50de1) (w 0x116a330c5b111ae 0x143c2bc48d786b2 0x1da412b86f0942f 0x190e32a86429433)) (q (w 0x1aee2d886bb0b39 0x141a50dc359068d 0x27ea50ec857109e 0x186c3054a1f8c32) (w 0x16c411c86c30c17 0x288e1ac85069443 0x28961f3802707d1 0x16c2513c02306ad))) (q (q (w 0x28a634386bf8d7e 0x10bc35786ad0b39 0x28ae08484608d5b 0x28b651282f307cd) (w 0xbd2517c3ef07cd 0x922518c357144e 0x15fa519c029004e 0x10044d64a3584ca)) (q (w 0x28e6200845a946f 0x914123802502cd 0xcfc19d845a9477 0x21d643a85b0947b) (w 0xf5251fc2610de1 0x129c2464a41942a 0x291604782469487 0x130c24d817d0afd))))) (q (q (q (q (w 0x29260ad849a948f 0x188415e4a4b8986 0x141c2e085968c43 0x126c01482f0949b) (w 0x21bc2514a4f8932 0x12ec2bc486f8932 0x116c221890c94a3 0x117c08a890c94a7)) (q (w 0x1332529ca530672 0x4643664a5582fe 0x295e1ac836108ca 0xaaa312c6250579) (w 0x12e252cc261021a 0x296e246849302e2 0xaf252ec4011459 0x1954327495d92ba))) (q (q (w 0x1de4435877c8c9f 0x297e1fd8a2c8cab 0x2fc42a4a6193aa 0x1de4521877c94c7) (w 0x197e483865e94cb 0xd1c318ca290c61 0x16c44f98410920f 0x11841df846293e7)) (q (w 0x299e16a83469453 0x1452534c2e907cd 0x5042474a6b8976 0x29be324840e94db) (w 0xd2a538c26111a1 0x94c1574a73859a 0xd641b9884294eb 0x11be094846e94ef)))) (q (q (q (w 0x592108c1270421 0x48c0b541658246 0x1566242855882d7 0x15722adc4850ab5) (w 0x4a4239455d890a 0x83e093820e88e7 0x64a0cac1250329 0x48c0b44193824a)) (q (w 0x221e240888682d3 0x65a2afc4850abd 0x120c27e4197824a 0x133624084cc89fb) (w 0x13e2268c48109a1 0x120c27d44f98906 0x133e24084ce89f7 0x21ca4b3c05d12cd))) (q (q (w 0x16e442b4873890a 0x12d623c84b490af 0x12da16fc2b305bd 0x11e425c44b788f2) (w 0x152e23e854a8973 0x7f22a4c47d0a91 0x46c0a9411f823e 0x7f623d84f082a7)) (q (w 0xe42277c47b09dd 0xadc1c94391856e 0x63608e818c8727 0x11b216ec2b305b9) (w 0x484235446d8242 0x74e2dc81d288d7 0x2212278c5b910c5 0x10fc4fe48638532)))))) (q (q (q (q (q (w 0x62e08e818a910b 0xe324fbc2b513ed 0xafc482438d856e 0x23de48a88f6920b) (w 0x22424c5b71091 0x177c09540098b8a 0x177e2f0812a8b8b 0x4aa2f0c5e30255)) (q (w 0x17d40d2412b8bca 0x178e30f82bc834b 0x16c215ec6230579 0x1abc0d245b18d86) (w 0x176635085d8834b 0x17522e9c6870ba5 0x186c2ed45d58c36 0x177630d85dc8bb7))) (q (q (w 0x17a22f2c6a70cad 0x1a9c2f745e98d4e 0x17d635485fe8bdf 0x178a2efc6a90bbd) (w 0x1a6433445e38d52 0x186e34c86208bff 0xaf22f0c67d0bc1 0x194c00442bd8cfa)) (q (w 0x187e32986248013 0x5a2f6c60f0bd9 0x4c400b41238246 0x4a609480168263) (w 0x5a092c125002d 0x4bc00b4127824e 0x183e39f8016825f 0x5a310c74d002d)))) (q (q (q (w 0x1d7c00b46238ea6 0x194e3ad80168c4b 0x5a32bc711002d 0x1d5c00b46698ec6) (w 0x5e36580168cfb 0x4fa007c00f027d 0x5409f40138026 0x4fe15c846c802b)) (q (w 0x4fa235c2b908d5 0x11dc235413f88ee 0x11b623f847288d7 0x210a239c17f110d) (w 0xb1c48246878b72 0x1a8647f848c8d33 0x1a9e1ac83770d0d 0x299a354c2cd06ad))) (q (q (w 0x1b0e3b786af862e 0x1b0a365c6490c59 0x146a361c35906e2 0x1a7c0d78133099e) (w 0x1daa39fc98f0e23 0x2fc50c474d8b12 0x1d5e010824a8ea7 0x1d6e009800f024d)) (q (w 0x283a3afc26113f5 0xc5c4fa47638c92 0x221e19f85189087 0x215a17fc2ff1169) (w 0x12bc45a48ff925e 0x7c06144ad895a 0x3404789b4920b 0x286642c861093fb))))) (q (q (q (q (w 0x28c2533c8750a15 0x23641a64a79863a 0x29f6279898e94f7 0x1afc53fc8a50691) (w 0xfc1934a81862e 0x1dba541c357064f 0x6bc34f4a8594d2 0x1afa543c5150a36)) (q (w 0x1dec3be864712ae 0x2a2e0f1850a9513 0x20ec2854a8d8cfe 0x171a547c35906e6) (w 0xb344374a91850a 0x153e2a78a509527 0x141a54ac39714d1 0x246c2854a9790ea))) (q (q (w 0x2a6e50c82ae9533 0xe9252bca570e25 0xb1420443a5811e 0x21c11580a0953b) (w 0x2a7e08380f501f2 0x110c1bb811908c1 0x2a8e01e81929543 0x2a9628585c10b31)) (q (w 0x15ba553c10d13f5 0x1294554c2af109a 0x2aae28c8515039a 0x4c00a800f0e65) (w 0x12940a084a0955b 0x138435d4aaf859a 0x91a35dc77b0efa 0x2812558c20d016a)))) (q (q (q (w 0x13845334ab38976 0x2a7654e845a94cf 0xfb255ac3a107d9 0x10142a74ab785de) (w 0x2aee1b884609573 0x1384292868b0b2d 0x18ba345c53b08d2 0x2afe2928abd8d1e)) (q (w 0x103a560c2d90695 0xe2c36186cb8d96 0xdc43b78317089e 0x165c470865c8d87) (w 0x299623484e114ca 0xc5c2cb88e9068d 0x2941ee48e989c2 0x119c4378107059a))) (q (q (w 0xe2c2088525019e 0x113c5424ac38eee 0x1742542c77313ba 0x198a562c4e1062e) (w 0xb54246840f0c9e 0x28644fd4ac7862e 0x2b2e26f85189593 0x2934566c4e10ef5)) (q (w 0x1df429d8779094e 0x11b454988e8959f 0x1e0429d87770ef6 0x2b0a474c77d0efe) (w 0x1aac31d88ad0d72 0x1a2e345877a9527 0x1de43be853b14c9 0x1dc41f382cd0ef6)))))))) (q (q (q (q (q (q (q (w 0x1df43bc868b0716 0x1aac31d8a408d17 0x13844378597059a 0x1ddc1c5877b08da) (w 0x1d343bf87810a76 0x2b342cb4a418efa 0xfa4531885894cb 0x1aac3458a410ee2)) (q (w 0x1e0429d877d14ca 0x1a2e212874d0efe 0x1bc43b482570ad5 0x25d43bc80bf094e) (w 0x1a2c4ee8a8514c2 0x1df453286b11096 0x1dcc1dd83bf084a 0x1dfc3c0853b086a))) (q (q (w 0xb2c21e87830e9a 0x1ac42cb468b8eee 0x14944c7868f09be 0xe2c3bd84690d86) (w 0x1dfc3c0853b0eee 0x133a520c7790e9a 0x263c54384ff0266 0x1dc45168ac386e2)) (q (w 0xeec1df84251482 0x10f43c184350ee6 0x290634587770596 0x22b435582870b35) (w 0xdc43b78317081e 0x109429d87710716 0x165a566c74d0efe 0x2384207852509a6)))) (q (q (q (w 0x1a6c34e88ad0d72 0x28542b444d38a76 0x2b3454384a509a6 0x10943b8838b0ef6) (w 0x10d43b9843f0e26 0x1d343bf87810a76 0x1ddc165843d0f06 0x298c540469d8d16)) (q (w 0x22941a64a1586b2 0x1a6c3a9856a959b 0x2a1c2528a6310b2 0xfa43b7877b142a) (w 0xefc520869d14d2 0x14ec21a87730776 0x1e0c3a6877f0f02 0x1a2c3bb82cb087a))) (q (q (w 0x2a145618a608d3b 0x10f41df868b0d3a 0x1ddc16584350776 0x2384143859c8d17) (w 0x10941ac85070d02 0x1864158469d89c2 0x167441d87538d6a 0x9343c1890d022e)) (q (w 0x138434e84630212 0x1e0c212877d0ef6 0xc9c518469d8e26 0x1b0c563876f142b) (w 0x29443bc877b08d2 0x10943b8838b0d3a 0x10d43b9843f087a 0x12942be874d0efe))))) (q (q (q (q (w 0xefc1e2868b0af2 0xd1a34ec7770596 0x1b32520c5070c56 0xd641b08463022e) (w 0x1dec27083171482 0x1df44d68a690ede 0xb342bc84a50eee 0x298c35e4a4187ce)) (q (w 0x1dec234848d12fe 0xb345208a510ef2 0xeec34e83e707d2 0x10d43b9843d0f06) (w 0x15e4252874d0efe 0xb2c1df83c50d16 0x2dc4b3468b8eee 0x27745428a6107d2))) (q (q (w 0xefc21a83bb0d16 0x166a345c7770596 0x14ec21782871526 0x2d4399469d8f02) (w 0x246c3434a418176 0x1a742cd87790d66 0x14ec3be842f050e 0x2d44b346878f02)) (q (w 0x215406c81070d3b 0x28fc1574a619102 0x2a1606c876a947f 0xa1c549c8ab0b35) (w 0x43c561c53b085e 0x18643af86f095a3 0x10bc143859b0d6a 0x1de23afc1090a76)))) (q (q (q (w 0x48a569c4a5149e 0x9844f84ad58042 0x17262e4856c95af 0x2b6629d842f050e) (w 0xb5c56dc2cf13ed 0x45456c871295bb 0x2b7e37883f504c2 0x13be277861f0cf5)) (q (w 0x177e2ef86670969 0x24344fd842f1255 0x163c29d81150e26 0x1902333c2610212) (w 0x11a41ea84d712ae 0x19ee1c5831705aa 0x11a442b891d0c8d 0xe54516491d8a76))) (q (q (w 0x2b861ac84609257 0x29dc41d82610d09 0x116c08481170de2 0x25943be85af08be) (w 0x1c4a342c44f0ede 0x16143b54ae38ebe 0x2b64573c78315cb 0x2ba408a871295d3)) (q (w 0x1bc41fa8ae984c2 0x1dec18b890695d7 0xf9c1f482cd14c6 0x241e3b78aeb0ee2) (w 0x220456f85850f05 0x29dc531887495bf 0x1dc453483e90ef2 0x241c4b2877d15d6)))))) (q (q (q (q (q (w 0x241e22d835908be 0xd1a53bcaeb08bd 0xb3418b842f0d96 0x16141f5877b0f06) (w 0x2b9a576c88114c6 0x1c4c3788aed0cce 0xd6422f876f022a 0x1dc4483838508b6)) (q (w 0x1dfc345878114ee 0x1dc41cc89670e9a 0x1ddc165890714ee 0x1a2c3a6877f0f02) (w 0x241e2c5876a8ccf 0x199e3338a778ee6 0x1e0a53fca7f0c99 0x29fc20a4aef8a76))) (q (q (w 0x2a44fb8107019e 0xf5c16b82cf014a 0xe2c398877507aa 0x2bba578c76f0ee2) (w 0x984440856d0b0a 0x2bc431d86c10d36 0x1bc41f78781075a 0xfec345846106b2)) (q (w 0x1dfc3bb82cb0cce 0x13ac45a4aef8e9a 0x1a1c3c14af189da 0x298444087130b0a) (w 0xfec3b8874d0efe 0xd643bb82cb0cce 0x1184577837106e6 0x44454d46878d16)))) (q (q (q (w 0x1df434381e304c2 0x2bbc1b983710d9a 0x1a2c23086f10f02 0x2ba453b468794ee) (w 0x199c1f786f10d0e 0x199e3a6877f0f02 0xba4343c46d10dd 0x1dbc34289650ef2)) (q (w 0x1dcc4ee844f07f6 0x1a2c3bb82cb0e9a 0x29c2333c6670f02 0x241c3334685850e) (w 0x298625d8a4e8ccf 0x1dfc1e586c30ef2 0xe141f446c38e9a 0x1b0c3b88aed14c6))) (q (q (w 0x1e0c08a8713085e 0x16141c1877b08da 0x10143a68881022e 0x1dbc1ac87770596) (w 0x93429c857c8d87 0x10bc14389fb0b36 0x184435581150e26 0x116c361810910b2)) (q (w 0x1ddc165840508be 0x1b0e57386670d16 0x1a04389890d0d59 0x1e0c2708a8f022a) (w 0x1ab644085850ef6 0x1dec2708875151d 0x1432356c77d0d5a 0x21d615785cb8b96))))) (q (q (q (q (w 0x1b0c4b286ad15cd 0x1014345845b08be 0x29dc33387770596 0x2fc0b2849a8d5b) (w 0x289423684bb148e 0xe0c1ca8a2d07d2 0x275422781170ee6 0x116c22f874d0ede)) (q (w 0x1b0e3bb82cb080a 0x16bc14388ab13c5 0x166c4d3850c9157 0x184c30b88e11236) (w 0x1e0c486842f055a 0x172c15649a78e26 0x20ec57289a68b97 0x4242d78773022a))) (q (q (w 0x116c1b9835908be 0x241c20289650efa 0x1a2c33386ad0d86 0x270c333c7770596) (w 0x1ab604a89fc8d17 0x269e51686c38752 0x28fe084883b147d 0xb3454688ef068d)) (q (w 0x1df4437836109c2 0x1d4a538c3170eee 0x734529859b04c2 0x116c212833f0a32) (w 0x269c29d8a7106ea 0x1dc43bd846d0f06 0x2b7c2c286f10d9a 0xb144408855022e)))) (q (q (q (w 0x1dfc3c0876f0cce 0x1dcc34581090e9a 0x28fe08c8a3e934f 0x1d7c2d887130c32) (w 0x294e0e68ac28ebf 0xcfc22185190e26 0x1d7c3be837508b6 0x1a2c4d38ae70212)) (q (w 0x1dfc3c087730cce 0x2824207468b8e9a 0x15a42348ad28ebf 0x11b418b84d30ebe) (w 0x1dbc3b8838b0ef6 0x1df2269c77f0a76 0x15a453284a5140a 0x192c456884b0d56))) (q (q (w 0x269e212858f0eee 0x104c0678a63020d 0x134c3bd8317134e 0x1dbc33384250672) (w 0x14ec34583ef0ee6 0x134e3c0874d0efe 0x1dbc21788e9159d 0xfb2474c7810efe)) (q (w 0x2a1454f49a78046 0xcf41ba88e90e26 0x1d34269846106b2 0x2b9c3b98667058a) (w 0x23a6252851489a7 0x1e04504cad70de1 0x29961f7874d0efe 0xb3443786a70ef1))))))) (q (q (q (q (q (q (w 0x2164319867f068e 0xdd418b877d10f6 0x11843bd846d06b2 0x11043a687810eee) (w 0x134c53287830cce 0x134e34587730ede 0xb7e2f1862905bd 0x2ab2353c31313e9)) (q (w 0x25741c949f58eee 0x111c22482ca8727 0x11262708596888f 0xfac1f3808f0751) (w 0x256e252895a94cb 0x1452538c46d0931 0x145a542c309060a 0xd32546c519061a))) (q (q (w 0xb3424c4a8f85ae 0x14940428390955b 0x30455b40858a4e 0x2ade16683ea8723) (w 0x19b22ffc5ff0cf1 0x257404246798b8e 0xce01985be92bb 0x126a567c53b0891)) (q (w 0x1232569c4a30612 0x184415748e991d2 0x2b7e048824695af 0x2a1a573c9bb08c1) (w 0x137c28e4ae9861e 0x199c1ba8a9c95db 0x1dcc1c58842953b 0x1dec54e8425086e)))) (q (q (q (w 0x2a763bf87710cce 0x210c2128aeb15cd 0x1dec48387730716 0x1e043bb8a9d0582) (w 0xf5254ec77f0ee2 0x1d3454e4aeb85aa 0x162c204868a953b 0x1dac1a28667058a)) (q (w 0x1e0408a8ae28d17 0x2bbe567877a95c7 0x1dcc57189cd084a 0x23843b5868b0b16) (w 0x1dfc54e877d141e 0x2822345c7810f06 0x243452c4a0987de 0x1d343454a598e26))) (q (q (w 0x296652c86f08d17 0xfec22f4a3f947e 0xdd43334a9d95ce 0x117a571c45b06f6) (w 0x2824571877d147e 0x1e0c3bf85b10c32 0x186452c4a098f02 0x10ec486859b0d6a)) (q (w 0x1dfc29d8a09084a 0x299251fc7810f06 0x229a52cc2c1060a 0x2992269c4d307fe) (w 0x2bb2571c2c105ca 0x15ac2cb81cd094a 0x186442588e1055e 0x9842d886bd141e))))) (q (q (q (q (w 0x134c08484570de2 0x1dfc29d868b068a 0x134e21287810f06 0x1df450788e115dd) (w 0x28fc504842509a6 0x1d343c187810efe 0xafc25e8a8689a7 0x134e57284d28d17)) (q (w 0x1a5a1c6c0d30719 0x2f41f54a098b8e 0x2bb6184899c947f 0x126c24c802902c9) (w 0x92410e821095df 0x2ec0b18af38496 0x29ce53983ea95eb 0xb2a57bc4c50595))) (q (q (w 0x126257cc40307fa 0xc1c5274afb8982 0xf144ce4afd8932 0x2c0625d8a5115ff) (w 0x21061df83391081 0x2c0e16084c51339 0x592019c0330c01 0x127c012817d0482)) (q (w 0x98c2bd4b0587d6 0xc344ce4b078aaa 0x17bc0c64b098582 0x12944ce45ef8b8a) (w 0x1af434785249617 0x2c3e104824a961b 0x1572588c2630af9 0x69c0f74b13845a)))) (q (q (q (w 0xb041628666834f 0xcc41998a38962b 0x133409a855c8663 0x10942178a56962f) (w 0x210c290859694af 0x19fc355850714ae 0xc5c3bf88591512 0x1dec3be84e114ee)) (q (w 0x1ddc4ce84a50976 0x295e3c18b1509a6 0xb3416a8a650ee1 0x135c26f88e91633) (w 0x2a244bf86711376 0x1de423486bd141e 0x102c3bb878314ae 0x29dc3bd83170efe))) (q (q (w 0xddc41d4a57962a 0x199c46b850d08b6 0x19fc3bb8a57117a 0x12ec260877d10b2) (w 0xd1a544c4d3094a 0x210c21288d7155a 0x1dfc43d86330716 0x1dec53b83171512)) (q (w 0x286c51c48d788da 0x2b8c58288bd059a 0x21ec31988d70ee2 0xc5c236840b0eee) (w 0x15fc52b8a770ef6 0x7f246bc4d31512 0x140c0ce8a5b0bfe 0x135c26e8301065e)))))) (q (q (q (q (q (w 0x25fc3388347091a 0x21ec35e8a0f0c66 0x235c3bc84691632 0xc5c58a8a570b1e) (w 0x134c2b087750ef6 0x7f63bf8a770816 0x1b04197c38b15d5 0x34c214861c8bff)) (q (w 0x33c08381150e26 0x105405280a9059e 0x193c54783d707aa 0x210c43d86330c86) (w 0x1bc41c5877b062e 0x265420083290ee2 0x1dfc53b81fd07de 0x1cc43b687750eee))) (q (q (w 0xd6428c41fd89a6 0x18762a88b1089a7 0x3ea398c30b0d15 0x219424648d78142) (w 0x7f63a681fc9437 0x103c52bc3130d51 0x29de31d88ad07aa 0x28c2544c2e90931)) (q (w 0x1232547c357060e 0xb343bc8aad88d2 0x28fa575c3571176 0x154c4d642eb85d6) (w 0xef41654b058582 0x131c25d81669623 0x2c6e2a982ca9633 0x2992024c04901e5)))) (q (q (q (w 0x281a58ec2c105c2 0x178c3144b1f8172 0x7740f085c68c53 0x2c8e01081649643) (w 0x1282592c333130d 0x28242a44b27894a 0x2ca618483569413 0xe84595c0b907d1)) (q (w 0x2cbe19a8514965b 0x2a1a4a4c36b1291 0x2cc6165836f098a 0xfa24c5c36f1315) (w 0x60428d4b338742 0x2cde19388ba966b 0x2a1a388c3350e21 0x1c444c74b2f965e))) (q (q (w 0x2a0c1848a868e23 0x2ce61b782bf0b0e 0x15ba59dc3331335 0xd54211486990d2) (w 0x123259fc3ed167b 0xee41d44b418602 0xfac0478a689687 0x22c5034b4585d2)) (q (w 0xc3c4374b478126 0x190c3494b498932 0x2d3629c85289697 0x59257dc2e315f5) (w 0x9942bd4b4f82f6 0xe2c1eb44c38986 0x2d4e1c583d496a3 0x23425aac53b0ca9))))) (q (q (q (q (w 0xe841f34b578a76 0x1d343bf4b5985c2 0x2c54464899296b7 0x2d763bb81fd0ede) (w 0x25425afc0b5020d 0xc1c541495190b2 0x2c54464846316c3 0x199c3bb81fd0ede)) (q (w 0x2d765ae843b0886 0x2d8e20788f307b9 0x2d4a5aec11516b9 0xafc34346c18d82) (w 0x1e044c78b548d0f 0x2c54464840105d2 0xfbc3bb81fd0ede 0x2d54360877096ab))) (q (q (w 0xafc34c833f059a 0x118c23083ef0896 0x7f43b78b151192 0x2d743c187730eee) (w 0x195417486868d33 0x1e043bb81fd0ede 0xe140818a068cab 0x1a1e1ab87110d4e)) (q (w 0x1a1c5aa84df1425 0x26443c0853b0caa 0x2c54464840107fe 0x147c3bb81fd0ede) (w 0x1c4c3c18773085e 0x19561f7869916ba 0x137c28c805912d5 0x2434156859d039a)))) (q (q (q (w 0xe2c53b86110d56 0x23241f786550ee2 0x1ddc0fe876f162a 0x1c4c3c18773085e) (w 0x195634c810916ba 0x2b3c5758b0b0f01 0x283c4bf88e10ef6 0x1dcc217877d0d7a)) (q (w 0xccc28f87130f06 0x195422d8b5d0896 0x1dbc3bb8b151192 0x1984575468783fa) (w 0x1a1c28a84a50ef6 0x2d742258333147a 0x2c54464865508b6 0x19860fe876f0eee))) (q (q (w 0x1dcc217890d0d75 0x1a1e5ae87130f06 0x2c0428c8a530f01 0xccc3308a310d0e) (w 0x116c22582bf147a 0x1dcc34c81090caa 0x7f43b78b151192 0x147c5ae87130eee)) (q (w 0x106c1ab41fd8f06 0x7f648381fc8cab 0x2d6a330c2e30ca9 0x2d820fecae503fa) (w 0x16942bc4687857e 0x1a9e2aa857c8d33 0x7f235dc3c50595 0x22f20fec7830b6e))))))))) (q (q (q (q (q (q (q (q (w 0x1b062318461080e 0x241e18b86cb0d5d 0x14520fecae503f9 0x1262529c2cb067e) (w 0xda44ca4a778976 0x2c2e2c3899c95d7 0x15ec5aac3c10ab9 0x8b42bd4b5b826a)) (q (w 0x2a962d68aa496bb 0x17262d6853b0b91 0x2d96187818309a1 0x2d9e012808f0245) (w 0x1bca5b4c0d50e6d 0x1e6a5b5c79b07ea 0x4343794b6d84c2 0x12c42598af096df))) (q (q (w 0x2da606b8b6896e3 0x2dce12d82810555 0xa04155821b0b35 0x110c21f82ca96eb) (w 0x1cda5bcc45b16ef 0x2dee3c880150026 0x2d3a5bec53b0a49 0x2dea5a7c021038e)) (q (w 0xe2c47a4b7b801e 0xefc4c148f596a6 0x2dfe0ca81ca9307 0xe925c0c1570935) (w 0x18ec45143a58772 0xb5453d832e9147 0x105447983d494f7 0x394070873691e7)))) (q (q (q (w 0x211e423848e9707 0x3da5bdc79116f5 0x2aa25c2c09d01ba 0x5a2554c1d7094e) (w 0x55c0e54b8782fe 0x2e2e0d585189713 0x263a5c6c0110185 0x6c40274b8f867e)) (q (w 0x10225c8c0f501ee 0x2e4e1df87311566 0x15c3cb83610d9d 0x1e4c23184611726) (w 0xd243c582d506b2 0xc5c22780b7069a 0x1e4400f889d1142 0x23a25c9c7950ed2))) (q (q (w 0x2bfc2bc48e990ca 0x267458b89ac95ff 0x24b64968506962f 0xfaa5cac68d0a49) (w 0x216a5cbc3e716ce 0x126425184a50282 0x4cc0f2891290b7 0x1a3634685269733)) (q (w 0x25525cdc2531251 0x7dc2d785ab04a6 0x234e12988d292ab 0xfaa5cec8d5055d) (w 0x2340934b9f9686 0x235646a82aa9743 0x25e2475c0b711d5 0x16ac4694ba3873e))))) (q (q (q (q (w 0xc9421148d38b5e 0x2e9e0af8248974b 0x16bc2d5894711a9 0x2e761298b9c91ab) (w 0x1264251817f02c9 0x2eae08888509753 0x12825d6c0b7020d 0x7544694baf861e)) (q (w 0x1bec05b86ee9763 0x2ed617484a29767 0x25a25dbc2e91751 0x2ee6074896981ce) (w 0x4d40be8211048d 0x24d25ddcaf302ce 0x14920a7c14f028a 0x18a416e4bbd88d2))) (q (q (w 0x162c36842dd8566 0x2efe2c586f48c53 0x1e125e0c4a5091d 0x2f163c68bc38b16) (w 0x26a5e3c93d0a51 0x2a24402409b83b2 0x29d25e4c47f0902 0x5343d54a7583ae)) (q (w 0x120c28a880c9797 0xc3c1f54bcd8902 0xfaa5e7c515150a 0x19725e8c30f0612) (w 0x2f4e24984dd0ce2 0x15f44f6822504cd 0x2f5e2d38b1297ab 0xfb41f4802312ed)))) (q (q (q (w 0x2f065e0857a92ef 0x2f665dd802115e5 0x128a55bc3ef156d 0x15aa5edc0210046) (w 0x162c39d4bdd8a76 0x2f8628c87ae97bf 0x2f8e1cc83bf07d1 0x2f9605d80b51135)) (q (w 0x21725c6c00b1719 0x2ec5d0485d87ea 0x128a5f3c249048a 0x12ec24d4be988da) (w 0x16ac0578b9c97d7 0x277c0ea8bed8b5e 0x113408481170db2 0x2fb60888bec97df))) (q (q (w 0x2fc6231843f1191 0x2fce2268bed0df9 0x2fcc5fac0590db1 0x2fd25f9c44d138e) (w 0x11344e38bf303aa 0x2fde1a989c697e7 0x11b45fcc58913b1 0x5344ed8bf70946)) (q (w 0x1bf25fbcbf30282 0x287c3444bfb84a6 0x138424d84a50a12 0x27642c487f908da) (w 0x42c53589e503b2 0xcfc38f89df0812 0x22f416588010886 0x5045fd85af0b56)))))) (q (q (q (q (q (w 0x5344ed80590db2 0x11344e388cd17e6 0x287e5fb8461077e 0x50450f82e3175d) (w 0x271c5f9814d13b6 0x17da50fcbf708c6 0x15b42a387f90316 0x11343dd87f307ea)) (q (w 0x16ac15786151096 0x2bc22fbc1d50b5e 0x3344f283b7005e 0x15ec1f784bb0196) (w 0x1fcc29c82170afa 0xd9a1dbc7bb0e92 0x1b457885e30c6a 0x32c06680ed005e))) (q (q (w 0x2792017c4330862 0xfbc1f9896515e2 0x1fcc4e388c1005e 0x109422687bb0e92) (w 0x16243fe402f8862 0x3b60fc80cb93b2 0x16ac1db802f0b35 0x14244f2402f889a)) (q (w 0x14e42bd84a50976 0x1ffc076802f0b32 0x234c22682870bee 0x176430988e1015e) (w 0x185c2e9891b0c2a 0x16bc2d58253055e 0x16144ec402f83aa 0x32e0fd80ca86cf)))) (q (q (q (w 0x234c1b38801005e 0x1b644ef81d5015e 0x42408a81170e3e 0x52c0a189db143e) (w 0xbe2268bf3029a 0x91c1dbc20913b1 0x18c3a545e3816a 0x271c017878d0bc6)) (q (w 0x2bac360402f889a 0x2d44d945e39172 0x14ec40045f78176 0x23944ec46358ffa) (w 0x18c226810713b3 0x276250fc9c70bee 0x27664e3810700c6 0x1eec3f980cb0315))) (q (q (w 0x3b4065c7f9037a 0xabc5d8861110a6 0x2fb4088814b0286 0x7544ec80a513be) (w 0x93422685af0b56 0x2fd450f88cb005e 0x11824ecc44d138e 0x32a50fc45f15d6)) (q (w 0x3b40a1814b10a6 0x277c057823917de 0x75415786110c06 0x4242d581170db2) (w 0x27642d7802f049a 0x5040df40cb889a 0x230a0a5c5af01db 0x271c4608063076e))))) (q (q (q (q (w 0x1844429814b0496 0x93408485ab055e 0x1b640ea85af005e 0x1e344ec85f7022e) (w 0x11b2017c44d0196 0x13940d240cb8a3e 0x52e14181890086 0xbd20d2c5ab12d9)) (q (w 0x17401743b78612 0x21344a9402f938e 0x16ac13083f5055e 0xbc45f48c38b5e) (w 0x24d2017c8c1089a 0x3ba020c0410086 0x149a021c0d10132 0x131428a409988d2))) (q (q (w 0x22fe16a834a81df 0x17e2460c3610a19 0x36408345f9829a 0x25b62de8830926b) (w 0x17ca4ecc5b50a0d 0x18925d7c18d0012 0x2ec64088013001e 0x1ea4009800f0e75)) (q (w 0x2fbe14e876a97db 0x2f861ac836117c1 0x3c09281230395 0xec56a4bf38026) (w 0x16241074ad58396 0x545f9420f84f6 0x25f4315834897e7 0x25c25fac361062e)))) (q (q (q (w 0xa1c087842f0ea6 0x16bc2d68bf48ea7 0x146c19d869e97eb 0x1840984bf78a2e) (w 0x1840924bfd80b6 0x84032816697ff 0x300e56982f09803 0x30160c0817d0395)) (q (w 0x29ba603c8670c99 0x92a537c62d0716 0x78c5fa4c098122 0x2e6627a8b9897eb) (w 0x52605c39112ed 0x1844714c0d8f52 0x30461ce80ea981f 0x19a609c40104d9))) (q (q (w 0x305e4bb8c1582be 0x220260cca071801 0x5f460c897702be 0x238c04880930496) (w 0x267260dc03b017e 0x2f4422d85790b42 0x304c1f582f314b2 0xe843d48c1d84da)) (q (w 0x92c0be839f0732 0x238c0328977012a 0x133a60fc0bf00b6 0x26ec28d4c2197a2) (w 0x2b0401680409847 0x1754477806d00de 0x129c28686890cfe 0x308c3d7836103c6))))))) (q (q (q (q (q (q (w 0x84c13187b31842 0x4242d785ad183e 0x1ea43cf807f020e 0x1e8437a87390f4e) (w 0x1eac38b80570da2 0x92c0e3817d0732 0x238c0328977012a 0xb660d80bf00b6)) (q (w 0x1294020c46d0935 0xd2c317884b0ade 0x1e842d785ad06c2 0x1b63d983ef0da2) (w 0x9b40c081851845 0x1b43d74c1f87f6 0xfb41668401183e 0x874106809507d2))) (q (q (w 0x2fc126815f0496 0x1b602b80650f52 0x41c03681150059 0x2fc60d805b11c6) (w 0x184440402d9102 0x2fbc3c2402d805a 0x2fbe055802a80db 0xd2260dc317068d)) (q (w 0x3545d64c1f862e 0x118419e80fc9843 0xb443f4c258886 0x2eb60708bac805b) (w 0x18402b805b002d 0x26140148b9e984f 0xe7c1128c1c930b 0x305c13d83990742)))) (q (q (q (w 0x92c0be815f0392 0x3076008800d0412 0x1b3a113c22707d1 0x1b7460e8c298532) (w 0x38405b806500ae 0x89a615c02d184e 0x18409280b704ea 0x99a616c02d0322)) (q (w 0x9a42008c2f93da 0x30c601685850aba 0x1e5a619c2990f29 0xa643c6879d17ea) (w 0x2f441798a511866 0x239c200857907d6 0x2b343264bf58452 0x9a2566c40f059a))) (q (q (w 0x30ac2c28c3117ea 0x19405b802d0b16 0x25405b81c90496 0x49461683a10732) (w 0x2fd6016819100c2 0x92a616c0bf11c5 0x9e45fa4c3182ba 0x22825fac115005a)) (q (w 0x22860db80610532 0x2fc6074c35975a 0x6445d68bfe981f 0x41a5fac02d17ea) (w 0x30d405f8c0f01ca 0x228261ac02d175a 0x2c3a607c05b181e 0x9a261bc00d182e))))) (q (q (q (q (w 0x1a41f48c370802 0xb4032805b1856 0xa5a61bcc0f016e 0x99c60e813b022a) (w 0x9ec2c28225180a 0x2dc0328c37012a 0x2fd461a8c0f01c2 0x2fd60168c2b00d2)) (q (w 0x303e5a285771511 0x19a60ec3990595 0x59c615cc0f022e 0x11b40068011175a) (w 0x30d60be826d0b12 0xee41f584950af1 0x27d261bc3a9077a 0x304c1f449f58536))) (q (q (w 0x162c0108167186e 0x30de0be826d0b12 0x30da4c2c98511c5 0x2fd442a80bf186a) (w 0x3844c24c35805a 0x30d4112827b01ca 0x2fc016858b0b12 0x26165fa8855047a)) (q (w 0x2fc028805511c5 0x304c0c2849a986b 0x9b261bc3e912ee 0xe0c24d8a51030a) (w 0xeec1f5845b05e6 0xb0416283bd0772 0x2c02e8c370752 0x8c5cf8c0a986f)))) (q (q (q (w 0x11b461b88e300c6 0x92c10e89e90b16 0x2fc4c28b0f186a 0x26165fa8855005a) (w 0xfb401e802311c5 0x44c60b49e9817e 0x2c3c113817d1832 0x440708bad0412)) (q (w 0x89e05f89e9001a 0x64c09c8c2b04d9 0xe844fe817d08da 0x445d68209161e) (w 0x261411380bf001a 0x89e0168bf510aa 0x844f4c2750495 0x261405f803d11c6))) (q (q (w 0x89c0168bf510aa 0x89e2c483a8805b 0x89a4c2c02307d5 0x89e1f683eb0772) (w 0x1b2e2d786cb0699 0x1f6a4fec5890f31 0x14ec413496192c2 0x1ba429d86e497eb)) (q (w 0x305e29d87fc9817 0x306622f89c30895 0x1dc2615c19304f5 0x83a61bc78b053a) (w 0x1e4a61cc27b011a 0xd040274c3b88d2 0x30f614c87928683 0x215261fc2990e29)))))) (q (q (q (q (q (w 0xfbc23148a19142 0x310e2c2879c9883 0x12045274c45885e 0x1e32623c47f0586) (w 0xa643ce4c498532 0xc5c5378b929897 0xa643c5878d0f32 0x2eb40db85af14df)) (q (w 0x162c2c7885511ce 0x38408385891866 0xcf42304b939142 0x2e4c21280f51722) (w 0x3840088107010e 0x2e4e42a80571142 0x2e4e5c985851895 0x313615f82c10895))) (q (q (w 0x30cc624842f14dd 0x312c2c58589020e 0x16bc5c98c3f0b0a 0x22845d680e1036e) (w 0x2732450c85511ce 0xd646204a6f989a 0x1062c480409727 0x30ce1bb837d0595)) (q (w 0x15ec2be830f14a9 0xb0452a857e9883 0x2956620855d0782 0x5cc10c832d05fd) (w 0x16642cb8507033e 0x65217fc5b50a12 0x4cc6028c4f807a 0x314e253850898a3)))) (q (q (q (w 0x31561ea88d9068d 0x315e16089bb0d15 0x116a540c44f1501 0x8942bd4c599376) (w 0x104a62dc5550b52 0xdfc1654413862e 0x317632f848c86ff 0xbca5cacb950919)) (q (w 0x317e1d48a65001a 0x2a5e2da84e1152d 0x614630c30f09a1 0x17f42e24c638aee) (w 0x319626082ca8bfb 0xa4e14981390529 0x28c417a83331505 0x111c14885a8852b))) (q (q (w 0x11a443386be888f 0x319e1c58b6290cf 0x31a63d983f50de9 0x19a2635c30d09a1) (w 0x244a636c6ef07ea 0xf9a637c13b0366 0x30245af4c71882e 0xc3435d4c09816a)) (q (w 0x1aee23189c308be 0xe0a639c0950421 0x116c63ac2c1058a 0x1aba63bcaff133a) (w 0x11a42d7838b157e 0x38c073812298f3 0x31f618b882a98f7 0xc8621b83210845))))) (q (q (q (q (w 0x31fe1f383091459 0x842640c03d0395 0x320e1248245011a 0xb1421e84fd0b51) (w 0x2d445a5852a89fb 0x131c5fb4b4b8716 0x245e05a8916990b 0x321e07280e10245)) (q (w 0xc5c2348c070829 0xa643c54c078b5e 0x322e4c884629913 0x1e2c646c3ff1305) (w 0x1e441a28451137e 0xbe1e5802e991f 0x2f5a1d2c3e10749 0x120c27f43e1878a))) (q (q (w 0x2f5e05f8be489ff 0x2e124bec5b512f9 0x543ad4b858516 0x3be1b780ee8eb7) (w 0x25c21b7c5b31295 0x11345a8494b8b6a 0x2d4609d8b9892e3 0x2fb25ccc0c11861)) (q (w 0x113c3574be5981a 0x29661858a588d5f 0x2c0a197c44f065d 0xc2c3434b038586) (w 0x2dce2d98b728d0f 0xe4a56cc5b315b1 0xb245824393856e 0x2bd60068af4960b)))) (q (q (q (w 0x2eba2ffc44f0bfd 0xa6453a4baf823a 0x1aee24086ba94eb 0x111a5f6c9151881) (w 0x4cc64244478276 0x21ae2dc886a981b 0x29324f8c5b313e1 0xafc53c4a4d8b6a)) (q (w 0x2b0e2d98ac294f3 0x2b42455c5b51155 0x16dc4934ad18b66 0x2bc623d8af0924f) (w 0x2d8a479c44d11e5 0x11e45b84b63889a 0x2dd62db8b7496e3 0x53a5cec2991739))) (q (q (w 0x11e4256414f8236 0x1d4e2de8752895b 0x2aa2620c45118a9 0x11445634aa98536) (w 0x2aae2dd8aaa958f 0x2d4a501c5bb1405 0x100c58e4b53889a 0x89e2c5822698ab)) (q (w 0x2c2a567c5b9159d 0x16f453a4b0b8b06 0x210e227884294eb 0x29ea47ac44d11e9) (w 0x11444834a7b88a2 0x1d4e0f18752920f 0x19ea633c44d18cd 0x16f4554467b88a2)))))))) (q (q (q (q (q (q (q (w 0x269e00f89a69553 0x249a642c15d15e5 0x324e3da8c91850e 0x22d264ac469091d) (w 0x139627288b589c6 0x325e0148495170d 0x72c64081a90329 0x326e15f869e9933)) (q (w 0x29ea4f7c0b513dd 0x12945fb4a7b862e 0x327e10f8246993b 0x91c471809512f1) (w 0x340b34ca1805a 0x120c28b42118422 0xb546204ca38902 0x1f7c16a8822994b))) (q (q (w 0x32a617983ea994f 0x32ae0af81551225 0x133a656c01f0491 0x23844a544cf9936) (w 0x32be06a8b5e9937 0x92a658c15f17d9 0x1342659c0b5041a 0xf6a268c49b15a6)) (q (w 0x16b416a84a71146 0x109457048a38b5e 0x32de4f78014996b 0x32e641184a7106d) (w 0x2b7e05a8adf16bd 0xb141dd838308b5 0x19e425b4cbb8582 0x32f625d857a896f)))) (q (q (q (w 0x32fe5f3815d0245 0x33062bd8223048d 0x330e40f84a71065 0x331640d84a71051) (w 0x3c00980150cd1 0x300c2514cc7902a 0x1fb429d87f09807 0x332e18b84dc9993)) (q (w 0x14da666c02d048d 0xef41f44ccf8a72 0x440458c2a99a3 0x334e1c585249857) (w 0xb7266ac4431321 0x14ec40c4cd787ee 0x2ec266cc8151022 0x5433488b10a76))) (q (q (w 0x336e66c800f0026 0x13e627c804d0369 0x3c00980150251 0x57c2684cdd88fe) (w 0x3386100875a99bf 0x1572671c0150245 0xd843ed4ce5877a 0x14ec4164ce78dca)) (q (w 0x10bc3ff4ce99062 0x10bc3fe4ceb8e5a 0x66c2f74ced8e56 0x1832677c11d006e) (w 0x14ec3cd460d8bc2 0x2dac3c54cf18f32 0x33d62348a4299e7 0x2ca267bc3c5162d))))) (q (q (q (q (w 0x15aa594c4cd061a 0x17044be4cf9894e 0x246c4be45c19296 0xa2c100827a99f7) (w 0x33fe670824699fb 0x261a012c02502b2 0x5661f483ed060e 0x32b24c3c3f512e1)) (q (w 0xc2c2bf4cad8042 0x8042ae4d01861a 0x37c67e4d038416 0x34161c58ac699fb) (w 0x91a267c4cf17ed 0x57c1224d078172 0x16cc508836e9a13 0x342e1b8851a9423))) (q (q (w 0x34362bd8b550afd 0x300a687c0bf174d 0x2bd40af8d1180ca 0xfc3774d1388da) (w 0xf9c047835705d6 0x18cc1a64d1587d6 0x2eb437a4d1790f6 0x2c94513805d0dde)) (q (w 0x1c044e089df07fe 0x17ea68cc45308aa 0x14243798689029a 0x129c2708b5f03b2) (w 0x1bc438386ef0d8a 0x1074191806300b2 0x1c0c5478065140a 0x16bc2d9858f0e02)))) (q (q (q (w 0x1bec22886f90e0a 0xeec53489de883b 0x1c0446488b71082 0x26445a286ee8bf7) (w 0x1c0445d833300ba 0xb2a68dc5fb00c6 0x277c21a84370cc2 0x17ee38085fb1a36)) (q (w 0x145438384e10e09 0x184c470859d09be 0x42414381d5055a 0xc2402c86c508c6) (w 0x106c03283570de2 0x1bac2d785ab084a 0x1c0421a82cb0876 0x346e21c870d086e))) (q (q (w 0x2654187841d0e15 0xb2c2fd8d1b08aa 0x1c3421b8701086a 0x264468a441d8872) (w 0x10d4165841d05c2 0x22aa20ec4370e02 0xb3468a4d1b83c6 0xab43088845091a)) (q (w 0x129403286f103aa 0x1c0428f846915fe 0x17ec38185af0b56 0x45c36282870b1e) (w 0x118c08481150dd6 0x345620e89df0802 0x1c2468ec5890de9 0x34563828d151a3f)))))) (q (q (q (q (q (w 0x110c37581d515a1 0x2f8c1d082cb0e12 0x1b145d986ef07d2 0x1bc4170805900ba) (w 0x16bc380806506ae 0x277c17586fd005e 0x107468a870b1a32 0x1c1c68d86c49a43)) (q (w 0x118c3888109022e 0x1c043758c4d1a42 0x3464382858f0bf6 0x345620e86fd1a2a) (w 0x346468a811508c5 0x40c1f54d15883a 0x22f417083ff1172 0x277c68a870d1a33))) (q (q (w 0x172a20ec701083a 0x16ac087828703c6 0x1c2c25385cb8b5e 0x277c3868a370dd6) (w 0x1c1c1e2843f0d8a 0x23241b988b7117a 0x10741ac836d06e2 0x107638085fb0e06)) (q (w 0x1bec380899107cd 0xa1c4a389268bf7 0xc1420b85fa9a2b 0x1c0421b84350596) (w 0x107437c84511382 0xab4454836e8bf7 0x2bfc14381d50e16 0x16c08486c50de2)))) (q (q (q (w 0xf94377810700a2 0x16ac21282e70612 0xb2c21d86eb0b5e 0x1c0421b8991086a) (w 0xe7c20c84390e1a 0x1bec4e0839d0e12 0xb9e20e86f908a2 0x118c20cc1091a29)) (q (w 0x22a62d7870b0a76 0x129438383610b95 0x1b14454899d1606 0x2f43798bb300a2) (w 0x1c2417383eb017e 0xb2c21d86eb073a 0x10e438685fb086a 0x1c044e084371322))) (q (q (w 0x107437c84510df6 0x42464842e7884a 0x15fc2318539049a 0x161c38448a98af2) (w 0x16bc23184190a76 0x2fc37988a90e16 0xb9c1f383e90612 0xb2c4c8870d0bf6)) (q (w 0x10dc21c86fb0dd6 0x2704228843b086a 0x1c042d7841d0df2 0x2f45d942e7884a) (w 0x3c33e44198796 0x107640480150026 0x17ee00a800f0249 0x54009800f0e85))))) (q (q (q (q (w 0x11a468248a98fa6 0x341625d8aee9767 0x4c00785850e75 0x29ec3d14d15802a) (w 0x1eb43d887ab0f4a 0x348623487f69a37 0x117a691c29d0f09 0x266c5124d25917a)) (q (w 0x181e0a686069337 0x28963ca8c1f0f11 0x188a60fc013002d 0x20140098015001e) (w 0x2ec600a8bb09a4f 0x34a63cd814d1041 0x34ae182830b1071 0x41a696c3c10abd))) (q (q (w 0x75c1564d2f803e 0x121424085789a63 0xb5418b881a9a67 0x20ba69ac34b0692) (w 0x2a6a69bc5bd0b76 0x245c65f4a9b84aa 0x265a69dc05b1a73 0xa0454849978272)) (q (w 0x50e0a184b49523 0x189a69ec51f1905 0x37444d4d3f8962 0x14242b285989a83) (w 0x17f62fe811e8acb 0x300a6a1c95709b1 0xc8c5b34d4597b6 0x257635c895c96cf)))) (q (q (q (w 0x351e5eb81c90495 0x2fda6a4c0e11135 0x170a6a5c8910352 0x247a6a6c1e703ca) (w 0xee4204491f894a 0x117c21f8c329a9f 0x78c4604d5188c6 0x355608886fa9aa7)) (q (w 0x1c746abc10d0df5 0x356e55c89ba9ab3 0x2e1a53cc36914f1 0xec42a54b878042) (w 0x17a62f485c48a97 0x117a6aec4c51845 0x3f26afcae7080a 0x30cc03d80fd8786))) (q (q (w 0x12e203dc45f08c2 0x3586247849305fa 0x146448c833f0595 0x358e4ca88a69233) (w 0x23246b2c99508c5 0x26526b3c43f0886 0x35a623084630886 0x152e293854b0a55)) (q (w 0x4ac235853f0a4d 0xe042304d6b8cb2 0x45455d4d6d822e 0xefc48c4abb938e) (w 0x146c27b8af69233 0xde41bf4af78a32 0x7b40f585c286f3 0x320400f8ba083d7))))))) (q (q (q (q (q (q (w 0xdfe0af8ba7048a 0x88e5f6822314a9 0x2dfa5f6c4690a55 0x6145244b7f9902) (w 0x283c33884dc9493 0x19b46b04d6f88d2 0x8941224d718b8e 0x12945364d73843e)) (q (w 0x35d60aa8c8294db 0x26526bbc99508bd 0x26ec6b44d7986ee 0x33ec30b4d7b887e) (w 0x1cac29d872e99f7 0x253e0ea894e9afb 0xf726bfcacb105d 0xa226c0c2b3056e))) (q (q (w 0xa1c38d42898c1a 0x360e16a894c8c1b 0x36160d981ab1121 0x15f26c3c3c51a05) (w 0x94c36243e187c2 0x2db43794d898d9e 0xa6c3784b6d928e 0x36360eb86b69b17)) (q (w 0x2ec22fdc0130bf5 0x9543674bb19022 0x48c1224d8f8dce 0x1ca414388309b23) (w 0x1eec42187c29b27 0x56c6414d95856e 0x11f423c85689b2f 0x366e0bd85169b33)))) (q (q (q (w 0xabc0a0824d0491 0x12ec2bf4d9d837e 0x350606f8d409b3f 0x21e615588791b25) (w 0x307e0078015183d 0x36426d0c5530af9 0x75c54d4d91824e 0x16f46c64da38b76)) (q (w 0x257e4af857e9b1b 0x36963eb84e10fb1 0x1f726d3c84101e9 0x36ae3c48da984aa) (w 0x2dee5bd8255198d 0x4c00780150ca5 0xb54234893e9b5b 0x36be2708a4c927f))) (q (q (w 0x32526d8c4f314d5 0x33e44144db3829a 0x1d2a6dac81b104a 0x36de00a8013001e) (w 0x36da6d6c80d1b59 0x98c3534db78fea 0x307e36e8c1e8d4f 0x16726dccda50fbd)) (q (w 0x166a6ddc7df1b4a 0x36f63f887ef1992 0x3cc07c83c70141 0xfb40148978878f) (w 0xf942514dbf8492 0xcd428c4dc18482 0xfaa6e1cb371176 0x3040944dc59692))))) (q (q (q (q (w 0xc4c2114dc78172 0x20c44f8882c9b93 0xba45e48dc49b97 0x2b8c5b388ba9b8b) (w 0x2d244378c6b14d2 0x121c1748bc91512 0x58c4714b6789a2 0x121c6e24dcd95e6)) (q (w 0x365e09a8d969b8b 0x20ba6e7c4810931 0xba41f54dcb9b96 0x4c0078ce29ba3) (w 0x374e25387d499c7 0x33464398cd10ab5 0x279a6eac4bf17ed 0x320a4f3c02707c6))) (q (q (w 0x320a52ac91514aa 0x262108ca3b0422 0x28ee416882519d2 0x284a5fac4e117e9) (w 0x58c5f34dd789c2 0x14d41254dd99b22 0x19c5a388e29bb7 0x2d140334b478076)) (q (w 0x373605f8af51b9a 0x2d1e05f8b47020d 0x333259cc5811671 0x34cc5854ccd817e) (w 0x315e1618c569617 0x306a45fc451117d 0x16f46a94c1b889e 0x33061318cc09aa7)))) (q (q (q (w 0x314a615c08d1855 0xa6c1354c538b72 0x244e651891284d7 0x3282584c2c31611) (w 0x89464f4ca1817e 0x12de23c84b6993f 0x17ba65dc3b91975 0x11ec27745ef823a)) (q (w 0x35761608d5c89df 0x17e24a7c29b129d 0xa746d145f9853a 0x181e14e86069b47) (w 0x2a6a69ac44d1a69 0x4ec57b4a9b8532 0x345e2278d1695ef 0x104a111c9150445))) (q (q (w 0xc2c5844413889e 0x253e2dd894e9613 0x2a6a226c44d1695 0x16d45334a9b8b76) (w 0x2466651891894cf 0x41c5ed80e511c5 0x4925a5c0bf175a 0x20726eec0bb016a)) (q (w 0x1ee251dc82f1476 0x377e15987c716a6 0x2e7e4d38023173d 0x36fa6f0c1a90bf5) (w 0x238a639c24718e6 0x41c01d8adf195a 0x18ac45f4de3817e 0x379e2c487a29bcb)))))) (q (q (q (q (q (w 0x116a6f2cde51181 0x11a42264de98872 0x37ae0fb827a889b 0x37b62318a290811) (w 0x1eb26f7c9c50706 0x31a43d14df192fa 0x1e9421787169be7 0x37de1dc84229beb)) (q (w 0x37e6073803f0845 0x32e26fdc4351375 0x117a6fec86913e2 0x1fda07ec43f01fa) (w 0x37fe1ed897105aa 0x38062318b611bd9 0x22fa701c4e118a5 0x27147004e0586c2))) (q (q (w 0x129c1b08de49c03 0x1ebc36887ab0f42 0x1ee26f2c7a30f66 0x48c6014d819b02) (w 0x382621c84609c0f 0x1eca705c209024d 0x37f46614e0d8b16 0xfd43814dfd90d2)) (q (w 0xbfc2b54e0f8fce 0x133e26789129c23 0x16742cc842f1af9 0x372a60bc599182e) (w 0x31bc2674dcb9bfa 0x37f60bf8b7e98df 0xb76247801b05b9 0x1bc2b580c90ad1)))) (q (q (q (w 0x1a2434185d51096 0x32fa064c3611182 0x3334016820900b6 0x15ac2538d268bab) (w 0x17ba341cdad19b6 0x4d46ba4037806e 0xbfe57882fe99b7 0x2ed46e2817f16cd)) (q (w 0x38c2c6417f9512 0x2fc0838b47186a 0x30444d34b6795ea 0x14da608c03b001a) (w 0x8341f684971a5a 0x238c1d08c09165a 0x2fc083803b1822 0x30462c487b2892f))) (q (q (w 0x1f3a6bac3851b91 0x11b45a54dc5885e 0x10dc62b82ca9697 0xe8458f4dc9886a) (w 0x384e2c187a4963f 0x378a70ac2091a0d 0x5546404e17805a 0x386e1068d069c33)) (q (w 0x2aa22f3c0b90bcd 0x2d45874e1d84c2 0x38860898b5e9c3f 0x388e10480b91369) (w 0x245c712c05b0ca5 0x38a614d877c9c4f 0x2bc2715c27d04f5 0x2bca578c7550f86))))) (q (q (q (q (w 0x2c3a716c24b012a 0x1eba4c0c2091302 0x36432b4e2f8b0a 0x9843844e3181c2) (w 0x38d628f8bba9c67 0x38de0718bd711c5 0x3644096813104d9 0x14dc2c08d2c825b)) (q (w 0x38407286689a5b 0x38ee02886689c73 0x9aa71ec2d50fb5 0x32a250cc29b1432) (w 0x32a61d482c10772 0x208a71fc5850fe1 0xe2c5f64e418b0a 0xf6c71e881e97db))) (q (q (w 0x32a44bc4e3d92e2 0x29f653e82ca9953 0x263a70cc1e71c31 0xafc721c2c7066a) (w 0x29f2722ca8306ae 0x72a723c2c506d6 0x2912724c1e702aa 0x11a43d54a45812a)) (q (w 0x16c03283249c97 0x4ec0f78ca29c9b 0xf2c0738e369c9f 0x34b66968d069c6f) (w 0x2bca728c3ef07d1 0x342c3858b003e 0x1e8c22887a09ca7 0x394e0ae8e529cab)))) (q (q (q (w 0x265227cc29309f1 0x230c37c4e57863a 0x396e2c58e549cb3 0x1ebc3d588c30de9) (w 0x18c72d4e5d8f66 0x20dc461870c9cbf 0xf341e88b949cc3 0x3040068bd8879b)) (q (w 0x398e1438b5687a3 0x1ed45ab82870e2d 0x2d5a732c5af0f62 0x399e3bf8783121a) (w 0x397c729858707a1 0xe745f443d18b16 0xf440b1839105de 0x335c2b743919cbe))) (q (q (w 0x1854422884b091a 0x21441b183650c22 0x16ac25381e310ea 0x271a1b2c2610b5e) (w 0x269a1e8c39100c6 0x1f524d3c0211bb6 0x2e7a66bc7f7089e 0x113c3ec4b9f801a)) (q (w 0x113c36c4ddb8ff6 0xf4406089a69ca7 0x25842278634934f 0xe444d38b9e8c6b) (w 0x1c5a1c8c3d10182 0xd5a1e8c5af1926 0x269e1fd83e31192 0x16ac253826110e9)))))))))) (q (q (q (q (q (w 0x2fc5fc4c938b5e 0x22f422d4e5f8b0e 0x23241cb89749cd3 0xfec2af4e6b86d2) (w 0x2cb470d85370802 0x238a2afc20d0742 0x1604237855f00ba 0x161c5fc8e5f0722)) (q (w 0x39be42886d09cdb 0x238c29a805b1369 0x397c73689790742 0x397e1c8858717f2) (w 0x212c33f86ab1c21 0x191c1fb86730cde 0x138425385ab123a 0x30744ba466f88d2))) (q (q (w 0xe14517497592f6 0x290c5de8569059a 0x1ac442286b91096 0x129c23485ab0d56) (w 0x28be01883108d63 0x2054358c6b1159d 0x2044404881919b2 0x2ef260ec805101a)) (q (w 0x14ec3584e11870a 0xf4613083d08d63 0x39a2736c3ff1639 0x288a738cb051192) (w 0xc4c3518a8f1236 0x16ac1f7891d10ae 0x287242bc4a709c2 0x202440c8cd909c2)))) (q (q (q (w 0x31fa48ec4a70b56 0x24b45de4a1d882e 0x1be2496c5ab09c2 0x11443ee4a2388a2) (w 0x215a63fc7ef177b 0x19f431186250a76 0x215e45886530cd2 0x13c41ac83d31259)) (q (w 0x129c234845b079a 0x188c31288570a76 0x194c44d86690cfa 0x25ac72e43d39162) (w 0x42408b84f18f46 0x215e2c588ed00ca 0xe4442b805d07a5 0x23fa1e9ce5f0b06))) (q (q (w 0x165c2538469079a 0x188c312853b09c2 0x194c44d86690cfa 0x13c21e6c5ab1162) (w 0x1941e688ed0212 0x10942c5805d00b2 0x160c72f839107a6 0x179c22a8b3e879b)) (q (w 0x19447181070d5a 0x2fc1e9ce3700ba 0x1f721e6c391079a 0x13c622887d51cb2) (w 0x1bec2538cc90191 0x13c43f387ef0f9a 0x42408b89d303c6 0x160c72f85ab11da))))) (q (q (q (q (w 0x3792064c3cd13ae 0x16c2c589d503b2 0x3244e5805113a6 0xf341c885ab13ae) (w 0x16c2c58bba8193 0x2fc4bc839f025a 0x397c1c883cd0192 0xe4402e8bde8193)) (q (w 0x29e427c8be4873f 0x7c41018a5504ca 0x26d408a8117032e 0x2d447680651302) (w 0x397c1c8839f0022 0x238a0cbc0c90b06 0x2fc200805d0bce 0x65e0648391032e))) (q (q (w 0x396a1cfcb090705 0x2bb417943cd832e 0x25e469983eb072a 0x65c1e680bf0802) (w 0x397c1c885830192 0x65e45588ae8193 0x226c3d180651301 0xbc02e8bd70722)) (q (w 0x387437a43cd8192 0x1ecc3d587af0ed6 0x1ab408483e907de 0xe440328b5f1c46) (w 0x26d2278c3cd017e 0x238c278809100ca 0x13c61e680bf0722 0x39c44d683bd162d)))) (q (q (q (w 0x13c42008d3307d2 0xf340648e6d017e 0x254a1e6c05d1cbe 0x21142538491156e) (w 0x13c630a884b0c22 0x116c27cc5a10af1 0xfac17983050612 0x39bc278865b0802)) (q (w 0x215e66b89c70b0a 0x100463b8bd1162d 0x89413d8e6e91ff 0x23fc32d826d09e2) (w 0x5540e4810910ae 0x15c1268b5f0282 0x1ab452280930496 0x25e46548399012a))) (w 0x271c66b8ddb017e 0x397c06483cd1372 0xc98722 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048975366),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(18,68915671629080378624761991),(21,3122240455364105195389349438561857214248787978),(22,14429921343),(23,14630510679),(25,2819502548305685706285523610517510),(27,30225912736189258144243752),(32,127558852501670),(33,703177750965524787600633831443),(36,56825896815999337094086801),(54,102266796621887),(61,68916889132200342624379025),(66,916177787583101432530488442964),(76,13651113095330943262770),(77,2454451367624186462040841685164049),(100,131956831871071),(101,1859699),(118,1360178900847951919),(119,1121528814205788361),(126,959370085461631116),(143,1378131176279400466),(145,91819019944070),(146,94018043199622),(147,98416089710726),(148,124804368777350),(149,14905419600110310195234),(150,1116993322700849286),(151,95117554827398),(152,99515601338502),(159,194621209362531),(161,891350682082698669771368816679),(165,1032476148866230692937556271121),(167,2089335797133173826439968242941962),(169,10846928735012546469894),(172,8412710711340798935190),(178,819750800968704134),(179,1035923583082487942),(180,1035927981128999046),(181,1035927981531652230),(191,74962330121229603585056975),(197,2170465435547780508135207559380998),(198,1342097980676988938),(201,95669055742090),(202,102266125508746),(203,41875103962390938977200337600066617373),(210,113643491624267574021652505),(211,797232803033186448),(233,13577348635934796931113),(245,8892294512816187121750),(248,131953275027600),(249,101717040857265),(254,95663820357678),(255,282280554021248159845097685010),(263,56826413423925238221193362),(264,599232499111769452597506064552),(273,623997044361407791257462661287),(275,968382784086392978),(308,16644513974),(309,11806492698715896414225),(324,307039355139001662269479469084),(329,138551150198940),(330,569519219266552935536223912070),(350,14794739153262386675778),(366,487301631484064890391735115939970007236679),(367,2069053393575331976329668780900358),(371,14831837208),(373,118761685901447),(383,2329668603827925542803029412029136331589442111276283396130),(400,986403780873633931),(403,14631403723),(407,103367400792108542938767439),(408,136903627743435),(416,995390085313699978),(434,1349348909256789893604516292838356022550732806),(435,139102852399199),(439,14020088512500852293692),(444,1085492868750647441),(447,1040432681274704047),(454,16617195862012035563948715911860674566),(456,12282028127),(457,282280555275775397087943393298),(463,623997044361407779714067169424),(466,119861331779735),(475,1049465171377447046),(483,56826155070416369027793036),(488,5111627780967406707803135074893849),(489,69521315270133193949495430),(496,9187568541327712297144),(521,12765628834750780792858),(524,118207634554904),(526,98967590600810),(547,9335151509361906786461),(548,114852675792886373922201692),(550,284758551601751309691830812694),(565,194620672491619),(566,1982691),(567,1884387),(568,16242229475),(569,136355079839911),(587,41875712506515238102450342695869350044),(598,2454431560583041301546289728946210),(602,13282160193960348811304),(603,297137347494716228791800496162),(604,13282196226605859799080),(609,1121530463137489065),(614,1080992019110232232),(615,76171477306276163790143656),(616,9150666051479267508390),(617,132506990280785),(626,18777556488058129388781529378379333666),(631,277331515939597768003812868140),(636,1139547610493460696),(637,138554573168812),(638,9335151511561802580140),(639,138554371711148),(676,13724918087124272185396),(677,921139219441970303187357696050),(678,1139547611231748312),(679,9187573055923462799573),(684,1135043461982863572),(685,1117027414004367540),(686,1135041812513849524),(687,9298253512118308888723),(690,63145794043468081231188187460934246448),(728,237503102304318),(735,14351864145614343323654),(736,37783101309053563100954672),(737,963869287847886934),(738,14315123789751604543522),(739,15089887040847405711394),(740,309521584070553927758970847288),(741,37783101295544413486030865),(742,12654745688531666354198),(743,3547439),(744,2596457946921700691196017059119164),(745,3481873),(746,968376736504209471),(748,3449113),(749,3547417),(750,3547421),(751,2271889873848535090615370251567138),(752,14794739135668052885538),(753,1139547610224910496),(754,3187043),(755,986407080079843475),(756,10884029392041627942946),(758,3350823),(759,30225064158939170161885194),(762,3219763),(763,8043744287073070301279),(764,4722830405312002261039),(765,1026919682631098536),(766,247604330274331943912413085714),(767,316947410474810426097557692478),(768,14315123807345938333762),(769,3383607),(770,3449143),(771,31435871654542306642878486),(772,3449175),(773,3547447),(774,927827293534535741),(775,80273610948675),(780,3547457),(781,14647165200672710262850),(782,1121529912375042229),(783,14942313105852063088706),(784,80273610948709),(785,1035908187906162790),(786,1089951383434608754),(787,15052993570294320398402),(788,14698020880),(789,3023183),(792,184176788357182),(793,3514703),(794,76171255841751290015031391),(795,3187027),(797,3383639),(799,3088727),(801,3514711),(803,13356005721448725102666),(804,3416411),(807,3514715),(809,1080944184179867760),(810,995415928132460742),(811,702641815480746012),(813,1117012568180719711),(815,2941263),(816,8523391177981945307337),(819,918844286824349742),(820,1116972981198831736),(823,11419330894642318347098441393805727450726991675417),(824,3416427),(826,264948790558054204299589271594),(828,13318999609771288756258),(829,284758853980834210783664201807),(830,80273610948714),(833,4192883143160590263317100614335748457022562360),(834,309521584107429387212148678681),(835,119861331747017),(837,1135039612752363721),(838,1616856045618741298),(839,3449203),(844,9335174027911947329752),(846,113811735633966),(847,138554371571884),(848,1544791853705740358),(851,1139547609419407541),(852,114363102478407),(854,1035943925054292115),(855,100949254004974105169363023),(856,4361027586369179789662458217226332),(859,4722789855323505426464),(860,3383667),(861,134705812537504),(862,230906032537662),(863,233105055793214),(864,1139547610224918688),(865,73148498570860252624249006),(869,27808651527896491276943423),(887,80273610948632),(904,623996742093014362358575358152),(920,1135039612752437449),(921,783706608773414958),(923,819735405792378934),(925,102264380407942),(927,623996742093014362358575366344),(929,927821796849270862),(931,1135006073687965820),(933,981864992377716826),(934,16308879406),(935,125903880405126),(937,37783101309053011734274065),(939,100617260548231),(941,1026919683100868776),(943,287236849347507371761057022026),(945,190773858123838),(947,9328771118),(1052,1094495120471548102),(1053,95667176218673),(1054,196819561537603),(1055,131949516423225),(1056,125359158403281),(1057,38689574245281106435366974),(1058,3383655),(1059,1445712661903589414),(1060,4612109390880442679325),(1061,3449209),(1062,3088705),(1063,3088753),(1064,11806425166162566578193),(1065,3383599),(1066,12215238719),(1068,227057741840446),(1069,38386042693122816755359914631568482326),(1070,13872528070710125060121),(1071,38690090862203211029659704),(1072,1697914241036337190),(1073,1396182408629731366),(1074,3481959),(1075,316947410622438425180156444710),(1076,38690090808160015501213752),(1077,36574286196931022201487422),(1078,15200693644017212915768),(1079,74962256293719262832951494),(1080,1026940026280878283),(1081,1117027414004408500),(1082,316946806048744553038756577312),(1083,91277699689437103546294314),(1084,6490995067489639504845258354974752),(1085,235304079048766),(1086,100617260548135),(1087,12483739711),(1088,12483674175),(1089,911162559004888571988586995760),(1090,1080982672120594589),(1091,1085489020191482032),(1092,132506722082992),(1093,118211527385238),(1094,309521583996834513706558095408),(1095,574470071142725062103885766746),(1096,1121528814205984944),(1097,132506990739663),(1098,1044962122311065775),(1099,132505648357536),(1100,117659488927822),(1101,963850593868234838),(1102,100060793061422),(1103,1134987379439796270),(1104,102816552321087),(1105,2454451367623817491130021256298518),(1106,3481935),(1107,132505648308384),(1108,927840490828922958),(1109,309519165923780305768411299869),(1110,3383643),(1111,1135026967227105375),(1112,1134987379708313724),(1113,102265118744710),(1114,153825742750172195952898288667683769876514),(1115,1026942225773895887),(1116,1139536064547512480),(1117,1040449725382910154),(1118,139103523545288),(1119,1504258906229702735),(1120,111225898279992691517685777),(1121,299615645461923308780518637593),(1122,3481903),(1123,3505133601425021206545),(1124,125358554357967),(1125,981902378725531702),(1126,125908712865887),(1127,7822338331537795268742),(1128,36574286084318489246892064),(1129,28714017582901922745229334),(1130,74956905967727230408982550),(1131,544757697290793402271590924428),(1132,2810191),(1133,1117010361103884343),(1134,1117010367546572857),(1135,1040432131183337622),(1136,3416445),(1137,824241204979908742),(1138,102814740168794),(1139,12214452287),(1140,128457260727661745998151750),(1141,120410952958099),(1142,120408805474451),(1143,3383631),(1144,1139543212178514129),(1145,27506309415048039130251290),(1146,34760011924706101771681818),(1147,1139547611097399480),(1148,9298280537558256320614),(1149,136353804197974),(1150,9187528005075795230806),(1152,136905573990457),(1153,68916594074383651178070176),(1154,117659959222418),(1155,264950301641537240492568870991),(1156,1044962120432017583),(1157,8929260079443331440723),(1158,1135002774078464046),(1159,138548934950973),(1160,972895731307430035),(1161,9150670557827942449320),(1162,16711983288),(1163,102816686727315),(1164,1085489020795486384),(1165,3481969),(1166,41875712504038750092653081115407089744),(1167,132502963200105),(1168,9298244482376448442537),(1169,833263249520951440),(1170,14056995479007869206560),(1171,37783211921947516931080224),(1172,31133344988682524920381457),(1173,69521315274641193637101768),(1175,3121529),(1176,316950433453554850310979813432),(1177,8043708237934213775455),(1178,102815075901590),(1179,113643749955256794804297784),(1180,13893058576),(1181,12482887696),(1182,3416435),(1183,284758551601733291994249576486),(1184,136346555850807),(1185,117653516001335),(1186,13651153631026661179442),(1187,16643465271),(1188,1085492868750647503),(1189,14020088508102268911676),(1190,13208332681418425950255),(1191,11806461172968749006865),(1192,316949224232528776009641082936),(1193,113643491664804369251631160),(1194,54102935579374876742590486),(1195,3481963),(1196,1085497268072218825),(1197,132505110683753),(1198,562165746292053944971454513336003915743298),(1199,108208048306936699987705926),(1200,9298248997517256466510),(1201,1026941126060925088),(1202,132505916866767),(1203,13892730926),(1204,120409006760070),(1205,131953073455153),(1206,138554572284028),(1207,131951059410991),(1208,12618090910408166268950),(1209,3023191),(1210,8412683685344585105555),(1211,1035946125889749142),(1212,8486470663288824971398),(1213,118211393167510),(1214,13577366650333239574576),(1215,3449191),(1216,69520134534379144305860742),(1217,1026942225773961416),(1218,118761685434503),(1219,103367622207080622914215958),(1220,8412710711340798976150),(1221,1085485721589465289),(1222,1080963428250878096),(1223,74962293209726508034818248),(1224,125358889951436),(1225,14765654173),(1226,136904500256972),(1227,16644513965),(1228,1026938926232289430),(1229,68916926151810173283926151),(1230,76171514204269013838266580),(1231,125359158419656),(1232,995415928669397142),(1233,113643749955257344492765209),(1234,930969599781064652067789275161),(1235,8412692696942088110231),(1236,136903694680169),(1237,136903694032953),(1238,75264635363109006095352008),(1239,1914089222441615402),(1240,132505044336838),(1241,8043744266731232739423),(1242,8486326530506415587462),(1243,8486326528306452783238),(1244,125908712800351),(1245,132506453704913),(1246,9298280542513307254996),(1247,981897980679020598),(1248,119860592631832),(1249,14497194144),(1250,136353804820640),(1251,119861130412127),(1252,125908444364895),(1253,7896134285344537362527),(1254,14765596832),(1255,139102919401632),(1256,117661569466463),(1257,963883579619401744),(1259,1080981572138434655),(1260,13577366650333306880080),(1261,1035947775424774239),(1262,981902378188660782),(1263,119861129502744),(1264,100067235536942),(1265,940872212958198064136441004061),(1266,1080983771698561119),(1267,119310837670039),(1268,842273747109200022),(1269,1121530462063894697),(1270,136905573990569),(1271,101167352160403),(1272,37783396492988639521259576),(1273,38689094629935189986885658),(1274,810743601982406719),(1275,2028466290842674116885172300431366),(1276,136903627784342),(1277,11806479191216153165853),(1278,102816551944246),(1279,1121528813870252208),(1280,931003754997659810073753878577),(1281,7626978365443625745080110457028633),(1282,9298244508218461757648),(1283,1040449725517127830),(1284,2434178864865468816020628893401122),(1285,1085494518957400233),(1286,1035925232752582790),(1287,228707009282110),(1288,37783396492988639789695036),(1289,38690238436163497690366014),(1290,69521278372141998269890760),(1291,9187577559523492823249),(1292,4722789852024097996817),(1293,1914087023150121030),(1294,70428415490241984489775310),(1295,1121521666306465952),(1296,38689094494807957900247062),(1297,113256073715736),(1298,100952906816086719758729270),(1299,114363102478471),(1300,14295892128),(1301,14765654049),(1302,8486475169637500305608),(1303,574469467897426504579829334150),(1304,8486466158589753508040),(1305,109413756493959),(1306,1121523865061089449),(1307,75264635363109006095343816),(1308,136903963369680),(1309,916151800548492188689950965810),(1310,15906570445),(1311,118761685827719),(1312,824254399454986286),(1313,13208413754460270772294),(1314,116010826260627),(1315,1121523315976634537),(1316,1040455771153162409),(1317,1121523315976364201),(1318,37783212016548400826384464),(1319,8560329705974331457736),(1320,1121530463808970968),(1321,72846340947973834312122568),(1322,5111783787408652625982233968566452),(1323,114363101438023),(1324,1089990971021205705),(1325,7302553858654636807934968194465862),(1326,9187514494833246453960),(1327,8486470664938361307336),(1328,75264524642109967228846280),(1329,118209178165311),(1330,8929206035155875692742),(1331,37783101309054662612598832),(1332,1040450275608510671),(1333,1121528814205984976),(1334,1612416770911297634),(1335,1135026966354985116),(1336,133056478109894),(1337,100953275899617768179892303),(1338,11806425144171730042905),(1339,1121528813870399686),(1340,1035948325181448397),(1341,34760565381073157921366095),(1342,626472622171585122908642083016),(1343,1562800753113423946),(1344,4722848418062922276926),(1345,981899081869263046),(1346,132506990485703),(1347,1135039612819472588),(1348,1044962122311327951),(1349,13577380161132188794897),(1350,132506990485680),(1351,8486479672687237652682),(1352,15089999657227509891106),(1353,316950433268979297891106816032),(1354,8966158070098450620623),(1355,37783101309060161110409278),(1356,15680308985535077679152),(1357,544987235649716256),(1358,1085492869287567520),(1359,8117522243524672831628),(1360,13758603409),(1361,11678351531),(1362,309520072839564486373655674928),(1363,11806479191216153141273),(1364,36574175471422334782791712),(1365,596758433233301074223443673120),(1366,13208386729564038815814),(1367,127000640020519),(1368,133603012305043),(1369,76171514199764864455123152),(1370,1094492920239800467),(1372,1121529914053157077),(1373,8892321555307155398751),(1374,3039567),(1375,1508769654561849426),(1376,12322888963682015502343),(1377,309521584070549409864685453341),(1378,21270183513565901537836806884918157372),(1379,2170475350252355925755882562535503),(1380,38690238337059014570147869),(1381,132505111232621),(1382,60147527928094857838059594),(1383,114852565094406983399596124),(1384,309521584070549409864685428753),(1385,127008761258150),(1386,792729753094414482),(1387,15200693611577592905760),(1388,37783396492986990253768733),(1389,16617195862012337906097615151594356742),(1390,2028466291749552967052931537059858),(1391,101167351988371),(1392,14765260881),(1393,8929264583050610270409),(1394,16979968046),(1395,1085492869287542944),(1396,9298244499970782232777),(1397,1121521666105155791),(1399,8560329705972183711912),(1400,309519165997616817812470661160),(1401,8929061901822569136274),(1402,1089998115900416135),(1403,9187564032779745624237),(1404,1121521666105204940),(1405,1121523315976560841),(1406,8560329705974532849870),(1407,76171514204269013838307544),(1408,623997044361412295409798979800),(1409,9298280542513911234761),(1410,9335174029561080512725),(1411,1139547610493149365),(1412,1135044011537080521),(1413,1121523865262686420),(1414,38689906390261073732845630),(1415,842273746773524627),(1416,1103507267192979656),(1417,1135041812513849533),(1418,117109666349102),(1420,9187564044322335940742),(1421,9335174032309725266120),(1422,8929206035155875651785),(1423,8966158069548157690003),(1424,15089945614031377539106),(1425,100067236446375),(1426,1026942225639629000),(1427,127006881923177),(1428,8855486620551492485288),(1429,972895731106373779),(1430,1094493471136735379),(1431,1135039612819472587),(1432,76171514199763214113824972),(1433,1094493471136465043),(1434,1085495067505270953),(1435,8523377664984039940300),(1436,133606837706953),(1437,1026942225236975816),(1438,8117553796213210931354),(1440,13208332681419164295238),(1441,1089990971155439762),(1442,1040450275608486035),(1443,69823399006950930005491846),(1444,74962256293719262833090758),(1445,8929264581399396409504),(1446,1666466560019677234),(1447,12215263399),(1448,9335169526511208620205),(1449,12618090910408166268998),(1450,1135041812513890484),(1451,309521584070535899066608844832),(1452,8966090515553747280019),(1453,76171514204269013099806889),(1454,1121523863249158325),(1455,100616052621459),(1456,8043757811619606397129),(1457,27808651550416138681237526),(1458,1117024664621359281),(1459,623994928335282481854789566624),(1460,819741454247182390),(1461,1116992769119412278),(1462,16644489273),(1463,100059182276637),(1464,2535600816102142132265419658395682),(1465,11806479223652149010464),(1466,114859759342597480827494432),(1467,125359158263965),(1468,1026939476256555165),(1469,9150404814659709632569),(1470,13651153631026661310546),(1471,837766299459616934),(1472,1044962122311000233),(1473,842273196279382070),(1474,8117409665079062012051),(1475,128108541165735),(1476,1040428282691272873),(1477,1085497266528559277),(1478,117659959222411),(1479,614091105752709613889171071176),(1480,544755278406032920444406988938),(1481,10738147409),(1482,35063091988392191936053318),(1483,972895730300936330),(1484,968374537145409671),(1485,31133344984174526239809553),(1486,38687655585709916623675414),(1487,1089990971020722311),(1488,98416425255046),(1489,69521315270132641979064454),(1490,66499000698578074529382538),(1491,1040432681274695830),(1492,8523413684433464967302),(1493,11806425166162566520849),(1494,118210050654355),(1495,19948973322278186973741062),(1496,1089970077414260850),(1497,284758551638698843234070356047),(1498,1040455773166624934),(1499,69823804979453883109982342),(1500,14698111110),(1502,1117005965339385943),(1503,1794072),(1504,108208048433037489554079782),(1505,14698332214),(1506,12214550582),(1507,1878064824006098994),(1508,125908511481958),(1509,1035930172567969831),(1510,15369633904),(1511,8892393611251523592342),(1512,128107534688406),(1513,32342566145363964701524006),(1514,1121530462130905270),(1515,100615448510550),(1516,73148498426729119146492050),(1517,15503999111),(1518,113643749973274493660758072),(1520,8707700969084058984465),(1521,995413729444282515),(1522,102266662387880),(1523,101167352037514),(1524,133056410730662),(1525,1121528813870399654),(1526,111829881547431942942285874),(1527,25577393810342749760629556947743772732714110763015),(1528,8412710711890353062045),(1529,8412526042313250930856),(1530,8928787148157150437485),(1531,1135039612819210412),(1532,133605294260319),(1533,119852807692343),(1534,12148138130),(1535,96218744242314),(1536,126457730105511),(1537,8523413693231168536710),(1538,101716571013289),(1539,19109822912278910582534009236425588762),(1540,100616455323795),(1541,9298248963432396005392),(1542,1135044011469701289),(1543,75264155684704447117074579),(1544,16644989048),(1545,977399329055998120),(1546,69823066965553753869074566),(1547,63143441566232495411131400889119375420),(1548,9298140916629864972444),(1549,12322906976431257542726),(1550,5111781311528574055245325749968988),(1551,810742502202146832),(1552,118208238690451),(1553,1085495068847669424),(1554,923341288442667156),(1555,11745247248),(1556,100065222320144),(1557,6936818040514165268627),(1558,968374534997622918),(1559,9187577545776107536564),(1560,824256600088952967),(1561,125358554357905),(1562,118209782104209),(1563,963870387493060671),(1564,56826413423925238221193367),(1565,8486321992267675230262),(1566,126456051843135),(1567,100066027626524),(1568,26599578134329822517215302),(1569,102816552026166),(1570,6899901989832951775261),(1571,127008962691278),(1572,119858981978175),(1573,138550679928895),(1574,1135028616763613340),(1575,12483657899),(1576,102266997956777),(1577,13577348635934797389872),(1578,9187568539678377894089),(1579,138554640228553),(1580,1085492869287575764),(1581,9335174027362191507637),(1582,1508763056686776390),(1583,4908912642396202648349303235002568),(1584,1117024664621359272),(1585,131957033476281),(1586,9187528014429429596364),(1587,34760011924705551143452694),(1588,136351924822103),(1589,1117024664621293736),(1590,9150242661980829327447),(1591,76171477306276164662591656),(1592,995415928669397190),(1593,4908912641489139218137072927146134),(1594,1080981022584717456),(1596,2353044272575195520487022754652223),(1597,120407731691654),(1598,1134975281925840971),(1599,1117010369157464159),(1600,96768768655499),(1601,8929061902373466046630),(1602,73146875099735434166681735),(1603,102815545647238),(1604,117659958689855),(1605,1026938926500774048),(1606,1026942225773961431),(1607,8154438261760695328822),(1608,37783211921947516662448157),(1609,299615645461923304932227940377),(1610,13208386729564038815782),(1611,128106460790951),(1612,1067455378080784550),(1613,15385147569556775731260),(1614,1135039609061081193),(1615,103916131229846),(1616,69521167655635010467184703),(1617,16175112368),(1618,31133086873891927057096778),(1619,9298194954321929101383),(1620,599232500292500697545736077446),(1621,614091105974070521880817033383),(1622,12349530247),(1623,100616052646035),(1624,75264635363083714307678375),(1625,133602945056915),(1626,10738180177),(1627,8412544060559849750675),(1628,9298276032309361516649),(1629,1080981022718935184),(1630,1121530463808970936),(1631,828762948495360138),(1632,1121523862846480534),(1633,9150675058121249792105),(1634,1117019159009247337),(1635,1116991675178483832),(1636,9298249001915302977622),(1637,13355924648408021327914),(1638,118209782366271),(1639,1094498968359288949),(1640,9150688575523980214422),(1641,13651113095330339184727),(1642,1026942225639727261),(1643,1035947774887903327),(1644,1135043461781430389),(1645,8929061902373466005673),(1646,124806650757288),(1647,74962256293718160435437736),(1648,8412557571359201657000),(1649,1026919682631073959),(1650,1135041812513841332),(1651,8929151952371149840465),(1652,9298249016208954138736),(1653,9150566931049000927325),(1654,8929206002164486258781),(1655,30225912776724953459679272),(1656,9150675031733708955702),(1657,1117010367546597430),(1658,108203325485551235583762502),(1659,41875732793879927379801613684080050376),(1660,113643749955257346237980728),(1661,11843372707404541722672),(1662,6899906541816393212043),(1663,68915671629080378624770198),(1664,136903225057464),(1665,9298262511619103187123),(1666,75264524642109965081100456),(1667,968375087236792467),(1668,1040432681274720431),(1669,132506722099376),(1670,9298280542513306992820),(1671,1040449723772100783),(1672,8523413693229088161926),(1673,8929264580849573486767),(1674,1139536062131306664),(1675,4722776353871411855422),(1676,1139536064883122383),(1677,73148498570861350457376847),(1678,1990680),(1679,933912),(1680,8486484121854260568154),(1681,102266795712559),(1682,1139536064547455136),(1683,1035926881885814886),(1684,9150620988537844391975),(1685,1094495120404390089),(1686,5030639288877022623496438497558675),(1687,10738679943),(1688,96718788444594050401951776),(1689,16711983320),(1690,12323460919185893883983),(1691,16644964481),(1692,842274297670393994),(1693,102816686727343),(1694,6863017558368784269427),(1695,1010195646232350740450671951938),(1696,7896048723000072126550),(1697,1914089222441812010),(1698,1040455773099507878),(1699,6752310067930112016470),(1700,7896048721899419648086),(1701,76171514199765414411894955),(1702,8892294512816187367510),(1703,1117012018962522312),(1704,1026939473034977425),(1705,1657386792259280913),(1706,117653515804689),(1707,117653515804701),(1708,117658213859361),(1709,9187573055923462897873),(1710,1121528813668868272),(1711,1121528813669023904),(1712,891425031574052344718489354278),(1713,9187564041575570415776),(1714,1121521665501135008),(1715,9187505490932324892829),(1716,1121521665500774557),(1717,549957784193497929607120731413282958934050),(1718,16175038609),(1719,316947410622438425180424880170),(1720,487304290122605574901487157182466651111458),(1721,103916131229862),(1722,990912324880195659),(1723,1121521666306441376),(1724,1121521666105155729),(1725,9187564041576710930589),(1726,9298248970029465772060),(1727,9150521906047507890285),(1728,1540348726613663766),(1729,108202661326189092844003375),(1730,1121528813870096557),(1731,9298262516566905512115),(1732,100065222270992),(1733,11677458456),(1734,4169387533112218869792),(1735,1116992772810154000),(1736,828762946549137542),(1737,1135039057962598461),(1738,8043356927472504954942),(1739,8929264565456276480169),(1740,1693423836756484184),(1741,1085497268139008167),(1742,6491118844266153752435397476343840),(1743,1121528813870317752),(1744,1139547609419653304),(1745,4464621024276342235168),(1746,1080977168656080974),(1747,564566249851307184059699069068),(1748,1117005962520502327),(1749,1117005969499996217),(1750,1080962878159519856),(1751,37783212016547851070570576),(1752,9335174030110903369933),(1753,108203104088588605979025455),(1754,931005871798895127404382863416),(1755,981883686357368922),(1756,1135039061318017102),(1757,940910601038889697840082829372),(1758,7707939646129764596837884078243900),(1759,69521167673662056447795350),(1760,69823804979456082334638231),(1761,72846304009446391815987376),(1762,8043708226386321326109),(1763,1022435325195247754),(1764,9298244507668705943771),(1765,343045836833112708383660386748562493915192),(1766,4908915117671781285194056430911626),(1767,127008962789574),(1768,1040450275608486038),(1769,8486430081957669707854),(1770,9298244507665215881385),(1771,316950433269073898224575283262),(1772,1040432681274458250),(1773,1080983771161690207),(1774,100616790794378),(1775,12618662935181008764995),(1776,1067478468093370536),(1777,118209849516192),(1779,16309207126),(1780,139102919524560),(1781,846779545692618803),(1782,1117010369292337312),(1783,74962256217145972794589328),(1784,13577641376507981594672),(1785,136353804664921),(1786,981886983818158173),(1787,8117553800061904306330),(1788,120960977617035),(1789,1085492869354709201),(1790,8597020504648110669993),(1791,6937153602757642903437406078885910),(1792,9150566962940408881312),(1793,111225787635561995961163824),(1794,12322934004626561294353),(1795,69823804974949731310583942),(1796,139102919458976),(1797,842273747645841542),(1798,16644792440),(1799,1035945570160394329),(1800,13651540937845836177511),(1801,16980066394),(1802,968376736571383955),(1803,118209782218815),(1804,1085468127255666827),(1805,1094492919300546707),(1806,36574175471422334178689049),(1807,102816619479187),(1808,824245053807550609),(1809,69521167570066619963170950),(1810,1080960127635341424),(1811,72542449087924266349936752),(1812,131953073193023),(1813,842270998262923325),(1814,8929174493463661822102),(1815,16980508784),(1816,842258351731556380),(1817,133049028067385),(1818,569508639874179046496250413171),(1819,986406528176316550),(1820,1116995522328051832),(1821,1116972981668593784),(1822,6937183316948720518830955654995990),(1823,117660294545494),(1824,126456387567718),(1825,74962293182692814099144904),(1826,74962293182698311858643142),(1827,626472622171585122908306514120),(1828,1085468127255675049),(1829,1035930176594993251),(1830,13691871407),(1831,1085493415955988624),(1832,118211594076249),(1833,981863889979957264),(1834,117661570121823),(1835,9187505489833484738763),(1837,120410886226015),(1840,5111781275860576331588214324592672),(1841,309521584070535899066340212765),(1842,5111766439320041612106800124330016),(1843,41875590641199219943498240529889869856),(1844,1139536064547520712),(1845,8966144558749409992854),(1847,96720928406546229053816864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf361fd83ff14f9 0x13c63888481165d 0x1c4654384810e7d 0x1cfe1b884010799) (w 0xb844c7833f0e21 0xc3c59748579c8a 0x2654278ca8f09e2 0xedc1ab841b12ca)) (q (w 0x29e42c18a870902 0x23fe06483710722 0xd9a496c5850f45 0xafc543436791fe) (w 0xbd672283b705ea 0x1c744eac26115b1 0x29e601787e11576 0x3241b8839105e9))) (q (q (w 0x260217ac36711fe 0xc7c03289b30bee 0xdc41c88995151e 0xbd447f88cd0192) (w 0x259458182948bef 0xdc41c8858d0bee 0xd9c47f8bf90192 0xe441e942f585ea)) (q (w 0x14521b3c2f5017e 0x39a21e9c4810906 0x17de1b883d30e7e 0x49c711855f0b19) (w 0x11bc03289b500ba 0x25ec2fb83670722 0xbd606482f5017e 0x1a121b3c28711a1)))) (q (q (q (w 0x1f7437c871b0a76 0x1e8c22887db0fbe 0x157e2d78109022a 0x157c3d183f51779) (w 0x13fe27f85188abf 0xee44768df91395 0x271c21a839108b2 0x1e8c2af8a228e7f)) (q (w 0xbd42c589c68abf 0x2e8a47fc2f51caa 0xc241794a238172 0x16c2c58bd8956f) (w 0x25e4511839d11c6 0xbd447f8391017e 0x1e8422787a4873b 0x200422787de9577))) (q (q (w 0xbd41ce8aba95db 0x23440e48e2a962f 0x18d47118b0f0412 0x2c5c2c482270202) (w 0x4244e0826114fa 0xfbc1fd83ff07be 0x28e422d84610cb6 0x2fc4bc80c90b5e)) (q (w 0xe744dc88ff0722 0x168c5e74b1785ea 0x31341794b3f917a 0x2e8e23183eb022a) (w 0x10041ff8b8f1321 0x26e458b8b3f1746 0x3241c880bf073a 0x26e21cec8ff05ea))))) (q (q (q (q (w 0x11644c881070842 0xbcc05f897907d6 0x23fc1ce837b06ea 0x3261c880c905ea) (w 0xc8c17ac03b0845 0x4b40718b3c8647 0xc8e1718d4f0646 0xc8c1cecdcf1691)) (q (w 0x23fe0df876a8843 0x504157861110a6 0xe9c5228e2d049a 0x25ac08181010846) (w 0x16bc2d58e5700ca 0x10142c581170212 0xe4422d84610842 0x1ea4064858708da))) (q (q (w 0x98446344218b16 0x1ecc36886f5162f 0x10242518b150282 0x25941c885ab0646) (w 0x11b42c58d131ada 0x3242c1868b0b0e 0xc8e21084610212 0x12ec28d81af03dd)) (q (w 0x11b4505832314d6 0x35b42c585871a26 0xb2a191c0c90842 0x106c1ab82e30f52) (w 0x10d421b80c90b16 0x65c3f443238646 0x1e8c36b858503c6 0x42408a81170e3a)))) (q (q (q (w 0x1e8a0cbc02f0fc2 0x10864d98b5f01c2 0xbc1c8819700ba 0x13dc0f749b38646) (w 0x12ec4ca851b112a 0x282c53c87ef14d6 0x161423687ed115e 0xfbc4ef87a30b12)) (q (w 0x324466845b1ada 0xc8c01789b30fd6 0x332464888ae94f3 0x1e8c13085890b0a) (w 0x42408a89df0e3a 0x380459ec02f0b5e 0x1094191802f0fde 0x168c5434b4994f2))) (q (q (w 0x29ac25d8b8f867e 0x26cc3f58a791692 0xc8e0648323005e 0xc8c4d9ce5b138d) (w 0x2e5c0948bb48647 0x2ad253cc2e9168a 0x2ad623681291b8e 0xfb40f789971489)) (q (w 0x370c03a8123016a 0x2a745da8a0b02be 0x2c9418e8ab510de 0x29e420083ff1322) (w 0x2f2445d82e9007e 0xc8c06484870722 0x343c6288cde956b 0xf7c211803f00ce)))))) (q (q (q (q (q (w 0x161c2c5846d073a 0x2fc083811708b6 0x32455a83231c6e 0x11544d04b498722) (w 0x2fc71b81071692 0x2bfa4d0c3230722 0xb2c17284c11072 0x28e421c8437086a)) (q (w 0x3244d084011a66 0xd8436c49a18646 0x16bc0df4b49889e 0x1dbc22787729747) (w 0x25ac0a08ba31777 0x15bc25288950936 0x184430a88531096 0x2ef623680c90b56))) (q (q (w 0x2aea5e7ce530da9 0x21445de8bdf8b12 0x45c4e08261179e 0x116c23083ef0212) (w 0xc8c51c865b1bb6 0x92a5decab51342 0xea40088095182a 0x11541f483bb182b)) (q (w 0x2fc0648391022e 0x2ef41918ab51342 0x2eb40af8b6698ef 0xec45e88e31812) (w 0x31dc231810707fe 0x268405f89b90722 0x2ef40648323156a 0x268655a89a117be)))) (q (q (q (w 0x41c049803b1265 0x1c6c227871e8127 0x16246fa859c96cf 0x184c31a88e1177b) (w 0x2d9c14389fb11a2 0x2aac26f84f315da 0x16ac32d89c104c2 0x42451c8ab50b5e)) (q (w 0x116c4c883ef022a 0x26841e98323153a 0x18644fd86c698ef 0x15bc73386a5118e) (w 0x1bd26a7c5af0b56 0x1ecc3da8d4f04c2 0xf7c0a08499094a 0x44190805b15e6))) (q (q (w 0x4246b68a39017e 0x116c4c883ef022a 0x162c2c183d3153a 0x2684064858708da) (w 0xc8c1c88c771c6e 0x92c10e8c129a9f 0x353c033815f1a1e 0x31dc2c3846d1416)) (q (w 0x2ad41c88d6d08b6 0x26840648323017e 0x18d413089269827 0xb9c58082870cb6) (w 0x42408a845516ce 0x31de57684250b5e 0x2ad463b8b4b0b19 0x304c05f8b3f1b92))))) (q (q (q (q (w 0x32419189a107a6 0x14d424a824a956b 0x125a5a5c3e907d6 0x11544c88de30886) (w 0x16245028ab31696 0x2fc6098b3f156a 0x268406483d30646 0x268621c8dc88647)) (q (w 0x29a40bf8dc10af9 0x23244c88a94956b 0x316259fc4871792 0x173c47f4c139c9e) (w 0x2c5c3bd48ff8b5e 0x1a244be87050dc2 0x1ebc4b587b311fe 0x12543da8b0b1826))) (q (q (w 0x162c579814102b6 0x238c1ca805b0b06 0x115c2f383eb07d2 0x41c03b810908b2) (w 0xc8c1ac83911c6e 0x248a03bc0c9017e 0x91c28b8895132e 0x7dc23384df094a)) (q (w 0x251429285990ad6 0x1ff435c88e11096 0x10bc30886130c2a 0x18d4130892713f6) (w 0xef41438a510cb6 0xfa45b389c1070a 0x2a744c88109022a 0x16ac1ba83811376)))) (q (q (q (w 0x32405f83230b5e 0x125603b8aed1372 0xec0af8c091265 0x11646198107168e) (w 0x2fc191839107f6 0x30522f3c9b90192 0x125422f811718ea 0x179c1f483230722)) (q (w 0x125606480bf00ee 0x1eca049c3910125 0xef458a8a51162e 0x373400883a91976) (w 0x1614716814102be 0x270408485ab092a 0xfa40498117179e 0x2fc03b80c90bce))) (q (q (w 0x179c1f4809308ae 0x1de03b80bf0646 0xda45e482e91331 0x32424380bf00ee) (w 0xbd44e540778646 0x1cfc4768871074e 0x2724191839108b2 0x1f7a049c077138e)) (q (w 0x11444eb871b0b96 0x274c3d184a50976 0x45408b8b09149e 0x162c22f855f08da) (w 0xc8c1ac80c90b06 0x24e0498077138e 0xb2c186830514e1 0x271c0498437086a))))))) (q (q (q (q (q (q (w 0x1dc19180c91392 0xbd65248d968127 0x1cec24ac05d0125 0x23222f3c58b0722) (w 0x108c24c839b0902 0x179c071835106a6 0x324049832308da 0x23b402e88ce86a3)) (q (w 0xe441a88457086a 0xc8c049836906da 0xe4424a842086a3 0xd444f2802f032e) (w 0xc8c049837100ee 0x2aec049c58700ef 0x39aa1a8c0770b12 0xd443d180bf1792))) (q (q (w 0x1dc19184870b12 0x1de0648093005e 0x16bc2d589250b31 0x32618e89908127) (w 0xc8e402891d1019 0x2cdc19a8b4f0a31 0x11b40bf88bb176a 0x2cdc18f8a7886a3)) (q (w 0x7dc66743919176 0x16bc2d582390ad6 0x10862608a1c8737 0x10041ff88150595) (w 0x1a0c4978ace892b 0x206440888151012 0x4f409b813b101a 0xc142298c708bcf)))) (q (q (q (w 0x1a0e21a84370596 0x201440484a71b5d 0x203440c881519b2 0x132c20d8b288e7f) (w 0x1cc639884f08997 0x21c645d8333166d 0xb8445e485790ae 0x23fe2d5893085c3)) (q (w 0x26b248eccf71359 0x24961dd83c514d2 0x1e12497cbb90845 0x39943d9493180ee) (w 0x1e024a2c1150212 0x251c4a249999cce 0x11841f7858b1262 0x33c434249458b06))) (q (q (w 0x1e743cd87150de6 0x45408480770b5e 0x1c9473188228d0b 0xd9c36349cb903e) (w 0x272c4948c0b0dd2 0x45c08a81090b5e 0x208449486e693a7 0x274e08b810913a6)) (q (w 0x364c46849999332 0x45408485af19d2 0x254c4268e6e943b 0x213608b8109143a) (w 0xd9a4a2c5871289 0xd9e2d78aed0c6a 0x4242d784f31555 0x2d243d04a4988c2))))) (q (q (q (q (w 0x2c5e080846094e3 0x16a426f8a710a15 0x161404b80a30456 0x2eec58b805b1266) (w 0x50411b8ba303ee 0x126c1f183df05de 0x78c23685af10de 0x246c308860310a6)) (q (w 0x12944a98cd70c2e 0x212c2b685390ade 0x29246ed88510c2a 0x264408a8b6706ce) (w 0x2f3c08483fb1372 0x196c2d583ef022e 0x1dc4a289bf128e 0x137c5de4a4988c2))) (q (q (w 0x184c47082871556 0x2d9c2d78aed13f6 0x45408485810b56 0x2d246e24a7188c2) (w 0x2c5e2d5850b0b3a 0x151c58b84e115e1 0x2f3c0f182870a8a 0x2c5e0008bee95e3)) (q (w 0x12c4578858115d9 0x246c2b7856d0966 0x185430b88e11096 0x29c46ed88510c26) (w 0x2d9c5e789471492 0x45c4a289bf0cb6 0x16ac2308109022a 0x2a624a2c3ef00ee)))) (q (q (q (w 0x302c30b836103c6 0x16ac46882ab12c2 0x43c3624a498b5e 0x1dc647878894e3) (w 0x1c4460e89829533 0x41c05283e310b6 0x16ac2c3841f08da 0x115421283ef0b5e)) (q (w 0x125417382570872 0x234220fc3fb086e 0x33643918287021a 0x1fe2388c5af1032) (w 0x3694270885b889e 0x36543db4af19bb6 0x1d52594c5af0b56 0x376a5a3cb711296))) (q (q (w 0xcfc5948b471556 0x167446885470a8a 0xa1c212861311c2 0x27ec30a884b0ade) (w 0x110c5b385af021a 0x26e445e8aed1322 0x196c12b85ab07de 0x251454c82e7083e)) (q (w 0x216e42d87d68a8f 0x29224a2c07716d9 0x16bc14388d117ea 0x1392468c1170212) (w 0x15b449b850b0a7e 0x212c48d84b30962 0xd8430a861710ea 0x1ba43ef81e31756)))))) (q (q (q (q (q (w 0x20ac3b287cb102e 0x16ac50e88d1106a 0x139608b81090b5e 0x13842358085104d) (w 0x180404985e50c6e 0x11ae23c8563094e 0x2fd429d8ce70a0d 0x11aa2f2c5ab0ad6)) (q (w 0xd8467d446b8f86 0x1bac39381e31756 0x1ca4397871b0d8e 0x18de2a3845a8c03) (w 0x249c3b2c10d0e01 0x1c8c2c3828719b2 0x10d421d82cb1032 0x16bc31b8425086e))) (q (q (w 0x302a50ec583128a 0x24c2b189611aa6 0x24e08b81091492 0x18d23a7c8eb0e9d) (w 0x4242d7892717be 0x1dc4df825508c6 0xa1c31b84250cb6 0x39a45768b7916ce)) (q (w 0x151e50e89b90a8e 0x271a31bc1e31185 0x1f7a461c5470b0e 0x162c2af4a1d88a2) (w 0x267c23085830abf 0x230c2a389c9138e 0x230e1fa86f88a8f 0x16244988bcb037d)))) (q (q (q (w 0x1d4c3cb4a498b5e 0x292254cc7150d9e 0x25ac157861110a6 0x215c45d80650e9a) (w 0x16bc2d582c70666 0x2db408b81090a8e 0x2a643ca4b2980ee 0x17c4b588d30f1a)) (q (w 0x14dc0528ba103ee 0xf1442b899b07d2 0x112c23782c90776 0xb9c5b68b29166e) (w 0x42408a811708aa 0x1b1a469c54700ee 0xf4454cc10d0222 0x3ac04885370a72))) (q (q (w 0x11bc083805900ba 0x2ddc45d89a707be 0x28a42128b251206 0xf462c4846305ce) (w 0x22340f180590db9 0x2f2440483d31b5a 0xf4409e81370276 0x234c5b6846307de)) (q (w 0x1ed21e8c54700ee 0xf461e888d38b12 0x16bc0848b6d13f5 0x2db455349a780ee) (w 0x252c35a861905ce 0x2ddc417872d050e 0x205441b882910ae 0x151c03b85af07a2))))) (q (q (q (q (w 0x29221e8c581084a 0x1854429884b1402 0x1b1a500c5ab0c22 0x24c450089a7129e) (w 0x162445d80650e9a 0xfbc2d78aab066a 0x2db408b81150212 0x116c4c8807708c2)) (q (w 0x281a4a7c54707a2 0xba41ce81030a62 0x1fdc4f1881a873b 0x238442587af12a6) (w 0xa1c4d386130c2a 0x1c940f1888c8a63 0x14c439486c70e4e 0x4541f78589073a))) (q (q (w 0x253c03b8b6d022e 0xf4422d84610a8e 0x1d4c5e6439d91a6 0x202440c87230dba) (w 0xe7460845318fea 0x2db408b81150a62 0x160403b83d108c2 0x209c3a987fc873b)) (q (w 0x35f429d8c0b19d2 0x138425388fe87a3 0xa1c6c987270e4a 0xf462d783d1124e) (w 0xd944228151091d 0x214465c84690c22 0x20ac37488311046 0xf4441a88170f3a)))) (q (q (q (w 0x109442b82e702fe 0x42423683cb068a 0x1dc5b68117022a 0x399c4e98684911b) (w 0xe742a385af00ca 0x1dc5b681150212 0x223422d835107de 0x22361ce854700ee)) (q (w 0x22c432986b10cf9 0x16345d686250c46 0x215c5928a2700ba 0x118c2308351084a) (w 0xe742a38077111a 0x137c1a8898e90af 0x184c41788e10b3a 0x251c14389a70ea6))) (q (q (w 0x45c3968ceb0dce 0xe742a385ab022a 0x20dc03b879b0ffe 0x19a2446c8571052) (w 0x1ecc5d68a2700ba 0x22342318461164a 0x14c242bc54710ae 0x1e4408a8117128e)) (q (w 0xf4c2f3453180ee 0x118421282e704ae 0x20543c88b370a62 0x1dc2d58857058e) (w 0x4aa298c39d0a8e 0x24dc29f861f0296 0x207c3bc84b10966 0x1c943e087510dbe)))))))) (q (q (q (q (q (q (q (w 0x15b44a98d990ade 0xabc30986151096 0x52e2d785ab12d6 0x1c1440d8e1d0ef5) (w 0x12ac0c5414b8296 0x8dc24780a703f2 0x2c5c2348b9d0376 0x1cb437388211a52)) (q (w 0x204c41488330e16 0x17643cd87610f92 0x1e044298603108a 0xabc30886150296) (w 0x2db4717806512d6 0x45c1a883290bee 0xfbc4c88109022a 0x16ac45e8e6908c2))) (q (q (w 0xe742a380770b5e 0x2ac5ce40a78a62 0x1b740f1836502a2 0x16ac08481170e02) (w 0x52e03b879108ea 0x95c0a688610add 0xfbc03282e70eee 0x129c0a5846308c2)) (q (w 0x17dc402880d08d2 0x1e444048811166e 0x14c405382c7102a 0xd1403b85ab073a) (w 0x2cca053c5470796 0x10bc1e84151816e 0x43c39488310ff6 0x1baa1a8c7290dc6)))) (q (q (q (w 0x444383436594e2 0xa1c60b439d8dc6 0x324436345318b56 0x17662d78c0b0dd2) (w 0x32422f3c0b712e9 0x1e4440c894719b2 0x267c08485870e46 0x116c23184250876)) (q (w 0x29c03b85af1bd2 0x289c1ef892e8bef 0x151c064898306ae 0x2032064c5f7014e) (w 0x11a40a581ef0a36 0xf2c1a2880900ca 0x2a24402813b026e 0x118408b847f0902))) (q (q (w 0x1e442c3841f1022 0x1dc2fb80c9102a 0x1fba053c0a70a8e 0x1094053802f167a) (w 0x1c42064c45b08c6 0x1f9440a83f50b0e 0xb9c0648de9133e 0x116c231811516da)) (q (w 0x2fe2064c0a700ee 0x2b6438e414b814e 0x37b43f7811511b6 0x1f8446580c907de) (w 0xbc0a587ed00ee 0xd54541414b814e 0x52c2c288ae87bf 0x52e053802f0f46))))) (q (q (q (q (w 0x269c374441f8b0e 0x1a94333861904d6 0x2cbc252856f00ca 0x45c08483ef0b56) (w 0x151c0538409058a 0x17de03b8b6d0192 0x1c5c2fb835510dd 0x24bc23681150b16)) (q (w 0x29c20483b900c6 0x151c4cf8461083e 0x21321aac0c90296 0xd5427889cb0b16) (w 0x45408483ef0b5e 0x11845b680c9014e 0x151c4cf841f00ee 0x160c0a58e0d0296))) (q (q (w 0xb24204414b8296 0x29e05380c90296 0x324c4228aad19cd 0x2eac0f184a70c22) (w 0x335c1668a851bb6 0x168c5718a6510b6 0x271c1ff82c10b02 0x113c3fe40c9979e)) (q (w 0x324626414b8fb6 0x27040848115022e 0x196c4a2845b08c6 0x32605389c707fe) (w 0xffc231810312f5 0x2cf21aac0a70192 0xbc1aa87ef084a 0x107c5b0845a883f)))) (q (q (q (w 0x380405380c9057e 0x1702064c0c906aa 0x33a42cd435583c6 0x1b9a20fc8311b26) (w 0x40c0ac444f8bb2 0x116c16182bf082e 0x56605380c907fe 0x105e143853b124d)) (q (w 0x118a278c1e31925 0x56605383ff02b2 0x1fc22a3c5870abd 0x151c064455f943a) (w 0x114438d454782b2 0x160c2a345c18e3a 0x326c30945478192 0xb9a333c9d70bef))) (q (q (w 0x161c064484d821a 0x1fb422887da90af 0x2514426892690c3 0x109421d85c1050e) (w 0x31fc29d80c90b5e 0x215c430846102b2 0x273c0ac855f0a8e 0x151e06480a70a8e)) (q (w 0x364c38e86370e49 0x1b1c08a8109050e 0x18de08b8115050e 0x208c41881e31cc1) (w 0x21be143894a909b 0x3242a38661014d 0x281418486548cc3 0x10e42a380a70586)))))) (q (q (q (q (q (w 0x330c0d246558192 0x14ec6648ce91096 0x18dc15589270c2a 0x2db408485af0b56) (w 0x21343f841a580ee 0x45408485d9034a 0x69603b8b6d022e 0x20bc14385f7134d)) (q (w 0x69441b872d1052 0x10e417386610caa 0x4540ac80c9084a 0xc3c24c41a590ae) (w 0x1a122fbc30708da 0x1942fb85831332 0x215c0d2845b07de 0x151c06480a70b5e))) (q (q (w 0x1dc5b681150212 0x17de4a989ca834b 0x2b9c44b84390e61 0x32405382c30582) (w 0x5660d281590a8e 0x1bbc31bc111002d 0x12742fb841e8cab 0x18540a088e11096)) (q (w 0x399c15788c70c26 0x11b454c896b0bb2 0xc3c183806500b2 0x29c2d785ab07de) (w 0x118c42b81590a8e 0x32421d8425034a 0x32403b8b6d1c1a 0x29e0d2846105ce)))) (q (q (q (w 0x29e05385830191 0x15e41268539124d 0x11443c440c98afe 0x2f7a0acc0770f16) (w 0x2e6c31141a58b0e 0x1d3402e8931002e 0xb9c08b810900ca 0x694175839102a2)) (q (w 0xbc6f3858908aa 0x69451c8de6834b 0x24520d2c0a7005e 0xc1e09e813704ce) (w 0x29920d2c5870349 0x11a424683bb059a 0x2bc45808cd714ba 0x1294576814b10b6))) (q (q (w 0x16744dc89c715fe 0xa1c2d5861311c2 0x27ec3088845084a 0x94c5b385af15da) (w 0x4246268077137e 0x1276173811508aa 0x22f4532830909f1 0x26e44e3849d087a)) (q (w 0x10844cf449d88aa 0x127421c830715fe 0xaaa210c07708aa 0xa1c1298b030cce) (w 0x157c0ac89d1133e 0x16bc2d584210b82 0x115421281150212 0xc1c24e843905ce))))) (q (q (q (q (w 0x354c3cb415980ee 0x29a210c7890d9e 0x2bf20acc1a502b2 0x28e44d9449d8976) (w 0x14620acc0a702b2 0x99c26f81391246 0x14e4470857d0b3a 0xa1c4fd89270c26)) (q (w 0x29c03b85af0b56 0x115421281170212 0x534423826a8a8f 0x1c9438985c188d2) (w 0x16ac36387270e56 0x208c2e087828bb3 0x151c37488351056 0x45408485ab0bb2))) (q (q (w 0x131c58084a5022e 0x29c03b830715fe 0x1c522e0c455034a 0x4542e0879d0a8e) (w 0x1dc1838aff098e 0x151e22a81a5014e 0x14e414381d51525 0x15f43ce87150d9e)) (q (w 0x151c12689e104a6 0x4242d785ab00ca 0xb9c2128117022a 0x5640d28c551cd2) (w 0x115403b80a7060e 0x151c1c8891c8a8f 0x6941758c551cd2 0x29c183845502b2)))) (q (q (q (w 0xccc1ef439180ee 0x313458083df9462 0x11540d281150b0a 0x1e8c0538159060e) (w 0x151e03b802f0722 0xe442a3819713c9 0x267c26084ca832f 0x2cc422a81a515fe)) (q (w 0x10dc21a8077060e 0x29c0ac81970872 0x1ebc43787b4832f 0x27721c8c7170f5a) (w 0x11a4247814d00ca 0x29ac28a89db094a 0x2114470859d09be 0x1d4c308861313ca))) (q (q (w 0x16ac217828713f6 0x1f840ac81090b5e 0x45438e81a50fda 0x94c08b802f0dae) (w 0x28e44ef80771196 0x1fa471f80a7032e 0x65c51c802f0f46 0x5ec60644cb814e)) (q (w 0x341425d849b0a8f 0xf6405786f48b83 0x94c37a43d98c76 0xf6430882af0bb3) (w 0x108c1c285c112d6 0x1e8c16681011262 0x160c2c58a3106ae 0x16ac1838e5700ca))))))) (q (q (q (q (q (q (w 0x45c08480770b5e 0x101c1f78a3902b2 0x11b4053819708b6 0x22aa0acc4cb034a) (w 0x28c455989e503b2 0x178c45787e90fc2 0x1b5c085806513ba 0xb9c2038b2500b2)) (q (w 0x23344e38d670e3a 0x118c200802f08c2 0x267a0cbc0a702b2 0x101c20084611392) (w 0x696053815908c6 0x106c0328aef1461 0x267c23f81370902 0x101c200846100ee))) (q (q (w 0x694053815908c6 0x16bc64840a7832e 0x2aec2c4863502b3 0x10941c08bcf0216) (w 0x2ddc5b388bd15da 0x1dc4df89c104ae 0x65e05389b90cb6 0x24cc0cb80510705)) (q (w 0xb2c1dd8989016e 0x26e422989c71336 0x29620cbc0a70672 0x29c4e3819717be) (w 0x29c1ac84f0832f 0x1a04470886e834b 0x12946ed8af10a0e 0xf1452e857914a2)))) (q (q (q (w 0xb2c5768b670776 0xd642d588bd16ee 0x114c21289b910b6 0x271c0cb80a70672) (w 0x15e429783e687b3 0x296420dc30d060a 0x29c229819707b2 0x5e40374197938e)) (q (w 0x36dc109812b00df 0x145c30f81cd03ce 0x12943dd8749111e 0x139c27483f9085e) (w 0xdbc2b584df08f6 0x52c31a853106ce 0x2f3c1ac85ab17be 0x26e44dd83ad0702))) (q (q (w 0xa1c4e08109014e 0x5e608a8b6715da 0x231c494866b0285 0x139c1fc87bb0c3e) (w 0xd9c568856b08f6 0x16240a586350a62 0x5e45dd81d51576 0x185c470884b0ba6)) (q (w 0x2bb44d386130c2a 0x140432d85af0b56 0x26ec1d68381179e 0x2d9c08480a71372) (w 0x26fc4a389c1022a 0x161455d414380ee 0x271c54e814302f3 0x33ec5d541439372))))) (q (q (q (q (w 0x2f3c4a3836783c6 0x29c1ac81171382 0xd9a1ecc077137e 0x2f3c1b3c0a706b2) (w 0x95c22f83fb1866 0x26fc4dc89c7014e 0x2bb41ec89c100ee 0x65c0a18ddb0cb6)) (q (w 0x24ca0a1c17910b6 0x5e64e380b7017a 0x10042a7839714b9 0x155c133857e87b3) (w 0x132e5288a470976 0xfac5dd8c8102f1 0x123c1668141029a 0x15e42528513091a))) (q (q (w 0x335c52e8469077a 0xf64236814b0996 0x18446ed88451376 0x29c2d789fb06ce) (w 0x2d9c08489b910b6 0x94c08b8bcf022a 0x50c4e0840108be 0x1dc4df89c7032e)) (q (w 0x13c650b85a882f3 0x1dc4dd855317aa 0x11b45234507814e 0x316c13385810a63) (w 0x12942bf83830676 0x45c5e781e310ea 0x94c05383590212 0x141c6ed89bf1382)))) (q (q (q (w 0x16bc4dc817915da 0x271c200845f0b56 0x155e03b81970286 0x155c66b8e1114b9) (w 0x129435c85790a72 0x78c5d588750c22 0x16040a585071bb6 0x2f3c129817915da)) (q (w 0x117c4e08109022e 0x16bc2d581430802 0x216c4e380a706b2 0x65c03b89bf1372) (w 0x16041b38aec8297 0x340452c824d1382 0xdf46ed8bcf0286 0x271c42d814b06f6))) (q (q (w 0x17453c4143814e 0x29c229814b85d6 0xeec1a983e682f3 0x65e05384531192) (w 0x20545e481a51019 0x29c1b88111032e 0x14dc1438954832f 0xf1454c86c7014a)) (q (w 0x23245bb8e6b0776 0x1dc36786dd0dd2 0x141e053836d06e6 0x141a2abc1a51035) (w 0x50c0bc846f032e 0xdc41a8882e82f3 0x65e053814306e6 0x32e41b383d11051)))))) (q (q (q (q (q (w 0x65c22781e310ea 0x16bc2d58b6d1532 0xdcc1b8835900ee 0x1cfc5bb80a70286) (w 0xd640bc846d02fe 0x29c212836d06e2 0x29920bcc2e70286 0x5e421e858106a6)) (q (w 0x5e60a180a708a6 0x65e0538369167d 0x32e41b385571051 0x16bc2d581e310ea) (w 0x1dc5b680a706b2 0x1b7c253839a85cf 0x212c17386cf0dce 0x39bc30886150c06))) (q (q (w 0xdc408485890f5e 0x11bc053814306e6 0x29422f807716da 0x23244c88e6b072e) (w 0x65c0bc80a706d2 0x95c1b343518286 0x202440c880d0dba 0x1dc1a888150f22)) (q (w 0x29c0a1837306e2 0x117c084887486a3 0x1c1c5b684a703c6 0x264438587030d8a) (w 0xd6403b85af0b56 0x29c1b9837106d2 0x50c1a88701032e 0x174329435182f2)))) (q (q (q (w 0xe6e053814306e2 0x19ba173c11105cd 0x302c36f86b1081a 0x1b6436d86e90dca) (w 0x1b9c36486d30dc2 0x11b40bf837305ce 0x29c0a1837106a2 0x179c175839a85cf)) (q (w 0xda4173880d1322 0xb9e053814306e2 0xfec4c883230929 0x5fc1b4835907de) (w 0xc8e053837108da 0x1b1438389470ea5 0x1c3437e87050de6 0xdc403b81150dd6))) (q (q (w 0x117c053814306e6 0x50c1a8832305ce 0xdc43d742e782f2 0x1eca191c0a70286) (w 0xd463d58323094e 0x21d41cdc1e30da1 0xd642d785ab06a2 0x424053814306e6)) (q (w 0x11b40bf85850646 0x2db40a183710b02 0xb9e053807705ce 0x1b7438081110349) (w 0x264424a8bc9101a 0xda4173845f07f6 0x50c053837306e2 0xd9c4ef417982f2))))) (q (q (q (q (w 0x1e8c46582551c7e 0xdc44f287e900ee 0xbc0a183730dae 0xbc0bc87ef014e) (w 0x384072865282f3 0x29c1ac809a834b 0x100469989248137 0x11b40328bb685cf)) (q (w 0x50c1758077032e 0x1baa0cbc1790802 0x21441568253050e 0x16ac4be86890c32) (w 0x78c05383590b5e 0xfa4081845e8647 0x65c4d683bd05ce 0x34cc464837106da))) (q (q (w 0x29c0a181790802 0x4545bb8a1e832f 0x22aa173c0a706da 0xb9c38e81e3021e) (w 0xdcc36b8179119a 0x29c0a1837113ca 0xbc0cb87e10fd2 0xbc0cb87a31c7e)) (q (w 0x1ec45ee87b2805f 0x504425849b094a 0xa1c4d388d50c2a 0x1dc5b681090b56) (w 0x1c5c017858708da 0x162c0528931022a 0x11644dd839507d2 0xba0a1c02f014e)))) (q (q (q (w 0x77c03741798b0e 0x10cc30f866b096a 0x107c1fc83f70ad6 0x212c2e984e519d2) (w 0x184c30a861711c2 0x202c3948707134e 0x16ac0a1882f0f8a 0x2db408a810906b2)) (q (w 0x29c0bc848700ee 0x1be01781170c52 0x11641bd892b1375 0x10cc4ae4143814e) (w 0xfe41fb81590c22 0x139467489a708d2 0x1ca4383882d103a 0x50c41787c51016))) (q (q (w 0xf2c017840b00de 0x1dc5b681150212 0x162c3d6406f82f2 0x145a037c02f00de) (w 0x11a4402849b169e 0xaf435c8639010a 0x10c4219861107f2 0x1c040ac89a70e22)) (q (w 0x20344088cd90e46 0x120c3df88151012 0x11b403784750902 0x42408a8b6d02f2) (w 0xf2c017840b00ee 0xdec4cf8a9c80df 0x43c0ac4085814e 0x10ec61987290dc6))))))))) (q (q (q (q (q (q (q (q (w 0x50e0538425086a 0x9f46c980db01f1 0x30cc19e839d16ae 0x117c1f783fb1322) (w 0x20b412a8ce90286 0x16bc0428797105e 0xbc0bc80a700ee 0x162c3d4406f80de)) (q (w 0x1be017806f010b 0x1bc07cc58b0f69 0xc141f3406f805e 0x56634180a68287) (w 0x13ac270843108d5 0x2344049836f0962 0x424017840b0bca 0x45c08a8601050e))) (q (q (w 0xc8c37340938a02 0x1ec404981979052 0x184435c81090f0a 0x1854425861311c2) (w 0x18044d386171236 0x45c08a807716da 0xf2c017858b0a02 0xd9c384409380de)) (q (w 0x25f215ec6e5104e 0x15b4351891b0736 0x29c1ac85ab0a76 0x1b9c1b3870a85cf) (w 0xb9e03b8b6d05ce 0x30cc1a8c2bd0f5a 0x117c5b683ef07f6 0x29c03b858b02b2)))) (q (q (q (w 0xd9c37a4159805e 0x5e4049815886cf 0xbc2c587b500de 0x14402a874e8127) (w 0xb0c1638383022e 0x29c03785010126 0x1be0178583005e 0x258a049c8b7014d)) (q (w 0xf9c1a7842301fe 0xb2c4c8839507d2 0x24c053836d06d2 0x5e6037802f02b3) (w 0x11a404d80650eed 0x161c5d88a89100a 0x1e44404880d0dba 0x4dc09d8481102a))) (q (q (w 0xdcc0bc813d08fe 0x29c03b806f06e2 0x34ac584406f805e 0x34cc0538439133e) (w 0x132c165409b8802 0x3fc21183310706 0x29c03b8a5d07d2 0x117c08b8d3302b2)) (q (w 0x1eba07fc4010136 0x34cc4dd81598b16 0x29c58480ff072a 0x1004017858708da) (w 0xc8c393417980de 0x162c49886d10b96 0x45c08a810906b2 0x34cc4ce84a508be))))) (q (q (q (q (w 0x29c58480ff072a 0xbc04d858708da 0xcc60bc806f0802 0x1c340f1825310e9) (w 0x5e4198879d0dd2 0x3fc1ca899d094a 0x1dc2d785ab1612 0x11b469980a706b2)) (q (w 0x117c08b81090b0e 0x1bc200802f0136 0xd52037c02f0b06 0x374c526409b850e) (w 0x1e8c24c853b08a2 0x161c2c5846d10c2 0x13844cf8305061a 0x10d44e489bb13ae))) (q (q (w 0x1bc4e884390abe 0x29c1ac8425005e 0xb2a07fc06f18fe 0x21445b4179901a) (w 0x29c01780ff0663 0xd3e03789b281ff 0xbc053837102b1 0xd9c3624355869e)) (q (w 0x16ac29d89a30e0a 0x1854425806f0f46 0x1dc5b681091cde 0x29c1a7837306aa) (w 0xd9c0cb879a86cf 0x29c1a78373057a 0xbc2c5858706aa 0x1dc5b681150212)))) (q (q (q (w 0x65e017858b0f6a 0x29c1a7837306a1 0x162c2c3825506aa 0x65c22f83ef005e) (w 0xb9c3cc42bd81fe 0xdcc03b82bd0f2a 0x161c1aa80a7069e 0x117c1f7802f0b16)) (q (w 0x162c3d980ff032e 0xbc2c587b5005e 0x395207fc02f0b06 0xc8c3d6406f80de) (w 0x1e1408a81090da2 0xdc43d787b500ee 0x287c053806f06e6 0x1dc183806f0126))) (q (q (w 0xbc2c580ff005e 0x1eca017c02f0b06 0x404231406f9536 0x3ac05b8be280ef) (w 0x2f439d40939832 0xfac01188ce814f 0x10fc06a80a71116 0x24e19c84570126)) (q (w 0x1be017806f0f09 0xd92075c1d50da1 0x75c3d740ff9532 0x1bd40868716832f) (w 0x160401d8092857b 0x216201dc0770b12 0x16cc4184077805e 0x104c40040938b72)))))) (q (q (q (q (q (w 0x29a173c82b0fbe 0x16dc42140a7816e 0x1d0c3a5867d1162 0xfac1c283a10046) (w 0x160443f80a707d2 0x261447140a78b12 0x109405380bf165a 0x1c5c2db8ac8814f)) (q (w 0x16040848b6d0f6a 0xc8e017858910fe 0x1ed438b87530f5d 0xd3e3d287ad0da2) (w 0x25ba191c0bf0645 0x1be03781cd0a32 0x6fc049885315ad 0x9340a087b312de))) (q (q (w 0x2d2c123824b140a 0x112c1638a3d00de 0x14d4179874d1102 0xfa41f5805b0776) (w 0x14400585890646 0x115c0848581189a 0x1ed4424871680df 0x112c51e8519039a)) (q (w 0x4242c08c4d07b2 0x21fc053806f08ae 0xd3a191c02f0b12 0xc8c3c285d900a2) (w 0xc8e05385810b12 0x14bc1798b4b0af1 0xc8c05f83e907d6 0x3134053800b00de)))) (q (q (q (w 0x16cc318406f8b02 0x1ed43d087b30696 0xf641f38d23059a 0xe0c05f83bb0e9a) (w 0x41c60c805b06b2 0x313403784631386 0x29c02885890b02 0x26ea037c02f0076)) (q (w 0x37c43d743238f52 0x1afc48d896f0f6a 0x1dac69187b30126 0xc8c1c1841b005e) (w 0x41c02d8359017e 0x45421f844308c6 0xec053805100de 0x146201dc5890b02))) (q (q (w 0x8c51f406f9932 0x2fc1f582f3014f 0xc8e24b8de285e7 0xd3e209802f0ec5) (w 0xd4637e810d0e3d 0x7341918a9b0f09 0x21042c08919131e 0xaf420087b308aa)) (q (w 0x264419f83ff16ee 0xc8e01785890f52 0x18644fd8e1710fd 0x98419183910d6a) (w 0x1ecc37a82bd0e2e 0x10041ff845516ee 0x16043da87a9084a 0x229a01dc03b0b12))))) (q (q (q (q (w 0x2942191cb77022a 0xce444343558aa2 0xd9e2638a3486cb 0x26b21c8c02f1589) (w 0xc5c323439b9a66 0xf662538d5287a3 0x1ffa206c5bb0fb9 0x75c154441b8b76)) (q (w 0x20a42dc8824883f 0x10ce1ff88bc8863 0x20da227cb6d055d 0x1b12228c5b70b76) (w 0x43408786ef00a2 0x195c0288a9888af 0x3fa22bc4570dd6 0x2eb422b846b80aa))) (q (q (w 0x11d630687de88af 0x34c224bc3bb14bd 0x16dc40044b58536 0x26e1b0809a89cb) (w 0x2b32283c1331ba9 0xbc1f483eb070a 0xbbc0b084a28a5f 0xbbe2db896c82c3)) (q (w 0xe6a29ac1910249 0xbc35e439b878a 0xdf408b84628aaf 0x16ae0178a9a8abf) (w 0x115a2d7c7650e45 0xbc4f944578212 0xc5c53f840e8b97 0xe9412345d3805e)))) (q (q (q (w 0x28b424b8c5e874b 0x25843ee44978076 0x2ddc66a8ae28bc7 0x2e6405c81248bcb) (w 0xbc1ea45e78496 0x1046017841087ab 0xf6a207c02f081d 0xbc1ee43db805e)) (q (w 0xf5e01783d687bb 0xd2220ac02f0829 0xbc1a54349805e 0xd1e01783468697) (w 0x21221a6c02f0699 0xbc2e845f7805e 0x180601789f08ba3 0x217a301c02f1441))) (q (q (w 0xbc2d8460d805e 0x18560178a0e8b63 0x1afa314c02f10f5 0xbc3af4631805e) (w 0x18e60178ac08c6b 0x7f231dc02f14e5 0xbc33a41fd805e 0x19860178a968cb7)) (q (w 0x2c32333c02f10cd 0xbc435466f805e 0x1a060178a248ceb 0x2842341c02f1425) (w 0xbc5334685805e 0x1ac601786b68d47 0x17e235ac02f1add 0xbc6d145f9805e))))))) (q (q (q (q (q (q (w 0x1af60178d8c8d6f 0x254235fc02f1b95 0xbc6eb46c9805e 0x1b760178dfe8db7) (w 0x3602388c02f10d1 0xbc50c4731805e 0xbe0178e3c8e7f 0x14645188335064d)) (q (w 0x29ac518474986e2 0x16143d8474d867e 0x1d7e2db88350e9f 0xf6a24bc99f092d) (w 0x16dc3f847638c86 0x208c35083d48ecb 0xf4c72b46a1994e 0x1dde2008371151e))) (q (q (w 0xf5a3dfc5b70f39 0x1c322e6c5ad0b9a 0x16dc41148058b6e 0xe961d28536908b) (w 0x2062423c47f1375 0x16dc3da48498b6e 0x1604428c589109b 0x215e62e834c90a7)) (q (w 0x16dc3ef485985aa 0x217e429875e90b7 0x1d7a0f9c1f30a39 0x16dc415485190a2) (w 0x26c459d83e690c3 0x2ec17b8a2e90cf 0x2bc2e642f7817e 0x21a64cf845a8b9b)))) (q (q (q (w 0x15f2435c02102d1 0x2e1c0e5487588b2 0xc5c69a87e890f7 0x1fdc45f87e0910f) (w 0xf861f0845a9117 0x112e62c83650895 0x3392446c01f173d 0x223e5288d9f0452)) (q (w 0x1792455c43914b1 0x8a413345e58876 0x12ec2a38040915f 0x132e23684ca8a8f) (w 0x1b0a45bc3751b61 0x2fc1f483bb00ca 0x7341bf81fc8d87 0xab425a82ab049a))) (q (q (w 0x58c1768be8918f 0x232e2c587b085db 0x341a466c91908c5 0x2e448848d18406) (w 0x23564d4850891a7 0x15fc2be84c51621 0xf8e1f1857e91b7 0x20d447fc2870e55)) (q (w 0x24965e884cc923b 0x2e2a493c1e30dc9 0x154c528492989ea 0x29ac0d789fe9257) (w 0x343568978925f 0x36408981069263 0x12de0bb84b69267 0x173c6ce49378a12))))) (q (q (q (q (w 0x14431249458c32 0x238430a494f80aa 0x254e30c85b092a3 0x255614d80570efd) (w 0x1c2408880570dc9 0x35b448c832292bb 0x1dfc0eb882d0702 0x1b9440881cd12ba)) (q (w 0x1c24086872b0222 0x6f40c3827a8647 0x364499894f011a 0x2314154827d0f62) (w 0x255403b86310c22 0x444372810d0e56 0x20cc13085b70e12 0x10fc6198d6912bb))) (q (q (w 0x44437281091022 0x2586384810d0e56 0x258422f899512b9 0x1b9455081091022) (w 0x1c24086872b0222 0x9f426f85a892bb 0x184433f82a90a16 0x16f4419807704c2)) (q (w 0xd6461983c1132a 0x35b4230845f105a 0x20444ae8835088a 0x1b9455089550212) (w 0x1c24086872b0222 0x1114147807a8783 0xf0402b81fc80f7 0x44437289550646)))) (q (q (q (w 0xa6c35e428f8e12 0xf064a982a88647 0x24d225ac2870969 0x1d5c4da46bd822a) (w 0x57410481228eaf 0x268a4aac249048e 0x18fe4c3853b0c7e 0x14ac29282170bf9)) (q (w 0x22fc46c832e8bfb 0x25761b8892e91b3 0x25861d180a3012d 0x17ba4b1c3170d95) (w 0x22824b6c19d042e 0xe2c2e549799c2e 0x25ee1c584148b97 0x2bf24c2c469158d))) (q (q (w 0x266625d898988da 0x26541ba81151ad1 0x266e177884908a2 0x1efc0fb82530b99) (w 0x69c12481ab04f6 0x194600810303de 0x20141f780cf0f6a 0x146453584551ada)) (q (w 0x2cbc2638577066a 0x13941c5899506ea 0x10043b288491cae 0x69e22882ef10a2) (w 0x51405482170315 0x25c4292852b03fa 0x1a3c032848f09ba 0xb6c43289570c12)))))) (q (q (q (q (q (w 0x1054479864d0c96 0x23e41c58469034e 0x20ac59784e5094a 0x21442d683131cae) (w 0x10043b283ef0a02 0x11444ca8375100a 0xbbc40b87cb1092 0x248c5ad81ee828b)) (q (w 0x19425d895d13fe 0x11546b681451462 0x101c20088510a3e 0x2124228899506ea) (w 0xccc3a6414585de 0x101c200814515ce 0x11444ca8375080a 0x20aa0a2c2ef1092))) (q (q (w 0x208c25286a108d2 0x139453585150716 0xfbc4288983067e 0xdd42008765080e) (w 0xbbc4248451132a 0x16c0f741a7828a 0x131c0d680790096 0x118428a85190686)) (q (w 0x2124228899506ea 0x3e4272404b85de 0x137c428882b0cf6 0x114420087650096) (w 0x216c1f781a71046 0x147c4cc899b028a 0x114420082ef10a2 0x129442c404b828a)))) (q (q (q (w 0x214441584690a2a 0x29ac411831310b6 0x26541ba804b066a 0x10043b282ef1092) (w 0x2f9a025c14508a2 0xc7c03185771632 0xdd403289b1165e 0x12e2db804a80f3)) (q (w 0x12c4248aff12c9 0x114417788510a3e 0x2c041b883de81f3 0x13144cf88510a3e) (w 0x2594424845101f2 0x218207cc04b05de 0x267c272838b130a 0x1d9450284a5098a))) (q (q (w 0x211421280f910b6 0x147c424845b1602 0x1144177804b10a2 0x69e0df81fc828b) (w 0xb3416a8a771089 0x216c3b2845105de 0x162c42642db81f2 0x306a19fc4e5066b)) (q (w 0xcd4272838b157e 0x1d9402585790a72 0x11a416d835910b6 0x147c2368a61108a) (w 0x218407c814506f6 0xcd622882ef10a2 0x198c3198c1b067d 0x216c19a84a5091a))))) (q (q (q (q (w 0x211423482db06b2 0xdec28f846d14c2 0x214443080f9028a 0x2eba07cc45105de) (w 0x20c10b82d9029e 0x123c01a847b033a 0x1494295848d107a 0x25fc20a8ccb09ae)) (q (w 0x18bc3248671127a 0xd2418b84690c5a 0x211442d8359062e 0x12941ca84e5070a) (w 0x2c0c52e83bd0af2 0x26ec1b888510a3e 0x114407c884905de 0x132a041c8610096))) (q (q (w 0x20c44783e9017e 0x12c07c88510a3e 0xbbc42489bb08a2 0x4c402f81fc8107) (w 0x2dc3df82670c0e 0x21144cf85ad0d86 0xbac57f84c7094a 0x2c0424b8867059a)) (q (w 0x214428f8b031092 0xeec1f480a505de 0x116c1e2857d049a 0x12c22880f90106) (w 0x4e4032892280bf 0x7ba0a2c26700ea 0x15f42ae813900ca 0x1b0c0a2407580ea)))) (q (q (q (w 0x267c02f844b00ea 0x2c0424b846316f2 0x20c22d8aff098e 0x147c07c8b031092) (w 0xbbc228804b10a2 0xc7c2d083428097 0x25941e98d1880bf 0x259203ac04b06e2)) (q (w 0x194a041cd331a32 0xbac1ab803f0b7a 0x23241f383eb011e 0x116c1708d371a66) (w 0x1d469b8d331192 0x4e427e408f8096 0x11b455a826717aa 0x15f4534839713da))) (q (q (w 0x12c5828dd10aa6 0x1d604780751a6e 0x1d2047c92903dd 0x16045f440f98802) (w 0x21cc2d44145838e 0x7bc2c081391252 0x146428a84bf028a 0x22f416582e909e6)) (q (w 0xfec1ff83d314fa 0x1d407c8d3706e2 0x16ec3d940758096 0x2a144ac8e4481f3) (w 0x10e41b883d3117a 0x5160258d3712ca 0x5120a7c5bb1065 0x34dc02589650b46)))))))) (q (q (q (q (q (w 0x5e62de8178828b 0xf4a16dc5530af1 0x72c0fe42e186e2 0x13cc2628a1485df) (w 0xcd628c89ff0a36 0x14442b983df0b51 0xcfe19a84c50976 0x22f407784c50d31)) (q (w 0x12c0a282e112ca 0x5162de8dac81df 0xd0e2bc83091505 0xef62de8e2f0095) (w 0x101c69b40ef81de 0x11562dd882888a3 0x12a23dc5bb198d 0x3bc34384cb8b06))) (q (q (w 0x13f62c280f889cb 0x22dc165455d8096 0xb841b884051462 0x12c03a80ef09ca) (w 0xda40bc45a38aba 0x168c2de8e2e8b6f 0x23c2d445a38096 0xcd428a8571098e)) (q (w 0x1d4025836b09e6 0xc9a047c4cb01de 0x12c69b88151c8e 0x16ec2d184cb09ca) (w 0x2c94032808e864f 0xc9c077899509ca 0x16f40258e2f0b46 0x16da047c5bd179a)))) (q (q (q (w 0x1014047836b86e2 0x23e19384e501de 0x15720a7c581029d 0x132e0778327880a) (w 0x139407780750811 0x16f43d740758996 0x23c0778995116e 0x1d6025858500ea)) (q (w 0x4dc09d83d30289 0xdaa03ac075027a 0x1d4047c4cb09ca 0xb1c360811700eb) (w 0x12c228840502f2 0x22f20a2cd37011e 0x34cc2d084410686 0x160c69b814508b6))) (q (q (w 0x35b4047c08f0096 0x3bc34388bd00ea 0x12c2c1808f05c2 0x23e327841280eb) (w 0xcbc26f88e90c81 0x3be23482d50cf6 0x5041a4865f091d 0x18cc1a441458396)) (q (w 0x5e62348ccb0cee 0x5e2170c99508a9 0x26542064179862e 0x61c0a2434380ea) (w 0x51618b846902f2 0x5e62dd89951041 0x1d7c0a289950835 0x12c2c1858105c2))))) (q (q (q (w 0xdd4651834306b2 0x5e425d80f8828b 0x145c2528585028a 0x3e61ba804b1946) (w 0x2bf462082d502f1 0x1d7c236838b062e 0x160c2c087a30836 0x4f44c882e10b0a)) (q (w 0x1d4025840d08f6 0x5161ba835907de 0x349c18b838b1949 0x160c24e841d1b6e) (w 0x316c49688471152 0x51442f8401080a 0x3e428981e503ce 0xd641f780750096))) (q (q (w 0x120c4ca40f988a6 0x26220a2c37501f2 0x143c0a780750a3e 0x120c02581451322) (w 0x23ea0a7c37501f2 0x5e4429875f0cf6 0x26442c1841b029e 0x137c1a182e1028a)) (w 0xfbc02580f90906 0x4dc72740f986ea 0x51419389ba828b 0x7cc38101f2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048975366),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(18,68915671629080378624761991),(21,3122240455364105195389349438561857214248787978),(22,14429921343),(23,846824135369716858559388114966),(25,2819502548305685706285523610517510),(27,30225912736189258144243752),(29,1094496220117393614),(32,127558852501670),(33,703177750965524787600633831443),(36,56825896815999337094086801),(37,2064513),(47,626471715292653880462520975499),(54,102266796621887),(55,8892267494516890919078),(58,1695873),(59,27717009470),(60,623997044324410707675639759031),(61,76472970621171756927525009),(65,9335174030109896794319),(66,1876187),(71,15827788350986566361114),(73,138554572284025),(76,13651113095330943262770),(77,37783101309053563033591825),(83,14497276039),(100,616564265231213465769540550688),(101,1859699),(117,102264245461039),(118,1360178900847951919),(119,4888575732296960671438803516973135),(124,132505715482753),(126,959370085461631116),(127,10470162465),(143,1378131176279400466),(145,91819019944070),(146,94018043199622),(147,98416089710726),(148,124804368777350),(149,14905419600110310195234),(150,1116993322700849286),(151,95117554827398),(152,99515601338502),(159,194621209362531),(161,972895731106586825),(165,127008090284239),(168,133605160050835),(169,10846928735012546469894),(172,16107921520),(176,1040455773166362759),(178,819750800968704134),(179,1035923583082487942),(180,1035927981128999046),(181,1035927981531652230),(191,74962330121229603585056975),(197,2170465435547780508135207559380998),(198,1342097980676988938),(201,95669055742090),(202,102266125508746),(203,131953877983279),(210,1080966725309087856),(211,1360182749138649126),(233,13577348635934796931113),(245,8892294512816187121750),(248,131953275027600),(249,72846488539933673860284596),(254,11677450286),(255,282280554021248159845097685010),(263,56826413423925238221193362),(264,599232499111769452597506064552),(273,623997044361407791257462661287),(275,968382784086392978),(308,16644513974),(309,11806492698715896414225),(324,307039355139001662269479469084),(327,16241279009),(329,138551150198940),(330,569519219266552935536223912070),(350,12483526689),(365,1139547610493419733),(366,487301631484064890391735115939970007236679),(367,2069053393575331976329668780900358),(371,104581381537576550012780570),(373,118761685901447),(374,1089998117309702279),(375,792727004046147630),(377,8486475169637231820983),(378,8929264587446643253417),(379,38552277366824368913276034599458365584),(383,2329668603827925542803029412029136331589442111276283396130),(387,16711983286),(400,986403780873633931),(401,62126433886240),(407,103367400792108542938767439),(408,121510733422799),(410,626472924402985975673557475504),(415,42041886283446800654808606618464780473),(416,995390085313699978),(419,1504246261309063238),(420,183623811194954),(421,183623811194950),(422,183623744045126),(423,38689574245281106233901082),(424,119857237147681),(426,9187573055923462799541),(434,132505983885488),(435,1121528812863414441),(439,14020088512500852293692),(444,1085492868750647441),(447,1040432681274704047),(454,16617195862012035563948715911860674566),(456,2596457948433337581060219975884860),(457,282280555275775397087943393298),(461,75264487744115471537578184),(462,131951059927073),(463,623997044361407779714067169424),(466,604188189753717388217981264050),(475,1049465171377447046),(478,1966209),(480,576494841190875184),(483,56826155070416369027793036),(486,626472622171585122908977684688),(488,109412398870107956041179215),(489,16175112400),(490,1540279456911474758),(491,1540279456911474710),(492,13577348635934461648913),(493,1540279456911376406),(494,1540278906820018198),(495,69521389070624137638699208),(496,9187568538578396356792),(497,9187523502031762817175),(519,1558296054712647754),(520,1558296054712647706),(521,12765628834750780792858),(522,1558295504352788506),(523,309521584070553913464849694749),(524,118207634554904),(526,98967590600810),(527,96718788444594050402025519),(528,111230030769542853118722102),(536,136355549028458),(537,1139536064883138775),(547,9335151509361906786461),(548,114852675792886373922201692),(549,623994625993160641048741281948),(550,284758551601751309691830812694),(551,96723215973956399000846368),(555,118210050621473),(565,10470088737),(566,1982691),(567,1884387),(568,16242229475),(569,136355079839911),(570,1135020366264647741),(586,977399330868134008),(587,69521647338553068435914952),(590,75264524642109967430238414),(598,2454431560583041301546289728946210),(602,96718788498665282604367901),(603,297137347494716231541116469282),(604,13282196226605859799080),(609,1121530463137489065),(614,1080992019110232232),(615,76171477306276163790143656),(616,9150666051479267508390),(617,132506990280785),(631,277331515939597768003812868140),(632,626472924513770026206316077244),(636,1139547610493460696),(637,138554573168812),(638,16980574337),(639,9298244502169805258924),(643,1135039612752101545),(663,65289927034732198289334346),(664,1121529363626131625),(666,842269349062525062),(675,9298280541963484094633),(676,13724918087124272185396),(677,921139219441970303187357696050),(678,1139547611231748312),(679,9187573055923462799573),(683,28186771518),(684,1135043461982863572),(685,1117027414004367540),(686,2031745),(687,14497161361),(690,63145794043468081231188187460934246448),(725,66524144861216),(727,15369207841),(728,28992077886),(735,14351864145614343323654),(736,76171514199764864320585902),(737,963869287847886934),(738,14315123789751604543522),(739,15089887040847405711394),(740,309521584070553927758970847288),(741,38689869393186286123597850),(743,3547439),(744,316950432973831408656149200956),(745,3948017612972844777551),(746,968376736504209471),(748,12482715703),(749,3547417),(750,3547421),(751,2271889873848535090615370251567138),(752,14794739135668052885538),(753,9298276038911934242894),(754,8929264588548503953565),(755,64986515114354248252702858),(756,10884029392041627942946),(758,3350823),(759,30225064158939170161885194),(762,3219763),(763,562984041503260701),(764,576517380843634735),(765,1026919682631098536),(766,61479127529774408629065690526653890578),(767,316947410474810426097557692478),(768,4612231017210124419128),(769,4722645736836559159318),(770,3449143),(772,3449175),(773,3547447),(774,4722911482202137542712),(775,80273610948675),(778,27918336062),(780,3547457),(781,14647165200672710262850),(782,1121529912375042229),(783,14942313105852063088706),(784,80273610948709),(785,1035908187906162790),(786,1089951383434608754),(787,15052993570294320398402),(788,28723642430),(789,3023183),(792,28455206974),(793,3514703),(794,35063091961364546388115530),(795,5387097863744825597977),(796,1504258905759932423),(797,12323397936965059477583),(799,2596457950851484363688857282224150),(801,3514711),(803,13356005721448725102666),(804,3416411),(807,3514715),(809,1080944184179867760),(810,657604719695413281),(811,702641815480746012),(813,32342381650910976496189482),(816,4612194984016132833342),(819,38689869460746876463071270),(820,1116972981198831736),(823,4722888963654916128830),(824,3416427),(826,4464634545523806371902),(828,13318999609771288756258),(829,284758853980834210783664201807),(830,80273610948714),(832,12323352882822884491318),(833,4722929496601989447742),(834,4612231017210392854588),(835,119861331747017),(837,1135039612752363721),(838,1616856045618741298),(839,3449203),(844,9335174027911947329752),(846,113811735633966),(847,138554371571884),(849,4612194984014522073136),(851,1139547609419407541),(852,114363102478407),(854,1035943925054292115),(855,100949254004974105169363023),(856,576494841190809632),(858,38689869460746876731506730),(859,544997681010171936),(860,3383667),(861,134705812537504),(862,12550643862),(863,41875712504042078660114793303865016376),(864,1139547610224918688),(865,599232500403194678288796213431),(868,38690090848697359949873208),(869,27808651527896491276943423),(877,38690238436166247341850686),(878,846820508149126327687409426454),(887,80273610948632),(904,4722911475605067776056),(920,188030850195478),(921,783706608773414958),(923,819735405792378934),(925,102264380407942),(927,576491541783379985),(929,927821796849270862),(931,1135006073687965820),(932,72846267115957694573904048),(933,981864992377716826),(935,16980525170),(937,37783101309053011734274065),(939,1035928531555958934),(941,1026919683100868776),(943,16241401970),(945,1932092624492609558),(947,9328771118),(955,9187564042676088807631),(1052,1094495120471548102),(1053,95667176218673),(1054,196819561537603),(1055,131949516423225),(1056,125359158403281),(1057,38689574245281106435366974),(1059,132506386596049),(1061,3449209),(1063,3088753),(1066,12215238719),(1067,3837386691974577864774),(1070,13872528070710125060121),(1071,1056882),(1073,1396182408629731366),(1074,3481959),(1076,1026941126060933320),(1077,126456052383911),(1078,15200693644017212915768),(1079,14020088508102268911645),(1080,8523391177432659263695),(1081,1117027414004408500),(1082,1121530461661102241),(1083,91277699689437103546294314),(1084,6490995067489639504845258354974752),(1085,8597218666330316988586),(1086,100617260548135),(1087,12483739711),(1088,12483674175),(1089,911162559004888571988586995760),(1090,1080982672120594589),(1091,100953792403915795887415371),(1092,132506722082992),(1093,100953792421997815033102415),(1094,133055538454663),(1095,76171514204273961841918163),(1096,1121528814205984944),(1097,132506990739663),(1098,1044962122311065775),(1099,132505648357536),(1100,117659488927822),(1101,963850593868234838),(1102,100060793061422),(1103,1134987379439796270),(1104,102816552321087),(1105,2454451367623817491130021256298518),(1106,3481935),(1107,132505648308384),(1108,927840490828922958),(1109,9335142493917321765065),(1110,3383643),(1111,134702591033512),(1112,1134987379708313724),(1113,102265118744710),(1114,153825742750172195952898288667683769876514),(1115,1139547611097522381),(1116,1139536064547512480),(1117,1040449725382910154),(1118,139103523545288),(1119,1504258906229702735),(1120,111225898279992691517685777),(1121,927808049665204302),(1122,3481903),(1123,792351447360810974626846310432),(1124,125358554357967),(1125,16242139250),(1126,1085489020191244448),(1127,7822338331537795268742),(1128,968375087236817043),(1129,972895731307700371),(1130,911199132516133065542171721776),(1131,544757697290793402271590924428),(1132,34760417753075723381899343),(1133,75264524628593670587252920),(1134,1117010367546572857),(1135,1040432131183337622),(1136,3416445),(1137,824241204979908742),(1138,102814740168794),(1139,12214452287),(1141,120410952958099),(1142,120408805474451),(1143,3383631),(1144,1139543212178514129),(1146,34760011924706101771681818),(1147,1139547611097399480),(1150,9187528005075795230806),(1151,1089956880120168509),(1152,136905573990457),(1153,68916594074383651178070176),(1154,117659959222418),(1155,264950301641537240492568870991),(1156,1044962120432017583),(1157,8929260079443331440723),(1158,1135002774078464046),(1159,138548934950973),(1160,972895731307430035),(1161,9150670557827942449320),(1162,16711983288),(1163,102816686727315),(1164,1085489020795486384),(1165,3481969),(1166,1135040157474242621),(1167,132502963200105),(1168,9298244482376448442537),(1169,833263249520951440),(1170,8855486620552029077654),(1171,1089950282312196145),(1172,1139543210836074669),(1173,9335174030110903435477),(1174,16980295766),(1175,1121528813870252205),(1176,69521167655635012883234963),(1177,102814874517649),(1178,102815075901590),(1179,4103511361042210295020694892911508331650449442),(1180,13893058576),(1181,12482887696),(1182,3416435),(1183,284758551601733291994249576486),(1184,136346555850807),(1185,117653516001335),(1186,1072111387911986404300635365408),(1187,16643465271),(1188,1085492868750647503),(1189,14020088508102268911676),(1190,13208332681418425950255),(1191,133050706042994),(1192,25569525822),(1193,21542993982),(1194,6899911046515867697290),(1195,3481963),(1197,132505110683753),(1198,1121528813870244013),(1199,108208048306936699987705926),(1200,40213568967689717743704510118698860691),(1201,32342160285473544350515263),(1202,132505916866767),(1203,13892730926),(1204,120409006760070),(1205,131953073455153),(1206,289710916110942006585965477898),(1207,131951059410991),(1208,12618090910408166268950),(1209,3023191),(1210,8412683685344585105555),(1211,1035946125889749142),(1212,118210050654271),(1213,12765664862997775466522),(1214,13577366650333239574576),(1215,3449191),(1216,69520134534379144305860742),(1219,103367622207080622914215958),(1221,1085485721589465289),(1222,1080963428250878096),(1223,74962293209726508034818248),(1224,125358889951436),(1225,14765654173),(1226,136904500256972),(1227,16644513965),(1231,125359158419656),(1232,1085494519091929307),(1234,930969599781064652067789275161),(1237,136903694032953),(1239,1914089222441615402),(1242,8486326530506415587462),(1243,8486326528306452783238),(1245,132506453704913),(1246,9298280542513307254996),(1249,14497194144),(1250,136353804820640),(1254,14765596832),(1258,37783396492986990253547545),(1260,13577366650333306880080),(1267,119310837670039),(1268,842273747109200022),(1269,1121530462063894697),(1271,101167352160403),(1274,810743601982406719),(1275,2028466290842674116885172300431366),(1276,136903627784342),(1277,11806479191216153165853),(1278,102816551944246),(1279,1121528813870252208),(1281,7626978365443625745080110457028633),(1282,9298244508218461757648),(1283,1040449725517127830),(1284,2434178864865468816020628893401122),(1285,1085494518957400233),(1286,1035925232752582790),(1293,1914087023150121030),(1297,69521315270132644193656966),(1300,14295892128),(1301,14765654049),(1302,8486475169637500305608),(1304,8486466158589753508040),(1305,109413756493959),(1307,75264635363109006095343816),(1308,136903963369680),(1309,916151800548492188689950965810),(1310,15906570445),(1312,824254399454986286),(1313,13208413754460270772294),(1314,116010826260627),(1317,1121523315976364201),(1319,8560329705974331457736),(1320,1121530463808970968),(1321,72846340947973834312122568),(1322,5111783787408652625982233968566452),(1323,114363101438023),(1324,1089990971021205705),(1325,7302553858654636807934968194465862),(1326,9187514494833246453960),(1328,75264524642109967228846280),(1329,118209178165311),(1330,8929206035155875692742),(1333,1121528814205984976),(1334,1612416770911297634),(1335,1135026966354985116),(1338,11806425144171730042905),(1339,1121528813870399686),(1340,8523368657784717525126),(1341,34760565381073157921366095),(1344,4722848418062922276926),(1345,981899081869263046),(1346,132506990485703),(1347,1135039612819472588),(1349,13577380161132188794897),(1350,132506990485680),(1351,8486479672687237652682),(1352,15089999657227509891106),(1354,8966158070098450620623),(1358,1085492869287567520),(1359,8117522243524672831628),(1360,13758603409),(1361,11678351531),(1362,309520072839564486373655674928),(1364,36574175471422334782791712),(1367,127000640020519),(1368,133603012305043),(1369,76171514199764864455123152),(1371,1049465170840576134),(1372,1121529914053157077),(1374,3039567),(1377,309521584070549409864685453341),(1381,132505111232621),(1383,114852565094406983399596124),(1385,127008761258150),(1386,792729753094414482),(1387,15200693611577592905760),(1388,37783396492986990253768733),(1389,16617195862012337906097615151594356742),(1390,2028466291749552967052931537059858),(1391,101167351988371),(1392,14765260881),(1393,8929264583050610270409),(1394,16979968046),(1395,1085492869287542944),(1396,9298244499970782232777),(1397,1121521666105155791),(1399,8560329705972183711912),(1401,8929061901822569136274),(1402,1089998115900416135),(1403,9187564032779745624237),(1404,1121521666105204940),(1405,1121523315976560841),(1406,8560329705974532849870),(1407,76171514204269013838307544),(1408,623997044361412295409798979800),(1409,9298280542513911234761),(1410,9335174029561080512725),(1411,1139547610493149365),(1412,1135044011537080521),(1413,1121523865262686420),(1415,842273746773524627),(1417,1135041812513849533),(1418,117109666349102),(1420,9187564044322335940742),(1421,9335174032309725266120),(1422,8929206035155875651785),(1423,8966158069548157690003),(1424,15089945614031377539106),(1425,100067236446375),(1426,1026942225639629000),(1427,127006881923177),(1429,972895731106373779),(1430,1094493471136735379),(1431,1135039612819472587),(1434,1085495067505270953),(1436,133606837706953),(1440,13208332681419164295238),(1441,1089990971155439762),(1442,1040450275608486035),(1446,1666466560019677234),(1447,12215263399),(1448,9335169526511208620205),(1449,12618090910408166268998),(1450,1135041812513890484),(1451,309521584070535899066608844832),(1452,8966090515553747280019),(1454,1121523863249158325),(1455,100616052621459),(1457,27808651550416138681237526),(1458,1117024664621359281),(1460,819741454247182390),(1461,1116992769119412278),(1462,16644489273),(1463,100059182276637),(1464,2535600816102142132265419658395682),(1465,11806479223652149010464),(1466,114859759342597480827494432),(1467,125359158263965),(1469,9150404814659709632569),(1470,13651153631026661310546),(1471,837766299459616934),(1472,1044962122311000233),(1473,842273196279382070),(1474,8117409665079062012051),(1476,1040428282691272873),(1478,117659959222411),(1479,1085497817895248080),(1480,544755278406032920444406988938),(1481,10738147409),(1482,35063091988392191936053318),(1483,972895730300936330),(1490,66499000698578074529382538),(1491,1040432681274695830),(1492,8523413684433464967302),(1494,118210050654355),(1495,19948973322278186973741062),(1496,1089970077414260850),(1497,284758551638698843234070356047),(1498,1040455773166624934),(1503,1794072),(1504,108208048433037489554079782),(1505,14698332214),(1506,12214550582),(1507,1878064824006098994),(1512,128107534688406),(1513,32342566145363964701524006),(1515,100615448510550),(1516,73148498426729119146492050),(1517,15503999111),(1520,8707700969084058984465),(1522,102266662387880),(1523,101167352037514),(1524,133056410730662),(1525,1121528813870399654),(1526,111829881547431942942285874),(1528,8412710711890353062045),(1529,8412526042313250930856),(1531,1135039612819210412),(1533,119852807692343),(1534,12148138130),(1535,96218744242314),(1537,8523413693231168536710),(1538,101716571013289),(1539,19109822912278910582534009236425588762),(1540,100616455323795),(1541,9298248963432396005392),(1542,1135044011469701289),(1543,75264155684704447117074579),(1548,9298140916629864972444),(1549,12322906976431257542726),(1551,810742502202146832),(1552,118208238690451),(1553,1085495068847669424),(1554,923341288442667156),(1555,11745247248),(1556,100065222320144),(1557,6936818040514165268627),(1558,968374534997622918),(1559,9187577545776107536564),(1560,824256600088952967),(1561,125358554357905),(1562,118209782104209),(1563,963870387493060671),(1564,56826413423925238221193367),(1565,8486321992267675230262),(1566,126456051843135),(1567,100066027626524),(1568,26599578134329822517215302),(1569,102816552026166),(1570,6899901989832951775261),(1571,127008962691278),(1572,119858981978175),(1573,138550679928895),(1574,1135028616763613340),(1575,12483657899),(1576,102266997956777),(1577,13577348635934797389872),(1578,9187568539678377894089),(1579,138554640228553),(1580,1085492869287575764),(1583,4908912642396202648349303235002568),(1584,1117024664621359272),(1585,131957033476281),(1586,9187528014429429596364),(1587,34760011924705551143452694),(1588,136351924822103),(1589,1117024664621293736),(1590,9150242661980829327447),(1591,76171477306276164662591656),(1593,4908912641489139218137072927146134),(1594,1080981022584717456),(1596,2353044272575195520487022754652223),(1597,120407731691654),(1598,1134975281925840971),(1600,96768768655499),(1601,8929061902373466046630),(1602,73146875099735434166681735),(1603,102815545647238),(1604,117659958689855),(1605,1026938926500774048),(1606,1026942225773961431),(1610,13208386729564038815782),(1611,128106460790951),(1612,1067455378080784550),(1614,1135039609061081193),(1615,103916131229846),(1616,69521167655635010467184703),(1617,16175112368),(1619,9298194954321929101383),(1620,599232500292500697545736077446),(1621,614091105974070521880817033383),(1622,12349530247),(1623,100616052646035),(1624,75264635363083714307678375),(1625,133602945056915),(1626,10738180177),(1627,8412544060559849750675),(1629,1080981022718935184),(1630,1121530463808970936),(1631,828762948495360138),(1632,1121523862846480534),(1633,9150675058121249792105),(1634,1117019159009247337),(1635,1116991675178483832),(1636,9298249001915302977622),(1637,13355924648408021327914),(1638,118209782366271),(1639,1094498968359288949),(1640,9150688575523980214422),(1641,13651113095330339184727),(1642,1026942225639727261),(1645,8929061902373466005673),(1646,124806650757288),(1647,74962256293718160435437736),(1648,8412557571359201657000),(1649,1026919682631073959),(1650,1135041812513841332),(1651,8929151952371149840465),(1653,9150566931049000927325),(1654,8929206002164486258781),(1655,30225912776724953459679272),(1656,9150675031733708955702),(1657,1117010367546597430),(1658,108203325485551235583762502),(1660,113643749955257346237980728),(1662,6899906541816393212043),(1663,68915671629080378624770198),(1664,136903225057464),(1665,9298262511619103187123),(1666,75264524642109965081100456),(1668,1040432681274720431),(1669,132506722099376),(1670,9298280542513306992820),(1671,1040449723772100783),(1672,8523413693229088161926),(1673,8929264580849573486767),(1674,1139536062131306664),(1675,4722776353871411855422),(1677,73148498570861350457376847),(1678,1990680),(1679,933912),(1680,8486484121854260568154),(1682,1139536064547455136),(1683,1035926881885814886),(1685,1094495120404390089),(1686,5030639288877022623496438497558675),(1687,10738679943),(1689,16711983320),(1692,842274297670393994),(1693,102816686727343),(1694,6863017558368784269427),(1695,1010195646232350740450671951938),(1696,7896048723000072126550),(1697,1914089222441812010),(1698,1040455773099507878),(1699,6752310067930112016470),(1700,7896048721899419648086),(1701,76171514199765414411894955),(1702,8892294512816187367510),(1704,1026939473034977425),(1705,1657386792259280913),(1706,117653515804689),(1707,117653515804701),(1708,117658213859361),(1709,9187573055923462897873),(1710,1121528813668868272),(1711,1121528813669023904),(1712,891425031574052344718489354278),(1713,9187564041575570415776),(1714,1121521665501135008),(1715,9187505490932324892829),(1716,1121521665500774557),(1717,549957784193497929607120731413282958934050),(1718,16175038609),(1720,487304290122605574901487157182466651111458),(1721,103916131229862),(1722,990912324880195659),(1723,1121521666306441376),(1724,1121521666105155729),(1725,9187564041576710930589),(1727,9150521906047507890285),(1729,108202661326189092844003375),(1730,1121528813870096557),(1731,9298262516566905512115),(1732,100065222270992),(1733,11677458456),(1735,1116992772810154000),(1736,828762946549137542),(1737,1135039057962598461),(1741,1085497268139008167),(1743,1121528813870317752),(1744,1139547609419653304),(1747,564566249851307184059699069068),(1748,1117005962520502327),(1749,1117005969499996217),(1750,1080962878159519856),(1753,108203104088588605979025455),(1754,931005871798895127404382863416),(1755,981883686357368922),(1756,1135039061318017102),(1757,940910601038889697840082829372),(1758,7707939646129764596837884078243900),(1759,69521167673662056447795350),(1761,72846304009446391815987376),(1768,1040450275608486038),(1772,1040432681274458250),(1774,100616790794378),(1775,12618662935181008764995),(1776,1067478468093370536),(1777,118209849516192),(1781,846779545692618803),(1782,1117010369292337312),(1783,74962256217145972794589328),(1785,136353804664921),(1786,981886983818158173),(1787,8117553800061904306330),(1789,1085492869354709201),(1790,8597020504648110669993),(1792,9150566962940408881312),(1793,111225787635561995961163824),(1794,12322934004626561294353),(1795,69823804974949731310583942),(1796,139102919458976),(1797,842273747645841542),(1799,1035945570160394329),(1801,16980066394),(1802,968376736571383955),(1803,118209782218815),(1804,1085468127255666827),(1805,1094492919300546707),(1807,102816619479187),(1808,824245053807550609),(1809,69521167570066619963170950),(1810,1080960127635341424),(1811,72542449087924266349936752),(1812,131953073193023),(1814,8929174493463661822102),(1815,16980508784),(1816,842258351731556380),(1817,133049028067385),(1818,569508639874179046496250413171),(1820,1116995522328051832),(1821,1116972981668593784),(1824,126456387567718),(1825,74962293182692814099144904),(1827,626472622171585122908306514120),(1828,1085468127255675049),(1829,1035930176594993251),(1830,13691871407),(1832,118211594076249),(1844,1139536064547520712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf20a2c2cd0699 0x53e1658991061e 0x1eb20bcc9950ab9 0x91c3c642e181de) (w 0xa9c1ed8253014a 0x199433186190c86 0x1fe437e8469091a 0x9f42d682d505c2)) (q (w 0xa9e03a87a1043e 0x22a420e80ef1b6d 0x16a449487ab054e 0x12940c185710aee) (w 0x146428a8109039a 0x127422084f30d82 0xf4c3d1846d02f2 0x157420085850b06))) (q (q (w 0xfbc03a804b0ebe 0x75437340ef81f2 0x12c2c080ee81f3 0x30cc23040ef877a) (w 0x167c2bc4179822e 0x45c2af8d24854f 0x7ce2d281f285c3 0xc9e222811508bd)) (q (w 0x7ca1a1c8a71a49 0x23dc4dd8c590ae6 0x154c2aa80ef1a66 0x12c47b8c2f0096) (w 0x317c1d141f381de 0x13142878e6886d7 0x1a6462c440d8906 0x3bc1de8483081a)))) (q (q (q (w 0xef420682db0096 0x3162206c04b01de 0x168416d8579090a 0x15e402580ef077a) (w 0x12144dd441b81de 0x15cc47b445194d6 0x27c1d583c888a7 0x18cc45f409f85e6)) (q (w 0x11a416a848d0cc6 0x234c3d187ad0f56 0x160c11281f3013e 0x31642d483590b0a) (w 0x1d42be88bd08b6 0x1204252851f064e 0x106c22984bb098a 0x3bc1de885f081a))) (q (q (w 0x27e02584fd0096 0x14c2077ca610dbd 0x11420f9c4c70a9a 0x1e821d5ca511256) (w 0x1d402583bd8b0a 0x2bec467404b813e 0x54009800f09e6 0x25244978a6b19ba)) (q (w 0x7cc2428555077a 0x2b5a007ca511256 0xa9c28a401380ee 0x123452b84d680eb) (w 0x155c30a897f0ce2 0x2ec42348bf313ea 0x144420e8d270b02 0xf4c02584df09ea))))) (q (q (q (q (w 0x27e03a84c7094a 0x1d426383d31a29 0x15cc45e85a8854f 0x17c16543c9898a) (w 0xf242be405f8aa6 0x4bc28c81ad00be 0x131404f82a71252 0xcfa02fc3d300ea)) (q (w 0x160c64186ad1656 0x146450685810b0a 0x23dc2638266835b 0x1d40f2805f035a) (w 0x27c28c82a71252 0x160c1ef896480bf 0x17c1758075098a 0x27e1c5841080bf))) (q (q (w 0x8942c18083067d 0x1d402f85550afa 0x1d61c583dc80bf 0x3e1b8800f00bd) (w 0x7f202fc9530555 0x44439f408390aa 0x3e00783bc835b 0xa9e28680770cfd)) (q (w 0xcfe52783050931 0x220a1dec27d0781 0xf0631880131236 0xf721e4c5b50fbd) (w 0x25442cc43df8c86 0x10460eb8012881b 0x185220dc8870691 0x22943184451978e)))) (q (q (q (w 0xe044668d6c88a7 0x37b223dc10908ab 0x35a4550807b15d2 0x4243f2838108c6) (w 0x1ee6ac847b03d6 0x2db43b8829b0779 0x7ac0248c2a83d7 0x26540eb889b010e)) (q (w 0x35443b8805517ae 0x15c02889331542 0x1ec3f581090fca 0x355c38e87a30096) (w 0x1ee4d786308093 0x1c743d180d90091 0x355436b40499aae 0x1c46d340498092))) (q (q (w 0xef625f851a83d7 0xaba23dc22516b9 0x22bc2bf44859286 0x255c31844cb8af2) (w 0x13842da840c89cb 0x1244a18012881b 0x21ac0e544f38f16 0x13ce61b84f289fb)) (q (w 0x143e3b881d70096 0xa04040c08103fd 0x182c15582370476 0x16c40f081dd0c32) (w 0x15c28741dd8026 0x1b5c0f1848483c3 0x12c3c5804903c2 0x322403b86111912)))))) (q (q (q (q (q (w 0x12f461141e18096 0x177a0ffc8bd087a 0x3946a4417582ea 0x8745fb81c304f6) (w 0x27fa242c13908f6 0x12ec24c8d4d06a6 0x2bf424284bd8fde 0x1264014857b14a2)) (q (w 0x12163f784bb0936 0x8a458184bd14c1 0x2fda25ec7ef0aea 0x367c5aa8139169e) (w 0x24b43d18485097a 0x1fac3f784bb0936 0x7342d5448583c2 0x1e2c287c049097b))) (q (q (w 0x7dc6a0827a8a63 0xaac11b871d04fa 0x1a9430c860b13f6 0x1e8c64488dd0ad6) (w 0x16cc2b0878b0092 0x72c0a080210fe2 0x12641a9833e8a9b 0x1fac2a684a50a36)) (q (w 0x1e2c02484bd03c2 0x237403b886c897b 0x12942a6c5611912 0x63c298855597ee) (w 0x12142d98cc9097a 0x1fc40f087eb0f46 0x4cc5fb4485925a 0x155225ec4fd10f6)))) (q (q (q (w 0x7843f587a3031e 0x1fac25e87f10b66 0x24b43c5850f03c2 0x8cc6b044bd890a) (w 0x2a44293866d0467 0x1ac4432868f04a2 0x11a431885570026 0x1243a287e30fd2)) (q (w 0x13f2287c1cd0fce 0x14c60f087eb181a 0x4ac004831b1131 0x6c0a484e903f6) (w 0x84c24784d90a4e 0x21944ab868f091a 0x18c42ab84a50b86 0x2fdc60684690d6a))) (q (q (w 0x14c40c3818f0fd2 0x1f8c0258c890a1e 0x1fb43c587b90e8a 0x1fc40f087eb0f46) (w 0x1fbc24287e7125a 0xdc43e64009897a 0x14642e3862705a2 0x52426f84e909ce)) (q (w 0x255c246848f09b2 0x11a431884a510ca 0x61c0c787e917ee 0x1d143f187a30a62) (w 0x7843f5878b0f72 0x12c2a085430fce 0x1fc429d87ef1912 0x135c67784d88037))))) (q (q (q (q (w 0x1ac44ab82510b26 0x1fa423486310026 0x12c644801b039a 0x12143f380090a86) (w 0x1243f1892d0fe2 0x11b40db87ed0f16 0x6e12b860c8013 0x52665e8b551b3d)) (q (w 0x1fa2168c00909e5 0xd242c587e1062e 0x1f341ac86290c66 0xdc40048c370f46) (w 0x1532242c1e10fd6 0x23f43f744bd9992 0x1e2c25284bd1b66 0x21943b887ed03c2))) (q (q (w 0x260048c370c62 0x2428d81cd05a1 0x7843f587e9125a 0x1dc34d4009890a) (w 0x1624025800883c3 0xc5c03d40098f46 0xa341458bf280f7 0xe2c18b841485a3)) (q (w 0x12163c687890f2a 0x18c225ec8a10f09 0x114c35744f3918a 0x184434d8a028a1f) (w 0x14c60f186b08a4f 0x153616a87630c51 0x125a2aac53b0d05 0xc22aeca390802)))) (q (q (q (w 0x12840be8073003a 0xb8c231857f0622 0x91a00ec4070982 0x20346708dad044a) (w 0x88c51d403182aa 0xaac126824703ee 0x155c2d8868f0c32 0x15c371407384fa)) (q (w 0x258a171c729021e 0xb5421783118716 0x1fac2c587d90ff6 0xb8c03985d500ca) (w 0x1ca42c4882d104a 0x2074018828d0096 0xc62c2883102be 0x63c13d823d1c4d))) (q (q (w 0x9ea039c03102ba 0x20340398ce10392 0x5740d2803102aa 0x1ce0e680128063) (w 0x16c10480610ca5 0x3892018c0310496 0xc601880b50176 0x15344bf83ef12bd)) (q (w 0xb8e16a84690aae 0x1eba260c5851a19 0x10bc39345938062 0x139426e459f9056) (w 0x168612a87b289cb 0x6fa2d1c04b0025 0x75c0dd44f389e6 0xae426b87c28377))))))) (q (q (q (q (q (q (w 0x94c38445b7856a 0x173605787088b77 0x4a1dac3b50a91 0x4544e645498b76) (w 0x181e42089188bbf 0x72c32fc1e50eb5 0x1f3233bc2011c92 0x1f6c3eb87d517da)) (q (w 0xee42be46998f9e 0x25f21d3cce5074e 0x4646bb46a183ae 0x1d2352cb771542) (w 0x2ec705407585aa 0x23245758b048d5b 0x1d360c886768d6b 0xf1a27bc4f70369))) (q (q (w 0x8241468045022a 0x131c3ad86ad01ca 0x8fc48a820b1a1a 0x11343b940458402) (w 0x1dfc3b8877b0ef2 0x1b7c2a686d68eb7 0x153448583d68ebf 0x1240ea85f68ec7)) (q (w 0x1d7c3b187f10e3a 0x155c304868f0d32 0xc8403c875b0536 0xfbc02582cb00a2) (w 0x2940fb8045080a 0x131410483a701ca 0x2c1db82430e9a 0x245468686ad017e)))) (q (q (q (w 0x82c11f82010292 0x207c4858528808b 0x2643f44079917e 0x1a6403c88fd0fda) (w 0x155c314868f0c66 0x2c541ac829b0b16 0x361c681845b12ca 0x12c022857d0a72)) (q (w 0x82c0fb8d0d0292 0x24543a685010402 0x1ab405f8243047e 0x17435640458b0a) (w 0x12c14d862880f3 0x5264b98d528133 0x1fdc3ea86df12e2 0x11a43704321903e))) (q (q (w 0x246c4328d53091a 0xe9e36e82d50c82 0xe9c3e7844d0fad 0x1b940a4802e874f) (w 0xc841d387db0ffa 0xe9e36e87ce8293 0x19fc2be86b91699 0x242c1908d5307de)) (q (w 0x207440f87d50dbe 0x15c408186ba8643 0x82c100823f0982 0x15f41f78148876f) (w 0x80426084a5076e 0x8fc03c86ad00a2 0x5260fb820b014a 0x1df43ec829b05c5))))) (q (q (q (q (w 0x12c0a48031104a 0x80426084a50642 0x11403c86ad00a2 0x7dc10580a5047e) (w 0x354c31586ae8293 0x1ff441686e519ce 0xc840a488270fb6 0x1e426084a500a2)) (q (w 0x29411f86ad008a 0x300c0fb820b0402 0x2fc03c846d0016 0x52610582430d5a) (w 0xd8433f88ef0691 0x1f8436b83171aa6 0x5243f487eb0f9a 0x1e402884c1094a))) (q (q (w 0x11411f82010416 0x1162c586ad017e 0x1b1a03cc4051b41 0x356c4974149850e) (w 0xd841a5423f8276 0xc0618084b685c7 0xc8613185511979 0x8142a883a50c39)) (q (w 0x57c6a2420584c6 0xede05783da874b 0x11363b580e112cd 0x1a74031898112cd) (w 0x8244b344b78ed6 0x45408344c18ed6 0x2b6405287130a53 0x16b41fa82610c7e)))) (q (q (q (w 0x25822a8c77f0f06 0x1e041318115162a 0x1dc43b985ad0aa2 0x1ccc08386f1199a) (w 0xbb4260805d048e 0x1dac2c4858b096e 0x1dbc572844d0d3a 0x1e12176c2990ed2)) (q (w 0xa6c176444d8b0a 0x12de4ca857e85db 0x17f2260c06505d9 0x186449e82b103be) (w 0x129424786650cba 0x1d4c1c587d90a2e 0x1f3c08581990366 0x11a438d88a90fbe))) (q (q (w 0xb4411285850b16 0x162413d87db04fa 0x5040aa81c70392 0x1f4c3e882990b5a) (w 0x239c2ea87cd0e82 0x1f5c12680570daa 0x130437c87a105da 0x245c46f87d50496)) (q (w 0x1d0c03f80e10412 0xbb426087a100c2 0x1546176805b11ce 0x2ec05a87670e85) (w 0x6dc47384c10aa2 0x5545bf42ed85da 0x14343d744c197e6 0x1f622a8c0770cfe)))))) (q (q (q (q (q (w 0x1a1c45e43c98792 0xf4c45c8e0908c2 0x114124461d86e2 0x131c28d462b848a) (w 0x19762418de08c7f 0x38c224ac3fb0929 0xdb400e468781ca 0x1a761618d5c803b)) (q (w 0x3882356c00d1c45 0x3451140d581aa 0xa7614e88768d73 0x260235dc6cb05d9) (w 0x101416d46cb801a 0x12d62de84b485b7 0x151a399c5b31349 0xa6c0dd45478b0a))) (q (q (w 0x181e65186068377 0x263a3a6c3d31409 0xfc51843d387a6 0x1d7e6998afe8eb7) (w 0xbb23b1cc7905d9 0x344db47659146 0xe462da83908ecf 0xbb20bac47902e9)) (q (w 0xf246dd4769980e 0x16d62da86da8793 0x35422dec5bd118d 0xa6c43c41138226) (w 0x24e04986be8db7 0xab235fc29b1289 0x16e4364476f8096 0x1e2e0808de28d93)))) (q (q (q (w 0x36d22aac5b30aa9 0x2e449844318862 0x24e2b080928f7f 0x244a3e6c1cf02e9) (w 0x10a430f47d18352 0x16043a74429885a 0x106e20d888a885b 0x1fda1e3c039078d)) (q (w 0x1f8436c87fb1c0a 0x1f962298e048db3 0x201637a82610f65 0x5960b2817b0a0d) (w 0x141e25f8d9b0935 0x205e5c081831711 0x2002422c8ad081d 0x78c1e0484998fa))) (q (q (w 0x16862d087848783 0x213638b82870f69 0x214638685271061 0xf5232fc1e70cbd) (w 0xffc22d485385aa 0x7dc46f485987a6 0x147c23384710a56 0x11c6057870288cf)) (q (w 0x294a42dcced1069 0x1e4a430c3bf1082 0x11c642983d708e2 0x18fa1cdc3bf0735) (w 0x25ac358463f83ce 0x2dd40d085c490cf 0xab415581730b3a 0x68601f898a82e7))))) (q (q (q (q (w 0xdf66b4837d0d49 0xdcc61983811109 0x1a965508c8b1322 0x1452434c77710d1) (w 0x15d429b486b971e 0x34b4596820d1c36 0x8341d08b1f08de 0x218458043a1965a)) (q (w 0x1aac43745378976 0x24044fd457580ee 0x1332436c5b10c32 0x154243bc30d0a26) (w 0x21fc26584a50096 0x15cc68783a48aa3 0x1eaa2b9c13310ee 0x1eb43d287b10ec6))) (q (q (w 0x29743b1c7a30026 0x15fc44a824d06d6 0x12c0f885510ae6 0x14e42c28133039a) (w 0x4241ac846d0b06 0x156c15f845f00fa 0x4e42c085a9058a 0x6ac0d7845b06d2)) (q (w 0xc3458d8c6a8aa3 0x113a2b9c13b0266 0x1864025834505da 0x4240e6804b0b62) (w 0x16a42a8857305b6 0x1f463a834505da 0x6ac0d7845b08be 0x156c13384b690f3)))) (q (q (q (w 0x4ec099813910f2 0x116c2a885730b02 0x21e60d581af0b52 0x12dc52c824d0ec5) (w 0x4ec09c855b0596 0x12de02583590a72 0x1d843e488b51051 0x11e425384ab0952)) (q (w 0x20ba254c50d0a16 0x138c69f455b907e 0x1d4440d88210b8e 0x12a423c81770f82) (w 0x8642ad850d0a16 0x18c448d85a30d62 0x31d416d834505da 0x7c444a84b7075a))) (q (q (w 0x15442b988790096 0x16a42c28199039a 0xd642c0846d0b06 0x116c22f807d0212) (w 0x113a03ec1ab035e 0x16c430c826d0422 0x220408481330272 0x2fc66841f18096)) (q (w 0xb6c0f88a4f15de 0x144c0f2837b06e2 0x4e40e6807d18b2 0x16142d4813b0266) (w 0x116c22f858108da 0x319203ec1ab035e 0x1f4220843d0276 0x161454187a0835f)))))))) (q (q (q (q (q (q (q (w 0x7c603e84390882 0x73446081170dbd 0x246c231881d0096 0xc5c5d9840f0c9a) (w 0x131443b84a503e2 0x10940d788bd0612 0xe2c09d807d0266 0x6bc2c287ac835f)) (q (w 0x6bc2c287a4835f 0x6be216807d0872 0xc240d78a651259 0x160421e813b117a) (w 0x1f427c807d0872 0x31ca0f8c997035f 0x1864170844f05ee 0xc2423181090b62))) (q (q (w 0x299452c8ae3163a 0x10e409981cd0b0a 0x12c09d88bd03e2 0x4e403e843d035e) (w 0xc5c1a4407d8b02 0x7c616a8cf4835f 0x149a108c4e113b1 0xd6423242db87ea)) (q (w 0xc260f8862285ef 0x1f843ff885d0df9 0x255c26b44658096 0x138e1b08a8a896f) (w 0x1fec4128bed1039 0x1fda27cc7eb105a 0x1ffc3fc87e103e2 0x22ec01f8a7883e3)))) (q (q (q (w 0xb74246450d85d6 0x144e086870a85bb 0x15322a8c5870075 0x984375455b815e) (w 0x1d8628f8b028ae7 0x1d8e1c585890dc9 0x29ac2528bb30dbd 0x241c07745158a2a)) (q (w 0x1b9c28a83591612 0x22b426f86ab06de 0x11b41c5840f0ba2 0x163c1a285890dca) (w 0xe42077c6d7062e 0x1b5c07786e30ec6 0x30a436886cd0baa 0xa1c025842f0536))) (q (q (w 0x5dc0b7848e81df 0x224419d89fe82df 0x145672587ac82ef 0x264a366cc3b0f29) (w 0x19b425c476396ee 0xdcc1b8896e907f 0x21de5b6871090bb 0x38443cc0610c45)) (q (w 0x3902441c05b020e 0x1c942ea8e0f15b2 0x245c1268883022a 0xa6c3bc8589103e) (w 0x2072442c7ab187a 0x10bc3a985d309a6 0x161413d88230366 0x2c3c69381c70392))))) (q (q (q (q (w 0x2214410826504c6 0x17543f382ed0716 0x45439280570dbe 0x245c12682091106) (w 0x38440d8589103e 0x1eac61e829b0ef2 0x134c2c587f689a7 0xa6c3bc805b0c46)) (q (w 0xa6c3bc80610f56 0x1d4e06d8d2e89a7 0x1c92364c2610d91 0x1f8a40ec823050e) (w 0x11dc3f9880f19a6 0x380c413447788fa 0x11f640f8833106a 0x4a3f9c0bb0495))) (q (q (w 0xf5a0cbc04b032e 0x42400948838c86 0x221e0068c84910b 0x2632445c5831099) (w 0xecc2cb4899826a 0x2a4431385450c1a 0x1dc35586110552 0x1dc33f85090962)) (q (w 0x97c2b382fe8767 0x2ec32b425b84b6 0x1afc2d8425f816a 0x2dc410a8d6a85ff) (w 0x16e42b58cf90966 0x187c12d84ed0a76 0x19fc355868f09d6 0x1dc2ab86850aaa)))) (q (q (q (w 0x16e438c870f0e42 0x15b210ac53b0b6a 0x78429d85b90ae6 0x1baa0f0c72d0b72) (w 0xfdc375425b87f2 0x1dc34d825b042a 0x78639685b903c2 0xdcc19583490e35)) (q (w 0x2dcc59086c70c4e 0x1c84118844f0782 0x18cc30887190e1e 0x1dc1fc83f70c52) (w 0xd6422f81090b72 0x78421286eb08b6 0x1cb42b9860107de 0x1c4c2368894842b))) (q (q (w 0x42410a87150db6 0x1c941f784a508be 0x15cc67c86010ad6 0x140403b86110d36) (w 0x14ec28f858f0b72 0x7860f084250e5a 0x8562b987330dd5 0x1b8212dc3591471)) (q (w 0x2ae4423432b83c6 0x338c66e8bea86e7 0xfde5918bb48783 0x2a521fcc8710075) (w 0xec1fc89491082 0x12ce20084628963 0x131e2638b350afd 0x2bca0a1c1431459)))))) (q (q (q (q (q (w 0x300c006802713d2 0x2b62013c46d17d2 0x1e6c5b584eb96da 0xd1461f84210976) (w 0x13b614c84a505da 0x1c4c37889d50f01 0x1aac1b787808acf 0x103c3be88ad0976)) (q (w 0x243418b842f0722 0x15ce2c7877b0e26 0xc5c21788450cfd 0xe943ca8c3f09da) (w 0x147c1c5846d0ae6 0xa6c1e582ed068a 0x27f443f44ed8532 0x16c09446c78532))) (q (q (w 0x57c2368cb30176 0x1c3c29988de8e1f 0x2202387c6c708da 0x21163bf87818b12) (w 0x2112387c29b0e1e 0xd141d248458536 0xb4687484785da 0x228e0af8d4510e3)) (q (w 0xd14363870f108a 0xd1445146c785da 0x315c3be470f85da 0x1dec2b98391149e) (w 0x10bc3b8838b068a 0x1c3c2c7890d0e26 0xe46176829b0d8e 0xd142518a331805)))) (q (q (q (w 0x10042b3457385da 0xbb418b852f07de 0x1dec14d8713085e 0xa6c3878391017e) (w 0x1b1c28f846d0d8e 0x242768a4e8723 0x1b1c28f846d068a 0x30a404d879718ae)) (q (w 0x1e5461f842f00ae 0xe44176858f10aa 0x13ac3cd44ed8532 0x13b429783ef0802) (w 0xc5c61f842f0d8e 0xbb41c882990f2a 0xe4443f88a10206 0x13ae08a88a08723))) (q (q (w 0x1c3a276c39110fe 0x1b1e2c4856788da 0x211c02d80610251 0x21c40af85671966) (w 0x174c5c983d68e1f 0x36408a8107014a 0xe2c207864b0c12 0xc5c14d88810ee2)) (q (w 0x4544bc45d385da 0x1dec3c0877f0ba6 0x174e38788810536 0xe42387c6bd1101) (w 0x29022e9c4ed0ba6 0x2c540838a9f0072 0x16b444080d9022a 0x18439d477d8536))))) (q (q (q (q (w 0x454604878180b6 0x10943be815f0d8e 0xe461c884ed0ba6 0x1cec276c115195d) (w 0x174e02d887f00c2 0x2294357811515c1 0xf745b18641084a 0x19f416a838b062e)) (q (w 0x2d405d8bd70c4a 0x162429482ed014a 0x14a62e9805b01b2 0x21e2275c4eb0ba5) (w 0x16c2948115195e 0xca275c39109d6 0x319c31182cf05ae 0x134c05280b50176))) (q (q (w 0x1aac021859b0a82 0x139c32888ad0bba 0x1c0c2e8840f021a 0x206c485842f062e) (w 0x1d4440e8725103e 0x102c3f387c11006 0x13ac1c882ed0b5a 0xce2c4858f0baa)) (q (w 0x71c2ce891f0921 0xc4470897f0282 0x26c316862f161e 0x184372834d0c4a) (w 0xbb42d6805b00ae 0x16c3124491850e 0xe2c24880b50176 0x10bc2c483170d76)))) (q (q (q (w 0x1246176803305aa 0x2d405d805b0cf9 0x16741f984ee8a53 0x2294470802b05c6) (w 0x1914320863d0bb6 0xae17685ad07ba 0x27dc1f9835f11b1 0xeb40cc802b015a)) (q (w 0x9ec112896119c6 0x82458781550392 0x1b84126867d00fe 0x16c02b895500c2) (w 0x1aec18a83190a52 0x201c40488270716 0xb5424887550f86 0x175427582ed0816))) (q (q (w 0xa1c21780330b12 0x5bc0ef82b08057 0x1a3c07780430bfa 0x15c30c85dd10ca) (w 0x674328864d0c96 0x16b432d840f0ba2 0x434143842f0532 0x10e176831708d2)) (q (w 0x3be0e58a6d0a2d 0x8b46de81411781 0x9ec4708d73044a 0x353415882010c26) (w 0x135c26f80ef039a 0x11a42d6886512ae 0x2f4a077c5d50fda 0x17bc0a085bf05b2))))))) (q (q (q (q (q (q (w 0x34c2a181cb0b8a 0x104c2cd81cd03be 0x185c32686b30562 0xa1c14d85ad01de) (w 0x11a43a287b90fc6 0xc5c01985890fda 0x1fa4217809b0062 0x5be176858f0baa)) (q (w 0xc560c882751a8d 0x5bc30b81db0561 0xcc2c485ad01de 0xc418a8317050e) (w 0x17543f4842f0136 0x34ea018c2ed0b1e 0xe3c0868031049a 0x1f8c3a287e90086))) (q (q (w 0x17542c487ed0066 0xc62ea86d70df6 0xbb438483110e09 0x10c21786ea8087) (w 0x25fc1e88a5a8087 0x18b4317866b0ce2 0xfcc1fa834d0c3e 0x109c215846914f6)) (q (w 0xc5c16a838b0d76 0x1c6439580ef85da 0x10c01587270e42 0x162427582ed05aa) (w 0xc438e402b8066 0x175427580570056 0x1a1c12f8c308057 0x574643403181ca)))) (q (q (q (w 0xb5463340438496 0x189418b8bd702df 0x10c05280bb0cfa 0x39413b8031085e) (w 0x1624019802b01c2 0x18d2015c4eb05da 0x14bc1c2840119e2 0x1bcc077800912ee)) (q (w 0x1e643ca86cd062e 0x1e3c17683450b12 0xa641c887930f0e 0x13ac0158c3f085e) (w 0xc408188a08063 0xd644ad402b8056 0x166c1068cce8063 0xe141c588e10f62))) (q (q (w 0xb541a686bb0c5a 0x184650873b0f46 0x1eac1a285ad00b6 0x21342058df510fe) (w 0xc5c275858f0056 0xce1c8846f05da 0x1eb2106c1170da1 0x1e02015c02b0066)) (q (w 0x36fc3b8403396be 0xbb41a283850716 0x1dc449f877a84ef 0x32b40fb81411952) (w 0x9dc12382490d96 0x20c17683450816 0x147c440829b0ef2 0xc4618b877a84ef))))) (q (q (q (q (w 0x1dc416a838b0d76 0x10bc3bc82ed14c6 0xe44015829b0e26 0x1dc4077877a862b) (w 0x1de418a8277005a 0x1bc43b687750722 0xac422802b0536 0x1ab44468ca881df)) (q (w 0xbb41a28771017e 0x147c440829b0106 0x10943be4277908a 0x3bc14d802b0106) (w 0x294188816e862b 0x9dc176829b0ef2 0x102c1c8802b108a 0xac077870f062a))) (q (q (w 0x48466587548057 0x1f4443d40ef823a 0x9de08c86a48243 0xc4654e8dfb1915) (w 0x210c209838d0e55 0x53c21284430652 0x118c2308a29103e 0xd6416782d505ae)) (q (w 0x18cc32781af069a 0x1d743ed83170c52 0x11b43fe8811101e 0x216c1a7414f904e) (w 0x772167c7fd10be 0x126c3cc814104aa 0x1294661877f112a 0x1d74351866103ae)))) (q (q (q (w 0x776419846d101e 0x1b941ac81e30d45 0xb5e408837d1ad2 0x1540288c210c49) (w 0x3441d88392862b 0x216c16788430b6a 0x203c1e583150e56 0x20d4015840b10be)) (q (w 0xe1c42142cf822e 0xd3218ac02b084e 0x187c32c813f05aa 0x339c16787ed062a) (w 0xc5c1e8835b06ba 0x18cc40787c7068a 0xac31889570c52 0x249a09fc83510be))) (q (q (w 0x34ec3d842cf8232 0x35b437281d50efe 0x27ec12682530f32 0x20b421281150e56) (w 0x20d42d886190212 0x146218ac70910be 0x137c29c883310ea 0x16742cd824d04c2)) (q (w 0x185418a805f11c2 0x1c240e6810910be 0x20d408a872b050e 0x45c37281e3105a) (w 0x1ff401588348633 0xd3e3d8858b0b0a 0x16c21c3c4a50081 0x358c4cf438d869e)))))) (q (q (q (q (q (w 0x11821c8cd5f086e 0xd3c0df4393919a 0x1dfc025838d0b9e 0x9343d8862b0282) (w 0x98441982530f32 0x1d9c4a743b18e12 0x1b941c089ff022e 0x7340eb81d5105a)) (q (w 0x9843cc88330762 0xec6384877f04a6 0x20b40e6811708a9 0x9ac20880130dca) (w 0xe3430c828f0762 0xe361a7804b0efe 0xe321d8c1c317ed 0x53c3f6443780b6))) (q (q (w 0x217c05b80650206 0x18941c6834f0b16 0x8ea0a7c01f086e 0x6bc3fe443784ae) (w 0x11561ac83488887 0xab21bfc37f0f31 0xc641564491839a 0x186442f8109069e)) (q (w 0xab642f834f0b62 0x12421dbc3f5076d 0x1abc3f64491869e 0x13be0998dfc89d7) (w 0x14a649784bb067d 0x17a10ec21d11bd 0x2c84548840d0436 0x16b625d8d4a8a83)))) (q (q (q (w 0x27fc25d83530931 0x20cc2008d9e86a7 0x12c009824d1c66 0x7343f6828f069e) (w 0x38cc1ae89368b6b 0x138433f8281050a 0x1dc35880130d46 0xa3c1a7875d104e)) (q (w 0x20b40e687db090e 0x17462da885f106a 0x71c2008b650941 0x53c2e882e91ba2) (w 0x16d43f6838d0f62 0x100463042e98e9e 0x93412b837e8b6b 0x222441984a50e22))) (q (q (w 0xfbc4c884010e12 0x217c174834f1022 0x209a1bfc38d0fda 0x217c31888a50886) (w 0x1f6c1ac88cb069e 0xdfe1bf896508b6 0xeec1f4814f0f61 0xd943038ae30596)) (q (w 0x1fb4408837f1342 0x179447f42e985d2 0x209c30a88e11296 0x1fb41a78811084a) (w 0x20b43a7885f106a 0x210c3ed436585d2 0xfa46e88827070a 0x1fb41a787b1029e))))) (q (q (q (q (w 0x1d3c42d87fd10be 0xb3c4be437f9196 0xd3c51c82d706b2 0x339c08c845c85af) (w 0xb5c0bf81dd06b2 0xd3c23686311236 0x217c41a87ed051e 0xd94174882d0e9e)) (q (w 0x1f6a16bc82706fe 0x209c0bf81dd027e 0x20d4147834f08da 0xba4416874f10be) (w 0x1ff43f682d70802 0x2dda09fc7b10b16 0xcfa0eec607114e 0xb5e25d89ff1a16))) (q (q (w 0x16c430585cd0475 0x12c09f834f0282 0x18468842e98b76 0x4fc1e5838d05d2) (w 0x1941d242e988da 0xf2c1c682e90f32 0x247209fc46d027e 0xba640888bd16ee)) (q (w 0xa3c1a7804b0a91 0xdfe2ad87da86cb 0x13a412a82511411 0x166c2ce805f075a) (w 0x109417482cb16ea 0x203c3ae845f1386 0x1844413828f1022 0xd3c02580770d56)))) (q (q (q (w 0x330c6bc86e48887 0x2044351821103c6 0x8461ac813f069e 0x117638480af005d) (w 0x2a743ed88bf0fd9 0x2104108882d06e2 0x4fc40f88110886 0x1dc33f8359104e)) (q (w 0xd3c02586290c66 0x1fb422e87fc8887 0x20441b88a9d0b06 0x117622f83ef027e) (w 0x10144198cc310ed 0xfbc025813f069e 0x1b940f183648ab7 0x1174416855b1866))) (q (q (w 0x110c41a88bd08be 0x18a432182311022 0xc62221c34f0096 0x1c2412980130e9e) (w 0x12c221834f051e 0x16742488aca8633 0x109445e82e9106a 0x110e025828f1022)) (q (w 0x10043f68a3106fd 0xc4c38485271066 0x21ec26f818709b6 0xd940e6851b0a32) (w 0x255c221845b07de 0x1dc31886110d56 0x207c147834f0096 0xc644138231027e))))))))) (q (q (q (q (q (q (q (q (w 0x217c2ba437f871a 0x22f45bb872b106a 0x209c1a78811084a 0x1b9222ec37f105a) (w 0x11841b281e3022e 0xdfc416831908ba 0xd9602b838c8633 0xd9437281e30a91)) (q (w 0x133a1b2c34f051e 0x20cc2d581cd0242 0x1d3c54384c50992 0x20441b2882d1376) (w 0x8c409f828f071a 0x217c18c82c1057e 0xfbc29387088243 0x1c22160c28f069e))) (q (q (w 0x20444ca88330d92 0xfbc09f881f069e 0x20cc71980928633 0xd3c09f83ef0e9e) (w 0x252c1da840c8127 0x1d742a082a10d2e 0x1d3c41a828f101e 0xd3c02580770d56)) (q (w 0x53c6608d0c86cb 0xd9428487b1094a 0x19fc126825904ba 0x4843cc804b00ee) (w 0x1d3c41a84e1069e 0xb3c395425d8ac2 0x1c2412e82af13f6 0x1dc30888270126)))) (q (q (q (w 0x12c147834f105a 0x33fa049c74f106a 0x146c57b814f0aee 0x204400981cd0f62) (w 0x1e64025828f069e 0x10141c6863f0242 0x137c18a859c84bb 0x20d40e682a10a32)) (q (w 0x1aac12e85010e9e 0x24c1a7804b00ee 0x80446b431588c2 0x91c00880df008e) (w 0xa1c0a789550e56 0xc5435887b104fa 0x2654202825d049a 0xa3c1c6834f1022))) (q (q (w 0x20d409087990096 0x11e23080930e9e 0x20cc23082c10125 0x12c1a78077008e) (w 0x20cc03b82c0808f 0x1ac2049c04b069e 0x734049840705d2 0x12c147834f0c0e)) (q (w 0x252c4134093808e 0x1dc15f86ab05d2 0x1094049882d0632 0x20d4025834f008e) (w 0x84441340478e9e 0xd3c41680770cfe 0x11c3a788350096 0x1ec449a872a8127))))) (q (q (q (q (w 0x984052861113f6 0x20cc384854d00ee 0x2a746af87db0fda 0x1164420809306e2) (w 0xd3c40883ef008e 0x12c09f881f051e 0x32a2023c74f106a 0x38541f5858b1466)) (q (w 0x1cac14382ac8127 0x37e3a78835022a 0x93404984eb104d 0x37ec17487fd00be) (w 0x20440a780df08be 0x11c09f881f051e 0x1e6402586290c66 0xdec1ac834f0242))) (q (q (w 0x37e3d883710fb6 0x1ec40a78bd1150d 0x184422182bf0e9e 0xd3c02580770d56) (w 0x84602380df08b6 0xb6c41984c50ebd 0x110c10887ed0e12 0x184435580df08b6)) (q (w 0x12c147834f00ee 0x235206fc0470e9e 0x934413847d09c2 0x1d3c41a828f0026) (w 0x20b403b867f008e 0xd3c025813f01be 0x1cac167837c8027 0x20444aa824d13f6)))) (q (q (q (w 0x1d3c41a828f071a 0xd3c02580770c22 0x37c41681e30dca 0x4860a781210f32) (w 0x109408c886f0e55 0x19841ac845b08c6 0x14c41381211986 0x11c3a78835071a)) (q (w 0x12c09f80770d56 0x4c0f186e5069e 0x4e3d880df105a 0x11e2d885cf0381) (w 0x18c443286a91485 0x1be446482ed0b72 0x100438583fb0e02 0x8640cd84ac81bf))) (q (q (w 0x255c2b4859909b2 0x18c41d7869b0d56 0x18042aa866f00ee 0x1c3426f853b0b66) (w 0x1bdc3768e4707a6 0x11a438583290e02 0x6e417741218e06 0x50417d84a9039a)) (q (w 0x290c26b8187033a 0x255c16e84e5091e 0x14f4189867f10ca 0x37c03b86310a7e) (w 0x1c1c2dc84a70cea 0x347400984690242 0xfbc1e586ff0e06 0xca4200870b07fe)))))) (q (q (q (q (q (w 0x1be446482ed1322 0x37e38283fb0e02 0x4240fe804b05fd 0x2d3c0e380b9039a) (w 0x2ed43778dc3153a 0x147c236888d02fe 0xccc18f82ed0802 0x232406f88bb063a)) (q (w 0x1c044c886f907f6 0x160438640b99a3e 0x1c3401586fc81bf 0x48637a85850b16) (w 0x129424c82cd1a2d 0xc5c03b869b0ad2 0x1c3437e853b0b66 0x16142c5801308da))) (q (q (w 0x100438583ef0b12 0x4fe09080b90e0a 0x1bd20a7c5870025 0x14ec206413f827e) (w 0x189c5908c528337 0xd7433f821b0a8a 0x198403b87110cea 0x1bfc37b86ed09c2)) (q (w 0x1c044c8832907de 0x129c2dc80b90e0a 0x4fc38184010e16 0x37e090870701be) (w 0x19d429d85850e19 0x1c2c38383ef0242 0x1c0c06f80130802 0xf3206fc6f5027e)))) (q (q (q (w 0x37c4dd8401027e 0x12da0dcc70107f6 0x18c426f8469062e 0x4841e980130dfa) (w 0x1c1438185890b16 0xffc385870d0b66 0x37c4dd813f0172 0x6e437a870107f6)) (q (w 0x162400940b98802 0x6e6385853b01bf 0x29920e0c1d50d89 0x10ec21f8a850b12) (w 0x137c14386eb16ee 0x1c0421285970b36 0x84638685b30172 0x2db405f85890125))) (q (q (w 0x45437589fb049a 0x84422f89650212 0x16c403b86190d56 0x1c2c2d981b90172) (w 0x1bba049c1210e1a 0x1bd20d0cb590342 0x45437540938126 0x1c12108c42f0373)) (q (w 0x1bf401582111086 0x50c0258395070a 0x1c0451c845f18b2 0x1be4049870d0172) (w 0x125c2a88b028287 0x24c05c87010286 0x6860d08b028287 0xbac02e81510ddd))))) (q (q (q (q (w 0x21b20a8c1430172 0x25941a282ed078a 0x2e444b804b0212 0x17e436186f28423) (w 0x112c0e680650de2 0x2ddc37581510422 0xbac02581a110d2 0x24c0a1896506e2)) (q (w 0x1c3405c87010e06 0x50e1b8850c8127 0x29920a8c8390961 0xf9c1dd81511342) (w 0x137c2aa415188b6 0x4240e68ac28343 0x68428c42118056 0x4c580870b0422))) (q (q (w 0x1bac37e83f90056 0x5441728b77133e 0x1c0422d8463084a 0x68605c80930e1a) (w 0xac21782870d09 0x6e4009870b0e1a 0x8462298c1a8373 0xf9c10dc2cd0e0a)) (q (w 0x16cc0dc8a9d0776 0x24c0a186f90e16 0x1c044dd83590172 0x6e6386802b0342) (w 0x223c1f3804b0435 0x1be4386802b0372 0xd6405c80930286 0x2efc37e41b98342)))) (q (q (q (w 0x84437e41b98372 0x16cc37c87050b0e 0x1c2c1f382cd0242 0x26ec0dc854f072e) (w 0x24c0a181a106b2 0x24e05c87010e1a 0x24e04985850de9 0x1bd437985d51b15)) (q (w 0x18437741218532 0x22145d6414380b6 0x93402581210286 0x15c36281e312aa) (w 0x2fc02d80930e0e 0x42422741438de6 0x129422d84630ebe 0x1384351850906b2))) (q (q (w 0x78c02b86c48343 0x1dc30c867f0342 0x162438687050b62 0x24c38380b90b0a) (w 0x50c118804b0242 0x18a4319863a8287 0x68637c83610096 0x1ab20dcc04b0bf1)) (q (w 0x29c4718067168a 0x9762fc87028437 0x12c0068067168a 0x24c38386f103ae) (w 0x1064034821b0de6 0x1bba034c0b90286 0x1a605c8069014e 0x45c02a8bad0ddd))))))) (q (q (q (q (q (q (w 0x1bca034c0690d8a 0xe1c15340a784ba 0xd8405384f30282 0x41c02e80bf0df2) (w 0x1bc40eb804b0242 0x1b1404987070286 0x29e03480e500a2 0x29c081805d0341)) (q (w 0x2e403480510d8a 0x1a609080930e0e 0x1bd2053cd2b133d 0x78c362406980d2) (w 0x48623483d08173 0xce41cf88ab0705 0x1bf41fa87fe8287 0x6861ed83dd0716))) (q (q (w 0x86e1a184331539 0x163212ec30f10d5 0x16143e5428f8a3e 0x10044b88008855b) (w 0x161470942c187de 0xb6e02585b0859f 0x12c4148a810ffd 0x210c2c8866e85bb)) (q (w 0xac318895709ae 0x842172c04b062e 0x17c416c861b1682 0xc5c272818d175e) (w 0xb66025855712fe 0xb74212835910b1 0x1fbc16c80350826 0xb941c7838b0712)))) (q (q (q (w 0x20bc26f84e709d2 0x193c4ab812109ae 0xc5c314863109ca 0x11a441b87ff0056) (w 0x4c41485850b16 0x204c3e488210b12 0x12c03287dd036e 0xd3417d82de85b3)) (q (w 0x204c3e4800105ba 0xd32000c7ff062e 0x2ebc2f8861b05a6 0x139c000c001031a) (w 0x18cc0db88130f92 0xc5c26b819d0c52 0x1ffc31889571996 0xa2c663419d8096))) (q (q (w 0x9f42cd8ceb051a 0xd6416e42d38096 0x20bc26f865f0a32 0x2054206859905bf) (w 0xba602580770d56 0xba42ca800100f5 0x6dc40987c90856 0x1ffc18b86290c66)) (q (w 0x121c40b8cc70332 0xb7c34140018096 0x1aac40a80010892 0x113a000c04b00ee) (w 0x5440e6813f0222 0xd341ac82cd0a32 0x1b9c025881505ba 0x137c270882f00a6))))) (q (q (q (q (w 0x14e41b87ff062e 0x1094675803901f5 0x88433480530d06 0x9ec0008201040e) (w 0x20dc0ce852105a6 0x11b440b81610b0a 0x18cc28f80650fba 0x1aac2d886190c52)) (q (w 0x1fbc1c4838f00ee 0xb6424387ff0716 0xbec1a640018096 0x6342f8861b05ba) (w 0x11442c8807b006a 0x1054146827b03ee 0x193c2138ceb0856 0xc5c31488430c66))) (q (q (w 0x162400988290002 0x1f740db88130f92 0xac663819900ca 0x38e2029c04b0ffe) (w 0x237c16c40fb80c2 0xa643cd8209016a 0x4fe030805b0cd2 0x1ec1ac83611afd)) (q (w 0x20a42c587ff05ba 0x7140c387dd0096 0x15c3738065027e 0x1a2c3b18cea82a3) (w 0xd844178585106e 0x416e884306b2 0x1624009858b0ffe 0x20a440a815105b2)))) (q (q (q (w 0x1943ee80fb027e 0x602580570dce 0x27407983411709 0x27609c80dd0516) (w 0x37649783550781 0x3ce3d2802b0f69 0x18a207dc04b083d 0x12c153413f8096)) (q (w 0x20920b0c1d702a3 0x14ec337419d998a 0xd22100c04b0716 0x16d42be422195ba) (w 0xb4e28f8558854f 0x4a16ec5330025 0x12c15742df8a5a 0xac602582b0855f))) (q (q (w 0xea2154c04b0551 0x12c2b642e98a3e 0xbbe025856e85d7 0xe8a17dc04b0ad5) (w 0x12c28542ff8a3e 0xc56025859c8627 0x166218cc04b0a11 0x12c2cd431d8096)) (q (w 0x82e1058012863f 0x21ca155c04b0555 0x147c4de43338a3e 0xd0602586028673) (w 0x1da1a7c51f14c9 0x12c30640778096 0xd76025855686ab 0x18c21b2c04b0c29)))))) (q (q (q (q (q (w 0x12c421437b8096 0xe1e558801286ff 0x2c221c4c51f15e9 0x147c52c438d8a3e) (w 0xe5602585fe871f 0x4a1cbc51f18a9 0x147c579439f9672 0xea628f8b128747)) (q (w 0x1d7a1d7c51f17b1 0x12c33343b58a3e 0xf16025866e8777 0x302a1e6c04b1181) (w 0x147c68943d18a3e 0xf7628f8d1a87a7 0x1ac21f3c51f16a9 0x147c11143f98096))) (q (q (w 0x9ae025826a8447 0x5fa1ffc51f14a9 0x147c639417f8a3e 0x105628f8dde881b) (w 0x336a20fc04b0e21 0x12c39f442b8a3e 0xbe28f802e8867 0x38b221fc51f1119)) (q (w 0x147c65444438a3e 0xbd628f82f48897 0x178a01dc03b0025 0x147c447444f8a3e) (w 0x114e02585ca88a3 0xf8222ec04b0d7d 0x147c1b543e18a3e 0x6b602581ac86d7)))) (q (q (q (w 0x3392236c51f12c1 0x12c2a6447d8a3e 0x124602584e4891f 0x143a03dc04b00f5) (w 0xc8400944978096 0x12a628f8d0c8643 0x4a258c51f0d31 0x147c5a1423f847e)) (q (w 0x131602587e4896f 0x4a264c04b0db5 0x147c27c4205840a 0x139e025886689cb) (w 0x17a275c04b0a61 0x12c271405f8096 0x1126025844889c7 0x4a00dc04b0035))) (q (q (w 0x12c0b943a18742 0x1ce025807282e7 0x159a279c51f0a6d 0x12c20844f98a3e) (w 0x11de28f84768823 0x4a284c51f110d 0x12c1d9437386e6 0x9e28f80268767)) (q (w 0x11a285ccb30025 0x12c10840478096 0x29e05380128423 0x50a025c04b0ac9) (w 0x37400941438a3e 0x37641d81a68027 0x69e624802b1895 0x2482174ccbb05d1))))) (q (q (q (q (w 0xac3ce450d8266 0x162c3a5450f8f1a 0x1fe4015882a8a3f 0x10bc047813e8a4f) (w 0x1614458408f8056 0x1a1c067808f0a5b 0x1943a1867d11ca 0x14c6070806101ca)) (q (w 0x1182299c64906c9 0x109432b811508aa 0x115618b8413011e 0x118c05283ef0199) (w 0xabc08a822700d6 0xd340888359059a 0x1943a18c270692 0x1bbc12980610dde))) (q (q (w 0x8da035c0610532 0x17bc5d78251028e 0x150c29085230922 0xc541bf831f09d2) (w 0xa1c21780d301a2 0x22c422a806b0cae 0x188430781b70b0a 0x1dc35585d70c22)) (q (w 0x181409f864f0c66 0x1d0c18b829906ba 0x18428f806100ca 0x1ae030867d01be) (w 0xf0c078822b0145 0x14a051c3e9012e 0x1c14129840116ae 0x3361f781090532)))) (q (q (q (w 0x325c064868500a5 0x6ac0e580cd172e 0x42414c8231083a 0x20ac06f8531175a) (w 0x1fe42cf827104fa 0x105a029c5850b16 0xa9c2bd40c984aa 0x8940648829197a)) (q (w 0xa642cf872700a6 0x20ac2c587f90212 0x9bc05183990752 0x161429880b7175a) (w 0x9c406f80cb102e 0xa2c146841c80a7 0x37c065881700a6 0x3034412405384e2))) (q (q (w 0x734195882909fa 0x14c02f83f904aa 0xa64118827d04e2 0x1ac02b8bad0212) (w 0x27ac51b40538b0a 0xbea051c809181a 0x95429d8431193a 0x28a064c82b0002)) (q (w 0xb8a051c13508fa 0x1b8419583cd0912 0x2adc2b8834e819b 0xf14066882517ee) (w 0x19fc40d87d70a72 0x33609f863300ee 0x93402f8115121d 0x28c2fd80cd045e)))))))) (q (q (q (q (q (q (w 0x9ec0c781c50192 0xe6404480950d36 0x1844bb8077070a 0x15c5d681090532) (w 0x14c405b80651012 0x32629d82fa8147 0x20945f5800104aa 0x1b8402084a51aa6)) (q (w 0x20ac06f80cb00ae 0x10634d867f0b0a 0x218c1f3857b1051 0xfb41f4824d192e) (w 0x7dc1038095046e 0x1040a081c904f6 0x8c403b835d0c0a 0x2dc03287d70532))) (q (q (w 0x37c2c280a30a62 0x10603580530b16 0x10943fd886f0e3d 0x18ec1a6825b062e) (w 0x17a029c3eb059a 0xa6423a809584a6 0xd3402988488147 0x1a41f582cd0146)) (q (w 0x162c08481150802 0x18cc03b86ab0b0a 0xd3a029c299027e 0x25dc55b83990802) (w 0x2dc5d680530976 0xbea029c0df0b16 0xfaa051cdab089e 0x14ec1f78849028a)))) (q (q (q (w 0x1dc34d82fb083e 0x1a6a066c13f0c66 0x33405180d180ee 0x1294029800104aa) (w 0x162c032829900c2 0x8c405b858501be 0x34614c80d080a7 0x78c140846902e9)) (q (w 0x16ac02f83c503b6 0xfbc18183e9070a 0x113c06880a305d6 0xa643a086d50fbe) (w 0x15c5d6810900ca 0x8c405b858501be 0xc5c3fd40a38ac2 0xd64282834d0a36))) (q (q (w 0x7341f5863b059a 0x78c22c885081a3 0xfbc1aa860107a2 0x4fc2d5863301a2) (w 0xa6405180cd00ee 0x162c02b8bad0212 0x14c05b858501be 0xfa41cc83388147)) (q (w 0x28c066c0010802 0x14c05b858501be 0x28c12a80cc8147 0x2dc06f858500a6) (w 0x1cda020c06b0082 0x10042974053985a 0x454622871480d7 0x227418b806b0f1a))))) (q (q (q (q (w 0x17a035c78d036e 0x4545b68715050e 0x162c0d3810900d6 0x2dc2c2879d0f2a) (w 0x9f402f406b975a 0x2c3c12681c904f6 0x1ac70a85d50412 0x14c05b8bad0212)) (q (w 0x16c29880610082 0x1ae08886ee8083 0x28e030805b0245 0x1cea066cb6d0b45) (w 0x57c01340d180b6 0xdec2348d42804f 0xbb43ea87d701e3 0x1ec69084d8828b))) (q (q (w 0x313a0a3c37b12ae 0x333442a41758352 0x182403a42278082 0x136c41187f10ce6) (w 0x28f212dc3170056 0x182436e82a787de 0x1fdc23484d90ce6 0x137c0a3825b0fc2)) (q (w 0x72412581a684b7 0x89c12d80a51546 0x5d42c282750d3e 0x6a40c384df028e) (w 0x5d42c58c4e82eb 0x137c0c381450352 0x1a413082fa82eb 0x109c1428281095a)))) (q (q (q (w 0x20a429d8555063a 0x1f0c26f84830aba 0x1fe4415881b0eaa 0x1dc355835d1096) (w 0x5d42c585850a4e 0x1a7c19d8329057e 0xe52113c1a90b0a 0x1fe411387e9054e)) (q (w 0x16142c5869f0a4e 0x137c0c381450352 0x5d43d681751036 0x57c2f3802682eb) (w 0x2fac0e185ac804f 0x89e1d8849a8387 0x96e64c85110935 0x1ee3d0807b0f49))) (q (q (w 0x1e0c0fe802b0ee5 0x300c72882ee854f 0x22404381c90002 0x9d41348b6d045e) (w 0xd74425827117b6 0x9c0e182c505a6 0x2f6c09284a504ea 0x64c11384bf0cba)) (q (w 0x1a7c27d81750196 0x6a401e81950b0a 0x162c13a8027034e 0xf40ca81930b0a) (w 0x1eb2013c1a902ea 0x3cc0c384df00f6 0x9c06f842d029e 0xc842378204804f)))))) (q (q (q (w 0x21e03b861080f7 0x6a401e80650325 0xeec3d54027804e 0xc0418c40898f5a) (w 0x60c27741758626 0x190c2b9813e8307 0x32c25182cd16a6 0x16143d1842d07de)) (q (w 0x21fc09f41a9859e 0xb345a986430352 0x1e8c1f780cb0946 0x6a621682cf0b0a) (w 0x161418781830999 0x1a4c321832e8307 0x14541e2852505da 0x161429c838b0f56))) (q (q (w 0x36cc3c24227885a 0x25fc117c7ad0f56 0x34f4036826986ba 0x60c266876b026a) (w 0x89c2bd84a5061e 0x1e8c1f782cf0352 0x10b2036c42d0b0a 0x60e2c2876b04d2)) (q (w 0x2c40fc818b008d 0x1e145f6814d0956 0x60c3d687af0f56 0x1a3c23b84150ed6) (w 0x2d4c00c858306ba 0xe2c09f864307ae 0x1e8c1f7842d059e 0x478b0a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351992635512),(4,14362787926),(7,1139547611097399374),(9,616566985868173859837609050226),(10,1026919682631073939),(11,657604719695413264),(13,4464634531777159290905),(14,136904701501641),(18,68915671629080378624761991),(19,1941675),(21,8389353535),(22,14429921343),(23,846820507706404471567714803734),(24,132498466873425),(25,837770147750215834),(27,30225912736189258144243752),(29,995415378846400626),(32,14429937839),(33,6899906540167461298326),(34,1121499123834839191),(35,626470203914058969534931779646),(36,14362001441),(37,7708226811039945284971416212938800),(41,968354193495605302),(47,34088887451680),(52,1761304),(53,657601420891267089),(54,76473745650157224600207526),(55,8892267494516890919078),(57,97310940266528),(58,103367400792108542871592982),(59,3383358),(60,139104932765880),(61,9187564036076602826866),(62,9335025397025924816958),(64,282280554021248159845097685015),(65,12215238702),(66,1876187),(67,2629694),(68,8486340006663701381158),(71,4612167953620597448730),(73,16174997528),(74,279256165937053721),(76,3506223),(77,37783101309053563033591825),(78,56523960509000858683441290),(79,12765664863547799822362),(81,11745419410),(83,8412710713540157775986),(92,79172420902936),(100,13872514559911175979064),(101,1859699),(102,1116992767307153440),(104,102266326630534),(106,100615851237521),(110,11142617126028152651814),(111,1532018),(117,102264245461039),(118,1360178900847951919),(119,199017712181283),(120,4243237584543737692202),(121,138553096355903),(124,1116971880478548015),(125,11806425148020893351983),(126,959370085461631116),(127,10470162465),(137,125358822367377),(143,1378131176279400466),(144,896306371617738378730550288463),(145,91819019944070),(146,94018043199622),(147,98416089710726),(148,124804368777350),(149,14905419600110310195234),(150,1116993322700849286),(151,95117554827398),(152,99515601338502),(159,3506238),(161,616566683267725524062543413363),(162,8486430078658799058986),(163,569518308771681508285745709098),(164,702640715096104976),(165,127008090284239),(167,1794162),(168,508963937866727472),(169,10846928735012546469894),(172,16107921520),(176,508963937866727471),(178,76171219006796747169390726),(179,1035923583082487942),(180,1035927981128999046),(181,1035927981531652230),(183,284757342270103324890753482774),(185,64475265903537215234865255472750149664),(186,61146921975065661993044060364001869858),(187,1121528813870227632),(188,125359091253393),(191,74962256293718162583183475),(198,1342097980676988938),(201,95669055742090),(202,102266125508746),(203,8855274858999894630432),(205,37783396492999086156791868),(206,1117024664419123305),(208,103372308143959300899389462),(210,1080966725309087856),(211,138553096323135),(214,30789479899153),(215,1504261105521393743),(220,56628540211247),(221,1360149213027319846),(224,79168125919256),(225,76171514199764864320528555),(233,13577348635934796931113),(238,8892357585750891692189),(240,74959156763271189135605788),(245,564566249851307184059699069073),(248,7261716725888061932480330596040783),(249,9335174030110903435433),(254,11677450286),(255,9335137995816125046960),(256,37783396492990838746046526),(258,9187496482082192269426),(261,102816619585650),(262,12483567632),(263,56826413423925238221193362),(264,3948013103325702045758),(266,113644782990942621395509276),(269,1139543212178464928),(270,8523229028602338467990),(272,55497297290311987246705503496892071954),(273,623997044287575753677247668339),(279,108207347195552811497357359),(281,59822521210098784730594229708680224808),(287,1121528813869965426),(301,72846525428928117323718822),(302,1085489020795486409),(303,824244503850336284),(309,1441182670238515217),(315,125358755258513),(324,307039355139001662269479469084),(327,138553096355955),(329,138551150198940),(330,569519219266552935536223912070),(334,11142297321521979711530),(339,138553096257582),(340,1441185969646010416),(341,1441185969646010400),(342,12550373443),(343,1441185969377509408),(344,1441184869865881632),(350,12483526689),(352,103372345032980684209872918),(359,2072666),(360,68915745429563624255717533),(363,9187564043226314358960),(364,1117019163975868536),(365,3539006),(366,15235178610),(367,16443531378),(368,139103523504273),(369,1504264403250888721),(370,37783175096033157212422223),(371,104581381537576550012780570),(372,72543592907666668718784627),(373,1693419988130136120),(374,639039),(375,1693419987324829752),(377,8486475169637231820983),(378,8523413677836462268531),(379,120960775880785),(383,981902380739747955),(387,16711983286),(388,487322567697236210098364656279447784841295),(392,8892357584653997670560),(396,1657386792527921200),(399,1711436585662906428),(401,62126433886240),(403,16980312221),(408,121510733422799),(409,1117027412326383731),(410,626472924402985975673557475504),(412,9298280537014675341427),(415,8560329705974331482318),(416,279253966913945622),(417,1139543212178473120),(419,1504246261309063238),(420,183623811194954),(421,183623811194950),(422,183623744045126),(424,119857237147681),(425,9187564043226314301616),(426,544999332492329016),(430,3440702),(434,3407934),(435,1121528812863414441),(437,569518312498392242719450267763),(439,14020088512500852293692),(441,9187564043226381426802),(444,1085492868750647441),(445,3473470),(446,1121521662279524497),(447,3948017612972844769342),(451,101167351881842),(452,1040433780785995891),(454,1135044009322422387),(455,981902930294153331),(456,1121528813669015712),(457,132505111232672),(458,34760417753075723381891134),(459,9187460451637516640371),(461,9187559539076595622088),(462,131951059927073),(463,132505044328562),(464,968387731620257906),(465,6863013045421294633075),(466,8523413693231168676015),(467,6937153602761000305435512970862614),(468,1135041810500395123),(469,9335174030111239102680),(471,69520097640890996886749299),(473,1393961290351289868872409633420785229786054690),(474,9298280537015010918515),(475,12618117929805699014681),(477,4243233078742872473638),(478,1085494517749383337),(480,75264524642111064458494120),(482,522480785270915134),(483,56826155070416369027793035),(484,114857251103380087652335676),(486,13577312602188029493265),(489,8523359634640933871731),(490,1540279456911474758),(491,1540279456911474710),(492,13577348635934461648913),(493,1540279456911376406),(494,69521278372129897467019343),(495,1932092074401251350),(496,9187451440588763103347),(497,9187523502031762817175),(507,69823804979453883109982376),(508,34088887386144),(511,5111783786803820583133962007117939),(518,4665486585323319638737845700706419),(519,1558296054712647754),(520,508940846511808544),(521,12765628834750780792858),(524,118207634554904),(525,12323460989013405073487),(527,544992735422562360),(528,111230030769542853118722102),(532,122407429003680743806222365),(533,6863017558368448749683),(534,2072690),(537,30789479956497),(539,93696215411453014768295958),(543,119861196939379),(545,7785363769252576936051),(547,9335151509361906786461),(548,14020088509751939129436),(549,569518312461471699435135221875),(550,16980033590),(552,76171514199764863649734771),(553,4243165518152533000218),(555,118210050621473),(558,15975704609030874193952),(562,13873068555998300373082),(563,111834013960417611940257874),(565,10470088737),(566,36225803845735123880726898429438091379),(567,1884387),(568,103371643899028217363316815),(569,136355079839911),(570,1135020366264647741),(573,136904768463029),(574,1135041810433212531),(578,856720401243530424248489656346),(583,3800425643785434152982),(586,119311441690744),(587,32342566113845914806902846),(590,75264524642109967430238414),(596,9298280537012527595635),(600,916145150349553544317935140914),(601,136903627767968),(602,11806479219253095694365),(603,981904029939548275),(604,13282196226605859799080),(606,100066296062006),(608,68915634731086982579347628),(609,1121530463137489065),(610,4169428079254035742737),(611,1121528812863619241),(612,96723363809133159824875552),(613,1121523865061081256),(615,76171477306276163790143656),(616,9150666051479267508390),(617,126453904359487),(625,1657386792527716369),(626,916148173106842457456457416754),(627,8855220860884745682976),(629,508940846780121105),(630,12282208403),(632,626472924513770026206316077244),(633,623997044324473769616368795763),(635,72845344643625127272333452),(636,1040432130981519423),(638,8486322025807343861928),(639,9298244502169805258924),(643,1085497268072366249),(644,6863013050369096867955),(645,100616455217266),(646,1135039609665093801),(647,1135026965079121974),(649,136347495178269),(650,126456320385123),(659,138553095700543),(660,75264524642109967228846253),(662,842253403929231484),(665,2842686),(666,842269349062525062),(675,1121528813870080169),(677,921139219441970303187357696050),(686,75264118800223499019993288),(687,14497161361),(697,69823804974937639165935679),(713,131953677688944),(719,1134992875118633051),(720,136351925583929),(721,34088618950688),(725,66524144861216),(727,15369207841),(731,24294293571),(734,96722588789153246166351904),(735,14351864145614343323654),(736,76171514199764864320585902),(737,963869287847886934),(738,14315123789751604543522),(739,15089887040847405711394),(740,309521584070553927758970847288),(743,3547439),(746,968376736504209471),(748,12482715703),(751,14765596829),(752,14794739135668052885538),(756,10884029392041627942946),(758,3350823),(762,3219763),(763,562984041503260701),(765,1026919682631098536),(768,4612231017210124419128),(770,3449143),(772,3449175),(773,3547447),(780,3547457),(782,139104395845792),(785,1035908187906162790),(789,1121499123901980838),(793,3514703),(795,5387097863744825597977),(796,1504258905759932423),(799,1121528812326477993),(801,3514711),(803,13356005721448725102666),(804,3416411),(807,3514715),(809,1080944184179867760),(810,657604719695413281),(811,702641815480746012),(815,8892357563211104788655),(820,1116972981198831736),(824,3416427),(827,596756014607177867081553363110),(828,13318999609771288756258),(829,284758853980834210783664201807),(830,80273610948714),(832,12323352882822884491318),(834,4612231017210392854588),(835,102814740168732),(838,1616856045618741298),(839,3449203),(846,136905372541104),(848,13577366650333239574575),(849,4612194984014522073136),(851,1139547609419407541),(854,8486470650642897944723),(858,76473745650164372365517007),(859,544997681010171936),(860,8486488680436113793171),(861,3394610782213591580735),(862,12550643862),(864,1139547610224918688),(869,8486344547653704138899),(876,827016490278295077665666449487),(878,846820508149126327687409426454),(887,80273610948632),(920,188030850195478),(921,113643639274792352479641625),(923,819735405792378934),(925,102264380407942),(929,927821796849270862),(931,1135006073687965820),(932,72846267115957694573904048),(933,981864992377716826),(934,1135039612819579088),(937,120407261945991),(939,1035928531555958934),(941,8486466158589753491595),(944,9298280541962477576307),(946,299615645461891783584133873686),(947,1035928531287408787),(948,2332742054721546701964535277076506),(951,1441185969645944864),(955,9187564042676088807631),(965,118209849516187),(991,8486470661088258408595),(998,277330306866150144393750110242),(1017,100617260679303),(1026,16644522041),(1038,1135033560404377661),(1054,196819561537603),(1055,15053083657681976754216),(1056,125359158403281),(1061,3449209),(1062,138550948626493),(1063,3088753),(1065,12618036865563303231567),(1067,3837386691974577864774),(1070,114912857038895),(1072,8892375604000712237256),(1074,3481959),(1076,616566985831280373339457708232),(1077,132506722214096),(1085,8597218666330316988586),(1086,100617260548135),(1088,12483674175),(1089,1932092624492707862),(1093,120409006768189),(1096,1121528814205984944),(1097,132506990739663),(1098,1044962122311065775),(1099,132505648357536),(1100,131953543487632),(1101,963850593868234838),(1102,100060793061422),(1103,1134987379439796270),(1106,3481935),(1107,132505648308384),(1112,1134987379708313724),(1113,102265118744710),(1115,1139547611097522381),(1118,139103523545288),(1119,1504258906229702735),(1121,927808049665204302),(1122,3481903),(1124,125358554357967),(1127,7822338331537795268742),(1128,968375087236817043),(1129,972895731307700371),(1132,34760417753075723381899343),(1133,75264524628593670587252920),(1135,1040432131183337622),(1137,824241204979908742),(1138,102814740168794),(1141,120410952958099),(1142,120408805474451),(1144,1139543212178514129),(1146,34760011924706101771681818),(1153,68916594074383651178070176),(1154,117659959222418),(1156,1044962120432017583),(1159,138548934950973),(1160,972895731307430035),(1162,16711983288),(1163,102816686727315),(1165,3481969),(1169,833263249520951440),(1170,8855486620552029077654),(1173,9335174030110903435477),(1175,1121528813870252205),(1180,13893058576),(1181,12482887696),(1182,3416435),(1184,136346555850807),(1187,16643465271),(1190,13208332681418425950255),(1195,3481963),(1198,1121528813870244013),(1202,132505916866767),(1204,120409006760070),(1205,131953073455153),(1206,289710916110942006585965477898),(1207,131951059410991),(1208,12618090910408166268950),(1210,8412683685344585105555),(1213,12765664862997775466522),(1214,13577366650333239574576),(1215,3449191),(1219,103367622207080622914215958),(1224,125358889951436),(1226,136904500256972),(1227,16644513965),(1231,125359158419656),(1237,136903694032953),(1242,8486326530506415587462),(1245,132506453704913),(1249,14497194144),(1250,136353804820640),(1254,14765596832),(1267,119310837670039),(1271,101167352160403),(1275,2028466290842674116885172300431366),(1276,136903627784342),(1277,11806479191216153165853),(1279,1121528813870252208),(1283,1040449725517127830),(1285,1085494518957400233),(1286,1035925232752582790),(1293,1914087023150121030),(1300,14295892128),(1301,14765654049),(1302,8486475169637500305608),(1304,8486466158589753508040),(1308,136903963369680),(1314,116010826260627),(1317,1121523315976364201),(1319,8560329705974331457736),(1320,1121530463808970968),(1328,75264524642109967228846280),(1335,1135026966354985116),(1338,11806425144171730042905),(1339,1121528813870399686),(1350,132506990485680),(1351,8486479672687237652682),(1358,1085492869287567520),(1359,8117522243524672831628),(1362,309520072839564486373655674928),(1364,36574175471422334782791712),(1367,127000640020519),(1369,76171514199764864455123152),(1374,3039567),(1377,309521584070549409864685453341),(1383,114852565094406983399596124),(1385,127008761258150),(1386,792729753094414482),(1389,16617195862012337906097615151594356742),(1391,101167351988371),(1395,1085492869287542944),(1397,1121521666105155791),(1403,9187564032779745624237),(1404,1121521666105204940),(1411,1139547610493149365),(1413,1121523865262686420),(1415,842273746773524627),(1420,9187564044322335940742),(1426,1026942225639629000),(1427,127006881923177),(1431,1135039612819472587),(1448,9335169526511208620205),(1449,12618090910408166268998),(1455,100616052621459),(1460,819741454247182390),(1462,16644489273),(1463,100059182276637),(1467,125359158263965),(1469,9150404814659709632569),(1470,13651153631026661310546),(1471,837766299459616934),(1473,842273196279382070),(1478,117659959222411),(1480,544755278406032920444406988938),(1482,35063091988392191936053318),(1490,66499000698578074529382538),(1491,1040432681274695830),(1492,8523413684433464967302),(1494,118210050654355),(1505,14698332214),(1506,12214550582),(1513,32342566145363964701524006),(1515,100615448510550),(1520,8707700969084058984465),(1522,102266662387880),(1523,101167352037514),(1525,1121528813870399654),(1526,111829881547431942942285874),(1528,8412710711890353062045),(1531,1135039612819210412),(1533,119852807692343),(1534,12148138130),(1535,96218744242314),(1537,8523413693231168536710),(1538,101716571013289),(1540,100616455323795),(1543,75264155684704447117074579),(1548,9298140916629864972444),(1551,810742502202146832),(1554,923341288442667156),(1555,11745247248),(1558,968374534997622918),(1561,125358554357905),(1562,118209782104209),(1564,56826413423925238221193367),(1568,26599578134329822517215302),(1569,102816552026166),(1571,127008962691278),(1574,1135028616763613340),(1576,102266997956777),(1579,138554640228553),(1585,131957033476281),(1588,136351924822103),(1590,9150242661980829327447),(1591,76171477306276164662591656),(1594,1080981022584717456),(1597,120407731691654),(1600,96768768655499),(1605,1026938926500774048),(1606,1026942225773961431),(1610,13208386729564038815782),(1612,1067455378080784550),(1615,103916131229846),(1619,9298194954321929101383),(1621,614091105974070521880817033383),(1622,12349530247),(1623,100616052646035),(1624,75264635363083714307678375),(1626,10738180177),(1627,8412544060559849750675),(1630,1121530463808970936),(1631,828762948495360138),(1632,1121523862846480534),(1638,118209782366271),(1642,1026942225639727261),(1647,74962256293718160435437736),(1649,1026919682631073959),(1657,1117010367546597430),(1662,6899906541816393212043),(1664,136903225057464),(1666,75264524642109965081100456),(1668,1040432681274720431),(1671,1040449723772100783),(1672,8523413693229088161926),(1683,1035926881885814886),(1689,16711983320),(1692,842274297670393994),(1698,1040455773099507878),(1705,1657386792259280913),(1711,1121528813669023904),(1714,1121521665501135008),(1715,9187505490932324892829),(1716,1121521665500774557),(1718,16175038609),(1720,487304290122605574901487157182466651111458),(1721,103916131229862),(1722,990912324880195659),(1725,9187564041576710930589),(1729,108202661326189092844003375),(1730,1121528813870096557),(1732,100065222270992),(1733,11677458456),(1735,1116992772810154000),(1736,828762946549137542),(1737,1135039057962598461),(1743,1121528813870317752),(1748,1117005962520502327),(1756,1135039061318017102),(1761,72846304009446391815987376),(1772,1040432681274458250),(1774,100616790794378),(1781,846779545692618803),(1782,1117010369292337312),(1783,74962256217145972794589328),(1785,136353804664921),(1787,8117553800061904306330),(1792,9150566962940408881312),(1794,12322934004626561294353),(1795,69823804974949731310583942),(1797,842273747645841542),(1799,1035945570160394329),(1802,968376736571383955),(1803,118209782218815),(1804,1085468127255666827),(1807,102816619479187),(1812,131953073193023),(1815,16980508784),(1818,569508639874179046496250413171),(1820,1116995522328051832),(1821,1116972981668593784),(1825,74962293182692814099144904),(1828,1085468127255675049),(1830,13691871407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac1ca80650f41 0x1e8c1f782cf008e 0xaba023c42d0b0a 0x15c08486df03c6) (w 0x10b405283a31812 0x1943eb41838b0a 0x14ac0c18469072a 0xf5c052824b03ee)) (q (w 0x1d9a0c1c42d0716 0x60c3b584110212 0x92c1d181f709ca 0x18641eb80a5008e) (w 0xd7416d86430d1e 0xe2c1f78583027e 0x93416785850f46 0x32c0368c630936))) (q (q (w 0x140c50d4047885a 0x214c16a8c410c82 0x1eac28a867b062e 0x11c17687ad0f5e) (w 0xe2c0368c630936 0x10b406585850f46 0x11e20083ef059e 0x1b6226858b0a1d)) (q (w 0x2db430041838f0a 0x1e6c0c183ef0317 0x6a63c284011886 0x4fc32189711789) (w 0x6a4004818307de 0x4241438172844f 0x33c06981070b7e 0x2f0c3c6842f08a6)))) (q (q (q (w 0x29437980a9015a 0x1e1c39a878f044e 0x1dc35586110e2a 0x6a4004844d0f3a) (w 0xcf454f40ad8306 0x7ac5c841738596 0xb141fd83c3171a 0x177c230810702e6)) (q (w 0x60e08a80db0876 0x6c401c8071009d 0x1e22027c0f501ee 0x2da44bd8adb00c6) (w 0x64054804f019e 0x190c32783d507ae 0xf0c004813f0716 0x1e3c16283ad07f6))) (q (q (w 0x1bcc25e83ef0e6a 0x11843c881830f1a 0xd7200cc0ad022a 0x1e4a027c9710c12) (w 0x241ca8151164e 0x8c0fe81d9087e 0x1b3c1ac80610042 0x1e24573879702f2)) (q (w 0x2da423080191192 0x12f43c881830f1a 0x5cc1f780ad022a 0x1e442ef84610032) (w 0x1e6a00cc0ad022a 0x11146b4879d0316 0xfbc3c880191082 0x660568115097a))))) (q (q (q (q (w 0x1e12011cb6f0e29 0x1b3a038c01901be 0x8c3c881130222 0x1a02011c0710de6) (w 0xd6425e813f0c66 0x2ddc1b6843b0f1a 0x454231879108be 0x2fc422f407180e2)) (q (w 0x129425d84208153 0x3d621d803a815b 0x3de084813b0685 0x16a20a8c5130e59) (w 0xa44187830b10d6 0x4e419984f5088e 0x110412e82ca82e7 0x62e09d8841077e))) (q (q (w 0x6ac28b84a5083d 0x5cc0a8818b0b52 0x4e407b83ef0666 0x251c216829909ea) (w 0x357c47886c081ef 0x3de09d80f70212 0x4cc44881e51a09 0x7342d587b282e7)) (q (w 0x22940d787a48317 0x6a61ac829906f6 0x14640d483710f41 0x3dc2c184f50316) (w 0x62e2c287ad0b0a 0x6a627a83750a31 0x1a5433682330a95 0x93c12885e10b8e)))) (q (q (q (w 0x10f44ca84f08357 0x9f40d482cb0aa6 0x1cc02f8a8d0a32 0xd744bf868f0356) (w 0x1e9c39c87ab0a2a 0x32c0c5856102e6 0x163c2808585085a 0x13d40cc813b0462)) (q (w 0x35c2039c29901ee 0x63c27e40f783a2 0x94c38141738266 0x1bb44fb86f88317) (w 0x2bc23c853d081e 0xd5432780b10166 0xe2c09f804f083e 0x37b417c829900b2))) (q (q (w 0x54423183ef0ac2 0x3fc0848d6516da 0x2c611880490b5e 0xa6c059c0cf08a5) (w 0x15c12f8713020e 0x2cc5af41a980a2 0x6a408686ef1b16 0x8c02a805100ae)) (q (w 0x30cc08480490162 0xb844c880ff0b5e 0x110407f85af06a2 0x1114212843d0872) (w 0x2ce1dc82fe8163 0x10ca0d4c68f06b9 0x94c21941b184c2 0x294411483c083b3)))))) (q (q (q (q (q (w 0x79e0f381e51b3e 0x1d0a0f5c1f30995 0x7ce4bd867d062e 0x89e06780e111ca) (w 0x95415542298a66 0x93e1ef813e8467 0x18403280cb1805 0x21e04382a884a3)) (q (w 0x8a413d82070245 0x16c030858b034e 0x9760af80090392 0x29411d804f17f5) (w 0xfbc0598123012e 0x246c23d857d015a 0x8a41ae837b0c0a 0x69c11580090282))) (q (q (w 0x894116821f0b16 0x1a142178214812f 0x8ca056c35d1096 0x1e7439786e9021e) (w 0x14ec05684648167 0xb6c42586190166 0x40d3800906ba 0x9f4168858b012e)) (q (w 0x71c6238ce304ba 0x15c128815702be 0x1614032806100b6 0x298424e8760812f) (w 0x2ce06583a4815b 0x25c0abc58b054d 0x13c3fa41a78b0a 0x20541fa8700843f)))) (q (q (q (w 0xac2c288188453 0x2163d480850fea 0x1d1c17280650fa5 0x349c234838b0b0a) (w 0x10444a88090b86 0x120409d8137027a 0x8ae23f80df0fea 0xfbc4da80a5043d)) (q (w 0x20543e9833900c6 0x2fb410082e503ee 0x12041648d2708d2 0x1a3c3fa838b0e8e) (w 0x4f409d85c306ba 0x8a2100c0df026e 0xb345a983ef1a66 0x804240847f0932))) (q (q (w 0x214115835d0c12 0x4f409d85c30fea 0x80640480df026e 0xb1c40a84950671) (w 0xa1c34284810592 0x2fc35e8723085e 0x4f409b87470402 0x21406f87f50276)) (q (w 0x307a100c7a90b0a 0x7340ea851d0702 0x120409d8137027a 0x87e0eb880d0906) (w 0x2dea114c0df0f51 0x4dc09e824d122a 0x1ccc380422b8276 0x8ac3d485850e8e))))) (q (q (q (q (w 0xc1c40a835d1096 0x170c11480850402 0x8ae09b813d0276 0x307c028843f119d) (w 0x4245d687010222 0x1040fe821f0b56 0xb2416382c30f52 0x21409d813d026e)) (q (w 0x80418388150f22 0x1ea42c582290456 0x3060608508810b 0x91209bc96b0edd) (w 0x21413b413b849a 0x80604282ca827b 0x240a10fc0851179 0x2144644229810a))) (q (q (w 0x8b604289908457 0x2652122c0851375 0x2145594251810a 0x56042801484bb) (w 0x2a7212fc08515f1 0x2145734269810a 0x9d6042884084e3 0x2baa13bc0850d81)) (q (w 0x2146194291810a 0xabe0428b248553 0x32aa161c085196d 0x21401242c7810a) (w 0xb260428d66804b 0x17ea165c0851ad1 0x2144ba42d3810a 0xbe6042899e85cb)))) (q (q (q (w 0x2dda17dc08519a9 0x2141bc42ff810a 0xb8604282e08603 0x5e2089c0850225) (w 0x21446d4179810a 0xb4604282d08607 0x7fa183c0851915 0x2142ae41ff810a)) (q (w 0xc4e04284c08617 0x19da18ac08519c5 0x21435a431d810a 0xca604288688643) (w 0xdf2195c08510c1 0x21432f432f810a 0xcee04284f28667 0xe421a1c0850781))) (q (q (w 0x214188434f810a 0xd560428d5e8623 0x77210dc0850435 0x21405341dd810a) (w 0x4e0428012814f 0x60a1b6c0851af5 0x2140544183810a 0xde60428c8c8153)) (q (w 0x9c2042c08503cd 0x79e16282bf05fe 0x133a1bec0af086d 0x8841a543858a1a) (w 0x98c012862a8443 0x16143cf40258272 0xae45be434b8f96 0x1a3c3cf80df056e))))))) (q (q (q (q (q (q (w 0x14ec1e2439186ba 0xd321ccc2b70572 0xacc09f83ad8c66 0xee614c83b1856a) (w 0xad415983ad0131 0xee61dc87b6875b 0x141c1fb43bf80ca 0x1cc405786f68783)) (q (w 0x16dc26f83c10f72 0x2641b286430ce2 0x37c06583bf0106 0x1e7c1dc82990462) (w 0xadc159824e8107 0xd1c01884d6849f 0x25fc4528957091a 0xad4159835d06f6))) (q (q (w 0x20c3e082990572 0x129444940318f86 0xacc1ae897f091a 0xdec4ab84d709be) (w 0x1f043e182b905da 0xc43db82b50106 0x255c32382ac8063 0x31437b408386f6)) (q (w 0xad404187c2818b 0xa6401887c50572 0x20e0d4852a8063 0x1e7a018c0310f3d) (w 0xae404142ad81be 0xd2a041c2ad056e 0x1b4a1a5c05f050e 0xd2c21987190226)))) (q (q (q (w 0x4fc32183d507de 0xd2e15982b70536 0xf541a580c70ded 0xacc127813f0c86) (w 0x1f32063c29b056e 0x168c208841f042e 0x1bdc1308083078a 0x52c1f784010f92)) (q (w 0xeb43db80c70f72 0xaec15b873d0572 0x31e243829b055a 0x2fc0eb80ed0495) (w 0x1e1c14d821b0f8a 0x582076c1090062 0x118c3e284a506b2 0x1f242008a510af2))) (q (q (w 0x173c07687cb0732 0xf1416d81f70a72 0xab415b82b90106 0x3b606381090536) (w 0x93c32180c507a9 0xa6c15b82b3027e 0x1db407687b9018e 0x124c05f887c818b)) (q (w 0x20c1ae81f712fe 0x1f0414d82b90566 0xc43c3876d018a 0x12942bc87c8818f) (w 0xf5441e83ef0ac6 0xd74321853912fe 0xae4159813f078a 0x1f04156829b056e))))) (q (q (q (q (w 0x31c3dc876d018a 0x17ac2fa811e818b 0x20f40b88153018f 0xd7410b897f0926) (w 0xae41598083078a 0xc415b80070006 0x20e15680c5036e 0x5c40a9853f018d)) (q (w 0x124c41e85250a56 0x190431e8865127a 0x1ee437b83f507aa 0x1f04041879f0baa) (w 0x1c00182b90566 0x6dc0188787056e 0x1e15687c9018a 0x1e1c06284f90559))) (q (q (w 0xe643e540838062 0x20c15687c90b0a 0x35cc13640c7800e 0x14e40fb85a91a12) (w 0x96c0d485250a56 0x2b4c17a821f19be 0x31c1c887cb0196 0x1f24003815f0106)) (q (w 0x31415682b70572 0x54a003c0310f0e 0xacc249883d02e2 0x6dc01880030572) (w 0x140c41f4003818a 0xc2db81710bda 0x21944ab83470926 0x2e542928691114a)))) (q (q (q (w 0xadc15c82b50566 0x25b2001c2ad0576 0x16dc26e852b02e2 0x255c49e8493107a) (w 0xacc320863d10ca 0x143de82b9056a 0x3140db82ad056e 0x129442b40058f86)) (q (w 0x141ea83ef0af2 0x1f043dc80030a72 0xacc1d880830baa 0x31415b82b9056a) (w 0x1e7c01887870ac2 0x16da001c7b7000e 0x1924338840f0b22 0xae415a8365078a))) (q (q (w 0x1eec1a282ed056e 0x1e7c2c287cb0b16 0x116a001c003055a 0x2dc45840058b4a) (w 0x3540334007817a 0x9aa006c011001a 0x164c71440318222 0x53c21680f28107)) (q (w 0x302408283a2818b 0x10b423484930282 0xb5444080330f5a 0xa643c28e170f46) (w 0xf6c320886505da 0x1e1470b87a305aa 0x5ba063c2ed0532 0x1eb421687a5062e)))))) (q (q (q (q (q (w 0xfbc22f84250872 0x385c3d182ed018e 0x1da2063c2990f0a 0x1e9460483cf0282) (w 0x10b44b4873b07ba 0x33c3d6806100b6 0xb5424388810066 0xa643c28e170f46)) (q (w 0x10b2063c0c705da 0x220414c878509f2 0x3b406387aa81db 0xcc0308968818f) (w 0x47e44082990f0a 0xa643c28e171be5 0x23d465a88d88297 0x1eac0a5842d05aa))) (q (q (w 0x41439d809111be 0xcc067806100b6 0x385c3d1888105da 0x3cc3d282990f0a) (w 0x31c0794033823e 0xf2c1ee4091823e 0x1722063c2ed0816 0xf52082c7b5109a)) (q (w 0x18cc321834d1aea 0x124c34e866305f2 0xbb416a8141038e 0x3934211414b9102) (w 0x1a7403782f906ea 0x92c22182630666 0x1e1428a814b0492 0x1be44087ab0532)))) (q (q (q (w 0xc9415f83751c85 0x58622184228297 0x41621284390209 0x29140e389970709) (w 0x52c21181610b06 0xa643c282ed068a 0x2204030805b0e76 0x1bc3d98805020a)) (q (w 0x1e9408a81010206 0xbbc4278d5280df 0xbb43d98805094e 0xac4167884c8203) (w 0x1ed2082c6890c32 0x78c082897d059e 0x1eb404182ed06c2 0x32c2082c2990f0a))) (q (q (w 0x2a9465f8c810a72 0xffc27089ef1132 0x93414f82cf0f6a 0xd8408087ad020a) (w 0x45408b86d103c6 0xbb43d581091102 0x244063806f0106 0x922063c2990f0a)) (q (w 0xb420682030146 0xbb41a280bf199a 0x41644082990f0a 0x7dc29c868d0925) (w 0x924123857d0282 0x116c21a8af68297 0x22fc70283590f5e 0x71c24986630c66))))) (q (q (q (q (w 0xbb416a88810282 0x73464c8be082c3 0x186431982b1117e 0x220417686650cc6) (w 0xed41628ba482df 0x5bc24684a51616 0x5842218583109a 0x52c126826317ca)) (q (w 0x4241a281150a2a 0xfbc17687ab05aa 0x25a402b86d100b6 0x1e8c0638df30a12) (w 0x1e144408091020a 0x2ec068414b8532 0x1e14440814b016a 0x2af41a640d18532))) (q (q (w 0x40c12581f717da 0xc5c14c878505aa 0x10a42f9414b85da 0x2f4c01a818d0d76) (w 0xfcc0a581410ed2 0xa6c08a87170dea 0x6641c582d50f4e 0x145400182ed062e)) (q (w 0x3cc3538be50f5a 0xfbc6f980d10f4a 0x1e1408287a3018e 0x3143d580910532) (w 0x53c07680f2806b 0x1e1401a84f9006a 0x15ca01ac8810532 0x31446848d0f05ba)))) (q (q (q (w 0xa643c2815509f2 0x312048c0351102 0x1e1401a82650856 0x20a062c8810532) (w 0x20143d18df30eca 0x2f9c05280bf1c32 0x1e1401a81550492 0x31e3d988810532)) (q (w 0x40410640d18f56 0x47c037808301db 0x37cc3d5838b0f4a 0xb43d182990f0a) (w 0x38645ff406f81a2 0xa643c280351c92 0x3b401940f39102 0x1bc28580f30106))) (q (q (w 0x314068802d1be6 0xd40aa80910f56 0xce44082990f0a 0x184640850b0e75) (w 0x1e1401a81550302 0xb8a037c8810532 0x119c1668691114a 0x4043d58d110942)) (q (w 0x15c0378ddd0da2 0x37cc6028c8100c2 0x9940168181030a 0x220401a815505da) (w 0x1be14c87850106 0x2443d580c5018d 0x652019c03300de 0x1e140198e491c32)))))))) (q (q (q (q (q (q (q (w 0xd409988810532 0xd62c281568067 0xca037c29b0066 0x10401a40838b16) (w 0x2462c28032806b 0x1ba062c585054d 0x1bc02d80331a72 0x2394015852c818f)) (q (w 0xcc07080e50176 0x1934452834c81a3 0x239433e8227062e 0xcc07080e5068a) (w 0x3b603082ed05aa 0x344076820b0085 0xa6c06240438066 0x3a40218033018b))) (q (q (w 0x3a406240438066 0xe9431140c58066 0xb417683450252 0xcc07080e5018e) (w 0x10e02180c500c2 0x1f8401580910fe1 0xb401980e90086 0xac3f84043818e)) (q (w 0xcc2c587e10b0a 0x1d2a048c0c7005a 0x129c177402b8056 0xa6c015889e818b) (w 0x20c2c2805b1c3e 0xae019806f00c2 0xc5c1ac85190db1 0x198c319834d0836)))) (q (q (q (w 0x134c16a84690926 0x89429383150366 0x71c2c5827b0b0a 0xbb40af80570392) (w 0x5f40a08091005a 0xac12080df047a 0x1bc0218033018e 0xae019829900da)) (q (w 0xdec45283170699 0xac09f402d8056 0x10e01582da8067 0xd02036c02b00ed) (w 0xac04a406f8056 0xc612980308107 0x246015814d06f9 0x164c5af8117026d))) (q (q (w 0x1dc04186110f2e 0x3843838e2f1b26 0x1c1c086802b0f5e 0x8843ec40778e52) (w 0x118c22f83590592 0x261c1f783f1105e 0x202c3ac807f009e 0x1fac05287070ff6)) (q (w 0x190c31986bd016e 0x1ebc03b8115027e 0x1ebc06f802b02b2 0xc1c220846080ef) (w 0x25601581be80ff 0x1dba063c02b0379 0xac11c40d18056 0x3ce015823a81db))))) (q (q (q (q (w 0x8da080c02b0555 0xac2fb41058056 0x4a601589fa823f 0x2b0a09bc02b0c01) (w 0xac1ae413f8056 0x55e015837a8297 0x16fa0acc02b06fd 0xac1ca41618006)) (q (w 0x5c601581fc82df 0x1a120bec02b0775 0xac35141818056 0x63601583f8830b) (w 0x114a0cac02b083d 0xac2de41998056 0x6ce01585a28353 0x125a0dec02b091d))) (q (q (w 0xc21441bf8056 0x7f601584c4838f 0x13aa101c02b09cd 0xac02f420d8056) (w 0x6e015801a80bf 0x104203ec02b00f9 0xac0f042178056 0xc01583b283c3)) (q (w 0x84601582108007 0x66a06ec02b01b9 0xac07d419b8056 0x33601580cc81f7) (w 0x13a10dc02b0465 0xac078404f8056 0x51e015814681e3 0x21a044c02b0111)))) (q (q (q (w 0xac0cb40878056 0xae015837c832f 0x272110c06d0c21 0xdb41aa409d8022) (w 0x89e0108b7e844b 0x5aa119c3710641 0x10404b416582ca 0x5ae00883c6812f)) (q (w 0x8de660826307c5 0x63408081e31b1d 0x37da11cc0430c32 0x754063423b84ea) (w 0x32544328156847b 0x93e13e805e8483 0x1bc01985231105 0x6e12b80af0036))) (q (q (w 0x954175852301d9 0x96e321803281db 0x20da14cc1cd0129 0x5c214dc70d04c2) (w 0x97c528429f974e 0x8745d342a782ee 0x7b60f683bc843b 0x1c5a155c90902e1)) (q (w 0xbfa156c6871166 0x42c39742b1871e 0x42c37342b38dd2 0x784394410b8e5a) (w 0x12dc1f641e18e5e 0x36422b42b587d6 0x2f605e8109020e 0x1a415bc1110da1)))))) (q (q (q (q (q (w 0x2f605e80550573 0x60e21d818308bd 0x50c15981810215 0xc4419880a70552) (w 0x270c2318425086a 0x29e034810908be 0xfec1bc817901fd 0x2fc0c18583014e)) (q (w 0x60c4268109020e 0x4242c18107017e 0x195c0868068814f 0x2f405380e701b6) (w 0xea053c10911d6 0x8b4054845f0562 0x42e084846281cf 0x50e084803b08c1))) (q (q (w 0x43439681810e5d 0x28ac21282fb109a 0x50c200810900fe 0x42e02c80690216) (w 0xaa439d80b71221 0x42c1bb822d017a 0xae402882b9014e 0x2de0f48170814f)) (q (w 0x37aa085c3770459 0x294043806f04fa 0x29c08380bf0046 0x2fc01182530212) (w 0xf40348109020e 0x5c4072805112de 0x1952020c0a70082 0x2f408480a7175a)))) (q (q (q (w 0x29c09e845680df 0x1a020c04100de 0x19a45b686bd026e 0x115c22280f507de) (w 0xe046b684630966 0x2eb405e8c2d00de 0x1e02080a70212 0x79c2c580e7060d)) (q (w 0x104003805101fe 0x1062003c109014e 0x17435e80590c6e 0x4240538bad000e) (w 0x1e0538457017a 0x14e42d3831f1055 0x5c2020c27d084a 0x63c0b8406f83ca))) (q (q (w 0x29e4b887fe810f 0x1e243c6816f0f25 0x182407683d6817b 0x6f2073c84b0c0a) (w 0x13c1d340ed815e 0x52c0578609009f 0x18fc0b840af817a 0x182407380a6817b)) (q (w 0x39e0f28172814f 0x1ed207ac84d00bd 0x50e3d985a1026e 0x110a0b9c805042d) (w 0x6ec3ac418387ca 0xa8c025411b8236 0x1a840e9835b0006 0x1ebc3da84e103ae))))) (q (q (q (q (w 0x1e9c3d087b30f5a 0x12e03686ab0cfe 0x1ed209bc1370e19 0x1ecc3d687af0336) (w 0x66e2848170831f 0x135a0a3c1470289 0x137c25780f1006e 0x2dfc0a082c7192a)) (q (w 0x84c0db87ad0f4e 0x201402f40378626 0x6ee5b6821681e3 0x6f641080750ffd) (w 0x1e843d580750f49 0x367c042892283cb 0xcfc294849d13fe 0x2c1c68240858976))) (q (q (w 0x27fc0f6834303d2 0x24aa0f3c4bb125e 0x79c180833f07fa 0x131c00941e78976) (w 0x7a606588948027 0x23420f6c0cb1a89 0x9c28c421384c6 0x97c23e83e8804f)) (q (w 0x2120bbc177054e 0x128a0f3c0cb03ce 0x100c3b041838306 0x97e132842a845b) (w 0x1ecc37a8c690035 0x6c37a42a38f46 0xa9e46187dc8037 0xac623089cd0705)))) (q (q (q (w 0x1f746d482a70189 0xbba062c7d90faa 0x96c0f2425784ae 0x1eac04886f483cb) (w 0xc3c3a6425b8f66 0xb3459783568567 0x8bc3d5894d094a 0x95c3d9422f8a2a)) (q (w 0x85439642578dea 0x20041b08210842b 0x20c437487df194e 0xbec45382fe8423) (w 0x6c3d9426984d2 0x5540b8401b9be6 0x5760ae817082ab 0x19a030c06102e1))) (q (q (w 0x72c0b84067836e 0x64e0db81928397 0x5c20f7c1b703dd 0x57c0b841918322) (w 0x16e02d817082bf 0x5c202bc05702e1 0x1940b841c98392 0x7160e2817080cb)) (q (w 0x248a0b3c1b702cd 0x6dc71a42b9836e 0xb160db8ba88577 0x5c2163c1b7075d) (w 0x2b540b842c996a2 0xb6e6138170859f 0x2c6216eccbf02e1 0x2ff40b842eb836e))))))) (q (q (q (q (q (q (w 0xbbe1e9817085db 0x5c217acd0f02e1 0x6dc3564227844e 0xc060db876685f7) (w 0x1b2a183ce4902e1 0x6dc506430f836e 0xc4e0db85c08623 0x1d5a18fc87b02e1)) (q (w 0x6dc3df4321836e 0xb4616881708663 0x5c2199c4fd02e1 0x6dc101431d863a) (w 0x5960db81648407 0x5c216cc2d902e1 0x6dc06e40018002 0xd0629a817081bb))) (q (q (w 0x5c2051c0a302e1 0x70c0b840e781ce 0x25e04b81708387 0x321a3cb7f02e1) (w 0x8740b8400d836e 0x7a60f48170836f 0x5c210ec25f02e1 0xdc0b840b38166)) (q (w 0x3060608170806f 0x41a024c0070091 0x5c60038109120a 0x95c1db8aaf0055) (w 0xae3d986f518d2 0x1b4212bc27d0319 0xd2e0f1825f80ae 0x1bd46f980ed0f41)))) (q (q (q (w 0xd360328049000e 0x1c946b680b703b9 0x1c0c088810d0dbe 0xd2c0d9434d869a) (w 0x464197434b8bb2 0x213404186f48233 0x2a414882ca86af 0xcbc15e4291822a)) (q (w 0x1eac6c187a086b7 0xd960f181b286bb 0x116a1b6c05701fd 0x176410b421f843e) (w 0xa4415e43778f5e 0xade15b86f486f3 0xcbe15e8109065e 0x45c170810b00fd))) (q (q (w 0x1c1bc801a80ff 0x8d4044401b8092 0x7943d082d517da 0x42e3d587ad0f4a) (w 0x1f5c40d81fd0dc1 0x8d61a587ae83cb 0x10942308359035d 0x1e9418b838b081e)) (q (w 0x1eb400d85830f42 0x193c31980490212 0x6be11a801b8066 0xfbc21282f70309) (w 0x63c0a18acf054a 0x1aac08482310f66 0x1ebc3d6823500da 0x8d419781af0f6a))))) (q (q (q (q (w 0x46e08e811a831f 0x476270828502e9 0x6c0bac377031d 0x42416582bc835f) (w 0x74c1968002850b 0xa143d985a1159e 0x75c35084e106b2 0x1e9c3d687af0f6a)) (q (w 0x1b4355867f0462 0x173c08d81af02ea 0x46e216818f0086 0xb2a0bac02b0011) (w 0xc8c1ac884d022a 0x1ed40eb87ad030a 0x8d408d86b70f66 0x138c12f418f8f5e))) (q (q (w 0x1ed427080650f42 0x1b433f87ad0f5e 0x13541a441af8236 0x8d611e84e306c2) (w 0x74c00183631271 0xa143d985a10096 0x13840c2867f06b2 0x75c08d87b500da)) (q (w 0x1eb43d7818f035e 0xe11887390f4e 0x12e41582350dd1 0x3fc6f784450bbd) (w 0x104a08dc0070212 0xd24069835f038e 0x1e842c1831b0f4a 0x1bd4055816100ca)))) (q (q (q (w 0x77c14485c50256 0x7ec0fc80570da2 0xd1c0a0810501e6 0x18cc32781cd033e) (w 0x6c2d5805f0c16 0x1cc2c780430066 0x1eb43d387390006 0x10b411885a10f66)) (q (w 0x24403f80088037 0x8c43d586f50da2 0x182c12a84330036 0x35b2048c01b0086) (w 0x73404886d103fe 0xc00d85ab0866 0xada00dc7b304aa 0x24615e84451ada))) (q (q (w 0xa2200dc0030036 0x4140b680ab83f2 0xd1c113814102d2 0x17c0d981cd033e) (w 0x1ce4039858f0462 0x10c30580030f4e 0xbf433c84b881a7 0x5a40448c9502da)) (q (w 0x7341a382270282 0x17c0d9828304fe 0x1ce42b080730a02 0x25fc3d587ad0f4e) (w 0xc00d842d0296 0x74405540738462 0x17c0d98105033e 0xa72055c0430c16)))))) (q (q (q (q (q (w 0x3da095c189039e 0x17c0d980ab04fe 0xc28085150356 0x1e9c39c85610b1e) (w 0x52c347897f029a 0x6c02185cf0256 0x34a055c7ad0f56 0x10b42ec80ab00e6)) (q (w 0x22dc12881ea80e7 0xc11880730976 0x244001401b8036 0x77422f401b8036) (w 0xfbc42681cd022a 0x1ecc0a1821b0b56 0x1ce001801b0462 0xd5c048c1150449))) (q (q (w 0x6c036861100e6 0xd3c15140738006 0x1c08480030216 0x1a3c03980650092) (w 0xdc411740ab8296 0xc118851506ba 0x2ac00d814b12fe 0x2bda055c0730092)) (q (w 0x9c19940d380de 0xd640df4027817a 0x1e843d2800901ef 0x1940a782690726) (w 0x16ac42681cd022a 0x1eb400d82310436 0x1764080410b8006 0x42c3d98091109a)))) (q (q (q (w 0x1b430880ab0006 0x202085c7ab0036 0x414079828103a2 0x1b430881010366) (w 0x4ac2ec80430c16 0x1eac3da810b029a 0x2ac39c87a70f5a 0x20600d80430b9e)) (q (w 0xc04081090699 0xe0405b83928157 0xa1407b87a4816f 0x1243d687ab0f42) (w 0x406112836c81ef 0xc05580810212 0x10c305825a8157 0x2ae05580810092))) (q (q (w 0xd3c07bc37901ed 0x20408480ab0006 0x45413481748103 0x8c43d9821b109a) (w 0x1b434d86110102 0xcc32180430c16 0x202055c01b0006 0x182c036869b0056)) (q (w 0x12401986430086 0x17640d9402b8156 0x1cc11f8bf7039a 0x20401584bb0036) (w 0xdc419f40738006 0xd5412e833b06e6 0x315c0398109000e 0x20400d802b0976))))) (q (q (q (q (w 0x44438240038006 0xc3c2401b8dc2 0x1b4440283648057 0x20602b80738f5e) (w 0x10041cb8233043d 0x8c0dd87968157 0x65a085c0650006 0x1c5a095c065100a)) (q (w 0x1b4439d810f195e 0x4ac084805900ba 0x10ca085c0630216 0x1941a2893b100a) (w 0x2a3c15982ae821f 0xdc444b861d08c2 0x42c0878109000e 0x17403188e28257))) (q (q (w 0x3c20a1c0bf0742 0xa3c28540f1909a 0xcac17c812d08e6 0x1184514805d0452) (w 0xdc444b861d18ae 0x42401180630216 0x42e001812b021e 0x64065800f0625)) (q (w 0x47610c811c821f 0x1ddc194800f0ec1 0x130a007c371068a 0x4ae1a18a0b05be) (w 0x10a0a6c0bf140d 0x5860eb80b508ba 0x5340658c0f1489 0x17402941438286)))) (q (q (q (w 0x3642029c0630742 0x65c126816100ba 0xac03180650f5e 0x40c0e6845c829b) (w 0x10c30e80ab066a 0x3c1b88065051e 0x3e0a6810b0056 0x2594188857717cd)) (q (w 0x1d6c14a8749165e 0x53c1cf80531462 0x3c0158063085a 0x194001814d06e2) (w 0x21ac6b6400f8216 0x32c0878a4b03de 0x257425d80650006 0x3c1b889ff068a))) (q (q (w 0x2faa029c14d0216 0x7bc65e817b05be 0x4c1958d6d0572 0x12ec4ae89ff00a6) (w 0x3c00e814d06e2 0x42c1bc810b00ca 0x60c05f83e8801f 0x1ae4051401382be)) (q (w 0x14e00787a0803b 0xe8c0af801d0895 0x7600780c1017e 0x28e030805b11c5) (w 0x2ae00786b90039 0x1e843d583d90da1 0x246c02b800f0f66 0xa9c01740c182ae))))))))) (q (q (q (q (q (q (q (q (w 0x383c36e402f8f9e 0x68401782d5037a 0x934445805e8217 0x2ac3c2410f8492) (w 0x9642f440ab8006 0x6cc0c681530346 0x78c1b0863909c6 0x12ac02b86f50da2)) (q (w 0xb540448515091a 0xc39c87a70f42 0x2194452891b001e 0x1eac05587a302ae) (w 0x1d2c03a87428113 0x13402081b48157 0x28e4002817d0392 0xc1403e8141057e))) (q (q (w 0x110c1b58579059a 0x27e449283eb0672 0x13b4109801511a6 0x100400e80bf0022) (w 0x874007806d0d56 0xfbc4d581b2800b 0x1b440b781e31aa6 0x19fc00787a10f4a)) (q (w 0x2ec0cd404180da 0x1402087a2809b 0x224040802b00ae 0x53c002c7af0f56) (w 0x16c030812c8083 0x3043d7407d89da 0x194c22488b08113 0x15e403085390cfa)))) (q (q (q (w 0xac4193830d084a 0x9f461282510402 0x31d4126805f0142 0x46402d82cb05ba) (w 0x1aac007811509da 0x16c16e40a180da 0x213402f824d070e 0x81405080c1885a)) (q (w 0xac020800508de 0x15409640058112 0x45c47680510083 0x20146f98aa88113) (w 0x30d43d787b30f56 0x1401581170602 0x112c01483a28143 0x3c05f8331056a))) (q (q (w 0x1ce05080728053 0x93413b80790551 0x4641918217109a 0x1408b87af00f3) (w 0x122c04a407380e6 0x1eac3688d5305c6 0x25bc48d800f0f42 0x1cc0ab88c5114a)) (q (w 0x2ca002c7af000a 0x10b402380cb0026 0x57c0078119109a 0x279c14f4013800a) (w 0x129412682ab0afe 0x1b440f183cd0366 0x55c48d800f0f42 0x1b430881a90026))))) (q (q (q (q (w 0x16002802b0102 0x28c05d805b0ca5 0xac002801380ee 0x11e3d78173000b) (w 0x1eb2039c11700f1 0x1e602986d1046a 0x246c04c863300e6 0x140238157118a)) (q (w 0xbe422f40058f5e 0x5e2023c1170abe 0x11c202840705f2 0x1ce03e80fe808f) (w 0x20606a80510259 0x140118055057a 0x229403c40a18006 0x1cc0ab891b118a))) (q (q (w 0x28400280030046 0x14084835b0f5e 0x2b7c0288d9080e7 0x1014154407980aa) (w 0x3642050c2e104ee 0xcf454f80d7195a 0x13b4680838305fe 0xada051c2cb18ea)) (q (w 0xaa002c00500e6 0x1ce00284bb03d2 0xd9c1d584f50685 0x12ec58388b704a2) (w 0xbd40db826c8167 0x15404040d5817e 0x1eb41c5815881af 0x35b4212807f0f46)))) (q (q (q (w 0xdbc3da407f800a 0x1e843d2807f109a 0x146b68425001e 0x22406b806d0d56) (w 0x45c1c084630032 0x1fe3d98003000a 0x1d4c096803f0475 0x34230827108be)) (q (w 0x160c078403f81b6 0xfa044c02b00fa 0x1400781150876 0x63413081c0807f) (w 0x1fc2c1884d00be 0x1ecc0158089007e 0x7340ed80368113 0x20143d585150366))) (q (q (w 0x255c43280050da2 0x1403f82c902ae 0xde044828f0056 0x7a417784bf01a9) (w 0x1ecc0158005006e 0x1b44402826a806f 0x2134075818c8113 0x1b4308808881ab)) (q (w 0xde01b807f01b7 0x32bc02d806b05b5 0x424001802300c2 0x1fe05b80fe80d7) (w 0xdc084800500d6 0x1b7416a8e0e80d7 0xb1a017c02f0342 0x264321802f014a)))))) (q (q (q (q (q (w 0x3c00680070092 0xc01b8023007e 0x20415b403f80d6 0xdc011803f0712) (w 0x15471d403f8006 0xfc38581110dce 0xdc011800f001a 0x22c2006c06b0006)) (q (w 0x29bc0c088ed00a2 0x10940588ded109a 0x1c0848d6d0702 0x3fc00280030046) (w 0x11ac0a8800d006e 0xe8a006c037001a 0x1d438140378246 0x13a01fc6f90dfa))) (q (q (w 0x12027c0330c86 0xe8a035c00d0122 0xac0268c7b01c6 0x5412280d280eb) (w 0x74200821311a6 0x34015821d000a 0xc9419b84f6803b 0xb0c52282f90846)) (q (w 0x73412681c90d3a 0xdc0c6805f021e 0x874007807500b6 0x160c4268293009a) (w 0x1ac006802b000a 0x34002834f0206 0x1eb416a802c806f 0xb63d187a50f56)))) (q (q (q (w 0x7600e803700a6 0x7401bc10900fd 0x34039806b000a 0x11c2c180d4803b) (w 0x11e00e800d00d6 0x14c01580290059 0x195a014c01d008e 0xfc07f810d00a2)) (q (w 0xcc15d8643014a 0x1241a7830108d6 0x3c01580290212 0x740358005001a) (w 0x173c14c81768053 0x10c0a08237017e 0x32c5f58a77015a 0x12ec00e800f0b06))) (q (q (w 0x760028029001a 0x1400781e7051d 0x27e42008450805b 0x1401680bf0166) (w 0x34014802b003a 0x10b200ec14f001b 0x35c0444029801a 0xac036861100fa)) (q (w 0x3401580c1005b 0xa46268408808f 0xe0401d84631452 0x11c06d8d6d022e) (w 0x34007801d005a 0x35c15b400f800a 0xe001800f0046 0x29bc00383811bd9))))) (q (q (q (q (w 0x3c08480030052 0xc07f8005003a 0xe1c16e4003801e 0x93404880f4801f) (w 0xac216805b001e 0xdc0028003001a 0x3e00180050122 0x754368811700f1)) (q (w 0x3dc02f818d049a 0xa4426800f0056 0x140018091003a 0x3c11f812a801f) (w 0xc015801d00f6 0x1614001c005001a 0x360e680cc800b 0x322007c58b0005))) (q (q (w 0x20a4415819d1282 0x76036869b0f2a 0xa014c2070005 0x3a4001402b8516) (w 0xde0728002805b 0xa01dc2730005 0x9e4001404781b2 0x14e0708002809b)) (q (w 0xa035c27b0005 0x82c001407381be 0x1e6043800280eb 0xa03dc1910005) (w 0x9bc001407f8412 0x21e14680028103 0xa044c8e50005 0x2c3c00140b39706)))) (q (q (q (w 0x30661c8002816f 0xa064c20f0005 0x33f400140d3975a 0x35e17d800281ab) (w 0xa06cce150005 0x245c00140db861e 0x38671c800281bf 0xa071c1a50005)) (q (w 0xb4400140e58a8e 0x3ae315800281d3 0xa022c0450005 0x27400140f1863a) (w 0x3d616c8002813b 0xa000c0010005 0x39c00140f78682 0xd601a800281cf))) (q (q (w 0xa04bc0970005 0x1af40014103834e 0x960128002821b 0x1b3a001ce0b0005) (w 0x3aa087c797041a 0x3aa088c26502aa 0x7c43fd412b8446 0x36e40a2414d8f9e)) (q (w 0x39c18f8bf6828b 0xb4c13180ea829f 0x54608880790392 0xab4044808f0e85) (w 0x23e0298037019e 0xa055c0ab0c45 0x37c16e415380b6 0x55612b806a81bf))))))) (q (q (q (q (q (q (w 0x1c543ce828701a1 0x586110815980e2 0x41c052802f0001 0x4a40f04169806a) (w 0x2db4002801d0422 0x2402b8169022a 0x1864019864300ca 0x7600780350086)) (q (w 0x116c06283590835 0x33c2428199084a 0x193c3198009003a 0x534036869b0066) (w 0x3c0ab886500ca 0x11c4062401d806a 0x19f41848742818b 0xfbc062801882db))) (q (q (w 0x21940a6838b003a 0x1b40ab86430d36 0x3c03280090066 0x106c23a4019806a) (w 0x76019863300be 0xd640e684ff08b5 0x4545b6801d019a 0x14073800902d2)) (q (w 0xd403280330c86 0x134006814e803b 0x2db409b400d800a 0x741f780af0002) (w 0x19400c8005001a 0x3601a800f0012 0x1d0c31181fd0ca5 0x1ca00cc06105b6)))) (q (q (q (w 0x3b4311400d801a 0x763a186ef18da 0x190c007802f00e5 0x41c05280010066) (w 0x42401a800900ca 0x18400e402f801a 0x19401b80530046 0xd4004802f001a)) (q (w 0x34404180b8801b 0x2402d8018803b 0x43a00cc065006a 0xfc035827d0106) (w 0xcc32180a5011a 0x10c30c801c8047 0x11d409086d8803b 0x74087402f903a))) (q (q (w 0x8c086802f003b 0x8442708147030e 0x1400c807703ca 0x255c019863300ae) (w 0x24032800f02ae 0x32200cc073006a 0x18417680f7052e 0x64073800d0122)) (q (w 0x20c37c4023800a 0xa40aa402f88ea 0x9c00a81cd038a 0x227200ac0e7017a) (w 0x541ac841b005e 0x6404880050046 0x19400780330c66 0x167a00ac00d006a))))) (q (q (q (q (w 0x660cc897b062e 0x200438f8bfb0251 0x193c01780190047 0x9e02186190066) (w 0x33c0048485000a 0x194019864f008e 0x1cc01a8015005a 0x9f40c380c0802b)) (q (w 0x31341e48145013a 0xe0c21280b10836 0x118c4e1845f06b2 0x424004804f07de) (w 0x1b435580330c66 0x41c0b88073014a 0x54084803500ae 0xdb2014c00f00ca))) (q (q (w 0x40400a8029008e 0x3600680150212 0x56074808703e9 0x31ba014c15d0245) (w 0xbe13e818d039a 0x377407b81c9016d 0xfe006806100f6 0x17c06882610171)) (q (w 0x1ac13e807d01fe 0x10c30c80570026 0x54c01f80f5001a 0x92a026c00d00c2) (w 0x14c014803b1bba 0x5b444d403b806e 0x184029803701c2 0xd40ab886500ca)))) (q (q (q (w 0x1fcc09640138026 0x14c014801300ea 0x4e006804d006e 0x1ac03e80ff005d) (w 0xfc183800500ae 0x1840a9800d0026 0x3401d802f801a 0x2240f9889a8077)) (q (w 0x193c01d80f10fe6 0x14c01480650066 0x1cc01780cf006e 0x4e01a800d0026) (w 0x17c02d824d01bd 0x1ac13e801501fe 0x4c088815100ae 0x54c006402f801a))) (q (q (w 0x2d7c084805e8077 0x9341318297025e 0x244035827d01be 0x544002803b005e) (w 0x16c009800d00c2 0x2ec0558bd68027 0x184001402f814a 0xcc321802f0496)) (q (w 0xdc02980650052 0x3400780730026 0x1e5c10d882e801b 0x21c01583148027) (w 0x1b3c0f1813e8053 0xb3a015c79d0f1a 0x29840bb80c10116 0x3614037838d06a6)))))) (q (q (q (q (q (w 0x70c0728343125e 0x3400280730196 0xfe04b80728077 0xfa026c00d00f2) (w 0x30408640758272 0x4cc02b8015802a 0x184411c801280f7 0x414015401380da)) (q (w 0x7dc03b8b6d0002 0x4c13e806b0192 0x52c30284d10282 0x4cc02b80cb001e) (w 0x40c002807b03c2 0xdb4006804d006a 0x13401a810300f6 0x3403a8073001a))) (q (q (w 0xdc030812e8027 0x4c01f802b80a6 0x10141f04013801a 0xb045fd403f98ea) (w 0x11b42be80a501e6 0x4bc133803f0752 0x9f4040810f00b6 0x32c6018141001e)) (q (w 0x52c30280330c86 0x140308065002a 0x1e401580570026 0xd408181390266) (w 0x414367403f801a 0x1c32026c2a103c6 0x8c12980ef023a 0x11d402681590366)))) (q (q (q (w 0x7dc03b801d121e 0x5401f806b0192 0x184433f89570c0a 0x1b40ab814b0282) (w 0x121c065800f1806 0x4cc00980050ac2 0x1e4015806500c2 0xd408180570272)) (q (w 0x21c07f4013801a 0x5608481070182 0x1e401580570026 0xd400681030272) (w 0x33cc0ca401380e6 0x7dc5278105094a 0x315c5b6824f00d6 0x32c00280430c16))) (q (q (w 0x72c0a0800100ca 0xd4081807900de 0xac02b803b002a 0x34081813900f2) (w 0x60398013006a 0x57c01a806503d9 0x6039800d0002 0x1c32006c4a50631)) (q (w 0x4e4008837130e 0xbac0b381350951 0x7c033401581d6 0x29d4377401d820e) (w 0x14c01b80b301c6 0x1c1c25a86ea8047 0xae26482530e1a 0xd6092812700d5))))) (q (q (q (q (w 0x174616814301ad 0x300a01dc0630002 0x10fa01fc00502ca 0x327c035404d801e) (w 0xd40ea825680af 0x29a01ac001002e 0xa5c060405b87de 0x41c09781250262)) (q (w 0xaa030c11700a2 0x25bc02181610c32 0x1ba2037c00100cb 0x1d6219805f0292) (w 0xdd41818077849a 0x2fac3b0830b145a 0x32c200806f02ca 0x1be00280610002))) (q (q (w 0x1bc03ccb6d00e9 0x186002800100c2 0x10cc10b813d0dc5 0x454038826904a6) (w 0x186000806900c2 0xae4b7802b02b1 0x7540ac81b90315 0x10c30c80751b12)) (q (w 0x1bc01f802a80df 0x10c08b8619000a 0x1840618107021a 0x19a01fc0010196) (w 0x440698061822e 0x117c1c0839a80f7 0x13c1f784631832 0x29bc17882c50216)))) (q (q (q (w 0x13e00480330c86 0x1c408c805b0225 0x41c0528005009e 0x52c00780cb022e) (w 0x13e000807b0012 0x401f801100ce 0x16e00782e8807f 0x16c228822d05e5)) (q (w 0x30d405f840113f2 0x117413080f880b7 0x16c038c04300ea 0x1ec0868c35000a) (w 0x1aa02dc069017e 0x494091813b049e 0x1bea001c03f0006 0x1a63f786d70362))) (q (q (w 0x93407581410129 0x25bc02181b30b9e 0x5603b801480f7 0x32c03d8091015a) (w 0x61c06a407d8002 0x784063811502d6 0x20c2040c27d023e 0x204025c7df0096)) (q (w 0x18cc028896f0406 0x19fc02185cf0066 0x984373408180da 0x1d408f81d50d8a) (w 0x20e036869b042a 0x20c014803d00d5 0x14405282430026 0x1c32009c0330c86)))))))) (q (q (q (q (q (w 0x4c086808300e2 0x1a4505800f1806 0x20c14d401380a2 0x294086807500e3) (w 0x1a4009800f0216 0x1f401986430102 0x32c0018051000a 0xe000803f00b6)) (q (w 0xc008806116bd 0xd2001c001007e 0x4e001805900ba 0x5640c681b91039) (w 0x1d41898d8903aa 0x32c00082910056 0x1864002800300b2 0x21741c940338086))) (q (q (w 0x33408a81cd12de 0x40198b6d00ea 0xce002800300b2 0x5fc4cb82b91b85) (w 0xb9406d80d906d2 0x2fc01d805d11c6 0x3c02c80cb0002 0x257450581ee806b)) (q (w 0x32c03d801505ae 0xa44000800500b2 0x9b40c98056802b 0x91c190815b132e) (w 0x4403f80b5016e 0xcc01a80150026 0x134001c0010006 0x194042806e8023)))) (q (q (q (w 0x18c065801d022a 0x1540058001000a 0x1d2008c0110006 0x154005801d022a) (w 0x2db400280630017 0x4600180010022 0x3ac002824d0015 0x2a009c02100c6)) (q (w 0x134034800500e2 0x2ec031810d0026 0x400180550022 0x7c02781708007) (w 0xc0848059020e 0x2d7c703802e8017 0x3c04c86430016 0x402880590196))) (q (q (w 0x424083801f000e 0x934051400b8006 0x18641ce80ff01f6 0x114035827d0086) (w 0x19c01e8007171a 0x2c0008107003e 0x3fa008c0030212 0xc00580110122)) (q (w 0x1384006849e8023 0x6c08d804b0282 0x361ce896f01ba 0x80407f802901f9) (w 0x282c62b89c51806 0x684166800d000a 0x2945c680110216 0xe4003800f0196))))) (q (q (q (q (w 0x2c083801f00ce 0x26432186330212 0x1b433f80430b9e 0x3600180490002) (w 0x9d45c883c30455 0xa4405489c51c02 0x3c005800701fe 0xc084800d00ba)) (q (w 0x1e09582468007 0x10c30c80550045 0x1c6c21787de8017 0x1241a88019013e) (w 0x19f404788b0801b 0x45c0508055001f 0x460018053006e 0x9c01880930011))) (q (q (w 0xac6c481d502c2 0x10c30c800500ea 0x3fc000802d019e 0x2600180470022) (w 0x1bbc00b813b0359 0x10bc04d40138246 0x1d0c00b88b101c6 0xdc04482ad0cfa)) (q (w 0x3764003401580a6 0x1dc0018053006e 0xc02380150176 0xdc00740078002) (w 0x3e001800500a6 0x1f9a00ac16317d5 0x1fda00dc7e90482 0x6c00c87f90482)))) (q (q (q (w 0x5040fb84a50962 0x3ac3c582470952 0x1d4327868f049a 0x9405d80990296) (w 0x54023802d019e 0x240028007001e 0xc023801101fe 0x23a003c0010196)) (q (w 0x243c21282e700aa 0x34005805f1ada 0x33c5b680990c9e 0x14020802d008e) (w 0xc02980370002 0x3fc03c4009800e 0x1e2c03880688017 0x2c07f8075049a))) (q (q (w 0x1c0048005008e 0x5a002c0030002 0xdc377873703b2 0x3fc000806300a6) (w 0x14001804700b2 0x18c0938012800f 0x14c01b8001000e 0x1cc001800500b2)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h29 h32 h55 h59 h61 h71 h76 h79 h95 h96 h97 h112 h117 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1262,(R u112 Z2255 112),Z3559⟩,⟨(R u1 Z420 1),(R u32 Z1513 32),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨(R u79 (R u71 Z752 71) 79),(R u34 Z1811 34),Z2859,(R Z3933 u76 76)⟩,⟨(R u82 Z1007 82),(R u112 Z2057 112),(R u127 (R u125 Z3151 125) 127),Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4156,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u82 Z1322 82),(R u125 Z2321 125),Z3635⟩,⟨(R (R Z509 u66 66) u76 76),(R u32 Z1617 32),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),Z1887,Z2920,Z3953⟩,⟨(R u18 Z1089 18),Z2106,(R u125 Z3209 125),(R Z4053 u29 29)⟩⟩,⟨⟨Z249,Z1375,(R u112 Z2369 112),Z3721⟩,⟨Z558,(R u98 Z1736 98),Z2681,Z3885⟩,⟨Z917,(R u98 Z1949 98),Z2971,Z3993⟩,⟨(R (R Z1155 u7 7) u55 55),(R u98 Z2157 98),Z3318,Z4091⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u32 Z1413 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3789⟩,⟨(R u79 Z656 79),Z1777,Z2755,(R Z3913 u117 117)⟩,⟨Z962,Z2021,Z3071,Z4013⟩,⟨(R u32 Z1200 32),Z2200,Z3489,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4144 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1273,(R Z2273 u76 76),Z3578⟩,⟨(R u65 Z441 65),(R Z1525 u29 29),Z2597,Z3832⟩,⟨Z777,(R u98 Z1828 98),(R Z2881 u55 55),(R Z3937 u76 76)⟩,⟨Z1027,Z2070,(R u127 (R u125 Z3163 125) 127),Z4038⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4160 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1329 82),Z2336,Z3644⟩,⟨Z516,(R u32 Z1628 32),Z2653,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z2935 u59 59) u61 61),Z3957⟩,⟨(R u82 Z1109 82),(R Z2115 u97 97),(R Z3229 u128 128),(R Z4058 u29 29)⟩⟩,⟨⟨Z287,(R (R Z1392 u95 95) u123 123),Z2375,Z3735⟩,⟨Z585,(R u98 Z1742 98),Z2692,Z3898⟩,⟨Z926,(R (R Z1982 u7 7) u55 55),Z2989,Z3997⟩,⟨(R u71 Z1167 71),Z2166,Z3333,Z4099⟩⟩,⟨⟨Z353,(R (R Z1443 u76 76) u96 96),Z2499,Z3795⟩,⟨(R u79 Z660 79),Z1789,Z2762,Z3917⟩,⟨Z967,(R u112 Z2039 112),(R Z3092 u59 59),Z4017⟩,⟨Z1218,(R (R Z2219 u111 111) u123 123),Z3498,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1286,(R Z2299 u61 61),Z3614⟩,⟨(R u65 Z449 65),Z1546,(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R u32 Z794 32),Z1850,Z2898,Z3942⟩,⟨Z1063,Z2086,Z3194,Z4043⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4164,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1341,Z2348,Z3684⟩,⟨Z528,(R u32 Z1632 32),Z2664,Z3876⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),(R u125 Z2955 125),Z3981⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4062 u29 29)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R u32 Z1399 32),(R u63 Z2399 63),Z3741⟩,⟨Z625,Z1752,Z2699,(R Z3902 u29 29)⟩,⟨Z937,(R u71 Z1988 71),Z2995,Z4005⟩,⟨(R u32 Z1187 32),Z2175,Z3341,Z4106⟩⟩,⟨⟨(R u71 Z383 71),(R u125 Z1482 125),(R Z2538 u97 97),Z3803⟩,⟨Z709,(R Z1794 u97 97),Z2779,(R Z3922 u76 76)⟩,⟨(R u18 Z974 18),(R u112 Z2045 112),Z3111,Z4023⟩,⟨(R Z1232 u96 96),Z2227,Z3521,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1299 18),Z2309,Z3619⟩,⟨Z460,(R u63 (R u32 Z1560 32) 63),(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u112 Z818 112),Z1867,(R (R Z2909 u119 119) u128 128),Z3947⟩,⟨Z1076,Z2094,(R Z3199 u61 61),Z4047⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1364 u59 59),(R u112 Z2358 112),Z3703⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),Z2673,Z3881⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z2965,(R Z3985 u29 29)⟩,⟨Z1130,(R u98 Z2145 98),(R u63 Z3269 63),Z4081⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u32 Z1406 32),(R u112 Z2479 112),Z3773⟩,⟨(R u79 Z647 79),Z1765,(R (R Z2722 u55 55) u61 61),Z3908⟩,⟨Z951,Z2011,Z3012,Z4009⟩,⟨Z1192,(R Z2194 u59 59),Z3434,Z4110⟩⟩,⟨⟨Z393,(R u125 Z1493 125),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z721,Z1799,(R Z2800 u117 117),(R Z3928 u76 76)⟩,⟨(R u18 Z986 18),Z2053,(R (R Z3118 u123 123) u128 128),Z4028⟩,⟨Z1239,Z2243,Z3540,(R Z4128 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4141,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1264,Z2257,Z3572⟩,⟨(R u1 Z423 1),(R u32 Z1514 32),(R u98 (R u82 Z2586 82) 98),Z3828⟩,⟨(R u79 (R u71 Z755 71) 79),(R u34 Z1813 34),Z2871,(R Z3934 u76 76)⟩,⟨(R u82 Z1009 82),Z2060,(R u127 (R u125 Z3153 125) 127),Z4033⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4157,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3637⟩,⟨(R (R Z511 u66 66) u76 76),(R u32 Z1618 32),(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨(R u82 (R u65 Z859 65) 82),Z1893,Z2922,Z3954⟩,⟨(R u18 Z1094 18),(R Z2111 u97 97),(R u125 Z3211 125),(R Z4054 u29 29)⟩⟩,⟨⟨Z261,Z1381,(R u112 Z2370 112),Z3722⟩,⟨(R Z562 u76 76),(R u98 Z1737 98),Z2682,Z3886⟩,⟨Z922,Z1955,Z2972,Z3994⟩,⟨Z1156,(R u98 Z2158 98),Z3324,(R Z4093 u117 117)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1424,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3791⟩,⟨(R u79 Z657 79),Z1778,Z2756,Z3914⟩,⟨Z963,Z2027,Z3085,Z4014⟩,⟨(R u32 Z1202 32),Z2205,Z3493,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1274,Z2276,Z3579⟩,⟨(R u65 Z443 65),Z1532,Z2604,Z3833⟩,⟨Z788,(R u98 Z1836 98),(R Z2883 u55 55),(R Z3938 u76 76)⟩,⟨Z1039,Z2076,(R u127 (R u125 Z3166 125) 127),Z4039⟩⟩,⟨⟨⟨Z146,(R Z4161 u117 117),Z146,Z146⟩,(R u82 Z1331 82),Z2337,Z3680⟩,⟨Z520,(R u32 Z1629 32),Z2654,Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨(R u82 Z1113 82),(R Z2116 u97 97),(R u63 Z3235 63),(R Z4059 u29 29)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1393 u95 95) u123 123),Z2380,Z3737⟩,⟨Z588,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2693,Z3899⟩,⟨Z934,(R (R Z1983 u7 7) u55 55),Z2991,Z3998⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,Z3335,Z4101⟩⟩,⟨⟨Z372,(R (R Z1445 u76 76) u96 96),Z2511,Z3799⟩,⟨Z669,Z1790,Z2767,(R Z3918 u76 76)⟩,⟨Z969,Z2040,(R Z3093 u59 59),(R Z4018 u29 29)⟩,⟨Z1224,(R (R Z2221 u111 111) u123 123),Z3500,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4149,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1288,(R Z2300 u61 61),Z3615⟩,⟨(R u65 Z450 65),(R Z1549 u96 96),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R u79 Z805 79),Z1852,Z2904,Z3943⟩,⟨(R Z1072 u117 117),Z2088,Z3195,Z4044⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1343,Z2349,Z3686⟩,⟨Z532,(R u34 (R u1 Z1663 1) 34),Z2665,Z3877⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u125 Z2956 125),Z3982⟩,⟨(R u82 Z1120 82),(R u34 Z2128 34),(R u63 Z3265 63),(R Z4063 u29 29)⟩⟩,⟨⟨(R u71 Z329 71),(R u32 Z1400 32),(R u112 Z2472 112),Z3756⟩,⟨Z627,Z1753,Z2706,Z3904⟩,⟨Z938,(R u71 Z1991 71),Z3003,Z4006⟩,⟨Z1189,Z2181,Z3395,Z4107⟩⟩,⟨⟨(R u71 Z384 71),Z1490,(R (R Z2539 u97 97) u117 117),Z3805⟩,⟨Z718,(R Z1795 u97 97),Z2793,(R Z3923 u76 76)⟩,⟨(R u18 Z981 18),(R u112 Z2046 112),Z3112,Z4024⟩,⟨(R Z1233 u96 96),Z2232,Z3524,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4153 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1303 18),(R u125 Z2310 125),Z3620⟩,⟨Z472,(R u63 (R u32 Z1562 32) 63),(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,(R (R Z2910 u119 119) u128 128),Z3949⟩,⟨(R u18 Z1081 18),Z2097,(R Z3200 u61 61),Z4048⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z1366 u59 59),(R u112 Z2359 112),Z3716⟩,⟨(R u79 Z555 79),(R u34 Z1714 34),Z2678,Z3882⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z2966,(R Z3986 u29 29)⟩,⟨(R Z1151 u55 55),(R u98 Z2148 98),(R u63 (R u32 Z3271 32) 63),Z4083⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R u32 Z1407 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3784⟩,⟨(R u79 Z648 79),Z1766,(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨Z952,Z2014,Z3015,Z4010⟩,⟨(R u32 Z1196 32),(R Z2195 u59 59),Z3439,Z4111⟩⟩,⟨⟨Z395,(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z722,(R u34 Z1800 34),(R Z2801 u117 117),(R Z3929 u76 76)⟩,⟨(R u82 Z997 82),(R u112 Z2054 112),(R (R Z3119 u123 123) u128 128),(R Z4029 u117 117)⟩,⟨Z1251,(R u112 Z2250 112),Z3543,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4142,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1265,(R u112 Z2261 112),Z3575⟩,⟨(R u1 Z426 1),(R u32 Z1515 32),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨(R u79 (R u71 Z761 71) 79),(R u98 Z1826 98),Z2878,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 Z1011 82),Z2064,(R u127 (R u125 Z3154 125) 127),(R Z4034 u29 29)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4158 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1325 82),Z2329,Z3639⟩,⟨Z512,(R u32 Z1620 32),Z2647,Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u117 117),(R (R Z2933 u59 59) u61 61),Z3955⟩,⟨Z1100,(R Z2112 u97 97),Z3220,(R Z4055 u29 29)⟩⟩,⟨⟨Z281,(R (R Z1389 u95 95) u123 123),(R u112 Z2371 112),Z3724⟩,⟨Z572,(R u98 Z1739 98),Z2690,(R Z3895 u76 76)⟩,⟨Z924,Z1958,Z2977,Z3995⟩,⟨(R u71 Z1158 71),(R u98 Z2160 98),Z3325,Z4095⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1429,(R (R u112 Z2487 112) u128 128),Z3792⟩,⟨(R u79 Z658 79),Z1780,Z2757,Z3915⟩,⟨Z964,Z2030,Z3086,Z4015⟩,⟨Z1212,Z2211,Z3495,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1277,Z2278,Z3602⟩,⟨(R u65 Z446 65),Z1534,(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u32 Z789 32),(R u98 Z1837 98),(R Z2884 u55 55),(R Z3939 u76 76)⟩,⟨(R Z1044 u29 29),Z2077,(R u125 (R Z3175 u117 117) 125),Z4040⟩⟩,⟨⟨⟨Z158,Z4162,Z158,Z158⟩,(R u82 Z1332 82),Z2338,Z3682⟩,⟨Z521,(R u32 Z1630 32),Z2655,Z3874⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),(R u125 Z2943 125),Z3959⟩,⟨(R u82 Z1114 82),Z2117,(R u63 Z3236 63),(R (R Z4060 u29 29) u117 117)⟩⟩,⟨⟨(R Z295 u66 66),Z1394,(R u63 Z2394 63),Z3738⟩,⟨Z590,Z1746,Z2696,Z3900⟩,⟨Z935,(R (R Z1984 u7 7) u55 55),Z2992,Z4003⟩,⟨Z1182,Z2171,Z3337,Z4103⟩⟩,⟨⟨(R Z377 u7 7),(R (R Z1446 u76 76) u96 96),Z2512,Z3800⟩,⟨Z689,Z1791,Z2768,(R Z3920 u76 76)⟩,⟨Z970,(R u112 Z2042 112),(R Z3094 u59 59),Z4020⟩,⟨Z1227,(R (R Z2222 u111 111) u123 123),Z3506,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4150,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1293 18),(R Z2302 u61 61),Z3616⟩,⟨(R u65 Z452 65),(R Z1550 u96 96),Z2630,Z3847⟩,⟨(R u112 (R u79 Z807 79) 112),Z1854,(R (R Z2906 u119 119) u128 128),Z3944⟩,⟨(R Z1074 u117 117),Z2091,Z3197,(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4166,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1355,(R u112 Z2356 112),Z3690⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1666 1) 34),Z2670,Z3879⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u125 Z2957 125),Z3983⟩,⟨Z1126,(R u34 Z2134 34),(R u63 Z3266 63),(R Z4064 u29 29)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u32 Z1401 32),(R u112 Z2474 112),Z3763⟩,⟨(R u79 Z645 79),Z1763,Z2710,Z3906⟩,⟨Z948,(R u71 Z1997 71),Z3004,(R Z4007 u117 117)⟩,⟨(R u32 Z1190 32),(R Z2191 u59 59),Z3399,Z4108⟩⟩,⟨⟨(R u71 Z387 71),(R u125 Z1491 125),Z2541,Z3806⟩,⟨Z719,(R Z1796 u97 97),Z2794,(R (R Z3924 u29 29) u76 76)⟩,⟨(R u18 Z983 18),(R u112 Z2051 112),Z3113,Z4026⟩,⟨(R Z1234 u96 96),Z2233,Z3528,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4154,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u82 Z1316 82),Z2311,Z3632⟩,⟨Z491,(R u63 Z1571 63),(R Z2643 u119 119),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,(R Z2911 u128 128),Z3950⟩,⟨(R u18 Z1083 18),Z2102,(R Z3201 u61 61),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1369,(R u112 Z2367 112),Z3718⟩,⟨(R u79 Z556 79),(R u34 (R Z1729 u2 2) 34),Z2679,Z3883⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),Z2968,Z3989⟩,⟨(R (R Z1153 u7 7) u55 55),(R u98 Z2151 98),(R u63 (R u32 Z3273 32) 63),Z4087⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R u32 Z1411 32),(R u112 (R Z2483 u111 111) 112),Z3786⟩,⟨Z650,Z1768,(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨Z960,Z2017,Z3016,Z4011⟩,⟨(R u32 Z1197 32),(R Z2196 u59 59),Z3458,Z4112⟩⟩,⟨⟨Z399,Z1500,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z723,(R u34 Z1802 34),(R Z2802 u117 117),(R Z3930 u76 76)⟩,⟨(R u82 Z998 82),(R u112 Z2055 112),(R (R Z3120 u123 123) u128 128),Z4030⟩,⟨(R Z1256 u29 29),Z2252,Z3553,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4143 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1267,(R u112 Z2266 112),Z3577⟩,⟨(R u65 Z434 65),(R u32 Z1516 32),Z2594,Z3830⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1827 98),(R Z2880 u55 55),(R Z3936 u76 76)⟩,⟨Z1023,Z2065,(R u127 (R u125 Z3162 125) 127),Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4159 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1328 82),Z2335,Z3641⟩,⟨Z515,(R u32 Z1627 32),Z2652,Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1903 u97 97) u117 117),(R (R Z2934 u59 59) u61 61),(R Z3956 u117 117)⟩,⟨(R u82 Z1103 82),(R Z2114 u97 97),Z3222,(R Z4057 u29 29)⟩⟩,⟨⟨Z282,(R (R Z1390 u95 95) u123 123),Z2374,Z3733⟩,⟨Z575,(R u98 Z1740 98),Z2691,Z3896⟩,⟨Z925,(R Z1979 u55 55),Z2978,Z3996⟩,⟨(R u71 Z1161 71),(R u98 Z2161 98),Z3328,Z4097⟩⟩,⟨⟨(R u71 Z349 71),(R (R Z1441 u76 76) u96 96),Z2488,Z3794⟩,⟨(R u79 Z659 79),Z1781,Z2761,Z3916⟩,⟨Z966,(R Z2032 u48 48),Z3091,Z4016⟩,⟨Z1215,(R (R Z2217 u111 111) u123 123),Z3496,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1285,(R Z2297 u61 61),Z3613⟩,⟨(R u65 Z447 65),Z1545,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),Z2897,Z3941⟩,⟨Z1051,Z2083,Z3177,Z4042⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,Z1337,Z2339,Z3683⟩,⟨Z522,(R u32 Z1631 32),Z2656,Z3875⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),(R u125 Z2944 125),Z3960⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),(R u63 Z3246 63),(R Z4061 u29 29)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1395 32),(R u63 Z2396 63),Z3739⟩,⟨Z618,Z1751,Z2697,Z3901⟩,⟨Z936,Z1985,Z2994,Z4004⟩,⟨(R u32 Z1184 32),Z2174,Z3339,Z4104⟩⟩,⟨⟨(R Z378 u7 7),(R u125 Z1480 125),(R (R Z2537 u97 97) u117 117),Z3801⟩,⟨Z694,Z1792,Z2776,(R Z3921 u76 76)⟩,⟨(R u18 Z972 18),Z2043,(R Z3096 u59 59),Z4022⟩,⟨(R Z1229 u96 96),Z2223,Z3517,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4151,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1297 18),(R u125 Z2308 125),Z3617⟩,⟨Z455,(R Z1552 u96 96),Z2636,Z3849⟩,⟨(R u112 (R u79 Z812 79) 112),Z1866,(R (R Z2907 u119 119) u128 128),(R Z3945 u29 29)⟩,⟨(R Z1075 u117 117),Z2093,(R Z3198 u61 61),Z4046⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4167,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1363 u59 59),(R u112 Z2357 112),Z3697⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1668 1) 34),Z2671,Z3880⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R Z2962 u123 123),Z3984⟩,⟨Z1129,(R u34 Z2137 34),(R u63 (R u32 Z3268 32) 63),Z4079⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1404,(R u112 Z2476 112),Z3765⟩,⟨(R u79 Z646 79),Z1764,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z3007,(R Z4008 u117 117)⟩,⟨(R u32 Z1191 32),(R Z2193 u59 59),Z3432,(R Z4109 u117 117)⟩⟩,⟨⟨(R u71 Z388 71),(R u125 Z1492 125),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨Z720,(R Z1798 u97 97),Z2795,(R Z3926 u76 76)⟩,⟨(R u18 Z985 18),(R u112 Z2052 112),Z3117,Z4027⟩,⟨Z1235,Z2239,Z3536,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4155,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u82 Z1319 82),(R u125 Z2312 125),Z3633⟩,⟨(R (R Z506 u66 66) u76 76),(R u32 Z1607 32),(R Z2644 u123 123),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),Z1882,Z2912,Z3951⟩,⟨(R u18 Z1087 18),Z2103,(R u125 Z3208 125),(R Z4051 u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1370,(R u112 Z2368 112),Z3719⟩,⟨(R u79 Z557 79),(R u98 Z1735 98),Z2680,Z3884⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),Z2969,Z3991⟩,⟨(R (R Z1154 u7 7) u55 55),(R u98 Z2154 98),Z3317,Z4088⟩⟩,⟨⟨(R u71 Z342 71),(R u32 Z1412 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3787⟩,⟨Z652,Z1770,Z2753,Z3912⟩,⟨Z961,Z2018,Z3017,Z4012⟩,⟨(R u32 Z1199 32),Z2198,Z3488,Z4113⟩⟩,⟨⟨Z406,(R u32 Z1512 32),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R u79 Z751 79),(R u34 Z1810 34),(R Z2804 u117 117),(R Z3932 u76 76)⟩,⟨(R u82 Z1000 82),Z2056,(R (R Z3122 u123 123) u128 128),Z4031⟩,⟨(R Z1260 u29 29),(R u112 Z2254 112),Z3555,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

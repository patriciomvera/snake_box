import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2457737 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129207314784459) (lf 1990871) (lf 141838208024582)) (node (lf 7748434236364146507923) (lf 133605361377491) (lf 3408183) (lf 7748434236364146507923)) (node (lf 58827831877675) (lf 139103053766861) (lf 3375481) (lf 58827831877675)) (node (lf 32439015923739) (lf 139104396091627) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 13356032135) (lf 14027432139) (lf 14020102025498824900668) (lf 13356032135)) (node (lf 1261056277933637652) (lf 9003002018649834406036) (lf 3342667) (lf 1261056277933637652)) (node (lf 15906218155) (lf 16242262243) (lf 3506559) (lf 15906218155)) (node (lf 139100906021037) (lf 1974385) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 13624270987) (lf 113813078204559) (lf 778303) (lf 13624270987)) (node (lf 1279055281267048460) (lf 5973401673) (lf 3440987) (lf 1279055281267048460)) (node (lf 131953275011240) (lf 62129454243913) (lf 128656685744206) (lf 131953275011240)) (node (lf 113812943986823) (lf 1666395641519816786) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 1695887) (lf 16174948559) (lf 3375377) (lf 1695887)) (node (lf 11342766215) (lf 121510733439131) (lf 3506539) (lf 11342766215)) (node (lf 16443187381) (lf 13355938164705535475786) (lf 16443187381) (lf 16443187381)) (node (lf 15638012103) (lf 13724936103172250435636) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 9799024774) (lf 129207314768011) (lf 70926621122649) (lf 9799024774)) (node (lf 14228553877) (lf 1089988771796639890) (lf 3522871) (lf 14228553877)) (node (lf 12550774955) (lf 6376087639) (lf 3506553) (lf 12550774955)) (node (lf 11584834533905444192282) (lf 139104127639725) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 598025) (lf 15906513101) (lf 139104664527069) (lf 598025)) (node (lf 6107127819) (lf 12617996333166656798742) (lf 3440975) (lf 6107127819)) (node (lf 15906349229) (lf 13208364209916567371846) (lf 1687630) (lf 15906349229)) (node (lf 178126521466952) (lf 111225898279995991730552880) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 368653) (lf 114363102445710) (lf 8658034801) (lf 368653)) (node (lf 1269903) (lf 16711885015) (lf 3318163) (lf 1269903)) (node (lf 102816485367955) (lf 136905372803303) (lf 126458199326806) (lf 102816485367955)) (node (lf 127007486173319) (lf 16443662547) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1225023082331209736) (lf 1728595) (lf 3391773) (lf 1225023082331209736)) (node (lf 3825541159) (lf 990912328639266970) (lf 3375473) (lf 3825541159)) (node (lf 4228276263) (lf 130307900334283) (lf 4228276263) (lf 4228276263)) (node (lf 15638143177) (lf 139104933028053) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 2617434119) (lf 1053962173263995018) (lf 13872528070709319761976) (lf 2617434119)) (node (lf 5838659591) (lf 7852433491) (lf 3522875) (lf 5838659591)) (node (lf 15771984011) (lf 1810641) (lf 3391869) (lf 15771984011)) (node (lf 103366643826842) (lf 1135037413930401964) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 2885787659) (lf 100949364644900102929465414) (lf 139104597409980) (lf 2885787659)) (node (lf 12550627467) (lf 14564384919) (lf 3359063) (lf 12550627467)) (node (lf 11812552870) (lf 15638257891) (lf 1917034) (lf 11812552870)) (node (lf 14228750536) (lf 132506789224625) (lf 14228750536) (lf 14228750536))) (node (node (lf 5301723147) (lf 5436465229) (lf 3326211) (lf 5301723147)) (node (lf 160532187676712) (lf 1794139) (lf 3424615) (lf 160532187676712)) (node (lf 1482805) (lf 136905372803241) (lf 131956025983066) (lf 1482805)) (node (lf 1035941177416278150) (lf 16309182643) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 10134659219) (lf 50033618214931) (lf 3260709) (lf 10134659219)) (node (lf 12416524455) (lf 1810525) (lf 3391859) (lf 12416524455)) (node (lf 1396149972701069334) (lf 129758144315562) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 50033081294923) (lf 1135043461982863540) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 11208351879) (lf 6241787981) (lf 136905641238745) (lf 11208351879)) (node (lf 117657878806662) (lf 16443416787) (lf 3178821) (lf 117657878806662)) (node (lf 7315234859) (lf 63229100089443) (lf 3383707) (lf 7315234859)) (node (lf 4094124077) (lf 7584211023) (lf 4094124077) (lf 4094124077))) (node (node (lf 10403029131) (lf 100949364644899552838074382) (lf 1056863) (lf 10403029131)) (node (lf 120409073868939) (lf 14430036119) (lf 3490135) (lf 120409073868939)) (node (lf 1450033) (lf 15503777959) (lf 2064508) (lf 1450033)) (node (lf 47834057990151) (lf 132506722107568) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 13892706443) (lf 14027448525) (lf 3482023) (lf 13892706443)) (node (lf 12081004712) (lf 12765570287955625000986) (lf 3359083) (lf 12081004712)) (node (lf 12416622771) (lf 1117020816129196200) (lf 131956831289446) (lf 12416622771)) (node (lf 7047159881) (lf 66528306159701) (lf 7047159881) (lf 7047159881))) (node (node (lf 14161207443) (lf 133605092925651) (lf 3244331) (lf 14161207443)) (node (lf 15637815465) (lf 14832853205) (lf 3539315) (lf 15637815465)) (node (lf 466985) (lf 62129722712141) (lf 466985) (lf 466985)) (node (lf 58829174300683) (lf 2040051) (lf 58829174300683) (lf 58829174300683))))) (node (node (node (node (lf 1138823) (lf 129207314800843) (lf 1892567) (lf 1138823)) (node (lf 172051) (lf 120410953375891) (lf 3424567) (lf 172051)) (node (lf 58827831861259) (lf 16980353237) (lf 3408249) (lf 58827831861259)) (node (lf 11584834534455804051498) (lf 132507057873101) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 7305658333200028598407) (lf 14832738507) (lf 14020102025498824769596) (lf 7305658333200028598407)) (node (lf 1261056277933637640) (lf 1761367) (lf 3457357) (lf 1261056277933637640)) (node (lf 12685025453) (lf 1892455) (lf 3539327) (lf 12685025453)) (node (lf 103916332548268) (lf 70926084186193) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 11476885643) (lf 114363102478534) (lf 1720445433782452286) (lf 11476885643)) (node (lf 1279072873453092876) (lf 8120901719) (lf 3473755) (lf 1279072873453092876)) (node (lf 1466419) (lf 66527500755017) (lf 131955220676686) (lf 1466419)) (node (lf 118210990497927) (lf 1666395641519816754) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 5435940877) (lf 16174948557) (lf 3522833) (lf 5435940877)) (node (lf 15503532199) (lf 121510733373595) (lf 3178861) (lf 15503532199)) (node (lf 12685058197) (lf 13355938164705535475754) (lf 12685058197) (lf 12685058197)) (node (lf 14564335817) (lf 139104933028083) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1105927) (lf 1053962173398221003) (lf 70926621024345) (lf 1105927)) (node (lf 1237015) (lf 1089990970819895442) (lf 3359035) (lf 1237015)) (node (lf 15772000427) (lf 6376087631) (lf 3187075) (lf 15772000427)) (node (lf 103916399583387) (lf 139104396091597) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 11275411590) (lf 15906611405) (lf 139104664395965) (lf 11275411590)) (node (lf 6107389979) (lf 12617996332616565440534) (lf 3457359) (lf 6107389979)) (node (lf 11879669903) (lf 13208364209916567371814) (lf 1753174) (lf 11879669903)) (node (lf 1679561) (lf 132507057856721) (lf 1679561) (lf 1679561))) (node (node (lf 630797) (lf 113813011087502) (lf 3162371) (lf 630797)) (node (lf 1237135) (lf 16711885013) (lf 3514795) (lf 1237135)) (node (lf 133603213615283) (lf 132506789404873) (lf 128657222615126) (lf 133603213615283)) (node (lf 127008023044231) (lf 16443662515) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1204243) (lf 50033618231379) (lf 3522845) (lf 1204243)) (node (lf 7046766631) (lf 120960977617050) (lf 3441009) (lf 7046766631)) (node (lf 1396149973103820838) (lf 130307900137643) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 14564270217) (lf 139104933028021) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 9597689991) (lf 1053962173398212746) (lf 16712114409) (lf 9597689991)) (node (lf 712727) (lf 7852499029) (lf 3178813) (lf 712727)) (node (lf 129205167022219) (lf 1777873) (lf 3416479) (lf 129205167022219)) (node (lf 103366643761306) (lf 1135039063399170220) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1812062219) (lf 100949364581849158054887438) (lf 139104597278908) (lf 1812062219)) (node (lf 14698111115) (lf 14430134471) (lf 3408215) (lf 14698111115)) (node (lf 11812552846) (lf 15638257831) (lf 1966192) (lf 11812552846)) (node (lf 1630279) (lf 132506990739664) (lf 1630279) (lf 1630279))) (node (node (lf 5301723143) (lf 62127843434569) (lf 3350935) (lf 5301723143)) (node (lf 1417385) (lf 51133398278171) (lf 3457383) (lf 1417385)) (node (lf 4094074931) (lf 132506789159081) (lf 136354072559706) (lf 4094074931)) (node (lf 1035945575462789254) (lf 1099011914909499570) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 12013707411) (lf 63227757748243) (lf 3309861) (lf 12013707411)) (node (lf 15637749927) (lf 6241869909) (lf 3424627) (lf 15637749927)) (node (lf 1515577) (lf 129207784521898) (lf 1515577) (lf 1515577)) (node (lf 58829174317131) (lf 1117027414004367540) (lf 58829174317131) (lf 58829174317131)))) (node (node (node (lf 13355835527) (lf 7315529805) (lf 1121530463204868280) (lf 13355835527)) (node (lf 1543675913) (lf 14832836821) (lf 3195205) (lf 1543675913)) (node (lf 7315365933) (lf 133606435250403) (lf 3408255) (lf 7315365933)) (node (lf 8389107771) (lf 7449960551) (lf 8389107771) (lf 8389107771))) (node (node (lf 11476770955) (lf 114912858300615) (lf 1056831) (lf 11476770955)) (node (lf 981886983751221386) (lf 972895731106496662) (lf 3539287) (lf 981886983751221386)) (node (lf 7583703081) (lf 1044962122311188646) (lf 117661569302606) (lf 7583703081)) (node (lf 56630151012359) (lf 1990771) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 1171591) (lf 132505178595533) (lf 3514795) (lf 1171591)) (node (lf 1368103) (lf 12765570287955624935450) (lf 3391851) (lf 1368103)) (node (lf 12685058227) (lf 1117024664621220008) (lf 138553901154406) (lf 12685058227)) (node (lf 7047028745) (lf 66528306159669) (lf 7047028745) (lf 7047028745))) (node (node (lf 12013756563) (lf 118211795902611) (lf 3309867) (lf 12013756563)) (node (lf 12416524425) (lf 14832853197) (lf 3178869) (lf 12416524425)) (node (lf 8120639529) (lf 62129722712109) (lf 8120639529) (lf 8120639529)) (node (lf 12175328513094859710474) (lf 2040039) (lf 12175328513094859710474) (lf 12175328513094859710474))))) (node (node (node (node (lf 1204359) (lf 120410416439435) (lf 136355684073686) (lf 1204359)) (node (lf 696341) (lf 133605361344659) (lf 3473719) (lf 696341)) (node (lf 1342104577746755594) (lf 16980353229) (lf 3424633) (lf 1342104577746755594)) (node (lf 11584834534455804051482) (lf 132507057873069) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 73735) (lf 15906480331) (lf 14020102025498287898684) (lf 73735)) (node (lf 1269787) (lf 12617996333166656897094) (lf 3359055) (lf 1269787)) (node (lf 11879686285) (lf 57731273482279) (lf 1523770) (lf 11879686285)) (node (lf 138551150149804) (lf 111225898279995991999184976) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 13624369291) (lf 936862535504150670) (lf 8658067577) (lf 13624369291)) (node (lf 1279072875734843404) (lf 14564384981) (lf 3490139) (lf 1279072875734843404)) (node (lf 7717953587) (lf 66527500754985) (lf 138552290541646) (lf 7717953587)) (node (lf 127008023109831) (lf 1666395641519685682) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1225005487863463944) (lf 16174948553) (lf 3522841) (lf 1225005487863463944)) (node (lf 15503515783) (lf 120410684874907) (lf 3342701) (lf 15503515783)) (node (lf 16443220149) (lf 13355938164705535279146) (lf 16443220149) (lf 16443220149)) (node (lf 15638077641) (lf 139104664576213) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1543626759) (lf 981897982156300426) (lf 13872528070710125199416) (lf 1543626759)) (node (lf 188435) (lf 1089990970954113170) (lf 3391803) (lf 188435)) (node (lf 12550758539) (lf 6376054863) (lf 3219847) (lf 12550758539)) (node (lf 102816351084699) (lf 139104396091565) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13423149193) (lf 8707854109071898132620) (lf 139104127525053) (lf 13423149193)) (node (lf 12550627475) (lf 14564384979) (lf 3490127) (lf 12550627475)) (node (lf 11879637135) (lf 13208364209916567142438) (lf 1785946) (lf 11879637135)) (node (lf 1745097) (lf 132507057856689) (lf 1745097) (lf 1745097))) (node (node (lf 11543879818) (lf 1712209) (lf 3187075) (lf 11543879818)) (node (lf 10403111055) (lf 16711885001) (lf 3359079) (lf 10403111055)) (node (lf 133603213598867) (lf 132506789404841) (lf 126458467762266) (lf 133603213598867)) (node (lf 1035945575865450695) (lf 16309313747) (lf 1035945575865450695) (lf 1035945575865450695))) (node (node (lf 5570224147) (lf 63228026200147) (lf 3178789) (lf 5570224147)) (node (lf 7046897705) (lf 120960977551514) (lf 3482023) (lf 7046897705)) (node (lf 1396149973103820822) (lf 129758144512202) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 8560262142083443769480) (lf 136905641074869) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11208302727) (lf 1679437) (lf 16712114393) (lf 11208302727)) (node (lf 14429642899) (lf 14564368595) (lf 3350935) (lf 14429642899)) (node (lf 1053944578930204810) (lf 14765719760) (lf 3441021) (lf 1053944578930204810)) (node (lf 102816283967642) (lf 7584211051) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 2885804043) (lf 100949364644900102929465358) (lf 139104060407996) (lf 2885804043)) (node (lf 14698373275) (lf 118211661586583) (lf 3424599) (lf 14698373275)) (node (lf 11812520078) (lf 15504007367) (lf 1982578) (lf 11812520078)) (node (lf 56630151028807) (lf 132506990739632) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 1171595) (lf 5436465225) (lf 3416479) (lf 1171595)) (node (lf 1482921) (lf 50033349713947) (lf 3506535) (lf 1482921)) (node (lf 7852171315) (lf 136904835670185) (lf 138553095848026) (lf 7852171315)) (node (lf 1035945575865442438) (lf 2007157) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 10403111059) (lf 63228026183699) (lf 3326245) (lf 10403111059)) (node (lf 12416589993) (lf 6241869901) (lf 3473779) (lf 12416589993)) (node (lf 466997) (lf 1941613) (lf 466997) (lf 466997)) (node (lf 58829979639883) (lf 1135041812513849524) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 11208417415) (lf 7315628109) (lf 2072701) (lf 11208417415)) (node (lf 5972877333) (lf 16443449557) (lf 3293509) (lf 5972877333)) (node (lf 11879686315) (lf 15705358563) (lf 3441023) (lf 11879686315)) (node (lf 11658900734477227950124) (lf 7449960527) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 10403045515) (lf 114912858300559) (lf 909407) (lf 10403045515)) (node (lf 6241345549) (lf 1777753) (lf 3359067) (lf 6241345549)) (node (lf 16174686381) (lf 1908841) (lf 119860592590926) (lf 16174686381)) (node (lf 118211393167559) (lf 64329148555315) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 13892706439) (lf 14027448521) (lf 3547567) (lf 13892706439)) (node (lf 6912548903) (lf 12765570287405265141786) (lf 3441003) (lf 6912548903)) (node (lf 16443154611) (lf 1925227) (lf 131957099724906) (lf 16443154611)) (node (lf 14027399367) (lf 68727329415253) (lf 14027399367) (lf 14027399367))) (node (node (lf 14161240211) (lf 133605361361107) (lf 3326251) (lf 14161240211)) (node (lf 15637881001) (lf 16980353243) (lf 3277173) (lf 15637881001)) (node (lf 991289) (lf 68726792478765) (lf 991289) (lf 991289)) (node (lf 120410416455883) (lf 2040023) (lf 120410416455883) (lf 120410416455883))))) (node (node (node (node (lf 1204363) (lf 129206509461643) (lf 2039929) (lf 1204363)) (node (lf 12080816274) (lf 981902380739747986) (lf 3506487) (lf 12080816274)) (node (lf 1342130966025822218) (lf 1135028616763703500) (lf 3449251) (lf 1342130966025822218)) (node (lf 11584834534455803985946) (lf 139104127639757) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 335881) (lf 14832771277) (lf 14020088509751603462204) (lf 335881)) (node (lf 6107127827) (lf 12617996333166656897046) (lf 3408207) (lf 6107127827)) (node (lf 15906250925) (lf 57731273252903) (lf 138550948364346) (lf 15906250925)) (node (lf 516155) (lf 111225898279995991998988336) (lf 516155) (lf 516155))) (node (node (lf 13624500363) (lf 114363102478478) (lf 8658067569) (lf 13624500363)) (node (lf 1269911) (lf 14564384969) (lf 3539291) (lf 1269911)) (node (lf 7718002739) (lf 13282196226605859799080) (lf 119861129461846) (lf 7718002739)) (node (lf 118211393151111) (lf 1666395090623021106) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 1225023080049508360) (lf 1080978823360118984) (lf 3375389) (lf 1225023080049508360)) (node (lf 126455112851590) (lf 120960977617098) (lf 3285391) (lf 126455112851590)) (node (lf 4228325415) (lf 13355938164155175485482) (lf 4228325415) (lf 4228325415)) (node (lf 14027399305) (lf 139104664576181) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 2617368583) (lf 1053955576194228362) (lf 13872528070710125068344) (lf 2617368583)) (node (lf 5838659603) (lf 1744981) (lf 3440955) (lf 5838659603)) (node (lf 15772115115) (lf 1810649) (lf 3375485) (lf 15772115115)) (node (lf 103366643826858) (lf 1080994218401956012) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1138699) (lf 1695823) (lf 139104597410012) (lf 1138699)) (node (lf 14698111123) (lf 14564384967) (lf 3539279) (lf 14698111123)) (node (lf 11476983951) (lf 13208364209366475784230) (lf 1884262) (lf 11476983951)) (node (lf 1745101) (lf 132507057660081) (lf 1745101) (lf 1745101))) (node (node (lf 1171471) (lf 62127843434573) (lf 3293443) (lf 1171471)) (node (lf 10335993998) (lf 1117012018962530504) (lf 3408231) (lf 10335993998)) (node (lf 133052988022930) (lf 136905372803273) (lf 128657491050586) (lf 133052988022930)) (node (lf 963883583378350214) (lf 16309313715) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 3422773267) (lf 63228026216531) (lf 3227941) (lf 3422773267)) (node (lf 11879653543) (lf 120410617757850) (lf 3359091) (lf 11879653543)) (node (lf 1396149973103722518) (lf 129758144512170) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1663051) (lf 139104664330421) (lf 1663051) (lf 1663051)))) (node (node (node (lf 10134610055) (lf 6241755211) (lf 16712016089) (lf 10134610055)) (node (lf 14429642887) (lf 14832804051) (lf 3547567) (lf 14429642887)) (node (lf 3020251149) (lf 1859683) (lf 3359103) (lf 3020251149)) (node (lf 1548349) (lf 7584211047) (lf 1548349) (lf 1548349))) (node (node (lf 2885902347) (lf 100949364644900102929432590) (lf 1056879) (lf 2885902347)) (node (lf 120409073868947) (lf 14430134423) (lf 3473751) (lf 120409073868947)) (node (lf 11409866894) (lf 15504007335) (lf 2031736) (lf 11409866894)) (node (lf 56630687948871) (lf 132506990543024) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 13892706443) (lf 7583965263) (lf 3449251) (lf 13892706443)) (node (lf 1482925) (lf 12765570287955625001034) (lf 3211625) (lf 1482925)) (node (lf 7852204085) (lf 1080992019110232232) (lf 128658296356966) (lf 7852204085)) (node (lf 4899528713) (lf 68727597867123) (lf 4899528713) (lf 4899528713))) (node (node (lf 12013723795) (lf 120410953392339) (lf 3162411) (lf 12013723795)) (node (lf 11879653513) (lf 8389369947) (lf 3506547) (lf 11879653513)) (node (lf 8120639541) (lf 68727060930667) (lf 8120639541) (lf 8120639541)) (node (lf 50033081278475) (lf 1135043461982617780) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 13355901063) (lf 100344827939109294114947084) (lf 14020102025498824900700) (lf 13355901063)) (node (lf 5973155863) (lf 16443482325) (lf 3342661) (lf 5973155863)) (node (lf 12684992683) (lf 16242229475) (lf 3473791) (lf 12684992683)) (node (lf 139100906021045) (lf 7449927759) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11476787339) (lf 114912858267791) (lf 909375) (lf 11476787339)) (node (lf 6241624077) (lf 5973401685) (lf 3391835) (lf 6241624077)) (node (lf 16174686377) (lf 66528037642343) (lf 126457662455886) (lf 16174686377)) (node (lf 127007486189767) (lf 64329148424243) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 13892706439) (lf 132505178595529) (lf 3383707) (lf 13892706439)) (node (lf 6912532487) (lf 121510733439179) (lf 3457387) (lf 6912532487)) (node (lf 12685090997) (lf 59930564976683) (lf 138554169589866) (lf 12685090997)) (node (lf 14564270279) (lf 68727329415221) (lf 14564270279) (lf 14564270279))) (node (node (lf 14161436819) (lf 120410819158163) (lf 3359031) (lf 14161436819)) (node (lf 1400875) (lf 139103053766869) (lf 3252619) (lf 1400875)) (node (lf 1531963) (lf 13429788193594314162220) (lf 1531963) (lf 1531963)) (node (lf 129206509478091) (lf 1990887) (lf 129206509478091) (lf 129206509478091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15861cb83990a7d 0x91a2b1c1e30361 0x14122b2c24b03ba 0x141c27545678a0e) (w 0x145c22145698a0a 0x1464280456b88be 0x15be28c85168adb 0x11ca2b8c5190915)) (q (w 0x6a4068849d0992 0x116622c84d288e7 0x15bc280449d865e 0x15b423f44d38886) (w 0x15be10182e68adb 0x15ce12482210ac5 0x145c2bac51909d1 0x15de08781368a2f))) (q (q (w 0x148a290c5210885 0x4d22bcc44308ba 0xe6c2ac457b80c2 0x15cc125457d872a) (w 0x15fe0a680088ae7 0x7740e8825b0361 0x47c09084308b03 0x161617e85388b07)) (q (w 0xe041d945878a5a 0x162e1a483b48b13 0x143a2c6c0550011 0x13b4255458f88be) (w 0x12b626584ac8957 0x12f2241c4570905 0x144c24644bd8a32 0x12f625e850e8b23)))) (q (q (q (w 0x164e17d825d0361 0x122228ec51d0885 0xc0c0d845798af2 0xae41254595860a) (w 0x166612c81b08b2f 0x2cc004459b8a52 0x151c2cfc0af0b3b 0x121a2d0c30b061a)) (q (w 0x141c25a445b88b6 0x12c628c84b0896b 0x12d425445a38a02 0x169e18081b08b4b) (w 0x33a2d4c5130a21 0xbe40d845ab80c2 0x16be03081328b5b 0x114e068845308e9))) (q (q (w 0xbaa23ac20505d9 0x15c00445b180f2 0x16d605680088b67 0x43c09845b78162) (w 0x16ee02a80ce8b73 0x16cc29445bd8162 0x16fe03085288b67 0x12022e0c10f06e1)) (q (w 0x170e0b881850b22 0x12fa2c7c58f0949 0x171625984bf8a26 0x9222e3c4450a6d) (w 0x14da2e4c595037a 0x116425b45cb8892 0x12a22e7c32d0b9b 0x169411b45d18a0e))))) (q (q (q (q (w 0x14b413785348ba7 0x2bc184852c8bab 0x16862d085b30a56 0x14bc154839f0ba5) (w 0x15222e9c52b0a52 0x4ca29dc53b073e 0xee22ebc059021a 0x7941ac45818b02)) (q (w 0x15722ecc3b7076a 0xee22edc39b072e 0xdc22eec1e303d2 0xe4a2efc11f0252) (w 0x146426c45e18452 0x15a62b484108a33 0x13ca2f1c1c90491 0x179e24785e58a0e))) (q (q (w 0x92412582210421 0x13662ba84d88bd3 0xbac1778223041d 0x8a2f5c0610aeb) (w 0x146428745ed838e 0x10422f7c3610a33 0x115c28a45f18a02 0x2228ac5050846)) (q (w 0x6422f9c097012a 0x140a0acc15902be 0x112a2fac41f0b52 0x423685f78a16) (w 0xf6420745f981a2 0x17ee28984f087b3 0x17f62788513099d 0x17fe226844b0001)))) (q (q (q (w 0x262300c1dd03a5 0x133a301c003000e 0x180c06746058b22 0x182600f82488c0f) (w 0x16c605785b1019d 0x91a305c0b30c0d 0x452300c24b0c02 0x183609b8135023a)) (q (w 0x6c2307c0b505d5 0x51c0c4461184be 0x117424846138882 0x12461eb842288bb) (w 0x143a30ac17d081d 0xdca30bc1850ae2 0x108a30cc043008a 0x5aa30bc19b0c2e))) (q (q (w 0x110421c840d064a 0x17841d781348c37 0x80c12545e18242 0xdcc2f0836c8c3b) (w 0xfc02083728bc3 0x188619f84108c3f 0x4da311c38106dd 0x189e06d862581fe)) (q (w 0x11fc245816b0312 0x8409a46298882 0x18b608781328c57 0x18be07780f70bd9) (w 0x18c61ea81970865 0x8c0f580f70059 0x15a41d440f7855e 0x15a61c0842e83d7)))))) (q (q (q (q (q (w 0x18ce1fd83f9063d 0xbba17fc2ff0b4d 0xacc0e185a78b3e 0xb8415b80ce8c6b) (w 0x18e605b82ea8c6f 0x10ba26fc4ed09bd 0x4ca31dc43502ca 0x4ca31ec121024e)) (q (w 0x10d431fc11f0246 0x3bc09946418c7a 0x39a322c0e70c87 0x4cc09b80ef003a) (w 0x183402181368c8f 0x181630286128c93 0x136a325c1470309 0xadc17744db8a26))) (q (q (w 0xa64144464d819e 0xffc18e83d28c9f 0x194e12f82488ca3 0x137232ac3af071d) (w 0xf041b084f30a0e 0x195e1a583b289e7 0x10d232cc0db0675 0xcf4194465b853e)) (q (w 0x164e17c85928cbb 0x4d232fc2610629 0x2d429246618272 0x10bc0d246638a5a) (w 0xbac0a0864f01aa 0x7f418882610caa 0x1400f824b0492 0x59420d84048c9f)))) (q (q (q (w 0x6940f081bf02b2 0xbf417d82490362 0x16c4187831105f2 0x644087864f0132) (w 0x4dc09a811d0a4a 0xc44176464f819e 0x193c2964665848e 0x10e4310464f8cc6)) (q (w 0x14dc29782c30c43 0x193a333c3f907fe 0x36c3338535028e 0x24c0b6816f0286) (w 0xc2415184410902 0x19a60a081348ccf 0x1dc0a780d501ae 0xc243278663019e))) (q (q (w 0x193e151830d0a52 0x65c1b285190849 0x6540c8837701fe 0x16c403b82f10b0e) (w 0x2d4067843d0872 0xe8432745198a5a 0xc44175827d003a 0x7c124825d0b36)) (q (w 0x80c29885190012 0xa8c305866503de 0x14b429280b5019e 0x146618685290612) (w 0x1034280845f0c51 0x182e21c843307aa 0xcfc30583110b91 0x66c29b852f0a72))))) (q (q (q (q (w 0x6141fe8403032e 0xc2405585290a56 0x186a2e4c4410616 0x5f41ba83c30bea) (w 0xc7c29b836f07ae 0xbc420083fd0a6a 0x14b4295828305d6 0x14a4004830b061a)) (q (w 0x18402d80c900aa 0xc8c277847f0872 0x182e1fe852a8beb 0x5c40be80930a6e) (w 0x167230dc44102d6 0x167617382ed00fa 0x974327c061048d 0xbe417d81b10cc7))) (q (q (w 0x14a410180210b3a 0x14ac184852d061a 0x9642d6859c8cd7 0x92c121805d04ba) (w 0xc3429482030cd6 0x16b629583090a5a 0xba2335c05d0495 0x9640d882f904fe)) (q (w 0x1742d085b304ba 0xc34294824b0486 0x168629583090a5a 0xddc336c3b30a65) (w 0xc342df466f86ea 0x6c412e82470a56 0x167c17682f905f6 0x14a4184852d0042)))) (q (q (q (w 0x16862d0852b061a 0x10bc21a816501b1 0xdd41bb85390c82 0x4540a081328ce3) (w 0x19d60be85368ce7 0x11541fc85030cce 0x10840a385110a6a 0xa840cd83d50b86)) (q (w 0x35c32080870a72 0x38404986710ce6 0x98418981b10a66 0x110421c824904ba) (w 0x8142d6853101b6 0x14186852903fa 0xb9417180a50042 0x33c05a85250b42))) (q (q (w 0x7429583090a5a 0xdd421a85388c83 0x4540d281908ccf 0x39c32380d301aa) (w 0xbf418882490672 0x33c03c807705d6 0x16b4320859f0012 0xc3429485a1040a)) (q (w 0x18429583090a5a 0x1686295830d0a52 0x16b602e801d019d 0x1906022807d0011) (w 0x14b4338c2e5019d 0xddc1d346738616 0x141e28384d08cef 0x166e294825d0b35))))))) (q (q (q (q (q (q (w 0x165a33cc2fb0361 0x165e11780950b66 0xcb429280ff0c09 0xcfc05285b70266) (w 0x14d429b80cf01de 0x6cc11f852f01ce 0xaec19c840107fa 0x165c2d080db087a)) (q (w 0x168416282610a66 0xaea196c22f0b36 0xb14196801d0042 0xcb611785a10b36) (w 0x193a2cbc29b0361 0xc3c173432d865a 0x169c00e80210576 0xcb4294830b0a5a))) (q (q (w 0x166c327432d8b42 0x16ca302c5290b4f 0x92a2d9c52900ba 0xc2c29485b30566) (w 0x168413b827b0a5a 0x18da302c605065a 0xa0c2ce800900aa 0xcb4302830b0a5a)) (q (w 0x10cc29c467b8b42 0xf140cb819b07aa 0x115424684f1030a 0x14940a3861b0902) (w 0x193431b80a5016a 0xa0429a867b0032 0x1104302830b0a5a 0xcb413485a101b6)))) (q (q (q (w 0x123c241861a865b 0x100429a8613028e 0x33c05285b70a4a 0x4cc07f80470be6) (w 0x3bc19685a101b6 0x842d081c501ce 0x842cf80ce89e3 0x14a4185852d0572)) (q (w 0xdba278c5a109e2 0x160418f82fd0726 0x34c107840105d6 0x6b40f0812f025a) (w 0x9040e880e70356 0x8402080090506 0xc2c29680af0806 0x90402085290012))) (q (q (w 0xcb42d0802109e2 0xaec18782ea825b 0xc2c2968283015e 0x242f980610a52) (w 0x4b419685a10082 0x160605780ce89e3 0x166c13d82c50575 0x14b418585290492)) (q (w 0x4b42d085f30b02 0x191213dc00909e2 0x168427880470806 0x50213dc27b065a) (w 0xef420644f181ae 0x1334282861b0656 0x13ac22f845708fe 0x36c21e843909d2))))) (q (q (q (q (w 0x100c29784010a6a 0x16841fe853702fa 0xea409c862c877b 0xcfc06780bb077a) (w 0x9dc29b852f0422 0x14cc15d83fd0806 0x10e42cd8261058a 0xc09685a1087a)) (q (w 0x9ec00e8019000a 0xcb4110824d045e 0x9ec00c812d0492 0x188419e866c877b) (w 0x89422f85010822 0xc4c30d81b108fe 0x51c15e82c5058e 0xb9429282bb02fa))) (q (q (w 0x14d429b852f016a 0x10041fe8403019e 0xef4294830b0a5a 0x4b413d8019003a) (w 0x10e406d85a1065a 0xaec07b8134825b 0x9ee067859f025a 0x115424686250c25)) (q (w 0x100429a812d0902 0x1a404d80c0865b 0x11b406880490332 0x144000844b089a) (w 0x54422a84a70466 0x119c30980d9091a 0x42c09c813f08c2 0x4dc09a845f01fe)))) (q (q (q (w 0x5b406e808d0c52 0x99c107832d0c36 0x14a418a824d0442 0x6cc0e381c3055e) (w 0x14940be814704f6 0x167c17180b50016 0x10f406780a5008a 0x14d40f7812d0882)) (q (w 0x14bc1fe85370802 0xc4c12440498806 0xf5c30b40698576 0xbc42ca81470a72) (w 0x6f42db83150a4a 0x1a40e382af0476 0xc2c29480cf014a 0x110421c80490a5a))) (q (q (w 0xff429b84010a6a 0xb431781348093 0x97406786410bda 0xacc09685290492) (w 0xb602486730092 0xecc1db80f906b1 0x2d4101860c8093 0x33c294852d008a)) (q (w 0xb4295830d0612 0xc2c296402d825a 0xb1c0d840698a52 0x48c0d1409b858a) (w 0x70e16681b08183 0xaea11dc0610059 0xfec29b427b8136 0xef602d8008865b)))))) (q (q (q (q (q (w 0xdd4336444b8506 0x8cc20f8257089b 0x117c22a84a50a22 0x10f421c85010a06) (w 0x51c0ca85248467 0x143c22f85f50286 0xecc1ba836b083e 0x8cc206833f0a66)) (q (w 0x161c10783d702fa 0x6ac0ee81e105e2 0x6c2cf81d105d6 0x7bc21c81b30566) (w 0x14b40168041009e 0x14dc20085350616 0x14ac201852f07fa 0x8ce11d8529061a))) (q (q (w 0x115e11182df04f5 0x115c233c0c905d5 0x14b429582330896 0x8ec294830b061a) (w 0x8a016c02d0082 0xbb40f3859d0192 0x4b404d81b1062a 0x2d43064233805a)) (q (w 0x8a41b680c90166 0xab418a82ed063e 0xb4140812d0806 0xb417382770466) (w 0xba4335859e8467 0x166c13f85b28477 0x112e29482430496 0x14ac18685290476)))) (q (q (q (w 0x92a119c02d0466 0x14a4016823b80c2 0x8ce119852d0616 0x89c2cd829704f5) (w 0xb429482430466 0xcf419f844c88af 0x1404287840d083e 0x43c1b9441f8872)) (q (w 0x51c298844d8a4a 0x13bc1e083c50632 0xf5c0be841f08be 0xc7c29b852f0622) (w 0xa041fe84030a6a 0x161c17d827b04d2 0xb422b830b0a5a 0x91213dc23305e2))) (q (q (w 0x14b417c859b00c2 0x14ac18683090a52 0x8ce016823304f6 0x14a2122c2f90cf1) (w 0x18d4122427b8c9e 0xc2c186852d0a56 0x1492140c233005a 0x107e0cb819b0322)) (q (w 0x9ea22bc2c3081d 0x167213dc02d0502 0x14a429682470036 0xabc295830d0612) (w 0x8cc016827b062a 0x10742f0864884f7 0x3543344281825a 0x10bc21981290346))))) (q (q (q (q (w 0x9f418f82810a72 0x16cc0e482610532 0x167405a85290b36 0xacc03e852b061a) (w 0xb409682e705da 0xea2016c27b0466 0x122c22f84e90cc2 0x14940a3817d0b92)) (q (w 0x14d429b85b7067e 0xff406785330a5e 0x9840e281c70802 0xc24294852b047e) (w 0x10e4016852d0616 0x934119812d087a 0xb613d831104f6 0x71629783190a61))) (q (q (w 0x10c12582ef00d1 0x17cc02a8647008e 0x100c01682b70572 0x80c09686488087) (w 0x14b405a802d019a 0x14ac18685290612 0x17bc21240698086 0x1852066c43d0872)) (q (w 0x194429b83d50586 0x115429a850307f2 0x109406685110632 0x14bc03b841f0cde) (w 0x7c0f081bf0012 0x7bc21c80cb0492 0xb410282030a62 0x6c42cd858705e2)))) (q (q (q (w 0xc3429481fd05f2 0xc24296806905d6 0xd92034c0430a56 0x5fc30640cd89be) (w 0x92413085330a32 0x7c2d98203025a 0x81403480790132 0xc24296830d0a52)) (q (w 0x1a601680430a56 0x1674173801f0895 0xc3418480690a5a 0xb601680430a56) (w 0xc2429682f90b4d 0x10c295830d0a52 0x1662016c02d00d2 0x17dc24c404384ba))) (q (q (w 0x94034c1a90002 0x28c04280830052 0x5941fb40258142 0x9940d840298856) (w 0x21614e842e8107 0x28621581650349 0x146a096c2fd0865 0x110c16b8233897e)) (q (w 0x1004201831e84f7 0x7c40fb80688503 0x7de094842e83e3 0xbac1738045041d) (w 0xace1158390855f 0xf1a1fbc0b50321 0xd820c0c3670302 0xee220fc39506ee)))))))) (q (q (q (q (q (q (q (w 0x9ac03444398692 0xb2c0e1426b84e2 0x20e13180828387 0xee41d981270565) (w 0x10f6321813684e3 0x112e022803d048d 0x13141e084cb09ed 0x7fc1c3836c88ab)) (q (w 0x11fe2bc816c88bf 0x110a22dc45b0971 0x146c22144818a3e 0x1444289851a8917) (w 0x127c0d4448d8886 0x127e12683148933 0x148a252c4cb0971 0x110c0c484b988ba))) (q (q (w 0x122624b8488899b 0x13ae049817d08fd 0x13be123801b0485 0x13ba281c19b0309) (w 0x13bc0e9450584c2 0xb2418a45118486 0x8ac11483148a33 0x145e28b84428a37)) (q (w 0x10ba28fc33f0651 0x7fc28843e387c6 0x16660d880430af3 0x167610082fb05cd) (w 0xca419780eb068d 0x131626584c4868f 0x110a265c0b905dd 0x6bc13344b98972)))) (q (q (q (w 0xdb4023820c8b43 0x12e40c245a786de 0x13462e884d08973 0x17261f28303085d) (w 0x8ce221823305b1 0x142420881670655 0x10ba0b3c43f09aa 0x6dc11845098b2a)) (q (w 0x17861a483b28ba3 0x170a014c29f0051 0xac407b45c3834e 0xac601685d281ef) (w 0x2227c44f0001 0x11b4068400188a2 0x11b623780d088a3 0x6a2068c47101a1))) (q (q (w 0x128c10f41a98936 0x110e2918442843f 0x87a234c51308d1 0x125c231421f89da) (w 0x119624b846488c7 0x11da235c49708d5 0x14340d4446f8a16 0x11b627f846c8353)) (q (w 0x113a068c4e701a1 0x125423e444f8992 0x624a800088e3 0xca223bc2290ca9) (w 0x84004447d8b9a 0xe6c0fa85d0892b 0x126e25f84a6892f 0x49c06983590771))))) (q (q (q (q (w 0x2ac28143598722 0x132625f848a8947 0xeda13dc1f504f5 0xe2c02444e78456) (w 0xd0c1a2847289db 0x13fe28b83a68687 0x140e20785a3054d 0x1042285c1fd0a21)) (q (w 0x169411c450d8ace 0x148e2e282dc8a27 0x92412180410421 0xee409383908b9b) (w 0x4a41c745d18766 0x12f416d45d38866 0x66c17b80ab084a 0x145e28b83a4897b))) (q (q (w 0xd8205dc0050175 0xddc27f45ed89b6 0x17be24d82d689ff 0x17d616c85c5054d) (w 0x129a281c0930a05 0x2b40a745ed8bda 0x13522fbc193031e 0x6dc19482d7098a)) (q (w 0x922302c39b03ea 0x184e020800303a6 0x185e28886158422 0x108c25183bf05b1) (w 0xdcc09083928847 0x64004412186da 0x140e0be85028947 0xf0228ac515081d)))) (q (q (q (w 0xe042d3461b8bf6 0xd8426f84b68c43 0x7d40db8319054a 0x2d4176462584de) (w 0x10ba317c1ef0c53 0x18d61f485d38ba6 0xb9a31bc3e9085d 0x482320c26903de)) (q (w 0x2ac21141218406 0x59421a442385ee 0x19160b283f28c87 0xb5a326c5e50981) (w 0xcf41d9445588aa 0x10bc32284348ca3 0x1956111836c8c8b 0x9ea330c1b900d1))) (q (q (w 0x114c272427b873a 0x21614d808488a7 0x7741d944e58c8a 0x7941da466983c2) (w 0x3411c466b876e 0xaba006c1b90552 0x8c20dcc3810716 0xed210cc219042e)) (q (w 0x8041b6466d8246 0x85c1b0466f8706 0xe043344217843a 0x19ce21483b2843b) (w 0x53a33dc6510651 0x6540c9867d82b6 0x78c0f485888cff 0x12240a1816c83c7)))))) (q (q (q (q (q (w 0xbb403e82888d03 0xbec100859d0d07 0x6dc1524201835e 0x6ac0d683068b3b) (w 0x1a161c58644860f 0x1f4107c20f05d9 0x1a1e1578289000e 0x16242d3834b063d)) (q (w 0x11e408346898702 0xe0c1b6446d88da 0xa6c113856288f3 0x1a2e1c183b28ac7) (w 0x10d2341c68305cd 0x10ca346c3890342 0x412347c3eb033e 0x1a0a237c45108de))) (q (q (w 0x5941fa469187fa 0x1a4e041858882cb 0x1a2a2cec26f0b39 0xbcc034468b8106) (w 0x8ac11282e68d2b 0x1a661c684308d2f 0x1442211c19b0845 0x10ba34dc24303be)) (q (w 0x7f434145638ac6 0x1a7e05280ce8d3b 0xf041e3815507c1 0x18d631a81b08d43) (w 0x18de17f86370361 0x106a351c0770321 0xe1c32246a587aa 0xfc12346a78362)))) (q (q (q (w 0x1aae0df82428d53 0xcaa23cc1ff08f1 0x165a06ec34501ba 0x78412143458446) (w 0x1ab611283b28b2f 0x15e2308c25b0c21 0x2140d845798356 0xee2042c38103c6)) (q (w 0x8941ac46af81ea 0x1ac635685d086b3 0x6521acc3590091 0x134c20846b3829a) (w 0x1ad613f82ea89a7 0x13da35bc10306cd 0x6bc34246b9894a 0x1aee0d7838e8d0b))) (q (q (w 0xa9235ec26f054d 0xcfc1d446bf84de 0xf5c13785028753 0xb5c2e282aa8d83) (w 0x1a7617d869c8d87 0x70c16482fb0d05 0x1a9e2ca86a685f7 0x125a20ac415085d)) (q (w 0x1382362c1f50bde 0x186c25946c7895a 0x1b2622e81868c37 0x70a2e1c1470b85) (w 0xbf432f46cb84b2 0x10bc20c83b28d9b 0xf5c28a46cf8716 0x2ac16c45158876))))) (q (q (q (q (w 0x1b4e08781948da3 0x65233bc3950ced 0x2d417746d58226 0x64c0ad81948daf) (w 0x1b6e18184348db3 0x64a199c3330261 0xebc09946dd821e 0x4da36fc10f0b82)) (q (w 0x39c09b46e18672 0x1b9608886e3887a 0x19e2373c15b0865 0x1f417346798536) (w 0x45409846e985da 0xb2c34581c28dd7 0x1bb603082488d17 0x1bbe18e83d30809))) (q (q (w 0x16722f8c4b10be1 0x1672289c1b70a26 0xa92291c26f0a46 0x8322e2c2dd0b8a) (w 0x1bc61b9836f044a 0x143626e833f0a19 0x10d219cc33901cd 0x39a379c123024e)) (q (w 0x1ec0c746f581e6 0x48c1db407b8326 0x19ee22c867a8def 0xf0237cc2ff05d5) (w 0x5740a745fd8bfa 0x34c09e85d88df7 0x160604a85808dfb 0x2237fc15b0349)))) (q (q (q (w 0x43433f470180ee 0x1c160a383c48e07 0x5aa383c5fb0789 0x10ac0b24709828e) (w 0x10ae094839282cb 0x1c2e0578079019d 0x132c144829705d9 0x194e0e086528e1b)) (q (w 0x97c2e881e10491 0x178e02e85e28ba3 0x74a387c2230421 0x77c0e9471183c2) (w 0x1c561a783b28e27 0x1c5e1b7822506e5 0x8e238cc38506dd 0x1c6e2a18559036e))) (q (q (w 0x1c5c1b7842b0325 0x414227847a8857 0x4c401e84a2820b 0x434004403d8266) (w 0x11ee0588192889f 0xf60c9807b0079 0xa5c14544a38212 0xa7c1f9428b85c2)) (q (w 0x362170c4350862 0x8a41c8471d8212 0x33a114c3b50772 0x1541de4391815a) (w 0x14bc0db852a8e3f 0x1c8e1ff84010e43 0x17da0d3c1a70a49 0x196c1f947258342))))))) (q (q (q (q (q (q (w 0x4dc085860c8cb7 0x1ca61c686fc8e4f 0x1cae085838906dd 0x1cb6084863f0325) (w 0xc521f8c65b07e1 0x20c1dc465b85e2 0x1cc61c083b48e5f 0x4c402d80f101cd)) (q (w 0x7d411847338266 0x3d407881348e6b 0x1ce602d80ce8e6f 0x17ac2c0473b812e) (w 0x2d439d80090506 0x64a2c0c10f021a 0x6c06745eb816a 0x17bc11c473d812e))) (q (q (w 0x6522f7c441087e 0x10ec360473f829e 0x17d2360c2c30882 0xb0c28a45f58882) (w 0x8ac1c7474182fa 0x1d0e08786f0871f 0x1bba3a2c05b026d 0xc8419d46ef87fe)) (q (w 0x95c299474787fe 0x10c41c784328e93 0x4c40878228871f 0x5c00e81348e97) (w 0x1c660858718802f 0x1d3615285a50461 0x190e1c086430ad1 0x8d23a7c5950869)))) (q (q (q (w 0xc2c0fa8521095a 0xfac0cf84308ea3 0x1abe1a886ae8ea7 0x10c23aac0830629) (w 0x7d416d47578702 0x1d6e26883288eb3 0x145a2fec5fd0651 0x140a28bc44706ee)) (q (w 0x80c12345038586 0x74c11185cc8ebb 0x1274240475f8a22 0x9bc361449d8632) (w 0x1d8e13786d08ec3 0x14da1adc1e506b5 0x6b42d047658586 0x1d261db87488b43))) (q (q (w 0xfe09a803f0261 0x9bc35e86b9078d 0x3e407981348d73 0x17460d585d081e7) (w 0x15960d582110ac9 0x243b3c0b1019d 0x43438043918722 0x12823b4c1910326)) (q (w 0x49c23b447188e2 0x59614f816488ef 0xce203ec07d0515 0x111c33b428b8042) (w 0x97e12f87148673 0x1af2248c4450921 0xc2c24b44a18612 0x1676185859c892f))))) (q (q (q (q (w 0x320b3c43b02cd 0x6ac285400d861a 0x148e18585228a17 0x1b0a2e2c3090b89) (w 0xe7c28946778612 0x1af61ce87508a27 0x127228bc3950a2d 0xc343a6449d8736)) (q (w 0xbee16582fa8d87 0x1afa302c30d0c09 0x1c38146bf8612 0x9ee185827a8e07) (w 0x144a344c1ab0d11 0xc343624513861a 0x1d3603085e88d8b 0x18923a8c3090ec1))) (q (q (w 0xf3c18f4625861a 0xb8c1084761866e 0xc64195476b808a 0x2ee00180ba8edb) (w 0x69a3b7c2030cc9 0x9a4174417f82fe 0x15140db855a834f 0x1d342b281d28ee3)) (q (w 0x1dd602386008ee7 0x6dc19f85f10551 0x194a220c4410876 0x17c30445f180ba) (w 0xdbc38b83928c13 0xbc43b185868727 0xc10386008ec7 0x1dde0fa82dc840f)))) (q (q (q (w 0xf23bcc1f506cd 0xe3421a403d821e 0xe341f886988ef7 0x1a66087836e87e3) (w 0x18ae02f862b0495 0x165e1ab81e50b2d 0x10323bec3130d35 0x824265477f867e)) (q (w 0x1e0616184a08997 0xe3c17086bb07e5 0xfcc09382e087e7 0xe4c093836e85c3) (w 0x1114246849087e7 0x124613083b8891b 0x5960b2830f0835 0x64235dc14702d9))) (q (q (w 0x7dc2194783833e 0x18961cd862483ef 0x1cd2384c17f0e11 0x5fc25c4735873a) (w 0x1c1613787048973 0x8de0db839f046d 0x1e16223825709fd 0xd8a104c20906e5)) (q (w 0xe5427f478789be 0x1e26102824689ff 0x18aa3c5c2030a09 0x1b24221478d8282) (w 0x4fc09e80d88d93 0x1e4605285aa8f1f 0x1b8c00180210e99 0xd7c16d4793826e)))))) (q (q (q (q (q (w 0x964285435f884a 0x1a760d7869c8f2b 0x15aa3cbc34d0e61 0x19ac17f479982fe) (w 0x1bd600c86f48f37 0xf823cec0430629 0xe6c2a443e18522 0x1cbe1a7872e8a93)) (q (w 0x1dfa325c17f0c95 0x8ac0d8479f8892 0xf1a3d0c3b70bba 0xeda1f0c3c307c2) (w 0xa6c3d047a38702 0x5840af84308f43 0x1e9618c83c682c3 0xdfa01fc03f0dd5))) (q (q (w 0x176c2ab445388a6 0x47c0d2457d8afa 0x4d22edc191032a 0x48c2c546eb80be) (w 0x17c09b458b8252 0xe741ca85428f4f 0x1dee0d0877a8f53 0x12e2271c5ff09c5)) (q (w 0x47406c44b9828e 0xd5a3d6c0f90f57 0x187c103435781aa 0xfd614f83f4840f) (w 0x134a3d7c11306e5 0x88c3b547b1867e 0x6160bf81848ed7 0x6220c3c17f030d)))) (q (q (q (w 0x5fc0c1418982fe 0x8de18682368307 0xfc2186c30b0e69 0x6b439743f181ae) (w 0x13360bf84cc8e5f 0x108a364c17f0d91 0xb43b1442382fe 0x1d8e1ce87848e6b)) (q (w 0x1aea28fc3970a3d 0xc2c3ac46bb82fe 0xc2618486b88617 0x1c3227fc44709fd) (w 0x6bc10746b98082 0x83e2ba8289052e 0x8da35cc0070d71 0xe7c2a1470d84ae))) (q (q (w 0x152a2a1c5610ab2 0xe5c3d845498a92 0x158609582468a97 0xd0a29fc39d0a7d) (w 0x1e0c38e475987b6 0x4441044785832a 0x14b43bb85288223 0x81433242098a62)) (q (w 0x1dde0ee81d08ccb 0x1ec6297839b0a61 0x1e92354c0470d51 0x13b40d847a584de) (w 0x6ac112804889db 0x13b23d9c5cd0486 0x1e6a3dac1af04b6 0x574373479b885a))))) (q (q (q (q (w 0x1ede39085288dcf 0xee229fc53f0aad 0x18441214557827e 0xe6c1cf85408487) (w 0x57c0d1453f8a7e 0x14a418c87788f73 0x1eee29a852d0a62 0x4b23dec1fd0385)) (q (w 0x80c1b981210316 0x1f0608681948f7f 0x7b23e1c5950629 0x13641d2402b8056) (w 0x1ad605786b489b3 0x13b223ac0b308e9 0x98416482c5058e 0x81422582ec8f8b))) (q (q (w 0x1f1e14186388897 0x1aea2f3c5e70c95 0xe4026456d8ada 0x6bc13e82ae8073) (w 0x1f2e03086e28f93 0xa2a2b9c0610ae5 0x1f36306811501a6 0x6523e7c10d0dc5)) (q (w 0x72430e47d18cfa 0x11d4374800900ba 0x43c1f9862c88eb 0x1f5605585548fa7) (w 0x1572105c2230415 0x13222aec7a90732 0x25c38044c9805a 0x14a41ce85308faf)))) (q (q (q (w 0x153c1ce853c8fb3 0x89e11384e68a7b 0x139e294839f0a5d 0x15063d4855d0a81) (w 0x1e622aec4470a65 0x172c2994799805a 0xb433a847e8b97 0x1f6e1c0866a8f53)) (q (w 0x14e23eec2c70b29 0x52c38e45c78b8e 0x14e23efc1930322 0x88c2e0455d8aba) (w 0xb42b547e18456 0x8ce01682328ad7 0x157a3f1c3810e9d 0xa922a2c545073a))) (q (q (w 0xb416d42a5805a 0xb6601682d885b7 0xaa216bc02d05ad 0xb415542a9805a) (w 0xa9e01682a68557 0x8d216ec02d05b9 0xb41184235805a 0x8e601682388463)) (q (w 0x13aa23fc02d08fd 0xb422144eb805a 0x1476016851c8887 0x1482245c02d0915) (w 0xb42404521805a 0x115601684548903 0x1332281c02d0a05 0xb421144cd805a))))))))) (q (q (q (q (q (q (q (q (w 0x12f601684bc8847 0x1c6a10cc02d0431 0xb4368471b805a 0x145e01685168da3) (w 0x123224ec02d0939 0xb43b1448d805a 0xd7e016835e8ec7 0x1b2227fc02d09fd)) (q (w 0xb425c46c9805a 0x152e016854a8973 0x822269c02d09a5 0x14c135402d805a) (w 0x125c11c825100a2 0x33a104c1b703ea 0x105c356426b8c8e 0x4ca356c2610386))) (q (q (w 0x129415447e5809e 0x156c23e82a48fcf 0x1a6a23ec4370ee2 0x1a6e16482610f7a) (w 0xedc11681250071 0x10dc2e782a48073 0x6dc3ad82388b9f 0xfe429a475b886e)) (q (w 0x1444001870e8f7b 0x754015470f8ebe 0x6c00981ec8057 0x4cc00c80e68027) (w 0x1d7e122831483ab 0x1fa613183ab0b4d 0x4ca3f5c68b0835 0x1bda37ac1310dea)))) (q (q (q (w 0x2c436a46f7871a 0x16a62d4848a8dab 0x10ca3f6c10f0879 0x29c34a46fb8df6) (w 0xb4019825500a6 0x12fc18682390432 0x19dc25b84b30956 0x7d4117843f0556)) (q (w 0x24c0db82d106ba 0x17bc031823080a7 0x23c04e81f10186 0x11ac25584b50556) (w 0xb6426384c30982 0x18e16082bf087e 0xc52047c49f0461 0x4cc09381410dbe))) (q (q (w 0x14c408785c1087a 0x7bc314852d03ea 0x12d4031859c813b 0x1edc13782d90982) (w 0x18e29585290a5e 0x17d2061c2c30659 0x2c03180c30126 0x14ac29a826f014a)) (q (w 0x7d4294400b8a5a 0x2dc03c857480c7 0x30e1378052816f 0x14c20f8c5a308ad) (w 0xb4413780530e86 0x866294817f0a4a 0x7c215fc3d70a71 0x1b8a0f8c78107ae))))) (q (q (q (q (w 0x14bc10c8773021e 0x14b4151817f0a4a 0x1c7224fc3fb0583 0x2b40ca81590e6e) (w 0x5fc29280cb00ee 0x5940f086ec8b47 0x17be1fc8593048a 0x1bbc29a85150b09)) (q (w 0x17bc29b86750586 0x4240cb80b70142 0x6540c882f1021e 0x2b400382a30c72) (w 0x5fc292807900ee 0x159403140a18b46 0x14e425f859505ae 0x1e040f8826f0966))) (q (q (w 0xbc4296843b0a6a 0xa433a86ef0a62 0x127a031c2a30a6e 0xfe405bc5350642) (w 0x1405b406380c6 0x2b436983f9000e 0x14a205bc17f0a4a 0xaa40d9874d0e46)) (q (w 0xf5420785010962 0x14dc151843b0dde 0x6bc167851a893f 0x4fc2e9842f0356) (w 0x1e141ea80e3026a 0x9bc16085390a06 0x127c29a832103e2 0x2dc29b86750586)))) (q (q (q (w 0x1c00282a30876 0x149405686d30a5a 0x1c002806302fe 0x5fc29280ad0da6) (w 0x1e406580a10322 0x5fc29280ad00ee 0xcb429740638116 0x28629880c30d82)) (q (w 0x2de0fa87230ced 0x14cc0a5813f0e39 0x19d41618441093e 0xfe432380170a6e) (w 0x9a41ff852f0197 0xbdc0508535016e 0x5fc292871f0116 0x1d34294852d0a62))) (q (q (w 0x2860318009003e 0x14a438f808b0195 0x18c004801f0e9a 0xffc297817f0a4a) (w 0x22c05b82690197 0x1d34294852d0a62 0x2de0318009003e 0x130425a87810659)) (q (w 0x9bc06182d70a5e 0x7d404580b70a6a 0x2400f874d0a52 0x2de298852d00c6) (w 0x3643c2819f0df5 0x14bc396833b01e6 0x1c7c29a83210186 0x30e0bf85250a62)))))) (q (q (q (q (q (w 0x32c297826900a5 0xbc4061853107fe 0x14a40508539016e 0x2400e801f0e9a) (w 0x28603180c70a5a 0x52c21e872d01b1 0x149405bc10d032a 0x1c7c050870302fe)) (q (w 0x5fc29280c700c6 0x174c0a785da8143 0x504307829901aa 0x1a7413083110b36) (w 0x1c7c396822f0c12 0x31c3818009002e 0x1c0c107817f0a4a 0x28406380630546))) (q (q (w 0x183a061c17f0a4a 0x1494188859b04fa 0x284117860902fe 0x32e03180090186) (w 0xcf4358827105d9 0x12c416185010822 0xfe415585370cea 0x1f7c1ff819f0f6e)) (q (w 0x10ec09f808301b2 0x7c60bf85250546 0x161c1ba83c9085d 0x10ec19c83a70a72) (w 0xffc3db42c1887e 0xb0427484b10556 0x4e40f8853304ae 0x22c151872d002e)))) (q (q (q (w 0x9f416885310e3e 0x31c2ba82690186 0x2406585290142 0x2dc0bf852500c6) (w 0x31c031871f0186 0x362050c17f0a4a 0x1cb421e867d0296 0x28408786dd0da6)) (q (w 0x5fc292871f018e 0x28639c806380c6 0xddc38686c706c5 0x89c3aa40b7887e) (w 0x8a41a784170362 0x14e405b85330187 0xc6413f85bf009e 0x1542ba82850a6a))) (q (q (w 0x2d4067871f0b56 0x5fc292853100c6 0x1a1c11283b4816f 0x32e3cd83510c52) (w 0x52e1e38169065d 0x129c25485fb0a0e 0x1e1406585330e1a 0x14d418c8405016e)) (q (w 0x15d4134827f050a 0x3fc084812b0a62 0x10fc0ca81910da6 0x16ac02a871f009e) (w 0x16fc15187210a5e 0x5fc29280b5019e 0x10b437f40b780c6 0x43c36e836f0252))))) (q (q (q (q (w 0x1fc18f86390aea 0x15438f80b7029a 0x2d403185ab019e 0x14da05bc17f0a4a) (w 0xbc42c383fb0e82 0x65c03f85350c72 0x43c36e86d30d66 0x149405a80cf0e3e)) (q (w 0x14b405b806302fe 0x14d43a085868197 0xfec29b8191032e 0x1542ba828500fe) (w 0x33c065871f0b56 0x18c0bf8525016a 0x536178852d016e 0xddc210858f0469))) (q (q (w 0x14e429983d704ae 0x8941108645076e 0x534314868703de 0x4ac0cb83fb0a6e) (w 0xa140ca81910a6a 0x14c42ba807f04fe 0x1542d580b70196 0x33c027871f0b7e)) (q (w 0x10fc21d852d016a 0x18c151817f0a4a 0xbdc3538538816f 0x8d425384bf05ae) (w 0x2dc13783bb087e 0xb3c3aa40cb880e 0x6bc06582570a66 0x10410682130356)))) (q (q (q (w 0xb4403182a3019e 0x7bc1178407016e 0x14e417b800a8197 0x84c0d581af0d4e) (w 0x32c05885b7041a 0xb44151817f0a4a 0x8bc20380b70776 0x2440eb80688197)) (q (w 0xb0c3c080670d86 0x2f405382f505e6 0x12d416b82dd0152 0x129c2548463097e) (w 0x9bc21f8235095e 0x2a416e4067816e 0x12cc23284bf004a 0x19d404987810976))) (q (q (w 0xc5415e840704de 0x2dc033824d04a2 0x1b4c064857680cf 0xf1c0a183370123) (w 0x29e1dd8317063e 0x1494053817f0899 0x17ec05b826f02fe 0x19c05b81f50a62)) (q (w 0x24c3c040678196 0x19c25980b7014f 0xc7c3b3821880cf 0x18c0bf85250a5e) (w 0x2f611783bb016e 0x1492065c0e50721 0x536031817f0722 0x137c17b866706c9))))))) (q (q (q (q (q (q (w 0x62c01684c30016 0x149421f80cf014a 0xb4403182a302fe 0x14c405b826f0776) (w 0x14c40fa814d01fe 0x2f40658577026e 0x14941178067009e 0x19e05b806302fe)) (q (w 0x32c0e485770e99 0x1012065c5bd00c2 0x16dc06583bb0546 0x18c05b82d10b56) (w 0x14a4203817f0a4a 0x8bc005406780ce 0x2e05b82d10546 0xc7c05e80550431))) (q (q (w 0x14a41dd80b70a5e 0x53601085e8817b 0x12cc22c85fb0295 0xc640d982ab096e) (w 0xb4421f85310bd2 0x18c2de80b704de 0x52e030817f0a4a 0x18f40e1865f0281)) (q (w 0xdbc38b862d087a 0x184049814b021e 0xfec297831f017a 0x14dc1dd817f0a4a) (w 0xbdc29c406780ce 0x19c3de414b8866 0x8240ed841082d3 0x119425585010146)))) (q (q (q (w 0xaa425d84b70962 0x10fc21d81b700a6 0x14ba051c2c3016e 0x24c05181d787fe) (w 0x242051c5370cea 0x116419783cf01b6 0x14bc39082a9096e 0x16f43a183170636)) (q (w 0x28c29882c30126 0xb4403182a3087e 0x8bc0bf8525016e 0x14d40b480918a6e) (w 0x52c2fa40a380ce 0x127c13482870532 0x14dc33a82c30126 0x1e9c0c5818d07f2))) (q (q (w 0x29415185e90042 0x14d406480b1015a 0x16dc051852900ce 0x5fc29280b705a2) (w 0xcfc16181ea8297 0xfe429985370cea 0x1bb409c824d04c2 0x15dc08780210266)) (q (w 0x10ec065852f0296 0x16dc05b82d1087e 0x14d405185290192 0x5fc292806300ce) (w 0x18c05185290b56 0x28e1eb845680cf 0xb5c26084b5014d 0x9bc03382f103ea))))) (q (q (q (q (w 0x18c2d58529016e 0x177c21681a4814f 0x1b740a4820d0b82 0x1b4c3f087030012) (w 0xb4405080a70a62 0x5fc2928067016e 0xcb403185ab0a6a 0x18c2d58535017a)) (q (w 0x24604885288143 0xfe405080630b56 0xfe404840638142 0x8403383110dda) (w 0x16dc056871f0aee 0x2460bf852500c6 0x12ac24b82550411 0x10fc18580530986))) (q (q (w 0x29403382f1016e 0x14e048853100c6 0x1dac2948311048d 0x2b438f80670122) (w 0x246031817f0a4a 0x14e048805303ad 0x16dc03382f10015 0x14c0bf852500c6)) (q (w 0x24604982aa8017 0x16cc18882490366 0x130425a800b0a52 0x14c29a826f05b2) (w 0xbc403180a5015a 0x5fc29280b700ce 0x14e18882488017 0x71c031c0c90491)))) (q (q (q (w 0x10f4346814080cf 0x844087862d0fa6 0x96413082810496 0x14a40e3805300ce) (w 0x14942db80b50162 0x324005852b02fe 0x4640aa846e80cf 0xd841e383c100a2)) (q (w 0x179411a80dd0f76 0x1304255845909be 0x14c401683190986 0x14d429b8743013a) (w 0xa0420083fd04d2 0xc4c20182bb0a5e 0x29421f824d0622 0x16dc04b80b50162))) (q (q (w 0x2c295817f0a4a 0x146033822f0192 0x103c1ec81190eb1 0x159c0b387bb06c2) (w 0x130c26084c509be 0x14c418c843f0876 0xcfc26c40a18a6a 0xdd4299836104ae)) (q (w 0xbdc29c86450716 0x7d418c80a10616 0xb1404d8531042a 0x1d0c29a852f057a) (w 0xa042008403062a 0x2c4052843f0876 0x19c11780b50a5a 0x19d429b817f0a4a)))))) (q (q (q (q (q (w 0x2c29580510a32 0xc3c03e82ba80a3 0x16dc04b80510802 0x5fc292800b0a56) (w 0x147c268830c80a3 0x1b1c3dd407d84ae 0x4dc07b80ff011e 0x6cc117843f026a)) (q (w 0x14c40fa81cb0a5e 0x32402880210aee 0x14b4005852b0b6e 0x19c0bf8525016a) (w 0x29e200852a8143 0x3fc3dd40b78016 0xc2c26184df026e 0x14c405b80a105e2))) (q (q (w 0x72c010852f0aee 0x324033822f00a2 0x294005852b087e 0x149405a852d0b6e) (w 0xe14215405182fe 0x16ac2ba406786de 0x18e417e86ff00ce 0x1c0c33e87d70506)) (q (w 0x17ac0ca82810802 0x2c29580510b02 0x19a2050c17f0a4a 0x1f41838533085a) (w 0xc3c15d81b303a2 0x16fc1fe85370a5a 0x33c38f807f00b6 0x16ac3a185310632)))) (q (q (q (w 0xa0402887030fae 0x14d40bf85250142 0x14ac201852f0802 0x1ddc18a407d8016) (w 0xd8205bc4030576 0x13b41ba85330a1a 0x14dc21f843b09ca 0xaf429785350632)) (q (w 0x14e417b8514817b 0xb1c1628313017a 0x65c03e80b7057a 0x19d429b85350806) (w 0x1c7c03f805b07fa 0x16ac3a1853103ea 0x16fc050852d0502 0x100438187d7019e))) (q (q (w 0x1494005852b00a2 0x1e84219407d82fe 0x6cc29c85330576 0xf541eb824d04ae) (w 0x12b41e182350472 0x1eec26e84e10bca 0x1f403d80ff0256 0x1fc29881f50632)) (q (w 0x13c38f85bf0e86 0x50c3eb80cf0b56 0xa04050852d087e 0x14420087030a6a) (w 0x100c297817f0a4a 0x2c29583fd0a6e 0x33c040871e80fb 0x2c2f9852a8103))))) (q (q (q (q (w 0xc0c16280b6817b 0x2040b185db0112 0x33c02d85ab0322 0xab432d82d68103) (w 0x8d4040824d04d2 0x7d427084ad098a 0x16ac02785bf0f76 0x3fc29880bd019e)) (q (w 0x14bc03e81950da6 0x10fc20084030e06 0x1494005852b00a2 0x2e050852d02fe) (w 0xed2028c26f0465 0x934118407d827e 0x22621b84f28103 0x1812050c5e70e09))) (q (q (w 0x1ab42ae40b78632 0xfec28840bd8b8e 0x98c16682c9017a 0x2f62ae85c70386) (w 0x11f418c836d0abd 0x9bc2ad831f067a 0x8ac29685e10766 0xaf43de83bb0cf2)) (q (w 0x98c164852b059a 0x2f42ae85c70386 0x14b413785ce8197 0xa2409b82e901b6) (w 0x13400380550076 0xedc116833d024a 0x1ef41dd83b30072 0xb2429582cb057a)))) (q (q (q (w 0x15742e381c304c6 0x189417d852c8073 0xe41ba83830abe 0x1ef41dd855b0ee2) (w 0x14a4164852b057a 0x171c0e180cb017a 0xe62e383fb0aba 0x46401a84e306fd)) (q (w 0x136c006836106ce 0x135426784ad094a 0x11f4194875b04e6 0x157c18c83b3067a) (w 0xaf41d087bd086e 0x156c0f78529042a 0xe411285e10ee2 0x14ac2ae81c304c6))) (q (q (w 0x3605e85c70592 0x148c3ea86990a4d 0xc7c00682010a5a 0x7bc11285e10ab6) (w 0xeec05e85290072 0xb2429582bd0f7a 0x15742e381c304c6 0x9bc17b82d6801b)) (q (w 0x14a42ce84b3097e 0xaf416682cb0b32 0x3434583490a5e 0x1ef41dd82010a5a) (w 0xb2429581c30aba 0x7bc1b640358b8e 0xe0c1a4831f006a 0x70c3de83bb0d16)))))))) (q (q (q (q (q (q (q (w 0x1df201ac55d0b8e 0x7bc0fa852907f6 0x24c25040398592 0xb2429582bd0077) (w 0xb5a026c5c70f7a 0x13425984bf0072 0xd4006853105ee 0x1ef4164852b04de)) (q (w 0x1c2c14440398b8e 0x36c04985c2809b 0xba405280b30c1a 0x2f631485250336) (w 0x2f4065c4170d61 0xb2c1dd804f009a 0x14b412282c90a56 0x70c13182cd0072))) (q (q (w 0x15743de800d006a 0x19443ad400d8b8e 0x3417d81ef044a 0x1ef41dd852f0632) (w 0xd429882c90a56 0x70c13180390a5a 0xfec294855d0b8e 0xe4296869d0b8e)) (q (w 0x1ef41dd82c90386 0xfd43f5400d8b8e 0xdca01ac0d501ea 0x80c3ae80398256) (w 0xe601c8246817b 0x184124828b026d 0x9c401a803906d6 0xc7c13084910766)))) (q (q (q (w 0xeec006865f07f6 0xe62e3855d0f7a 0xbc40d980930ea1 0x144412281ef0a5a) (w 0x343de865f07f6 0x14ac01c834f04c2 0x184124855d0b8e 0x83201cc55d04c2)) (q (w 0x117432540f78446 0x2ac368819b098e 0x171c3de826f0a72 0x1d0c29241258a5a) (w 0xfec18f82f1024a 0x3418a80390776 0x52e2e387bd0a56 0x7bc3d781250a49))) (q (q (w 0x1ef429680930ea2 0xc7c178814b0b8e 0xc541fd852f036e 0x171c00687bd0776) (w 0x49629580390a52 0xeec18a82f90099 0x52e00685c70f7a 0xf5429c819b084d)) (q (w 0x143c35d81730fd6 0x62424785710906 0x3fc0a582ef014a 0xfec18f82f106e6) (w 0x24c1a7871506ea 0x91429281470a56 0x1ef41dd8315024a 0x52e2e3855d001a))))) (q (q (q (q (w 0x39c00a828b03d9 0x15dc1b5814a802b 0x1cbc01a8015026e 0x494122834f0e2a) (w 0x1ef41dd831507f6 0x562e3855d001a 0x14b413780b70a61 0x9c419e834f048a)) (q (w 0xbc401c85290a56 0x1ef418a83fb0a5e 0x2de2e3855d001a 0x1cbc00980350055) (w 0x540928245069e 0xeec18a83fb016e 0x342e3855d0f7a 0x12d404840138072))) (q (q (w 0x6dc11b80158952 0xe4294852b0a5e 0x171c1fd804f049a 0x119c296402b8026) (w 0xc44015826904de 0x4c29585c70f7a 0x2ec00b80ce8057 0x4d408780f101ce)) (q (w 0x1fa41d7841b0266 0x91414f831f0b4e 0x171c3de83bb07f6 0x9941318039001a) (w 0xac2ae80130106 0x5cc1ea87ea806b 0x12242fd86bb0e0a 0x9bc15584bb0966)))) (q (q (q (w 0x4c01c852d0fd2 0x1ef41dd83fb063e 0x14ac2e380930aba 0x8c432082aa816f) (w 0x121424384ab094a 0x3641f687ea81cf 0x4d438c813f0762 0x1aec0b8817301b6)) (q (w 0x10dc0a380b701ce 0x93401c85290876 0xc7c01580130106 0x15743de83bb07f6) (w 0x14ac01a85c70126 0x169c1d7862c816f 0xac00982630072 0x1ef41dd83fb063e))) (q (q (w 0x2dc29285c70aba 0x8c40f786de81e3 0x93401c8529086e 0x9a430741258aba) (w 0x49425484b50556 0x24c05b852501e2 0xd401580130a56 0x14bc1fd85c68057)) (q (w 0x14a4295802b036e 0x51c1e3402b8072 0xabc31482690a4a 0x8c429681ef048a) (w 0x133c25685fb061a 0x6dc18c832909aa 0x10dc19e83490a5e 0x14a429585c70f7a)))))) (q (q (q (q (q (w 0x994131824d0072 0xac298855d0026 0x14943178230806b 0x39c25b86bb0956) (w 0x106c0b980930556 0x91415782690532 0x342e387bd086e 0x93401c85290a56)) (q (w 0x4c041826504c6 0x3601a802b0aba 0x14b413780150619 0x14ac2e387bd001a) (w 0x4c12680390a52 0x14ba006c02b0a62 0x340db801387f6 0xe4294852b0b8e))) (q (q (w 0xdba006c5c707fa 0x1ecc1c087db0256 0xbf42ca81bd0492 0x172c13087c50cbe) (w 0x34140840307fa 0x165433486ec802b 0x342e582610cbe 0x9bc1e985348057)) (q (w 0x7043e5403584d2 0xbf42e681bf0073 0x3432f8595060a 0xac1c085cb04c2) (w 0x159205bc5cb001a 0x124405b86a90256 0xac1c085cd03c2 0x197c17e83050b2a)))) (q (q (q (w 0xae00685cb04c2 0x2de35482110ac1 0x3418183050b36 0xfa42cd40e7845e) (w 0x4ac07980f50836 0x39c18a82610282 0xac117800d023a 0x166c181863481cf)) (q (w 0x8bc006825d04b2 0x341f4858281e3 0xc02c8774823b 0x4bc2bd4125822a) (w 0x175c108862b0c02 0x5412d811d024a 0x3c4073861107f6 0x9bc2c340e78056))) (q (q (w 0x3c6006841d0a56 0xc1435482110c9d 0x39e00680e7062a 0x161c08ec0930ced) (w 0x7bc178800d083a 0x14ac376864f0366 0xc541fc853501e2 0x106a092c02b002a)) (q (w 0x68c06a815f0b2e 0x160c01583fb021e 0x10cc217836b001a 0x341f480e70606) (w 0xac11781250b36 0x4ce06a878c824b 0x15e20a5c5950ad1 0x97c30881b10bc2))))) (q (q (q (q (w 0x5541f4814a82ab 0xe0400a802b04be 0x39e073800d024a 0x185a092c1d50261) (w 0x10e41dc838b069e 0xe20a5c7a3076e 0xe042e6803987f6 0x197c182859504be)) (q (w 0x34015826101ce 0x173401c859482ab 0xac18a830501ce 0x18cc1b74039801a) (w 0x39c01c838902cf 0x1b4201cc00d0056 0x17dc29287050c9a 0xd5420d816507aa))) (q (q (w 0x364295852d0b2a 0x3c417880e70072 0x3401583f90a6a 0x16ba078c015062a) (w 0x3c406a80d70282 0x193a078c15501ce 0x6cc29a875103de 0x3f40f683f90126)) (q (w 0x3c4178802b01f6 0x165429680150a56 0x1cca07dc315001a 0x5041fd80f101ce) (w 0xe40aa802b01f6 0x65403b867c8073 0x29405580cf0a4a 0x3ee21e80d881e3)))) (q (q (q (w 0x117432585250d1e 0x9bc07882dd098e 0xe240cb81ef047a 0x10bc21983730a6a) (w 0x39c31983f90ba6 0x34181802b07d2 0x8bc01c82590b36 0x14b40aa80150a56)) (q (w 0x39e06a81408073 0x1efc00481330345 0xe2421982ed0dd2 0x18dc1f482070406) (w 0x1e5412e859b0c6a 0x3411782fd062a 0x5401c863307f6 0x1abc20d402b8056))) (q (q (w 0x1b3401540f186a2 0x172a015c00d0072 0x6b42b94039859a 0x18a07ec02b03be) (w 0x6c414a86f904c2 0x3407e802b03fa 0x24010860c80c7 0x90414a86b50c1e)) (q (w 0xac17f81b100c6 0x8140fe800d01fa 0x70c2e540638406 0x18e01581fd00c6) (w 0xb2c099c3f90d05 0xac00a85cb05fa 0x220aac063001a 0xbf4282844b0dd2))))))) (q (q (q (q (q (w 0x34031815504c2 0x556130864e80c7 0xac16580430c9d 0x18520aac1550b96) (w 0x5a62e587b504c2 0x2140d882cb0b95 0x3f4015800d03fe 0x7c3c8417f82aa)) (q (w 0x1bb40d987130b8a 0xf8c29a826f057a 0x3436581c3044a 0x14b400a852b03de) (w 0xac0aa834500c6 0x340bf816901fa 0x55403180fd002a 0x343e8843282d3))) (q (q (w 0x9bc05585c4837f 0xeec0df852b0a4a 0x72e1ff85348383 0x98412481b30382) (w 0x1c0238041008a 0x5fc10885cb0a5a 0x6bc14e829b0596 0x18c01582bd002a)) (q (w 0x18e0b4815503de 0x3f40158015059d 0x560b483fb00c6 0x222015c1e10b99) (w 0x179416986a10526 0x18e21b836109ba 0x5b207ec0150a51 0xaa425d84890cea)))) (q (q (q (w 0xffc29781b70126 0xaf421d86ef0286 0x21407e8295053a 0xb14295800d035e) (w 0x140e741558596 0xee407781bf0676 0x36429780ff069a 0xe340cf862506ca)) (q (w 0x1494272843306ea 0x12fc16e80a50156 0x10dc25b84b309be 0xc4c14e81ad057a) (w 0xc8429880fd03ea 0x14ac0aa853504de 0x214157852d058a 0x5414d81af052a))) (q (q (w 0x14d401d82cb001a 0x14ac157852d02aa 0xb1414d8295010a 0xaf400a800d035e) (w 0x3be17e86868077 0x12fc27282f105ad 0x189413784b306ea 0x3bc29681f50b3a)) (q (w 0x3404d852f0a56 0x14c400a8529057a 0x5a6182868482ab 0x128425d848902dd) (w 0x14b406d86750126 0x77c29580ef0676 0x6c404d832103d2 0x10ec0b4808502aa))))) (w 0xec15e8015001a 0x5560e180ef8a6a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(5,63),(6,2064513),(9,2039910),(10,1695873),(11,11812397191),(18,10330573039829757640714),(20,136355885326525),(21,70730757612093237240627401),(22,12766200861180406939674),(26,9003029019348689412179),(28,131955959603329),(29,132505715515521),(30,129205234262192),(31,1053944579198648486),(33,14228791503),(36,9150670557827942711496),(38,8929210537655790100622),(40,316947410733069348378386087962),(41,121509928026254),(49,4148114213233495217150278911281607022249328667),(51,76170997623352613229904026),(52,3099395317538511470598),(61,103366643761299),(62,132506990739625),(64,12323366354038542647366),(65,16174973137),(66,1139543212648243404),(68,319423593227634519713442840650),(71,100953423478051966244438086),(72,188022327492678),(77,14564384972),(78,8117540272765582041163),(80,35063091929836598136889370),(81,113643749973274493660618808),(83,1990742),(91,70730204164734479723012267),(93,119859250946183),(94,8670987648569758572721),(96,103916332548273),(97,76171514199766512648454316),(101,76171514199766512984260811),(102,15680227917992938782762),(104,220455571390504),(110,13208413752811003330601),(115,131953543487660),(119,1117025764669857921),(120,9187577559522083471529),(121,15637749902),(123,995415378242396298),(125,98967590617230),(126,1056846),(130,2140020494574620327942),(136,129207784661131),(142,3394610784962907553862),(144,76171182131347190535807180),(146,126455649747112),(150,139104597270716),(153,9187469461036264489162),(165,626472924402985975673557475504),(166,70730204160208885702017159),(170,1090003615539101825),(172,102816753819802),(176,139104060121269),(178,9187568547375361794232),(179,136905037275306),(180,1139547061408899277),(192,61484137322088339470216040594304098331),(193,1414163272303001642),(194,1414163272303001626),(195,1414163272302936090),(196,1414162721943142426),(211,990912328102002771),(212,216059672625224),(220,76473450488742895968469198),(225,16711885004),(226,128658296430691),(229,1892466),(241,1139543212648243401),(251,139104597278893),(256,1090000317138518221),(261,1053963823470985419),(263,599233709255209296722970951818),(267,13355938164155175641165),(270,1139543212648112327),(271,128452353245149422426865676),(280,12322920481182758551622),(282,12322920481182758551566),(283,12322888959833724805134),(284,12322920480632667160590),(285,13893189830),(289,1085484072322023622),(290,14832853192),(303,1121528814205788361),(309,126455246962830),(312,9298244509318241820880),(317,38689574245281106435366974),(320,1859799),(325,13356040359),(338,1540279456911474758),(339,1540279456911474710),(340,1540279456911376406),(341,1540278906820018198),(343,8634067138824709456076),(344,569517103203079228235150704654),(345,1135037413930541228),(351,138546586230899),(363,1558296054712647754),(365,1558296054712582170),(366,1558295504352788506),(368,626472622208523650349258932401),(383,139103053766856),(387,138553297944777),(388,34760233285634986286137366),(389,12765628834750780792858),(390,12322906976431257542726),(406,1892472),(409,128108608225450),(417,36573880323514957748928556),(419,7302553858654636839461814853500998),(427,1080992019110232245),(428,623996742093032377856596467912),(429,1117024664621293736),(431,63145347830456800377835441619514777626),(455,9335151511563211866284),(457,9298240006267967209642),(468,911162559004888583535002779696),(478,9799065738),(496,921139219441970303187357696050),(504,9335169527061702738093),(505,9298240006267967250602),(507,120409141239986),(522,1139547610761887961),(527,13356005721448725102666),(529,940939013525417482116043333691),(545,237503102435390),(551,102815814008966),(552,213308745809960),(553,37480832969660159670714408),(554,35063091961364546388115530),(555,13872528070710125060152),(556,3481959),(557,2810167),(558,3547451),(559,1139539913509298381),(562,3547417),(564,3416349),(565,3547421),(566,3910943954999190028298),(568,2711851),(569,3099395317540793450536),(570,8671010167118389436618),(571,130307833077937),(572,1085496717980852429),(573,103366643761291),(575,4722861912917274935318),(576,233105055924286),(577,3449143),(580,3547447),(581,228707009413182),(582,37783396492997435882717244),(586,109412615340170),(587,100949254004974105169363023),(588,224306009833544),(589,2842959),(590,38689869460746876463071270),(592,12618090910408166268950),(593,103366643810477),(594,3514711),(597,3481935),(598,3514703),(602,3449175),(604,4722884457303959363610),(606,4722929492202801938491),(607,3416411),(610,3514715),(612,190773858254910),(613,1058466323049701515),(614,4722861911267604774938),(617,38690090835187110823575608),(621,3416427),(623,3481963),(627,15436726383),(629,4722911478903535550514),(630,76473708761179823500034248),(631,114363102478471),(632,131953543487656),(639,4612194984014522073136),(641,576527280542244946),(643,3449191),(644,139104597409992),(645,8486488679886492393677),(648,8486466158589753508040),(649,284757342233196325944452268046),(651,4612194984016132833342),(654,230906032668734),(655,13208413754460270772294),(656,235304079179838),(657,284757342233196325944452268058),(669,1035945575864721494),(670,1053962173397459034),(671,128658297176175),(672,131957100494959),(673,131956832059503),(674,1135035762783256687),(676,1053968771004096598),(677,38690090848697359949873208),(683,132506722107561),(689,1139544861982793937),(690,8634058125027780444298),(691,3449209),(692,1139544862318485724),(693,227057741971518),(694,1697920285397155862),(695,1058466873409683663),(698,8634062630277010899082),(699,129205166981262),(702,131957100691567),(703,1094477525801844870),(707,14832074842),(708,1139543212648366288),(709,1121528813870096557),(710,9799065734),(712,3416379),(713,121510733422799),(714,16980353224),(719,14698111110),(720,131955691233486),(722,2810191),(723,8707921672962785788108),(724,209465555927102),(725,13892796566),(726,113810661916807),(728,120960977100942),(730,102814740201606),(731,12550627462),(732,129205167063206),(733,10335993995),(734,12550586507),(735,1171534),(736,129758144315579),(740,139104530301141),(741,16644964481),(744,9298244509316563935374),(745,9335151511563212128460),(746,133055537406035),(748,9150670557827942449320),(749,1135009922515615898),(750,132505715417264),(753,127007553347719),(754,3449203),(756,8634058125027579117706),(758,12359813984725219688522),(760,132505044328583),(761,14429642890),(763,1089974476467503274),(764,1918659564040838266886),(765,3416435),(766,287236849790274271574143680582),(767,213856219643910),(768,8486466158039661658246),(769,14362534027),(771,117658080100491),(772,114363102060679),(773,2039894),(774,1053944578527314058),(775,120960977617083),(777,69521130771167260804972683),(780,129207784136843),(781,1544798451580813394),(782,1058466322848465038),(783,129207784038539),(784,76473450479738995181469900),(785,1139543212648317098),(786,284758853980834210783664201807),(787,9529810983),(788,120960977551547),(790,129205167063182),(792,139102985822269),(793,2040035),(795,9335174027361318961352),(796,990912328639144083),(797,139104060407989),(798,15906218126),(799,12684992654),(801,1139543212648267957),(802,9335169527061367455956),(803,126455246938254),(804,1053944578527420558),(805,1414193508939948058),(807,13960339658),(809,1085481323139809415),(810,1062978719844114637),(811,1085497268072218825),(812,1044962122311188519),(814,13208918155969268826182),(815,132505916866767),(816,215426957192795951850089234442),(817,13893189833),(818,986402128183541899),(820,132506990485703),(821,132506990485680),(822,1085497268139172013),(823,1085496717980950733),(824,986404330495197326),(825,9335156015712461103312),(826,2031673),(827,27808651550416138681237526),(829,1052321879881005027065485606982),(831,1089973925570625682),(832,1950157049103319062),(834,9335169527061703000269),(835,599233709292125307270466224332),(836,626470808782878213465190285513),(838,1139539913106481325),(840,9187568540778157998282),(841,1139543212648366292),(843,130306826453197),(844,129758144512187),(845,9187564042676088807631),(847,10067492891),(849,846779544618852499),(850,1121523865061097589),(853,1040445877025063113),(858,120960977641619),(859,109411845440759197577207819),(860,73148092724462484783751307),(861,1396179110363332630),(862,38689574240771459292577806),(863,12618090910408166268998),(865,272373408220917990300324544582),(866,264950301641537240492568870991),(867,2974031),(868,4722861911817964568602),(871,76473745654662473696542925),(873,129205167079578),(874,129205167079563),(875,120410617757883),(876,102816485294234),(877,139104060350652),(878,129205234262170),(880,127006949064846),(881,126455246864518),(882,1058472365799858310),(883,139102986346675),(884,120960977551507),(885,113811265994887),(886,13960339654),(887,74962403921718345767469234),(888,8670987648019868237962),(889,139102986313901),(890,128108541116586),(891,1139543210836074669),(892,1139531116342476954),(894,1117025214578606253),(895,138551150141612),(896,98416425255046),(897,133053457580171),(898,13651113095329869389883),(899,1878064824006098994),(900,1396179110363332646),(901,120410684416142),(902,12322934004626561294350),(903,579425459774628592790428836040),(904,1049465171377447046),(907,129207784546474),(908,132506923581613),(909,6774919088359350094993516634128398),(910,102816418193576),(911,1196175),(912,126458199138375),(913,16308101191),(914,9335142475223274987690),(915,837764649587949706),(916,1139547061341700269),(917,139103993348269),(918,102815948292238),(919,136905372541104),(920,1139543212648366256),(922,12766142262702097752123),(925,14429667463),(926,118210855911559),(927,8929066403773197533330),(929,8670987648019868377226),(930,11409866887),(931,1053969871657287846),(932,1062963873080549455),(933,76171219011303095710089382),(934,1053962173465280650),(935,139104060244156),(937,1139547610761617589),(938,132505916866772),(939,1139544862318485692),(942,1058466322915647630),(943,120411020460232),(944,15235178663),(945,4612194984014454964272),(946,16643727447),(948,846779544618852486),(950,108203104102101054196080678),(951,1058466322848104590),(953,579425459663930110096941596806),(956,109411845440759198718222378),(957,1139543211641364653),(958,1035947225669820618),(959,113643749955257346237980728),(961,1139513522210095258),(963,15680227917992938979370),(964,986402681496125579),(965,1085496717511090311),(967,16174710961),(969,8634112174271025725582),(971,9335137998015349260457),(972,227057741971515),(973,9335137990317962666160),(974,120960776306895),(975,13872496542763753201720),(977,1139543212648169648),(978,111829881547431942942285874),(980,9150161581789541711894),(981,98967926169768),(982,128105185681579),(984,15705358447),(987,126458200178759),(988,103916332589228),(989,896341737088760128563953066026),(990,2039922),(992,102816283836555),(993,139102718132424),(995,990912328974688403),(996,8966171583096624423118),(997,126457730121862),(998,8633972545087975047306),(999,1035930728163008646),(1004,15705161839),(1005,1139543212648112304),(1006,139103053750487),(1009,1139543212648104124),(1010,11812552719),(1011,1932092624492609558),(1014,129205167005838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2457737,get4 s2457737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2457737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3a0bfc11908a5 0xc4c0068155060a 0xc8c27640ef81de 0xeec3de803b001a) (w 0x5560f4831301de 0x14bc1a686f701b1 0x10d431d831302aa 0x55618983b3001a)) (q (w 0x8e412881f90049 0x9600a84370562 0x183432486030b75 0x5bc06d8025009e) (w 0x12dc23284890956 0x19d404982a50976 0x9a41ff852f036e 0x1b9c21986ef033e))) (q (q (w 0x177409f80d907ce 0xe2c04d81b10a56 0x10ec2988155071a 0x14a4006803b057a) (w 0x3bc1dd87bd002a 0x10d409180d8804b 0x16243d18643069a 0x940f184ed0702)) (q (w 0x1ef4006803b0626 0x3ba012c0ef0776 0x1a0401a403b87fe 0x24c15486770976) (w 0x14ac296843b0cea 0xc7429781b70ce6 0x14c429581f50076 0x1f740f181e90a5a)))) (q (q (q (w 0x94178859505fa 0x3bc1dd87bd0a52 0xaf400a800d0626 0xee1fc85ca804b) (w 0xfec2e540ef804a 0x1edc3614155804a 0x14ac15e8015086e 0x7d401285cb0592)) (q (w 0x3c0378104837f 0xc241b381810232 0x6dc312832f0066 0x12ac2ac871b0632) (w 0x17ec25b84df08b2 0xa9c25984bf05ba 0x14ba007c1f504de 0x6fc00783a30c4a))) (q (q (w 0xaf400a843702aa 0x14ac077853504de 0x3e01285cb0592 0x144c291804f0d3d) (w 0x14d4007808b0026 0xb2429582bd01de 0x3e0fa80250b96 0xa92077c2250829)) (q (w 0xc1407741058c36 0x172c16580390362 0xb240998025001a 0x172c16581b1060a) (w 0x94007852d0072 0xe1c20a400f801a 0xb2c0d8800d060a 0x3c29880390b96))))) (q (q (q (q (w 0xaaa007c02501fa 0x51c0b840258b4a 0x23c25784890126 0xfec29580db0f6e) (w 0x2429282bb0046 0x2d405980c705ca 0x10ec21b80c9015e 0x14d40ee81e703de)) (q (w 0x54110826707f2 0x172c00782fd062a 0x9411a4023801a 0xfec02787b70126) (w 0x10dc1fe852b009a 0xfe40f785a1049a 0x172c0078315002a 0xbf401182eb04d2))) (q (q (w 0xec3484023801a 0xbf418a85a10046 0x172c0078015001a 0xe61fe85ca8047) (w 0x149405581470311 0x14c41b9809d01fe 0x8dc118830d009e 0x12ec25b845d0956)) (q (w 0x95c21b80930556 0x1edc29786330a66 0x14d4137801507f6 0x14ac2e5800f07f2) (w 0xee011852d0072 0x43c25f87350a49 0x3420e82ab0966 0x1b1429883730126)))) (q (q (q (w 0x14d4137803b05e2 0x18cc1fc852f0f6e 0x5401c852b07f6 0x95c011852d0b96) (w 0x126c16b40398a66 0x10dc0db826f0462 0x95c29685cb0c16 0x8c17881ef0a66)) (q (w 0x4c2e587bd0072 0xff430340138b96 0x8841068041008a 0x8c01c8013062a) (w 0x4e2e5800f002a 0xc2a011c2f500d1 0x514229403985e2 0xd841e180dd0232))) (q (q (w 0x141c18587bb042e 0x12a425f84db0bf6 0x10bc04783d5094e 0x54006841d086e) (w 0xb4400983a1001e 0x14c418c81f50776 0x99433d84c28077 0xec17885950616)) (q (w 0xc64009800d086e 0x54c0ce403b8a62 0x5b435d87bb0232 0x122426f821f018a) (w 0xc2c26384c308d6 0x124c128804b05ea 0xbc00085ff0932 0x25404b80090cea)))))) (q (q (q (q (q (w 0x6ec0da82bb0116 0x107421d84370366 0xeec1688269002a 0x34007827504da) (w 0x23a000c53103ea 0x138425684c50072 0x401d837506c2 0x14dc29881f50632)) (q (w 0x3c201852f086e 0xeec1fe81690c42 0x5400982d10502 0xe0434c4001801a) (w 0x4295402f801a 0x1c0c004400184de 0x17b201cc095012e 0x13c334823906ea))) (q (q (w 0x33c0d9873d03a2 0x14c418c80390576 0x100c140852f005e 0x10dc29580ab0a4a) (w 0xeec009800f002a 0x19cc3aa402f814a 0xe61f484130106 0x9bc00082d5005d)) (q (w 0x1d94154400184d2 0xc5c19484d5094a 0xf9c218815b006a 0xcf41a9872901b2) (w 0x14bc0db83b30126 0x165420086570a56 0x10dc2e480830eaa 0x1ef4006800f0a6a)))) (q (q (q (w 0x9aa01ac0130002 0xc2c02780ff014a 0x137c262823906ca 0x5b424284870956) (w 0xbc421486ef0286 0x21a01dc1f506ea 0xa8437780730dce 0x6dc01d875507ca)) (q (w 0xffc29786750126 0x14c4007843b086e 0xa8c00680130702 0x43de80350a6a) (w 0x429a80a704d2 0x1cc419885d88003 0x47c06986f30c46 0xe0432186db0346))) (q (q (w 0x1d5418a8221055e 0x14b417e82e70c1e 0xd60078015001a 0x13c1b186c7046d) (w 0xc640ca80cf01fe 0x151c056807300e2 0x68c043854f0a9a 0xdd41c68163055e)) (q (w 0xa8421784330ad2 0x93413180830622 0xfec3de8015086e 0x401a803907fa) (w 0x34007801304d2 0xec2c383148077 0x4006800f083a 0x1c023873e8003))))) (q (q (q (q (w 0x11609f80d88077 0x1361a783ab0f85 0x8d40dd80330bfd 0x13ec18a824d061a) (w 0xb5c037806305e2 0x12b426283c705ba 0xd8426e84e10bca 0x7d420384370632)) (q (w 0xfec1ba841d0a5e 0x3400780010f7a 0x4c1c085310a5a 0xec1074063801a) (w 0x57c0d180b50c52 0x1ad413b812d0836 0xbf40dc875507d2 0xe341c0804d00c6))) (q (q (w 0xeec006800f002a 0x115201dc0130f7a 0xe4009404d83ea 0x36201cc00d001e) (w 0x10c41da866d01ea 0x3401c841b02c2 0xe601d8013001e 0xe4209834f0a11)) (q (w 0xe600680130076 0x3640cf81470a49 0x10c41d986f706a6 0xc641b083c706ea) (w 0x137c0068013086e 0xb5c26085e50986 0x196201dc00103ea 0x24c155816f0366)))) (q (q (q (w 0x14ac031c43b0cea 0xec297834b0806 0x131c2608489096a 0x14c419081f505ae) (w 0xbc42ca83110d12 0x340098001002a 0xee01c852d0776 0x18e24184b500c5)) (q (w 0xd9411a80ff0fc9 0x10dc03184dd0952 0x14aa034c0390002 0x7d403480718806) (w 0x6d4019802280e7 0xb7416b806f0376 0x13141e38231046a 0x137427085e5095a))) (q (q (w 0x1cc297831906c2 0x14c4190837503ea 0x9341d583af051e 0xc543aa8569085e) (w 0x4c00084370076 0x14b41dd800d001e 0x125c01782dc8047 0x12ac2628299049a)) (q (w 0x13d427b8645062a 0x1341e0837505e2 0x14c40fa83190112 0x54191831f0c42) (w 0xeec0b48001001e 0xe4296800d0026 0x1f2017c02307aa 0x14940d080d9069a))))))) (q (q (q (q (q (q (w 0xce00680130156 0x100c1a680630a55 0x149400681a101b2 0xcc16e80a10982) (w 0xf54000874f032e 0xeec190802f0a5e 0x994296853103ea 0xe4009808307de)) (q (w 0x1a2019c00d0046 0xcc1ba83ab075e 0xeec190802f0a5e 0x934296853103ea) (w 0xbc29780710026 0x10a432b85948067 0x8342e0403b862a 0x5b429281430daa))) (q (q (w 0x100c29580930d76 0xc5c1e084f90912 0xec01983810c42 0x10ec017852f0cea) (w 0x5a40078001002a 0x3400980390776 0xd1a011c02307aa 0x13d40d4845909ae)) (q (w 0xf0420581d903e6 0x10dc2fe81050112 0x189a017c319036e 0x8dc1978363009e) (w 0x10dc255845909be 0x102429b4033836e 0xbc01984b7054a 0x41d081b70632)))) (q (q (q (w 0x1492017c0130072 0xbb431480a50c96 0x1a403181ef091e 0xeac1d7802f0a5e) (w 0x65c298832106ea 0x4b42b4842f0a56 0x934147829904ee 0xbf401a83150eaa)) (q (w 0x41dd802305a2 0x3400780130072 0x92017c1cb0047 0x14ac24b8093036e) (w 0x9343e484010a5a 0x400a83150eaa 0x8c29a800f0026 0x9601785310a5e))) (q (q (w 0x7d429581b70239 0xbc417e852d0802 0x340008531004a 0xbc29780230a6a) (w 0x13542528090804b 0xc5c29581b70652 0xc1419e86210802 0x17243aa869305fa)) (q (w 0xbc29780250702 0x5421b80230a6a 0x3400780130002 0xbfc219400181fa) (w 0x3e05d85aa801b 0x4ac1248711003e 0x84431180d90ea6 0x10c430982230dee))))) (q (q (q (q (w 0x104c1d68511085e 0x52c319834f06a2 0xc371401387fa 0x2dc03082470422) (w 0x4c2c483b30716 0x4e1fd83fd0296 0x3642d8842901e1 0x6c41f480f0802b)) (q (w 0x54004865301b2 0xff42858247040a 0x5600983fb00c2 0x8e0d882ff0d69) (w 0x106c0ac81150f95 0x240578023069e 0xfec1fe80130a16 0x8e00a83eb0702))) (q (q (w 0xa82012c0570f11 0x9240b1801f0ce2 0x1740d882ff001a 0xfac01185f109de) (w 0x941fe850b002a 0x18da006c3fb0026 0xe34006401584be 0xff4009850b002a)) (q (w 0x169a006c26107f6 0x128a009c36d0442 0x179428e4015827a 0x3429440238786) (w 0x7ec2388106801b 0xbe25282aa804b 0x122a019c5a90841 0x80c17740358e0e)))) (q (q (q (w 0xee06684808073 0x73a026c34d0771 0x137c240401b8036 0xddc223803280af) (w 0x4a4093803c8067 0x17603f814e807b 0xc5421983e90085 0x1a606a84f080c7)) (q (w 0x4d41dc823f0675 0xcec0ee801a80df 0xd34071804d026a 0xe740fa803a8037) (w 0x560d080148077 0x1652026c5d50059 0x6ac01540718cd2 0x1241b485108057))) (q (q (w 0x1ce1408633063a 0x43438183ff0c8d 0x18437086e280fb 0x21c02387cc810f) (w 0x21e0308249048e 0xe7c0db87e70a41 0x15e02b83668113 0xf240c8802905d5)) (q (w 0xaca014c3f90796 0x1762047c129085a 0x1332048c0d3071a 0x116c35d4097828e) (w 0xb0c04982a9013b 0x216042800c8143 0x11ea03ac0750d45 0xc6401140a78226)))))) (q (q (q (q (q (w 0x2be04982a88047 0x96c121833500e5 0x6ac0d7847903fe 0x2de1d7814080e7) (w 0x2ee12582210491 0x14ac29a87a50a59 0x14d2064c5310a5e 0x4298852f0046)) (q (w 0x33606b87248047 0x26e17e809b0ea9 0x3be15d81c7055d 0x1a1203ac075019d) (w 0x79401540f18602 0x28e22280a28057 0x28201ec03d0d31 0x4fc00d40a182fa))) (q (q (w 0x8e00580228037 0x1de207ac0010f51 0x11242a540fd873a 0xce1ca8032820b) (w 0x8a083c0b90d71 0x2c07a40238f62 0x19e087806681eb 0x362014c02907a5)) (q (w 0x44e0d0810d833e 0x26a05cc0b90f81 0x7bc040409b84ee 0x1d0c30f87ec8103) (w 0xedc3d683b2822b 0x188438b83830026 0x91c30486708027 0x164c307411d80c2)))) (q (q (q (w 0xe42d686090c1a 0x19d2093c0610b56 0x5c40b781470f7a 0xc4c077852b0126) (w 0x92406d80c70a4a 0x8411d82e30176 0x3943d8851d0906 0x49c05a80610c1a)) (q (w 0x15ba077c00b0002 0x184077875d0b26 0x176c33480e681df 0x164c37682fd048a) (w 0x1d431c8109011e 0x18409b860d026a 0x16ac00480770072 0xa2a047c0ef0b3e))) (q (q (w 0x164c2ed86ed01aa 0x2403b863905fa 0x23c077859f0b56 0xbac2c9808680ef) (w 0x3bc03b859f0072 0x174c27f85388073 0x10c13082990a66 0x187409c82df0a62)) (q (w 0x7c00b823b0176 0x474126800b0b56 0xe4030870b0012 0x68c0968120802f) (w 0x9f414c80d5063e 0x1e2c02182590282 0x8409a860d0e4e 0xb9408e824b0392))))) (q (q (q (q (w 0x2d42cf80b30072 0x199400b403980c2 0x14ba00bc0610072 0x125201cc533072e) (w 0xa9203bc577015a 0x1a6c3af40878366 0x1afc04f82aa811f 0x16243d8409f84de)) (q (w 0x2ee130859503c2 0x2ec105821d0399 0x35615182fd0072 0x6f40f085890a91) (w 0xc7a073c2610b2a 0x82c29d86210802 0xbf418280d501ce 0x198c2ca40d58072))) (q (q (w 0x2ec06ac0d50a86 0x14fc1c080708177 0x1bb2038c0d50176 0x2ee03884e704c2) (w 0x150c2ca825d0dd9 0x14da038c0710176 0x1404299852f0efe 0x14da05dc0010ad6)) (q (w 0x4299852f0752 0x1204255823881ab 0x3be0fa823481cf 0x1322020c04101ed) (w 0x136000804d0fb2 0x164432586310e09 0x4fc3cb411d8bf6 0x120426f83608243)))) (q (q (q (w 0x4296853103ea 0x3b4074832a824f 0x3b6030879281d3 0xc6402b41298a52) (w 0x14a4273853103ea 0x2c00085ab0e86 0x5fa02bc2d10a5e 0xd8406e821b04ae)) (q (w 0xf6c1eb84db0a0e 0x14740fa83190d7a 0x139c29880230916 0x42d587430252) (w 0x14bc16883bb0016 0x50c027805701fe 0x1c02b80ff032a 0x100c14085370e3e))) (q (q (w 0x18a202bc0cf07fa 0x1c8407341298b0e 0x1b4a073c00b0002 0x7d4073412d8afe) (w 0x8bc273852d0a62 0xe0432a862081cf 0xc02c87ce8267 0x1b4c37f86dc8297)) (q (w 0x43c01e839282a7 0x55608f8332807b 0x1ba0afc0e50e89 0x1be1a680e3027e) (w 0x1c620b0c17d02dd 0x12c0124163866e 0x61c16d81170062 0x11a42c884bf018a)))))))) (q (q (q (q (q (q (q (w 0xc616180ae804b 0x1f8a025c79b0ad1 0x11c2f440af8fb6 0x11c2b240c58496) (w 0x4c2023c1d30c02 0xeb419d411782c6 0x42c09e811682c7 0x45e1d686f48217)) (q (w 0x14d2019c3d70065 0x413d41698802 0x5fe000848a82fb 0xaac13782c30aa5) (w 0xbf417541818552 0x67613082468313 0x83a08ec2f10239 0xcc2994107820e))) (q (q (w 0x1482019c5390a62 0xeec19041a18002 0x6ae1e685348353 0x10320a7c3bb029d) (w 0x9e429a41b78002 0x6ee1dd828c8373 0xe920dec3d10a69 0x421241bf8002)) (q (w 0x73600084208383 0xc7a0e7c3bb0809 0x423f41d18776 0x75e00084ea83ab) (w 0x19120ecc5c90a69 0x42b541db8776 0x77e000844283bb 0x12020f2c0010a39)))) (q (q (q (w 0x428141e78002 0x7b6000842283d7 0x1a1a0f8c0010979 0xeec10041fb8776) (w 0x7fe000879883fb 0x1af2100c3bb0e05 0x424e42058002 0x8263918534840f)) (q (w 0x592105c3bb07e1 0xeec17041658776 0x85600084568427 0x1b2210cc00106bd) (w 0x425c421b8002 0x87e00084d2843b 0x142078c3bb01e1 0xeec10740518002))) (q (q (w 0x88e1dd85f6841f 0x25a113c6ef0a69 0x404440978002 0xee000803a8113) (w 0x8a064c3bb0191 0xeec33f40238776 0x600080348453 0x332014c0290a69)) (q (w 0xeec02640358776 0x3360968534809b 0x41a02ec3bb00b9 0x71c3a641078776) (w 0xc6407e412d8006 0x3f6297852d0a52 0x79c26f81c78a62 0x15dc07f812d0a7e))))) (q (q (q (q (w 0x2c201805b026e 0x8ae39d80b502d2 0x85c09381190685 0x1db407e826d0616) (w 0x14dc01685290632 0x514297852d0a62 0xff4052867502d6 0x131411580db0806)) (q (w 0x79c26f84590342 0x5a400581e50906 0xb639d80b5025a 0x1a64376863d016d) (w 0xb205bc62d0e86 0x38405b812d0a7e 0x100c140822b0042 0x16c39d80b50006))) (q (q (w 0xb605885b50043 0x702010c0210011 0x74434c858706ea 0x14b43e3840305e2) (w 0x2c0ee850f00ae 0x8403d8197012a 0x188c37f40b7805a 0x100c0e885430e32)) (q (w 0x65403d85ab016e 0x14c40108095005a 0x2dc0878530816f 0x15c29640b782d2) (w 0x16ac0b4857500af 0xd740168021012a 0xa0c02b40b7816e 0x8404a8169016e)))) (q (q (q (w 0x15403e4021805a 0x8601680210b7a 0xbdc0cd8219030d 0x154372402d8156) (w 0xc643c340038006 0x51c011405583ce 0xe3409e866a80fb 0x72c394409585fe)) (q (w 0x106400640b78f7a 0x38629f83b5045e 0x8741e280a5034d 0x1bdc1108525028e) (w 0x2c0f285e507aa 0x188c070834f0c6e 0x162c091811f03a2 0x1dec1c68435032e))) (q (q (w 0xed404a81f7016e 0xe3404a84350246 0xed207ec729012b 0x48c1c6811f82aa) (w 0x2dc04a820b01fa 0x34c0848124812b 0x5600a852481a7 0x3841db85630019)) (q (w 0xe7c09e86fd0e32 0x360e8852f071a 0x188c21883d500f9 0x25c10e80ff032e) (w 0x2541c6852d0156 0x36006801503a2 0x47a00ac0ab0a59 0x341fd820b0246)))))) (q (q (q (q (q (w 0x18e2006c0b7071a 0xa4c3304095885a 0x2a411c8253049e 0x1340fa80ef02fa) (w 0xf1c18b86f10a62 0x15c295826f0002 0x13c0ca81430e02 0x2b40358007000a)) (q (w 0x684256822f0e3e 0xe6400581e50bca 0x3cc06c40018a5a 0x1e1eb81ea800b) (w 0x1d202bc0b10401 0x1ae056807b025e 0x2a602b8009021a 0x2a205bc6d901b1))) (q (q (w 0x1a62054c0e301ca 0x14ca070c115012a 0x1b5c000c5290002 0x1040d781da81cb) (w 0x3941b48189041a 0x1fc089813f01c2 0x15c056807b0da6 0x57c0048061021e)) (q (w 0x15c2dc810f0aee 0x1502020c0a907f6 0x1e3c00040e1808a 0x4ac1de80ad0db2) (w 0x1d22000c06100ae 0xec1028375049a 0xee29685290a62 0x67c0c881490011)))) (q (q (q (w 0x4c407f803a81cb 0x2c030804f0002 0x8d40f781288003 0x79c255853304ae) (w 0xee168800b0a82 0x16fc01d801b01b1 0x15d4083807f0f06 0x16c03085b70002)) (q (w 0x6a402b841d009e 0x8541df80868003 0x19d407a87470586 0x22c2b384b5000a) (w 0x62c07080cf03ca 0x10400583fb033e 0x160548135026e 0x58a01dc0450425))) (q (q (w 0x5740728431003e 0x1160d480cf0322 0x21e05280b50099 0x132022c00b008a) (w 0x5740c883f7014a 0x1401d8045071e 0x409a800b00ae 0x14ac05483fb0082)) (q (w 0x622002c3fb0a6e 0xd6a01dc0cf00f2 0x72419d83b101f2 0x2b401d40458bc6) (w 0x1c7403785328077 0x12940d08531072a 0xec3a681b30302 0x1d4067819f0116))))) (q (q (q (q (w 0x14022844f015a 0x6a40008137026a 0xfec00580a90082 0x1a000c52b00ae) (w 0x14b429c800584de 0x1e295832d002e 0x14dc00d854103ad 0x50c0d4852b0016)) (q (w 0x6442c6814901b2 0x4c408783fb0b6e 0x6e02d8001000e 0x4ac02d85b70325) (w 0x1b640d2401b8036 0x6c02d80010b6e 0xcf433a81b68077 0x7941eb874b0ace))) (q (q (w 0x65c3ec85390066 0x4ac1fd85370016 0x1c00d803b021e 0x16dc05b401b8002) (w 0x6c09780e300b6 0x1b4c385820e8037 0x14b405a80b90c1e 0x14dc24682f105ee)) (q (w 0x57c2da403b8a72 0x1f6408786d502a6 0x1160af80088083 0x65c0ad80410075) (w 0xee0d280070016 0x15dc053806b0089 0x31c0c84041821e 0x2c33a81d50286)))) (q (q (q (w 0x1ae04380ce80af 0x14ac035808b00ad 0x1043ec80410016 0x400d80070076) (w 0x14e2003c3fb0003 0xddc02a401b8336 0xbe01781a08077 0x176a00dc01b0a49)) (q (w 0x11dc034842f029e 0x1dbc00e86eb0c1a 0x98406380990c06 0x18402182970532) (w 0x10603c82b70376 0xe40ee84e901a9 0x1bac09c81cb0f7a 0x1040dc8099003a))) (q (q (w 0x98412680790016 0x1e404c401d8086 0x7415a86ec8083 0x10c30480408087) (w 0x24c0b0401d803a 0x10e0b4852a8083 0xbaa02bc6690091 0x1d52034c2fd037a)) (q (w 0x1ae0d682fd03c6 0x53a026c04d0a55 0x1cb405b406f8dce 0x190a03ac10f0fda) (w 0x2c0d040798266 0x26600581de810f 0x5b2009c0790025 0x2c0b740798016))))))) (q (q (q (q (q (q (w 0x2a60058170814f 0x77205bc00b03ad 0x2c0f240b98016 0x356005817e818f) (w 0x145a070c00b03cd 0x2c10340e38016 0x3be005848c81cb 0x412079c00b0ec5)) (q (w 0x2c10f40f98016 0x146005805081fb 0x2ea044c00b0111 0x2c09340bb8016) (w 0xce0058032820b 0xba01dc00b0075 0x2c02a402f8016 0x106005804080ab))) (q (q (w 0x152005c00b0099 0xe5c01d404d8736 0x15639580668077 0x2033c07700e9) (w 0x16433240018042 0x3fc10d40598166 0x2ce1f9813080ef 0x1ada083c2fd0c85)) (q (w 0xdc0c2410d83f2 0xc941e140378306 0x45606d80a88227 0x197208fc01b0439) (w 0x2742504125862e 0x34e09e80d2813b 0x6c402582990df1 0x12e07880af0fb6)))) (q (q (q (w 0x11d412285930d55 0xdf41b140af8406 0x2440d141278202 0x1ac08387e30182) (w 0x16240f0804880d7 0x4942c440498702 0xd640ce40918026 0x1d52060c2610ba2)) (q (w 0x13b2083c07103b2 0x41c041869303d2 0x89a083c38103b2 0x10ba092c26907aa) (w 0xf5413485d30d2e 0x102094c3c3078e 0xc9c07e40418912 0x1c2408981b681fb))) (q (q (w 0x142089c14707ae 0x4ac0674051823a 0x17cc04b80a50096 0x3fc001852509ce) (w 0x74400981cf0c46 0x98402486ec8097 0x1c2431380968093 0x54161852b02d2)) (q (w 0xdc2067c01700c2 0x3dc0cb80ab00ee 0x10bc218858705fa 0x14a412b81bf06ea) (w 0x3e43cf83d5019e 0x2e428084e9083a 0x19d419f80990912 0x1494001852f0a66))))) (q (q (q (q (w 0x764041809080ef 0x124294804b0412 0x1dc1c0852f00d6 0x12a035c0c70a0e) (w 0x1ac01c81070092 0x5417b80248093 0xd7411780170a5a 0x12e3db8030804b)) (q (w 0x5a410480310a55 0x11b2035c087094a 0x7340bd81770232 0xf5c08980370306) (w 0x94294806b028e 0x149429785390036 0x143c28080d506ba 0x26422e84890172))) (q (q (w 0x9602480c70bca 0x7bc0f8837500ad 0x1840ce86ed0a5a 0x14e42738261002e) (w 0x12401280390a4a 0x1261fe80258a6e 0x5c00a80510a59 0xff429580d50a4a)) (q (w 0x24c35d4051804a 0xc5404082e680af 0x14b42c382bd04d2 0x24c04f8089005e) (w 0xff429587b700ae 0x1074292852f0a52 0x129425680990912 0x1460288025010e)))) (q (q (q (w 0x1ee40d183570835 0x18c3ce825d07d2 0x150c22f81c3062a 0x1cac012805100e2) (w 0x14601287bd03a2 0x60a02bc1ed0a59 0x36c05980ff0036 0x14940a380930152)) (q (w 0x11741fe852b0912 0x1440e880390132 0xd042394039804a 0x9401c87bc80a3) (w 0x73408b86a48073 0x23c05e872e80c7 0x1824007406b84c2 0x3c1fe81d2801f))) (q (q (w 0x74403586ed060e 0x70c32f808504c2 0xe4012822f00e6 0x1d5a007c0250f7a) (w 0x4fc3d5819707d6 0x18dc07f87db0306 0x1ae33783810c46 0x11b41b7811900c5)) (q (w 0xd7401b818301fe 0x4e0358012806f 0x5cc0bc8175006d 0x70c049801b0d76) (w 0x122405c850f03fa 0x4c29c80490a56 0x51c273809908ba 0xe400781d10a4a)))))) (q (q (q (q (q (w 0x4c29c8057004a 0x21c287845d098a 0x139c0a380b90132 0x3c01c80250a4a) (w 0x3e01287bd03a2 0x2dc29540138806 0x9629b81470037 0x2bc161809d0a59)) (q (w 0xe6433a85290126 0x14ac29b8533004a 0x4e009800f0a4a 0xb0c321809d0b0d) (w 0x3420e809301b2 0x484201852b0cea 0x24c2b680a2804b 0x14e4201852b0cea))) (q (q (w 0x14940078025006f 0x3a009c5370026 0x3a009c0130396 0x11a007c01307f6) (w 0x2942d5801f0572 0x3b407f80c5012e 0x3c2be8061002e 0x96052811e8027)) (q (w 0x16ac306808b0229 0xe6007806100b2 0x179417e81c50251 0x51c007857d018e) (w 0x9401c40478a4a 0x3c2be80990912 0x960238525028e 0x7cc071813b00a1)))) (q (q (q (w 0xf7c1ee825701e6 0x71403e8127083e 0x14e429985290a62 0x15f406a84db0a5e) (w 0x3c2928047004a 0x4e0098524804b 0x3741ed81b508e5 0xa441fe85370a3e)) (q (w 0x3241e3837b06f2 0x14c40e2807d020a 0x141c29785330a52 0x15f406385e5028e) (w 0x4c2928025001e 0x3ac06f85f88027 0xf7c072832904e6 0x1edc093810d078e))) (q (q (w 0x14a429881c500fa 0x136c283852f0a72 0x31c2f2814701aa 0x14dc201801a804b) (w 0xe5429281470026 0xfec00785330a62 0x6e3de80138026 0x19d407c82c30085)) (q (w 0x14cc29b81cb0a5e 0x14b2009c01b0026 0xb600b801b805a 0xfc06d86750e11) (w 0x1224292800f0272 0x18432485aa8073 0x3c404d82ae8087 0x9c032404785fa))))) (q (q (q (q (w 0x4dc2ff804f08a2 0x66405f80ff0206 0x5410e80970616 0x3640a880470a5a) (w 0xfc021813f0a52 0x4404680db0a56 0x3d438480b70116 0x11842448039098a)) (q (w 0x340ff8099010e 0x19d40a385370a62 0x4600780130a4a 0x1bb429581b30141) (w 0x1ec43ec840304c2 0x1494009800f0022 0x3f401840118a6e 0x19d404980a70586))) (q (q (w 0x2640438489094a 0x72c295852f0f62 0x14dc007801102d2 0x17fc27d83e08023) (w 0x14a406c810d02a2 0x1b401f8043027e 0x1aec06d80df0116 0x101c006841d0e12)) (q (w 0x35426d80990912 0x51c1e3800f0a62 0x4400980c70bca 0x1494007852f038a) (w 0x13408d8182801b 0x3a427e80d10202 0x14bc0e2815707c2 0x26422e85310046)))) (q (q (q (w 0x3406385e50a0e 0x442038525028e 0x3c3d8800f083a 0x441fd80110f7a) (w 0x14dc15f8022801b 0x5600787b08023 0xb41fe80250a55 0x14c429c81470022)) (q (w 0x117405c850f0a4a 0x3404384c50132 0x14da008c015001e 0xb0c04440158f7a) (w 0x5a4294852b0126 0x6c2978011002e 0x143c04c845d0a62 0x21c26285390172))) (q (q (w 0x4400a800f001a 0x18406040158a4a 0x5429f800d0026 0x3e00887bd001e) (w 0x14940e580370a6d 0x3c1fd800d001e 0x8a4171806e801b 0x1fc04a400f801a)) (q (w 0x3e006800f00f6 0x654100805d0ae9 0x32008c00d0db2 0x2d40064013821e) (w 0x6e058800c802b 0x32011c18d0019 0x63c0064025815a 0xb60c9800c804f))))))))) (q (q (q (q (q (q (w 0x32018c1910019 0x4240064037832a 0xfe0c5800c8073 0x32021c68d0019) (w 0x1d0c00640478402 0x1362bb800c8093 0x32028c72d0019 0x1da4006405782b2)) (q (w 0x176265800c80b3 0x32031c7830019 0x88c00640658b7a 0x1b636e800c80d7) (w 0x32037c6d30019 0x15400640718c1e 0x1ce3f6800c80ab 0x3203bc62d0019))) (q (q (w 0xa4006407b8452 0xd601a800c8053 0x32033c0670019 0x52c006407d819a) (w 0xf601e800c8103 0x32041c1530019 0x34c00640858db2 0x86010800c8113)) (q (w 0x32000c0010019 0x1d40064007800e 0x21402880fa801b 0x1bd411e855680eb) (w 0x1e3c06c80fb05de 0x44042803700fe 0x7ea01bc08900f6 0x1e6c1da86e9044a)))) (q (q (q (w 0x18c06c813f06a2 0xc601887bd07fa 0x17e02f814d0dd5 0x122031c6190091) (w 0x1260e88063008e 0x3203dc021039d 0x216001807d00b6 0x1c3c10882250869)) (q (w 0x1842b280210c9e 0x22c23b874e8117 0x1843b9805f0aca 0x7c3b9405f8042) (w 0x2042d5800d0e9a 0x21200fc02100c2 0x14a2024c01f0092 0x6ac088408b81ce))) (q (q (w 0x48c041405d80ba 0x17403e80190262 0x34037806d00d2 0xec2a7400d8026) (w 0x662a8854d0aaa 0xae387802b04e1 0xac32f80cb0ef9 0x1edc017402b84c2)) (q (w 0x1e40a1802904d2 0x26424486750126 0x5c29f80210a56 0x5403d800d063a) (w 0xf43b08026801b 0x9840a080430c7e 0x1cc03b86ed00a6 0x1840098067009a))))) (q (q (q (q (w 0x2ec092802e802f 0x17c060857d0126 0x3b40d98023007e 0x7c33a80170e9a) (w 0x8429580610102 0x14da006c00d00f6 0x36c27380990082 0x94004805b009a)) (q (w 0x842958003010a 0x14da004c00d00f6 0x14ac04384a50096 0x34004853f0042) (w 0x1b400786fe8013 0x1ef4024805500de 0x24319837302ce 0x5c031400d8026))) (q (q (w 0xc319800d002a 0x15c0b240038012 0x18240f08059034a 0x6242c982450dda) (w 0x1ef400e805100e2 0x24030801f0b56 0x14bc3868528801b 0x83c3858533009e)) (q (w 0x21c25680470aea 0x3e010852b0a7e 0x4e010860300c9 0x34004800f0f79) (w 0x4ac061400f8006 0x1fc385827f0062 0x2243de8037041e 0x4c2ba80090042)))) (q (q (q (w 0x3e007800d0006 0x137c03a80ff038d 0x22a009c53f01c2 0x340108013009e) (w 0x2400187bd001e 0x9bc049802e801b 0x17c015857d0032 0x1ef40d980ff007e)) (q (w 0x84295874d01da 0x2400180150036 0x294005400f801a 0xc0068015001e) (w 0x1ef400440038042 0xbdc07740038006 0x4c2004c5390a5a 0x14da005c123066e))) (q (q (w 0x3601681970066 0x72a007c3fb0005 0xc01c80018002 0x18431f802c8027) (w 0xf4005806a802b 0x4c0108007006a 0x1c01a800d0006 0x72c00180130042)) (q (w 0x35c000400b8006 0x112005c0030016 0x9400d80030072 0xc0058001001b) (w 0x1a000c00307f6 0x22005c0210216 0x2601a802d032e 0x242a280050a79)))))) (q (w 0xd4295800b0022 0x1c01c8537002a 0x1c006800f0042 0x72c00080210006) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h23 h32 h59 h61 h79 h80 h91 h95 h97 h111 h112 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u27 := (R (R (R Z4035 u32 32) u91 91) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2457737 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1886,(R u127 (R u123 Z3056 123) 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z455,Z2102,Z3574,Z455⟩,⟨Z1032,Z2363,Z3858,Z1032⟩,⟨Z1464,Z2781,Z1464,Z1464⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1932 98),(R Z3199 u61 61),(R u65 Z130 65)⟩,⟨(R (R u12 Z588 12) u16 16),Z2166,Z3670,(R (R u12 Z588 12) u16 16)⟩,⟨(R u82 Z1109 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3885,(R u82 Z1109 82)⟩,⟨Z1535,Z2859,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z233 65),Z1997,(R u63 Z3246 63),(R u65 Z233 65)⟩,⟨(R (R u14 Z692 14) u16 16),(R u12 Z2232 12),Z3737,(R (R u14 Z692 14) u16 16)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2653,Z4109,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1779,(R (R Z2933 u59 59) u61 61),Z1779,Z1779⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R u112 Z2045 112),Z3392,(R u87 (R u79 Z346 79) 87)⟩,⟨(R u87 Z949 87),Z2309,Z3808,(R u87 Z949 87)⟩,⟨(R u82 Z1329 82),(R Z2721 u61 61),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1828 98),(R Z2991 u50 50),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1898,Z3083,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z2114 u97 97),Z3579,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u87 Z1051 87),(R u63 Z2394 63),Z3863,(R u87 Z1051 87)⟩,⟨(R Z1473 u61 61),Z2788,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u98 Z1943 98),Z3220,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u14 Z627 14),(R Z2195 u59 59),Z3683,(R u14 Z627 14)⟩,⟨(R u82 Z1120 82),(R Z2615 u59 59),(R (R Z4067 u32 32) u96 96),(R u82 Z1120 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2884,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R (R Z2009 u111 111) u119 119),(R u63 Z3269 63),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u112 Z2255 112),Z3756,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1267,Z2678,Z4118,Z1267⟩,⟨Z1791,(R u123 Z2941 123),Z1791,Z1791⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z2064,Z3452,(R (R u8 Z379 8) u16 16)⟩,⟨(R u18 Z972 18),(R Z2324 u111 111),Z3826,(R u18 Z972 18)⟩,⟨(R u27 Z1352 27),Z2732,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u98 Z1839 98),Z3003,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1903 u97 97),(R Z3096 u59 59),(R u1 Z102 1)⟩,⟨(R u12 Z521 12),(R u34 Z2125 34),Z3596,(R u12 Z521 12)⟩,⟨(R u87 Z1065 87),(R u112 (R u80 Z2476 80) 112),Z3874,(R u87 Z1065 87)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2804 u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z200 1),Z1979,(R (R Z3225 u125 125) u128 128),(R u1 Z200 1)⟩,⟨(R u79 Z658 79),(R u123 Z2206 123),Z3716,(R u79 Z658 79)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u123 Z2622 123),(R (R Z4074 u32 32) u96 96),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2904,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u8 Z304 8),(R u8 Z2015 8),Z3327,(R u8 Z304 8)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2276,Z3787,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1288,Z2691,Z4129,Z1288⟩,⟨(R Z1795 u97 97),(R u123 Z2954 123),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u65 Z434 65),Z2077,Z3493,(R u65 Z434 65)⟩,⟨(R u82 Z998 82),Z2329,Z3835,(R u82 Z998 82)⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z2750 u119 119) u125 125),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z1854,(R Z3013 u114 114),Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1916 34),Z3111,(R u65 Z126 65)⟩,⟨(R (R Z562 u76 76) u91 91),(R u98 Z2151 98),Z3632,(R (R Z562 u76 76) u91 91)⟩,⟨(R u18 Z1083 18),Z2499,Z3881,(R u18 Z1083 18)⟩,⟨(R u14 Z1508 14),(R u63 Z2814 63),(R u14 Z1508 14),(R u14 Z1508 14)⟩⟩,⟨⟨(R u65 Z225 65),Z1984,(R u63 Z3235 63),(R u65 Z225 65)⟩,⟨Z664,(R u123 Z2216 123),Z3722,Z664⟩,⟨Z1182,(R u123 Z2640 123),(R (R Z4078 u32 32) u96 96),Z1182⟩,⟨Z1764,(R (R Z2910 u119 119) u128 128),Z1764,Z1764⟩⟩,⟨⟨(R u87 Z342 87),(R u112 Z2039 112),Z3335,(R u87 Z342 87)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2299 u61 61),Z3801,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1316 82),(R Z2697 u114 114),Z4154,(R u82 Z1316 82)⟩,⟨(R u34 Z1813 34),Z2968,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2093,Z3521,(R u65 Z447 65)⟩,⟨(R u82 Z1009 82),(R u112 Z2356 112),Z3841,(R u82 Z1009 82)⟩,⟨(R u27 (R u12 Z1402 12) 27),Z2756,(R u27 (R u12 Z1402 12) 27),(R u27 (R u12 Z1402 12) 27)⟩,⟨Z1868,(R u127 (R u123 Z3045 123) 127),Z1868,Z1868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1892,(R u127 (R u123 Z3061 123) 127),(R u65 Z24 65)⟩,⟨(R u14 (R u12 Z460 12) 14),Z2103,Z3575,(R u14 (R u12 Z460 12) 14)⟩,⟨Z1043,(R u112 Z2367 112),Z3859,Z1043⟩,⟨(R Z1469 u61 61),Z2782,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z139,(R u98 Z1936 98),(R Z3200 u61 61),Z139⟩,⟨(R (R u12 Z590 12) u16 16),Z2170,Z3675,(R (R u12 Z590 12) u16 16)⟩,⟨(R u82 Z1113 82),Z2594,Z3886,(R u82 Z1113 82)⟩,⟨(R (R Z1547 u78 78) u96 96),Z2873,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2005 u111 111) u119 119),(R u63 (R (R Z3247 u59 59) u61 61) 63),(R u65 Z237 65)⟩,⟨(R (R u14 Z693 14) u16 16),(R u12 Z2233 12),Z3738,(R (R u14 Z693 14) u16 16)⟩,⟨Z1235,Z2655,Z4110,Z1235⟩,⟨Z1781,(R (R Z2934 u59 59) u61 61),Z1781,Z1781⟩⟩,⟨⟨(R u8 Z357 8),(R u112 Z2051 112),Z3399,(R u8 Z357 8)⟩,⟨(R u87 Z950 87),Z2311,Z3810,(R u87 Z950 87)⟩,⟨(R u82 Z1331 82),(R Z2722 u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1836 98),Z2992,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨Z88,(R Z1899 u97 97),Z3088,Z88⟩,⟨Z512,(R Z2115 u97 97),Z3589,Z512⟩,⟨(R u87 Z1053 87),(R u63 Z2396 63),Z3866,(R u87 Z1053 87)⟩,⟨Z1481,Z2793,Z1481,Z1481⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 Z1948 98),Z3222,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u14 Z628 14),(R Z2196 u59 59),Z3684,(R u14 Z628 14)⟩,⟨(R u87 Z1158 87),(R Z2616 u59 59),(R (R Z4068 u32 32) u96 96),(R u87 Z1158 87)⟩,⟨(R u98 Z1735 98),Z2897,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R (R Z2010 u111 111) u119 119),Z3317,(R u14 (R u8 Z262 8) 14)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u112 Z2261 112),Z3763,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1268,Z2679,Z4119,Z1268⟩,⟨Z1792,(R u123 Z2942 123),Z1792,Z1792⟩⟩,⟨⟨Z406,Z2065,Z3458,Z406⟩,⟨(R u18 Z974 18),(R (R Z2325 u111 111) u125 125),Z3828,(R u18 Z974 18)⟩,⟨(R (R u27 Z1363 27) u59 59),Z2736,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u98 Z1840 98),Z3004,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1904 u97 97),(R u123 Z3099 123),(R u65 Z115 65)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u34 Z2134 34),Z3598,(R u27 (R u12 Z522 12) 27)⟩,⟨Z1069,(R u112 (R u80 Z2479 80) 112),Z3875,Z1069⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2805 u114 114),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z205 1),Z1981,(R (R Z3226 u125 125) u128 128),(R u1 Z205 1)⟩,⟨(R u79 Z659 79),(R u123 Z2210 123),Z3718,(R u79 Z659 79)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u123 Z2629 123),(R (R Z4075 u32 32) u96 96),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1746,(R (R Z2906 u119 119) u128 128),Z1746,Z1746⟩⟩,⟨⟨(R u8 Z307 8),Z2017,Z3328,(R u8 Z307 8)⟩,⟨(R u82 Z906 82),Z2283,Z3789,(R u82 Z906 82)⟩,⟨(R u18 Z1293 18),Z2692,Z4131,(R u18 Z1293 18)⟩,⟨(R Z1796 u97 97),(R Z2963 u125 125),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u65 Z440 65),Z2080,Z3495,(R u65 Z440 65)⟩,⟨(R u82 Z1000 82),(R u14 Z2336 14),Z3837,(R u82 Z1000 82)⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z1394,Z1394⟩,⟨Z1855,(R Z3015 u114 114),Z1855,Z1855⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1917 34),(R Z3123 u128 128),(R u65 Z127 65)⟩,⟨(R u12 Z567 12),(R u98 Z2154 98),Z3633,(R u12 Z567 12)⟩,⟨(R u18 Z1094 18),Z2525,Z3882,(R u18 Z1094 18)⟩,⟨(R u14 Z1510 14),(R u63 Z2817 63),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u65 Z226 65),Z1985,(R u63 Z3236 63),(R u65 Z226 65)⟩,⟨(R Z669 u78 78),(R Z2218 u111 111),Z3724,(R Z669 u78 78)⟩,⟨(R u8 Z1201 8),(R Z2643 u119 119),Z4103,(R u8 Z1201 8)⟩,⟨Z1765,Z2912,Z1765,Z1765⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z2040,Z3337,(R u87 (R u79 Z343 79) 87)⟩,⟨Z917,(R Z2300 u61 61),Z3803,Z917⟩,⟨(R u82 Z1319 82),(R Z2699 u114 114),Z4157,(R u82 Z1319 82)⟩,⟨(R u34 Z1815 34),Z2969,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨(R u65 Z449 65),Z2094,Z3524,(R u65 Z449 65)⟩,⟨(R u82 Z1010 82),(R u112 Z2357 112),Z3842,(R u82 Z1010 82)⟩,⟨(R u27 Z1403 27),Z2757,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z1875 u33 33),(R u127 (R u123 Z3049 123) 127),(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1893,(R u123 (R Z3068 u91 91) 123),(R u65 Z25 65)⟩,⟨(R u14 (R u12 Z472 12) 14),Z2109,Z3577,(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R Z1044 u17 17) u23 23),(R u112 Z2369 112),Z3860,(R (R Z1044 u17 17) u23 23)⟩,⟨(R Z1470 u61 61),Z2783,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R u98 Z1937 98),(R Z3201 u61 61),(R u12 (R u8 Z146 8) 12)⟩,⟨Z618,(R Z2191 u59 59),Z3680,Z618⟩,⟨(R u82 Z1114 82),Z2598,(R (R Z4050 u32 32) u96 96),(R u82 Z1114 82)⟩,⟨(R (R Z1552 u78 78) u96 96),Z2880,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2006 u111 111),(R u63 Z3265 63),(R u65 Z238 65)⟩,⟨(R (R u14 Z695 14) u16 16),(R u112 Z2250 112),Z3739,(R (R u14 Z695 14) u16 16)⟩,⟨(R u27 Z1239 27),Z2656,Z4113,(R u27 Z1239 27)⟩,⟨Z1789,(R (R Z2935 u59 59) u61 61),Z1789,Z1789⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R u112 Z2054 112),Z3439,(R (R u8 Z374 8) u16 16)⟩,⟨(R u87 Z962 87),Z2320,Z3817,(R u87 Z962 87)⟩,⟨(R u82 Z1332 82),(R Z2724 u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1837 98),Z2997,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1900 u97 97),(R Z3093 u59 59),(R u1 Z99 1)⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z2116 u97 97),Z3591,(R u27 (R u12 Z515 12) 27)⟩,⟨(R u87 Z1063 87),(R u63 Z2399 63),Z3868,(R u87 Z1063 87)⟩,⟨Z1490,Z2794,Z1490,Z1490⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1955,Z3223,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u79 Z656 79),(R u123 Z2199 123),Z3686,(R u79 Z656 79)⟩,⟨(R u87 Z1161 87),(R Z2619 u59 59),(R (R Z4069 u32 32) u96 96),(R u87 Z1161 87)⟩,⟨(R u98 Z1736 98),Z2898,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z2011,Z3318,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u79 Z761 79),(R u112 Z2266 112),Z3784,(R u79 Z761 79)⟩,⟨Z1280,Z2680,Z4127,Z1280⟩,⟨(R Z1793 u97 97),(R u123 Z2952 123),(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩,⟨⟨(R u1 Z421 1),Z2070,Z3488,(R u1 Z421 1)⟩,⟨(R u18 Z985 18),(R (R Z2326 u111 111) u125 125),Z3830,(R u18 Z985 18)⟩,⟨(R (R u27 Z1364 27) u59 59),(R (R Z2747 u119 119) u125 125),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z1850,Z3007,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1905,(R u123 Z3100 123),(R u65 Z117 65)⟩,⟨(R u79 Z551 79),(R u98 Z2145 98),Z3613,(R u79 Z551 79)⟩,⟨(R Z1074 u81 81),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3876,(R Z1074 u81 81)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z2808 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z206 1),Z1982,(R (R Z3227 u125 125) u128 128),(R u1 Z206 1)⟩,⟨(R u79 Z660 79),Z2211,Z3719,(R u79 Z660 79)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u123 Z2634 123),(R (R Z4076 u32 32) u96 96),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1752,(R (R Z2907 u119 119) u128 128),Z1752,Z1752⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u8 Z2018 8),Z3331,(R u87 (R u79 Z340 79) 87)⟩,⟨(R u82 Z907 82),Z2294,Z3791,(R u82 Z907 82)⟩,⟨(R u18 Z1297 18),Z2693,Z4132,(R u18 Z1297 18)⟩,⟨(R Z1798 u97 97),Z2965,(R Z1798 u97 97),(R Z1798 u97 97)⟩⟩,⟨⟨(R u65 Z443 65),Z2083,Z3496,(R u65 Z443 65)⟩,⟨(R u82 Z1007 82),(R u14 Z2338 14),Z3839,(R u82 Z1007 82)⟩,⟨(R u27 (R u12 Z1397 12) 27),Z2753,(R u27 (R u12 Z1397 12) 27),(R u27 (R u12 Z1397 12) 27)⟩,⟨Z1866,(R Z3016 u114 114),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1922 34),Z3177,(R u65 Z128 65)⟩,⟨(R u12 Z569 12),(R u98 Z2157 98),Z3639,(R u12 Z569 12)⟩,⟨(R u82 Z1103 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3883,(R u82 Z1103 82)⟩,⟨(R Z1522 u32 32),(R u63 Z2820 63),(R Z1522 u32 32),(R Z1522 u32 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1988,(R u63 Z3244 63),(R u65 Z231 65)⟩,⟨(R u14 Z680 14),Z2223,Z3733,(R u14 Z680 14)⟩,⟨(R u87 Z1212 87),Z2647,Z4104,(R u87 Z1212 87)⟩,⟨Z1777,Z2921,Z1777,Z1777⟩⟩,⟨⟨(R u79 Z344 79),(R u112 Z2042 112),Z3339,(R u79 Z344 79)⟩,⟨(R u27 Z926 27),(R Z2302 u61 61),Z3805,(R u27 Z926 27)⟩,⟨(R u82 Z1323 82),Z2700,Z4158,(R u82 Z1323 82)⟩,⟨(R u98 Z1826 98),Z2971,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2096,Z3525,(R u65 Z450 65)⟩,⟨(R u82 Z1011 82),(R u112 Z2358 112),Z3847,(R u82 Z1011 82)⟩,⟨(R u27 (R u12 Z1404 12) 27),Z2762,(R u27 (R u12 Z1404 12) 27),(R u27 (R u12 Z1404 12) 27)⟩,⟨Z1880,(R u127 (R u123 Z3050 123) 127),Z1880,Z1880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1894,Z3071,(R u65 Z28 65)⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R Z2112 u97 97),Z3578,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z2380 u78 78),Z3861,(R (R Z1046 u17 17) u23 23)⟩,⟨(R Z1471 u61 61),Z2787,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u98 Z1942 98),(R Z3202 u61 61),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u14 Z625 14),(R Z2193 u59 59),Z3682,(R u14 Z625 14)⟩,⟨(R u82 Z1115 82),Z2604,Z4064,(R u82 Z1115 82)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z2883,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2008 u111 111) u119 119),(R u63 Z3266 63),(R u65 Z239 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u112 Z2254 112),Z3741,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u27 Z1248 27),(R Z2673 u50 50),Z4114,(R u27 Z1248 27)⟩,⟨Z1790,(R (R Z2938 u59 59) u61 61),Z1790,Z1790⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z2060 u72 72),Z3451,(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z967 u81 81) u91 91),(R (R Z2323 u111 111) u125 125),Z3823,(R (R Z967 u81 81) u91 91)⟩,⟨(R u27 Z1346 27),(R Z2726 u61 61),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u98 Z1838 98),Z2998,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1901 u97 97),(R Z3094 u59 59),(R u1 Z100 1)⟩,⟨(R u12 Z516 12),Z2117,Z3593,(R u12 Z516 12)⟩,⟨(R u87 Z1064 87),(R u112 (R u80 Z2474 80) 112),Z3873,(R u87 Z1064 87)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2802 u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z194,Z1958,(R (R Z3224 u125 125) u128 128),Z194⟩,⟨(R u79 Z657 79),(R u123 Z2204 123),Z3688,(R u79 Z657 79)⟩,⟨(R u87 Z1167 87),(R Z2620 u59 59),(R (R Z4073 u32 32) u96 96),(R u87 Z1167 87)⟩,⟨(R u98 Z1739 98),Z2901,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z300,Z2014,Z3325,Z300⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2273 u76 76),Z3786,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1285 u81 81) u91 91),Z2690,Z4128,(R (R Z1285 u81 81) u91 91)⟩,⟨(R Z1794 u97 97),(R u123 Z2953 123),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u1 Z423 1),Z2076,Z3491,(R u1 Z423 1)⟩,⟨(R u82 Z997 82),(R (R Z2328 u111 111) u125 125),Z3833,(R u82 Z997 82)⟩,⟨(R (R u27 Z1366 27) u59 59),(R (R Z2748 u119 119) u125 125),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩,⟨Z1852,Z3010,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1910 34),(R u123 Z3105 123),(R u65 Z125 65)⟩,⟨(R u79 Z556 79),(R u98 Z2148 98),Z3620,(R u79 Z556 79)⟩,⟨(R u18 Z1082 18),Z2488,Z3880,(R u18 Z1082 18)⟩,⟨Z1500,(R u63 Z2811 63),Z1500,Z1500⟩⟩,⟨⟨(R u1 Z211 1),Z1983,(R u63 Z3234 63),(R u1 Z211 1)⟩,⟨Z663,(R u123 Z2212 123),Z3721,Z663⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u123 Z2635 123),(R (R Z4077 u32 32) u96 96),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1763,(R (R Z2909 u119 119) u128 128),Z1763,Z1763⟩⟩,⟨⟨(R u79 Z341 79),(R u8 Z2021 8),Z3333,(R u79 Z341 79)⟩,⟨(R u82 Z910 82),(R Z2297 u61 61),Z3794,(R u82 Z910 82)⟩,⟨(R u18 Z1303 18),(R Z2696 u114 114),Z4153,(R u18 Z1303 18)⟩,⟨(R u34 Z1803 34),Z2966,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2091,Z3517,(R u65 Z446 65)⟩,⟨(R u82 Z1008 82),(R u14 Z2339 14),Z3840,(R u82 Z1008 82)⟩,⟨(R u27 Z1398 27),Z2755,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z1867,(R Z3017 u114 114),Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1929,(R Z3198 u61 61),(R u65 Z129 65)⟩,⟨(R u12 Z575 12),(R u98 Z2160 98),Z3641,(R u12 Z575 12)⟩,⟨(R u82 Z1107 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3884,(R u82 Z1107 82)⟩,⟨Z1533,(R u63 Z2823 63),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z232 65),Z1991,(R u63 Z3245 63),(R u65 Z232 65)⟩,⟨(R u14 Z691 14),(R u12 Z2227 12),Z3735,(R u14 Z691 14)⟩,⟨(R u87 Z1215 87),Z2652,Z4108,(R u87 Z1215 87)⟩,⟨Z1778,Z2922,Z1778,Z1778⟩⟩,⟨⟨(R u87 Z345 87),Z2043,Z3341,(R u87 Z345 87)⟩,⟨(R u27 Z937 27),Z2307,Z3806,(R u27 Z937 27)⟩,⟨(R u82 Z1325 82),Z2710,Z4161,(R u82 Z1325 82)⟩,⟨(R u98 Z1827 98),Z2972,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2097,Z3572,(R u65 Z452 65)⟩,⟨Z1023,Z2361,Z3854,Z1023⟩,⟨Z1447,(R Z2779 u50 50),Z1447,Z1447⟩,⟨Z1881,(R u127 (R u123 Z3055 123) 127),Z1881,Z1881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

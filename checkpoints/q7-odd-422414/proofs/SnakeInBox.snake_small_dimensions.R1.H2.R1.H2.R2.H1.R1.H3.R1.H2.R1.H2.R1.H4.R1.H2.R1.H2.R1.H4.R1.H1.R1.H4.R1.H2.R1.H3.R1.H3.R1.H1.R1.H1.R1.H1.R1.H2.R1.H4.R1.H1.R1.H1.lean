import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2076445 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16107044954) (lf 548871) (lf 548871)) (lf 4094042157) (lf 62128917192721) (lf 136905574121688)) (node (lf 43433863553039) (lf 4094074931) (lf 103972048137830297449857048) (lf 3342663)) (node (lf 100615582834823) (lf 103916399648923) (lf 57181517660230) (lf 133051108442136)) (node (lf 6509830161) (lf 7047028807) (lf 62129655382064) (lf 102266795671606))) (node (node (node (lf 2617434119) (lf 16107044965) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 102158438020455122562727954) (lf 139104597410012)) (node (lf 114908697043081) (lf 9002857885867424759956) (lf 1810525) (lf 3211625)) (node (lf 6789122479188201341064) (lf 4094009373) (lf 66528037642313) (lf 128653330300956)) (node (lf 1876149) (lf 50033081294923) (lf 63779392733234) (lf 12482953274))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849681) (lf 14295916693) (lf 3162383)) (node (lf 10134659219) (lf 100617260679318) (lf 121510263619740) (lf 95667175669776)) (node (lf 102814874558603) (lf 4026990624) (lf 59380809154602) (lf 737315)) (node (lf 127005875298439) (lf 7315628109) (lf 68727329415221) (lf 15435874371))) (node (node (lf 13624254603) (lf 100617462112403) (lf 1777753) (lf 3326247)) (node (lf 117110136316053) (lf 136901614297241) (lf 133606435250403) (lf 85772107743256)) (node (lf 1319067) (lf 125358554317000) (lf 110016382146554406048989228) (lf 16912769148)) (node (lf 58827831894059) (lf 43985767317574) (lf 9298276040563618513076) (lf 16912449614)))) (node (node (node (node (lf 1204359) (lf 827488) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 131955422757064) (lf 1121530463204868280)) (node (lf 9731956875) (lf 7852204085) (lf 119311240331416) (lf 3162451)) (node (lf 1253401) (lf 103366643826842) (lf 128108608643239) (lf 10940022812)) (node (lf 10805780625) (lf 5973286921) (lf 132507057660081) (lf 12214550582))) (node (node (node (lf 9597689991) (lf 16643981413) (lf 9597689991) (lf 9597689991)) (lf 96218677297294) (lf 16242073746) (lf 1139544861982818492)) (node (lf 6493974569610265067656) (lf 31339772698647) (lf 53332555816989) (lf 3309933)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 108807751488355205353373736) (lf 138548935098396)) (node (lf 56628003282983) (lf 58829174300683) (lf 134706483716275) (lf 15369453626))) (node (node (node (lf 109960827576454) (lf 136355683172466) (lf 109960827576454) (lf 109960827576454)) (lf 16107577488) (lf 16443482325) (lf 3293463)) (node (lf 12013723795) (lf 3825655833) (lf 53332555800609) (lf 9664315408)) (node (lf 1286173) (lf 614467) (lf 129758144512170) (lf 1876131)) (node (lf 1035927981061849222) (lf 15906480331) (lf 112434676543674628493180980) (lf 16643981379))) (node (node (lf 11476885643) (lf 133602810945683) (lf 53332287348809) (lf 3309875)) (node (lf 1237015) (lf 136351858475160) (lf 1876069) (lf 100065759117336)) (node (lf 1269903) (lf 56630687899719) (lf 132507057873101) (lf 11677581358)) (node (lf 90068884478223274941366282) (lf 1712209) (lf 2039929) (lf 1876054)))) (node (node (node (node (lf 1335443) (lf 16107044960) (lf 1335443) (lf 1335443)) (lf 25841409253391) (lf 63227757764691) (lf 68727262249052)) (node (lf 11745239183) (lf 12148170901) (lf 51133398278171) (lf 3293529)) (node (lf 48932092911641) (lf 4094124085) (lf 127558852591782) (lf 10469531676)) (node (lf 417827) (lf 13490512009) (lf 132506990543024) (lf 126456051843126))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 6241853525) (lf 3195139)) (node (lf 7674638256168252850312) (lf 30790016876566) (lf 53332555767837) (lf 3309941)) (node (lf 50031738724379) (lf 103916332548252) (lf 136905372803273) (lf 12215148598)) (node (lf 56628003266567) (lf 13691871370) (lf 134156727894194) (lf 133053390143546))) (node (node (lf 1812062219) (lf 63225878454323) (lf 48934106587207) (lf 3293473)) (node (lf 14161436819) (lf 3825639449) (lf 53332488683552) (lf 9664503824)) (node (lf 121506572230805) (lf 630851) (lf 68727060930667) (lf 15704809578)) (node (lf 3825606697) (lf 14027432077) (lf 136905641320629) (lf 786510))) (node (node (lf 9887652997286160605194) (lf 133603213598867) (lf 48934106505241) (lf 3178821)) (node (lf 47832446984211) (lf 33539064487963) (lf 958565) (lf 10201251864)) (node (lf 2214830105) (lf 98531217785703672605851654) (lf 1135037413930598604) (lf 11677769774)) (node (lf 129205167022219) (lf 62127843434569) (lf 66527500640313) (lf 16241279062)))) (node (node (node (node (lf 4764803079) (lf 15435874405) (lf 4764803079) (lf 4764803079)) (lf 25841342136334) (lf 63227757748243) (lf 139104664527069)) (node (lf 44533509398543) (lf 16443187381) (lf 414381199000682522) (lf 3228003)) (node (lf 119307817394327) (lf 68723570860085) (lf 62129454243913) (lf 10469769244)) (node (lf 1466531) (lf 15638143177) (lf 64329148555315) (lf 136351656640566))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 7583703085) (lf 7852433429) (lf 3350935)) (node (lf 3422740499) (lf 100617327796375) (lf 105181121517887267174711324) (lf 3219847)) (node (lf 10537361555) (lf 4094107681) (lf 1925227) (lf 639011)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 68727597867123) (lf 704579))) (node (node (lf 5033385995) (lf 63225878437907) (lf 48384350765126) (lf 3260709)) (node (lf 117108257235091) (lf 8120639513) (lf 63229100089443) (lf 131951059927056)) (node (lf 8117414157133615939732) (lf 1876169) (lf 68726792478765) (lf 16241680498)) (node (lf 32438747504683) (lf 44535523139655) (lf 139104933028053) (lf 15704342606))) (node (node (lf 112159850864778) (lf 8929061900174174208146) (lf 66526963769417) (lf 3293509)) (node (lf 10268893331) (lf 32989308665882) (lf 2007269) (lf 15369175064)) (node (lf 6509830173) (lf 13423403142) (lf 62129722499121) (lf 131953073193006)) (node (lf 3288703019) (lf 62128917192781) (lf 66527433523256) (lf 827482))))) (node (node (node (node (node (lf 548875) (lf 16241279066) (lf 548875) (lf 548875)) (lf 3288702989) (lf 101553901350691461164236816) (lf 136905574121656)) (node (lf 43433863536651) (lf 7852171315) (lf 136903762026649) (lf 3162443)) (node (lf 12282159251) (lf 103916399583387) (lf 57181517660198) (lf 136349643374616)) (node (lf 10625756950164750401552) (lf 5973352521) (lf 62129386946608) (lf 12214362166))) (node (node (node (lf 4764917767) (lf 16108003440) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 133604958691475) (lf 139104597409980)) (node (lf 114910844559501) (lf 1499191) (lf 53332555817045) (lf 3309929)) (node (lf 7969714099905612644488) (lf 8389107757) (lf 66528037642281) (lf 131951865233436)) (node (lf 15302295714) (lf 58829174317131) (lf 63779392602162) (lf 12482986042))) (node (node (node (lf 110510650499207) (lf 133057014022256) (lf 110510650499207) (lf 110510650499207)) (lf 11879694480) (lf 14832836821) (lf 3162391)) (node (lf 10403094675) (lf 1515577) (lf 138553297895580) (lf 100065222246416)) (node (lf 12550627475) (lf 4026925088) (lf 58830449360938) (lf 1335386)) (node (lf 819750800901554310) (lf 3984911095072614334476) (lf 68727597867093) (lf 15704342595))) (node (node (lf 10403045515) (lf 133602945179827) (lf 53332287348821) (lf 3162411)) (node (lf 117110136348821) (lf 136901614280857) (lf 1053968771944571042) (lf 10200834072)) (node (lf 1319063) (lf 1630279) (lf 110016824868412175078228012) (lf 100067235512366)) (node (lf 58827026554891) (lf 43985767317518) (lf 9150688575524852891828) (lf 737366)))) (node (node (node (node (lf 1335431) (lf 1876064) (lf 1335431) (lf 1335431)) (lf 26941189349415) (lf 114912656949392) (lf 2072701)) (node (lf 96216999387275) (lf 7852236853) (lf 136354006204568) (lf 3293523)) (node (lf 31338296188951) (lf 103366643761306) (lf 128108608413863) (lf 95667980976156)) (node (lf 88521223381137) (lf 14027399367) (lf 132506789224625) (lf 12214599734))) (node (node (node (lf 11208302727) (lf 16644874360) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 1744981) (lf 1139544861982818492)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 68725718605901) (lf 3342701)) (node (lf 7969822190145161560200) (lf 139100906021045) (lf 136905372803303) (lf 11677319203)) (node (lf 56628540153895) (lf 99740291179273090748661770) (lf 134706483585203) (lf 126456320278586))) (node (node (node (lf 109961364447366) (lf 138554706460786) (lf 109961364447366) (lf 109961364447366)) (lf 1466419) (lf 14832803989) (lf 3326231)) (node (lf 14161207443) (lf 8120639543) (lf 53332555735073) (lf 9664380944)) (node (lf 3394471143134332141588) (lf 680003) (lf 129758144315562) (lf 15435874339)) (node (lf 3288670247) (lf 13758980237) (lf 112434676557187076642734132) (lf 16912449603))) (node (node (lf 13624369291) (lf 102816619585683) (lf 66526963769431) (lf 3309881)) (node (lf 47830433718291) (lf 136351858458776) (lf 827491) (lf 102264782405656)) (node (lf 1237135) (lf 56630687948871) (lf 139104127639757) (lf 11677646894)) (node (lf 102816082649227) (lf 53331750412365) (lf 66528306077785) (lf 15435874390)))) (node (node (node (node (lf 89070240874630) (lf 16241279072) (lf 89070240874630) (lf 89070240874630)) (lf 26391433527334) (lf 63228026200147) (lf 68727262249020)) (node (lf 11745222795) (lf 16443154611) (lf 51133398212635) (lf 3244381)) (node (lf 48932092846089) (lf 4094124077) (lf 127008761233574) (lf 10469621788)) (node (lf 811043) (lf 14564335817) (lf 132506722107568) (lf 128655075131446))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 3288719377) (lf 7852466261) (lf 3227907)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 68725987057741) (lf 3342709)) (node (lf 50031738707987) (lf 138551150198964) (lf 1080992019110461640) (lf 12482723875)) (node (lf 56628540137479) (lf 1679437) (lf 134156727763122) (lf 136351925076026))) (node (node (lf 2885804043) (lf 32439284424723) (lf 48934106587159) (lf 3178789)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 53332488618016) (lf 15369109520)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 62129722712141) (lf 16107044899)) (node (lf 7046832169) (lf 15906611405) (lf 139104664576213) (lf 827470))) (node (node (lf 86321394720907) (lf 6863008549520194945170) (lf 66526426882073) (lf 3195205)) (node (lf 47832446984199) (lf 33539064422427) (lf 1876195) (lf 10201284632)) (node (lf 53328528777241) (lf 98531217821732469624815622) (lf 1135039063399366860) (lf 15369355310)) (node (lf 837765199679471754) (lf 62128917192783) (lf 66528238960728) (lf 16643981398)))) (node (node (node (node (lf 1543626759) (lf 15436914790) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 63228026183699) (lf 139104664527037)) (node (lf 2951695242168969052172) (lf 12685058197) (lf 50583642456090) (lf 3260771)) (node (lf 101715094462601) (lf 68723570860061) (lf 62129454243881) (lf 10469810204)) (node (lf 1859747) (lf 14564270217) (lf 64329148424243) (lf 138550679928886))) (node (node (node (lf 7305658333200028598407) (lf 131957099724906) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 14564368595) (lf 3293449)) (node (lf 5570224147) (lf 101167352135846) (lf 139103053717661) (lf 83572547584016)) (node (lf 10537361547) (lf 4094042145) (lf 59930565173291) (lf 1335374)) (node (lf 100617059360903) (lf 6241787981) (lf 66528306159701) (lf 737347))) (node (node (lf 5033517067) (lf 92487031301390908245950482) (lf 48384350765078) (lf 3309861)) (node (lf 99516339626131) (lf 94300641405253634983526424) (lf 106993846205060452603936802) (lf 133050571571216)) (node (lf 8117414157133615939724) (lf 1745101) (lf 68727060930637) (lf 16643981347)) (node (lf 58827026571307) (lf 44535523139599) (lf 139104933028021) (lf 16107044942))) (node (node (lf 112160656171146) (lf 8929061901273685835922) (lf 53332287234073) (lf 3342661)) (node (lf 100615582834835) (lf 32989308600346) (lf 1892455) (lf 126454038577176)) (node (lf 2214797329) (lf 1646665) (lf 62129454063665) (lf 133052584837166)) (node (lf 4094009387) (lf 53331750395921) (lf 136905641238745) (lf 1876058))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981402) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 132505178579089) (lf 136905573990584)) (node (lf 43433863536647) (lf 4094107701) (lf 136903761928345) (lf 3342667)) (node (lf 12282159239) (lf 102816351084699) (lf 57181517430822) (lf 138548666662936)) (node (lf 10805813401) (lf 7047094345) (lf 132507057856721) (lf 12214452278))) (node (node (node (lf 4765048839) (lf 16241279077) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 16242082003) (lf 139104597278908)) (node (lf 114910844559497) (lf 31339772796967) (lf 53332555817037) (lf 3342697)) (node (lf 7969822190145161576596) (lf 8389107741) (lf 108807456308923179341512744) (lf 133051376877596)) (node (lf 1368103) (lf 58829979639883) (lf 63228495937586) (lf 12483035194))) (node (node (node (lf 110511187370119) (lf 136355548954736) (lf 110511187370119) (lf 110511187370119)) (lf 16107577518) (lf 16443449557) (lf 3211543)) (node (lf 12013707411) (lf 3825655861) (lf 138553297830044) (lf 102264245534736)) (node (lf 12550627467) (lf 3758489632) (lf 130307900334251) (lf 786467)) (node (lf 1035927981531652258) (lf 14027432139) (lf 68727597867061) (lf 16107044931))) (node (node (lf 11476787339) (lf 102816485367955) (lf 66526426882133) (lf 3309867)) (node (lf 954862087250813074) (lf 101717040857240) (lf 1089997568963535010) (lf 10939990040)) (node (lf 1319055) (lf 47834058006599) (lf 110016824881924623227781164) (lf 102266258800686)) (node (lf 58827831861259) (lf 43985767284750) (lf 9298262528114529304756) (lf 786518)))) (node (node (node (node (lf 1204363) (lf 15435874400) (lf 1204363) (lf 1204363)) (lf 26941189349391) (lf 1728595) (lf 68727329366109)) (node (lf 9731956871) (lf 12416622771) (lf 136354006106264) (lf 3178841)) (node (lf 48930482233367) (lf 102816283967642) (lf 127558852821190) (lf 100066027552796)) (node (lf 319523) (lf 14564270279) (lf 132506990739664) (lf 12214640694))) (node (node (node (lf 13355786375) (lf 16912449637) (lf 13355786375) (lf 13355786375)) (lf 3288719405) (lf 6241820755) (lf 3162371)) (node (lf 7674638247921714299016) (lf 30790016974886) (lf 68725718605853) (lf 3285391)) (node (lf 1269787) (lf 139100906021021) (lf 132506789404873) (lf 11678277678)) (node (lf 30239724199943) (lf 99740291233316286277107722) (lf 133605898215603) (lf 128655343566906))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 16443416725) (lf 3244315)) (node (lf 12013756563) (lf 66524279136297) (lf 53332287299617) (lf 9664413712)) (node (lf 3394471143134332141580) (lf 811075) (lf 129207784521898) (lf 15436374118)) (node (lf 3825541159) (lf 14832771277) (lf 139104933028083) (lf 704590))) (node (node (lf 13624500363) (lf 133603213631667) (lf 53332287348761) (lf 3277117)) (node (lf 47830433718279) (lf 1531963) (lf 860261) (lf 10201096216)) (node (lf 87971266216078) (lf 47834057990151) (lf 139104396091597) (lf 11677679662)) (node (lf 129205167055019) (lf 62127843434573) (lf 66528306077753) (lf 15704342614)))) (node (node (node (node (lf 1105927) (lf 16643981408) (lf 1105927) (lf 1105927)) (lf 26391433527310) (lf 63228026216531) (lf 68727262117948)) (node (lf 11745222791) (lf 12685090997) (lf 50033349713947) (lf 3318163)) (node (lf 84122774184073) (lf 4094124061) (lf 1908841) (lf 10469687324)) (node (lf 1368227) (lf 15638077641) (lf 1990771) (lf 131953610063926))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 7583703087) (lf 5973385237) (lf 3293443)) (node (lf 1204243) (lf 101717107957911) (lf 53332555702301) (lf 3252619)) (node (lf 50031738707979) (lf 138551150149788) (lf 1117020816129425608) (lf 12483584058)) (node (lf 88858040197222780681601030) (lf 5436448843) (lf 133605831098546) (lf 138550948364346))) (node (node (lf 5033287691) (lf 63225878470707) (lf 48934106488855) (lf 3195173)) (node (lf 86321931657363) (lf 3825541145) (lf 53332220182560) (lf 126453501706256)) (node (lf 6936696433977169445004) (lf 1679561) (lf 62129722712109) (lf 16107462768)) (node (lf 7046897705) (lf 14832738445) (lf 139104664576181) (lf 1876046))) (node (node (lf 112709673787531) (lf 8929061901273753084066) (lf 66526963769429) (lf 3227973)) (node (lf 10256632912558071889926) (lf 32439015923739) (lf 1908965) (lf 10201333784)) (node (lf 2214830097) (lf 127007083520135) (lf 1974385) (lf 126455514972206)) (node (lf 1053937981793255562) (lf 53331750412305) (lf 66528238960696) (lf 16912449622)))) (node (node (node (node (lf 2617368583) (lf 15704342629) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 102157552558725185994768402) (lf 139104664395965)) (node (lf 2951695242168969052168) (lf 16443220149) (lf 50583642390554) (lf 3309923)) (node (lf 119307280507017) (lf 4094074909) (lf 66527500755017) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 63228563054643) (lf 12482797626))) (node (node (node (lf 1122313) (lf 133056611369066) (lf 1122313) (lf 1122313)) (lf 7583703081) (lf 14832804051) (lf 3326217)) (node (lf 3422773267) (lf 101167352135830) (lf 139103053652125) (lf 85771570872336)) (node (lf 12550643867) (lf 3825606689) (lf 59380809351242) (lf 704547)) (node (lf 127005875364007) (lf 7315529805) (lf 66528306159669) (lf 786499))) (node (node (lf 10403029131) (lf 92487031319405306755432466) (lf 48384350666774) (lf 3326245)) (node (lf 99516339658901) (lf 101717107974297) (lf 106994141352965631956762658) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 1876173) (lf 68727060930605) (lf 16644333688)) (node (lf 58827831877675) (lf 44535523106831) (lf 136905641074869) (lf 16241279054))) (node (node (lf 1171471) (lf 1482805) (lf 66526963769369) (lf 3162439)) (node (lf 10268893319) (lf 32438948806682) (lf 57731273482311) (lf 128653061865496)) (node (lf 53328528744465) (lf 5436416071) (lf 62129655578704) (lf 136351119769646)) (node (lf 3020251149) (lf 62128917192777) (lf 136905641238713) (lf 15435874394))))) (node (node (node (node (node (lf 1138823) (lf 16912449626) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 132505178546321) (lf 136904768684216)) (node (lf 9961448974183116652550) (lf 3825639445) (lf 136354006204616) (lf 3244369)) (node (lf 819738705199775878) (lf 103366643826858) (lf 56631426072614) (lf 10469269532)) (node (lf 10805813393) (lf 7047159881) (lf 132507057856689) (lf 12214517814))) (node (node (node (lf 2582715319200744800263) (lf 16242221170) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 96768768655502) (lf 14228807826) (lf 139104060407996)) (node (lf 114910844690577) (lf 31339772796951) (lf 68725987057755) (lf 3244397)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 108807751456828358694338600) (lf 136349911810076)) (node (lf 30239724216359) (lf 50033081278475) (lf 134706483716307) (lf 12483076154))) (node (node (node (lf 110511187435657) (lf 138554572243056) (lf 110511187435657) (lf 110511187435657)) (lf 131953275027600) (lf 14564368533) (lf 3277079)) (node (lf 10403111059) (lf 3825655849) (lf 53332555800657) (lf 9664225296)) (node (lf 837755303000948874) (lf 581699) (lf 129758144512202) (lf 1335392)) (node (lf 1035923583015338118) (lf 14832738507) (lf 112434528969722038816768052) (lf 16241279043))) (node (node (lf 13624270987) (lf 133603213615283) (lf 48934106603545) (lf 3162419)) (node (lf 954862087519248530) (lf 136351858475188) (lf 1089999767986790562) (lf 95667712540696)) (node (lf 1269911) (lf 56630151028807) (lf 139104396091627) (lf 11677491246)) (node (lf 90067113590792198824411146) (lf 43435675926542) (lf 9298276040562678857908) (lf 827478)))) (node (node (node (node (lf 1335435) (lf 15704342624) (lf 1335435) (lf 1335435)) (lf 26941189316623) (lf 50033618231379) (lf 68727329366077)) (node (lf 96216999387271) (lf 12685058227) (lf 51133398278219) (lf 3211609)) (node (lf 48932092846103) (lf 1548349) (lf 127558852821158) (lf 102265050841116)) (node (lf 352291) (lf 15638012103) (lf 132506990739632) (lf 15369420854))) (node (node (node (lf 10134610055) (lf 16913309820) (lf 10134610055) (lf 10134610055)) (lf 3288719401) (lf 7852433491) (lf 3187075)) (node (lf 7674638256168252850316) (lf 30790016974870) (lf 68725987057749) (lf 3277173)) (node (lf 32437539397651) (lf 139100905971869) (lf 136904835915977) (lf 12214255651)) (node (lf 56628540203047) (lf 129206375243915) (lf 134156727894226) (lf 131953878499386))) (node (node (lf 1812045835) (lf 63225610018867) (lf 9003002018649834406036) (lf 3326235)) (node (lf 14161240211) (lf 66524279136281) (lf 53332488683600) (lf 9664462864)) (node (lf 121506840682651) (lf 598083) (lf 1941613) (lf 15704342563)) (node (lf 7046766631) (lf 15906513101) (lf 136905641320661) (lf 737358))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 66526426882121) (lf 3350935)) (node (lf 47832447000599) (lf 33539064487979) (lf 893029) (lf 10201186328)) (node (lf 1318945) (lf 56630151012359) (lf 1080994218402152652) (lf 11677728814)) (node (lf 129204361715851) (lf 53331750412361) (lf 66528305946681) (lf 16107044950)))) (node (node (node (node (lf 2617319431) (lf 16912449632) (lf 2617319431) (lf 2617319431)) (lf 26391433494542) (lf 50033618214931) (lf 68726725247036)) (node (lf 44532435656719) (lf 12416622741) (lf 50583642456138) (lf 3162467)) (node (lf 119307280507029) (lf 8389107771) (lf 66528037642343) (lf 10469720092)) (node (lf 1400995) (lf 14027399305) (lf 64329148555347) (lf 133053121708086))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 3288702993) (lf 7852499029) (lf 3326211)) (node (lf 1812127763) (lf 101717107859607) (lf 68725987057693) (lf 3187075)) (node (lf 10404224881745549475850) (lf 4094107697) (lf 1117024664621449416) (lf 548899)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 2007157) (lf 639043))) (node (node (lf 2885902347) (lf 63225610002451) (lf 47834326425623) (lf 3227941)) (node (lf 99516071190675) (lf 8120639529) (lf 1859683) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 1745097) (lf 68726792478797) (lf 16241279011)) (node (lf 1400875) (lf 15906480269) (lf 134706483601589) (lf 15435874382))) (node (node (lf 112710479126669) (lf 8929043885775664726162) (lf 53332287332377) (lf 3260741)) (node (lf 10256777027746147745798) (lf 32989308665898) (lf 1941733) (lf 10201374744)) (node (lf 53328528777233) (lf 15436677319) (lf 62129722695761) (lf 128654538260526)) (node (lf 1053944578863022218) (lf 62127843434513) (lf 66528238829624) (lf 786522)))) (node (node (node (node (lf 4764852231) (lf 15705350250) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 102158438002440724053245970) (lf 139104127525053)) (node (lf 97316510998665) (lf 16443154581) (lf 50033282596890) (lf 3342691)) (node (lf 119307280490633) (lf 8389107765) (lf 66527500754985) (lf 126454307012636)) (node (lf 1482915) (lf 1663051) (lf 63779392733266) (lf 12482887738))) (node (node (node (lf 9740205152083657170950) (lf 136355146301546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7583703057) (lf 16443416787) (lf 3244301)) (node (lf 5570256915) (lf 101167352037526) (lf 138553297895628) (lf 10939924496)) (node (lf 102814874558611) (lf 4026990640) (lf 59380809351210) (lf 1335382)) (node (lf 127005338427527) (lf 5436448781) (lf 68727329415253) (lf 827459))) (node (node (lf 11476770955) (lf 102816619602099) (lf 47834259308566) (lf 3162407)) (node (lf 117108525703317) (lf 136901614297269) (lf 106994141370980030466244642) (lf 138548129792016)) (node (lf 8117414157133615890572) (lf 1876181) (lf 110016824881924623630630956) (lf 16912449571)) (node (lf 32438747488267) (lf 43435743043599) (lf 139104664330421) (lf 16643981390))) (node (node (lf 43431850270727) (lf 3825639475) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 12282175639) (lf 103916399648939) (lf 57731273482279) (lf 131951596797976)) (node (lf 6509830169) (lf 5973286983) (lf 62129655578672) (lf 138550143057966)) (node (lf 7315234859) (lf 53331750363153) (lf 136905641107641) (lf 15704342618))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213e11f82350d81 0x1f7c428c3f307c1 0xd82429c845102a 0x145c40a48558726) (w 0x31c1844857901a 0x216e270850c90b3 0x17da42ec5170be5 0x1a5432d485f85b2)) (q (w 0xd4c430c19d0cf2 0x219616585f690c7 0x1a9a433c5170b05 0x158c32b88698d6a) (w 0x21a433a486b833a 0x8a22b1c3530ac6 0x75c185486983da 0x4040dd82be90db))) (q (q (w 0x21c6136830690df 0x1c8a439c2350689 0xaf243ac8010952 0x694160487781d2) (w 0x78410a48798a0e 0x21f623584d490f7 0xd1426a85f10b05 0x664138801290ff)) (q (w 0x199e35b86669103 0x96e0ce825b0ca6 0xcfa441c2cb0559 0xa642f34885862e) (w 0x8c4291857e910f 0x2226015804a8463 0x222e11280670a95 0x1632446c28d04e5)))) (q (q (q (w 0x17342d9488f8ace 0x224e39f80129123 0x4a3a1c7430025 0x1d1c00948958ec2) (w 0x1cd639a80128e8f 0x4a44bc1bd0445 0x18823a4c3610e92 0x4a44cc4f709f2)) (q (w 0xb2c3f947318e62 0x6f4160489b8f0e 0x1e1c2358798913b 0xb2c40a489f8f16) (w 0xb8415e48a18f16 0x1fa439f81a29147 0x229633883528e7f 0x229e27b84f90c45))) (q (q (w 0x1d8641787610345 0x18e60ce86390cb9 0xa1e1a9828710c1 0x16c232ec5cd0c09) (w 0x22a6279886189f2 0x22ae1848069060d 0x22b627685f51051 0x22be3b781eb0e8d)) (q (w 0x22c60a281430e85 0x16c2459c1ed0a95 0x13842a448b58b9a 0x20e42958846916f) (w 0x22ee20a849a9173 0x1faa45ec5cd0c01 0x164245fc7ef0a56 0x6f428848c18ada))))) (q (q (q (q (w 0x23160de82289187 0x231e41a84150ff9 0x232618b83150e51 0x1ec2465c3250685) (w 0x1412466c725062a 0x54407348cf8a2e 0x4a0a8c0c30896 0x1364407473b8e76)) (q (w 0x234e14880e691a3 0x71a46ac1eb0449 0xe5429a41c7832a 0x180a46bc5910b1e) (w 0xaf246cc4f509f2 0x164a46dc0fb04d6 0x1df246ec3930732 0x1fda46fc76b08d6))) (q (q (w 0x238638c8817095a 0x238e27b83cf0ae5 0x239618d81e105f5 0x2a2473c2330689) (w 0x163a474c05f00ca 0x92c18348eb8a9e 0x13dc2b848ed83ae 0xa3414a83088ae3)) (q (w 0x23c635b862c91df 0x23ce0ce80050ca6 0x17d20edc1db03c6 0x16ec2fb48f58a2a) (w 0x23e623e85f691ef 0x12247dc1a50a0d 0x18b400248fd8736 0x16dc309462d8c5e)))) (q (q (q (w 0x23fe2dc85a28c5f 0x240616482cb0e05 0x1d8a0e2c1950389 0x16e430a49038596) (w 0x23e616788f8920b 0x1392483c1af0a0d 0x1532272c19b09e6 0x1522035c06900d6)) (q (w 0x19c2a649098a9e 0xb2c1a2406780ca 0x243628b85f89217 0x1682487c5670a91) (w 0xc3c31249118b6e 0x159c31049138b6e 0x245e1658804922b 0x169248cc07d0429))) (q (q (w 0x11142f1491b84aa 0x247e2db8624923b 0xa7431049218942 0x95417c49238c4e) (w 0x249e0f08540924b 0x1632494c54f0c4d 0x153c2c6492b8a5a 0x24be2248626925b)) (q (w 0x17da344c6b70d11 0x145428049318b6e 0x1a0e35b86829267 0x17e249ac5b90fc1) (w 0x24e62c989378a2a 0x1b6249dc5d90c49 0x8d449ec7790466 0x213c49e493f8412)))))) (q (q (q (q (q (w 0x25060d282b0927b 0x16024a1c5510c2d 0x110c1b049458aa2 0x252629a858c928f) (w 0xd824a5c24b0581 0xa642f2494d887a 0x17da4a7c6010c0e 0xc324a8c5b908e6)) (q (w 0x145430349538496 0x255e14682e492ab 0x8a24acc5330c01 0x71c160495b83de) (w 0x1b96372801292bb 0xd4c00288f10ce1 0x93412988f28ce3 0x187414e85e691e3))) (q (q (w 0x257e26b85b08c3b 0x180a4b0c26d0581 0x9b418649638a2a 0x259e222862092cb) (w 0x25a63f181310e29 0xde2271c4f309c5 0xd6c262496b871a 0x11242d744c38986)) (q (w 0x25b6312877e898b 0xaf24b7c26d0b69 0x16e42fb426184c2 0x25ce253849692e3) (w 0x25d61d083a70ce1 0x25de1ca838b0a21 0x68a4bcc4e10b5d 0xd024bdc605052a)))) (q (q (q (w 0x10543c3497d864a 0x154429e497f8f12 0xb41c8804a9303 0x261629585929307) (w 0x261e20b840f0ce1 0x17e411585150b25 0x150a4c4c2d9068a 0xa74183498b874a)) (q (w 0x129c24e498d8526 0x264619d8616931f 0x264e28c83fd0af9 0x16bc2da82930345) (w 0x265e2eb81a2932b 0x5b24ccc24b055d 0x2676044899b8312 0x10224cfc1810d81))) (q (q (w 0x162605480ab0b12 0x26861fa818109a9 0x1a5434e84df0a01 0x181414681a29347) (w 0x269e1f9857c934b 0x1db438584a909a1 0x5e438549a98276 0x1c2a4d6c13b1357)) (q (w 0x26a24d7c1730276 0x26a63b788df135a 0x265e27089970b5d 0x13524d6c7730e5a) (w 0xfcc3bc49b187de 0x129c3bf856709aa 0x1cc2c449b389a2 0x5cc360870b0112))))) (q (q (q (q (w 0x1db44d9816f02fa 0x120c3b786e70096 0x173c2d989a508c2 0x1da41ad87730e5a) (w 0x26d64d987688b13 0x1db24dbc4a109a1 0x26d63b788df136a 0x2241f283f50d81)) (q (w 0x1174074816d00fa 0x1dd43b5876906d6 0x26d43b788df02de 0x1db22c4c9ad0b12) (w 0x1b9c4d789ad9366 0x269423084830ede 0x1dcc39685cf0b66 0x16262c487691352))) (q (q (w 0x1da44d4c36b08b9 0x118424186e701de 0x1dac27089a50eea 0x1dcc2e785af0b66) (w 0xfbc4ba49af8e5a 0x5b403e83e507ce 0x1db422e80e901e6 0x1d9c46f89ad02de)) (q (w 0x1dac21587710e56 0x1da41b5876f0ed2 0x1dd43968013016a 0x129c30849ad8ed6) (w 0x26e625b84d0936b 0x1dfc3b789b50ed9 0x26ee2d985b70ba6 0x4c2a789ad019a)))) (q (q (q (w 0x26b64d7872d0b12 0x16d42a6888103e5 0x1d8c13789ba935f 0x153c4d784e1135a) (w 0xec439685890026 0x1c2a2c4c58906b6 0x129c254877f065a 0x25b6253896d135b)) (q (w 0x1db43b489b30edd 0x120c373876f02fe 0x173c2d989a508c2 0x4924d2c7730e5a) (w 0x1dfa4d7c6e701d2 0x26d62db85d3136a 0x25b24ddc4a709a1 0x19ec1a9496d8942))) (q (q (w 0x19bc4dec3eb0cf7 0x6d44ba866107c2 0x141c20b851f0a3a 0x16bc26b84590a02) (w 0x1dc43958767136a 0x153c3b6836b0856 0x26fe3b4876b002a 0x27063b9872d0345)) (q (w 0x10409049c384ce 0x5fc07486c10dce 0x26cc0b7845d0302 0x270c139888d0522) (w 0x1cb43b689b50b66 0x1dac1b580090a9e 0x237c4df82a30ed2 0x16244d2876f0efa))))))) (q (q (q (q (q (q (w 0x1dcc39689970eea 0x265e0f888808b13 0xbe24d2c17f09a1 0xfcc2c049b38636) (w 0x270e2db8610937f 0x133a4e2c77f0b5e 0x1dcc4ac89c788c2 0x1df428b857c9393)) (q (w 0x16a43b483f31392 0x129c3ba8779138a 0x15ac2b4854f0efe 0x27163b9858906c2) (w 0x129c4e289c30b65 0xd842b5877f0a9e 0x71a2c4c7730b12 0x271615d82bd006a))) (q (q (w 0x16263b685890edd 0x1cb42c484e11329 0xdac22c45898ee6 0x68a4e4c769132b) (w 0x118446f89590ba2 0x1cb43b4836b08b2 0x1dd42c4840d0ee6 0x145c28049cb8ed6)) (q (w 0x272e4e5876e939b 0xb8c373846d1349 0x10ec39686050346 0x1dfc253876b087e) (w 0x15a41b0876d0ace 0x272e2c487731396 0x10344e588df1391 0x1dbc3ba85890ed6)))) (q (q (q (w 0x272e06582bc9393 0x16c24e7c1f30a99 0x18924e8c5d104c6 0xd8421d843d12f6) (w 0xd4a4bdc56b0b9a 0x153c4e146758cea 0x16244bd877f094e 0x125a4e1c72d0ee6)) (q (w 0xd6c2b949d3873e 0x270c2d880d1084e 0x16244bd89c909c2 0x1db43b7872d0ee6) (w 0x143c01c837892f7 0x14544eac50d1387 0x276629b850c93af 0x10343b588df08b1))) (q (q (w 0x25ec4ec83630b12 0x1dbc3b989c909c2 0x276e295860092f7 0x144a4e7c3b1139d) (w 0x273c00383790386 0x13840d1826304ce 0x15a41b0843f0b62 0x16243b9872d12f6)) (q (w 0x18822c4c9c909c2 0x3c422f497b8b9a 0x141c0d9898712ea 0x19e434a869d09be) (w 0x11a423183a706a6 0xfcc1b584cf10a2 0x273e1f984ce9393 0x16ca4eec5b70c29))))) (q (q (q (q (w 0x1d8a4efc5d104c6 0x1dc439587671392 0xb8429986069393 0x118423686e71392) (w 0x1dcc3b784a7139e 0x1da43b587790eea 0xecc29c85951393 0x27863b6877306c2)) (q (w 0x11843b789cf0ed1 0x17344bd89590942 0x1dcc2c489e10efe 0x19e41a949598ef2) (w 0x278e26b85ae93c3 0x145c42e85010b6e 0x16d414985e693cb 0x27943ba49e78b5e))) (q (q (w 0x1da44f2c36b0ef2 0x158e102856293d3 0x1df43ba88df13d1 0x25664ac876f0ed6) (w 0x14a24f4c4050b21 0x73e2808507039e 0x27ae311828f0345 0x19e24f6c5cd0b66)) (q (w 0x16341a985151346 0x11641f483ef081e 0x1cac3b3836b099e 0xecc29c85950ee2) (w 0x27b43bf876f094e 0x1cb43b9858906c2 0x137c0e749a38ed6 0x19e434a869d0d46)))) (q (q (q (w 0x268c234846306a6 0x1dbc3b4876b06d6 0x16543b8872b0ece 0x15d41d987750a72) (w 0x1dcc1b089590bd2 0xb0c43b89029347 0xc3c0c0834108ba 0x1dfc31086270b52)) (q (w 0x237c1b584cf094e 0x151c3b786c10ed6 0xf141e684050ed2 0x268c3be894907d2) (w 0x1dcc1b087750b12 0x214243bc76d12b2 0x1da44e4836b0742 0x1dac3ba85950ef2))) (q (q (w 0x18041f489c692b3 0xdac28085150b1a 0x162429c89590ed2 0x21dc2e785af09ae) (w 0x1dbc25387750ed6 0x25644f5877e92b3 0x16cc2c487730e5a 0x1cb63b688770b9e)) (q (w 0x273a4acc85d0ef1 0x25643ba49a3894e 0x151c03683b092b3 0x81c30a49c78a92) (w 0x19e434a86a90ac2 0x133c1f783eb06a6 0x1dc43b387691346 0x1dd233cc4a70a72)))))) (q (q (q (q (q (w 0x18843bf49a393ca 0x279625084a71393 0xfa43b689eb899e 0x1dbc46f89a31292) (w 0x1dac3be87730ed2 0x151a4d1c5890e5a 0x27be26b89ed873e 0x16dc21586791369)) (q (w 0x237c3b685d30efe 0x1cb443b89a30ede 0x1cb625084d28cf3 0xf8243bc5150b1d) (w 0xdac42849a386d6 0x237c28a85f2936b 0xbda4f8c77d13aa 0xa4c4e049f3862e))) (q (q (w 0x19e427085b50b5e 0x27d6295858c8cf3 0xd124fbc36307c9 0xd415d49f98592) (w 0xbec3b249fb857a 0x234e06288d293fb 0x9e2271c19b09c5 0x6540e142798332)) (q (w 0x178e27c85e28387 0x139a2f2c4f90bc9 0x66413b44e78336 0x7ce0cb81f284ef) (w 0x7d20fbc19703ed 0x6540e441f5832e 0x9ee0cc827a8393 0x9d22f0c4f90bc1)))) (q (q (q (w 0x66413942758332 0x221e27c888684e7 0x15ba2f3c4f90bcd 0x13d4299456f89ee) (w 0x14de27a853693ff 0x14d22b9c4f70ae5 0x664446453589ea 0x247627c891c911b)) (q (w 0x7a230ec4490c39 0x13b429241e9831e 0x172627885c88a4b 0xeb21b9c34706e5) (w 0xd241d543ad8692 0x149e27685268757 0x172a294c4ed0a51 0x13c42e345cb89e2))) (q (q (w 0x9760c8825c8b8f 0x157a0dac18d0369 0x13bc2b2455f89de 0x158627785608acb) (w 0x1072210c34b0841 0xd2c20f441d8696 0x79e0c781e6883f 0x6da0dcc18d0371)) (q (w 0xd1c1b841b7831a 0x13760c984dc86e3 0x137a26dc19309b5 0x24c4ad44df8326) (w 0x96e0c8825a92b7 0x76a500c1970345 0xd244ba41db831e 0x261e1a5898692eb))))) (q (q (q (q (w 0x1231ac6350009 0x18c400246378c6e 0x1631980048c63 0x672319c6530339) (w 0x195c0ce46538caa 0x195e32c819c8cab 0xd4a0cec65b0339 0x19dc1a946598ce6)) (q (w 0x196e35b869686a7 0x1902339c6b70cf9 0x1adc32146418d6e 0x197e35b865e8c87) (w 0x18c2331c6b70cc5 0x1ae432946318d72 0x196635c86588ca7 0x1233bc6b50d31))) (q (q (w 0x1ad432a40058d6a 0x19d635a86748cab 0x195a33ec6ad0d35 0x1ab41a946578d5a) (w 0x18ee34a863a86a7 0x1942324c6950c91 0x1a5434546518d2a 0x1a4634a86908d17)) (q (w 0x278231ac6950c69 0x19bc31e46958d2a 0x192e337864a8c7b 0x1982327c66f0c9d) (w 0x19bc31b46618cde 0x6560ca80128c6f 0x4a0cfc19f0025 0x65c009419b8336)))) (q (q (q (w 0x6660cc8012832f 0x4a337c74d0025 0x1d5400946978eb2 0x1a6e38480128d33) (w 0x4a356c75d0025 0x1afc00946b58ea2 0x2e00581a28027 0x68a007c00f0345)) (q (w 0xd3426e40118022 0x136e1a684da8347 0x68a26ec34d09bd 0x13ac26d41a389d6) (w 0x137627584dc89b7 0x187226fc4f309cd 0x119434a44e789f2 0xe944d1461d88de))) (q (q (w 0x1ae609889b28d6f 0x1afe007800b0331 0x16c2384c3150681 0x218a3a6c42701a2) (w 0x147c43147518706 0x32c4ae47558a3a 0x7d418647598012 0x240e15e89028ebb)) (q (w 0x562334c6350cd1 0x1444c3495d827a 0x131621e84c49347 0x26ce2d8843f0b69) (w 0x79a4f0c23f0b01 0x15c42c64a038266 0x1994501862c940b 0x7fc1e08695114a)))))))) (q (q (q (q (q (q (q (w 0x127c029836d06ca 0xf8429e8543092e 0x1cac3b3877107c6 0x4f41844a03874a) (w 0x28261918638940f 0x19c2505c5cf13b5 0x66a506c36d06ca 0x218a507c1050206)) (q (w 0x10344f14a118a42 0x285626b853c9427 0x109a4ebc4d713ad 0x22ac0fa4a178196) (w 0x286e0e986389433 0x51a50ec40d0b65 0x4b424f4a1f8012 0x9bc08182bc9443))) (q (q (w 0x180c28482ba9447 0x289e1158342944b 0xf92514c52b0b26 0x185203fc07f06de) (w 0x166c24d436f8636 0x562515c6150d72 0xc3c1a14a2d81be 0x28c6077845a945f)) (q (w 0x127a519c0310329 0x25d251ac3e300a2 0x16dc2cf4a3786ca 0x28ee34a86a29473) (w 0x1aa251ec567138d 0x1492354c5610d2a 0x29063298a3f8d42 0x218a1b7c4ad06dd)))) (q (q (q (w 0x15f2521c55d0ab6 0x15bc3104a458aa2 0x14ac4ea4a478bb2 0x292e2db86049493) (w 0xd0a526c6150586 0x4c45154a4f862e 0xdac2804a2b895a 0x16dc2dc89c894a3)) (q (w 0x1d6606887589393 0x178a529c29d0c4d 0x92c1844a55853a 0x296615385a294af) (w 0x189a52dc3a5092d 0x15ba52ac62114aa 0xd842e989e50b12 0x1dec2678a5d8ee6))) (q (q (w 0x261a52fc77907e6 0x21441f1836d00a6 0x1dc41d28a030a86 0x27c2501c3f30e56) (w 0x68c501877709c2 0x148425186950d3a 0x1dc43b585f3099e 0xfcc3bd877d0ece)) (q (w 0x1df44ac84fb0ed2 0x1db452f83b30ef2 0x1f41f149598ed2 0x8ac49e83a5015e) (w 0x15ac1e785810eee 0x133c4f2854f07ae 0x151a530c77907e6 0x16dc5304a63878e))))) (q (q (q (q (w 0x1db43b48a5f12b2 0x10144cf834292b3 0x267e2c7858d0456 0x15b42508627061e) (w 0x29861f4858c94bf 0x297e2b68a5f099e 0x1a540d1836908b1 0x16bc0ce865b081a)) (q (w 0x77426b82d30c66 0x153c3b285410a7a 0x1dc425289e512da 0x29963bd872b0ece) (w 0x1a8427184fb0a49 0xfac20686590b5e 0x29942678497070a 0x297c1b0842b0ba6))) (q (q (w 0x17dc2f9851503aa 0x1dc43b98777074a 0x1dec3b687690ece 0x7cc2a44a5f8aea) (w 0x279431385a7135a 0xfa44f54a658942 0x1dcc27085a71292 0x274a4f5c6790b12)) (q (w 0x271c2a383af14ca 0x162433c840d13d6 0x1dec3b6877d14be 0x4cc5064a5f8ed6) (w 0x92c20682f908b2 0x79426b89b30b5e 0xc3c2a0853d06c2 0x18942a7856d0eca)))) (q (q (q (w 0x129421b89e512da 0x1d9c3b887730942 0x1d961d285b70e56 0x150c29e81ff0ac9) (w 0x19d426b86a712db 0x103c1f783eb0b5e 0x1d9424b84cf081a 0x1dfc3b38771074a)) (q (w 0x271a3b2c5b70aea 0x16244f5891514c6 0x297c2db87650eee 0x1dfc3b687690ed6) (w 0x153c50a49eb8ef6 0x28560bc84d0941b 0x25663bf89eb12b1 0x26b625089ad0c4d))) (q (q (w 0x168c161824b1205 0x116c07489c90bee 0x2dc31b49038ed6 0x150424f805714bf) (w 0x28d431b4a65874a 0x136c2d280b912ea 0x1a74481854f14ca 0x129425186950cf6)) (q (w 0xdac1b2836d0942 0xfcc22c845b099e 0x1cac3b387710ef2 0x240e3b584150ed2) (w 0xdb42528a650cf5 0x116422d849706ca 0xd843bb842b074a 0x1dcc2a7856d0ace)))))) (q (q (q (q (q (w 0x28d639587670ee2 0xb0c16c89af08b5 0x29544e4844d0bee 0x28d42ca84a113ca) (w 0x1dbc3b4877d082a 0x125c1ec84ce935f 0x240c4d789c988b2 0x1da43b7876b082a)) (q (w 0x7c1b949af8efa 0xfcc1f1885106e7 0x17cc0ea852493cb 0x25b426c85970bee) (w 0x196433a86a10d4e 0x25b61d28a5b0826 0x27224d7c9af0efd 0x26bc4ac4a67882a))) (q (q (w 0x1a024acc76d0ede 0x106c028801f0c6e 0x127442883e313ca 0xd8220dc3f3092e) (w 0x189c340c4bb097a 0x274e4e98546935f 0x29a633c84e1081a 0x279442884fd0af9)) (q (w 0x237c4ac44fd8a7a 0x11844e749598ede 0x1aaa535c7790ede 0x11844814a6d8c72) (w 0x121a481c77d0ede 0x1dec52e8a6f86b6 0x1da43b78a6b1206 0x10543b549038efe)))) (q (q (q (w 0x159c3bb8a5d94b6 0xcbc3114a6b8efe 0x17cc0bc85b70e16 0xfa42c685151382) (w 0x29c63bf84d1099e 0x29c24b3c44312cd 0x11843be876f14d6 0xe944f1853c94d7)) (q (w 0xd842e9843b13c7 0x153c2c4856d0eee 0x259c2434a738ee6 0x29ac3bd8a7314eb) (w 0x2564481877f0ed2 0x105451a4a6b8eda 0x259c52a4a358ed6 0x28d62308595146a))) (q (q (w 0x128451a846113d5 0x1dbc4ac890314d6 0x240e3bf876d0ed2 0xf8c1f0867f06e5) (w 0x256623c84c70cb2 0x133c1f783eb12d9 0x27ae0bf834092db 0x148c2c181d10be9)) (q (w 0x17d428b84da83a3 0x67414082850b42 0x156c34a869d03a2 0x11d430886150aba) (w 0xfcc2dc89cf08f2 0x7442a8861083a3 0x25620e8c4a70b72 0x167c2fb8415091e))))) (q (q (q (q (w 0x67426d85bd05a6 0x148411c86950d3a 0x15f42c085170a46 0x256625184a507e6) (w 0x1cac3be81d11205 0x21fa51ac7710ece 0x1c2c373818b109e 0x134c26a84a908fa)) (q (w 0x237c4e7484f82de 0x29542a7895894d7 0x213c51a83570b2a 0x1dfc53584a107e6) (w 0x1d9c395877d03a2 0x72c0ce41d18ee2 0x217428185830b7a 0x27942aa851709b2))) (q (q (w 0x297a27ec3f309fa 0x105422d849f00a2 0x21441f1801f09fa 0x19fc46f81d1074a) (w 0x128c32c86950cf6 0x28d41bd8a6b094a 0x1d9c3b883f3109e 0x158200fc77d0e56)) (q (w 0x159c53841d18d4e 0x145449644fd8efe 0x16e42f98611109f 0x13f626783e909fa) (w 0xa140ea85590339 0x1a542f986110c2a 0x25b420985b912e2 0xfac27e877714b6)))) (q (q (q (w 0x1dc446f84cf07de 0x1de43be872b0ece 0xa4c18444fd803e 0x62c4c486e692b3) (w 0x13541f483f50d82 0x2952360c90302de 0x29943bb490386ae 0x1cac3b3854f0ace)) (q (w 0x25b448186c092db 0x11641b683650cf6 0x1dc43b5841508b6 0x12843be85950ece) (w 0x12a438584a3094a 0x1de427e84a70efe 0x271a00fc8df003e 0x2fc20f44fd86aa))) (q (q (w 0x163220fc973131e 0x163a360c38f0716 0xd12481c591072a 0xdcc1f0496d8456) (w 0xf64280437387c6 0x138427e8a6893cb 0x279e27089e689fb 0x18b424e805107cd)) (q (w 0x1174283802112ea 0x1a54452869d09ba 0x103c20b84cf07d6 0x1dd451ac36b1392) (w 0xd5c1bd89e714ab 0x1dcc29c85670b12 0x1dec39587670ee2 0x10345358779003e))))))) (q (q (q (q (q (q (w 0x297e46f876b1392 0xdb422e801b07cd 0xfbc1f5898714cb 0x12742a084cf00ae) (w 0x153c52f8777074a 0x1dac4e4872b0ee2 0x13843ba4a5f91be 0xd541bd89c7146a)) (q (w 0x1d9c3b885390cf2 0x2724206877b0e56 0x150c1b581a2946b 0x14402b8a6987ce) (w 0x229434e8a650c5a 0x133c1f783eb0d2a 0x28d43bb83a5093a 0x272420b840f14be))) (q (q (w 0x1cac3b387710ed6 0x1dda51ac8df003e 0x13842a34a5f90b6 0x17e414485c894d7) (w 0x123c4284a718be6 0x280c52f4a7388b2 0x1a743bd87750346 0xdac3b387710d2a)) (q (w 0xd4c3578a710a2a 0x1dc4539836306ca 0x128c25384a50ece 0xdec3b289f09407) (w 0x135c0d1869d0d2a 0x159c3bb83a50a7a 0x12943b387710a9e 0x1dec253877f0946)))) (q (q (q (w 0x1dac50187790eea 0x1df400f8a3511be 0x27c619789c08ecb 0x12843b28a5f8c4e) (w 0x129c3bf84a90e16 0x138451e4765946a 0x159c2a0877694e3 0xc3c4fe4a778a9e)) (q (w 0x14c53b8627135a 0xf841f383ef130e 0x1164247849114ca 0x280c3bc876506d6) (w 0x1df439587710ed6 0x129c3bf84a50942 0x7e46f801f146a 0xf82029c5d50b61))) (q (q (w 0x18da3b2c3bb076e 0xf941f080550036 0x117405d84208efb 0xfbc34a442188b2) (w 0x19d434984b891bf 0x1a4e20685ae8973 0xf941f080550759 0x26b61e580aa875b)) (q (w 0x15f42c183c10ac5 0x1db24fec5170ac7 0x18e4352401f803e 0x17dc19c86149407) (w 0x29de2db85b0946b 0xe3e289838f0a1d 0x138453583c7138d 0x29ee2d4862294f3))))) (q (q (q (q (w 0xc34185828f04ed 0xe4c1cc888e94fb 0x5060a0830a8727 0x33415e4a7f83e2) (w 0x103422c40c7818e 0x2a0e2f786149503 0x25d200fc01f0edd 0x14b42724a8586da)) (q (w 0x2a1e2b3888f138e 0x29da544c26d0575 0x3040734a7789ae 0xd02545c1290256) (w 0x1aca546c5f71226 0xb0c1a04a8f8c72 0x2a4e1f484d29523 0xfcc2694a299452))) (q (q (w 0xeb434188a4952b 0x2a6651d8526952f 0x188254dc0390385 0x2a6c2864a9d8ada) (w 0xa3413c4a9b8a1e 0x70454fc2c1057e 0x11843024aa1820a 0x1344552c2c31547)) (q (w 0xb0c1a24aa78682 0x2aae16186029553 0x2ab62578463099d 0x2abe286838d13a9) (w 0x2ac6242848306c1 0x2152559c449129d 0x253a42ac443079a 0x270255ac3570a62)))) (q (q (q (w 0xa544e04ab78bb6 0x2aee55b86009573 0x10c423485630a2a 0x1d9c3b884d309aa) (w 0xc5c1a04abd8c16 0x2b0616f8602957f 0xcac3124ac38bb6 0x9da563c5db158b)) (q (w 0x2b26183830b019a 0x2b2e319866303cd 0x117a566c26b0581 0x1de41b683f30efa) (w 0x16dc05e89db12ea 0x13ec26d859f0b4a 0x1a7433d84150e56 0x1d9c3b883a10d2a))) (q (q (w 0x180428a8504959f 0x18444ba85b70042 0x151c22f854f016e 0x2b3c3ba84e506d6) (w 0x118c4b9839f0936 0x1dc420a8a6708d2 0x14e43bd801f0e56 0x1dbc3b6877f094e)) (q (w 0x2b4e16f860495a3 0x2b56194825f0611 0x276a568cad10ed5 0x136c51c4ab7956e) (w 0x1a5428a869d0c02 0x132453983650ac6 0x1dc425284a3157a 0x13ec30585390ece)))))) (q (q (q (q (q (w 0x2adc3bc83f3082a 0x11a42318ace8ac7 0x158c533849b092e 0x1dec3b6801f082a) (w 0x158e568876f0a72 0x1daa51cc9f10c49 0x16dc51c45638ac6 0x19ec3be80b90b46)) (q (w 0x116422f84c708d2 0x1d9c3b8841506d6 0x128c25284a10e56 0x1dbc3b584a90e16) (w 0x1dd43bd876d15a2 0x14544474a398ac6 0xfa41f985050ef2 0x19ec4ba877d0042))) (q (q (w 0x11a423180b70742 0x299c24d849708be 0x1d9c3b8841506d6 0x1dac3bd876d0e56) (w 0x2b442b187751472 0x135c2a445638ede 0x2ade26b89c69473 0x129c3bb8a5d0ef5)) (q (w 0x158c3b7877f0eda 0x12a452f870a94bb 0xdfc20d4a5f8942 0x297c52d89cf082a) (w 0xfcc428857d0a9e 0x1d9c27d852b0ef2 0x1dbc1d2801f0e56 0x158c3bb851514ba)))) (q (q (q (w 0x1daa20dc77b0eda 0x1dd426c850106d6 0x158c3bb877b0836 0x2aec52e441b8a2a) (w 0x1daa20dc41b003e 0x106c230877b14ce 0xafa2b1c76d094e 0xc4c3194a5d8a12)) (q (w 0x1c2c4f8862a94bf 0x15f425084a90a9e 0x14ac3bc83f3139e 0x11843b685150bf6) (w 0x7c2b1877f0836 0xfcc44787789577 0xfa42c94abd87d2 0x2b4601b896a959f))) (q (q (w 0x1dfc55d8ac31381 0x2aba56bc01f0ac6 0x4b40b64ad989be 0x1f456ec0e915b7) (w 0xf8c22d849f02de 0x267c1b04adf89aa 0x159c3138967061e 0x1dce25087730726)) (q (w 0xd944cfc0f112e9 0x2b7c539845b06da 0x299c25187730ef2 0x1dc455e876b082a) (w 0x11843bd876d0e56 0x2aec2b1877f0836 0x2aec56c8ad70ec6 0x26522b1c76f0836))))) (q (q (q (q (w 0x1dd43b58763882a 0x1dec3b684610ac6 0x1384557441b8836 0x1dce1f485908ac7) (w 0x25ea533c5d115a5 0x1626297858914f2 0x12a431289f10e15 0x153c311470b8942)) (q (w 0x26ae4f889aa9577 0xc224f8c2e10c09 0xfac4d14abd84da 0x29944c783e707de) (w 0x1ddc1b583a5099e 0xe6429586790eea 0x106c00f872b0ee2 0x272420689cf0ef2))) (q (q (w 0x11843b784a70ed6 0x158c1bd8a549347 0x1d9c3b885390cf2 0x103420d85950e56) (w 0x2956230876f1392 0x15c028869d14d1 0xfbc1f589870d2a 0xe942678a65131e)) (q (w 0x103c4d18a550eee 0x1dc4253876b1392 0x106c2ca872b0ece 0x29124d1c4610ede) (w 0x2a042d749c987e6 0x29163ba84e306d6 0x29a62e882670b65 0x268e3bf89a30ed9)))) (q (q (q (w 0x19e43ba840d1329 0x1dac23083990b12 0x1dbc5398a548b13 0x158c3ba836b08c2) (w 0x106c00f89a30b12 0x24543bc45638ed6 0x162452a85630942 0x106c4d1801f0b9a)) (q (w 0x273a2b1c76d0ed6 0x1dbc29587790e16 0x268c00f85cd08c2 0x24b44f145898836) (w 0x273c20683e90ef2 0x11843b78a5b099e 0x106c4d1801f0b9a 0x1c2c2c485630eee))) (q (q (w 0x268c00f85cd0ede 0x11843b58a450836 0x106c4d1801f0b9a 0x13f22b1c76d0ac6) (w 0x27242be87770a9e 0x1454295877907e6 0x1dbc253841b003e 0x138c3498a5a89fb)) (q (w 0xcec26945898eee 0x274a349c3f30b06 0x169e33c840d0b4e 0x106c00f85d11381) (w 0x118c1d086948cf3 0x103422c849708d2 0x14e426e85af0d3a 0x19c2385c4d70b2a))))))))) (q (q (q (q (q (q (q (q (w 0xfbc1f58051003a 0x263c1f3840f082e 0x129c1d28a5b0d6e 0x14c42d3492d86d6) (w 0x169c34987788b4f 0x16dc30886150a9e 0x141449687770e16 0x13f43ba836b0a02)) (q (w 0x1cac3b387710a2a 0x1dbc253801f0836 0x158c300801e89fb 0xab227ec4fd0cf2) (w 0x13f43b545a78496 0x2aea27ec76d0efe 0xfcc269857d1356 0x173430085150ede))) (q (q (w 0x7c27e841b0ac6 0x1de429585888cf3 0x158c2e686010cf2 0x162600f84fd0836) (w 0x1a4e2b38ab90c45 0x1de434985890ed9 0x13f42e686050cf2 0x162600f841b0ac6)) (q (w 0x16242508ab90c49 0x158c27e85cd0c0a 0x16ba00fc01f0836 0x13f626b841b8e9a) (w 0xaba2b1c0b70c69 0x2adc280458981e2 0x137432d86328cf3 0x1c2e18d8a2a8d27)))) (q (q (q (w 0x23ca395c56906c1 0x15ec1a2474d8646 0x1db629581c68af7 0x167c2d282830b95) (w 0x28c23b8c4db0507 0xb8454d477588da 0x291c1b047778c0e 0x116401183708ef3)) (q (w 0xe4c53a437188b6 0x196433f477f8ace 0x24b61ab84c08cff 0x268e11c823d0c71) (w 0x147e28f81ab0a05 0x26ae34a86b10b8d 0x171a4e0c3c7128d 0x2f431649c9951e))) (q (q (w 0xe4c4b3836093a7 0xd5453743938ace 0x278e147827292cf 0x1dda515c2710619) (w 0x92c2d247778a56 0x291616189309463 0x150a4e9c05113a5 0xfa426a4a4783ca)) (q (w 0x29be0d1854294ab 0x15ba539c2d30c71 0x15ec2fc4a7586b6 0x105422d457b89aa) (w 0x2ade20a84589503 0x1da255cc33d0bf1 0x2204184401f803e 0x2b4e30c86009577))))) (q (q (q (q (w 0x1812333c66704b9 0x176c3124ad78bb6 0x2b7e2ea862495b3 0x1632570c5d50c45) (w 0x1882571c36107a6 0x17ee2b6858d0bf6 0x1792572c2990c45 0x135c2814ae7888a)) (q (w 0x2bae0eb853e95d3 0x160a576c1310935 0x13844ec4aef8a2a 0xd4065819495e3) (w 0x89c0df84e295e7 0xcb43864af583da 0x2bde25384a90f36 0x85257cc1390e61))) (q (q (w 0xc541a14afb83ae 0x2bfe16c879895fb 0x1532580c1ed0619 0x75c1124b0389c2) (w 0x2be609d8af8960b 0x1342583c1f10619 0xb641a04b0988fa 0xb4c18f83409617)) (q (w 0xd041448614961b 0x8bc3194b0f863e 0xef42b24b11845a 0x2c562548a149627) (w 0x2c5e18882d10681 0x672460c4051181 0xc3258cc22d045e 0x2c761858b1b851e)))) (q (q (q (w 0x1e3c008800f0e61 0x2c8616b8638963f 0x2c8e018821f0385 0x2c7a592c4a90935) (w 0x5fc3744b1f8016 0x111421d85ae964f 0x2cae04782269653 0x17ca596c1ed0615)) (q (w 0x162c1134b2f8b72 0x10ec2134b318a12 0x2cd614786249667 0x172259bc1f70451) (w 0xf241d84a8f951e 0x123259cc54d0a92 0x2c7a245c48b06ae 0x9c4184448d8f1e))) (q (q (w 0x260e4c180aa963f 0x2cee0ad80c302bd 0x2cf613385d10b61 0x2cfe18580cd060d) (w 0x1802472c13111c9 0x9542d04ab39566 0x253e4ff894e9683 0x9da5a1c54f0a7d)) (q (w 0x254c2d24b458526 0x2d262a78580968f 0x6941144b4b8a96 0x2d3e1478334969b) (w 0x9ca5a8c0c90331 0x2d4e2da85af0526 0x2d561148069166d 0xafa5abc1eb14f9)))))) (q (q (q (q (q (w 0x6541144b59837a 0x70c2894b5b832e 0x2d7e0bf86f296bb 0xd0a5b0c1e10425) (w 0x4925b1c31502ea 0x135c2a14b6581aa 0x2da60f9854c96cf 0x92c12a830d0f3d)) (q (w 0x2db61cc851096d7 0x23ca5b7c2350425 0x13025b8c1b10352 0x18943118b7387a6) (w 0x2dde12a85a296eb 0x20aa4a9c1d712a5 0x9541564b7991b2 0x2df611a89f896f7))) (q (q (w 0x2dfe1a684eb11e5 0xab45c0c20b05ed 0xc401985129707 0x1c00681068067) (w 0x2e1e239885e970b 0x2d425c4c1d71231 0x2e2e15f82bb020a 0x204a5c6c1af1019)) (q (w 0x14ac2874b8f8b66 0x93418c82f69723 0x3e407e87428633 0x1cae46e872a9727) (w 0x2e5659485cd0835 0x180414684f50d7d 0x16bc0688b950c0a 0x15325cac5cd0b62)))) (q (q (q (w 0x106a1e4c5490792 0xdac1f24b979652 0x2e6e1fb85829733 0x1afa5c6cb8d0f15) (w 0x16c40688605051a 0x16bc5cb860109ea 0x1c1bc8b5c972f 0xf8a5cec3b116bb)) (q (w 0x8d42bf4b9f87e6 0x79c31a86649743 0x3c005869683cf 0x2c39a4665904e) (w 0x88a5d1c7a9001e 0x3c0058197032a 0x88c0318a32974b 0x445d14063844a))) (q (q (w 0x2e8e0a2830a9467 0x2e925d3cb3f00c5 0x2e9c1854ba58022 0x188c22485e2974f) (w 0x26cc4434ba98c4e 0xf3c2b848878b62 0x48a5d5c58f0b26 0x2540cf4bad88c2)) (q (w 0xe3c1bc4baf8126 0x2ece27085129763 0xc1a5dac4e10a1d 0x33c2d94bb7852a) (w 0x2eee1b185129773 0x16cc5dec43d084d 0x178a5e0c625177f 0xa345db492f925e))))) (q (q (q (q (w 0x178649785e0976f 0x24be1fa84010fb5 0x2f0e25384a90e51 0x1e940a281430e8d) (w 0x2f1e0ca82c0978b 0x2f26402847d0de5 0x1c3a5e5c28d0581 0x1c325e6c7a50952)) (q (w 0x159c2c74bcf8952 0x18e434f81a297a3 0x2f561d283e097a7 0x25404880930025) (w 0x23bc13b830897af 0x1c5c25b880697b3 0x24d43ee4bdb9786 0x2f762e68622926b))) (q (q (w 0x2a405883d100f5 0xe9c1d0898687a3 0x2f861e9856e97bf 0x2f8e0a180f902d9) (w 0x5540ac83d500f1 0x2f9e0f68b3897cb 0x28725f4c1ed0a99 0x13d44ea4a1d8b6e)) (q (w 0x2f6c4704beb86b2 0x2c7e5dc8b1e91c3 0x2ee63118be10c49 0x2f8601981bf044d) (w 0xf3c1ca85850811 0xbc01a82268b0b 0x13025f7cb5117db 0x2fc62248681079a)))) (q (q (q (w 0x180c30283990a65 0xe2400b803e8a67 0x5c31d819c802f 0x5e04d809d03fa) (w 0xc2204dc35b0815 0xa4c14e898d00d2 0x89c03281f683fb 0x2fce28b857e8817)) (q (w 0x16a42724bf5846a 0xe2400c803e97ef 0xfd404e84d507ca 0x159c52989148033) (w 0x188c5f88626807f 0x294e295858e8713 0x8925f8c3a507c5 0xcac3114bf980fa))) (q (q (w 0x159c3114bfb8bb6 0x2ffe1d2849c97fb 0x1892600c40706c1 0x78429f4c03865e) (w 0x301e2508626980b 0x141a4fcc17f13f1 0x11cc37a4c0989b2 0x11b440a4c0b88d6)) (q (w 0x1bc2606cc0b0e06 0x9e2607c7e508fa 0x304614985ab01a2 0xe544ff858b0449) (w 0x303460787f28b17 0x1bbc23687cc9827 0x305e14982ba982b 0x3066407846d0df9))))))) (q (q (q (q (q (q (w 0x306e380846d1025 0x9e2032c0650445 0x307615f82bb0192 0x89a445c1ef1115) (w 0xf5c03c406580ca 0x57c313805d183f 0x11143954c2182b2 0x1cae3038bab0c06)) (q (w 0xc22611c09311a9 0x304a612c14304ca 0x2e92613c4610c0e 0x12243004c2989e6) (w 0xd6427c835f09ea 0xc2c0f58b509857 0xd9454c4c2d8612 0x26ea54cc4ed068e))) (q (q (w 0x263251ac4a7146a 0x24a42c04c2f83da 0xfcc4e78c318942 0x30d62b586269867) (w 0xd8261bc06100f5 0x3740954c398bba 0x30f62ef83609877 0xc5461fc1790685)) (q (w 0x2ac41718c3a9883 0x3e407e87309887 0xd541ad8488988b 0x302e6058c0e988f) (w 0x1afa607c0ff1889 0xd6455a46bf8022 0x2ad60c98b7e86b3 0x26aa550c0091541)))) (q (q (q (w 0x63c0f349ab89e2 0x14ce46c853283cf 0x2a625bfc1791371 0x6846214a9986d6) (w 0x290e2778a429887 0x1d525b8c18d16e1 0x9c458f475589da 0x2d5e0068b56963f)) (q (w 0x2c2a543c355150d 0x1ea45194b0b82fe 0x26cc2f385b09467 0x31160dd8a9e8bcf) (w 0x1e52624c40f12e9 0x13844e14c4b8ace 0x81c43149c390b6 0x313e26c8502989b))) (q (q (w 0x72250fc007143d 0x6d201cc0390a16 0xfd436f450b804a 0xfd43894c518fc2) (w 0x102c1114c538d7a 0x31561aa85708817 0x98262bc36b0a09 0xf141d84c598206)) (q (w 0x317614782bc98b7 0x317e1ae84f7138d 0x13dc2c74c6189e6 0xdac41c4c6389ea) (w 0x315429a4c658fc2 0x116424784ce8a6b 0x319e0de853298ab 0x18a634c0cf0b69))))) (q (q (q (q (w 0xe3c29b4c6b80d2 0x31640084c6d8a1e 0x894034816c98df 0x131420d4c718126) (w 0x7ce03681f298e7 0x31de2a48c758a8e 0x7ce45b81f314d5 0x2e2a293ca030a4d)) (q (w 0x6ec0ca4a03832a 0x4145ad4c799716 0xa743014c7b8206 0x1b3c1fb87d098fb) (w 0x180c14982bc98ff 0x174463382ba9903 0xf242b94c6784c6 0x445ad4c838a92))) (q (q (w 0x3c00886ac990b 0x32264158c878016 0x1f925d8cbb10a25 0x204c645c7f71502) (w 0x1fc42dc87f4991b 0x16341eb8a04991f 0x34c21d8126940b 0x7b45d340d981b2)) (q (w 0x32461ce804a824f 0x221a649c5450b1d 0x10542cf4c9584da 0x209c2dc882e992f) (w 0x16e43324c999056 0x3c00886ad112a 0x66a64ccc990016 0x13cc005800f0022)))) (q (q (q (w 0x327612f86be9937 0x2b2a64fc0110329 0x16e0c7805b03f6 0xa82336c6570cd9) (w 0x17d221fc441087e 0x9041124acb8a2e 0x328e04782289943 0x9b454480350579)) (q (w 0x32964d1867a9513 0x2ee45d48a750bc5 0x110c3024a758532 0xbc15f4ca78bb2) (w 0x97c2f2402f8062 0x19c4344ca984da 0x14d629a8baa9957 0xaf2656c1bd0575))) (q (q (w 0x287430a4caf993a 0xaba658c49b143b 0x2edc64d4cb384aa 0x32de16f8c9a996b) (w 0x1b9265cc32b0611 0x1b9265dc103020a 0x2c37c800f0022 0x2c35a4cbd8df2)) (q (w 0x32fe40f8011001e 0x44007800b0e75 0x6bc3c24cc18faa 0x14ac54d4cc38fae) (w 0x331e2e68602998b 0x1eac3d187630f41 0x28ee51d85289993 0x332e3e883a50fed)))))) (q (q (q (q (q (w 0x88a666c1af16f5 0x1c02667c1a503ae 0x1d0a584c8131612 0x334634d87470952) (w 0x3c008800b0e8d 0x56402e807899a7 0x7dc112407982be 0x335e003803119ab)) (q (w 0x334a66cc00f0025 0x2c3374cd39016 0x206e40d800f0022 0x8a2332c0110cc9) (w 0x99c0294cdb812a 0x337e11a834299bb 0x2dc670c2530565 0xf5e1eb857299c7))) (q (q (w 0x13c40e682890339 0x205c2ea881299cb 0x7f442c819499cf 0xaec15e8035053a) (w 0x204a674c2930532 0x304c42f4ceb8ba2 0x16dc40a80ff0dea 0x217e14c8293057a)) (q (w 0xd840aa83d502b1 0x309c1b7852f0e32 0x58c0b387f7191a 0x17442ee881701fe) (w 0x33a43d2885f0bb6 0x202c15e89c501d2 0xa7c14e82930b6e 0x564470436f8532)))) (q (q (q (w 0x205c18b86150942 0x204c4508cb287ab 0x59c1ea85d50bb6 0xa7c14e85b702c6) (w 0xf56074836f0f16 0x217e3c588a1055d 0xf543d281670611 0x12fa1eac29d0526)) (q (w 0x33b60ac815500ee 0x1492677c25519d5 0x22842fb85f5070e 0x14ac3954cf1902a) (w 0x33c42ed8cf394a6 0x18e4408880d0d4a 0x72c1168235035e 0x202c10a82190456))) (q (q (w 0x16dc13e87451012 0xdbc3c5876f0532 0xacc67788a099e3 0x33aa677c78b0562) (w 0x94c26d885f0b42 0x67431c86350d3e 0x1ef40ef81e103b2 0x16dc13e87451012)) (q (w 0x33bc0d781ad034e 0x9544f9485f8f16 0x174440b881319d7 0x22146734cf58bb6) (w 0x83c67a88a11966 0x1dbc677885f19e2 0x304a42fc36f0f16 0x83c1a2816f024a))))) (q (q (q (q (w 0x33c42fb84610562 0xa7c2db88151142 0xdbc3c5876f0532 0x1e944c681d707aa) (w 0x4f438c4ce790be 0x83c19f8cef864a 0x15742bf4cf58562 0x1a7c40885150c72)) (q (w 0x135c26d8cc50a1e 0x6bc152880d0b42 0x1d144048213034a 0x33de3c5876f04fa) (w 0x184c35583c10ac1 0x8d419b86390c2a 0x33d41638cf7045a 0x174440b881319e2))) (q (q (w 0x7d429c8ce70bb6 0x7f44c6830903ae 0x1d14404885f0f4a 0xa7414985b704fa) (w 0x7f61b7878b0ede 0x5bc0c2897d0e31 0x17dc2308c13024a 0x175440a88a1102e)) (q (w 0xa6414f85b70ba2 0x1b3a2b0c36f07aa 0x33c409080410102 0xc240eb8161178a) (w 0x168c12a87a5131a 0x1f4407784150dea 0x1fdc2b088130fca 0xdbc3c583d503fa)))) (q (q (q (w 0xa7414985b70ede 0x1c620fec299053e 0xf560c2836f96c6 0x2dea2b0c41516ed) (w 0x2a8a27fc5f509fe 0x13d4300485f8b6e 0xe944184b7789f2 0x339e1f283e306d6)) (q (w 0x3282678c2e31981 0x3f40b64cf58122 0x16e42e2869299ef 0x1a4e30a8617040a) (w 0x6742f782050c25 0x132434a8b0d0682 0x11e423a86930966 0x17be2578694840b))) (q (q (w 0x3132349c31f1411 0x28262c1857f07f2 0x313623a84790d29 0xa2c2e489a30d65) (w 0xd042fc85f508ea 0x13542a98c4c99f3 0x132c4a1457d8afa 0x251418b8a4f189b)) (q (w 0x12cc257867a99f7 0x33fe23c89b099fb 0xafa2f7c4b30bdd 0x2f4a680c1c10202) (w 0xd025e9c5b90b8a 0xe142f94d039136 0x341e0de8c6c9a0b 0x84c10a801d0371)))))))) (q (q (q (q (q (q (q (w 0xc4c1888b208373 0x2c8611a834310e6 0xc2a684c3230a4d 0x197c0dc4d0b827a) (w 0x10dc42e4d0d8c66 0x11d432f84d10372 0x2c84189867b0c66 0xb5c169834303c2)) (q (w 0x323c5a041b990e6 0x3fc5ac4b418fe2 0x273428585029a1f 0x197c0db450b8a2e) (w 0x7bc1124d118c66 0x235268ac0671a27 0x129c26948d58116 0xce0198bb09a2f))) (q (q (w 0x33f4541ca8309a1 0x2c341a08cff0c72 0x2a0e5418340961b 0x180a68cc1bb1125) (w 0x19540e84d1b8a56 0x3476115888483a3 0x2e6a475c51511d5 0x222c5794d1f847e)) (q (w 0x244271822702da 0x153c36585b10b66 0x5bc0c0812d0b6e 0xd0465886150c2e) (w 0x1f8c3f2822b094e 0x2bce3d08317110a 0x14544b989e5099d 0x180c26b840d08c2)))) (q (q (q (w 0x16dc2d885b30c0a 0x1f343f284a70c2a 0x2bcc161889b0fc6 0x27963d083170fd6) (w 0x2bce07c813902d9 0x34862da89b3084d 0x28762538a1d12e5 0x348427087ed074a)) (q (w 0x1b2c38a809115e6 0x6040bc86f11a47 0xc5c1a0816f02fe 0x34963f187e50f9a) (w 0xc5c5148a950fdd 0x5e46914a29894e 0x1bc4514816f0302 0x1f94692889b0592))) (q (q (w 0x1e1c4f287e30f9a 0x134a4f2c7a1062e 0x8ac1124d2387ea 0x34964f98a4f03ae) (w 0x129c26983f50d95 0x1f343f187e50122 0x1e1c3f882551a4a 0x3f40e44d278f42)) (q (w 0x1b2c048816d0452 0x75c0bf81810de2 0xbe44f987e5025a 0x1e843c38255062e) (w 0x349e3f88d2702de 0x8a407481a50565 0x1b2c0488d2982da 0x1fcc514816f0302))))) (q (q (q (q (w 0x4b40eb84a7120a 0x27cc3e687e30fca 0x1fc412a8d2705f2 0x1e8418b878713ca) (w 0x28a642f861493cb 0xef41c184391355 0x185c269814b0c2a 0x135221cc4b709a2)) (q (w 0x1f8a4d5c7e51826 0x282c1b04d27895a 0x261420284071562 0x10e658784389417) (w 0x18541c1843308fd 0xe9425389bb07c6 0x34943e687e300fa 0x674331869103d2))) (q (q (w 0xb2c16382c50c66 0x27cc0fc80570682 0x1cf43f38a4f05f2 0x42418b824b0412) (w 0xb244f546918f0e 0xc5c3c386910de2 0x1a463d089e50fca 0x27cc09681d71a51)) (q (w 0x1b2c048831705f2 0x92c3c387a10302 0x1f94348816f13ca 0x2796197873e8d23) (w 0x164a47ac5b711e9 0x3292692c39d072e 0xac47e4ca587f2 0xa5414d81250242)))) (q (q (q (w 0x34b601881c89a57 0x2b7e4f28adf0e7d 0x172a697c4a915d9 0x197c319442f885e) (w 0x34ce2ed873e9a63 0x344269ac4a509a5 0x220c65980210396 0x13fc188831304aa)) (q (w 0x1f9c3f9889b1216 0x1fc412a85a10e7a 0x2ac430344ff8f0e 0x307e0c58c1e9a23) (w 0xa4c0ac815d0c56 0x9d400680cd018a 0x307c0ae427b84f6 0x3406680c502b2))) (q (q (w 0x189c2d48c1116a6 0x18920aec27b0c4a 0x226c13dc5cd13ca 0x1fc434887f50682) (w 0x30463d0878704aa 0xe94159802307cd 0x88c3e6807d034a 0x198c31681e9044a)) (q (w 0xb140eb81f90c66 0x4cc1a082f7058e 0x289c1a182f9026a 0x1cf43f387b90fc6) (w 0x304410487870f42 0x7e60c087e483d3 0x564331c12d05f1 0x5fc3f24a2781ba)))))) (q (q (q (q (q (w 0x9545138c118de2 0x2b7c3f889e50e7e 0x3a40b64a2782de 0x1fd451381e895bf) (w 0x7a63d087870d22 0x34d2513c1d705ed 0x18e433d8c1f87d6 0x11e423a85f503a6)) (q (w 0x1fcc44d890b0bee 0x1cf43f387b904f6 0x1e8418883130f0e 0x18942db87e50fc6) (w 0x1fd43e681e9061e 0x34cc27f427b8d22 0x82431285b704f6 0x7a418786910fea))) (q (q (w 0x4d417e427b8f42 0x27c14c812089ff 0x5640af862502ce 0x5bc608873f01ba) (w 0x30a269ac1f90d96 0x1fc2614cd210baa 0x6946148d3796f6 0x5745798625044e)) (q (w 0x1e8434887f50f0e 0x1b2c0488d351822 0x9ec0b781f90672 0x1a443fa81e9061e) (w 0x9ee57e871483d3 0x304611587a103d2 0x3044614c1790fc9 0xbda608c1e90e2a)))) (q (q (q (w 0x1892667cb7b199e 0xc546814d358b9a 0x346c0e44d3982f2 0x102c1988cd7052a) (w 0x1fc266bc5cd122a 0x34e466b8d3b924a 0xc5434887f50f0e 0x7a44b48c110e2a)) (q (w 0x34ea608c7e50f42 0x1fbc69c8c111a6a 0x1f942548179152a 0xc543e687e312d2) (w 0x1e1c3d081e90e2a 0xd120f4c6910fea 0x153c5724c1183f2 0x304c02385811876))) (q (q (w 0x1fbc4e783f308c2 0x61c12089e50e7e 0x1f941158c110d96 0x127417a854095cb) (w 0x1fb40d283a51106 0x240c2a785670816 0x2b7c1584cd78f42 0x89c05481a502a6)) (q (w 0x7e43658091008e 0xfcc60984d3030a 0x2b9466b87ef139e 0x1f9425087e90d02) (w 0x34e438a4ae58fe6 0x1fd43c3889b15ca 0x1f943e681e90d22 0x3042572c7a10fc6))))) (q (q (q (q (w 0x1cfc36585db1556 0x2aae11585310482 0x1cfc2ed8b490c45 0xfcc3f7822b13ca) (w 0x1fa43408aab0fde 0x2aac62087149557 0x2b4c4814aab8456 0x1cfa569c53111ba)) (q (w 0x1b2c37880471886 0x134c0b781f902fe 0x12f456987ef07e6 0x304625087e90d02) (w 0x10d41df82030ea1 0x134c26882c7058a 0xd041a1814b029a 0x1c544b4831502f2))) (q (q (w 0x1f945728aab1822 0x1ee40f484a10f9a 0x1e1c3d0873d0fce 0x134a0a6c6910fea) (w 0x1cac52941e98952 0x1fac3f487ef117e 0xefe11a8a4e8407 0x22dc5cb854f0c5d)) (q (w 0x141c0f084dc886b 0x3dc00d80230432 0x94c588865b0c86 0xab41588b7b049a) (w 0x10144e3462f835e 0x185c2a785910d23 0x1d4627087e3094e 0x1fc45a0820512e1)))) (q (q (q (w 0x1f9c3dc85390ea2 0x8ac3f283170e7a 0x8163f587f5110a 0x68c3e6898b0fc5) (w 0xc6412a8b110cb6 0x8143f681e113e6 0x18bc11986cb045e 0x1cf418b87e513d6)) (q (w 0x221411a87ef0fce 0x1dac3f9889b0fea 0x8163d08787029a 0x140c4dd83870a51) (w 0x17a42ca84dd0fc6 0xf941f785288ea3 0x83407b80230a0a 0x24944f982b319c6))) (q (q (w 0x1a943a887f104aa 0x2c4431c865b0c86 0x8bc11682c50592 0x1cf43f38a4f0682) (w 0x1d460d785e9062e 0x1f8c129813305f1 0x76404286330c5a 0x85c16382c503be)) (q (w 0x1f9c3dc88850426 0x2aae0d783170e7a 0x5fc555833d0c5d 0x1d42555c73d0fce) (w 0x1f345558a4f046a 0x1f323a8c7eb0a72 0x2c44028862d010a 0xc6417d821904a6))))))) (q (q (q (q (q (q (w 0x1fb40f0821313e6 0x1cf43f387b90ea2 0x1d463f581af062e 0x140c28383810a51) (w 0x94c67182f89557 0x8d4161820295cb 0xc5c52783410456 0x10144fa4b418fea)) (q (w 0x22fc3038ab10ad2 0x304627d87e90fde 0xe0426784a70759 0x18e429384610d0a) (w 0x14542ae855b0c0e 0x30441f985830b02 0x221416182c7058a 0x13ec2f4873d0fce))) (q (q (w 0xb8c39f43818a72 0xe0411582350406 0x1b2c0bf86f10f9a 0x1d4427d8b410302) (w 0xa9410942038fea 0x30121c0c9f3110a 0x196c52981a30a9e 0x8ac11a8b110fde)) (q (w 0x27cc18c82550702 0x1f9c10187ed03c2 0x1fd43a884fb0e7a 0x1e1c3d087e5040a) (w 0x10d2101c14d0ed6 0x161c54d420589c2 0xab20f9c4e103e6 0x184a21ac2cd034e)))) (q (q (q (w 0x133a3a8cc0514ee 0x1f40b64a7788f2 0x335e0f082f69683 0x85c159807d15bd) (w 0x34e62a78a5299c7 0x226c585862f067d 0x1f9439e87e70fe6 0x27ac3174d3b8f0e)) (q (w 0x135c5ca4d3d867e 0x173430185150a06 0x1fba69fc787035e 0x8ac11a851517a2) (w 0x6c01182170a0a 0x77c0ec819d0c6a 0x335c17b82b30fda 0xb1469f87f104aa))) (q (q (w 0x2b9469e82c3058e 0x1f9439e87e70f72 0x1e8469d8787035e 0x34ee101814d0ed6) (w 0x7843f68567116d 0x3dc00d821903ae 0x9343f7819d0c92 0xac411a822f045a)) (q (w 0x2b94585833f1106 0x1e1c3d0873d0fce 0x1f94101814d0ed6 0x2b963c387a11a6e) (w 0x23c469bc1350fc5 0x8b410582f705f6 0x1cf43f387b9067e 0x1e1c0d381ad0f42))))) (q (q (q (q (w 0xcfa69ec14d0ed6 0x34f45724d3f8416 0x34ec3f9889b0fd6 0x8d452987ee95cb) (w 0x14fc109854f0456 0x135c27087ed03c2 0x15b41b04d41972a 0x35066a087ea9a87)) (q (w 0x2ac43f6856b116d 0x19743788cd703ae 0xb0c16482a505ee 0x35043c387e91a7a) (w 0x5343b582030fd6 0x10bc2d248b78f42 0x1acc26d842f8b42 0xb1431986390cb6))) (q (q (w 0x34fc1564d3d858e 0x335c17b81d91a7a 0x1f9c45b87f104aa 0x1dac3c387a10e7a) (w 0x17a4101860b029a 0x34fe2708b94916f 0x22de69d88b715c9 0x23e44d284370b91)) (q (w 0x18e4359862f08fa 0x2dec1778213045e 0xc4418981af1106 0x23c404187cc8c5f) (w 0x864109801b045e 0x1ee444182b105de 0x23e6189873d0fce 0x13842d888f50a1d)))) (q (q (q (w 0x159411a887a91eb 0x150c29f83b900aa 0xbbc47888f50fda 0x18e435587b90496) (w 0xc4439e83130fce 0x17e40ae8c1295cb 0x143c1c785150d02 0xc3c3f484e111ea)) (q (w 0x1e8445b83150e2a 0x576101889b0fe6 0x150c17e80590ac5 0xabc0ae87ed03c2) (w 0x18cc32d81a315ca 0x6940d681a7033a 0xc44189859511f2 0x1fcc44d862f0fd6))) (q (q (w 0x80c30587e5116e 0x1e843c3814d0ed6 0x5763dc87e70e7a 0x107431a81df09fd) (w 0x16842d285bb0176 0x2c4c2a0441d8d16 0x5fc02c89ab16fa 0x2dc07b86350212)) (q (w 0x107426d81e105fa 0x18e4324865b0d56 0x10d40d6819d0c66 0x1fc412a82af16f6) (w 0x1f9c3dc862f02ba 0x5343b587870e7a 0xc4c3f282030c16 0x1fcc3d088b70622)))))) (q (q (q (q (w 0x27e437840599136 0x180411a80f79562 0x140c2b385150fde 0x12f420d84d709c6) (w 0x17345ee8d350976 0x6bc27d87e50fd2 0x1f8c21b849a82bb 0x18d405d85a30b96)) (q (w 0x1acc0ef82f30036 0x67431c8213042e 0x2dec15982c7066e 0x6bc0ae87f104aa) (w 0x182c39e87e70f72 0x1c541888313061e 0x1fb200dc5e9062a 0x106c26b84e1180a))) (q (q (w 0x2f7469a854f0976 0x34f205dc7eb0b9a 0xc4c156833716c2 0x4cc3f1415d84aa) (w 0x78417e8d370c6a 0x196c359842f09b6 0x69c0ce86330c72 0x1fc412a815d035a)) (q (w 0x1f9c3dc801b0176 0xc4c187860b0e7a 0x17a418a87150622 0x1e1c3d088b700b2) (w 0x6e101814d0ed6 0xd5c1ad84c50ef1 0x5360ec821280b3 0x16420aec0d104e5)))) (q (q (q (w 0x135c48842038ace 0x1fb42b3890f0c46 0x9ce17e81d703c2 0x2bcc4458d19044d) (w 0x1b2c38a854f0122 0x5bc0fc81790c2e 0x1bc44428a830456 0x1f943d083171616)) (q (w 0x2f5c582441d8036 0x7e4125826f13e6 0x22145418a1d0456 0xc5c20e87ed074a) (w 0x129c3e6801b0f42 0x10763f987e30fca 0xee446b84fb06e5 0xfa426784790d2a))) (q (w 0x2c4458c85910ce6 0x1fbc2e185c50a9e 0x8ac11a86150c2e 0x1fa43f387b9110a) (w 0x1f9418b87f30e7a 0x9ff 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,15302295687),(7,15302295691),(8,15302295699),(9,657604719695413264),(11,9135377725378476221837874714749569226125850320910),(12,5354796319609718360676985978626062),(13,12483739734),(15,1425454),(23,101167351849095),(25,127008760971407),(28,128106460790951),(31,1139543212648267957),(41,1139544311555596466),(44,626472924476872042156656443605),(45,247610677466957843638193053736),(49,792729753094414482),(50,96768768655499),(51,129207784038539),(53,129207784136843),(60,66498447197151379519078544),(63,463914747386011655),(77,117112015749264),(93,5132066197312616961117213856063535),(99,101167351947411),(108,527418073891008798754985894024),(123,616563056342643126408736858160),(147,1058449279075877039),(160,846779545692643467),(166,265738769448411174),(168,121508115734677),(174,950361788171845811),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,99515601338502),(209,194621209362531),(218,10846928735012546469894),(219,10847144907794660253702),(220,90553272484463744277002300043414097800513733672583200),(225,100067236438150),(226,126456052433063),(227,126455515504774),(228,126456052375686),(231,891353100192596835057327996998),(232,2271899778577775211286597128749090),(237,2170465435547780508135207559380998),(243,163425616307353245215308726278),(244,436899197002973213),(249,601711705544336743432958910638),(250,128654538793098),(251,128655344099466),(252,5771632657),(254,134702322532448),(257,1139543212648169648),(258,75264598447103406402150460),(280,544997684566941737),(301,282280554095039643588122443794),(302,11289920815357093109778),(304,828762948898046099),(313,5132046373646564830917687264010266),(314,1089973376620331187),(315,1089971177462849682),(316,1089973376486105234),(317,702608824829607968),(321,112434676557185976996888658),(323,16617053857906804222971012032785301525),(396,562982392705753130),(425,14794739153262386675778),(428,9298280542513911234761),(439,702614322387746833),(440,98531217830747915955060808),(441,98531217821736868208263240),(448,4611951761045194137642),(452,9335115476167445512380),(455,127008761258150),(457,9335137998015148269772),(469,12175328513094859710474),(470,99740291233318485568880710),(479,563012079788089376),(484,129207784546474),(488,53198639723788536736989320),(490,5940540695257981255697),(491,138554573168781),(517,1053944579198673062),(525,134156727894228),(526,74962366771492578021523512),(527,836885249695074570996701364298),(528,102158438020457321854566470),(535,112434676557185976996626482),(538,544965794837422121),(540,20771621605571397517263396546982158362),(543,7859263338288086687922),(581,16644776088),(582,12215287862),(604,2515266406971510306941989988876316),(609,16913244316),(610,133605831188693),(621,194620672491619),(622,194621209395299),(623,16242262243),(625,15705358563),(626,16242229475),(627,136355885326525),(638,134156727779427),(639,614056041811999836076855722031),(645,727945317275275029472891748392),(655,544992186337779753),(658,13282160193960348811304),(659,2434149150677748454006948261855266),(660,13282196226605859799080),(665,1121530463741853880),(666,76171477306280015973630128),(667,136355549880520),(687,13429788193594314407980),(688,4280162589091381600311),(690,13429788193594314162220),(695,131957302051020),(696,138554371817676),(697,138554573168844),(701,4464621025927824343072),(702,67294621737980199399420344127730499616),(706,15906709713),(708,391843957598208019),(709,8597218681173656813710),(723,98410049232934),(739,13724918087124272185396),(740,13724936101522781667380),(741,13724936103172250435636),(752,9150688575525389566132),(753,1117027414004367540),(754,1135041812513849524),(755,9298276039463032750258),(759,122408351372412926619615298),(765,76473745654662473696542925),(782,122408203798455938494070850),(790,14351864145614343323654),(792,14499438098204019736582),(793,14315123789751604543522),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3318025),(798,3350793),(800,3186959),(801,3186967),(805,3350807),(807,3350811),(808,3318049),(809,14499591230488700059682),(810,14647165183078376472610),(811,14794739135668052885538),(812,14499591248083033849922),(813,3187043),(814,1139547611231617208),(815,3186983),(816,3350823),(817,85216178167858),(818,133056209256562),(819,14352080331592878678034),(820,11326598117525976858630),(822,11695686131284848214050),(823,1035908187906162790),(824,2028448957264014187361744988487686),(825,3187015),(826,14647165200672710262850),(827,3252579),(828,8707921660860506628166),(829,15052993570294320398402),(830,3285347),(831,12064621030353373036610),(832,1139536064882999453),(833,3187019),(836,3187027),(837,3318099),(840,8892393622247847895185),(841,15089999657227509891106),(842,14942313105852063088706),(843,1089951383434608754),(844,1080944184179867760),(845,702641815480746012),(852,2271899778577775247328590166507564),(854,1116972981198831736),(858,1053922586415644778),(859,3948067152569081397327),(860,562999985160208413),(863,15302295731),(864,132506990485703),(882,684627416971264024),(900,32439351377949),(901,563013181447299101),(917,623997044324500793413625905328),(918,121502545084448),(920,819735405792378934),(922,837749804301860922),(925,80273610948686),(927,1474646),(929,80273610948698),(931,80273610948704),(932,7822338331537795268742),(934,20771215838526198904225245767401553926),(936,601692660903840130614291816495),(938,2454431560583041301546289728946210),(940,1035943925054292115),(942,8633918497494601515146),(944,16912908412),(945,4243215057748501389391),(946,51132592922694),(950,9187564044322335940742),(952,7545932871587363591546438876299346),(953,132506990280785),(954,436896998114123801),(955,75264524642109967362801817),(958,1012659133566734209357168435218),(959,1139547061341741273),(1037,15436513382),(1063,132505110683753),(1064,508960089509019718),(1065,1117024657036886086),(1066,125359158403281),(1067,1117019159009239136),(1068,846779546229465235),(1069,1094503917638443206),(1070,544999334170386520),(1071,136901546647641),(1072,133606032556210),(1073,2028448957264014187371642338213922),(1074,66528238829623),(1075,544997684231667760),(1076,1058448728514674830),(1077,2515288693821595256373964144181282),(1078,103366643630123),(1079,828762948495417479),(1080,1094478076094898346),(1081,62126165450784),(1082,1080949679992873053),(1083,132506990280809),(1084,6752310054181652938822),(1085,481917598943272974),(1086,544988887064903712),(1087,4464621025927287406624),(1088,1094477525801844870),(1089,66524144877606),(1090,68723436617776),(1091,9298276039463032791218),(1092,109962371203209),(1094,837771247731761298),(1095,1139543212648366288),(1096,1139547611231568050),(1097,80273610948694),(1098,1134987379708313724),(1099,1040432131049119914),(1100,16980418780),(1101,136351656362041),(1102,1040432131183337622),(1103,136351656386614),(1104,136351656443961),(1105,1121496924475826326),(1106,14315123807345938333762),(1107,16980418748),(1108,16309330098),(1109,103366643826827),(1110,136347227299896),(1111,6899852479376994861102),(1112,102814740168794),(1113,1062978718233223343),(1114,1139547611231699122),(1116,9298280537558256320614),(1117,517964540790104090),(1118,1139547611231748312),(1119,1121524407836917846),(1120,1139543210634641553),(1121,1044962120432017583),(1122,1040432130981970062),(1123,1089997560506671187),(1124,138548934582331),(1125,68722698223645),(1126,1089973374874959933),(1127,544997684231585830),(1128,1053905541636317280),(1129,116560246309013),(1130,842269899086766219),(1131,9150670557827942875312),(1132,16711983288),(1133,842274297670213779),(1134,132505715417264),(1135,1002761658545695085601533558850),(1136,16912711773),(1137,138554573168849),(1138,4612167953619255418909),(1139,30789479956497),(1140,6494024117452704669832),(1141,132502963200105),(1142,103366642786347),(1143,102816753819802),(1144,16616688732438838669006218255830958086),(1145,2028404384168011861222355525255174),(1147,544998782736703544),(1149,91816133935174),(1150,119306676412550),(1151,563016481592983602),(1152,136349642858551),(1153,132506990485680),(1154,563016481593065532),(1155,463924642386993199),(1156,129207784259693),(1157,66524144861216),(1158,544997684231733304),(1159,1139543212648317098),(1161,139102985822269),(1162,1139544862318485724),(1163,136345482108983),(1164,78618302996522),(1165,517967838720778295),(1166,1117027414004408500),(1167,139102986403957),(1168,139100838338653),(1169,139104060407989),(1170,517946946456313882),(1171,486447588594638895),(1172,139102986403949),(1173,1085497268072218825),(1174,121509726724252),(1175,131947905556497),(1176,134698295296056),(1177,128100017651782),(1178,1135040155125456974),(1179,128101225529400),(1180,8892267489015641079864),(1181,1139547609688088764),(1182,131953073455153),(1183,131951059410991),(1184,91812979466262),(1185,563012083009683516),(1186,563012083009585200),(1187,1026942225639637192),(1188,74962293209726508034818248),(1189,100616455241779),(1190,1026942225236984008),(1191,5111783787408652626005325860470984),(1192,4612231017210057261081),(1193,102814672379947),(1194,136903694680169),(1195,101717040849048),(1196,1103485275349622938),(1197,129204361674891),(1198,8117414171977224265876),(1199,134156727500899),(1200,1094477526070509718),(1201,136905573728361),(1202,1094477526070542490),(1203,16644776141),(1204,85767678812187),(1205,14564253830),(1206,11878727712),(1207,1094498968359362743),(1208,563016481593032760),(1209,563003285842837578),(1210,2028466290842674116885172300431366),(1211,127007620407462),(1212,1099011915513651410),(1213,1139547611231781084),(1214,68723235094557),(1215,100063276326966),(1216,563012083009732682),(1217,62871485144761566481203340),(1218,1121528813870252208),(1219,2028466291749516060052333485178886),(1220,8892267458776856264729),(1221,481939042305957930),(1222,134702725243050),(1223,563003285842771994),(1224,563009333223628833),(1225,508966138433773641),(1226,463919145969926223),(1227,8966176068551625236614),(1228,98410049232918),(1229,693638465322098830),(1230,693638465322098827),(1231,136128068501605072126751667837006543773702),(1232,53332220174353),(1233,15089945614031377539106),(1234,53332488683545),(1235,508966138500882511),(1236,463919145969901590),(1238,62871706699349633019265160),(1239,9335115476166841434269),(1240,436897547668758560),(1241,133605831123122),(1242,4169428084752130891850),(1243,121502545149984),(1244,563003285641101341),(1245,563003285842886688),(1246,1010189298781407367250928271426),(1247,508966138030972976),(1248,1026942225639629000),(1249,1094503917638443208),(1250,1035929081647349934),(1251,129758144512204),(1252,2434178864865468816020628893401122),(1253,950360688727310483),(1254,544997684231815238),(1255,508960090381549647),(1256,1121529913046130869),(1257,117570471157442691406618630),(1258,127558852821192),(1259,127007015641187),(1260,74962256293719262832951494),(1261,1121530463808970968),(1262,134698563764284),(1263,1121529911972389045),(1264,62129655382033),(1265,851282596369686674),(1266,139100905775190),(1267,623996742166823858302160109778),(1268,1085497266327126161),(1269,53330340937753),(1270,129758144512075),(1271,129758143471691),(1272,1121530462130856089),(1273,68723436568618),(1274,1121528814205984976),(1275,109406776320014),(1276,53330005327897),(1277,101167352135815),(1278,168800160858396484364908356664655144878146),(1279,131957033582792),(1280,15302295723),(1281,828762946549137542),(1282,9298244509318241714317),(1283,103366643826845),(1284,1260133677798936866936261169511950583194779682),(1285,616567590700032066020191707281),(1286,130307362480202),(1287,124806851911818),(1288,164715443065075300034506961113725666656290),(1289,134156726853715),(1290,53332488683549),(1291,14228807831),(1292,8633923006042299809963),(1293,123616539322239865447612450),(1294,73448811145482248806547516),(1295,102265051635847),(1296,85218258731082),(1297,133603012305043),(1298,75264635322574957228515506),(1299,94012271190066),(1300,9187307279764444356668),(1301,1094477525197996179),(1302,66498779238544706291056793),(1303,12683968544),(1304,98414009008210),(1305,12483723322),(1306,4612231017760484450392),(1307,16617195862012337906097615151594356742),(1308,129758144053347),(1309,2434166482744992868098160277864488),(1310,1139543212648317132),(1311,14462751814677760114728),(1312,2271889873848535090615370251567138),(1313,2535581007851665260734022372622370),(1314,134702590533720),(1315,481939041164943371),(1316,1121528813870399688),(1317,136903694680181),(1318,9187451394952519974969),(1319,68723436552224),(1320,468430992672743503),(1321,1121528814205984944),(1322,114905475383328),(1323,103366643630131),(1324,4280162584141565976599),(1325,481935743771099215),(1326,8597223194669492920470),(1327,117269494126185788209430562),(1328,132506990739537),(1329,1062978719844114637),(1330,396364601266618375),(1331,1121529912375042229),(1332,1121529911972421813),(1333,1094504467595583690),(1334,13466573562360965169186),(1335,13060808273374600577066),(1336,9335147008513407770828),(1337,123617129618052972596756514),(1338,626472622319213125292392939705),(1339,544988887400448073),(1340,1094504467595583709),(1341,9335147005764091478195),(1342,8929066404872709161106),(1343,1058449279075721355),(1344,517963990832963606),(1345,4612231007314788188192),(1346,16617195862012337906097615703833329682),(1347,9335142504913780211913),(1348,1094477526137757831),(1349,534854176828936409132123234440),(1350,9335043359741414146080),(1351,2515308503280075497716417898545186),(1352,12415631392),(1353,114905475416096),(1354,508960090381475872),(1355,17614299407965097948433072918719152194),(1356,297137346941367964621597106216),(1357,1044962122311057582),(1358,1139544862318362829),(1359,8929061901822569136274),(1360,1089998115900416135),(1361,136905573728345),(1362,136905572950073),(1363,9187577480348923559968),(1364,12415533088),(1365,108807751488354105707266086),(1366,563003285574426704),(1367,127558852821209),(1368,1121521666105114777),(1369,76171514204269013838307544),(1370,29922832695026112912244742),(1371,517963990832963654),(1372,544992735422455841),(1373,8965964399367460831366),(1374,1094478076094898330),(1375,68723436617760),(1376,1121530463204597941),(1377,1139547610493149365),(1378,1139544860908806325),(1379,1139547609687875765),(1380,8929070911221921120426),(1381,544999334170386488),(1382,842273746773524627),(1383,132506721845329),(1384,14564253847),(1385,9335174030110232223920),(1386,842273747780214938),(1387,1139547609419415733),(1388,1139547609687883957),(1389,87970997714971),(1390,87970459901975),(1391,87971266150423),(1392,1139544312226742453),(1393,72846340947973834312122568),(1395,1135041812513890484),(1396,124801549918246),(1397,94015492808802),(1398,414381199000559645),(1399,128100688592944),(1400,614091710584585833374241325254),(1401,720662262310920334),(1402,68613440138143526198296711),(1403,57128644878783260614418486),(1404,819741454247182390),(1405,94011465785358),(1406,32438814507037),(1407,1116992766971658265),(1408,1058448728716075162),(1409,1094503917571096746),(1411,1058448728715903115),(1412,8928908745346887942176),(1414,170161290062386623195773557812551848575008),(1415,68725651185696),(1416,14315123789751940145186),(1418,53332421574685),(1419,32439150051353),(1420,14905419600110645796898),(1421,851283146058317978),(1422,102816485294234),(1423,1099011912359174291),(1424,1012671526310898960459861606432),(1425,100067437764751),(1426,436899197137166362),(1427,819738701575143457),(1428,133605831155925),(1429,792729752825897095),(1430,1058449279075868826),(1431,563016481593163864),(1432,72846377854976078946623630),(1433,14564352146),(1434,1139544860908757171),(1435,8633913992245169733770),(1436,129207784259722),(1437,8117414157133615882380),(1438,1121529913046163637),(1439,103366643761299),(1440,87971266215951),(1441,130299309342762),(1442,1103514961828012178),(1443,6899847980174138949714),(1444,130299711848496),(1445,8670879535234290417712),(1446,96218677100583),(1447,138551150141596),(1448,98416425255046),(1449,8966135548799832473746),(1450,8633913992245169840270),(1451,8929066404873044705419),(1452,1040432681274695830),(1453,788210208669253766),(1454,8523413685532976595083),(1455,83569394008097),(1457,32438814482449),(1458,65288783381671362860073107),(1459,124801751007274),(1460,8670987639222433071242),(1461,6272586602631016144947),(1462,1040450824424702118),(1463,62125561430054),(1464,2089335797133173826439968242941962),(1465,130306960687260),(1466,1139544860371943580),(1467,16711983320),(1468,15369437304),(1469,517946396499173414),(1470,508936997617008665),(1471,68725987016733),(1472,2213875028714240466983),(1473,18136064262251954406039599),(1474,100065759912075),(1475,66528238821401),(1476,94017841135663),(1477,101167352037514),(1478,1035927976296177703),(1479,1098993769745629280),(1480,1121528813870399654),(1481,84122774093914),(1482,139104933011682),(1483,136905574211810),(1484,463918595744325646),(1485,508963937799503889),(1486,69823804929912089393676462),(1487,508960089509019662),(1488,62129655578671),(1489,103366643761291),(1490,125356406603951),(1491,846779546095444138),(1492,9335169527061367193780),(1493,1135039612953886896),(1494,5903647236803349512281),(1495,99517547561103),(1496,127008760971398),(1497,1094503917571063974),(1498,1094503917638443174),(1499,102816753819818),(1500,1139544862251368636),(1501,127008760971335),(1502,14832787602),(1503,1099011914573693074),(1504,9335151513209392218258),(1505,1134992874514653275),(1506,85221144526906),(1507,6752310054184538947718),(1508,1116976276981891161),(1509,833266548525547670),(1510,837755298839748666),(1511,6715317457704702402614),(1512,1139543212648366256),(1513,2535600817310809674953263623241762),(1514,481935193277063238),(1515,96217066496016),(1516,73146948904731627220058258),(1517,138548934877277),(1518,1139547611231781052),(1519,2028466291749516073564784185065478),(1520,1040455770549117063),(1521,842261101517365390),(1522,56825417187140972093505674),(1523,1058470169796796554),(1524,1058470170803527855),(1525,15504023778),(1526,96768768532615),(1527,806241102067851402),(1528,481935193277063182),(1529,544997684567400496),(1530,544997684567400495),(1531,134705611301043),(1532,96768768688143),(1533,1139547610761617589),(1534,1139544862318485692),(1535,481935743771074586),(1536,8892357580805304320145),(1537,1139544860908757149),(1538,486447590205251631),(1539,139104060145757),(1540,517972787932479526),(1541,10201538649),(1542,136349643120727),(1543,84122774093878),(1544,616565172479246244871398096982),(1545,16644243545),(1546,83569393999950),(1547,1103483076057931942),(1548,1053925882802675799),(1549,1089954680358510679),(1550,8929061902373466046630),(1551,436899196936232992),(1552,76472675504782428916056208),(1553,102816149790859),(1554,103366643851411),(1555,127555698098265),(1556,5771632669),(1557,16711983256),(1558,6936818041062713122950),(1559,1103511113872875695),(1560,9334899240155627520048),(1561,76471494575357100204613680),(1562,1139539913106628796),(1563,112163810410637),(1564,9187582055974079889589),(1565,65288783476248604570755208),(1566,9335156008563756302517),(1567,53330340872221),(1568,53330273763357),(1569,75263159357832243644145800),(1570,73146875099735434166681735),(1571,14564303000),(1572,16617195862012035674642712044056494086),(1573,9335119983613550919734),(1574,37783101309056311947132961),(1575,517972787999858726),(1576,1134986279256858705),(1577,702640713217220636),(1578,29319808829440773958754374),(1579,468430991934480422),(1580,101167352160403),(1581,14027415690),(1582,851281496925184150),(1583,15772459234),(1584,1925349),(1585,16175112368),(1586,1135033558256771143),(1587,75264598469595566888624303),(1588,1094498966211616915),(1589,792729752087707787),(1590,1117024664487215270),(1591,125356675096723),(1592,792729752423284875),(1593,134156727894237),(1594,8707921672960638042283),(1595,1062978719843827886),(1596,828762948495360138),(1597,824254949210833034),(1598,1121523863249158325),(1599,79172421288017),(1600,9187523484988258820246),(1601,1135039063265132714),(1602,8412526041761280245894),(1603,136354744139896),(1604,16644472952),(1605,63228361768982),(1606,133047350132758),(1607,1135040155125456982),(1608,128103306305670),(1609,8892389116999019921579),(1610,76171477315281164759933111),(1611,522480785270988887),(1612,1135043461781028981),(1613,1859764),(1614,125356876423347),(1615,1026919682295283846),(1616,1085463728873414798),(1617,788223404419457159),(1618,18777373921608059924081185396179214370),(1619,1139547609755197624),(1620,9298262511619103187123),(1621,8670987630975357599883),(1622,1040432681274720431),(1623,1026923531727200406),(1624,73448811145479500027363354),(1625,517946396499173398),(1626,124807120625834),(1627,136904432885943),(1628,1139513522210095258),(1629,824242304827080728),(1630,12080840728),(1631,15704948842),(1632,1474638),(1633,1035927975088218151),(1634,9187564043226314096814),(1635,1139547611231748280),(1636,8486340006664909479994),(1637,7181434955),(1638,4243215040154167599151),(1639,435807788576083382161075789874),(1640,702641815480746077),(1641,1474656),(1642,8633913992795529527434),(1643,481918149437308975),(1644,8412526025818495827984),(1645,96218677297287),(1646,1139544311555645621),(1647,62126433886240),(1648,265742617134940179),(1649,48362714629485340047826982),(1650,14905496164052754554914),(1651,70730646359605113329934350),(1652,134702725259445),(1653,563013179299782698),(1654,623985859804967667872587481233),(1655,842258350858829885),(1656,136901614051406),(1657,76171514199764864454820016),(1658,132502896590993),(1659,720660613043437703),(1660,168800160878696225431341495315111543586848),(1661,4612194984015662899248),(1662,123315045737123898500644930),(1663,544988886527975456),(1664,1040432681274515591),(1665,1116992768917864480),(1666,544999332492484681),(1667,9150666051479267631279),(1668,20771621583289988262575997213481435170),(1669,103366643761309),(1670,16949685320931284596141119062757670946),(1671,1040432681274695833),(1672,9187523509178923942041),(1673,1058442681200525451),(1674,1058470169058599051),(1675,563003285842821152),(1677,1121530463808970936),(1678,97315168149560),(1679,62129386938385),(1680,133605830836370),(1681,436899746691678225),(1682,132504641470601),(1683,68725718564893),(1684,52896777221785699945472050),(1685,57128423450335020332531856),(1686,126456052375695),(1687,436899197137412125),(1688,10884029392041627942946),(1689,139104933027926),(1690,1139547611231649980),(1692,1121528813869989997),(1695,1139547611231772903),(1697,9335137999114659856584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076445,get4 s2076445 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076445 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224a2b1c8870579 0x18be0b6899d011a 0x1f343f184a709fd 0x1fd43f2841d0ed6) (w 0x129c482441d8f42 0x1f8a27fc7f10fc6 0x107427f4649894e 0x1e843fa83170fca)) (q (w 0x13845d8441d8fe6 0x1b2c331862e8ef3 0x129c541816f0302 0x3fc15e824b0fc6) (w 0xc5c3f2801b1446 0x1bc416187a10fea 0x13fc3f9841d05b2 0x1fd418b87e50fe6))) (q (q (w 0xb7c39f441d8f42 0x1964347847e89ff 0x19662028c0088ff 0x1a3e30a8b0f1391) (w 0x2a4c2c8854f0c2d 0x1f8c2538a4f0456 0x1e843fa83170fca 0xaf4131873e9117)) (q (w 0x5fc37882e101fe 0x6c20e87e51116 0x22de633873e9117 0x1e8418b83410586) (w 0x1fd400d841d1116 0x23d41df876a91eb 0x222c3f787f50f42 0x23d609d8c789117)))) (q (q (q (w 0xaf4317824b0cc5 0x1b2c17080ff1446 0x5bc0bf81810de2 0x1fd418b87e51116) (w 0x198e00d841d0f42 0x2fba445c9dd154d 0x6f45ac82bb00ca 0x129c18b888a91f3)) (q (w 0x10743fa87e50fc6 0x23d40b649118f42 0x23d607f809115e6 0x27cc0eb89090c2d) (w 0x1e8418b8c1109ca 0xaf412587e50c92 0x242600d82e101fe 0xc5c4848cd70fd9))) (q (q (w 0x3fc15e824b0f42 0x2b6a484c01b05c2 0x28a426749ab80fa 0x1dac484831707e6) (w 0xb8432487cd11ea 0x60438a86f10d96 0x24440b7817902fe 0x1e843fa841d0cc6)) (q (w 0x1cfa20ec7e50036 0xa54311466385ba 0x29544c449098532 0x1fcc3788c131223) (w 0x10f450b49c98fca 0x98c2ea85b3057a 0x14c65684e293bb 0x169250bc73f04c6))))) (q (q (q (q (w 0x240c1c44a2989b2 0x198c4e44adb8b22 0x13944874ae58036 0x27744ad81ef037a) (w 0x1cfc637803f18f2 0x8ac56749dd8fd2 0x17b42f5834509aa 0x136428185a10a2a)) (q (w 0x2d6412581a50fd6 0x272407f82bd057e 0x27743f68a170fe2 0x2b943f9801b0fca) (w 0x6a4eec7ef083a 0x285438a4a1789fe 0x1814250868108c2 0x2b0c2ed803f0a62))) (q (q (w 0x2b9600d87e90e7e 0xd0c250830f0c55 0x161c302846109a2 0x8ac39f8ac30bb6) (w 0x102a315c01b0fde 0x1fc426c8503034a 0x138c56189d10a2a 0x1fb400d88f90fd6)) (q (w 0x2ca41378426960b 0x17342d8865d0b5e 0x18ac582873e84df 0x18ac57287e48c57) (w 0x1f943f789dd142e 0xb0c4b6462b883a 0x2b9667c834493bb 0x1354251847913f9)))) (q (q (q (w 0x1f9c3dc87eb09a6 0x8fc43f49fd8fe6 0x6f411380910d96 0x1f343f183f313fa) (w 0x14e400d860b0fca 0x102a582c7f313ba 0x142a585c01b037a 0x8f411c83111a62)) (q (w 0x2b941a2834109b2 0x1cf43f387eb0a2e 0x1e843f9801b0546 0x142c4ee8b0a8a17) (w 0x1f941618b050fda 0x1dac315841d0c16 0xfe416b886a93bb 0xc4c188834517e6))) (q (q (w 0x27f2435c34310fe 0x14e43e687e307e6 0x2b961f987cc93fb 0x23e411587e510fe) (w 0x6c3b587e513fa 0x21724fec60b0fe6 0x282431184750b6e 0x2fcc18783fd0a9e)) (q (w 0x217628b834310fe 0x8e40ce8ae50af9 0x145c39e87e70f72 0x21743f282d305ae) (w 0x1fac28582d705a6 0x1f9439e87e70f72 0x15ba285c7f30c16 0xc3c3128623097a)))))) (q (q (q (q (q (w 0x8ac57e83430e2a 0xaec68384df0b52 0x6f42ba87a111f2 0x27f43f6850b0036) (w 0x1dac315841d13ba 0x34d41cc86808a17 0x14ca2b7c65d198e 0x15f650b85751a66)) (q (w 0x329c42ec6810981 0x14bc31186250ad6 0x307456185db051e 0x15f40de8cad116e) (w 0x6c2ba87e9142e 0x27fc1cc86048afb 0x15d439f8ac30bb6 0x15d445b49dd8036))) (q (q (w 0x176c1478bb8916f 0x6f415d88b7183a 0x142c2be8a1713ba 0x6c3b5862b0aea) (w 0x128448a450b883a 0x18ae18783408afb 0x1cf43f3886b0fd5 0x1754517862290d7)) (q (w 0x139463a890e916f 0x235c11588b713bb 0x10742b382090fd2 0x8cc51748b78a16) (w 0x22de45b873e93fb 0x1384504c26300a5 0x1fa4340827a942f 0x24ae203892a84f7)))) (q (q (q (w 0x159c115824304f6 0x9ec549820284f7 0x1f943d0803f0942 0x1cfc20e850b0412) (w 0xfcc2c1427b916e 0x1f9443587a0916f 0x107429c87f30c16 0x142c13d87ef046a)) (q (w 0x6c50b873e90d7 0x167c21684d09527 0x19ec26d85bb08ea 0x2c841fc83fd0d3e) (w 0x13ec54987f110fe 0x9ec3f7823510d6 0x1cf43f387b90a72 0x142c20e87e50f42))) (q (q (w 0x10cc2e4427b8fe6 0x1cfa216c5f50bf2 0x1592435c01b1412 0xc4416b8a0994da) (w 0x29b61a183450626 0x1f3421583670ce9 0x10141b086a70a02 0x240c36585650a2a)) (q (w 0x8cc116858f0b22 0x153c1dc8a6d0456 0x1fc426c8c050a86 0x1f9c3dc857510d6) (w 0x1fcc305873d0fd2 0x21ae3d087eb03c2 0x21fc1fc83fd0371 0x21ac0dcc7ef046a))))) (q (q (q (q (w 0x1cf43f387b909c6 0x1fcc3f2801b0546 0x1592435c7ed0f42 0x21fe60285430772) (w 0xc441a282d71a19 0x1cf43f383430626 0x7843f9801b0546 0x96a536c4fb0f42)) (q (w 0x1c5417b82fb025e 0xa8c3f3827d065e 0x16543d081e10036 0x14b42038592825f) (w 0x18942b6894c9527 0x175409785b30c46 0x6c3f4873f04c6 0x174c1b0412f9526))) (q (q (w 0x1a0431386250ada 0x1fa418783150e2a 0x4be54987a1025e 0x5624a6c9690f41) (w 0x2794340818b01ba 0xbec39f812d129a 0x2a4c3d081e10fd2 0x92c2ef82a092d3)) (q (w 0x4b403b827306c2 0xb7406e815902be 0x1fa4340801b0f42 0x253417d42738316) (w 0x25363d0830f13ca 0xc5438a82730e7d 0x1fc44e4894d12d2 0x8b43658a93025e)))) (q (q (q (w 0x29b41158233045e 0x21ac3d087ed03c2 0x1fcc13d87ed0372 0x1e8439e87e70f72) (w 0x10743f2801b0546 0x28bc5ee412f8a16 0x6e62b389dd0ace 0x9ce3f181e90e29)) (q (w 0x240c1f4838913ca 0x159c0dc822b0406 0x15ba0dcc2090fd2 0x282213dc7e909fe) (w 0x150c10983b90352 0x9ec3f884d9180a 0xc4c18a83110e2a 0x1cf43f38343061e))) (q (q (w 0x7842ba860b0036 0x2a4413741a98f42 0x1aac2b2426f8036 0x30142a186390772) (w 0x1fc426c8cd704a2 0x182c39e87e704de 0x8bc3d081e10aea 0x21fa137c1a9045a)) (q (w 0x9ec35587f109b2 0xc5418887150c72 0x8bc116826f061e 0x1fb427181e10352) (w 0x1cf43f387eb0372 0x15d4305801b0f42 0x6e6561873e8353 0x1f9400d81a90a56))))))) (q (q (q (q (q (q (w 0x9be11a8a2e8353 0x142c09781a90fde 0x128c3f1427b883a 0x18e4230867b09a2) (w 0x145428d83f90c0e 0x153c2bf89930b02 0x1c542b784e518ee 0xd0c18983150622)) (q (w 0x1fa43f387b909fe 0x6c3f287a10e7a 0x1fbc11a82090fd6 0x34cc31143b98352) (w 0xd84340893a89ff 0x13fc2b581b90a5e 0x1fa41a183150e2a 0x9ec1dc801b0f42))) (q (q (w 0x4bc0d487ef046a 0x10ba0dcc50b083a 0x2dc431c82590d66 0x21ec10981cd00aa) (w 0x1fc426c83450a86 0x78439e87e70f72 0x173402c841a84f7 0xd0c189831104f6)) (q (w 0x182c3f487eb09c6 0x1fb43f782350bd2 0x9ee2ed8bb880b3 0x8d428781a50425) (w 0x26ba1dcc1a90fde 0xee63f483b90a5e 0x69428785150afd 0x137c1dc854f0426)))) (q (q (q (w 0x337c18a87150176 0x784137805909f6 0x1fbc11a81b90fda 0x1e84285812f0352) (w 0x198c47a4059883a 0x4be2ea873e8177 0x189c3408407150e 0x6a63f485670c46)) (q (w 0x6e63f988670fd5 0x273c02380dd1759 0x128422486810bc6 0x1fa4311862714f2) (w 0x2d240d487ef0f9a 0x1f340d487ef07e6 0x1fbc11a83f30372 0x1dac4f280ff0352))) (q (q (w 0x6e63e6801b0176 0x5b4096894b05f9 0x21ec109807d034a 0x1d64069426f83c2) (w 0x92c096862f01aa 0x9bc19d8cd705f6 0x1b2c0bc871502de 0x5fc37880ff0302)) (q (w 0x1e840f087e50036 0x24ac4d743b98ed6 0x1a045168360885f 0x10bc549812d0ada) (w 0x8d419d87ef05f6 0x7841dc826f0456 0x1e843f481b90fda 0x2ec3b589e501fe))))) (q (q (q (q (w 0x5fc37881810d96 0x6c0b781790e2a 0x11845b241b98fca 0x14cc2ed8c3304f2) (w 0x1fa400d82e10ade 0x121430342798fde 0x18921dcc2e10a5e 0x9e41dc86811a66)) (q (w 0x1fa40d487ef046a 0x150a0d4c7cd0036 0x153c5d0427989b2 0x27543138515117e) (w 0x9e43f583b90d02 0x1fb426f81e1074a 0x15bc15e87f10352 0x1dac3f181b905c2))) (q (q (w 0x3fc3e689e50176 0x60438a86f10d96 0x1640b7817902fe 0x1f9400d87a10fd2) (w 0x25542c14059883a 0x30cc0d4c4610177 0xa5415d41b987e6 0xe9449343b9851e)) (q (w 0x13fe06e8332883b 0x1ca2285c72b0b1d 0x1e6a2b2c7250b72 0xb2c1a045e39106) (w 0x1c32355c79b0cc7 0x348c3ef472b8596 0x23843acc4d108d6 0x26ec3c4486782de)))) (q (q (q (w 0x976334825c90d7 0x19a642684a71009 0xb1416382370339 0x242a43fc3410686) (w 0x7ac0a048f58466 0x249e1b185108283 0x1342433c18510cd 0x5bc0c2892b91c2)) (q (w 0x1384690493b88d6 0x219c49d86dc9297 0x2c0078bc690cf 0x26ea49dcc9d0022) (w 0xcd4184494d88d6 0x264e31a8b1892d3 0x25f2433c18910cd 0x241440949af9142))) (q (q (w 0x23bc15e49c984da 0x23844d789c912d2 0x1c64192816102c6 0x205c40a816f030a) (w 0x114c2d1486790ce 0xd1c1a5845e92d3 0x83c113801e935f 0x2726115807d034a)) (q (w 0x9760c880bd04b9 0x19ec26983bd0c21 0x2776234846319fa 0xb1c4f2c23b0689) (w 0x1a54349887e945b 0x118c1fd8a2d0cf6 0x129c4dd84d308d2 0xc9e336832690ff)))))) (q (q (q (q (q (w 0x241a336c4a70c29 0x22e43034a6d86d6 0x2a1e2688a9508c2 0x2a9a21cc3250871) (w 0x2d3c1864ae5853a 0x328a57ec1ed0616 0x16b45cb4b0583da 0x2ac430245ad8b56)) (q (w 0x2f0c25b87169617 0x2c4e62884d2961f 0x2c86470816f0312 0x134a5a4c4b71115) (w 0x6240b78c53161e 0x2c3c4454b4f864a 0x8625a7cb4f02de 0x2d3c5904b5980ae))) (q (q (w 0x168a590c867030a 0xabc161845b10be 0x2d861198342969f 0x105411d82370d1d) (w 0x8de52d8343081e 0x7c11b8afd101d 0x23843fb832516c2 0x6140b087d10e32)) (q (w 0x202443385e902de 0x2c8436788170e8a 0x16a428742378312 0x1054424423b9a36) (w 0x134423586dc8d1f 0x314c43e47598eb2 0x314443e48678e4e 0x1d6443384b7109a)))) (q (q (q (w 0x1e44295879495fb 0xe761ce80489643 0x24bc36483f30db1 0x8ee295823a96cb) (w 0x2dc62708b3d19a5 0x129c5d6c3f50f9d 0x12225e1c4d109aa 0x181430184430732)) (q (w 0x240457f86e88733 0x181c2228ca895ff 0x1b325e3c52b1a36 0xb8c3024bef87ea) (w 0x189a602c5db1803 0x2dcc5ee4c11936e 0x15ac6084b739a6a 0x319e64d88b49823))) (q (q (w 0x189a63ac56b1561 0x14c434083610ada 0x328e30286070bb2 0x85a654c32b19a5) (w 0x2bec1854cf9835e 0x21142b3883e9a1b 0x34c616e893a9a33 0x7d459f4d33857a)) (q (w 0x2ee42ed8277001a 0x34ee1b58c089a6f 0x28641834d3d835e 0x199641386649433) (w 0x350664d8a010a91 0x1afa6a2c3f309a9 0x352627b8d4784ce 0x345588c0504ed))))) (q (q (q (q (w 0xc2c69b81f50ada 0xcac35f4d3789ee 0x16044004d4b89ee 0x16040f487229a9b) (w 0x159c5b2893f1a9a 0x7c2a78d4b1a6e 0x12845534d4b9a92 0x17345ee897b061e)) (q (w 0x35365b086cc92f7 0xc3c5b086d30d7d 0x3400f81f5167e 0x229c35f4d4f84ee) (w 0x15226a9cbfb1aa3 0x353c6a982ff1936 0x25ee6a58bfb12f6 0x8526a5c4f71401))) (q (q (w 0x1b346a7c2330102 0x2d843644d538f9e 0x355e20a8a5a9aab 0x1af436d86d70952) (w 0xfa41014d5996c2 0xd0c269822b127a 0x353c35e84a91ab7 0x7c6a98d551ab2)) (q (w 0xc3418781d718ce 0x5bc4bd83091972 0x6240b08185046e 0x35244fe862292f7) (w 0xaa410b49fd8b9a 0x204c20a8b4f068a 0x1e2c3fb824b13fa 0x353a4fec0810466)))) (q (q (q (w 0x1b3c4fe830d03ae 0x5840c4897b0fa2 0x25ee00f823702de 0x1d663ac84a910cd) (w 0x20143c488f50d99 0x27f600f88678eb2 0x20543c588f50d9d 0x5bc0c2818913fa)) (q (w 0x32224bdc97b003e 0x248426849fd84ce 0x14545674c678bee 0x26fe11a89be959f) (w 0x2c00781950575 0x354e46c8c9c9a9f 0x8cc6aec081042d 0x35863e886cf1abf))) (q (q (w 0x97e15e825f1aa1 0x24fe00f893f0685 0x24fa6a6cd591a99 0x13cc657493f8ace) (w 0x35546a6893f0a92 0x9b412f830f05fe 0x226212fc01f057a 0xbfe1ae835f0982)) (q (w 0xafc12f81a51ac1 0x58c0c482ff1a62 0x7c11b816f030a 0x34ec35a423792f6) (w 0x39a12fc6970cde 0x1b32073c0c3089a 0x234a49fc6df094e 0xca44ac497b889a)))))))) (q (q (q (q (q (q (q (w 0x1afc500830c92b3 0x34ee34a8b189a63 0x1b2c1fa818504e5 0x1f9411b816f0f9a) (w 0x12c433d4237846e 0x296c3e14273896a 0x18e2258c34b0f76 0xfac43144b5863a)) (q (w 0x8de0c482369aa3 0x18b26aac3eb0d29 0xf6c24e8497017e 0x34ca6acc0850106) (w 0x21fc3d14d61993a 0x1e743d386c50f6a 0x21fe3c087a50e66 0x2384464888b1625))) (q (q (w 0x2d82589c16f030a 0x2c4c40b86cf062e 0x21fe02c816f10fe 0x61438781e90f45) (w 0x1e7c36283f51627 0x626b1c16f0f4a 0x1c4c0ce80810c76 0xc4c516871b0e0e)) (q (w 0x8cc1a183150622 0x356c2e68d4c8c77 0x1b2418a84a9154e 0x7c31d86bd0d9a) (w 0x1c341198c408c77 0x4240c2863b0d86 0x85a31dc01f02de 0xc445168215002e)))) (q (q (q (w 0x5e119834309aa 0x16443f863b1ac5 0xf5231dc237003e 0x358c31d86cf0466) (w 0x1c4a1eac237003e 0x18ee46487e11692 0x2ac243fc4631379 0x135c53649bd880a)) (q (w 0x35361f48b989693 0x20521eac18907a9 0x61443386cf11ea 0x2c543c4486782de) (w 0x1e2c44f81850e1a 0x8dc02c801f10ce 0x2c4a1eac18907aa 0x1b143cf83f502de))) (q (q (w 0x69462b4867846e 0x14542958c1d0f56 0xb84303865d180a 0x219e0c488669627) (w 0xbe26adc8d90add 0x1db45e84d638496 0x2f742b387209acb 0x359e1878315119a)) (q (w 0xc5435e8d5d0e25 0x4c417c4d5d8686 0x8cc35e86cd062a 0xaf40d2824b1aba) (w 0x5bc0c28163057e 0x7c1ea886705c2 0x2ac460248678312 0x1b3c0d28d5e9abb))))) (q (q (q (q (w 0x58c0c487d1057e 0xf5400f82e110ce 0x219e251886287ab 0x319a6afc46b1629) (w 0x13b42f94d69866e 0x2c543e74d6b89e2 0x1f7c23581850e26 0x6243ac87a2962b)) (q (w 0x1b326b6c16f030a 0x357e36e86bd1abe 0xfd443e8c410e4d 0x2c540b781851abe) (w 0x8dc02c83d51ada 0x1d643664b158312 0xd023acc16f030a 0x13441f7827314e6))) (q (q (w 0x6243ac4a7389aa 0x16400f8b150466 0x2d821eac3d5046e 0x62438c86cf062a) (w 0x5bc1ea87a5030a 0xafa11bc237003e 0x85c1a281a50586 0x1294251869487ab)) (q (w 0x2c5629586068eb3 0x2a2469088ab0335 0x29fc3374b6184da 0x75c10c4d5f9062) (w 0x13442b38c069adb 0x301e44f87950f26 0x1afc6b7ca01060d 0xb8c64d4d71914e)))) (q (q (q (w 0x35d62b38d409ae7 0x2ee23084c70175 0x2aa6bbcc051ae1 0x120c5b94d7980ee) (w 0xed424e4b738cba 0x34826bdc4a509a6 0x2a261368a890336 0x179a6bec4a90e49)) (q (w 0x35fe56a826d1936 0x4a4090844711a5 0x3c64e8cb8888f 0x36065638d7091a7) (w 0x360e005801119b1 0x1afa698c32b1a61 0xac2234d858526 0x111e08089fb057e))) (q (q (w 0x19ba4fdc9bb0f35 0x4464d800f198a 0x35e4621466f8016 0x18126bcc19f0082) (w 0x310c55880471872 0xb8c0aa80771873 0x12f43124d8781ba 0xb8c2ed832f1872)) (q (w 0xd8429886069b13 0x13fc0ab4d8b9562 0x37409044ff82b6 0x3c00581949b1b) (w 0x307646c865d183a 0x5626a7c6bf1a9d 0x36326c7c0dd065e 0x40415f800b0056)))))) (q (q (q (q (q (w 0x6740ec82f69b23 0xb4c16b82bd0496 0x1f144c94d938586 0x29824c9c2351042) (w 0x350c2174a618a2a 0x129c5414d439526 0x36561368d329507 0x4926cbcd3f1065)) (q (w 0x20ac64382dd01ba 0xc3c19d8d0c9b33 0x36760fe8cd29b37 0x184a2f0c1fd0bc1) (w 0x248424d4d9f8512 0x852490c4150b46 0x282c3674da183b2 0x8ac11a82331022))) (q (q (w 0xb846794da39016 0x36966ce89da99e7 0x334a6d3c4d71775 0x22844424da9980a) (w 0x36b653c86269b57 0xb1c16280f103b5 0x92c15682b303b7 0x138c0d78d210426)) (q (w 0x1eec3fc87e30ffa 0xfcc4a24daf8ffe 0x1c5c0bc84389b63 0x1eec096813d17b6) (w 0x8ec4004439900e 0x6943ff8daf1b62 0xabc15989970586 0xc2c07480fd0496)))) (q (q (q (w 0x21421c816d0612 0x1f45f188070bd2 0x2e4c0b6423b8b2a 0x1dda6d7c13d14fe) (w 0x1ff43bbc52b155e 0x137c6d888011a7a 0x36ce40187e30ffe 0x1c5c6dac1791195)) (q (w 0x8ec6d98daf1b6f 0x1f43d18789100e 0x3a44cc423b8f9e 0x266609e816d0612) (w 0x11ac5bf8db38e2e 0x1e2440388050596 0xcfa5bfc7e30f46 0xabc2e280f10e9a))) (q (q (w 0x2dfa3a6c2cb0bee 0x36da11dc07d0476 0x8540eb830b027a 0x7c11d87a3100e) (w 0x3cc0ed423b846e 0xc1c12582b3055a 0x34220edc21303ae 0x250c1fe857f063e)) (q (w 0x1cea5bfc9450aa2 0x29fc0b68d0981fa 0x1c4a6dbcbe3027a 0x3f40bc816d027a) (w 0x1b041f4837909a6 0x135c29f854f13ea 0x1f6c295850f0a22 0x6bc0d387d716fe))))) (q (q (q (q (w 0x1f40ed81a50422 0x1f4c39c87b70bd2 0x1c4c6db87d88d83 0x1b066da807d0d82) (w 0xc2c0ed813d0e41 0x84c28381d709d6 0x4da5bfc1af06d6 0x2d42002c0050c9a)) (q (w 0x5b46c380fd001e 0x1c8440f813d0612 0x19dc5374db78dae 0x4dc185864d03ae) (w 0x263c20a8417025a 0x2dfc6db83a514b6 0x19366da84a70962 0x15341e481450761))) (q (q (w 0x75c26b830b0cef 0x6bc1b582130a0e 0x4f467b8d5e94df 0x2ec25bfcbe30e3e) (w 0x3f4671819b034a 0x29fc184816d0496 0x133a6afcbe3027a 0x105c1ed8c4908d2)) (q (w 0x3126253849b131e 0x5b40f880fd0d35 0x1c6c624812d0616 0x29bc5bf8d5f0e0e) (w 0x214040864d0a72 0x2f8c6da86c10106 0x12326c4a700fa 0x36d452d898f017e)))) (q (q (q (w 0x1fb405fc3a5094e 0x1b063e6873d0f72 0x18bc6dbc0fd1125 0x1c52317c13d14fe) (w 0x1b2c360862f1b6a 0x1f3404180850102 0x193603e8be30c9a 0x143c1b188511171)) (q (w 0x150c41c84d70a26 0x76c0d28211035e 0x1b063e5882d074a 0x5e41a282c3150d) (w 0x20e46af8bdb0e52 0x1f84360884114de 0x193603e864d0fea 0x1e143c1872f017d))) (q (q (w 0x303c0b646c18f36 0x1c32543c13d14fe 0x1b043c98a871b6a 0x1e143cd8083010a) (w 0x2aa326c07d0c9a 0x37c08a84bf079a 0x1cd4039815502b6 0x2bcc096816d01fa)) (q (w 0x36d4362870f1892 0x1e7c3da80850102 0x193402c87330f4e 0x1f411d8237003e) (w 0x1c4c16589988c9b 0x2fc41f46c18fbe 0x338c157818d0596 0xc240b6824b01d2))))))) (q (q (q (q (q (q (w 0x36d436084a70962 0x36ee1d287209b73 0x36e4096813d131e 0x265a6dccdb50d82) (w 0x5b42b2899781fa 0x4b451a83090616 0x1c6c3938c4908d6 0x29bc5bf8d5f0e0e)) (q (w 0x20c0428db90a72 0x159603e8db50d82 0x21454380bf0f25 0x1e0c3c2870d0106) (w 0x29be6da807d0e5e 0x1c546dc862f0d95 0x159404180850102 0x2f8c6da8a6f0d82))) (q (q (w 0x2664394456580fa 0x1e6c165890b02f2 0x159603e8565109a 0x312412e84350e99) (w 0xb2c51a89710b8a 0x1ecc041808508d6 0x1e9c3cf87810f6a 0x159402c87330f3a)) (q (w 0x8ec11b801f0c9a 0x159607e889484bb 0x2f8c09e8a7f02da 0xf6c4c384988c5f) (w 0x1344269846907d6 0x1936171800a8933 0x10426884610252 0x5b40f885648d83)))) (q (q (q (w 0x1c4a2b2cbe30616 0x4b409e898f1b76 0x36d410a81d70616 0xe7c58187248e9b) (w 0x4b424d898f082a 0x357c0eb87150616 0x129c6da8b7f042a 0x26663a6853919f2)) (q (w 0x2664537c1691a19 0x29fe543870c9333 0x26645378db50e9a 0x97411d8237003e) (w 0xf9c45c89268e9b 0x33e40d28839173e 0x1f2c41683a503b6 0x134c3608c50924f))) (q (q (w 0x5140bc8895105e 0x15945ed872902ce 0x249c4208be30c5e 0x29bc3fa879b0fc2) (w 0x1ca409e8d9a8acb 0xb2c4858179067e 0x1d343cd8565109a 0x97411d8237003e)) (q (w 0x18be0f180be8acb 0xe7c20a8b030f61 0x1b06253898f0936 0x2c0c3d98b4f0f61) (w 0x25cc22d839f08d6 0x1420b80f1017a 0x18bc3d686c100ae 0x85410b81d7035a))))) (q (q (q (q (w 0x1e7c67c87ab1b6a 0x1ccc3ce87810f6a 0x8ec12e856500b2 0x35245e0423b803e) (w 0x15962e68bdd04bb 0x145429588b71001 0x1ff42b284df0a1e 0x1f8c0ed81a5035e)) (q (w 0x15963ff87bb0ff2 0x35dc2308c111561 0x36bc38b8179114e 0x1b0603e8be30aca) (w 0x128422e83dd099d 0xd140bc8db28e9b 0x7c36088050596 0x1b0603e87cf046e))) (q (q (w 0x15962b28afb167d 0x2e542a28d49060d 0x31d4602492797ba 0x9dc6b7499997f6) (w 0x28041854a6f97c6 0x26645378169150f 0x15964538565124e 0x5e438b813d1a19)) (q (w 0x159440282cb068a 0x7c3e787890d82 0x60435e4565846e 0x2f8c12e46bd82f2) (w 0x9765ee85cd046e 0x9740b48d490611 0x4b4490425d97ba 0xdc22f816d0556)))) (q (q (q (w 0x1f5c2898bb106c6 0x76c20a81a5035e 0x1edc3e987d90fba 0x34dc18446c189be) (w 0x127c250812d0c4e 0x20c446383a514b6 0x5e42548498924f 0x126640e874f0e42)) (q (w 0x127c24e84151af9 0x4b409e8499074a 0x34dc5fd827694df 0x20c0428a6f0612) (w 0x1b0603e8be30d82 0x2b1c1e984830981 0x2b2409e8bfb180a 0x214445f4b7f8616))) (q (q (w 0x144c28783a506c6 0x1b043e687eb0fda 0x84c0d281af042a 0x266450046c189be) (w 0x30d263ac8a71823 0x30d62428ab10d02 0x2dfc0eb8c750d81 0x8dc00f856504ba)) (q (w 0x31d60bc890a8d83 0x2192686c7df0e26 0x1c9c2db886588d6 0x127425084a90c4a) (w 0x1c5224cc499074a 0x21424c87f318ea 0x1c8224ccd0d0106 0x1c9a63ac83f18ea)))))) (q (q (q (q (q (w 0x127426584a91216 0x343424c83a507c6 0x1266096813d18ea 0x20dc1d28b671761) (w 0x6bc16587df107e 0x3f410982af034a 0x75c03e816d01d2 0xc2c12581d7042a)) (q (w 0x66a24cc4990612 0x99c0a28b390016 0x229c183830b167e 0x2f042ea8a0096cf) (w 0x2f065b388a7060a 0x2f04184899702d9 0x1b0424c8b6717c6 0x246411b801f0aca))) (q (q (w 0x159424c8b6703ae 0x265e3608237003e 0xf4c221804506c1 0x189409281210336) (w 0x26345db8b390c46 0x2b240b381450522 0x229c183830b167e 0x212425488ba808b)) (q (w 0x2a0263ac7f30e4e 0x1c9423589210556 0x84c48581790e2a 0xaae096813d18ea) (w 0x9dc63ac0fd033d 0x2f8c155830902da 0x126402281f103ae 0x2ea414986228557)))) (q (q (q (w 0x75c48c82aa9753 0x1b044cb8499008a 0xaae2b28237003e 0xc242508ac704ed) (w 0x1e143c98a6f14b6 0x2f8c608879712fe 0x85403e8083010a 0x229c12e8b7f03ae)) (q (w 0xaac3c287870aca 0x127224cc237003e 0x1b06096813d179e 0x5b431380e90e99) (w 0x8542a0807d0a9e 0xe94360830b03ae 0x50c5e0474d8f0a 0x265c48c816c932f))) (q (q (w 0x2d9c0eb81f1181e 0x5e403e8a7e9233 0x75c6198c07042a 0x1d343c98919008a) (w 0x1e1c3c28499113e 0x8dc00f85650556 0x14f45098a5a8557 0x2f7469a854f0942)) (q (w 0x28ca24cc3a50b9a 0x296c25086250bb6 0x1eb424c87b1082a 0x301464d45658f46) (w 0x2f745ca856b1562 0x159c4df87ae8e9b 0x27bc24b49198a9e 0x189c2db84a10b3e))))) (q (q (q (q (w 0x1ec420a89190c46 0x1e8c3d485650e9a 0x105c0f18004932f 0x153c52d849d0a82) (w 0x299431286230942 0x1eb42fb83a50b6e 0x1e7c3d1879d0e66 0x16dc48c862293df)) (q (w 0xdac4e64a138bee 0x5e450989ee94df 0x1ecc165846b068a 0x1643c0879f132e) (w 0x8ee00f823b0556 0x22c434b88bb1125 0x4f40a28bdb088e 0x84c0eb830b025a))) (q (q (w 0x3fc5b082bf034a 0x5b2155c2e111b6 0x1fd253fc30b1712 0x34ca5b0c7151b6a) (w 0x2d9e136856309e6 0x2e2638b88bb0e49 0x36d4268846b1099 0x4f45ed8b8902f2)) (q (w 0x3fc53f4b89825a 0x4f45c48b6094ff 0xaac07f8b6714fe 0x24841258d328557) (w 0x7040cd4a7f914e 0x22ac0a18d2109c6 0x258613689610612 0x229c5b0c0ff1ac1)))) (q (q (q (w 0xaae11b801f0556 0x84c3178085042d 0xb8415f81a516cf 0x3fc3ce8733003e) (w 0x1ed43d687a30f3e 0x8525c4c23b0556 0x18bc05f8bc180a2 0x1ecc2358a65093a)) (q (w 0x1643da84a71712 0xe9400f879d0e66 0xaac3cf87a30f5a 0xb0c6c84b898476) (w 0x4e409d89ef0e6a 0x4b424e8bcd0952 0x1e8c3d683a50f52 0x296a4f7c79f08d6))) (q (q (w 0xfac26581e3130e 0xf9c1f1821506ca 0x27bc0b6807d07aa 0x15943d9846b14ca) (w 0x1643d683a51712 0x1e8c07f87a70e66 0x7c11d82ab0f3e 0x4b462449ef846e)) (q (w 0x85c03e808502da 0xafc16e8a329713 0x1ccc3da8b89034a 0x1e7c3d180ff0f4e) (w 0x152c24289c0979f 0x75c48c8b130c4e 0x1ea40dc82130f5e 0xb8415f81a505c2))))))))) (q (q (q (q (q (q (q (q (w 0xa4c0a88b409383 0x188c3138125042e 0xafc48c877f034a 0x30cc16187af057a) (w 0x1ecc3cf80ff1426 0x3fc4e087b308d6 0x1644f78bcf0f3e 0x8dc00f823b0556)) (q (w 0x2fc5e0898e82a3 0xe945b381ad0c5e 0x13244988624817f 0x75c51c423b8942) (w 0xaae0d782130a06 0x18be44188ed0425 0x133a3bfc3ef14ed 0x319c11d85f9159e))) (q (q (w 0xb2c48cc46b11db 0xb8c2e886049383 0x284e2b489e893df 0xcec34989dd09a1) (w 0x135c2d785b70cda 0x4b418581d70a86 0x103420a8843131e 0x1f1425383a514b6)) (q (w 0x1f6c40087531042 0x8d4423883b0fde 0x2cf466049dd845e 0x28e66318a0b09c6) (w 0x13640968a570b49 0x331420a87d70936 0x129c51c84df0fba 0x1f3c3f087d90d92)))) (q (q (q (w 0x4b45348a869473 0xe9452d898f081a 0x318c36686d7127e 0x318c21c8a8694af) (w 0x153c4c884d294ef 0x8ac2c9858f07d2 0x2a1e0d78c569323 0x264428a8b138cde)) (q (w 0x138c59e8a77094e 0x8ac2ca8c630bd2 0x28e46318a571416 0x1ada52bc22b0466) (w 0x20e25b3ca87159e 0x1b7c4208b671416 0x28e46318a57100e 0x20e252bc22b0466))) (q (q (w 0x1ff44638a5b094e 0x2eac28a8a871062 0x28e452b84df198a 0x1e5a52bc22b0466) (w 0x1b044bf83091a8e 0x1e6c25383a514b6 0x28e452b87890f26 0x1b061158c630466)) (q (w 0x86419e83dd09a5 0x141412581d7055a 0x4b40d783090616 0x264424e8515117e) (w 0x1fb43fa84a7074a 0x1b043f187cd0f0e 0x1502360c9dd046a 0x28e652d84a11252))))) (q (q (q (q (w 0x200442183a5082a 0x295e41d87ef0fb6 0x36046788ca71b15 0x2f0645386c91182) (w 0x200c69e8cc50ff9 0x32fa5e7c4df0ffe 0x229c36b88c11aba 0x150469c8926980f)) (q (w 0x249e5e783a516ce 0xe9466282790fd5 0x28e25e7c7e30fe2 0x1e243cb83a512fe) (w 0x2f046038bcf124e 0x2dfc26f81d714ae 0x8d411586c104ba 0x1eaa12ec01f0466))) (q (q (w 0x26445b386c18a56 0x1eb44cb87b5094e 0x1e043d7879f0f46 0x8d4115825d00b2) (w 0x264212ec01f02a2 0x129c165846b126e 0x1e143f087df124f 0x20fa4cbc7cd0f9e)) (q (w 0x28e63ff8841124e 0x295e2f783650841 0x145458c89910d16 0x17dc2fc85c50b86) (w 0x1eec40282cb08d6 0x2dfe40387f90e82 0x1a7c2db86930cd9 0x13ac0d185af1783)))) (q (q (q (w 0x75c2a184d70326 0x263c206812d0616 0x27525e7c59512e6 0x301e28a858f141a) (w 0xb2c2358a930bf2 0x2f3c36f884d1072 0x16545bf83a516ce 0x304611782330456)) (q (w 0x3126165846b0bf1 0x21241d2841512e5 0x14546248805109a 0x8ac51c8c111756) (w 0x24da608c9dd132e 0x26ec662c991067a 0x1e6c44f8799094e 0x6bc5e74d0d8f12))) (q (q (w 0x17d41258c8f1106 0x264409685150612 0x226c1d284a7131e 0x1f8c3f687f50fe6) (w 0x8bc4cb8d0d1822 0x16dc5dc498f93ba 0x1fbc165846b0bee 0x15024eec795108a)) (q (w 0x24842a7812d10da 0x92c4fe88491752 0x201441f83a51432 0x2c62436c9c10fbe) (w 0xb4c2688cff0eb2 0x1e643acc8ed067a 0x1e0c3c48785113e 0x27f6115878d0e5e)))))) (q (q (q (q (q (w 0x150c1f38da70fd5 0x694105820f035e 0xe9450c824b1106 0x1f8c3e687ed0fe6) (w 0x8ac4ee89fd10da 0x21b600f898f046a 0x1ecc4e089270f69 0x1643c087af0f46)) (q (w 0x8d4115825d10da 0x74212ec01f02a2 0x18441b0831f0766 0x2e5c2db85cf0cda) (w 0x2a1c41984e10a5e 0x14e4117822d0a2a 0x129c41087531046 0x2e5a436c2350f2a))) (q (q (w 0x14e426b84dd1782 0xdac28349278b2a 0x20cc2708a9a931f 0x8bc436892714da) (w 0x1e5441087530fb6 0x264a436c2350fde 0x2d3c2e080f301e2 0x4b4184824b0b46)) (q (w 0x10544b9849b074e 0x1d4c253886d1086 0x211c3f787db1002 0xc224c9c2350f2a) (w 0x165421c8a7704ce 0x11344ae44398bd2 0x26443008ab3161e 0x1ff24aec22b18c6)))) (q (q (q (w 0x145429589dd950e 0x10e41ac836112ba 0x201c3668a131562 0x8ac63182330f9e) (w 0x18446788a4a8873 0x140c26b89c70a9e 0x145429587d7035e 0x129c50989911562)) (q (w 0x318c11987e10d92 0x173c1b0495d8456 0x2e5c36f83cf080e 0x64c49385930b1e) (w 0x29b4276851509ae 0x318c1178233150e 0x10fc2134a198456 0x99c5348309019e))) (q (q (w 0x318c337443f85c6 0x286421f866e94ef 0x65a21fc22b18c6 0x1936631850b0c9a) (w 0x193250cc4a71321 0xe7c5f1854d03e2 0xfa45cc83e100fa 0x2a1c27285150b26)) (q (w 0x257411584fb06d6 0xc2426d8a308c9b 0x126c588812d0cb6 0x1d2c41a84a704fa) (w 0x22e453b88c71032 0x14e411a822b0a56 0x142c6b989d4918f 0x1b7c41c840718c6))))) (q (q (q (q (w 0x193446385931432 0x8ac21c895d087e 0x1a5221cc9930466 0x1d8c1f583ef08c6) (w 0x9f43cb8b991632 0x14142468927041e 0x1454590836b0a02 0x1e243c2879b1432)) (q (w 0x10e43c6872f0f06 0x10e64c9822f046a 0xd8439f85dd1801 0x284c50c8ab10a62) (w 0x10e43f186cb0fea 0x8cc115899318c6 0x133c6aa8b188873 0x17dc2e285c30efe))) (q (q (w 0x1f1425382cb08d6 0x1f6c40087531042 0x1e5442388450fde 0x25c45bf443f846a) (w 0x1f8c40282cb08d6 0x19363e788070f12 0x231e2708d471365 0x249e5438c49106d)) (q (w 0x31941f0846b18a9 0x164c50c83e9109a 0x264e11589270a2a 0x284c463c8c706c1) (w 0x14542968c490dba 0x2a4c36f4a7798c6 0x138453b8a1913aa 0x196c5884a778456)))) (q (q (q (w 0x169413e84db1567 0xc24185824b1402 0x129c20a849b025a 0x2134414875b1092) (w 0x318c29c85151892 0x34ea587c4fb0456 0x2adc2de84a506ca 0x11ac47b85f7099e)) (q (w 0x1f2c426884b0596 0x28641f4875f105a 0x264c53b8b0f0b26 0x107a53bc2330456) (w 0x2c6434586950742 0x17d42e285b90b86 0x129c50c877f0a2a 0x1cf43fa87f31136))) (q (q (w 0x343453b87b90fce 0x107e21f864d132e 0x284c6318a93118d 0x54421c841e8d17) (w 0x107e12e8237003e 0x10e645389991ae1 0x6940d7850f1065 0xc2c12585451106)) (q (w 0x1c8c28a813d0612 0x16dc0bc8c490c46 0x11ac16585f718ce 0x3f4046816c918f) (w 0x211446387ee94ef 0x10e611a84390f2a 0x80c2b383950711 0x229c21c88c797a2))))))) (q (q (q (q (q (q (w 0x544115801f083e 0x1b043d9441f84ba 0x286428a8c49150e 0x1ed221cc2350f5e) (w 0x1e7c3d18439118e 0x1643d487810f5e 0x8d4115825d083e 0x2c3212ec01f02a2)) (q (w 0x65a20fc33d066e 0x26740b6826b011a 0x126c09683090616 0x129c6ca8843082a) (w 0x24f442387ef1002 0x3fc11a88230f5e 0xbc09e816c8d83 0xafc5e381c7088e))) (q (q (w 0x2c3607f82e1057a 0x2014235841f12e1 0x1fe43a087bb1006 0x2cba587c7cf100e) (w 0x2cbe3ee87df08d6 0x2dfe235841f0bf1 0x2ea63ab88251092 0x20743a78b7f107d)) (q (w 0x12c45d4841514b6 0x28642538515165e 0x4b456a893a965f 0x105452d849f11c2) (w 0x1f84420884b074a 0x8ac6318b0f165e 0x11d42ab867a965f 0x28d4308869308f2)))) (q (q (q (w 0x1fc46478649120a 0x1f8c3f687f50fe6 0x2cbc3dc87e70e7a 0x192607f8961161a) (w 0xafc0e38d91088d 0x71e63182e119e6 0x2864235841f126d 0x1ed40e384478f66)) (q (w 0x1e743d3879f0f46 0x8ac32480590e66 0x1b0407f822f045a 0x8dc00f815104ba) (w 0x192603e8218838f 0x24de1158c6316c1 0x362c302844d0249 0x111c4b0c2e11562))) (q (q (w 0x1e7c3d187b51426 0x1ccc3ce87a70d8a 0x318c0e3893700b2 0x8b411580ff0d82) (w 0x7c0a8822f0466 0x1a620e3c25d046e 0x5b44ce826b011a 0x210c53f812d0612)) (q (w 0x24f43f788011b2a 0x3fc11a88230f5e 0x1b064608960888f 0x1d6251acc631ac1) (w 0x1e8c2b287b308d6 0x1ccc3ce87a70f3e 0x111c115893700b2 0x7c0a8825d038e))))) (q (q (q (q (w 0x111c63188c7046e 0x8dc00f825d038e 0x337a0a8c1510456 0xeb20e3c945189a) (w 0x156c54c86390d0a 0x160c16382c50aba 0x71c556833f137e 0xb2c19f41c787e6)) (q (w 0x1ffc6d8880084bb 0x15443ed43ad8f9e 0x2fc3ca44478fb2 0x12c41f987531076) (w 0x181423084cf088e 0x129c33686170b6e 0xeb619f82c3075a 0x1fe43a081c71001))) (q (q (w 0xca46a041c78f9e 0x1c8a2aec7130963 0x11842ae89cf0962 0x185c2db854f0c0a) (w 0x17a40e384a70cda 0xb0c46c834302f2 0x273a0e3c30f067e 0x1e1457b866d10be)) (q (w 0xeb40e387890f2a 0x71e187833f0586 0xeb6109895319c5 0x2a641d682a908b9) (w 0x118426784a50946 0x4f42c185150c0e 0x1f8439482c707e6 0x71c3cd8807108e)))) (q (q (q (w 0xd0c0bc833f0586 0x2ce20e3c5e9061e 0x6041a144b19936 0x71e0e3801e8abb) (w 0x16dc2308aef0c01 0x129c33683f3139e 0x1f8c3e687ef0fea 0x28720e3c30f038e)) (q (w 0x296c20a88430d7e 0x129c3ed8823074a 0x350441d45659002 0x1c8c2a783290aca) (w 0x129c44581790c2e 0x208c42387ef1002 0xc3c00f81c7046a 0xeb40d7866e838f))) (q (q (w 0x1e2438b813d0652 0xca4660456591b2 0x2c4c24646858e26 0x217e543871e8eb3) (w 0x24de3ac83290e1a 0x1c544a9c3290e7d 0x180c28a8685126e 0x159433685b71a36)) (q (w 0x36d419f82c311b2 0xca43b04565861e 0xd0c0bc8729126f 0x12c22b2c30f0aca) (w 0x1fec258ca01001e 0x15962b2801e94ff 0x29fc5d585150eb1 0x2a6663187cf0fc6)))))) (q (q (q (q (q (w 0x145434287590e7d 0x5241948a991432 0x1c52577c22b18c6 0x14ac342870d10be) (w 0x222c4c881790a2a 0x1a161878aef17b6 0x1ca419a817915c9 0xc3c342893717b6)) (q (w 0x71e0e3801f0aca 0x1e222b2c72b0e4d 0xb2c3ef4685922e 0xb2c644472b8f0a) (w 0x15941948917891a 0xc3c1a18179067e 0x159419f4937887e 0xcfa577cdb515cb))) (q (q (w 0xc3c5778329122e 0x1e6c12e884c9627 0x2c4e1878b13165f 0x2d86393846b0e29) (w 0x8ac6318c49190d 0x2d84194873f0a2a 0xfa426984cf02f2 0x185c50c854f0b22)) (q (w 0xc3c32684a71a1a 0x10545a34b618456 0x4f442584d70a8a 0x2eac2c789c313aa) (w 0x31240bc85150e52 0xc3c4c98a930d56 0x1f843cd87f50456 0x201c11986df109a)))) (q (q (q (w 0x71c49b8b1316c2 0x71e0a88237003e 0xaac3d78d1b0f55 0x180c2308515139e) (w 0xb2c2a787b30c0a 0x1eb419f86170586 0x19b425380bf0b6e 0x1e7c3d187b50872)) (q (w 0x164399879d0f02 0x544187801f038e 0x71e61f8716817f 0x118420a8a591501) (w 0x180c30387250b6e 0xfcc2c18515198e 0xcfc39187130586 0x337a155c34302f2))) (q (q (w 0x1e54386843982f2 0x10e438a46ab861e 0x71c35582ab0fde 0x13420e3c32d061e) (w 0x30fc572443988d6 0xcb418781c70d57 0x6bc45a825e838f 0x3c005801109f6)) (q (w 0x19bc2588c9b0d7e 0xcac2468cc104bf 0xcb419582ff0e7e 0xcb418786aa926f) (w 0x71e00f81c7126e 0xd0433d82c50c71 0x11a423184d307d6 0x1f1441087530f2a))))) (q (q (q (q (w 0x20ca49bc72302f2 0x24dc2684ae594da 0x1f6c43a872302f2 0x8bc11682350fde) (w 0x97e12f848c926f 0x8ac6318cc10e7e 0x2d1e0bc83409627 0x2d1a5b0c7130e56)) (q (w 0xcb418787170d0a 0x133c5678c4896ff 0x8341f14acf88d6 0x153c5d4c3a50a82) (w 0x16dc48a86210e42 0x12842658bc18bee 0x15942358341159e 0x2d8411587270e1a))) (q (q (w 0x13442358c8696c3 0x2dfc5b081790952 0xcac196822b18c6 0x226c5a34b61861e) (w 0x24dc5898b610e2a 0x7c195832d038e 0x6a44e741c7861e 0x9743d941a987e6)) (q (w 0x24de1978a3284bb 0xc3c49b82ab0d55 0x2852355c7a30f02 0x11845a3c70f179a) (w 0x1ea412f8c05065e 0x1aac12e87a30f3e 0x28ca12ec781061e 0x1aae3d48ab1180a)))) (q (q (q (w 0x24542a78ba90f59 0x132c2fb85b70c42 0x11ac56784a10682 0x230435587b30596) (w 0x8d411987af0d8a 0x1e7c3d1825d0456 0x7c0e380590f02 0x2fe05f8151061e)) (q (w 0x2c3449e899d0d31 0x1f40178217046a 0xafc18081a502da 0xb8446d80ff057a) (w 0x2fc0a88237003e 0x326433687fa805f 0xca46bf8d610ec2 0x71e07f830f027a))) (q (q (w 0x6940b6807d042d 0x97615e82bf0602 0xc3c12e82c3067d 0x11ac4dc425d81fe) (w 0x211c3f7884502f2 0x71c51a82350e46 0x2ce20e3c22b01fe 0x71c12e430180ce)) (q (w 0x54411b801f005e 0xbfc49d402f817e 0xbc195832d01fe 0x1afa017c0bf02a2) (w 0x1ea417082bd051e 0x7fc67241c781fe 0x356410a8b89067e 0x164434a88a50456)))))))) (q (q (q (q (q (w 0x133c3d783e907d6 0x11ac2e1877f139e 0x185c2a781c70f66 0x1ccc18784a70cda) (w 0x1e8c07f87a70f3a 0xbc0e3425d8f3e 0x2d1a0e3c151017e 0x1ecc23587a3126e)) (q (w 0x16412e87b5038e 0x54411b801f005e 0x4ec4ce402f817e 0x120c06f8124817f) (w 0x19ec207837082a3 0x148c31986390ce6 0xc4c18881c78a2e 0xcfc62483fd07f2))) (q (q (w 0xd143e7823b099e 0x2ea12ec2cb08d6 0xfcc26984d51552 0x171a05dc3bf0fc2) (w 0x171e4b98415081e 0x1abc0ef855b0756 0xe0433686170d06 0x129c319865719f6)) (q (w 0x1f3c39c87d30fc2 0x18cc4d7862c8757 0x7844c5455b802a 0x2f542288a5a8d07) (w 0xeac0ec83808d57 0x156c0cd43ab8fc2 0x77c0ec8253054e 0xbe42f28b53031e)))) (q (q (q (w 0x4ec06e842705f6 0x13fc0af8b3b025a 0x181c2228ab100ee 0x128449f85150c06) (w 0x26fc0d4858309de 0xb1446c83ab07e6 0x1641618339058e 0x2ec0c085e905da)) (q (w 0x212c2e887608177 0x201c30185b70ac2 0x1f841f985830a2a 0x13fe171876084a7) (w 0x16405d888504a6 0x8dc00f802f05da 0x129c16181a88177 0x1e243c2879b110a))) (q (q (w 0x2ac205dc02f0176 0x94e30281d10766 0x129c2adc5b70c2e 0x236441088010cda) (w 0x129c278855a8bcb 0x20400b47a78cda 0x20b43af86df18a2 0x94a00bc6df0302)) (q (w 0x94e0f081d90b6e 0xc5c1c086150c2e 0x1ce43e987e1094e 0x236416282c70f9e) (w 0x156c33648db8586 0x236436686d1127e 0x4ec09c8d788ab7 0x30e46c3840502d2))))) (q (q (q (q (w 0x1ffa49dc8d9126f 0x156c49d87a714fe 0x63c0f081d90bca 0xc5c52783810302) (w 0x23640178237003e 0x1e9e49b87608ab7 0x236c2ad8847002e 0xb0c16382c511b2)) (q (w 0x8dc00f802f0212 0x20bc3d3455b8176 0x211c00b84ff0f4f 0x156c44287e109ff) (w 0x8dc00f802f0212 0x24ec246455b8176 0x22142ae82c30d86 0x156c3cd8795062e))) (q (q (w 0x2ee01782370176 0x1f3c3f084a71115 0x24de23489b08ab7 0x1fe43a087bb1a75) (w 0x222c25384af0966 0x211c3d380169277 0xcf42ad89371276 0x4241618337058a)) (q (w 0x16c43ee493b846a 0x1f5c66b8ccd0496 0x14ac3ec84e30b6e 0x286418b895d0c2a) (w 0x1f3c3f087db094e 0x5a4676495d846a 0xfa405980af023e 0x120c55884cf00ee)))) (q (q (q (w 0x19b42db860508c2 0x236436c8801094e 0x14ac54386d48167 0x8cc3668a190a2a) (w 0x1dc0b480ae823f 0x1d6461c8d87080a 0x2cc08f850b0a2a 0x8cc11a822b11b2)) (q (w 0x2c0088698946b 0x32fa53fc823001e 0x19bc2588a9916ce 0x28d41718a7f18c6) (w 0x257411a822b062e 0xbb402c80bb1276 0x13fc11b801f005e 0x164084893b12ba))) (q (w 0x2ec11a802f05da 0x30e227fc237003e 0x12342a782e313d2 0x1b0c25383170c2e) (w 0x1e3c3c4879b0f2a 0x8ac11a823309fe 0xbc11b801f0176 0x177)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,15302295687),(7,15302295691),(8,15302295699),(9,657604719695413264),(11,5111523784331814568574492187418648),(12,5354796319609718360676985978626062),(13,12483739734),(15,1425454),(23,95667780067386),(25,127008760971407),(28,128106460790951),(31,1139543212648267957),(34,5132048863734215461716081843110041),(41,1139544311555596466),(44,1523798),(45,247610677466957843638193053736),(49,792729753094414482),(50,96768768655499),(51,129207784038539),(53,129207784136843),(60,66498447197151379519078544),(63,463914747386011655),(77,117112015749264),(89,188591534550558727034390102741981823695609859494346768),(93,623997042368898191730305867873),(95,707149264204210315),(99,101167351947411),(108,527418073891008798754985894024),(115,1103480875222524053),(123,616563056342643126408736858160),(143,41377109786084500421815849273077932079),(147,1058449279075877039),(151,139104664576086),(160,846779546028187787),(166,265738769448411174),(168,75263491412736369298186390),(174,950361788171845811),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,99515601338502),(209,194621209362531),(212,75262421181789881621930032),(218,10846928735012546469894),(219,10847144907794660253702),(220,626472922447477925940227072048),(225,100067236438150),(226,126456052433063),(227,90553272462162998081794106120263878185722773827321890),(228,126456052375686),(231,891353100192596835057327996998),(232,2271899778577775211286597128749090),(237,31240650976490800638201225251018629158),(243,163425616307353245215308726278),(244,436899197002973213),(249,601711705544336743432958910638),(250,128654538793098),(251,128655344099466),(252,5771632657),(254,134702322532448),(257,1139543212648169648),(258,75264598447103406402150460),(280,544997684566941737),(283,11678261401),(285,76471494611385897558933537),(297,186344749190250947118140055954282877945262851653697570),(301,282280554095039643588122443794),(302,23112091075059007236326896057624902597746759172130),(303,42041886283445288169215373937826455599),(304,828762948898046099),(311,55314259881071643736801327),(313,123314123386407213708361757),(314,1089973376620331187),(315,1089971177462849682),(316,517972787932512298),(317,9335174029561348718773),(321,112434676557185976996888658),(323,16617053857906804222971012032785301525),(341,42041886280947644289544189334855802928),(383,16980418716),(384,129207784259727),(396,562982392705753130),(403,2515266397298923014271456770277404),(425,14794739153262386675778),(428,9298280542513911234761),(439,702614322387746833),(440,98531217830747915955060808),(441,98531217821736868208263240),(448,4611951761045194137642),(452,9335115476167445512380),(455,127008761258150),(457,9335137998015148269772),(460,1121530462466408600),(462,128102769434758),(469,23019988986497381301572378148670201634036929388584),(470,56523185718672083380461606),(476,103916131229862),(479,563012079788089376),(484,129207784546474),(488,53198639723788536736989320),(490,6752183897313234911246),(491,138554573168781),(517,1053944579198673062),(525,134156727894228),(526,3984978655114472939567),(527,170161290062386623195773544304502014017570),(528,102158438020457321854566470),(534,112434676561689027270869044),(535,626470506366937860168507170961),(538,544965794837422121),(540,544988887400505376),(543,76171477301746170581098543),(547,1080992561818869838),(575,2434136767347830231678982132613144),(581,16644776088),(582,12215287862),(588,76473745663652073382305871),(600,15772450996),(602,123616354679154344234074141),(604,2515266406971510306941989988876316),(609,16913244316),(610,133605831188693),(621,194620672491619),(622,194621209395299),(623,16242262243),(625,15705358563),(626,16242229475),(627,136355885326525),(638,134156727779427),(645,76171514199765414210633904),(655,544992186337779753),(658,13282160193960348811304),(659,2434149150677748454006948261855266),(660,13282196226605859799080),(665,1121530463741853880),(666,76171477306280015973630128),(667,136355549880520),(685,9298280462788378198048),(686,53330340872209),(687,13429788193594314407980),(688,4280162589091381600311),(689,76171477315281164491440278),(690,1116992773615460380),(695,76473745663674069051441309),(696,138554371817676),(697,138554573168844),(701,4464621025927824343072),(702,1139544862318485597),(706,15906709713),(708,391843957598208019),(709,8597218681173656813710),(723,98410049232934),(726,136905506840755),(739,7545365893840334306228423008796724),(740,13724936101522781667380),(741,13724936103172250435636),(752,74962440810703991325704288),(753,9297978736459636949030),(754,22747295570859246414130456185824755234109928046626),(755,9298276039463032750258),(759,122408351372412926619615298),(765,76473745654662473696542925),(782,122408203798455938494070850),(789,12684034080),(790,14351864145614343323654),(791,56826413149136933286699046),(792,14499438098204019736582),(793,14315123789751604543522),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,76171513816885218781913120),(798,3350793),(800,3186959),(801,3186967),(804,78618235846694),(805,3350807),(806,623996742092798117550529847343),(807,3350811),(808,3318049),(809,14499591230488700059682),(810,14647165183078376472610),(811,14794739135668052885538),(812,1085492868750647441),(813,3187043),(814,1139547611231617208),(815,3186983),(816,3350823),(817,66524480462880),(818,16241819762),(819,14352080331592878678034),(820,1135043453593067613),(822,563013731606028348),(824,2028448957264014187361744988487686),(825,3187015),(826,14647165200672710262850),(827,1058470169796755611),(828,8707921660860506628166),(829,15052993570294320398402),(830,3285347),(831,12064621030353373036610),(832,1139536064882999453),(833,3948044634570407501871),(834,136351656394809),(836,3187027),(837,73451135930705168943153297),(839,9150674997646566547539),(840,8892393622247847895185),(841,15089999657227509891106),(842,14942313105852063088706),(843,1089951383434608754),(844,1080944184179867760),(845,702641815480746012),(852,2271899778577775247328590166507564),(853,32342160285477393178165327),(854,1116972981198831736),(858,1053922586415644778),(859,3948067152569081397327),(860,562999985160208413),(862,85771571437601),(863,15302295731),(864,42041886283445288206090839994584449169),(882,684627416971264024),(900,32439351377949),(901,563013181447299101),(917,136351656296505),(918,121502545084448),(920,819735405792378934),(922,837749804301860922),(925,80273610948686),(927,1474646),(929,80273610948698),(931,80273610948704),(932,7822338331537795268742),(934,76473745663677920026525849),(936,601692660903840130614291816495),(938,2454431560583041301546289728946210),(940,41377109994075657277240587071280242735),(942,8633918497494601515146),(944,16912908412),(945,4243215057748501389391),(946,51132592922694),(950,9187564044322335940742),(952,7545932871587363591546438876299346),(953,132506990280785),(954,436896998114123801),(955,9187564043226314031257),(956,1094503917570801798),(958,1012659133566734209357168435218),(959,544988887400439881),(979,41875732783960084500603146724416036988),(1037,15436513382),(1063,132505110683753),(1064,508960089509019718),(1065,1117024657036886086),(1066,125359158403281),(1067,1117019159009239136),(1068,846779546229465235),(1069,1094503917638443206),(1070,9335079443522337210568),(1071,569499570015554520924979322908),(1072,133606032556210),(1073,2028448957264014187371642338213922),(1074,544999333096513591),(1075,136129065544313698689311291361173350711330),(1076,1058448728514674830),(1077,6715177846115918069792),(1078,338961617621986868136570415024604266766383),(1079,828762948495417479),(1080,1094478076094898346),(1081,62126165450784),(1082,1080949679992873053),(1083,132506990280809),(1084,6752310054181652938822),(1085,481917598943272974),(1086,544988887064903712),(1087,8275470735617473646983039240699970),(1088,1094477525801844870),(1089,66524144877606),(1090,68723436617776),(1091,9298276039463032791218),(1092,109962371203209),(1093,9187041551993266470944),(1094,837771247731761298),(1095,1139543212648366288),(1096,1139547611231568050),(1097,80273610948694),(1098,1134987379708313724),(1099,1040432131049119914),(1100,16980418780),(1101,136351656362041),(1102,1040432131183337622),(1103,136351656386614),(1104,136351656443961),(1105,1121496924475826326),(1106,14315123807345938333762),(1107,16980418748),(1108,16309330098),(1109,103366643826827),(1110,136347227299896),(1111,6899852479376994861102),(1112,102814740168794),(1113,1062978718233223343),(1114,1139547611231699122),(1115,508963939007717424),(1116,9298280537558256320614),(1117,517964540790104090),(1118,1139547611231748312),(1119,1121524407836917846),(1120,1139543210634641553),(1121,1044962120432017583),(1122,1040432130981970062),(1123,9335137998015148032176),(1124,138548934582331),(1125,68722698223645),(1126,1089973374874959933),(1127,544997684231585830),(1128,1053905541636317280),(1129,9335079424828692971659),(1130,842269899086766219),(1131,9150670557827942875312),(1132,16711983288),(1133,343046001181160773924460318805454397767727),(1134,132505715417264),(1135,1002761658545695085601533558850),(1136,16912711773),(1137,138554573168849),(1138,4612167953619255418909),(1139,30789479956497),(1140,6494024117452704669832),(1141,132502963200105),(1142,626470504595802672282905280568),(1143,102816753819802),(1144,16616688732438838669006218255830958086),(1145,2028404384168011861222355525255174),(1146,544965794635972625),(1147,544998782736703544),(1148,1040432681274704047),(1149,91816133935174),(1150,119306676412550),(1151,563016481592983602),(1152,136349642858551),(1153,132506990485680),(1154,563016481593065532),(1155,463924642386993199),(1156,139104060121269),(1157,66524144861216),(1158,544997684231733304),(1159,1139543212648317098),(1160,8891875632415135498265),(1161,139102985822269),(1162,1139544862318485724),(1163,136351657132089),(1164,626470504595802672282905272376),(1165,517967838720778295),(1166,1117027414004408500),(1167,139102986403957),(1168,76471494584361000857124890),(1169,139104060407989),(1170,517946946456313882),(1171,614087776557536121857010753583),(1172,139102986403949),(1173,1134992874514612256),(1174,121509726724252),(1175,131947905556497),(1176,134698295296056),(1177,128100017651782),(1178,1135040155125456974),(1179,436896997912944672),(1180,8892267489015641079864),(1182,131953073455153),(1183,1134986277444886544),(1184,91812979466262),(1185,563012083009683516),(1186,563012083009585200),(1187,1026942225639637192),(1188,74962293209726508034818248),(1189,1094503917570900114),(1190,4612231007314721300512),(1191,5111783787408652626005325860470984),(1192,4612231017210057261081),(1193,103916399468630),(1194,136903694680169),(1195,101717040849048),(1196,1103484725190959258),(1197,129204361674891),(1198,41875732566055130612815322807741587503),(1199,134156727500899),(1200,616566985757385290859131642006),(1201,136905573728361),(1202,1094477526070542490),(1203,16644776141),(1204,4280162587991869898775),(1205,14564253830),(1206,11878727712),(1207,1094498968359362743),(1208,563016481593032760),(1209,563003285842837578),(1210,2028466290842674116885172300431366),(1211,127007620407462),(1212,1099011915513651410),(1213,134702188167317),(1214,68723235094557),(1215,100063276326966),(1216,563012083009732682),(1217,62871485144761566481203340),(1218,1121528813870252208),(1219,2028466291749516060052333485178886),(1220,8892267458776856264729),(1221,481939042305957930),(1222,134702725243050),(1223,463924643528040486),(1224,8892375547367540883505),(1225,343045836812805499781074294340606811840559),(1226,463919145969926223),(1227,76171477306249770208706609),(1228,76473745627645271965343897),(1229,693638465322098830),(1230,693638465322098827),(1231,136128068501605072126751667837006543773702),(1232,53332220174353),(1233,15089945614031377539106),(1234,53332488683545),(1235,508966138500882511),(1236,463919145969901590),(1237,87970996772879),(1238,62871706699349633019265160),(1239,5839020054),(1240,436897547668758560),(1241,133605831123122),(1242,4169428084752130891850),(1243,121502545149984),(1244,563003285641101341),(1245,563003285842886688),(1246,75264524628594220208431249),(1247,508966138030972975),(1248,626470504595802672282905272375),(1249,1094503917638443208),(1250,1035929081647349934),(1251,129758144512204),(1252,3288653839),(1253,950360688727310483),(1254,544997684231815238),(1255,508960090381549647),(1256,1121529913046130869),(1257,117570471157442691406618630),(1258,127558852821192),(1259,127007015641187),(1260,74962256293719262832951494),(1261,1121530463808970968),(1262,69517071955980309653545007),(1263,1121529911972389045),(1264,62129655382033),(1265,851282596369686674),(1266,30789077303313),(1267,623996742166823858302160109778),(1269,53330340937753),(1270,129758144512075),(1271,1121529912375025817),(1272,1121530462130856089),(1273,68723436568618),(1274,1121528814205984976),(1275,109406776320014),(1276,53330005327897),(1277,76169041687463665823301664),(1278,5132063720828075593136589228089391),(1279,131957033582792),(1280,15302295723),(1281,828762946549137542),(1282,9298244509318241714317),(1283,103366643826845),(1284,2515296122368525333366585419956258),(1285,616567590700032066020191707281),(1286,130307362480202),(1287,124806851911818),(1288,164715443065075300034506961113725666656290),(1289,1085496716571312273),(1290,53332488683549),(1291,9335147005214604058805),(1292,8892375547367540875313),(1293,123616539322239865447612450),(1294,73448811145482248806547516),(1295,102265051635847),(1296,85218258731082),(1297,133603012305043),(1298,75264635322574957228515506),(1299,94012271190066),(1300,517972787932577842),(1301,1094477525197996179),(1302,30239321489425),(1303,12683968544),(1304,98414009008210),(1305,12483723322),(1307,16617195862012337906097615151594356742),(1308,5111781311226120680893853790036017),(1309,2434166482744992868098160277864488),(1310,1139543212648317132),(1311,14462751814677760114728),(1312,2271889873848535090615370251567138),(1313,2535581007851665260734022372622370),(1314,134702590533720),(1315,481939041164943371),(1316,1121528813870399688),(1317,136903694680181),(1318,9187451394952519974969),(1319,68723436552224),(1320,468430992672743503),(1321,1121528814205984944),(1322,114905475383328),(1323,36998029191037158780232007491029696980681595936834),(1324,4280162584141565976599),(1325,481935743771099215),(1326,8597223194669492920470),(1327,117269494126185788209430562),(1328,132506989699153),(1329,1062978719844114637),(1330,396364601266618375),(1331,1121529912375042229),(1332,1121529911972421813),(1333,1094504467595583690),(1334,3800470679781707800623),(1335,4464621029227030569039),(1336,9335147008513407770828),(1337,1349331213576545571999998308215360579118039069),(1338,626472622319213125292392939705),(1339,720660613043462279),(1340,1094504467595583709),(1341,9335147005764091478195),(1342,8929066404872709161106),(1343,16107602032),(1344,517963990832963606),(1345,4612231007314721079328),(1346,16617195862012337906097615703833329682),(1347,3837386685927263756335),(1348,8965959894120512241802),(1349,534854176828936409132123234440),(1350,9335043359741414146080),(1351,2515308503280075497716417898545186),(1352,12415631392),(1353,1085494517279621265),(1354,508960090381475872),(1355,17614299407965097948433072918719152194),(1357,1044962122311057582),(1358,1139544862318362829),(1359,8929061901822569136274),(1360,1089998115900416135),(1361,136905573728345),(1362,136905572950073),(1363,9187577480348923559968),(1364,12415533088),(1365,108807751488354105707266086),(1366,563003285574426704),(1367,127558852821209),(1368,1121521666105114777),(1369,13097638680887109738530),(1370,29922832695026112912244742),(1371,517963990832963654),(1372,544992735422455841),(1373,8965964399367460831366),(1374,1094478076094898330),(1375,68723436617760),(1376,1121530463204597941),(1377,1139547610493149365),(1378,1139544860908806325),(1379,1139547609687875765),(1380,8929070911221921120426),(1381,544999334170386488),(1382,842273746773524627),(1383,72844274430684240938721335),(1384,14564253847),(1385,9335174030110232223920),(1386,842273747780214938),(1387,1139547609419415733),(1388,1139547609687883957),(1389,9335137998564903846064),(1390,87970459901975),(1391,87971266150423),(1392,1139544312226742453),(1393,72846340947973834312122568),(1394,594280736224122446237604962351),(1395,1135041812513890484),(1396,124801549918246),(1397,94015492808802),(1398,414381199000559645),(1399,74960116133580106965155888),(1400,614091710584585833374241325254),(1401,720662262310920334),(1402,68613440138143526198296711),(1403,57128644878783260614418486),(1404,819741454247182390),(1405,94011465785358),(1406,76171476923422911161360416),(1407,136351656902713),(1408,1058448728716075162),(1409,1094503917571096746),(1410,8670811983992216232071),(1411,1058448728715903115),(1412,8928908745346887942176),(1413,9187577552374452387993),(1415,5111781311523297655858220520276008),(1416,14315123789751940145186),(1417,626472924402823827392991469615),(1418,1121528813870317752),(1419,32439150051353),(1420,14905419600110645796898),(1421,851283146058317978),(1422,102816485294234),(1423,1099011912359174291),(1424,9187527987483609186358),(1425,100067437764751),(1426,436899197137166362),(1427,819738701575143457),(1428,133605831155925),(1429,792729752825897095),(1430,1058449279075868826),(1431,9298276005921082015792),(1432,72846377854976078946623630),(1433,14564352146),(1434,1139544860908757171),(1435,8633913992245169733770),(1436,129207784259722),(1438,1121529913046163637),(1439,103366643761299),(1440,87971266215951),(1441,130299309342762),(1442,1103514961828012178),(1444,8375285728059813453871),(1445,8670879535234290417712),(1446,96218677100583),(1447,75259875414005870571700246),(1448,98416425255046),(1449,8966135548799832473746),(1450,8633913992245169840270),(1451,8929066404873044705419),(1452,211690075019395083),(1453,788210208669253766),(1454,8523413685532976595083),(1455,83569394008097),(1457,32438814482449),(1458,131951059804241),(1459,4888496501716447139873966791254063),(1460,8670987639222433071242),(1461,6272586602631016144947),(1462,1040450824424702118),(1463,62125561430054),(1464,9187573052624927678560),(1465,76473745663652078550220953),(1466,1139544860371943580),(1467,16711983320),(1468,15369437304),(1469,517946396499173414),(1470,508936997617008665),(1472,2213875028714240466983),(1473,18136064262251954406039599),(1474,100065759912075),(1475,66528238821401),(1477,101167352037514),(1478,1035927976296177703),(1479,1098993769745629280),(1480,1121528813870399654),(1481,84122774093914),(1482,139104933011682),(1483,136905574211810),(1484,463918595744325646),(1485,508963937799503889),(1486,69823804929912089393676462),(1487,508960089509019662),(1488,62129655578671),(1489,103366643761291),(1490,125356406603951),(1491,846779546095444138),(1493,1135039612953886896),(1494,53332354408465),(1495,99517547561103),(1496,127008760971398),(1497,1094503917571063974),(1498,1094503917638443174),(1499,102816753819818),(1500,1139544862251368636),(1501,127008760971335),(1502,14832787602),(1503,1099011914573693074),(1504,23112682179565730624924868906991285049946991353884),(1505,563003285641101329),(1506,85221144526906),(1508,1116976276981891161),(1509,833266548525547670),(1510,837755298839748666),(1512,1139543212648366256),(1513,2535600817310809674953263623241762),(1514,481935193277063238),(1515,96217066496016),(1516,73146948904731627220058258),(1517,138548934877277),(1518,1139547611231781052),(1519,2028466291749516073564784185065478),(1520,1040455770549117063),(1521,842261101517365390),(1522,56825417187140972093505674),(1523,1058470169796796554),(1524,1058470170803527855),(1525,15504023778),(1526,96768768532615),(1527,648571678695759951),(1528,481935193277063182),(1529,544997684567400496),(1530,544997684567400495),(1531,134705611301043),(1532,96768768688143),(1533,1139547610761617589),(1534,1139544862318485692),(1535,481935743771074586),(1537,1139544860908757149),(1538,1139547609419391129),(1539,72846303928360151267745866),(1540,517972787932479526),(1541,10201538649),(1542,136349643120727),(1543,84122774093878),(1545,16644243545),(1546,83569393999950),(1547,1103483076057931942),(1548,1053925882802675799),(1549,1089954680358510679),(1550,626472923480504640305651679378),(1551,436899196936232992),(1552,76472675504782428916056208),(1553,102816149790859),(1554,103366643851411),(1555,127555698098265),(1556,5771632669),(1557,16711983256),(1558,6936818041062713122950),(1559,1103511113872875695),(1560,9334899240155627520048),(1561,76471494575357100204613680),(1562,626472924181670084433241415833),(1563,112163810410637),(1565,65288783476248604570755208),(1566,9335156008563756302517),(1568,53330273763357),(1569,75263159357832243644145800),(1570,73146875099735434166681735),(1571,14564303000),(1572,544992736026746935),(1573,9335119983613550919734),(1575,517972787999858726),(1576,1134986279256858705),(1577,702640713217220636),(1579,468430991934480422),(1580,101167352160403),(1581,14027415690),(1582,851281496925184150),(1583,15772459234),(1584,1925349),(1585,16175112368),(1586,1135033558256771143),(1587,76471494611385897223389216),(1588,1094498966211616915),(1589,792729752087707787),(1590,1117024664487215270),(1591,125356675096723),(1592,792729752423284875),(1593,134156727894237),(1594,815235655328219274),(1595,1062978719843827886),(1596,828762948495360138),(1597,824254949210833034),(1598,1121523863249158325),(1599,79172421288017),(1600,9187523484988258820246),(1601,1135039063265132714),(1602,8412526041761280245894),(1604,16644472952),(1605,63228361768982),(1606,133047350132758),(1607,1135040155125456982),(1608,128103306305670),(1609,8892389116999019921579),(1610,76171477315281164759933111),(1611,522480785270988887),(1613,1859764),(1614,125356876423347),(1615,1026919682295283846),(1616,1085463728873414798),(1617,626472924403031012768000442525),(1618,18777373921608059924081185396179214370),(1619,1139547609755197624),(1620,139100906020960),(1621,8670987630975357599883),(1622,1040432681274720431),(1623,1026923531727200406),(1624,73448811145479500027363354),(1625,517946396499173398),(1626,124807120625834),(1627,136904432885943),(1628,1139513522210095258),(1629,824242304827080728),(1630,12080840728),(1631,15704948842),(1632,1474638),(1633,1035927975088218151),(1634,596724882331965215248094732321),(1635,1139547611231748280),(1636,8486340006664909479994),(1637,7181434955),(1639,435807788576083382161075789874),(1640,702641815480746077),(1641,1474656),(1642,8633913992795529527434),(1643,481918149437308975),(1644,8412526025818495827984),(1645,96218677297287),(1646,1139544311555645621),(1647,62126433886240),(1648,265742617134940179),(1651,70730646359605113329934350),(1652,134702725259445),(1653,563013179299782698),(1654,623985859804967667872587481233),(1655,842258350858829885),(1656,136901614051406),(1658,132502896590993),(1659,720660613043437703),(1660,463901001410535438),(1662,123315045737123898500644930),(1663,544988886527975456),(1664,1040432681274515591),(1665,1116992768917864480),(1666,544999332492484681),(1667,9150666051479267631279),(1668,689133765914607694),(1669,103366643761309),(1670,76171477306249770208510001),(1671,1040432681274695833),(1672,9187523509178923942041),(1673,1058442681200525451),(1674,1058470169058599051),(1675,563003285842821152),(1676,9335169524304802873450),(1677,1121530463808970936),(1678,97315168149560),(1679,62129386938385),(1680,133605830836370),(1681,436899746691678225),(1682,132504641470601),(1683,68725718564893),(1684,52896777221785699945472050),(1685,57128423450335020332531856),(1686,126456052375695),(1687,436899197137412125),(1688,1139536062735409306),(1690,1139547611231649980),(1693,2028448957264014187371642673815586),(1694,34760565381070958293868591),(1695,1139547611231772903),(1697,5132046386646686923460089256059025),(1698,508960090113040416),(1699,133605965127859),(1701,15906275499),(1702,941308952808382478),(1703,1026921882392625298),(1704,136129065361747254362354914651121987682338),(1705,1121499123901980851),(1707,4243233072696968011855),(1708,7890085144293779429479474461425679),(1709,9335174031207529119901),(1711,319903810177616488525434751692747020042287),(1712,1026923531659845782),(1713,98410317701146),(1714,626472924403062515974219817094),(1715,5132066196708080259836603215093819),(1716,626454483856473270054340141088),(1717,8121000024),(1718,94011398602766),(1720,139100838912180),(1722,1139543212648333492),(1725,436899196801646618),(1729,125356406341648),(1730,16443539635),(1732,626472923923203966880659480721),(1733,75264524628591471094071449),(1734,55617266144289887205113992),(1735,76472675473257231524511897),(1736,68915560944099691349614727),(1737,67129725839514305318606327052386033698),(1739,76473745663680669274734694),(1740,614083548232036799565406584952),(1741,6899775871448246394894),(1742,16443097184),(1743,563009331076210741),(1744,265738769448411150),(1745,75264598429046121972506671),(1746,9187564043225642942560),(1748,1139547609419161696),(1749,9150404784418038702128),(1750,9335147005764628701372),(1752,4612194984015663063088),(1755,689133765914607702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076445 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a27fc1790e25 0x185c16382c50352 0x1c1c38983810c2a 0x1ca438e870d0e36) (w 0xd0c19f81790586 0x5e431d42539192 0x145442f463b8e26 0x1c34391899114a6)) (q (w 0x185c445854f02f2 0xa1a337c2350456 0x52c2078341126e 0x4c457681791af6) (w 0x20b43e588070e52 0x8bc31d866f0ebe 0x23245ed8253045a 0xbb402c801f0176))) (q (q (w 0x265c21f40bb805e 0x52e3f0872b110a 0x1abc2a5839f0b8d 0x7840ec8657107e) (w 0xe04165818f03ae 0x19b414484f1058e 0x368431c4253862e 0xfac452867b1ab2)) (q (w 0x133c3bf82d70b86 0x1cbc3c1889f0f32 0x13c4144854f04a6 0x1a14253866d0c2e) (w 0x219a129c317110a 0x273c2918521094a 0x194c0d78a3e850f 0x1d7c3cd84350bc6)))) (q (q (q (w 0xf6c10a4289905a 0xa2417882ef093a 0x1f2c143877f099e 0x1692144c75f105a) (w 0x10d612a83db882a 0x2754425852189ae 0x171e5498bab1386 0x28140f984351095)) (q (w 0x135c06e815f0146 0x20e42e38a9b0ec2 0x128425284a30eaa 0xc4414388470512) (w 0x312419f85150626 0x5c42682cb08d6 0x1d7c41687cb100e 0x52c08482530f36))) (q (q (w 0xbc17680590176 0x25ca0f9c237003e 0x271c1d084e10d1e 0x11a43558a390d52) (w 0xfa42028aad099e 0x153c3e486dd0b22 0x19b430b8acf09e2 0xa1e1158317094e)) (q (w 0x213462485150b8d 0x19344c98287002e 0x8b4119843f1a1a 0x7cc00bc22b046a) (w 0x16405d814b0212 0x7ce00f802f05da 0x2bbc1a181790e51 0x2b3c143884c8513))))) (q (q (q (q (w 0x10fc686864d1326 0x8ac11a822d0466 0x7cc4648bdb0512 0x16400f80bb0296) (w 0x158205dc02f05da 0x1f7435784630b96 0xce42b7865709a2 0x17a430582c3058e)) (q (w 0xc4c3ea87d30e72 0x15843ee41f38622 0x362466042878b6e 0x7cc43981810d92) (w 0x7ce3ed87d50f9e 0x1892144c5b70ac1 0x362a21fcd35050e 0x12ec25081f319e2))) (q (q (w 0x1f543e7843f097a 0x15bc143860483e7 0x2ac40f9833f0586 0x1f3c21f87d5097a) (w 0x7ce62087850e26 0x200c12a89691965 0x153c3118bdd0b6e 0x6a44df8c330586)) (q (w 0x134c49b887e850f 0xb1c19c863909a2 0x172e6c4825e8b8f 0x171c1a281810d9a) (w 0xc4418982871002 0x1fec3dd87410ff2 0x26fc12f8800850f 0x189431385db0a9e)))) (q (q (q (w 0xa1e3fd82870942 0x1d4c41087c50b8d 0xab22f1c2c30352 0x149a31dc21305de) (w 0x30cc2c184ef08d2 0x1c2326c3f3137e 0xe841e1849d009e 0x118c355867b0abe)) (q (w 0x126a027c4cd08d2 0x19ec10a840f05e6 0xfac1f780719ab2 0x18fc353804f099e) (w 0x1f1431986550c72 0x6bc0d3864d1042 0xd140c0863b031a 0x31042f4860b0bc6))) (q (q (w 0x97a1e1c3110626 0x1344230855f980a 0x178e161833911b2 0x13c1a3834907c1) (w 0xd2c22c404f899a 0xfbc038864d868e 0x1a9c02784cf07d6 0x18cc32a86390c7e)) (q (w 0x13a42e586d080e3 0x6040c681a700e2 0x15d42f183450c76 0xc4c620860b0786) (w 0x20f2274c2870622 0x26fc42185e38ace 0x16dc2a78561083a 0x128469a86250c4e)))))) (q (q (q (q (q (w 0x2002143c28709d2 0x13a646c86cd0b96 0x4cc0ec80f31569 0xbdc5a785a5026a) (w 0x195e12a84151242 0x195c42185cb0db5 0x13a646c856f09d2 0x13a40d484c91865)) (q (w 0x60416182c7058a 0x6a61438343067e 0x18ec0c081a700e1 0xf0c2e38575068a) (w 0xc441898c410c16 0x18941448724850f 0x195c39243c39a6a 0xb0c16382c516e6))) (q (q (w 0xf0c2508287067e 0x1c5c38d87070e22 0x1e4a0d4cc410352 0x153c20e89bf1896) (w 0x188c2ed848c850f 0x7cc0d48789050e 0x6a611b801f005e 0x17640bc8315154d)) (q (w 0x128434084c10e26 0x1b2421f8ad31182 0x1f3c3ea87850fb6 0x20843e2886283e7) (w 0x301412f83c38ea6 0x118423183eb16ee 0xcec26884d3126e 0x8bc11682350622)))) (q (q (q (w 0x2304558855e887f 0x13063fd86cd1002 0x208c3a684991075 0x82c1628b7a8abf) (w 0x8bc12a865705ee 0x157e2af88428adf 0x97a2e5c2e304bd 0x318c2e584e904fa)) (q (w 0x354212fc4c10abe 0x1d5c3e3882508c6 0x2dcc26884d3126e 0x1c82274c2c3067a) (w 0x195e392874d0932 0x5e41a082c509d1 0x157c631825f0cae 0x8bc116843f0ade))) (q (q (w 0x8d411981f30982 0x178c2af425f8456 0x16dc2a78561083a 0x128469a86250c4e) (w 0x8cc0f984c104be 0x1e5212fc22b046a 0x97c143878f15b6 0x8d411981f30982)) (q (w 0x8dc00f81a90456 0xbc1768059005e 0x69c52041a98176 0x9741898311035e) (w 0x133c1c2833f0c76 0x31242358c670476 0x8d44e087da83e7 0x1f7c39581f30456))))) (q (q (q (q (w 0x1edc39c87d30f0a 0x135c536883683e7 0x20fc42489c714f2 0x128435584bd0ac2) (w 0x189c40287270b6e 0x30cc2a7846b0c46 0x97662083f3137e 0x6bc0d3877f1481)) (q (w 0x18ec11d83130622 0x1a14624890b067e 0x8ee3fc8741100a 0x1f24414875b0b8d) (w 0x13c4456425f8596 0x6040c681a700e2 0x310412f83450c76 0x3462038c3110626))) (q (q (w 0x16dc2a7841d10ca 0x346212fc6250c4e 0x249c6ac842f10f6 0x1a840278529099e) (w 0x194c31c863f0d4e 0xd0c62086330caa 0x20a43e482c5058e 0x157436e88450eb6)) (q (w 0xb0c5bc868106f6 0x1284038833f0596 0xbda027c60b04be 0x13c0ec8213054a) (w 0x1284038833f0aca 0x182c12e823b04be 0x133a027cc4103e6 0x16dc25085f314c2)))) (q (q (q (w 0x30cc31186270f2a 0x1e2444f8799050e 0x2002027c1f3009e 0x34ea038c8051382) (w 0xfac3e488290eb6 0x24dc235823b88c6 0xc4419d84d109a6 0x134c49b823a84bb)) (q (w 0xcf416582c509a2 0xdec29489268477 0x12ec34086a11a86 0x211436e87270ca6) (w 0x10be41588290eb6 0x1a54292840f1329 0x2c6432983eb0d42 0x35ac26787530f8a))) (q (q (w 0x11ac62489c10efe 0x8b411a822b085e 0x10be250822f0466 0x5e4217824d1705) (w 0x128412e823b0682 0x8d4115807104be 0x1c44fe879480e3 0x6a40f9804f046a)) (q (w 0xbb402c801f0176 0x2ac4525404f805e 0x23642a785690c26 0x18144de859080e3) (w 0x185430b85b70a9e 0x2fdc29940bb91b2 0x66436f8d010f4e 0x210409d80811672))))))) (q (q (q (q (q (q (w 0xbe418b88c90fc2 0x1f40b6812d018e 0x9bc109821703ae 0xaf412582bf034a) (w 0x1b7a063c2e101fe 0xc5c46488470f4e 0x1ae405987228353 0x142a059c8471002)) (q (w 0xc446c80b30eda 0x92c17c812d02da 0xb8407f82bf057a 0x8ac11a82330352) (w 0x8dc00f82e1018e 0x742059c04f005e 0x31e267861707d6 0x2bcc09d8d910331))) (q (q (w 0x69410b807d02da 0x20bc07f82bf057a 0x7ce16e87608353 0x6a618b88c90352) (w 0x92c10b89ab05f1 0xb0c15f82bd034a 0x3fc0d4823b867e 0x1294251867a8353)) (q (w 0x1f8431c825d126e 0x1d7c41687cb100e 0x8b4188833b062e 0x11ac662425f845e) (w 0x1f843ed84a71506 0x295a217c7cf0fbe 0x18cc0ce89910d12 0x17e42e285c30a2a)))) (q (q (q (w 0x107c23585950bee 0x1eec4028b0f1002 0x1c9a20fc7f90e82 0x5e4230843f9b32) (w 0x16441f484d3099e 0x13062a784a7108a 0xfa41f585910785 0x1dfc2e285c3099e)) (q (w 0x185c2a784c108d6 0x8ac20f84a70cda 0x13061f48938883f 0x8ac26884cf067a) (w 0x364c49b869489d3 0x7cc0904525867a 0xd8406f815f0142 0x14542c98405080e))) (q (q (w 0x129425185250bf2 0x11ac27484a111c2 0x201c42686df108e 0x1d7c417882d0f96) (w 0x8bc12f842f083e 0x8ac11a822d0466 0x7c05980ff0352 0xbc1768059046e)) (q (w 0x71c2fc40a1809e 0x133c19c83fd07f2 0x2842059c46b09a2 0x16dc2a785f30462) (w 0x129425186250c4e 0x2ce23580b30942 0x30d45798c051839 0x85c38987d900fa))))) (q (q (q (q (w 0x2de41768c4104de 0xb8415f81a50bd2 0x1b0436440df81fe 0x8ac11a82330fb6) (w 0x17a45bc80ff01be 0x356c42140df85c2 0x6a640087231242 0x1c5c3ff8c351945)) (q (w 0x71e17085e916f2 0x356c09d8d910d2d 0x6a40e389211ace 0x5b409680cd05f2) (w 0x9bc10b81b900fa 0x17a45bc82ed1882 0xaf412582bf034a 0x5b20dcc0ff05c2))) (q (q (w 0x6a409682f30c92 0x31bc34c41a9862a 0x4b40b6899d0062 0x2de449e81a905f2) (w 0x92c15f81a50bd2 0x8d407f82e1057a 0x2de436086cc8353 0x1b5a0e3c2e10bd2)) (q (w 0xb842f48b790d82 0x189c1f4872c83e7 0x2ad212fc5670406 0x150c09a8133010a) (w 0x7841d282fd0432 0xc4419d825f03e6 0xaf412582bf034a 0x8cc116822b05c2)))) (q (q (q (w 0xc43b6441f845e 0x7cc0968bd102da 0x71c20f8cd705f2 0x6e411582330352) (w 0xaf412582bf01be 0x2ca06fc0ff05c2 0x1342059c3130622 0x12840d4c5f70672)) (q (w 0x159c31186270b6e 0x1f6423580b30fb6 0x1edc39c87d30fbe 0x11ac61940b38f9e) (w 0x10fa0dcc8051002 0x3fc619846108d6 0x2ce46c8819a838f 0x75c0b68af30276))) (q (q (w 0x69410b821300fa 0x9bc41d8823057e 0xb74258441f81fe 0x1c8c41d841f085f) (w 0x107e07f826f1046 0x5b4579813b0d69 0x36440d2821700fa 0x85e40f80ff057e)) (q (w 0x1c8410b82dd197d 0x16a42d08848842f 0x10fe26b85b70496 0x271c21f842f0579) (w 0x159c07f8727097a 0x11ac0d4443f89f2 0x189c2db84a1087e 0x107c10b85670c46)))))) (q (q (q (q (q (w 0x9bc11d80b3038e 0x3412059c0ff1882 0x189426a86950b6e 0x128c19b833d1b26) (w 0x13a447684a1094a 0x1f4c3ef87db08d6 0x8ac3e787b70e72 0xcec6b441a9846a)) (q (w 0x188c52282bc838f 0x107466b854f0496 0x2ce4637819a842f 0x75c0b6899d0062) (w 0x92c17c82f7025a 0x208c07f82bf057a 0x20ec20fc823085e 0x11ac0e38217085f))) (q (q (w 0x3fc49e88451002 0x107441f41c7846a 0x189c2a78919100a 0xcdc12e825f0942) (w 0x149210bc22b0676 0x13a448c84a50946 0x1f0c40e874f08d6 0x85c115883f0ffe)) (q (w 0x5b40d2864884bb 0xbec125812d0582 0x97212fc1e119ae 0x318c10b825f118e) (w 0x2cc11581a9038e 0x13c05080df01fe 0xbb402c8237003e 0xb141d5404f805e)))) (q (q (q (w 0xcfc3ed8785058e 0x210425387fe8143 0x180c14e83328167 0x37e1f985830a2a) (w 0xc3c19f82c305da 0x20ec0f083808353 0x6a60d48795108e 0xb1c16281d90bc9)) (q (w 0x1e5442387530702 0x2840d4853901be 0xcfc16185e905da 0x236c3c240a1861e) (w 0x16dc55180c681bf 0xb1c162866d03b2 0x20743a780b30702 0xb0c3c988410ffe))) (q (q (w 0x18d433540c7867e 0xa940e682db0f06 0x2140c8827f017a 0x335c17d82130106) (w 0x27720d4c1e110f6 0x10142c689f50a2a 0x13c40e841c78d9a 0x19b40c781d90c2e)) (q (w 0xb141638381094e 0x2a1c45c4217867e 0x1b7c202858d0a2a 0xd0c0c081c7042e) (w 0x294210bc3b30aea 0x31dc28a8b2109ae 0x85c36184050b1a 0xd0c0c082ed0ad2))))) (q (q (q (q (w 0x31e1878575018e 0x362c30285dd0665 0x37c0d480c71562 0xb0c46c80a10aea) (w 0xbb41878109067e 0x287442140a18bd2 0x335c1d2824b04aa 0x2dec10589f2818f)) (q (w 0x20ec436884304aa 0x129c445833d018e 0x1e5442388010fb6 0xcf44ae40c7846a) (w 0x20c206fc55b0f0a 0x14542958217950e 0x1e4c42087ff1432 0x71c2fe8d8a84bb))) (q (q (w 0x153c2d889b30b1e 0x200c505875109c6 0x71e63188070d9a 0x150c2778ab30345) (w 0x71c1d2841d16ce 0x8cc1158255049a 0x71e125819103c2 0x25cc50e897f0f2d)) (q (w 0x71c3c4879b074a 0x37c12e8cd70496 0x271c2e784e4838f 0x1c46c5860514a6) (w 0xcca038cc631562 0x284c038825d85c6 0x1c618788070d9a 0x2ec28a82e30eb1)))) (q (q (q (w 0xc3c08f84a71432 0x212a05dc22b18c6 0x18142db85cf0ac2 0x284c12e8ab11b16) (w 0x8cc03880bb0dbe 0x1c6176822b18c6 0x2c842a7836b0cf1 0x286450986170a2a)) (q (w 0x1e243cd86c3094e 0x31c06f81c700e2 0x28411582350466 0x7c1768059061e) (w 0xaf4147833280e3 0xbb403880ff05c2 0x5c1298b2e80e3 0x317200bc30f0296))) (q (q (w 0x5c07f833305ba 0x16400f810900e2 0x5e027802f05da 0x2c2a038c17914e5) (w 0x28646c861b0ad6 0x2ee389832f1981 0x1c84063c32f197d 0x236419784b081bf)) (q (w 0x346c536871e823f 0xcc463b85db09ae 0x47c38b870d0556 0x2ec0d480df0142) (w 0x424620833f0586 0x17a418782ed003e 0x47e07f823a8177 0x2ee187801f0176)))))))) (q (q (q (q (q (q (q (w 0x23045588c051981 0x52e3ea86c90fb6 0x6a641d841d1001 0x6a42b685cb1615) (w 0x6a627b854f0c36 0x150c42184d71169 0x335c1d2824b04aa 0x20ec400879503c2)) (q (w 0x94e4ee8788838f 0x1e4210bc2170f25 0x107435b84ef11e2 0x5b407489af042e) (w 0xbec17b812d0322 0x1f41068083010a 0x14541f4825319ce 0x71c2c7859114a6))) (q (q (w 0x8ac187814b0352 0x2ac46028b128297 0x318c11986d51426 0x6a62b3822b14a6) (w 0xdac5cc89c90a09 0x80c28a83e90352 0x210a0e3c22b17a2 0x1e5421a8a6d1b2e)) (q (w 0xb0c1058b7a842f 0x31dc12a80a105ee 0x85c26b8b951086 0xbb40e388010f2a) (w 0x2ba2050c235061e 0x2f440d789c70a2a 0x1f6c0d48a130ace 0x52c05087850d92)))) (q (q (q (w 0x8cc11682350456 0x7cc41d40a1845e 0x359420f893c8297 0x4b40b680310296) (w 0x8d4115825f05f2 0xaf412582bf0466 0x2ec05082e101fe 0x7c18782ed00b2)) (q (w 0x20fc62487928143 0x1a7c12881a28177 0xdb409a8637156a 0x64405e8543068e) (w 0xe9435b8bd505f6 0xfa405d81e119ae 0x8ac2c785910a2a 0xac205dc22f045a))) (q (q (w 0x6a60d2814b81d2 0x71e12a8b8116f5 0x16bc2d880d11119 0x132c0638bc083e7) (w 0x2b3c16580710682 0x1f0c40e874f08d6 0x187c143841d107e 0x8b418780bb0a9e)) (q (w 0x2a3a05dc22b045e 0x71c66b8437049a 0x1ffc2358acf0bee 0x1fe43a088050d0a) (w 0x8bc116822b0f12 0x124c5048540818f 0x2b3c17d824d094a 0x1f643ef81e119ae))))) (q (q (q (q (w 0x2ec39c87d30f0a 0x8ac305830f018e 0x2ee117822d046a 0x150c2db895f1085) (w 0xe942fb81c70496 0x11ac16581e119ae 0x1f6c41d88010f2a 0x8d418780bb108a)) (q (w 0x10d427088488177 0x31e26b8c49124e 0x1e6410bcab909a9 0x31c3ef4253913e) (w 0xfa41298c49100a 0x2f441018c770a2a 0x31e11582ed0ace 0x5762d7815d0b61))) (q (q (w 0x57426b84e115c9 0x1c8c2db8843065e 0xb2c03885f7038e 0x1d4c41087c508d6) (w 0x31c42287db0f2a 0x8d418782ed0176 0x37a05dc22f045a 0x20743a7846b00e2)) (q (w 0xc3c41f87d90f86 0xb0420a8a3080e3 0x235c27085091092 0x85a063c4d718c6) (w 0x31c40240df88d6 0x31dc28a83e901be 0x1c42b38bd10406 0x10bc49e40718456)))) (q (q (q (w 0x2ec07f825f00e2 0x8b411a830f05da 0x7c1768059045e 0xbc02780170142) (w 0xcbc48b4071846e 0x310419f811f0aca 0x5c0508071061e 0xbc11b801f009e)) (q (w 0x240c224885c802f 0x2a2017c6230c4e 0x13e08e8ab100ea 0x23044058ab11b51) (w 0x8cc36782351022 0x18d2038c22b0ede 0x6b40788075826a 0x32cc18789211632))) (q (q (w 0x71c2cc85bd16f6 0x2f42050c561086a 0x2d9c543880f0a2a 0x135c26286208177) (w 0x78420e85430a9e 0x174c3fb87d11996 0x31c538880e818f 0x2ec4068a9306c2)) (q (w 0x205445080a11026 0x1d14404878b00e2 0x1f443f2880b0f7a 0x8d440888c10fee) (w 0x5c3b782330d9e 0x107440740718456 0x204a050c54f0ace 0xb0412584e107b6)))))) (q (q (q (q (q (w 0x235c63b84d70a12 0xbc187825f101e 0x3fc4b080a10b1e 0x204436788c100e2) (w 0x8dc11582350466 0x1dbc3e887e51016 0x1c600b87f705da 0xc3c63b8cd7101d)) (q (w 0x2ee176876f0c46 0x15ac28a8ab10c01 0x1074408880f0afe 0x135c05d854f0142) (w 0x158421a82550b6e 0x331a05dc76f1016 0x2a1c26b851503e6 0x150a06fc5cd14da))) (q (q (w 0x332c0f080c709fa 0x37c4068d3f101e 0x1f9405d88130b9a 0x1fdc176876f0fa2) (w 0x162431a40bb8f16 0x20410a81df05de 0x69c0ce86510306 0xc4c188863b035a)) (q (w 0x2284485833f062a 0x4243c580bb102a 0x1f943de87451012 0x1c400b876f0fa2) (w 0x202c61a8da88177 0x37e2f08622818f 0x1a5426d85bb0b3d 0x18cc1f883ed0cb6)))) (q (q (q (w 0x8c45fa8581033a 0x37c2a780a11022 0x1d144048813082a 0x47640a876f0f7a) (w 0xdac26b8bf710f1 0x29e425e880d138e 0x5763e886230c4e 0x2fd44068a1719a5)) (q (w 0x5742a780a11022 0x1c640638815023a 0xc541898311101e 0x1f9411d826f061e) (w 0x3fc3fb876f0fa2 0x31e3bb880c8143 0x2ea08ecc6f1a9d 0x5c11b80710142))) (q (q (w 0x203c180816c80e3 0x135c09680e903ae 0x24945a789f319ae 0x1f9420a8255086a) (w 0x2e5a050c7f7062e 0x203453684d71b3a 0x2ee3c5876f1b46 0x196c40684dd14d9)) (q (w 0xb1c4078633040a 0x75c0f081d9058a 0x204c05d8381110a 0x1f943a288090142) (w 0x1e2c3b787d1062e 0x13741268ab28143 0x6bc5368b671106 0x194458c415d8456))))) (q (q (q (q (w 0x78447283190306 0x2d745b441d98466 0x203c2708a13173a 0x5744068a9303b2) (w 0x71c40886cf1026 0xd0411582350466 0x28440a88a11b56 0x202411b81090f16)) (q (w 0xc5c17687e50e8a 0x1f4403887f7102e 0x742050c0170ede 0x184c25585a304a2) (w 0x5762dc8905082a 0x185c106849307cd 0x92c2a789f305f2 0x71e18b8563138e))) (q (q (w 0x14541078d4d0b25 0x71c26b85010a0e 0x334a0e3c22b06d6 0x2034270856304c6) (w 0x20540ae8813038e 0x20443678a1312c2 0x8b4119822f101e 0x47c12f822b046a)) (q (w 0x202411b80a101fe 0x1f443f2880b0e8a 0x205c18b87f70ede 0x19da038c01700e2) (w 0xeb440780a183ae 0x13940d78d3d0426 0x204c3f287d1101a 0x12845638cd2823f)))) (q (q (q (w 0x204c20a880f14b6 0x5763f287d10fee 0x28610980a10759 0x71e15282a9169d) (w 0x5744cc8ca91ae1 0x32a424c415d9016 0x2e5c5a4880c83a3 0x17340e8880f1a7e)) (q (w 0x1f443fb87e502ba 0x34f4063415d8f16 0x1f943b7880f09be 0x334a063c8130fa2) (w 0x145430381d185c6 0x2ac46d2880d150e 0x204436780c71426 0x8ac11a82330176))) (q (q (w 0x1e2c3b787d11016 0x145454d40bb8fca 0x76640885510afe 0x1e2c40784df018e) (w 0xc946af8718818f 0x71c019833f061e 0x1fdc20a80a1034a 0x74468d41c78fca)) (q (w 0xcfc1638a42840b 0x15fc2c1860f07e2 0x14540e88602842f 0x16fc1028811042e) (w 0x16942cf824f0b6e 0x105406381c709ae 0x1ef43a28813023e 0x1fdc0ae88170176))))))) (q (q (q (q (q (q (w 0x1f943c5876f0fa2 0x4f44708616818f 0x84c1d6830f0a76 0x47e0d78a6d03b6) (w 0xeb20e3c77703b1 0xd9410889871442 0xfa45ea83e306da 0x78c408852b0b1a)) (q (w 0x150c4c0854f0aae 0x20340e384d70a7a 0x1d144048ccb023e 0x57440b80bb0f7a) (w 0x1e2c3b787d10fee 0x135c050411f8fca 0x2032050c1af14da 0x47c40780a116e2))) (q (q (w 0x1dbc3e880bb018e 0x1e9411b87e50f16 0x247a05dc01700e2 0x145425085f51952) (w 0x137c20a89d514b6 0x203c3e887e51026 0x47e66e8cd2818f 0x8342a7877307c5)) (q (w 0x47c26b85430a7a 0x2a4c3e8880f018e 0x155c34a415d8456 0x17145e98b190a7a) (w 0x17e42fa846508de 0x205c603822f045a 0x2d9c4068a9302ba 0x1d14404880f1996)))) (q (q (q (w 0x1f943e887f70f7a 0x1b3c11a88110456 0x32a4017415d8466 0xbe509880b0ace) (w 0xf841b0842b12e9 0x3cc2c983e9080e 0xac428a851d0172 0xdac0d78a871106)) (q (w 0x17d44eb859e838f 0x1a2c40985b9082a 0x205c0e3880d1526 0x1b3c0ae8a13005e) (w 0x8ac11a82331022 0x1fdc40587451012 0xbe40a87e50fa2 0x1fdc1c7811f018d))) (q (q (w 0xc1a063c8a1102a 0x14f40eb854f14f6 0x31c26b84df0a86 0x60a063c80f1996) (w 0x4f43288d9b0102 0xc7c1918719033a 0x20340638817064a 0x18bc0d281af034e)) (q (w 0x424485833f061e 0x20543e887451012 0x31e3c588a1005e 0x1f943e880a11019) (w 0x36b406f40a1805e 0x13842a2804481bf 0x20442bf85150a1e 0x69406f854f0ace))))) (q (q (q (q (w 0x205419f830f0c5e 0x1dbc3c580a1005e 0x1f46cd40458f4a 0xc9438c813d1abe) (w 0x205c485833f061e 0xbc06380a1008a 0x1e2c05d88151142 0x1c43d2876f046e)) (q (w 0x202c6b0402f802e 0x1c43d2802f01fe 0x4cc03a4017802e 0x1162e88602805f) (w 0x2eea038c35515e1 0x6bc6274075834a 0x1afc0088d208143 0x31e01a81228177))) (q (q (w 0x37e147829d0b61 0x280205dcc9b0175 0x326c08fcb3918be 0x60e04086ca82bb) (w 0x18920e3c5d51771 0x2c3a141d18732 0x1f7a0ecc011001e 0x7620edc6ef08fa)) (q (w 0x11f435d41d98ff6 0x134c0ed83f50dba 0xb7c56b41e389a2 0x8463698d82840b) (w 0x85e382847d1099 0x135426884a718a1 0x78c25382168463 0x1c1423687f4846f)))) (q (q (q (w 0x8c611b82308477 0x1f8211bc46d0df5 0x5cc389424d888e 0x5cc391424f8dde) (w 0x4f456a41738dfe 0x56c22580e484a7 0x1afc45a40e582aa 0x201c5e48bc284bb)) (q (w 0x78e0f18231127e 0xfe41fe84770cf5 0x3c0058c9e8463 0x9be5e687a284bf) (w 0x982143c3f30ddd 0x10044a240fb81f6 0x1bfc23687ee84c3 0xb6e60c87ec8557))) (q (q (w 0xbbe375846d0f41 0xc06370846d0e29 0xc6650181c11715 0x13440b989cf049d) (w 0x2bc1cb804a82e7 0xa7c07340a98152 0x93e07f8cba81cf 0x320218fc18515e5)) (q (w 0x32442c433185be 0xcf663188d68667 0x149a1c0c29518b9 0x13bc504439789da) (w 0xeb60c888f08757 0x13a1edcc630a15 0xd5c04d404f8232 0x41408181968137)))))) (q (q (q (q (q (w 0x1f1c55b87b88233 0x1544407441f868e 0x205c4708904885f 0x1ff221fc8151026) (w 0x126622e8a8106d6 0x2ec2255c3f71731 0x2c0078011032a 0x1e8423587a4898b)) (q (w 0x13be29a833c89d3 0x1fd227ecd250091 0x334a285c81708d6 0x149639f8c8908d6) (w 0x21143f7846b1021 0x13a627487b28a4f 0xc1a294c4a91009 0x22c68945358436))) (q (q (w 0x157e0c08bd68ab7 0x19ea2b1c17f0dd5 0xfcc5ea456f8d26 0x16a657d830c8b13) (w 0xc2c184826b032d 0x50c09e869a84d7 0x171634086288b87 0x9aa2e3c18b02a9)) (q (w 0x23f4090426b865a 0xc3c54845cb824a 0x174e6cf83408b9f 0x1ab22f0c3130c71) (w 0x1f722f1c143028a 0x64c2d245e586d6 0x75c5a145fd8322 0x187e0458ca08c37)))) (q (q (q (w 0x20d2310c4151451 0x1796540845d0bca 0x179a314c2d713c9 0x65c0cf8199121e) (w 0xb7415e41998336 0x18be47d82be8bcf 0x2cd2068c0d11395 0x2eb4366463b8526)) (q (w 0x3360668c688c7f 0x19260c0817f0d75 0x170a328c3170cd9 0x1a6a2e1c14502f2) (w 0x10ec1b0465382f2 0x195e50082288cab 0x19ae27a84f70b19 0x2412337c3251285))) (q (q (w 0x6cc4794677864a 0x18144ab85b08cf3 0x1b0c68f87948d0b 0x14ac557468f8f0a) (w 0x1fbc33787f48d33 0x1b22337c7150fda 0x1b3234dc7d10302 0x60436b469f8302)) (q (w 0x2ffc17989428d43 0x1bf2353c5510a82 0x358c65846a982fe 0xd5c25f46ab8262) (w 0x1a8440746c186aa 0x1b462e889da8d43 0x192437a817b0d9d 0x8660d7821882f7))))) (q (q (q (q (w 0x1aaa324c3a50d4d 0x6ac158431b8636 0x10bc40846a7859a 0x1f3c1f98800885f) (w 0x1aa6354880e8d57 0x2a4a36bc241044d 0x159c481471d8482 0x1cb61aa892c8e53)) (q (w 0xcfa3a0c1790e2d 0x5e4391474d846a 0x1d4626884ff139e 0x2aea3a9c2c90de5) (w 0x351c18447598282 0x1dbe0df8b2a8edb 0x20ea3aec8810eb9 0x65c183477387e6))) (q (q (w 0x5043ac8881027e 0xf941d28772827f 0x10bc40b475987ce 0x1dde0f581968ee7) (w 0xd04115830f174d 0xf4c1e388b28f43 0x1f4e0eb898a8f4f 0x1f423d0c7a10689)) (q (w 0x5e440844ff89fe 0x326c12e481d8e46 0x2af4034887084bb 0x216649a87de9057) (w 0x21761118d2d0449 0x160c2c08207072d 0x217e0398156840f 0x218e23b847b0cf5)))) (q (q (q (w 0x1602172c29905c9 0xf061fc84d30782 0x346a432c9550afd 0xe62433c2df182e) (w 0x56c0aa82df053e 0x1a4c2e940e581ca 0xe5a2e9ccfd0c72 0x11ac267439783aa)) (q (w 0x3f407c869690db 0x54e0a980aa90f3 0xbea43dc145160d 0x34635487f862e) (w 0x1cc09d81569107 0x12e1cd804a9117 0x2122446c1e105f9 0x118460d846b180a))) (q (q (w 0x72c34948ad9026 0x117a0e5c3450682 0x2e3a03ac2b300ea 0x2032459c40d082a) (w 0x23061b1836b0a22 0x189246bc415093d 0x176c30288db852a 0x176c484860491cb)) (q (w 0x23c6563873e91db 0x25ec09248f380b2 0xf1e1e383b091f7 0x23f6007800b1909) (w 0x2b22482c2e31401 0x161c3034917976e 0xc6616f83189233 0x18b2490c2550565))))))))) (q (q (q (q (q (q (q (q (w 0x176c660492780a2 0x234a49ac9db125b 0x105422f48d3828a 0x1e943848718926f) (w 0x24ee23684d49273 0x25162a383c5138d 0x1f324aac2051981 0xb0c28082af08ae)) (q (w 0x16dc30086050a2a 0x1f5c12a85a10b4a 0x115e49a89550f0a 0x1f324abcac71981) (w 0x16dc2cf87cf082a 0x186c311495d8fba 0x1da41a0830f0f42 0x140c3408cc309fe))) (q (q (w 0x181428a85310586 0x1e7c4ae89570c02 0x1f5c3ea87dd08ae 0x1a1222bc93512aa) (w 0x255432e85cd19e2 0x1f7426c84568c37 0x1f5c29c84e30c36 0xf1c48a4457926a)) (q (w 0x243c2b3854700da 0x186e49684570fb2 0x139432e89091935 0x115c3ec85670c36) (w 0xe2c2864457926a 0x12b418d461b93aa 0x12b620a85a28637 0x1a1614e828f0b65)))) (q (q (q (w 0x23e04780410161 0x224c6168329001d 0x2440b6831f01fa 0x5fc3788017027a) (w 0x16461487150fca 0x1b2a3b4c16f0fd2 0xb9a0fcc76903f2 0x13523b4c5ff0532)) (q (w 0x36dc0b6493588c2 0x5c0488141063e 0x242a0a0c18b027a 0x254c0a049558456) (w 0xa5463e41418036 0x25760a086f092af 0x1fd44afcbfb0e7d 0x181a4b0c54f0aa2))) (q (q (w 0xc1a172c60105ca 0x258426b826715d6 0x6c59e84e10fda 0x8ac575822292d3) (w 0x142466f8343003e 0x25844b4830f12ae 0x2cf426b84e10fda 0xe624b0c1f90036)) (q (w 0x1cfa4b4c65d1562 0x7e4485496192c2 0x7e41878d0292f7 0x1dbc09f498192c2) (w 0x25f400f86cb0e2a 0x7e444d8235047e 0x260411589610036 0x1e1c4b087f312f6))))) (q (q (q (q (w 0x71c39f49818fea 0x27dc28849918aea 0xd0418789909327 0x25844c0889b03f2) (w 0x2606067842692c3 0x37c18485b51366 0x265e39f899184ce 0x258600d896109c2)) (q (w 0x6a4ccc89b0689 0x28bc1834997932e 0x6c0f681f904ce 0x265c271822b0e7e) (w 0x138c0f6885d12c2 0x25864b0801b132e 0x5c378823513f1 0x265e3b587870fca))) (q (q (w 0x1bc2118c23109a5 0x129c54a49ab802e 0x26f60fc87cd0fc6 0xd1438a82c912b9) (w 0x25763c381f91196 0x1e824dfc40109a5 0x35143f249c183da 0x1fc24e5c1f908c2)) (q (w 0x1cfa4ebc99712c2 0x265c0f68605131a 0x277644d82c30036 0x16dc309833710c9) (w 0x27743f685510c0a 0x21963fa889b0586 0x219643289cb0f99 0x226c43284a111e5)))) (q (q (q (w 0x272c54a87cc9397 0xab24e5c1f90fca 0x8f419389dd8502 0x5241a083450402) (w 0xbb40fc873d0fce 0x104c34a49e58c16 0x35ec269849b07fa 0x4b43f187e50952)) (q (w 0x674156824b0612 0xc3c100831d047a 0x1cf43f38341068a 0x279438a81f90f72) (w 0x6c3c389d71396 0x1fd44de87e48827 0x12dc33744138826 0x1cfa337c7150fea))) (q (q (w 0x1f9433789bd8656 0x8fc37886cb0282 0xc3c1a083430592 0x15d43c381f90036) (w 0x9ec39f49cb8a72 0x134a4ebc5750a72 0x18e434a827307f2 0x11d423c831d033a)) (q (w 0x15ec1a0823d0472 0x1f9c3f9889b1216 0x1e1c0fc87b90e7a 0x8c611889a4863b) (w 0xfe61fe847b09a9 0xc764e589d70639 0x61c23ac09102d9 0xa0415780e9027a)))))) (q (q (q (q (q (w 0xd0411e8239064e 0x50437882c913f2 0x1cf43f3831d0e2a 0x265c176878703f2) (w 0x26fa18ec60b0036 0x1b2c11f84011862 0xc764e581f9063a 0x174a130c23f04c1)) (q (w 0x8f411c823107f2 0x1bc416489f90396 0x154413086cb0282 0x1f9c18e87f50cde) (w 0x1e1c0fc87b90e7a 0x1f9429c84130aea 0x7e443283448397 0x6c0f682230456))) (q (q (w 0x72c3f68413034a 0xdd44b54231932e 0xd8429785110c0e 0x1fa42728cb5194e) (w 0x1e9c20981a503da 0x72c3f6823111e6 0xf1a11cc01b132e 0x7b411c854d1956)) (q (w 0x265c00d81cb0fda 0x8c44798413034a 0x1e1a118c99712c2 0x7b4111822b1216) (w 0x8c43f98413034a 0x7e44cb81cb0fda 0x263431141cb8036 0x25ec3c342318656)))) (q (q (q (w 0x8f60f6890e8473 0x224a130c1d31481 0x7ac39f8be1184a 0x7e41a087a1061e) (w 0x226c11c822b0036 0x153c56d431d8bd2 0x1e8418781d70a7e 0xc743f584d90682)) (q (w 0x17a411c822b1136 0x1fb43f887e903f2 0x6c0e587ef047a 0x14fc2a7895e8473) (w 0x2ac4304431d83ae 0x21721fcc6f106eb 0xfe218ec01b063a 0xb0c164856d0b0e))) (q (q (w 0x1cfc1a285db17f6 0x1fac26c831d0456 0x1fa43c381f90036 0xc760e587ef0fda) (w 0xb8c1c684430911 0x1cfc2ed860313b6 0xc74295850d11e6 0x1fc411e82390fe6)) (q (w 0x8e60e587ef0036 0x1fcc2958aaf13b5 0x17fc1ac8a48847b 0x14d41ed431d8fe6) (w 0x2c54573829d0526 0x8e400d823d063a 0x1fbc3f9852b0a1e 0x8ac4cc423d8396))))) (q (q (q (q (w 0x72c3f781f90b26 0xfe644d85f4863b 0xc72200c5e90a2a 0xc762f484010c36) (w 0x1e1c209c1f912a9 0xfe62f483f888f3 0xc72200c4011755 0x8f611c823d191e)) (q (w 0x1fbc00d81ed0801 0x1e1c209885d0396 0x1f9218ec23d0472 0x26342c3860901ee) (w 0x1fa41e48549176e 0x2aaa07bc73f0456 0x1a4c2d086a5054a 0x13641a28343058e))) (q (q (w 0x7e439e87e70fda 0x7b407b42a58fd6 0x1fcc3f7822b054a 0x18d41d487cc854b) (w 0x6ac2ac8257033a 0x140c29f85a1004a 0x145439f850104fa 0x1fb45d584d904f2)) (q (w 0xa9442e81d703da 0x1e1c3dc873d0fce 0x72c3f7801b0fe2 0x8f43f582390fea) (w 0xd9c3e64025863a 0x15642ab86390cf6 0x1404281853f0356 0x1fb45d584d90a2a)))) (q (q (q (w 0x6c42e81d703da 0x1e1c3dc873d0fce 0x17043f581cb0fde 0x14fa13cc7f50b7e) (w 0x1fb426c83430c1e 0x1fac0fc81d703da 0x14f402d853e854b 0xd141a182c70c1e)) (q (w 0xa9407b87ed09b2 0x17043f982790456 0x8f43f580250b72 0x7e43f382390fea) (w 0x1fbc00d82ed0f0e 0x9610487f10396 0x185202dc4790fe5 0xc3c4a987151a4e))) (q (q (w 0x1fd4647805b174e 0x2edc4c68d1b0fe6 0x72c3f784e50e7e 0x6c01284df03da) (w 0x16c2b3823080b7 0x9426f873f03da 0x960e587ef0036 0xe2432c82430e51)) (q (w 0x16c4b6859080b7 0x7e439f85db1136 0x188c31384490fd2 0xcac0e587ef0ace) (w 0x16e012801b0e7e 0x5c60540f789be 0x1e1c16580250bee 0x245a118c0f7191e))))))) (q (q (q (q (q (q (w 0x294c1ed89570a8a 0x13940e587ef0a56 0x90c07b801b09be 0x1fca11cc0250e7e) (w 0x7e4365823911ea 0x8e6012876b0f0e 0x1fd2118c2310fe5 0x8e611c80f712ba)) (q (w 0xa643f2893513b5 0x8ac2c983db07d2 0x1cfc118852b0472 0x1fbc0fc84e501ee) (w 0x1a4c4f540f78396 0x50437882c910c6 0x1f9c25984b70e2a 0x8c63c387b90e7a))) (q (q (w 0x176431285cf0c09 0x1c5425a82728473 0x304c67f83410282 0x1fd411c87f31136) (w 0x1f9c117822d0462 0x1dac0fc87b90e7a 0x1fbc3f287e90cb2 0x8c623084a10396)) (q (w 0x242c3fa82390fe5 0x19643c3823112ba 0x118426984a10fd2 0x72c3f787e509aa) (w 0x8c601283e903f2 0x8cc51689f90031 0xedc1bf867b0c7a 0x1f9426984d50862)))) (q (q (q (w 0x1b2c04083e307ca 0x1ee43f387cd0462 0x943b5878703f2 0x60c10a401987d2) (w 0x8c664783f8842b 0x3a437880410075 0x224c15682b30592 0x1b2c55a80b504ae)) (q (w 0x214040822f045a 0x84c281807d0106 0x8641bb81c504fa 0x14ac298873f035e) (w 0x145411887f3117e 0x1fc40e587ef0f0e 0x716012876b0f9a 0x8ac10ac95d0429))) (q (q (w 0x75c0f881c50b26 0x1fd40e587ef0036 0x1f34012876b00b6 0x8543b542398032) (w 0x130c2274215804a 0x50455880e10bba 0x14c4648873f06c2 0x1843f98429015a)) (q (w 0x8c4003800d00ce 0x164c3658515038a 0x1fa410a822b0466 0x943b5805b0fea) (w 0x72c3f780190f9a 0x3dc11c83c90a9a 0x166419b82ac80c3 0x1a541dd86110c2e))))) (q (q (q (q (w 0x2b61068b1907c6 0x2b44ae818319f1 0x1414281842b06ce 0x1cfc0d7836104fa) (w 0x8c43f988bf0a62 0x1ee439e87e70a2a 0x72c3f787e90f0e 0x1fd4012876b0fe2)) (q (w 0x8ac4ae8242815b 0x18405681838b26 0x1f34012805b0fea 0xf240e587ef0032) (w 0x15242a7854d073e 0xdd202dc0f70472 0x176c5fd83d30b0e 0xb24378873f158e))) (q (q (w 0x242c1a287f30586 0x1fbc3f481f90456 0x296c2cb853c80c3 0x18943f184a1074a) (w 0xd841fc832b0bbe 0x22fc29687f30e7e 0x153c2b680a10fd6 0x1842c985910a2a)) (q (w 0x1fbc3f487870036 0x1fb400c87f10396 0x943b587cd00b6 0x28445f87f280c3) (w 0x72c3c385150462 0x60c012876b0fe2 0x16c3f680610fea 0x6401281cb0fde)))) (q (q (q (w 0x2c7c1338bbe8033 0x16e1d28540804b 0x4bc31280250e7d 0x6c4de801b0032) (w 0x28647a86ca80c3 0x25f2056c43d1301 0x1c5407bc7f503f2 0x26e43f2412f92a6)) (q (w 0xb0c44d860508c2 0x7e44a98715025e 0x4be00d80610fea 0x4be097829d0e7d) (w 0x28207bc06101ed 0x7e407b87150282 0x304c2fc40a18f0e 0x28444d87f30a2a))) (q (q (w 0x89a050c89b0fe6 0x13bc4c8850902d2 0x2e9c3b681ed0e7e 0x643f480a1003e) (w 0x6c0e587ef00c2 0xb244d540a1825e 0x1c5207bc7870412 0xab44be824b140e)) (q (w 0x1e1c0fc81af01ee 0x4bc00d80610fea 0x72c05088bf01ef 0x1cfc2718b3c8283) (w 0x14ac0a0801f024e 0x640e587ef0142 0x138a050c12f0036 0x99c59e830703da)))))) (q (q (q (q (q (w 0x2ba459e41278e7e 0xc9468587148283 0x6bc0a08a010686 0x14ac45f81270ed6) (w 0x643f4878703f2 0x145400d80610fea 0x1fbc050822b025e 0x28411589990396)) (q (w 0xffc2f740a183f2 0x67423084d109aa 0xb1419186070fca 0x1b2c3f982c3058e) (w 0x257448583450686 0x7e43dc873d0fce 0x1fd411580a10f0e 0x138430d412780c2))) (q (q (w 0x3dc3f585931756 0x6403080a1024e 0x18a07bc1cb0fde 0x308c44040638286) (w 0x89401880631602 0x2845d581ed0446 0x72c3f7801900c2 0x6c07b876b024e)) (q (w 0x6e1948ba48033 0xc623184690cf5 0x1861f883ed0cf5 0x18e098831505f5) (w 0x185a050c1c90451 0x261c22c40f7862e 0x13740d88506824f 0x5062708b38825f)))) (q (q (q (w 0x194114808b0491 0x60e22a88ce8117 0x115a0d8c25505f9 0x24ec37541c58726) (w 0x14f43e141cb8f4a 0x26b210ac349069a 0x8d42c14231878a 0x8f61968d0a8473)) (q (w 0x251a121cb5f0fed 0x9ce09081250736 0x2e8a13cc32d140d 0xb740ec41f183e2) (w 0x53e0a78152854b 0x54e2b386910405 0x1f3218ec8e31289 0x1f743ec87d70c42))) (q (q (w 0x234440643238f9e 0xd9e54087f6866f 0x24da1bac46d0d75 0xf2c61b437f86d6) (w 0xad615a8d52876f 0xf1640887731741 0x1fba1e5c2ab1021 0x12643e743db9a8a)) (q (w 0xa1e0bf828687db 0x20421d7c3af0a95 0x30aa1f8cb6518fe 0x1f921fcc8d905c2) (w 0x179a200c7f71176 0xfcc60a441384c6 0x23bc50044298796 0x111446e84888893))))) (q (q (q (q (w 0x22ca227cd1b162a 0xad415f44578496 0x12ce64d886088f3 0xa5413689650892) (w 0x112613682bd157a 0xe3a25ac46b1025 0x9042c944b7837e 0x11e623c82ba8987)) (q (w 0x3ea259c4b31401 0x61c44540fb85ba 0x14d633589488a07 0x9821c4c8a70711) (w 0x2ddc4a7426189da 0x155e08482428a83 0x250a2acc1ed0449 0xcac64d4597894e))) (q (q (w 0x4c438c45998c4a 0x16fe1258d208b43 0x3a2e0c97507c5 0x11e20aec15d18c2) (w 0x351439145cf834a 0xc6c38c45d38e32 0x176640b87a50fee 0x11b411d84a70de5)) (q (w 0x1e922f7c4d509a6 0x18ec35f45ff8ac6 0x15ce2b989c68c13 0x16a305ca010791) (w 0x1fdc3e8880f0ee6 0x1856175811c8c1f 0x2112305c60b1479 0x185e3ef88151a8a)))) (q (q (q (w 0x31fa31ac3a50a79 0x26ea1f1c3e3173e 0x76e3e787e103b6 0x1f8231ecd451001) (w 0x1754426466b894e 0xa4113466f8ba2 0xc943da40298056 0x300a192c8c90e1e)) (q (w 0x262442346918baa 0x19ac3e746a58e0a 0x1ca63aa82608cd7 0x268c16ac2d50689) (w 0x11fc34a867b033a 0x15fc1f9824c88ff 0x352c2a6424d8b06 0x5f426a454d8a8e))) (q (q (w 0x3ec4378a0282fb 0x954425473d85ba 0x1d5617d82fd062e 0x110e221885515c5) (w 0x116c3c880ef0df5 0x5d43674787932a 0x2e5a0bac6bd0e32 0x25401d46bd8ba2)) (q (w 0x62409147a181fa 0x1af42a647a78082 0x18ec32a85b28fdb 0x26cc3a446558baa) (w 0x1afc0058c9b0022 0x22a005c655001e 0x7d4438408b83de 0x43c22f46559056)))))))) (q (q (q (q (q (q (w 0x48a087c415156e 0x2d8a3a4c129052e 0x244c2b048618466 0x1d8c37d4865924a) (w 0x1f72445c6f30e02 0x224e3e687cf095a 0x1f8c4028b870de5 0x22fe1fb89e09137)) (q (w 0x1b72464c29911b5 0x244467c8150302 0x18fa468c16f02da 0x134426a8c530952) (w 0xd662ca83588c7f 0xb1c588814d0c65 0x20c10c414d858a 0x3c4670421983be))) (q (q (w 0xed41de853c8c67 0x294c1e78984876b 0x2ddc14a825c91b7 0x33212ecd350cba) (w 0x7cc30240cd89c2 0x1b840bc86f483e7 0x5fc0b8871891c7 0x217400b417191c6)) (q (w 0x159c5318a3c91e7 0x24de2e6896891eb 0x21b24a1c5b90ac1 0x1040634945894e) (w 0x251e250886c818f 0x48a0bec3f502f9 0x2264304443b8876 0x209464b87e69133)))) (q (q (q (w 0x13c627884eb0ff2 0x32324a4c46b08b1 0x28c0aa494f89aa 0x293c40b40a3814e) (w 0xefc40b40a78f4a 0x31121dfc7a51022 0x110421d49538012 0x33c06584488877)) (q (w 0x32e136896f1a42 0x3512067c5450c45 0x6fc636444188c2 0x2576235890c92ab) (w 0x17e2080c10112a5 0xb3435381ab0306 0x4e435641838a2e 0x7ac58d42cd8276))) (q (q (w 0x2e4228bcc2d001e 0x2032353c25f1936 0xa345004237846e 0x144c01b8bb092bf) (w 0x143456882e492c3 0x31e44af82c092d3 0x213e1f4884e92bf 0x1b124afc21b12bd)) (q (w 0x5bc0c487a51a46 0x3f450f816c92db 0x135c019496f812a 0x1f410f899292f7) (w 0x64c4c5874e92fb 0x2ffc3e8418f831e 0x4b4468474f901e 0x6fc66d48d181d2))))) (q (q (q (q (w 0x46608c82c09303 0x10dc1c283eb0e51 0x17e426a828b0402 0xd0458483450bee) (w 0xb640bf87c70eae 0x16a394c70108fa 0xa0415687dd0416 0xd04116822f064e)) (q (w 0x153c2b3883d13f2 0x1d5c176832d0c4e 0x12a439284a1104a 0x21cc42184a71096) (w 0x82e0bf877b0592 0x18e434a88631361 0x8b411783111632 0xb240bf89f90682))) (q (q (w 0x129410587b10fba 0x20943e387570946 0x6bc4ee420b8ef6 0x261433d88350c72) (w 0xfac115822d045e 0x212423b847b07d2 0x134426989f90682 0x20943e387570e52)) (q (w 0x1dec16488731086 0x82c3ee870102fe 0x2dba105c7011006 0xc4c0fd87b10b9e) (w 0xb0c16883c108fe 0x1d5c11a887319be 0x5fc3bd88250f8e 0x11f4424847b08ee)))) (q (q (q (w 0x11f616f86648783 0x20f4254841d064d 0xeac2308bfd09a2 0x199413e82050bb6) (w 0x21244128757061e 0x5fc60f85750e52 0x200c10587970fba 0x8bc116884b0e02)) (q (w 0x128c46f43278ef6 0x18e443184d109aa 0xc9c1a082d11632 0x1f1c3ab822d045e) (w 0x5fc3bd8c1f104a 0xc9e3ee88030e02 0x7ec3d885cf0425 0x19ea0fdc77b0626))) (q (q (w 0x134426a84a307de 0xd0a1d5cc1f10c6 0x7ee3bd822d03f6 0xd144f58693064d) (w 0xeac3ab863905a2 0x11f40fd87c7104a 0x15d439488491006 0x5fc10587970fba)) (q (w 0x8bc16a41fb8e02 0x351460d83c0845f 0x1f7411781fb1086 0x5fc3bd820b0f2e) (w 0xb6447341fb8e02 0x27216ac17f0417 0x5fc0be88e70226 0x27604083f50466)))))) (q (q (q (q (w 0x1172089c1fb1025 0x1e5a0fdc36b08d6 0x28ea193c8491892 0x7560ea83870be2) (w 0x24a2089c0170225 0x34421e0c4a1061e 0x2634301441d85c6 0xa8223ec1ed176e)) (q (w 0x61403c447f85c6 0x1c0406e82a10c32 0x1e5c561884905b2 0x11fa03cc2c30496) (w 0x212438085db01ba 0x1e223fc2cb0592 0x11fc12085870ada 0x1e612581130cca))) (q (q (w 0x176c42484b50be5 0x37415087f10b6e 0x14c42e244b58a2a 0x1c0416c88490bb6) (w 0x12d61618827096a 0x2e43f888ad1351 0x21243ee862904b6 0x20d403c84b51586)) (q (w 0xb0c23f8797195a 0x199418988cd068a 0x209411582410db6 0x92c187811305da) (w 0xe242c840798502 0x16c401425b9206 0x153c2b3883d0fba 0xbec187807904b6)))) (q (w 0x1e643f884b05fa 0xc41e089a30b01 0xfcc6a28a951af6 0x1d5c40987f11006) (w 0x210c14088250f8e 0x21fc42580790fba 0x12dc2fd05f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,76473524235186794026074312),(7,15302295691),(8,15302295699),(9,657604719695413264),(11,1425561),(12,1491030),(13,8412566580757278351517),(15,1425454),(18,9003105604188365086901),(20,96768768417927),(23,122407096840672632358789126),(24,123314123386405015691821122),(25,127008760971407),(28,128106460790951),(31,1139543212648267957),(34,1121529913448792245),(37,119307213283462),(39,5050884557557899726109563908374667),(41,1139544311555596466),(44,1523798),(45,486447589735653418),(48,123314603015258981840576578),(49,50031738830877),(50,96768768655499),(51,129207784038539),(53,129207784136843),(56,614091710584585833374241366214),(58,69823804402924402805981206),(60,73148903930771389005692954),(63,463914747386011655),(69,1080993114930593931),(71,62870636662092568835793031),(77,14295900304),(78,436892597718556689),(80,8486322025257252274310),(81,63173310847859545213141137),(83,1135009367121592352),(84,53198639705774138227523718),(86,14832787611),(89,1135035756072149085),(93,16309321908),(95,707149264204210315),(99,65288156192370657376477319),(101,133605830910135),(102,1094503917570711699),(103,9335151508813963034795),(104,116010826260627),(108,527418073891008798754985894024),(111,133605830926517),(114,5050785512078297151168913534501004),(115,134700644655253),(123,68726725247035),(125,100617461899411),(128,8929061901823173140615),(135,4243161012352741482521),(137,16241770610),(140,824256599820648586),(142,125356675096756),(143,129207784341642),(147,16617195864489124568339110882378334214),(151,106994141370981677787373575),(159,8965964399368870273158),(160,1094503917570834570),(165,83016886444070),(166,960671695807917995167299452962),(167,66800826086393288456257672),(168,75263491412736369298186390),(169,9335137998015013716113),(174,1925300),(184,10470228001),(185,8855139800491848597592),(186,10470162465),(189,10201727009),(190,436897547668365329),(193,4464621029226292109353),(199,128648968003619),(202,91819019944070),(203,94018043199622),(204,74962367019223544285446278),(205,124804368777350),(206,14905419600110310195234),(207,99515601338502),(209,194621209362531),(212,91819354816567),(216,517946396431958042),(218,10846928735012546469894),(219,10847144907794660253702),(220,5132063720525843755423117532061744),(225,100067236438150),(226,76473745654670720771915854),(227,9335147007963584495797),(228,126456052375686),(229,6862873390397438509088),(231,891353100192596835057327996998),(232,9335174031757284933784),(234,277330306792439746886575341625),(236,1474650),(237,9298275989426595807264),(241,9298275989429750079520),(243,163425616307353245215308726278),(244,436899197002973213),(248,129205234262155),(249,75264635376617605148655798),(250,128654538793098),(251,128655344099466),(252,704545),(253,4464575989931483717654),(254,134702322532448),(257,1139543212648169648),(258,1139547609419407541),(259,19940712101622899919530775388484861986),(261,544961395582771217),(264,12080775184),(266,15704358979),(267,9298275989428407902297),(268,3800385095994014294027),(279,25841274978329),(280,7564079388915934544008),(283,1035911484024758359),(284,62129386946607),(285,1134990677303369817),(286,139100771664029),(289,10201284641),(294,76171182126781460783046704),(295,100615448510488),(297,102816619602077),(301,8928737574471355072538),(302,1139547611231650008),(303,15302295719),(304,277330306866150144393750085666),(309,76471457997153916479946886),(311,102265051127866),(313,564567458592767445992035500180),(314,1089973376620331187),(315,1089971177462849682),(316,139100771729565),(317,9335174029561348718773),(321,112434676557185976996888658),(323,684609272277508129),(324,9039422560108445917239),(338,101717107744858),(341,1080947480969617497),(346,1121499123834839191),(358,1116979029653635192),(362,544988884380098577),(365,128653061865561),(370,1121523865061081240),(375,837753100084912186),(383,16980418716),(384,702645111263797276),(396,9187518980838741131402),(397,1094443435035156509),(398,1135039063265132753),(399,86321931640974),(401,1089999768119787570),(402,138550948626493),(403,74962329859956495579095127),(408,1121523862846480534),(409,103366643605651),(411,1053968764360220768),(414,1117025214578606256),(425,14794739153262386675778),(428,9298280541962477576307),(435,517966739612033046),(439,702614322387746833),(440,98531217830747915955060808),(441,98531217821736868208263240),(442,5608458770086332391440),(447,4243215057748434214934),(448,103916131229846),(455,127008761258150),(457,9335137998015148269772),(459,297137347494716231541116469282),(460,1121530462466408600),(462,128102769434758),(469,1010189298781438891347935494169),(470,2028404386284037923462673126735878),(471,1062978718434410635),(474,58830449418317),(475,13624377485),(476,103916131229862),(479,9298239979321207152672),(481,594245071879327059109264850984),(482,9298240005710023491631),(483,14832722058),(484,129207784546474),(485,131951596798041),(488,53198639723788536736989320),(490,6752183897313234911246),(491,138554573168781),(493,8854874052928723345440),(497,648580474050527246),(502,8486020237347470893078),(504,16107307089),(508,16711983287),(512,63228361801754),(517,1053944579198673062),(521,1094475326912929942),(525,134156727894228),(526,9187523509178923917465),(527,133047014588483),(528,102158438020457321854566470),(532,1080947479962918993),(534,112434676561689027270869044),(535,1080992561818869856),(538,4243192539750297198647),(540,544988887400505376),(541,7859263322892843270280),(543,9298276038908578627644),(544,977343248056573984),(545,8892375604000712237256),(547,1080992561818869838),(548,1094477526070411414),(551,9187564043223495475352),(555,9002443503568106971187),(570,788217906056052881),(572,1121499123901980838),(574,9187537022175688433839),(581,16644776088),(582,12215287862),(588,8486020236247892090902),(597,4169428079254035374094),(598,522480784801194034),(600,15772450996),(601,133602743828651),(603,1040455772226838663),(604,2515266406971510306941989988876316),(608,8892123343588780810296),(609,1085495067505189009),(610,127008895680692),(621,194620672491619),(622,194621209395299),(623,16242262243),(625,15705358563),(626,16242229475),(627,136355885326525),(628,136351924822074),(631,9298276038364058402992),(632,1982565),(638,1085464276884332678),(639,10469621793),(641,990878239617589387),(645,138546787590233),(651,68915671588532037650309254),(655,544992186337779753),(656,8375339773454902059063),(658,16644472921),(659,136355548889177),(660,1116958684795871261),(665,1121530463741853880),(666,9150670557827942711496),(667,136355549880520),(672,623997044361407791259610415304),(678,129207784521908),(683,6040068121),(684,1058448728581857422),(685,1058442681200550027),(686,53330340872209),(687,788210208736026657),(688,4280162589091381600311),(689,837753100084658209),(690,1116992773615460380),(695,2535548813854562320350263904632866),(696,138554371817676),(697,1135039063265132748),(701,4464621025927824343072),(702,1139544862318485597),(706,15906709713),(708,4169446099150908809286),(709,8597218681173656813710),(715,4612194984015663161404),(716,1139544861378838715),(720,702614324535320603),(723,98410049232934),(724,6899884008966661201934),(726,136905506840755),(735,133605830574131),(736,16617195854583488744552187732103905286),(737,842258351462817825),(739,56825306493165181198278796),(740,13724936101522781667380),(741,55616491349509745386061958),(745,8855139765306268057628),(748,1135040709243666528),(752,123616354679162591376637986),(753,1116995522328051832),(754,8929260009623403552790),(755,824258249557745814),(759,9297843613625127403552),(765,76473745654662473696542925),(766,7718191139),(767,102264782405665),(772,139103523537075),(773,9335137998015148343476),(775,1135039063196958762),(778,1117018064195846296),(779,1117024657037000736),(781,127558852821201),(782,122408203798455938494070850),(783,1085463728873414795),(784,4243233078744281964594),(789,12684034080),(790,14351864145614343323654),(791,6789226060327208894534),(792,14499438098204019736582),(793,391845606865551379),(794,486447590205513807),(795,15089733908562725388294),(796,15089887040847405711394),(797,139102986346675),(798,8854874054028369190944),(799,702640713217277984),(800,3186959),(801,3186967),(804,37783101309053563839307835),(805,3350807),(806,5906292803),(807,3350811),(808,563013731606028347),(809,5756041752418271895585),(810,8966171565502290649262),(811,1026919682832384142),(812,1085492868750647441),(813,3187043),(814,1139547611231617208),(815,3186983),(816,3350823),(817,66524480462880),(818,16241819762),(819,14352080331592878678034),(820,1135043453593067613),(821,138544975421518),(822,563013731606028348),(823,1103515511516266616),(824,2028448957264014187361744988487686),(825,3187015),(826,14647165200672710262850),(827,563016481593065501),(828,140212951860149181358312424294993061101578),(829,15052993570294320398402),(830,3285347),(831,12064621030353373036610),(832,1139536064882999453),(833,3948044634570407501871),(834,133604757184693),(836,3187027),(837,73451135930705168943153297),(839,1080963975791575094),(840,1139544311152943261),(841,15089999657227509891106),(842,14942313105852063088706),(843,1089951383434608754),(844,1121528813870399705),(845,9664315425),(847,79171347496993),(848,128652524994593),(850,623984649550820330555711356960),(851,1121528813870416052),(852,128653061865505),(853,131947905630289),(854,1116972981198831736),(858,1053922586415644778),(859,3948067152569081397327),(860,562999985160208413),(862,136905506963637),(863,15302295731),(864,16913244361),(872,9187573055923462799541),(875,1085463728604979342),(882,684627416971264024),(900,32439351377949),(901,563013181447299101),(910,1085494517279613073),(917,136351656296505),(918,14832705692),(920,819735405792378934),(922,837749804301860922),(925,80273610948686),(926,824258249356419210),(927,1474646),(928,85768417263649),(929,80273610948698),(931,80273610948704),(932,7969808679346279465096),(934,62126433959983),(935,1053895095537590298),(936,1080949678986199128),(937,83568923975735),(938,9298248916698722025498),(940,72544182690003443488702478),(942,73450877460084016599351430),(944,16912908412),(945,4243215057748501389391),(946,51132592922694),(948,134704738541750),(950,1094500066394595482),(951,1040428282691068039),(952,7545932871587363591546438876299346),(953,1135039063197065312),(954,436896998114123801),(955,842269349062525062),(956,1094503917570801798),(958,1012659133566734209357168435218),(959,544988887400439881),(963,69519949927279535533473871),(976,7305698874393506152583),(979,7969682573058819367047),(1001,770174366729855055),(1014,1121529913650462922),(1037,15436513382),(1038,131951865233441),(1045,1094478076094898315),(1063,132498466873425),(1064,508960089509019718),(1065,1117024657036886086),(1066,125359158403281),(1067,1117019159009239136),(1068,1135043461780512846),(1069,1094503917638443206),(1070,1035927981665935530),(1071,66496823744058005491163275),(1072,32438747373585),(1074,626464155041642236055568965658),(1075,9187564043223428407462),(1076,1058448728514674830),(1077,6715177846115918069792),(1078,544988887400505424),(1079,828762948495417479),(1080,1094478076094898346),(1081,62126165450784),(1082,1080949679992873053),(1083,132506990280809),(1084,1089955232597753970),(1085,129205167079563),(1086,544988887064903712),(1088,1094477525801844870),(1089,96768768565387),(1090,68723436617776),(1091,9298276039463032791218),(1092,109962371203209),(1093,73148498273554499174522904),(1094,481917599077490714),(1095,1139543212648366288),(1096,1139547611231568050),(1097,133048692228146),(1098,1134987379708313724),(1099,1040432131049119914),(1100,16980345011),(1101,136349643341914),(1102,1040432131183337622),(1103,136351656386614),(1104,136351656443961),(1105,1121496924475826326),(1106,14315123807345938333762),(1107,16980418748),(1108,16309330098),(1109,103366643826827),(1110,9335142471920310231127),(1111,6899852479376994861102),(1112,102814740168794),(1113,9002812801486598889555),(1114,1139547611231699122),(1115,508963939007717424),(1116,9298280537558256320614),(1117,517964540790104090),(1118,1139547611231748312),(1119,62129655373841),(1120,8560036900521772703815),(1121,1044962120432017583),(1122,1040432130981970062),(1123,9335137998015148032176),(1124,139102986379445),(1125,68722698223645),(1127,136349106503713),(1128,9150373256467639918615),(1129,1139536062601158795),(1130,842269899086766219),(1131,517963990765748250),(1132,16711983288),(1133,1121528813870227632),(1134,132505715417264),(1136,16912711773),(1137,85772107784216),(1138,1139547609688113333),(1139,30789479956497),(1140,6494024117452704669832),(1141,132502963200105),(1142,1139547610761855157),(1143,102816753819802),(1144,1139547609687875670),(1145,1035927981665894553),(1146,1139543212648317149),(1147,544998782736703544),(1148,1040432681274704047),(1149,606655908033303576105819775126),(1150,125356406595726),(1151,563016481592983602),(1152,136349642858551),(1154,1121521663957360793),(1155,463924642386993199),(1156,139104060121269),(1157,66524144861216),(1158,544997684231733304),(1159,1139543212648317098),(1160,8891875632415135498265),(1161,139102985822269),(1162,1139544862318485724),(1163,8929070911222122463402),(1164,9187564046524177907889),(1165,517967838720778295),(1166,1117027414004408500),(1167,139102986403957),(1168,517946396431925270),(1169,139104060407989),(1170,517946946456313882),(1171,117570471080877648846643206),(1172,139102986403949),(1173,1134992874514612256),(1174,139104933027918),(1175,131947905556497),(1176,134698295296056),(1177,128100017651782),(1178,119303521828896),(1179,76473745663674071266197688),(1180,837755299040788512),(1181,436896997979717657),(1182,131953073455153),(1183,1134986277444886544),(1184,91812979466262),(1185,37783396492986990186684471),(1186,4612231007314721300560),(1187,995362044612632656),(1188,544988887064920134),(1189,1094503917570900114),(1190,4612231007314721300512),(1191,1089919493704253462),(1192,4612231017210057261081),(1193,8929061901823173116039),(1194,9150666051479267565703),(1195,136904768463029),(1196,1103484725190959258),(1197,129204361674891),(1198,4464621029226963460152),(1199,564555972801316400685026263178),(1200,127008760971415),(1201,136905573728361),(1202,1094477526070542490),(1203,16644776141),(1204,75264192600716638308991127),(1205,14564253830),(1206,6862913959078774038586),(1207,6862977013326143496327),(1208,563016481593032760),(1209,563003285842837578),(1210,2028466290842674116885172300431366),(1211,127007620407462),(1212,1099011915513651410),(1213,127004734251107),(1214,70126220730643896855035983),(1215,100063276326966),(1216,127005338452103),(1217,62871485144761566481203340),(1218,1121528813870252208),(1219,2028466291749516060052333485178886),(1221,481939042305957930),(1223,463924643528040486),(1224,133605830910133),(1226,463919145969926223),(1229,693638465322098830),(1230,693638465322098827),(1231,136128068501605072126751667837006543773702),(1232,53332220174353),(1233,15089945614031377539106),(1234,53332488683545),(1235,508966138500882511),(1236,463919145969901590),(1239,5839020054),(1242,4169428084752130891850),(1243,121502545149984),(1245,563003285842886688),(1248,1058448728513773600),(1249,1094503917638443208),(1250,1035929081647349934),(1251,129758144512204),(1252,3288653839),(1254,544997684231815238),(1255,508960090381549647),(1256,1121529913046130869),(1257,117570471157442691406618630),(1258,127558852821192),(1260,74962256293719262832951494),(1261,1121530463808970968),(1263,1121529911972389045),(1265,851282596369686674),(1267,623996742166823858302160109778),(1269,53330340937753),(1270,129758144512075),(1271,1121529912375025817),(1272,1121530462130856089),(1273,68723436568618),(1274,1121528814205984976),(1276,53330005327897),(1277,76169041687463665823301664),(1279,131957033582792),(1280,15302295723),(1281,828762946549137542),(1286,130307362480202),(1287,124806851911818),(1289,1085496716571312273),(1290,53332488683549),(1293,123616539322239865447612450),(1297,133603012305043),(1298,75264635322574957228515506),(1299,94012271190066),(1301,1094477525197996179),(1302,30239321489425),(1304,98414009008210),(1305,12483723322),(1307,16617195862012337906097615151594356742),(1310,1139543212648317132),(1315,481939041164943371),(1316,1121528813870399688),(1317,136903694680181),(1318,9187451394952519974969),(1319,68723436552224),(1320,468430992672743503),(1321,1121528814205984944),(1322,114905475383328),(1324,4280162584141565976599),(1325,481935743771099215),(1326,8597223194669492920470),(1327,117269494126185788209430562),(1330,396364601266618375),(1331,1121529912375042229),(1332,1121529911972421813),(1333,1094504467595583690),(1334,3800470679781707800623),(1335,4464621029227030569039),(1338,626472622319213125292392939705),(1339,720660613043462279),(1342,8929066404872709161106),(1343,16107602032),(1344,517963990832963606),(1346,16617195862012337906097615703833329682),(1347,3837386685927263756335),(1348,8965959894120512241802),(1349,534854176828936409132123234440),(1350,9335043359741414146080),(1353,1085494517279621265),(1354,508960090381475872),(1355,17614299407965097948433072918719152194),(1358,1139544862318362829),(1359,8929061901822569136274),(1360,1089998115900416135),(1362,136905572950073),(1364,12415533088),(1367,127558852821209),(1368,1121521666105114777),(1371,517963990832963654),(1374,1094478076094898330),(1375,68723436617760),(1376,1121530463204597941),(1377,1139547610493149365),(1378,1139544860908806325),(1379,1139547609687875765),(1381,544999334170386488),(1382,842273746773524627),(1387,1139547609419415733),(1388,1139547609687883957),(1390,87970459901975),(1391,87971266150423),(1392,1139544312226742453),(1398,414381199000559645),(1402,68613440138143526198296711),(1403,57128644878783260614418486),(1404,819741454247182390),(1406,76171476923422911161360416),(1407,136351656902713),(1408,1058448728716075162),(1409,1094503917571096746),(1410,8670811983992216232071),(1416,14315123789751940145186),(1418,1121528813870317752),(1419,32439150051353),(1420,14905419600110645796898),(1422,102816485294234),(1423,1099011912359174291),(1425,100067437764751),(1426,436899197137166362),(1427,819738701575143457),(1428,133605831155925),(1430,1058449279075868826),(1432,72846377854976078946623630),(1433,14564352146),(1435,8633913992245169733770),(1436,129207784259722),(1439,103366643761299),(1440,87971266215951),(1442,1103514961828012178),(1445,8670879535234290417712),(1446,96218677100583),(1448,98416425255046),(1449,8966135548799832473746),(1450,8633913992245169840270),(1451,8929066404873044705419),(1452,211690075019395083),(1453,788210208669253766),(1455,83569394008097),(1460,8670987639222433071242),(1461,6272586602631016144947),(1462,1040450824424702118),(1463,62125561430054),(1466,1139544860371943580),(1469,517946396499173414),(1470,508936997617008665),(1474,100065759912075),(1477,101167352037514),(1478,1035927976296177703),(1481,84122774093914),(1483,136905574211810),(1484,463918595744325646),(1485,508963937799503889),(1487,508960089509019662),(1490,125356406603951),(1493,1135039612953886896),(1495,99517547561103),(1496,127008760971398),(1497,1094503917571063974),(1498,1094503917638443174),(1499,102816753819818),(1500,1139544862251368636),(1502,14832787602),(1506,85221144526906),(1509,833266548525547670),(1510,837755298839748666),(1512,1139543212648366256),(1514,481935193277063238),(1516,73146948904731627220058258),(1517,138548934877277),(1518,1139547611231781052),(1519,2028466291749516073564784185065478),(1520,1040455770549117063),(1521,842261101517365390),(1522,56825417187140972093505674),(1523,1058470169796796554),(1524,1058470170803527855),(1525,15504023778),(1526,96768768532615),(1527,648571678695759951),(1528,481935193277063182),(1529,544997684567400496),(1532,96768768688143),(1533,1139547610761617589),(1534,1139544862318485692),(1535,481935743771074586),(1538,1139547609419391129),(1540,517972787932479526),(1542,136349643120727),(1543,84122774093878),(1545,16644243545),(1546,83569393999950),(1549,1089954680358510679),(1551,436899196936232992),(1552,76472675504782428916056208),(1554,103366643851411),(1555,127555698098265),(1558,6936818041062713122950),(1559,1103511113872875695),(1561,76471494575357100204613680),(1565,65288783476248604570755208),(1566,9335156008563756302517),(1568,53330273763357),(1569,75263159357832243644145800),(1571,14564303000),(1572,544992736026746935),(1575,517972787999858726),(1576,1134986279256858705),(1577,702640713217220636),(1579,468430991934480422),(1580,101167352160403),(1581,14027415690),(1584,1925349),(1585,16175112368),(1586,1135033558256771143),(1590,1117024664487215270),(1591,125356675096723),(1592,792729752423284875),(1593,134156727894237),(1594,815235655328219274),(1596,828762948495360138),(1597,824254949210833034),(1601,1135039063265132714),(1604,16644472952),(1605,63228361768982),(1606,133047350132758),(1608,128103306305670),(1609,8892389116999019921579),(1610,76171477315281164759933111),(1613,1859764),(1614,125356876423347),(1616,1085463728873414798),(1618,18777373921608059924081185396179214370),(1620,139100906020960),(1622,1040432681274720431),(1623,1026923531727200406),(1625,517946396499173398),(1626,124807120625834),(1627,136904432885943),(1628,1139513522210095258),(1630,12080840728),(1631,15704948842),(1632,1474638),(1635,1139547611231748280),(1636,8486340006664909479994),(1637,7181434955),(1639,435807788576083382161075789874),(1640,702641815480746077),(1641,1474656),(1642,8633913992795529527434),(1644,8412526025818495827984),(1647,62126433886240),(1652,134702725259445),(1653,563013179299782698),(1654,623985859804967667872587481233),(1655,842258350858829885),(1656,136901614051406),(1658,132502896590993),(1659,720660613043437703),(1667,9150666051479267631279),(1668,689133765914607694),(1671,1040432681274695833),(1673,1058442681200525451),(1674,1058470169058599051),(1675,563003285842821152),(1677,1121530463808970936),(1678,97315168149560),(1679,62129386938385),(1680,133605830836370),(1681,436899746691678225),(1684,52896777221785699945472050),(1685,57128423450335020332531856),(1687,436899197137412125),(1688,1139536062735409306),(1690,1139547611231649980),(1698,508960090113040416),(1701,15906275499),(1707,4243233072696968011855),(1708,7890085144293779429479474461425679),(1712,1026923531659845782),(1717,8121000024),(1718,94011398602766),(1722,1139543212648333492),(1730,16443539635),(1734,55617266144289887205113992),(1735,76472675473257231524511897),(1752,4612194984015663063088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076445 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf21c4c48f07c1 0x128454643c18c12 0x22b468b884a88ff 0xfd43f888030cca) (w 0x227225ac8130fba 0x12d426a4575851a 0x60440987dd07ea 0x5fc6a244b59026)) (q (w 0x306c38088130fba 0x16c41e45c58fe2 0x212c2c882030a9e 0x1f7426a89bb07d2) (w 0x9043f88c1b1006 0x1b6c0898cf503ae 0x1714421817f096a 0x1e2101c7011026))) (q (q (w 0x21e43d8816d025a 0x624048855b0ab2 0x33d40eb82410406 0x1e625a86db0226) (w 0x11ac41a8a531091 0x16441f484d50d6e 0x1e441e805b0a9e 0x204c3f888030fba)) (q (w 0x44c67a81d70482 0xc9a03cc4b50db6 0x1adc41a81bd14a6 0x16442c783e90a2a) (w 0x1f7441e805b0a9e 0x90440987f11006 0x33d40eb80910dae 0xc9e25a86db0226)))) (q (q (q (w 0x54c42489451095 0x12c41f484e51886 0x1a5c04781bf0056 0xc7c193855b1426) (w 0x1b5c03c81790e4a 0x1fc440188270482 0x62408980911026 0x1e625a86db0406)) (q (w 0x96c456833b1865 0xc3c18b884b0962 0x1ec40b6812d05f6 0x156c2ac81d710f2) (w 0x204c3f88827044a 0x1e442182030312 0x1b6c08980910fba 0x27b44da4153896a))) (q (q (w 0x153c3f8883509ca 0xfcc0a9822b0b02 0x1f7403c88431026 0x1074436884884b7) (w 0x1a5c28183af0942 0x1fc4413831f01ba 0x1b6c33282030122 0x153c2c18515096a)) (q (w 0x204c1f9822b0b02 0x86c3ee80791086 0x96c08981bf02a6 0x7a60bc81e884b7) (w 0x4b409089090ea9 0x1ec40b687970082 0x21e439e869703ae 0x96c045822910d2))))) (q (q (q (q (w 0x7a4392831f01ba 0x8ac33285810a9e 0x44c048880302a6 0x12d436d82030312) (w 0x1f7403c884307e6 0x128c4e7408b9026 0x68c34e869508c6 0x8ac11281d71316)) (q (w 0x14544d385830aa6 0x20d41b183650a1a 0x137c41e86b717aa 0x1e442183f30116) (w 0x204c25a86db0122 0x1f1c3ee88030fe2 0x2e7a03cc113104a 0x4f4596408b8926))) (q (q (w 0xfa44c241138652 0x80e0df8b0482a7 0x96e16c84731519 0x32b2193c5ed0681) (w 0x14544be43af996a 0xfde11583f70b06 0x2afa20ec46d1a89 0x24a2239c317149a)) (q (w 0x6f423c4493865a 0x12ec01f8cbc88f3 0x12c637c888f0cb2 0x12d62c28b31138d) (w 0x12d625a8c9313a9 0x30b22a9c8890162 0x5b425a81f70652 0x1dbc3728cbd0272)))) (q (q (q (w 0x101c44488e9080a 0x33d412080910dae 0x101e35b86fc880b 0x1c142a784a701ed) (w 0x141428a84b10b1e 0xdac20381ed0bfe 0x238c1f484050df6 0x1bbc3788b5f02de)) (q (w 0x1b5c0d2824119ea 0x10160bd86f50122 0x164c058802b1921 0x5bc12086d7080a) (w 0xac2202c17b0122 0x40c37482e51202 0x324409c816d01d2 0xac03986e50096))) (q (q (w 0x89c05880af034a 0x5ec048816f11c6 0x2c619786c08097 0x4e406d815502ae) (w 0x23144da86fa81b7 0x1bc0b6839f170a 0x222406d86e50276 0x1bc437a809f0056)) (q (w 0x86c65e80910dde 0x145402280788057 0x160c12a82c315fe 0x17fc37482b30562) (w 0x5b458e80e90206 0x5bc47186e50272 0x101437f82870122 0x5ec65e822b0dea)))))) (q (q (q (q (q (w 0x1bf2022c21b034a 0x6fc37d86b71696 0x1dc03983b1008a 0x238c10d802b0156) (w 0x1bbc3788b5f02de 0x1bfc143817b0122 0x12c11586f5080a 0x14c2ea80ce8057)) (q (w 0xc3c18b824b0e0a 0x6c403c82fb05fa 0x257c2ff81f70dd2 0x1be40968167027a) (w 0x75c0258cbd11c6 0x5ec048802b0452 0x117a067c009000e 0xdac4da851917be))) (q (q (w 0x160c28a85110df6 0xdc06dc6f70dc6 0x54067816d01d2 0x1bbc3788b5f02de) (w 0x1bfc143817b0122 0x12c11586f5080a 0xca419940cf8056 0x11841728c0c8667)) (q (w 0xd8c5d98078880f 0x26a422e8a810df6 0x7dc2c18515080e 0x3a45c281070666) (w 0xa1c3778b5f11c6 0x12c637a86f10456 0x160609d8139032d 0x3940ad89470e05)))) (q (q (q (w 0x93c08183b900be 0x33c2c0816d0962 0x12c65e802b0452 0x244378816f11c6) (w 0x101437f828702f6 0x2ee425f402b8dea 0x56c071829f079a 0x1cc4ad83b90146)) (q (w 0x1bec61389a88097 0x86c0de82b70b16 0x1cc0548cbd0096 0x1bc447186e5020e) (w 0x5bc01584050dde 0x59c074817b0122 0x101c54080788097 0x10241c5839510b6))) (q (q (w 0x2a4199807703ee 0x2d7c4718cbd0392 0x5bc074802b080a 0x11411286f10206) (w 0x5ec048804b001a 0x12c465e40458dea 0x40c0228229044e 0x24420286ff0096)) (q (w 0x4e4372404582f6 0x5bc022816d0276 0x1160bd809111c6 0xddc03c83cf14d5) (w 0x1ba41c581b10812 0x75c052895f0076 0x1be41148227166e 0x1c62d80090122))))) (q (q (q (q (w 0x18dc01881268077 0x141402a83a10a32 0xdac3198b99136a 0x6ec0df86e90df6) (w 0x4f42ff803b034a 0x1bb4371816d025a 0x2d7c0b788e30dee 0x5ec04886ef0de2)) (q (w 0x1bd420286ff050e 0xae02280150056 0xd401b822b01b5 0x5401580e917da) (w 0x101437f8287008a 0x1bd437786f116be 0x13345ef83e08057 0xdac4d4845f08d2))) (q (q (w 0x1bfc14382388077 0x145462487030a56 0xec37d80458a22 0x41401a80370dd2) (w 0x2d7c37b86e301d2 0x1b9c37a86ef0de2 0x222a01bc0150056 0x53420382ad0b7e)) (q (w 0x18cc31684d70a2a 0x6bc10c8a6d0a0a 0xa8c02286fb06d6 0x1bc437b86ed0dc6) (w 0x2401586e70dde 0x5b409e85ff002a 0x1bd404688e302de 0x2ea025c17b006e)))) (q (q (q (w 0xafc1608a9f051a 0x2437c804b0dd2 0x5bc01b816d027a 0x12e471817b011a) (w 0xbf437e81d70281 0x1a0c37e4055911a 0x348426b84e10147 0x15637780550496)) (q (w 0x2adc052c4c91175 0x2d7c37d805500f2 0x5bc0b6812d0de2 0x1e4052888a819f) (w 0x1324229849a814b 0xf84265849c81b7 0xdec06d899517be 0x33c27d803b06ee))) (q (q (w 0x1bdc371804b06c6 0x1b9c37786f116be 0x5400480070056 0x5b409e85ff025a) (w 0x5ec046816f006e 0x1372025c6f511c6 0x3d444686470cfa 0x2d4c69082a30496)) (q (w 0x265426b840d082e 0x2942ca80db0a0e 0x1b8c27d836b0076 0x2492052c6f10dee) (w 0x15403c8b7b0672 0x29437d81c10dd2 0x4f42ff804b034a 0x23401b816d025a))))))) (q (q (q (q (q (q (w 0x238c0038009002a 0x1bbc5af816f02f6 0x5601586e70dea 0xe7c46b894b00f1) (w 0x75c0f0806f0dfa 0xae4054822b0426 0x224039816d020e 0x69437886e50276)) (q (w 0x7840a086fc806f 0xcec109404b83ae 0x3d4540405585f6 0x22ec26b84c9086a) (w 0x18c403c8b390c8a 0x7840ef804b0dfa 0x3405a805503ae 0x5bc37686e3006e))) (q (q (w 0xde0d286f116be 0x1c141ef8d6d0479 0x22ec26484a7156e 0x2240b6404b91ae) (w 0xc344b28881170a 0x2224474875c80ab 0x1bfc1158a930d16 0x1540eb8b6f0426)) (q (w 0x158c09e804b00f2 0x2d7c0b781a5006e 0xde37386ef0de2 0x1de402a87d30df9) (w 0x9e4382404b8dde 0x22ec2d284a70496 0x4f40258079082a 0x28dc55b40558de2)))) (q (q (q (w 0x169426484a304b2 0x29620a88d71176 0x29403c87790145 0x2ec426b80550bfe) (w 0x2d7c37b86e3006e 0x5437386ef0de2 0x5bc0bd88e30056 0x35b458140378dea)) (q (w 0x22ec22e80790042 0xe9426584cd0dfa 0xdb41f383e5073e 0x1bc45af8037010a) (w 0xac37386f50dde 0x15612980ba806f 0x70c5d884d70095 0x12e09686f900aa))) (q (q (w 0x5b4002807d16b1 0x2a041b680e9016e 0x1692002c12d156e 0x196c09b84db017a) (w 0xe9c01888a50c9e 0x132452d84970742 0x10540bc846908c6 0x1ba456686e480ab)) (q (w 0x6940b680450112 0x2a04002836301d2 0x12c03c8055156e 0x1bdc37686e305da) (w 0x5bc0bd88e302f2 0x1b9c37786f116be 0x4b437a80150056 0x1702002c6fb006e))))) (q (q (q (q (w 0x1334231836d041e 0x2a0422f833f08d2 0xb0415d80e90586 0x10d412582f10dd2) (w 0x6945d884d70b4a 0x4cc37786f70dc6 0x1163788079082a 0x25d4042836d07c9)) (q (w 0x133423184c9092e 0x5345bd404b88d2 0x18b4318864501ea 0x12c55b8a8106da) (w 0x1b8c03c8415008a 0x1bbc37886f70dda 0x2292022c1350266 0x1c0a051c4a3094a))) (q (q (w 0xe7c1ec87ed10da 0x1a0c37e84e1092e 0x29637386ef0de2 0x261c067c3eb099d) (w 0x1a740d180a3014a 0xd941b6802f0c5a 0x1bc437b86ed0dc6 0x4d409986fb0dde)) (q (w 0x2141f340a58b2a 0x133c1f783eb130e 0x1bdc37184950922 0x38e37786f116be) (w 0x34840b682b91709 0x13845b4800d0112 0xe7c1d286fd0ef2 0x38c22c40e58dde)))) (q (q (q (w 0x11409a86f1014a 0x2965af86fb0dce 0x13241f08451092d 0x11407280a5099a) (w 0xdc09680050bfe 0x2d7c0b7817b0df6 0xac37386ef0de2 0x36a002c6f5002a)) (q (w 0x2654025845f016e 0x21401d401586d6 0x5426684531732 0x1161c484ce806f) (w 0xf9c1d2812f17bd 0x132c452865b1ab2 0xdc02283ef07d6 0xdac00a8415081e))) (q (q (w 0x1bbc01586e7000a 0x1bb43718b5f0de2 0x33a002c6f50dee 0x29d45dc4015894a) (w 0x1bfc07787948057 0x1bd40778c8c806f 0x12e27c8d84808b 0x1e2052c5b500f1)) (q (w 0x167405240cf8cde 0x116a06dc40d09ae 0x224403c40e3881a 0x20fc5f8880481cb) (w 0x296c306859e825f 0x322209bc3a50a7a 0x178a0a0c1ed163a 0x20520a0c141012a)))))) (q (q (q (q (q (w 0x1f7c03e812f07ea 0x50604886dd0282 0x271a0a6c6d10d4d 0x109c4aa835b0b0e) (w 0x34845a98bb50b5a 0x13840048be1037e 0x271c2c3822482b7 0xd6c0f7806713b2)) (q (w 0x9a420d819f06ae 0x1384630815d0526 0x15ca01cc7790072 0x1c62708c6100e2) (w 0x120d7c0ef0009 0x78600b81df82fe 0x32fc53f8db10ec1 0x13fc0ba822b0482))) (q (q (w 0x5b4182813d044a 0x30b2107c16f01fa 0x165c4114213866a 0xc3c41787fb103e) (w 0x4fc00781eb0c3e 0x336209fc2671102 0x5b4109813f0da6 0x6042af820f0b86)) (q (w 0x99c0f0827103be 0x12cc515413f82de 0x6fc32b420f8286 0x34842af84e30336) (w 0x4fc454800f041e 0x2441948174827f 0x5bc5998be3163e 0x4fc2e88a6913de)))) (q (q (q (w 0x23f209fc1e103be 0x78407f80910826 0x4a107c3f903be 0x157c0b6813b0302) (w 0x83c0ba80ff1446 0x7840b782e110de 0xb8c35f420f83be 0x16bc2d984e31a36)) (q (w 0x19b420686d90b6e 0x1b4c52d8649062e 0x1a7c36286df127e 0x77c0c086a10d36) (w 0x13c3034213827e 0x34840ca84e30a12 0x4b40b680f9006a 0xce412588d905f6))) (q (q (w 0x5bc15882b30586 0x36c52d4035834a 0xacc253898b0496 0x1ed43d6879f0f46) (w 0x8940d281d7006a 0x24409f81df044e 0x1eba01ac1e10426 0x1ed43d6879f1b62)) (q (w 0x4b43428cec809f 0xc7c5ff84831666 0x207425389ef01ba 0x5bc6d8880114fe) (w 0x111c33580f681b7 0x904027809101b6 0x7840ef82130456 0x258c12640db827e))))) (q (q (q (q (w 0x1d8442382e30ba2 0x273c23089ee8433 0x1f640598cbf1076 0x8ac120821901b6) (w 0x36e0f081df0426 0xc7c4c584d71a41 0x1e144f9870d0496 0x1e4c3cd87810f12)) (q (w 0x8940eb803502f2 0x77c10980db0122 0xd6107813f03c2 0x3a40b6888303ed) (w 0x24406d8225006a 0x5bc09f81e10426 0x10542dc859e806b 0x4fe1948c9a81b7))) (q (q (w 0x83e3a5881912e9 0x84e4f385d712f1 0x9540968adf055d 0x3bc37742198362) (w 0x1af211cc0170f9a 0x21642fb423d89c2 0x98e1318078849f 0x1e2133c26700f1)) (q (w 0x175403c42698ba2 0xa1e2d8807884e3 0x1e215bc5af00f1 0x138403c42b98b66) (w 0xdde2ca84de8677 0x1e213bc59504ed 0x108c03c437b8b9a 0xe2e2ca84248713)))) (q (q (q (w 0x1e21cac5ab00f1 0x165413a426d84da 0xee62ca84e484eb 0x1e21e6c5951239) (w 0x216c03c43cf93be 0x1016511807887f3 0x1e2204c5951541 0x299c03c441b8836)) (q (w 0x109659480788847 0x1502223cb9700f1 0x16545ab44918b2a 0x12ce2ca8bd88963) (w 0x1e225fc88700f1 0x325403c44cd916a 0x136e4e18078899f 0x1e226fc87100f1))) (q (q (w 0x14c03c44e197ba 0x1396663807880a7 0x1e22a0cb5300f1 0x34d403c456393a2) (w 0x161632e80788b03 0x1e22c5cd2100f1 0x37c03c45979512 0x2ee05d807881bf)) (q (w 0x10fa0e3c1c700f1 0x25e403c443f8b2a 0x107e2ca841e8b3b 0x1e22d5c5950bc9) (w 0x20ac03c41998332 0x16c63b680788b5f 0x1e22d9c6d100f1 0x16b403c431b8636)))))))) (q (q (q (q (q (q (q (w 0x16d62ca89168b5b 0x2d122dfc8bd00f1 0x264403c45c18b2a 0x9601280788b87) (w 0x1e22e2cabd00f1 0x31cc03c45cd8d0a 0xc8e2ca83228b9f 0x29f2224c44900f1)) (q (w 0x176403c45d18b2a 0x175e34880788bab 0x1e22ecc6bd00f1 0x165444945e58caa) (w 0x2e00580788be3 0x1e22f9c93700f1 0x165427840cd819a 0x18362ca895289e3))) (q (q (w 0x1e2080c5950201 0x7cc03c425d84ba 0x32e065807883e7 0x1e230fc595129d) (w 0x165401546298ef2 0x1162ca80448057 0x1e2318cae100f1 0x27bc03c414d829a)) (q (w 0x104e20980788c67 0x1e20adc15b00f1 0x1c403c40398072 0xd601a807880e3) (w 0x1e2109c21300f1 0x16541274079847a 0x326c27a850e847b 0x8fc1a2424f8d7e)))) (q (q (q (w 0xafc16f80108b2b 0x315c3f241038206 0x1752322c80d0fa2 0x1fdc3d281490e16) (w 0x14a440a45d5902e 0x191e16482ae8a53 0x4da324c9410a25 0x4de29c87f7066e)) (q (w 0x282327c9bb0e09 0x1956003809303de 0x19761bb850912b5 0x19960f783771761) (w 0x24c00388c5037a 0x50c1328cb88cdb 0x18942b68c3c8cdf 0x14fa2b6c1a10c4e))) (q (q (w 0x161c287453f89b2 0x304c0f18c8a8c4f 0x205469787268cfb 0x18c38c46858f66) (w 0x3292348c7a50d17 0x2c5c251869787fa 0x5fc4d289f909aa 0x1afe0ef8cd28d7b)) (q (w 0x1b063d2826f09a1 0x1c3438d87110d79 0x12a443a86e10e0e 0x1e946a2879e8d7b) (w 0xb2465946d18f5e 0x1e1236cc6ff0f2a 0x16263c987950b12 0x22ea36dc9310571))))) (q (q (q (q (w 0x35143ca46e78262 0x1c3425487888dfb 0x118450a870c8e03 0xd0a380c78b0e02) (w 0xff434b867b0bc2 0xc4c50d834487fb 0x16f419385ed0cf6 0x5fc3c543278b76)) (q (w 0x5e43c545e18dd2 0x1a5e0c0878a8bdb 0x2ac0b68073181d 0x30143cc40ab829e) (w 0x2443c788fd10da 0x24405583e910aa 0x1e2c2508019002e 0x1b0c3c78681008e))) (q (q (w 0x17842f6870d0d2e 0x363c24640ab82de 0x23f2385c04115f2 0x3632388c0911b1e) (w 0x1c440b3848d1192 0x2ac0b7870b002e 0x17b438640ab8f1e 0x2ae2f080ab0bdb)) (q (w 0x2ae05586970d85 0x12322f0c22b067d 0x12364f182b9053a 0x1e6234bc8bb0571) (w 0x142426b895701b6 0x7bc32a82411906 0x296c3c9855b12b6 0x2ef40aa848d12fe)))) (q (q (q (w 0x267428180730a2e 0x5bc3c78af90e62 0x1e2425380190f0a 0x24418f80ab0f36) (w 0x5c3c581810d86 0x1a5a06dc5ed01ba 0x1da41468b33025a 0x3f409081231336)) (q (w 0x5bc06e80db0082 0x1e6c3c484a70032 0x1b0c048831f0156 0x17b400b878b0302) (w 0x1b0c048878f11fa 0x36e00b878b0302 0x173a246c24b0571 0x36c59345ed8676))) (q (q (w 0x1a3a34bc78b01b7 0x15fa347c5150a56 0x15463cd87930aa2 0x1c2e38781790f49) (w 0x134c43e85290e4d 0x1c8438487ac8a53 0x1c4618a89248e13 0x1fda38dc8a11271)) (q (w 0x4c440245a18b42 0xcbc56c47258e4e 0xe361c68b6c8e53 0xabc54082550f45) (w 0x1d4c0888a808e7b 0x5fc64541119966 0x7e40d781108eab 0x4cc54287d08223)))))) (q (q (q (q (q (w 0x1d1422f849b092e 0x119c3fb84151012 0x7e4002846d08e2 0x1d5e00287550942) (w 0x9441788b19067d 0x100426b802f0b4a 0x5b4048801f16d2 0x12843a383c70272)) (q (w 0x1ef440487f70e8a 0x22409d816c84a3 0x2034354840904a2 0x5ec3e8876314b6) (w 0x4340bf87f7082a 0x1d5c074810b01da 0x5bc2ff81110d2e 0x42e25081f9000a))) (q (q (w 0x9ac05581af0c8d 0x92c09e808d0112 0x203a044c17b04f2 0x2ae5a881f114b6) (w 0x17041cc8c130ea9 0x32405581050966 0x1f44044816d01d2 0x4f413c816f03be)) (q (w 0x42c2ab8415065a 0x5c40fc84a1000a 0x70c5d78d128113 0x5e438f40ab833e) (w 0x39c092410b901a 0x70e2db848c8223 0x136a0efc765152d 0x1a5c43541f186ae)))) (q (q (q (w 0x12e2128c78b08c2 0x1e443c387630822 0xddc34c87830f1a 0xfcc1f787950726) (w 0x1e2c380814908c2 0x1e3c00c8ab10776 0x134412887850f36 0x1e2c230869709aa)) (q (w 0x94620a83708293 0x9e4312863b0799 0x12843c5870115ee 0x96409982fc84d7) (w 0x190c0ce80f503ba 0xdf43c980a30d2a 0x2a0455b83930046 0xb4c1fe80190f2a))) (q (q (w 0x1cbc3c682d905ae 0x128c26a878f0f06 0x9ac3c08799094a 0x13440a489bb0f36) (w 0x1e2434b84610f16 0x17dc1c283268047 0x1cbc3c680230bf2 0x1e6425284d50f06)) (q (w 0x26ec3cd826b0f02 0x11843c584d10292 0x236a011c7890d2e 0x17ec3cd41498482) (w 0x26ec3ca84a107d2 0x1e146a284d109aa 0x1e2c01189670f12 0x652011c4610d2e))))) (q (q (q (q (w 0x1b5c04780af00e6 0x9e43cf42598482 0xab2135c24b04aa 0x6c419c81d7169a) (w 0x9da169c255124a 0xc240ac8291018a 0xb5e0c0893e818b 0x24c04a855f0e8d)) (q (w 0x5ac513822885e3 0x15424d432784aa 0x59c6764055882a 0x2b5c2ee829d024a) (w 0x24447e860501ba 0x23ec4514371802e 0x4444cd437d81fe 0xa7c54541118312))) (q (q (w 0x23f208ac44d022a 0xe4e00b809111b2 0x36c3a085610e15 0xfa418e860f09a6) (w 0x7da06dc8e10032 0xedc02f83d70a8e 0x75c10d80db015e 0x310439140db8122)) (q (w 0x1c62027c04f049a 0x8ac027824d8baa 0x142406d82251906 0x145404881c9162a) (w 0x13e30285b70c0e 0x12445d8865d0335 0xa74184804f0dae 0x9a41498ad70bba)))) (q (q (q (w 0x45409580470726 0x44407c816701fa 0x244303860506fa 0x183a027c189002e) (w 0x1e2a06dc8e10ea2 0x6431f8045808a 0x1e2c697870c8223 0x134208ac78912fe)) (q (w 0x32fa095c4d30852 0x348a14ec1d91aae 0x1fdc38b86cd02ee 0x1bf43c541778f9e) (w 0x25c21bec6970f0a 0x2a044038805059e 0x29644b8439381de 0x1c0c20a8a810b72))) (q (q (w 0xede37486f30e0a 0x1a5c3c489fb0f15 0x6460983b70726 0xede25486e68727) (w 0xf1e1be80ef0e79 0x273c3d68bfd0f5d 0xa6427484a114b6 0x1e9417182951192)) (q (w 0x1e8c20a879f1466 0x15468b43cd80b2 0x15625383f3139e 0xf5e3d984e912e1) (w 0x1ed41eb82e31465 0xf3616186eb079a 0x134445d897111a1 0xc7c5ad43d79502))))))) (q (q (q (q (q (q (w 0x8ac048876f0ab6 0xff655f8885119e 0x100607880f312e9 0x1ae439383fd107d) (w 0xf5c235889f04aa 0xff620a8a5b002e 0x1e2c40a825511fd 0xb0c16e82e307fa)) (q (w 0x93c44e43fd882a 0x5c204c0ff037a 0x296c0ae8cbe889b 0x1641fe8059082a) (w 0x2adc51b849687fb 0x168c09980f30b76 0x95420a88bb055e 0xb8c426846b091b))) (q (q (w 0x20b43af82c30ec2 0x113616e844c8923 0x1e2c3cd84a707f9 0x6944bd44b3889a) (w 0x3a4156843502da 0x95417c82af025a 0xff44708185062e 0xff625980590586)) (q (w 0x6fc11481d70431 0x17409c8169033e 0xa5414b815f02b2 0x2f6c0c284a10586) (w 0x17640b80170922 0x69426b80330cad 0x20bc02e82ad086a 0xb0c259825507fa)))) (q (q (q (w 0x1a7a02ec01700b2 0x3a4096816f08ea 0xc5c15782f90682 0x1e243fb880704aa) (w 0x113400b82c300ba 0x250c67887de80bb 0x1743e787850fc2 0x1c1202ec059089a)) (q (w 0xb0c02e8005157e 0xddc30d405d879a 0x57e29588c7130a 0x1bfc6a289a30061) (w 0xc441158c1f02be 0x1bdc1a08345061e 0x1be437986ed0dc6 0x16416180050dea))) (q (q (w 0x229c5d280168063 0x244124415f861e 0x229c0af88fd0623 0x57e1718017061e) (w 0xd021fec255199d 0x57c2f083fd0d2e 0x57e17080170586 0x2faa1fecc630d4d)) (q (w 0xb8c0af86a71936 0xc602e83cd0062 0x334c10881810689 0x11745bd889e82bf) (w 0xe440c2874901d2 0x2abc0d283630e5a 0xddc287850d13aa 0xa644848bfd0b0e))))) (q (q (q (q (w 0x57c16e82951192 0x8ac00b82c30482 0x6e60dc87f68423 0xbcc10c889f06f9) (w 0x24419f81b91176 0x232412484a10312 0x5c16182dd052a 0x102417341b98456)) (q (w 0x5c10881b90433 0x84610c80168373 0x866111854518d9 0x2752173c43d0715) (w 0x89439685450a6e 0x3e406981690272 0x2ee410c81bf0156 0x5a411240ab802e))) (q (q (w 0x3407c80d303ee 0x220c66a4219802e 0x355c384439182d2 0x5bc0c281770813) (w 0x7dc110899d02da 0x89221ec01700b2 0xe44250843d175e 0x5d4204443d802e)) (q (w 0x23a402f815502ee 0x58c08d822503ee 0x8641c8843d02d6 0xb9c05588c70816) (w 0xa3448482970942 0xb7414a88c90532 0x5c0dc82110342 0x2a32055c0590586)))) (q (q (q (w 0x304c381811b936e 0xc405580050dea 0xc602e83cd0586 0x171c4cd80731a11) (w 0x2ae00b8091063e 0x59c0a788550e91 0x1f5414a82970156 0x11c47e80170122)) (q (w 0x1a6c27f80910d02 0x1f54250843902de 0x842023c0170fa2 0x1643ef80471192) (w 0x17401886ef19e2 0x4f459287128063 0x105466088ef025a 0xc43e787d10f9a))) (q (q (w 0x128446488e0808f 0x1ddc2c38be080bb 0x2324484872d13aa 0x23bc0a182950056) (w 0xae5db81ed06ee 0x2254458846b07ad 0x50c10488af0bc6 0x1b5c45d81768157)) (q (w 0xac05581bf12aa 0x5a40f6837700ba 0x64455812d027a 0xa5414688ef176e) (w 0x5c16182dd05c6 0x227418288c48057 0x6e60f6829c8157 0x23840dc83350b69)))))) (q (q (q (q (q (w 0x6e417f88fc8373 0x59c0b480ab0032 0x2ae0158017027a 0x105452d84d3101d) (w 0x420dcc3f102ee 0xac13b8c9b17d6 0x93a108c0ab061a 0x5c1868211037a)) (q (w 0x2802055c0ab0056 0xac0558c9b17d6 0x4f402e849a8057 0x105465e88ef025a) (w 0x11c01586f30de2 0x2c54609402b8062 0x15437f89bb08c2 0x1bcc37a84fb0e0a))) (q (q (w 0xc637886f70dda 0x11e2308ad71979 0x74402ac5db1979 0x4b459286e080bb) (w 0x1822055c30904f2 0x304c05584d10942 0x105437c86f500ba 0x1bbc01886f10de6)) (q (w 0x17601582ed000a 0x12a40028c1309a1 0x11c26840ab8dea 0xcb437084a90156) (w 0x1bbc379803100ba 0xbb401580050dea 0x22e426188468063 0x2aba02ec3e918a2)))) (q (q (q (w 0x29fa055c6071936 0x17456380ab0a56 0x12842538d4509aa 0x2ae00b84fb09a2) (w 0x1a641bb847d02b9 0x2002108cb150a56 0x5c10888110156 0x6fc02087a08433)) (q (w 0x5c048899b178a 0xd0c1628206849f 0x1b3c11f8a2d068a 0xd8c1b2824f07e2) (w 0x1e2c54080e9156e 0xbb427d80ab0e8a 0x8442f48d0f0032 0x1fda055c219002e))) (q (q (w 0x2ae10c80ab1a8a 0x23640c48371009d 0x86611f8582809f 0x29fa127c8010d9a) (w 0x345c45c42778bb6 0x176c5d2427784ee 0x160c269893f0456 0xfc412782770432)) (q (w 0x86440842778a2a 0x13c1f882770d9e 0x118430286070a2a 0x84446c84fb0156) (w 0x24b43f040ab802e 0x181210cc92f1a2e 0x1f3c4978219126a 0x1f3c4dd87e08433))))) (q (q (q (q (w 0x2fec2b5827a84ef 0x2ac466082770656 0x864364804f08c2 0x236410880ab0fa2) (w 0x26dc31240ab802e 0x8f466089310656 0x1f4439587df08d6 0xe6c24342118032)) (q (w 0x5840b38121024a 0x12c14f85df1972 0xa842258b748433 0x9e6195862504f2) (w 0x1ab43a3894d1129 0x51425842978e86 0x4a40708486853b 0x19dc41f42e78242))) (q (q (w 0x105452d88410e42 0xb9c0c288e102ee 0x12dc28986d7005a 0x6404a80fd037e) (w 0x5de00b8d0f06ee 0xe2c4cd84fd01b1 0x2c74069821b0442 0x50c07c80d704ca)) (q (w 0x640bb8bb1052e 0x343c0558211053a 0x2f8206cc377002e 0x9940cf81bf0c4e) (w 0xcac10c862304f2 0x2ac687829d01b2 0x2fac2628377002e 0x6fc43440d986ee)))) (q (q (q (w 0x2c740b4814316b6 0xa7406c81ed02ba 0xdda06cc0171a1e 0x2544aa81bf10d2) (w 0x21a4188822282ef 0x2c7412f801703da 0x7b45f3819b0286 0x10fa10cc01718c2)) (q (w 0x6c43e830f1a62 0x50459183f1167e 0x6400b80910442 0x19bc47041418286) (w 0xc7c4cd81b911fa 0x6540a180f90282 0x8641bb8beb18da 0x2ac10880d902ee))) (q (q (w 0x5c687829d0032 0xa745f181948157 0x2cfa06cc16f002e 0x2c8c17881750036) (w 0x6fc06c80910442 0x6e1bb8beb002e 0x3842308b7501b5 0x4a409e830301ce)) (q (w 0x5b40eb8a010242 0x25845d88229005a 0x2fac00d80330a26 0x5bc00b8d0f06ee) (w 0x25410c401b8156 0x343c14e801b10d2 0x6fc10c402d802e 0x343c14e801b005a))))))))) (q (q (q (q (q (q (q (q (w 0x44c0ba401b802e 0xb60f6815d19ea 0x4f42e88b1d0021 0x5b206cccf502ea) (w 0xa8413282f118ea 0x4f44ac80dd0652 0x22ba06dc16f002e 0x9045f18be10ca6)) (q (w 0x280406d81750122 0xb41bb8beb01b2 0xa74055816f0036 0xc400b82091a1e) (w 0x1454127401b8056 0x20142308607162a 0xfd434f887d09aa 0x2b740d8402d8d9a))) (q (q (w 0x33d40d281d70566 0x2ae04882550dae 0x21f4230804f1009 0x3663fb87cf1a8a) (w 0x32cc0d28339064d 0x4b44cd80e90566 0x200435580d905a6 0x1640c480910156)) (q (w 0x6c3d182550fee 0xac00b8d0f0f12 0x1f3c3fb802d0212 0x42400d80590056) (w 0x1e7c0318712805b 0x12a4697896c81b3 0x386525856081b7 0x36c387870d0e4e)))) (q (q (q (w 0x18fc06c846108d6 0x5c68781d70d22 0x16401684150056 0x6140b781090036) (w 0x81c58a887481b3 0x118423482c5058e 0xd141a184d30a52 0x36e27d863f1216)) (q (w 0x164383870d18a6 0x25b43cf40e78456 0x343c07384a90dce 0x42400d80590056) (w 0x8940c2816f005a 0x50600b816501b2 0x5043d2836f0d9d 0x61406c82250456))) (q (q (w 0x42400b801b02ca 0x204428a8b9a81b3 0x168c2db8d1b0c06 0x50636787d10456) (w 0x10540a088a1067d 0x5de115878b04aa 0x16c1248bfd101d 0x168a0dcc6230a9e)) (q (w 0x6e63e881b90b6e 0x16401685210f15 0x5c687801b0f4a 0x3082103c1090056) (w 0x334c3a780dd0942 0xfdc1694211921e 0x6e417982111022 0x10544508345040e))))) (q (q (q (q (w 0x1b3c1b782550fa2 0xc5c40b830f0456 0x343c3c580d902ee 0x16401687a50056) (w 0x50400b81090036 0x343c3d2878b04aa 0xb420a802b002e 0x506084801b00b2)) (q (w 0x5de0b680e90565 0x6940df81950276 0x36400b8229063e 0xa4c68d82488373) (w 0x5441c5420784ea 0x34e07c80d501a6 0x24c10f819b1761 0x34c6948151812a))) (q (q (w 0x5c687820701b2 0x34e084802b0036 0x34e06981690371 0x343c02c83b701cd) (w 0x42400d802b002e 0x39e0ba8141005a 0x494090838d0091 0x5ac10f815101aa)) (q (w 0x13520a8c017012a 0x11ac4d041b987ea 0x4ec16680130e76 0xc7c0d281bf02ee) (w 0x39c06981510452 0x164015801704aa 0x50406c81090036 0x34e44f8a808027)))) (q (q (q (w 0x3a4069868f0c0d 0x8a40df8af902da 0xb400d805902a2 0x5c687802301b2) (w 0x1c32073c1090056 0x343c00980e71882 0x8ac084802b002e 0x8ac06d40138282)) (q (w 0x1e7c1fa87810e66 0x1e7a06dc6c50302 0x39e36281811a46 0x129c3da8d8f04bd) (w 0x65409d80e70942 0x544114831f037e 0x50400987a901b6 0xac00b8d0f00b2))) (q (q (w 0x36401681090036 0x39e3328b5a8027 0x9220a0c9231401 0x129c3da81410ace) (w 0x1c0fb87a90942 0x3f40b6812d0936 0x1e9406d831f01ce 0xb420a802b1a1e)) (q (w 0x364084801b00b2 0x5c009821d0436 0x49406e8a0081b7 0x5460d880228283) (w 0x4940618141028d 0x1a40fb8c6102a2 0xac687816d025a 0x8740eb81090036)))))) (q (q (q (q (q (w 0x3f40734147802e 0x87406d814701f2 0x36400b80130436 0x55c05880488027) (w 0x3c06e8c3b02aa 0x424015819500be 0x3f40b380f901b2 0x5c009816b044e)) (q (w 0x1262308a80801f 0x1c32058c4f317d5 0x10543488d2f1242 0x248406940db83ae) (w 0x12406d800f009e 0x3a401680590162 0x4240158d0f0036 0x5ac07e80e7034a))) (q (q (w 0x1ed2007c01701f2 0x11842748973180a 0x7bc3d68a81074a 0x1e7c3d287351402) (w 0x3a407c80fd001e 0xb420a80170162 0x3e084801b00b2 0x4c09480290739)) (q (w 0x5c027860701b2 0x1a12014c1090056 0x65c06a869108d6 0x364009812518e2) (w 0xb420a802b002e 0x75c084801b00b2 0x4a2014c00f0052 0x89c00981890082)))) (q (q (q (w 0xac00b8095037e 0x18fc34840d38212 0x65c06a80db82ea 0x4c014812518e2) (w 0x6c015801701b2 0x34c0eb802d0212 0x30c0cb4029801e 0x2444cd812500d2)) (q (w 0x5c06980290312 0xa600781090056 0x126a061c1b10e69 0x30c09c81b104de) (w 0x75c20a812d00d2 0x4841ce851081a7 0xc7c06a80910442 0x1b02092c017030a))) (q (q (w 0x2444cd41298e16 0x51c0eb80da828f 0xa4230802301a6 0xac6878059005a) (w 0x5c00781090036 0x31c4092819a81b7 0x5b4110803301b6 0x34c0a380d90026)) (q (w 0xb400d805912d6 0x343c0148023001e 0xa6084802b002e 0x6240208d8d12dd) (w 0x6fc113801311fa 0x2c40078029012a 0x42400d802b002e 0xc7c09d8194801f))))) (q (q (q (q (w 0x2f6c432870c8053 0x22ec2508bcd0952 0x1e2c38887188067 0xa401980d38f4a) (w 0xaca014c99b025a 0x32ca06cc78516d6 0x13c098870d0aca 0x9bc54a40db8092)) (q (w 0xcc06d87af0e16 0x1684069403380b2 0x36401987a501b7 0xe7c25084968067) (w 0x27c5ad806f02ae 0x16420a80491876 0x37400b82250312 0x3a407c81670066))) (q (q (w 0x4c47e82410052 0x2c41148225034a 0x164016802b1a1e 0x3c4c081090036) (w 0x3745f24029802e 0x34bc069402d9a56 0x174c38940338262 0x236c1b040338066)) (q (w 0x35c0084049890e 0x4c11185cb032a 0x24c048816502d6 0xac00789810052) (w 0x3e0588109002e 0x36c18084a90255 0x4600c84150066 0x4e3d282ef0da1)))) (q (q (q (w 0x1d4c077846d0e79 0x36c00887890de6 0x27aa008c0190026 0x1bcc3a98717062a) (w 0x314c49d40298f12 0xa420a8d2f0dc2 0xa600c817b008a 0x64609852b080d)) (q (w 0x1b141fa81ca8067 0xcc014879f0f4a 0xa600c817b0022 0x1652022c17b0221) (w 0xf2c3c586cf0592 0xc4022803308da 0x3c0bd80190052 0xa1419083968053))) (q (q (w 0x1162c183450686 0x1be58a82df07f9 0x309a04fcc150fa1 0x347c1a285150586) (w 0xdd436740d3847e 0xf2c04f80d301af 0x3660bd8c1300de 0x46206dc0b11749)) (q (w 0x23e444b8065051a 0x1960588ba5037a 0xafc46980e90cf9 0x3c0bd80b11716) (w 0x59c65c867c8223 0x97c64e8caf01d2 0x466007817b0162 0x5144588cd11175))))))) (q (q (q (q (q (q (w 0x4640884125825a 0xb040e081248223 0x327447781670286 0x3c058811105d6) (w 0x1c6443087a48223 0x7c088863f0d9e 0xa406c817b00ca 0xd940874111801e)) (q (w 0x204411f8045068a 0x1f4437a86cf0e32 0x18fc1f887450fee 0x36408885e900de) (w 0xa4007817b09f6 0x1f342548d228053 0x1c543f187e50d96 0xa6007817b0052))) (q (q (w 0x16a43f982b507a9 0x1dac040823305aa 0x1f3409e825301b6 0x1f9437880590d96) (w 0x116014800f02f6 0x1bd4367820b1029 0x3a404083d481b7 0x135430f87d10d9e)) (q (w 0x44610483f1127a 0x164c197852d0ad9 0x13441f484a103c6 0x1bc30a80db09aa) (w 0x3640bd80b10222 0x1bc032801e80df 0xa6014800f008a 0x27c06b80d30555)))) (q (q (q (w 0x11600c817b0066 0x2a02037c1b90d75 0x1b3436180d981de 0x1be00c806f02fa) (w 0x1f3c37780d90f09 0x3c0bd804500de 0xd9a022c0290032 0x1bd400c878b01de)) (q (w 0xcc06983ca80df 0x1143e886cf00de 0xa6014800f02f6 0xce1f4898507e1) (w 0x11840bd84d500dd 0x3c014848b0066 0x261404d80488067 0x44400f404591ba))) (q (q (w 0xcc058804500ca 0xa4245846102f6 0x3a41ea4029801e 0x1b3c03780811502) (w 0xce0bd87f70fa2 0x107c278867f04a1 0xfd41ff83fb0946 0xf52022c4d509a2)) (q (w 0x3a43648ab707ba 0x13ec26a8a81008a 0x1bcc04e86cc8093 0xcc0bd80490f9e) (w 0x1e244fc86f28093 0x1aec3ba86c280cb 0x1240328415008a 0xce0bd84fb0066))))) (q (q (q (q (w 0x1bc4365809d0f99 0x239a022c00f0fca 0x304c06b8b150586 0x91c022803308c2) (w 0x8ac007817b0412 0xa6435340338052 0x304c1248b1513b6 0xa400780b108c2)) (q (w 0x1f941ed87cc808b 0x126022800f02f6 0xd140de88c1021d 0x1fdc37a806f0a2a) (w 0x2060bd8d450b06 0x1f4204dc4d51021 0x12404d808109aa 0x8ac007817b07e2))) (q (q (w 0x114019801f0052 0x176c164864e8093 0x346c01187530d4e 0xd141618aff162a) (w 0x1be0bd80b100de 0x2aa40de866d1715 0x8ac007817b00de 0xcc00f8049008a)) (q (w 0x283c5d840298052 0x66c5f34033820a 0x25540cf40458406 0x3094022837704f6) (w 0x2c447e829d0656 0x11601482410122 0xf1c0d28b7b0dd5 0x304c1be837718da)))) (q (q (q (w 0x61c00840498032 0x5c4008406f82de 0x25dc021814e8023 0x25542a289230d02) (w 0x1240cf81bf1302 0x24405888fd15fe 0x90400881390276 0x2602021c00f0052)) (q (w 0x1a02024c19b0a8a 0x12459c821b071e 0x9ec2ed8ad90c46 0xcbc09d81390086) (w 0x114037816d0022 0x24405888fd001e 0x144a021c0290482 0x15cc10d80771306))) (q (q (w 0x1161208c83063a 0x293a009c5ff0025 0x75c0d8879b0d2e 0x2dea024c19b1302) (w 0x6fc39886e50592 0x1240228b37034a 0x4f409d81390026 0x3c0c3816d025a)) (q (w 0xa4120822b0122 0x232c38c40498086 0x5c4470812b102e 0x8ac12080430092) (w 0x183a021c029001e 0x67a024c8e10256 0x2804024832b184a 0x5c400888d50ab2)))))) (q (q (q (q (q (w 0x126048822503ae 0x4f409c80c315f1 0x61c0b68c71025a 0x1be048822503ae) (w 0x304c57f8b7b0251 0x232422182e48103 0x14ac25a85711a96 0x5244c28a53089e)) (q (w 0x26e38e82250162 0x304c04081150251 0x1bc0488227034a 0x3c01480430ede) (w 0x5c43158c248103 0x3643a1409d95fe 0x2354500809d0e62 0x26c60980810062))) (q (q (w 0x1dbc112806f0092 0x6400780b10086 0x2222021c0290122 0x2a41e8807b06aa) (w 0x2582024c76f044e 0x86c0f6806f86ee 0x23f41208011163a 0xa404880b10092)) (q (w 0x10c5c2816702c6 0x44c0374011801e 0x1f3c5af863c8093 0x642308c8b1502) (w 0x2bfc659837c80df 0x32ca03dc0131826 0xdf2040c4350ea6 0x20404dc6e908da)))) (q (q (q (w 0x1e2c67588168103 0x1bc03d88ed0102 0x75c00c84d70a8a 0x1a0456c40818026) (w 0x1141c7832f013b 0x1240fb808118da 0x2e140b180e90452 0x23f4008800f0086)) (q (w 0xa412080910162 0x1be03782e48093 0x176c31286810a5e 0x1ba061c0b1065e) (w 0x24842a8406f8a12 0x1144b485150db2 0x8ac07480c300de 0x69412080b111fa))) (q (q (w 0x86c58e801300f6 0x2c447e82410092 0x58c07480290122 0x44007804302ce) (w 0x56430c82a0808b 0x2042b98547065e 0x324060816701d2 0x7dc05480770762)) (q (w 0x440588a010666 0x8940b1876f020e 0x2e140148091008a 0x12600782e90086) (w 0x89c112871d0aa5 0xcbc297809c80df 0x204024857312d2 0x1dc19981f700de))))) (q (q (q (q (w 0x89408380a91402 0x2e1400880450ede 0x24402180e902c6 0x46014800f0162) (w 0xefa021c09b0f15 0x6bc11c80370882 0x16dc03a81d10c0a 0x105421a856109ae)) (q (w 0x95400f82c30ea6 0x4400980190086 0x21cc01b4045801e 0xda024c2af035e) (w 0x135c03a81af19be 0x11420a8435061e 0x4c12a80490ea6 0x640088043003e))) (q (q (w 0x12840624013801e 0x5bc0b8830f025a 0x2df43a688d7092e 0x11c423383cb12ea) (w 0x64420a8a81013e 0xac40d682af04ae 0xde00c804301de 0x1fdc5af841d1001)) (q (w 0xc416480370f9e 0x3c27880430026 0x46008801f0032 0x11b411581530c3d) (w 0x643fb8b5f00ca 0x642038a808027 0x14ac00c80ef0026 0x1bac1448d1a8027)))) (q (q (q (w 0x4c015801b0de6 0x4e0088019001e 0x14ac009802305c9 0x96a008c00f0022) (w 0x1e2c3cc8013936e 0x166c3ba40238d2e 0x2a0415787f71136 0x8e01180ef1826)) (q (w 0x1bac381847f0919 0x1bcc37186f70dd2 0x6400d80050dde 0x441c98aff1826) (w 0x2bfc1c98023001e 0x3c00c80111826 0x1f7c0bf80128023 0x15b464440138fa2))) (q (q (w 0x96c187822b1526 0x143200dc341068a 0x16dc28a891506ee 0x5fc40a85f70bf2) (w 0x23dc51b40238036 0x134424b8745102a 0xd8c01184a10112 0x2a0455b80ed01d6)) (q (w 0x128400d4023882a 0x8c3fb8b5f134a 0x8e12d86168037 0x20543a689130bed) (w 0x8e011817f1022 0x22426888731021 0x4c00d80230942 0x8e58c83d48037)))))))) (q (q (q (q (q (w 0x3a41b283dd0d2a 0x269426a80150946 0x1f245408ab702fe 0xb4440288150eb6) (w 0x13c4009801b05b2 0x19a440a401b9826 0x21cc52a86a4806f 0xb644a8881702fe)) (q (w 0x205401b89a48087 0x6e609801b0086 0x1fcc6a289110fdd 0x6c3f281f90f9a) (w 0x23c43fa401b9826 0x7e426889bb0942 0xb7c353403780b2 0x10e2308429162a))) (q (q (w 0xdcc24783a50ee1 0x19cc02184d31a2e 0xd4c45286af0cb6 0x307c01b847b08ee) (w 0x1ee42f480b109f6 0x1f340fc87e50fce 0xa4008801b0fc6 0x7f45604037801e)) (q (w 0x33b4495404599a6 0x58c0b38445053e 0xcc44ab8b151a36 0x11b40bf82df1586) (w 0x91429580450d4e 0x4400d82090162 0x11601b800f0052 0x113c5498cb71491)))) (q (q (q (w 0xb7c65b84c48093 0x7f430240658162 0x1aaa037c46108da 0x322c3aa84d51502) (w 0xf14470817280eb 0xd6c18c85730a06 0xe6430281d10912 0x1454297804b0522)) (q (w 0x3a419882bd0702 0x31bc08e806f00ea 0x11402482090162 0xa400d8065006e) (w 0xcc203bc011001e 0x1bc03a80e914ba 0x19403b837702ba 0x6c01b80450092))) (q (q (w 0x44014800f0412 0x31e400380e68037 0x8a4058810300ca 0xa40488011037a) (w 0x2e2c63d8574806f 0xdc683837703de 0x24436b822911fa 0x4401480b1037a)) (q (w 0x1c1407483c08053 0x13444dd8a810942 0x10c02385ee806f 0x1bcc37880371826) (w 0x6c01580050dea 0x4400780b1003e 0x1adc40f40118052 0xd7427987d5138e))))) (q (q (q (q (w 0x1b4a00dc7fb09ee 0xfa41208d170302 0x13dc27a858d18c6 0x1fec0d087611016) (w 0xfa40f08d168053 0x202c27b84f50b1a 0xa43fd81a10ec2 0x5fc00b86f88053)) (q (w 0x318c115880b0686 0x9042ae86d28057 0x202c0158c630456 0xac18788a68057) (w 0x13e420d40298052 0x15ea015c4f306be 0x6a01bc2cb08d6 0x4440d87d507e6))) (q (q (w 0xa4411880b0342 0x217a00dc02b0fd2 0x142c42640298316 0x9fc17a86668057) (w 0xac415980bd0146 0x10e2a1849f092e 0x2ac2022c01b06c1 0x6c34040478036)) (q (w 0x1be00d8c9c8093 0x34c203ac01b18dd 0x6c6ba40778036 0x20600d811c80f7) (w 0x16c2044c01b0175 0x6c47e409b8036 0x2a600d8904813b 0x9ca058c01b0cb1)))) (w 0x6c0e240bb8036 0x30e00d8d608183 0x182a005c01b0015 0xc58036)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,10200817688),(5,9335043412525758087282),(7,15503401075),(8,1892467),(9,9335169442388971733017),(10,436899197540229197),(11,1425561),(12,1491030),(13,229),(15,1425454),(17,8194546611268061119031659989303310),(18,9003006506854553919602),(20,66496713050082214595928203),(21,138555109113945),(22,3671529658596899419609045899804810),(23,122407096840672632358789126),(24,1040434328461271064),(25,1040432130377834634),(26,9298280538107340922913),(27,4464621025927757226016),(28,5030619483952530601935874364063858),(29,17115838926879030924528188660329398278),(31,1139543212648267957),(33,10414392391980036459482138625895732662767664283670),(34,14228750536),(35,136903761952921),(36,139103053611165),(37,2007219),(39,1121515066820337809),(41,1139534962686836850),(42,1139547611365310488),(44,1523798),(45,486447589735653418),(46,623997041889021602946918129745),(48,123314603015258981840576578),(49,50031738830877),(50,136904701321399),(51,129207784038539),(53,129207784136843),(55,12550856883),(56,76171477301775316633043058),(58,12349530259),(59,139100906021018),(60,1121525515335147634),(61,139104396075188),(63,463914747386011655),(64,12349530292),(68,1474674),(69,34155733491348372264804366),(71,62870636662092568835793031),(77,103366643630194),(78,12081029262),(79,10201276494),(80,8486322025257252274310),(81,117269494288334069109948482),(82,124258908258418),(83,1135009367121592352),(84,136901614198937),(85,72844237712862868809408567),(86,14832787611),(88,132505379938449),(89,1135035756072149085),(93,66800678634040638034854036),(95,707149264204210315),(96,9335174030111171772494),(97,102816619372694),(98,1139543212648317108),(99,65288156192370657376477319),(101,124257364795506),(102,1058472916428152946),(103,1103481422830567538),(104,116010826260627),(111,124257498996850),(112,616559428347298349991078617143),(113,116004383023126),(114,1139547609016713330),(123,68726725247035),(125,100617461899411),(128,6863013050369298194547),(133,126454307012641),(135,4243161012352741482521),(141,9334597490184164933664),(143,129207784341642),(147,16617195864489124568339110882378334214),(151,9150638968848809320462),(155,69517846831832392396324943),(159,124807254859933),(160,564565946697564617962297696406),(163,788214607454060689),(165,83016886444070),(166,9187564043226448593010),(173,71032915135891115821031538),(174,1925300),(175,98965710635056),(184,10470228001),(186,10470162465),(190,436897547668365329),(193,4464621029226292109353),(199,128648968003619),(202,91819019944070),(203,94018043199622),(204,74962293205176722878677106),(205,124804368777350),(206,14905419600110310195234),(207,99515601338502),(209,194621209362531),(212,91819354816567),(215,684594975807381527),(216,517946396431958042),(218,10846928735012546469894),(219,10847144907794660253702),(225,115456573587507),(227,9335133493863080435826),(228,126456052375686),(231,891353100192596835057327996998),(232,9335174031757284933784),(234,277330306792439746886575341625),(236,1474650),(237,9298275989426595807264),(239,17614299415394551720453234350447181890),(243,163425616307353245215308726278),(244,53332421509149),(248,1058473471284781170),(249,75264635300050911911919730),(250,128654538793098),(251,128655344099466),(252,704545),(253,4464575989931483717654),(258,1139547609419407541),(263,4665206776114060220146751226658822),(265,623996741871657937073822146674),(266,15704358979),(267,9298275989428407902297),(279,25841274978329),(280,7564079388915934544008),(283,1035911484024758359),(285,1134990677303369817),(286,76171476765780980680736824),(289,10201284641),(294,138550948626528),(297,102816619602077),(300,4888575750432803563758522981294222),(301,9335043359741346840601),(302,1139547609688113266),(304,277330306866150144393750085666),(305,100617462112370),(307,102816485367922),(308,136905640812658),(309,9334759629665683824691),(310,102816619585650),(312,139104664068210),(315,1134960438317531168),(317,9335174029561348718773),(321,112434676557185976996888658),(323,134155586650226),(334,842273197621600371),(338,101717107744858),(341,1080947480969617497),(347,134155586912370),(348,134154512908402),(361,52895744001403356337938458),(363,1134986277444886561),(365,128653061865561),(370,1121523865061081240),(375,837753100084912186),(376,96217066496033),(397,563012631691485213),(399,86321931640974),(401,1053968764360048690),(402,138550948626493),(408,1121523862846480534),(411,1053968764360220768),(413,129208120270962),(414,1117025214578606256),(428,9298280541962477576307),(445,139104933027954),(446,131953609867318),(447,4243215057748434214934),(452,117112149532786),(456,1053944579198673051),(458,134704335839346),(460,1121530462466408600),(469,1010189298781438891347935494169),(470,2028404386284037923462673126735878),(471,69823841746828046554751146),(474,58830449418317),(476,15436898419),(481,594245071879327059109264850984),(484,129207784546474),(487,1121511768218574962),(497,648580474050527246),(502,8486020237347470893078),(504,16107307089),(508,1058473471284658290),(512,16617195862012337906097615702759587863),(514,101167351881842),(517,1053944579198673062),(521,824258247879999602),(525,134155586928754),(528,102158438020457321854566470),(529,1121515066753458290),(530,124259378307186),(534,112434676561689027270869044),(535,1080992561818869856),(538,4243192539750297198647),(541,7859263322892843270280),(547,136905574072434),(548,842273745968218226),(555,9002443503568106971187),(569,9187451394952519966752),(572,9187518983037966016687),(575,9334597487985141678112),(585,1139531664554434669),(588,8486020236247892090902),(597,4169428079254035374094),(598,522480784801194034),(607,9298276030114432434290),(608,8892123343588780810296),(614,1139547610090455154),(615,76171477238698530483658866),(621,1058473471284674674),(622,194621209395299),(623,846779546565165170),(624,1139547610761625714),(625,15705358563),(626,1139547610493157490),(627,136355885326525),(628,136351924822074),(631,9298276038364058402992),(632,942181),(639,10469621793),(641,990878239617589387),(645,138546787590233),(651,68915671588532037650309254),(655,544992186337779753),(658,16644472921),(659,136355548889177),(660,9150287675433960472608),(665,1121530463741853880),(666,9150670557827942711496),(671,517973337956999210),(672,8338874179505261527154),(678,129207784521908),(688,4280162589091381600311),(689,1121520564311597170),(690,1116992773615460380),(694,9335137989766931775669),(695,2535548813854562320350263904632866),(697,1135039063265132748),(701,4464621025927824343072),(702,1139544862318485597),(704,1139547609687883890),(706,1139547609419415666),(708,72544183072812711155384374),(709,124256760512626),(715,6899911046513921441906),(716,1139544861378838715),(718,1099007517198532722),(720,85768349900827),(723,98410049232934),(725,8486020237897226706966),(726,136903359094898),(727,846779546564911218),(729,9187564043225642999922),(735,1139547610493419634),(737,124257364779122),(738,846779546565034098),(739,56825306493165181198278796),(740,13724936101522781667380),(741,55616491349509745386061958),(742,115461405974642),(743,134155587002482),(747,1139531664151781490),(748,136904365744242),(754,8633923006042635354226),(755,824258249557745814),(758,1099007517198622834),(759,9297843613625127403552),(760,63779392569394),(761,76473745596116227423928434),(766,7718191139),(774,6863013050369096867955),(775,1135039063196958762),(779,1117024657037000736),(782,122408203798455938494070850),(784,4243233078744281964594),(788,1058472917166243954),(789,12684034080),(790,14351864145614343323654),(791,6789226060327208894534),(792,1139540460714762354),(793,1121515066619011186),(794,486447590205513807),(795,15089733908562725388294),(796,15089887040847405711394),(797,139102986346675),(799,702640713217277984),(800,3186959),(802,126450817302566),(804,8523413684425008275478),(805,3350807),(806,5906292803),(808,563013731606028347),(810,1058472368484507787),(813,3187043),(815,3186983),(816,3350823),(817,66524480462880),(821,138544975421518),(824,2028448957264014187361744988487686),(826,14647165200672710262850),(828,140212951860149181358312424294993061101578),(829,15052993570294320398402),(833,3948044634570407501871),(836,3187027),(837,702614324535320618),(841,15089999657227509891106),(842,14942313105852063088706),(843,12214255649),(845,9664315425),(847,79171347496993),(848,128652524994593),(852,128653061865505),(853,131947905630289),(858,1053922586415644778),(859,3948067152569081397327),(862,4868228962204415992236646360350779),(863,12080840737),(864,837755298503933984),(872,1080966171056357408),(875,1085463728604979342),(877,7748434218219788238904),(901,102265050841121),(909,9150422830156656410656),(910,1085494517279613073),(914,1116978477548396571),(916,1139547609687826589),(917,136351656296505),(925,80273610948686),(927,1474646),(928,85768417263649),(931,80273610948704),(936,1080949678986199128),(940,72544182690003443488702478),(944,16912908412),(945,4243215057748501389391),(946,51132592922694),(951,1040428282691068039),(953,1135039063197065312),(954,436896998114123801),(955,842269349062525062),(958,1012659133566734209357168435218),(959,544988887400439881),(979,7969682573058819367047),(1001,770174366729855055),(1063,132498466873425),(1064,508960089509019718),(1065,1117024657036886086),(1067,1117019159009239136),(1070,1035927981665935530),(1075,9187564043223428407462),(1076,1058448728514674830),(1082,1080949679992873053),(1083,132506990280809),(1085,129205167079563),(1090,68723436617776),(1100,16980345011),(1101,136349643341914),(1102,1040432131183337622),(1103,136351656386614),(1104,136351656443961),(1105,1121496924475826326),(1106,14315123807345938333762),(1113,9002812801486598889555),(1115,508963939007717424),(1117,517964540790104090),(1119,62129655373841),(1121,1044962120432017583),(1124,139102986379445),(1127,136349106503713),(1131,517963990765748250),(1136,16912711773),(1138,1139547609688113333),(1141,132502963200105),(1143,102816753819802),(1145,1035927981665894553),(1146,1139543212648317149),(1155,463924642386993199),(1156,139104060121269),(1157,66524144861216),(1158,544997684231733304),(1164,9187564046524177907889),(1165,517967838720778295),(1167,139102986403957),(1169,139104060407989),(1171,117570471080877648846643206),(1173,1134992874514612256),(1177,128100017651782),(1183,1134986277444886544),(1186,4612231007314721300560),(1188,544988887064920134),(1195,136904768463029),(1198,4464621029226963460152),(1207,6862977013326143496327),(1209,563003285842837578),(1210,2028466290842674116885172300431366),(1218,1121528813870252208),(1219,2028466291749516060052333485178886),(1221,481939042305957930),(1223,463924643528040486),(1226,463919145969926223),(1230,693638465322098827),(1231,136128068501605072126751667837006543773702),(1234,53332488683545),(1236,463919145969901590),(1239,5839020054),(1242,4169428084752130891850),(1243,121502545149984),(1245,563003285842886688),(1248,1058448728513773600),(1250,1035929081647349934),(1251,129758144512204),(1252,3288653839),(1254,544997684231815238),(1255,508960090381549647),(1257,117570471157442691406618630),(1258,127558852821192),(1265,851282596369686674),(1272,1121530462130856089),(1273,68723436568618),(1274,1121528814205984976),(1276,53330005327897),(1279,131957033582792),(1281,828762946549137542),(1286,130307362480202),(1287,124806851911818),(1298,75264635322574957228515506),(1302,30239321489425),(1304,98414009008210),(1310,1139543212648317132),(1315,481939041164943371),(1320,468430992672743503),(1325,481935743771099215),(1327,117269494126185788209430562),(1330,396364601266618375),(1335,4464621029227030569039),(1339,720660613043462279),(1344,517963990832963606),(1347,3837386685927263756335),(1350,9335043359741414146080),(1358,1139544862318362829),(1362,136905572950073),(1371,517963990832963654),(1378,1139544860908806325),(1381,544999334170386488),(1388,1139547609687883957),(1398,414381199000559645),(1402,68613440138143526198296711),(1406,76171476923422911161360416),(1408,1058448728716075162),(1416,14315123789751940145186),(1433,14564352146),(1435,8633913992245169733770),(1436,129207784259722),(1440,87971266215951),(1450,8633913992245169840270),(1453,788210208669253766),(1478,1035927976296177703),(1481,84122774093914),(1493,1135039612953886896),(1502,14832787602),(1506,85221144526906),(1509,833266548525547670),(1512,1139543212648366256),(1514,481935193277063238),(1519,2028466291749516073564784185065478),(1521,842261101517365390),(1523,1058470169796796554),(1524,1058470170803527855),(1527,648571678695759951),(1528,481935193277063182),(1529,544997684567400496),(1532,96768768688143),(1534,1139544862318485692),(1535,481935743771074586),(1540,517972787932479526),(1545,16644243545),(1551,436899196936232992),(1559,1103511113872875695),(1571,14564303000),(1575,517972787999858726),(1579,468430991934480422),(1580,101167352160403),(1581,14027415690),(1586,1135033558256771143),(1590,1117024664487215270),(1592,792729752423284875),(1596,828762948495360138),(1604,16644472952),(1613,1859764),(1616,1085463728873414798),(1620,139100906020960),(1627,136904432885943),(1630,12080840728),(1631,15704948842),(1632,1474638),(1636,8486340006664909479994),(1637,7181434955),(1641,1474656),(1652,134702725259445),(1654,623985859804967667872587481233),(1655,842258350858829885),(1656,136901614051406),(1658,132502896590993),(1659,720660613043437703),(1674,1058470169058599051),(1677,1121530463808970936),(1678,97315168149560),(1685,57128423450335020332531856),(1698,508960090113040416),(1701,15906275499),(1717,8121000024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076445 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a064c01b0be5 0x6c10940d38036 0x36600d814c81af 0xf8a00dc01b0281) (w 0x203c03e80911996 0x6a40b640db8fa2 0x36e3c580db044e 0x135c073c7730a79)) (q (w 0x116c20680e48207 0x39607782af0496 0x11c06486f50586 0x32a42c084e107a6) (w 0x326230878b0032 0x2f7c1ec80f308b9 0x132c1f7849b093a 0x75c5fc83e6820b))) (q (q (w 0xd341a483470a86 0x242c4fa87c8820f 0x8541f480970a9e 0xd241a383e707c2) (w 0x8ac12086c70a72 0x27e43764107820e 0xf9c10680170f7a 0xd341a483470a86)) (q (w 0x41e3db8107003e 0x198a088c9730f79 0xd3448d4113862e 0x25243e441158696) (w 0x4661a583470bb2 0x46406289730f95 0xcec3dc87bd0f76 0x41c3e1834b0692)))) (q (q (q (w 0x26bc3dc41078022 0x1f24319809c8233 0x47623087bd08d6 0xd2408e807d07cd) (w 0x1bb41a3834b08b2 0x1ee43db811901de 0x1e7432a8be68233 0x4641dc82a3022a)) (q (w 0x241c3b34115820e 0x1f041a68347022a 0x213c29e4115820e 0xd241a3850107c2) (w 0x1f0c08387c1069a 0x2522083c7b7022a 0x1ef208ac34b068e 0xd241a387b710a2))) (q (q (w 0xca083c1070f8a 0x6f41d7889d03d6 0x11b44f886ec8067 0x466083878308c2) (w 0x44208ec4250835 0x462088c34b0692 0x49c08a87c906f6 0x1ee408887cb0f7a)) (q (w 0x1cdc3df8351068e 0x1eec1a780030002 0xe32687b88003 0x1bb407f8a311145) (w 0xc235846d0f92 0x41c3c1834b069a 0x63de80010f72 0xe2001c04b1145))))) (q (q (q (q (w 0xcec2a0858b0b5a 0x1a402f85c6820f 0x2a042db8aa480d3 0x26a088c5a3055e) (w 0x2c42c8409b827e 0x17dc2de8260822b 0x177402241198bf2 0x1460989a4824b)) (q (w 0x49e2508c1309a2 0x14c459983890089 0xa544ab85cd0c0a 0xd4307404584d2) (w 0x20344d487d08253 0x165c43d84e28257 0x4c620280cb04da 0x8bc11682810c71))) (q (q (w 0x27e41d582af0682 0x4fe000817f0592 0x1aaa0a0c5c30111 0x52626884d50952) (w 0x1e5442281130f5d 0x20c3164113908e 0x20ca042c001010a 0x1f6c40080110ec6)) (q (w 0xa0414584ac829b 0xae405688c8829f 0x2b61388263057a 0x28a0a8c8f5007d) (w 0x127c5f8811113a6 0x1e4440c874b106e 0x2f5435b836d08aa 0x11ac52d83a5098e)))) (q (q (q (w 0x446000841508d2 0x2f9c3d580a901c1 0x20c441b86551672 0x6400883b90df6) (w 0x125c26383e081c3 0x54c2fe897482a7 0x117c07880f309e2 0x11ac23080e106d6)) (q (w 0x1054231846d08d2 0x38600c80110222 0xfd403f80b901e9 0x16dc361864b095a) (w 0x307c302804f0cf6 0x195459c845f0152 0x1ba43c8879306d6 0x3843c68697113e))) (q (q (w 0x105400883b90222 0x118c236846908c2 0x6d203fc0010032 0x146c0c68021133e) (w 0x13742808507039e 0x1a54330869d0d46 0xe841d2836b0cf6 0x13ac28040a98002)) (q (w 0x117c0a980a909da 0xdac231846908d6 0x2a603f80190412 0x180430382991935) (w 0xdac26b85010a2a 0x12c05240e18032 0xada070c0e1088e 0x13ec27180a50096)))))) (q (q (q (q (q (w 0x4d40e6867881eb 0xabc15982850626 0x92c0eb82f705fa 0x5040528b3909d2) (w 0x27241a240a58002 0x21441f38c1f03aa 0x141c0d989750076 0x195405284d70a02)) (q (w 0x1e64414875b01ea 0x103420b845301c2 0x118427d836b0152 0x64231846908d6) (w 0x167201dc00100fe 0x33a052c0d704e2 0x7c2054c5b70ca2 0x2a4143841b0072))) (q (q (w 0x504274815b02ba 0x2a600c846b0676 0x21c0218a2d036d 0x190432f80510346) (w 0xdb422a812f0cb6 0x127c26484c70146 0x20a42348a5b02a6 0x4235883f074a)) (q (w 0x33d40d187d28087 0xfd434a86dd0d3a 0x11445ea885307d6 0x2a441f83a50086) (w 0x8243cc88371052 0x64231846908d6 0x10e000803b00fe 0x261c161801d0561)))) (q (q (q (w 0xfc41558051009e 0xfac26380d9093a 0x118442883e107ce 0x64228845308d2) (w 0xfcc06c883a803b 0x9742978048810f 0xd439080a98b7e 0x123c04384d303d2)) (q (w 0x742c440cf874a 0x33c42880d91042 0x642288461031e 0x33e3198088803b) (w 0x1324263825d0bde 0x35e2308a5b0942 0x2ce250825d0165 0x2cc26980a90069))) (q (q (w 0x35c04381e90e42 0x10c00c8461003a 0x33c37d401d80fe 0x11b4230801d010f) (w 0x1fc021803b0032 0x2a603c8088803b 0xec021801d010e 0x64230846d00fe)) (q (w 0xb9426b8932803b 0xdac04486330bb2 0xee00c80a9101a 0x22413485c303e5) (w 0x9ec081404389c6 0x18141468295050e 0x22440782690b66 0xec40783a50086))))) (q (q (q (q (w 0xfc409681468077 0x11542298bd5093e 0x31b40d282b101d2 0xa1a021c3a51826) (w 0xab42fa824b0b6e 0x1b5c4ea81a50a2a 0xd1203fc0910e3a 0x2f541f380970132)) (q (w 0x11543244087874a 0x1fc367808706c6 0x10e40788150086 0x2f402b82f503cd) (w 0x115422882af093e 0x10b203fc00106da 0x149c217827d0aee 0x187467a86b1013a))) (q (q (w 0x21c1da807d0d9e 0x7fc03f8bd507ce 0x82429e898b03ae 0x203c1d288151012) (w 0x2fcc293407f8002 0x2661128cf50456 0xcfa059c1d70a76 0x15e456586390516)) (q (w 0x1a1c20181830aaa 0x16c1de867b0cea 0x21c03e86cf0166 0x20341b586b707ce) (w 0xe9403f84d70086 0x11bc4048745101e 0x10e000881508ca 0x271c34e83b30c39)))) (q (q (q (w 0x429c84d709ba 0x14c18f824c80ff 0x104025809d0e8e 0x1b41ad82310836) (w 0x5042a38549138e 0x2052029c0910312 0x149a036c80d139a 0x141c4e681a50dae)) (q (w 0x14c19d880d06d6 0x205400c880900fe 0x2032029c0911826 0x205419d85450132) (w 0xaa03fc54f0122 0xe545de89f30c4a 0x162c2a0824b13c6 0x304c0318719063e))) (q (q (w 0x169c2c5408789d2 0x2ce4114800d034a 0x1fc0a0808703ae 0x1e2c021809100a6) (w 0x221428540538032 0x894293822b147a 0x21c0eb88bf0792 0x13a402986cf102a)) (q (w 0x643c580430282 0xf4013407f8a9e 0x25d409181b301e6 0xdac38c83e701aa) (w 0x2d4314880d00c6 0x2ce43a381d70442 0x254049816b02ca 0x9e404874500fa))))))) (q (q (q (q (q (q (w 0x1fc2a481d7010d 0x11840a084e9004e 0x2054232846f1826 0x9e00c878b0086) (w 0x57c44289090055 0x163c07e822b0036 0xc7c29385150332 0x1c644e68501030a)) (q (w 0x75c0f684e900c6 0x6e609881508c2 0xd5403685350a4d 0x140201ecc5b0762) (w 0x874255852710ee 0xf42a5801b00fa 0x6e406836b0d9e 0x184430987650add))) (q (q (w 0x4280851f0bd6 0x149c11f8bf2807b 0x153c01e802b0ace 0x1954406836b0036) (w 0x1b3c01384d70676 0x11bc232804300a6 0x118401d88151142 0x743c588090e8a)) (q (w 0x1d94338401b8032 0xf9c24b849f00a2 0x1054237846512ea 0x249c34640278002) (w 0x25d424083e7093e 0x53c52f402b8002 0x21a419f862d0f4a 0x6ac4e483a700fa)))) (q (q (q (w 0xf9419b81a50552 0xe0c280850507c2 0x3c44048745070e 0x20341b5845f01e6) (w 0x1e9201ec001082a 0x4b4407824b1602 0x22ec52d84ad0ac2 0xf401584310866)) (q (w 0x3bc07880f3004e 0x44406836b08be 0x1d14404801b082a 0x6e00c801d0f16) (w 0x3bc1648b8d0561 0x7600c878b0dea 0xc3c34984e1102d 0x69c030854f067e))) (q (q (w 0x8d415885830afe 0xb9428a852b1022 0x3bc233801d0022 0x1d1440486f50592) (w 0x6400f84610f16 0x400d80171826 0x9e11a88b6803b 0xaac2958a87046d)) (q (w 0x1ba46098515004e 0x74172801908da 0x6c00f80171826 0xa745f3401b88c2) (w 0x13643cf87d9003b 0x1f5c2f8859f04aa 0x1e1420a80110772 0x18cc66040278032))))) (q (q (q (q (w 0x33c404f403d8fbe 0x643e8846b0fbe 0x18142db80268087 0x11ac3ef803d0086) (w 0x6c04f87d1002e 0x134a00dc01908c2 0x14041fa84d903be 0x13c28a869f0d9a)) (q (w 0xdac3fb87f90c0e 0x1f3c00887fd0032 0xb8c0ec40278002 0x18cc0ec4027804e) (w 0x118c40286f3004e 0x1fdc235846908da 0x6e23080190036 0x6340c9898f0e95))) (q (q (w 0x11842118088804f 0x8dc3f5403d9826 0xcfc11588f28087 0xbec17c81d7054e) (w 0x3324249805a809f 0x1c7c316813500ae 0x25cc25480a31072 0x296c25088190e96)) (q (w 0xe9453288d7082a 0x20c43fe8ab706ca 0x54a028c0010fd6 0x105405b805108aa) (w 0x1fac40683a511ae 0x2fc2028c8310ffa 0x131c07f81851682 0x14424c81110086)))) (q (q (q (w 0x4b440684a90e3e 0x1fac20a8a5b11ae 0x20c43eb87fd074a 0xc7c67b8b5a80a3) (w 0x5c38f8655030a 0x125c37d812d0952 0x1e44028877511ae 0x14e3fe87eb082a)) (q (w 0x3c42348463041d 0xf7c22f845901e6 0x105403e879100a6 0x312029c7fd0fd6) (w 0x3dc3d5405782a2 0x5c2a3801d0a9e 0x1dd44b986fb073e 0x1ff425387eb082a))) (q (q (w 0x1e441dc80571072 0x431b4061901a 0x1fe000869480db 0x19ea043c0011149) (w 0x431640958002 0x27e000877c8133 0xba059c0010759 0x4051402f8002)) (q (w 0x28e0a280d28003 0x2d62fb81c3055d 0x28a054c0110151 0x26404340a3800e) (w 0xb7c0688b32816f 0x1d8405ec423079e 0x33e0de8866818b 0x152423089190449)))))) (q (q (q (q (q (w 0x7bc3f0876300ce 0x33c1dc8839100e 0x1d463c80c50102 0xb7c3b040678fea) (w 0x85c4d2406780ce 0x23843b082dd0e0a 0x3163da8449027a 0xcc161862b0bc9)) (q (w 0x1ed426784e304da 0x283c06288168067 0x9b4267803310f6 0x60440b40338f6a) (w 0xb04131809c818b 0x291a04ec1bb0c1a 0xcec25f40cf8752 0x34e04886c881a3))) (q (q (w 0x3e40a3800f0199 0x3361b583e6801f 0x35619780490ad9 0xf9206bcbcb057d) (w 0xae206cc7590d56 0x1b7a070c299051a 0x60440640c5818a 0x28c00b40f18daa)) (q (w 0x5a051c13d133a 0x28c35a8be30122 0x5a051c13d14ee 0x2ef42e640f5828e) (w 0x37401485c701ef 0x26a44188011197e 0x3fc35a80730036 0x1f6407a80e901f2)))) (q (q (q (w 0x4ec09c86b48053 0x10ec21340298052 0x20c43b1854101f3 0x2cdc3ff81bf09c6) (w 0x1f6400b809d0036 0x2407e808d0082 0x1e0518029000e 0x1c82004c16f01f1)) (q (w 0x1aa43508179000e 0x1352003c1f902de 0x33a430240298982 0x23600c805905be) (w 0x1bd411d80551825 0x1414010837e80ab 0x1bbc021897506d6 0x1b8c37b81330022))) (q (q (w 0x22ec37a846908c6 0x352c185409d8de2 0xbbc03b88ef0c46 0x22ec0968497013a) (w 0x145430286f50476 0x118460980550c02 0x1de37886f3082a 0x1da04ec8e51979)) (q (w 0x1bd411d809d0942 0x173a03bc4611826 0x8ec04e8077196e 0x304c02a86050dea) (w 0x271202ac01b08c2 0x15345f4806f05be 0x1bbc1dc8a5b05b6 0x1423982ef0062))))) (q (q (q (q (w 0x25cc1cf8c1308c2 0x1bcc37a84a7082a 0xdfa018c6f100aa 0x4437780430802) (w 0x11a423186e30dee 0xc437486f10dea 0x105402a86f512e6 0x6c01e86f30de2)) (q (w 0x304c046873e8063 0xf6018846d08c2 0x125c09a8765016d 0x3ac076897511ae) (w 0x44021836b06fe 0x11c440487450fa2 0x1fdc20a803108ce 0x334a02ac03d0fca))) (q (q (w 0xf46098461040a 0x3340428b1080df 0xd044ba801f029e 0x3ac07689c1068a) (w 0xdac1bf82db021e 0x1f440088043026e 0x119c23888090e8a 0x1f943fb84150062)) (q (w 0x205c01e80550f4a 0x10a02ac03d00de 0x1f943e8836b0022 0x10e3fb841508be) (w 0xc402a878b01de 0x10a02ac03d0fca 0x7e4018846d021a 0x108c669403180aa)))) (q (q (q (w 0xf4609803108c2 0x80408c40318036 0xb642bd83450682 0x1d8c1b2880d106e) (w 0x4c0ed403d956e 0x10e3b1880c8027 0x440bf80558fa2 0x1fd2037c0310486)) (q (w 0x26ec26882d908fe 0x1de3f987e50fc6 0xf2042ca8107d9 0x4c3e8403d804e) (w 0xc403b8011007a 0x49c12d88068027 0x226c3fb88050b72 0x4e01880770026))) (q (q (w 0x1e143c487630f21 0x1be03781f8807b 0x2b417540138026 0x1c9c2eb8c8880ef) (w 0x134442684a10952 0xb64046c8051376 0xc4009808d0236 0x74c01483c2813b)) (q (w 0xa2c1dd843707de 0x17e42fb822b0402 0xd042bd84d109aa 0x2740ed82d9068a) (w 0xa60098031011a 0x283c09880770891 0x32c136887b0676 0x204419d885680ef)))))))) (q (q (q (q (q (q (q (w 0x205c5468bd10b9e 0x14542db822b062e 0x17e42fb83450682 0xd02046c8150f4a) (w 0xcc507844919de 0xcec098807710f6 0x234176826d0196 0x205416c80130062)) (q (w 0x3b401740338052 0x103c21b845b0936 0xbe14583170b92 0x2f140b48af503e9) (w 0x32c2d785c509be 0x674359802f0f4a 0x804187828b0c72 0xd141a081d30456))) (q (q (w 0x1fdc01985f90bee 0x20243a280130062 0xa440a82d90fca 0x136c1ab841a805f) (w 0x98c04440338676 0x1de40689951166 0x143400f84d70d05 0xed44c3409d9186)) (q (w 0xe1415b84d7019e 0xd8c22c8bd5081a 0x203c6658a65013a 0x14542db80770066) (w 0x20243a285f90bee 0xc43d287d1102a 0x205416c824303f2 0xce009802f02fe)))) (q (q (q (w 0x5c401982530d7d 0xcec02b402f805e 0x1de07180b48067 0x20543c582cf01de) (w 0x6400980310052 0xc403b4029805e 0x28e0bf8028813b 0x6407780130139)) (q (w 0x1a5c0518815059e 0x1bea009c02f0052 0x1bc401887630022 0x4c014c6f30dde) (w 0x1b842eb8088805f 0x1bcc26884a10952 0x1bd4017809d8062 0x1bca017c013000a))) (q (q (w 0xbc38280311376 0x1400986f50026 0xbe05e80138026 0x9a42b182631449) (w 0x1c52032c0650102 0x1f9412984d10952 0x8a040c0590fc6 0x31e4036801f0106)) (q (w 0xfbc281807f012a 0x135449f88e107d6 0x10ac322817d09a2 0xe640e885310912) (w 0xa3c14885330c0a 0xaf40d285150096 0x3ac07680d70662 0x9f424c802701d2))))) (q (q (q (q (w 0x4c16f8c5909e2 0xaf2011c0310102 0x3a43f084a10c76 0x1f4454089bb09a2) (w 0xb7c04080230f9e 0x8e01880110026 0x6401e80ef0109 0x8e00880310046)) (q (w 0x26ec0a6807b18c9 0x1d8c40680511a8a 0x1cfc01881d9156e 0x136408f87d88097) (w 0x264358804d0506 0x128c252800100fe 0x26ec07580ed06d2 0x10545408ab709a2))) (q (q (w 0x1ce43e787d10fae 0xc4278873f0096 0x441dc80130bd2 0x19400c40018046) (w 0x26dc46440238026 0x14bc623800a8097 0x12c27285850732 0x2e00982690062)) (q (w 0x1e2c025c2c901c9 0x4c00080310016 0x7c077813e8017 0x26ec416805d0f36) (w 0x4c0188d4509aa 0x116c22b82ae803f 0x1363c580ef0592 0x13ec0c7800b003d)))) (q (q (q (w 0x9a40178079009a 0xc400080230026 0x1e14025866a8017 0xc402684d10016) (w 0x401782690046 0x8ac4c2400b8026 0x13544fc880107d2 0x1f3c3fb87891a8a)) (q (w 0x4c018802f0016 0x2e00080890002 0xfbc2108689010d 0x134426a8765095e) (w 0x2f4044401f86d6 0xbe00080130047 0x2b641348a9d0089 0x1b0435e86aa808b))) (q (q (w 0x12842eb8ac5008a 0x9a401884d109aa 0x3bc4d440458026 0x6441c879b0fc2) (w 0x1fe400f87fc8097 0x11402589bb0f9e 0x2c01780190062 0x1343fb400b8002)) (q (w 0x6401882690016 0x22401780130002 0x19400940018002 0x39416183988017) (w 0x1e402680350bae 0x90c009803104d2 0x44005869702e2 0x435f800103f2)))))) (q (q (q (q (q (w 0x7e03780008017 0x400f80bd0d7d 0x5fc09540138026 0xc40098697035e) (w 0x6005800103f2 0x274382400b8052 0x1bd401886f31376 0x60058001000a)) (q (w 0x1ca2002c56b1245 0xb8423c400b8092 0xd640928cc08027 0x33c406080470c0a) (w 0x26ec3da401f8002 0x2bf2014c7a309d2 0x1ac4ce816d030a 0x16400080170126))) (q (q (w 0xbc11580a6805f 0x3ec06b81951a2a 0xee402b80ff02ba 0x400b81010022) (w 0x27cc3b18806805f 0x1cac11e403180c2 0xa412a80310fbe 0x16400d803d00ae)) (q (w 0x5c32a8b3903ae 0x441dc802f0002 0xd602a87f68053 0x164008801b0052) (w 0x315c3fe4029805e 0x7bc1e4402f9376 0x1fda00fc01f0e76 0x118400f802f0086)))) (q (q (q (w 0x69419889f10a2a 0xafc0ae80750526 0x40407f8067057a 0x164000801705c2) (w 0xc200fc3b900ae 0x1843b187a304aa 0xee402b827700b2 0x75c01a8059007a)) (q (w 0x7c00d86551672 0x400b80110772 0x30a00fc02900b2 0x5c00e802981fe) (w 0xee400f802f8002 0x2674124401f8022 0x407f8d1500d6 0xc40cb8b388063))) (q (q (w 0x404000815d01f6 0x400b80110772 0x128448f866a8063 0xd46a284d10be2) (w 0x9540eb82f7061e 0x1b4401e814d1672 0x5c018801b0caa 0x4400f83b90002)) (q (w 0x441dc802f00b2 0x179c1258620803f 0x1642358525107e 0x22642f340318002) (w 0x1d8c250866b1982 0x27c201ac00109a2 0xd423080310006 0xe00080ff00b2))))) (q (q (q (q (w 0xa941b584d90c5d 0x16400187cf0ffe 0x7c028800101fe 0x3fc06b40038022) (w 0x30240d2800119a6 0x1f44407880d06d6 0x16400f80110006 0xc01480008007)) (q (w 0xa63b18bee8007 0xc6191826b0cd5 0x1354268863f0052 0xd602f81f68053) (w 0x24467a8241015e 0x13541f480290312 0x5c028801b007a 0x6400f80110002))) (q (q (w 0x10d43fb40438006 0x10c3d2878b066e 0xc00c801f0022 0x23c5f181968087) (w 0x6240488cf50482 0xf426a802907d2 0x7c00d829d00a2 0xc00080170032)) (q (w 0x1fda014c0110086 0x1f44021c01b0ec6 0x203400180458032 0x1c4a014c0110052) (w 0x5242688d450062 0xa400d803d029a 0xc00c801f0022 0x20340218018803f)))) (q (q (q (w 0x1f44001801f0022 0x1ac5014003803e 0xb7407d82f102da 0x441dc810102ba) (w 0x5c07f800302de 0x441dc802f0002 0x7e120840a8033 0x7c12586210d3d)) (q (w 0x5c60481a50582 0x14400080ff03f2 0x7e00180070022 0x2fc18f81950dad) (w 0x60427f869b01a6 0xc0fc801f06d6 0x404008805101fe 0x5b200fc001002e))) (q (q (w 0x302403e81a516aa 0x1cea014c36b01b2 0x1a6c05f8091063e 0x40400f802909fe) (w 0x1c0fc816f002e 0x14400080ff0006 0x3fc06180190022 0xe1c015401f8002)) (q (w 0x8405c84310bd6 0x188460485010b3e 0x10541bf876314b6 0x4243e887f706d6) (w 0x1d1400181f90002 0xcdc407880d1012 0x6600f80110032 0x7e34d87630d3d))))))) (q (q (q (q (q (q (w 0x2ac3cf87630f45 0x7e40b78061003e 0x7400d80030d2e 0x400b80110772) (w 0x22c0d840218032 0x1eac3fe8053139e 0x4b407a40298fae 0x1e7c074802b85a6)) (q (w 0x1a5c0fc87630b56 0x6400d80110006 0xbe00080170122 0xbc5c9802b0f45) (w 0x534014801f0122 0x7459c81d70042 0x400b801b0caa 0x1a5c0fc80110772))) (q (q (w 0x313a00ec0030032 0x75c0d2853f11d6 0x24467a82410dae 0x27c28c80948043) (w 0x140420c84110746 0x265424c89b507e6 0xa626c802706d6 0x2a0409e80e9028d)) (q (w 0xa427f87cf005e 0x13c400f8021029a 0x400b801b00a2 0x1c00c81f90022) (w 0x112001c003003a 0x44001880d0032 0xb7413182ba8007 0x460018001037a)))) (q (q (q (w 0x417182691a35 0x17b40e340198006 0xc2eb832f04e2 0xc0088088803b) (w 0x2bc01f8034803f 0x6240488ca10482 0x134431f83e90942 0x16400080170a52)) (q (w 0xa600180328043 0x5c00f801b0041 0x7c00d892b0002 0x7c38d8001002e) (w 0x18c2015c001002e 0x150c2a784d701be 0xa400383a500b6 0xb2c0a5402f8006))) (q (q (w 0xbec096872501ea 0x1d0401783250002 0xbc34587f6805f 0x328436b81d7034a) (w 0x1a5c0ba870b0122 0x5c00f802b09fe 0xae00180890002 0x24fc048831f04b1)) (q (w 0xfa42eb866b07ea 0xc26884d50942 0x6c017c001030a 0xac00b801f0063) (w 0x3d401640338002 0x3a4205839118e2 0x23448580770456 0x61402c80170006))))) (q (q (q (q (w 0x1e2c45088150002 0x5c00f801b0066 0x172a016c02b0002 0xe408380d1001e) (w 0x116c1b180e907f2 0x56c014840d08b2 0x7c0018001014a 0x18d434f400f80b2)) (q (w 0x1c742a784d70d36 0x35419786310b9e 0x5c00182710bae 0x4d436240298002) (w 0x2994019c3f5130e 0x544a28d6b0efe 0x63c1d28a5b17fe 0x1a7c06288cf05ae))) (q (q (w 0x173a01ac0070d36 0x140c034850909ce 0x90436b81f71756 0xa401a80911942) (w 0x164001800f000e 0x61400b801f0036 0xb4015800101ba 0x18c450685ce8053)) (q (w 0xb600185d7065e 0xb440b8d1d1755 0x16dc007880f1996 0x5c2fc85f70a2a) (w 0x1e9400080dd030a 0x6c01488a1102a 0xac0008017003e 0x1c8a007c0030112)))) (q (q (q (w 0xdf40a48617006e 0x9c42e786248053 0xde2015c00301be 0xac038857306aa) (w 0x44001833b02b6 0xac1d28a0c805b 0x13fc00387411246 0x1d4401484a111c2)) (q (w 0x2ca003c0590036 0x3cc29181dd03ca 0x17e418a806305f2 0x20442d0880f00ee) (w 0x1fdc3d28719102a 0xc00388091142 0x1e00d805906fa 0xdf430b80370225))) (q (q (w 0x2d540df819e806f 0x24418f80f5017e 0x17340aa40398002 0x116c5ad840d00e6) (w 0xe407480fd02ce 0x1640018091063e 0xe600080dd030a 0x204201ac035006d)) (q (w 0xe4401a88a101b6 0x61400e80390492 0x4400d802d000e 0x3c02c8001002e) (w 0x3e0018088800f 0x3fc2094007800e 0x24aa00ec0030002 0x7400d80218042)))))) (q (q (q (q (q (w 0x2440e486d6805b 0x5c0b7817512de 0xb401ac01d0002 0xcbc5fe402d800e) (w 0x74018403984e2 0x3cc01981048063 0x25143bf8995004e 0xb5c34d81fb002a)) (q (w 0x35ac078869f018a 0x1e9c21280b0802b 0x66412c854501fa 0x3284120831f067a) (w 0x40c280030122 0x5600a88ce804f 0x400b80310d2e 0x7400d800700b2))) (q (q (w 0x37401c80270063 0x1c32a8003005a 0xb600e8001002e 0x1b3c066809707c1) (w 0x3744ca802717be 0xdac01a851d01e6 0x205404685f900ee 0x22843e887f7101a)) (q (w 0xb43a288090f16 0x16400080170caa 0x7400d8003000e 0xd4010871a804f) (w 0x86003801d0036 0x22843d28885102d 0x8ac12080210062 0x9c271802b09de)))) (q (q (q (w 0x1c0008017003a 0x25743934021801e 0x21d408581790aca 0x2042013c7510052) (w 0x1f44406881514de 0x9c1264029804e 0x16401484d70056 0x7400d8021000e)) (q (w 0x3f407080ba804f 0x24418f80a1084e 0x71c2a2885d0492 0xac31184bd0976) (w 0xc13885d7065e 0x406e8185003a 0x2407081208053 0xc00080fd0082))) (q (q (w 0x140c07b80688013 0xc7c00480a116b6 0x16401b80150122 0xa41be80dd030a) (w 0x400b8003004e 0x7400d8021000e 0x2044450890c8013 0x6c004880d102a)) (q (w 0x2240108007003a 0x134430740078006 0x9ec676812911c2 0x267421381170b9a) (w 0x2cdc5aa81d7001a 0x9240c480910452 0x180c08e85090816 0x1e400c801b0906))))) (q (q (q (q (w 0x44319826905c6 0x1c00080170006 0x6c47087508013 0xc0048088801b) (w 0x5601a84d08013 0x2c00289ff0942 0x121402384e509c6 0x18cc171802b0036)) (q (w 0x1c0048001017a 0x1600180890006 0x6c00288e10029 0xb8c30189ff017a) (w 0x4319848504d2 0x160048003000e 0x560788a510d35 0xba00ec2410229))) (q (q (w 0x135c00d8059002a 0x15a400e80050a2a 0x27fc023811d09c6 0x121413482e30c06) (w 0x2f431984830012 0x400b8003000e 0x2bb2002c0030112 0x133445984e30afa)) (q (w 0xbe440b824b06f6 0x1c642d083150636 0x1643d287f70006 0x560038009000a) (w 0x35200ec0030045 0x7401d8089090a 0x1a00ec0030002 0x332010c0030046)))) (q (q (q (w 0x4b424a816d00fa 0x26a44ca80e9009e 0xc5c010801b0f16 0x540c2801d102e) (w 0x1e943fb87d10002 0x240028059101a 0xc540274015800e 0x1e9400087190b42)) (q (w 0x8400d89a90f16 0x24002880d0fa2 0x2c044401d80b2 0xfc41f0400b8006) (w 0x13c0968495028e 0x740058817062e 0x26a44ca848501d2 0x8400d878b0076))) (q (q (w 0x20343d2836b002a 0x2400287d10fee 0x16400080170006 0x942cc4005800e) (w 0xc2e1832b04e2 0x1dbc5f18776800f 0x5d40488cf50482 0x14000801702de)) (q (w 0x14003892a8013 0x400b801f0036 0x32004c00f0012 0x400b8011000e) (w 0x260078009000a 0x3c001809b0b85 0x14004800b827a 0xa6c59980c68013))))))))) (q (q (q (w 0xc1c15c819b1a56 0x5a40b381610452 0x2c040f68c2f0286 0x170c13384e310f6) (w 0x3600780030002 0x400b80050012 0x1b6c2068a5a8013 0x6c45088e1101e)) (q (w 0x99c00880070676 0x400b80030b86 0x20543e887f7000a 0x39a003c00f0012) (w 0x170c00c84d70192 0x5c009880f0006 0x332c6698001000a 0x4c054803b101e))) (q (w 0x400b8003000e 0x243e887f7000a 0x1400680050016 0x1002e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h64 h79 h84 h86 h95 h96 h97 h111 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076445 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4129 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1087 18),Z2031,(R (R Z3118 u123 123) u128 128)⟩,⟨Z310,(R u18 Z1293 18),Z2249,Z3651⟩,⟨Z546,Z1479,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3937⟩,⟨(R u32 Z797 32),(R u34 Z1802 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4034⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4145,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,Z2089,(R (R Z3224 u125 125) u128 128)⟩,⟨Z392,Z1337,Z2329,Z3794⟩,⟨Z612,(R u32 Z1514 32),Z2664,Z3956⟩,⟨(R u82 Z914 82),Z1854,(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,Z1218,(R u98 Z2152 98),Z3382⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),(R (R Z2377 u109 109) u112 112),Z3900⟩,⟨Z652,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z3997 u109 109)⟩,⟨Z963,(R u34 Z1922 34),Z2972,Z4091⟩⟩,⟨⟨(R u65 Z227 65),Z1264,Z2223,Z3506⟩,⟨Z501,Z1430,Z2525,Z3918⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2776,Z4016⟩,⟨Z1038,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3013,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R (R Z2058 u103 103) u112 112),(R Z3123 u128 128)⟩,⟨(R u79 Z328 79),(R u18 Z1303 18),(R (R Z2271 u107 107) u112 112),Z3697⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),Z2624,Z3942⟩,⟨(R u79 Z808 79),(R u34 Z1814 34),Z2901,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2116 u97 97) u107 107) u109 109),(R Z3228 u125 125)⟩,⟨Z400,Z1349,Z2333,Z3816⟩,⟨Z616,Z1532,Z2673,Z3960⟩,⟨Z924,Z1868,Z2947,Z4058⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4165,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R (R Z1234 u84 84) u86 86) u96 96),(R u98 Z2160 98),Z3428⟩,⟨(R u65 Z446 65),(R u32 Z1400 32),Z2448,(R Z3906 u103 103)⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z4004⟩,⟨(R Z967 u84 84),(R u98 Z1937 98),Z2990,Z4099⟩⟩,⟨⟨(R u65 Z237 65),Z1271,Z2228,Z3560⟩,⟨Z512,(R (R Z1445 u84 84) u96 96),Z2541,Z3923⟩,⟨(R u111 (R u79 Z765 79) 111),Z1754,Z2782,(R Z4022 u103 103)⟩,⟨Z1046,Z2011,Z3071,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4137 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1141,Z2067,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z334 79),(R u82 Z1322 82),Z2283,Z3730⟩,⟨Z584,(R u32 Z1501 32),(R (R Z2645 u119 119) u123 123),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u34 Z2128 34),Z3319⟩,⟨Z404,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2342,Z3848⟩,⟨Z628,(R (R Z1547 u86 86) u96 96),Z2690,Z3984⟩,⟨Z936,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2960 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R u1 Z205 1),Z1242,Z2172,Z3473⟩,⟨(R u65 Z452 65),(R u32 Z1406 32),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3910⟩,⟨Z704,(R u34 Z1715 34),Z2755,Z4008⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),Z2995,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R Z268 u2 2),Z1280,Z2232,Z3632⟩,⟨Z528,Z1453,(R u34 (R u18 Z2561 18) 34),(R Z3929 u107 107)⟩,⟨(R u32 Z789 32),Z1769,(R Z2804 u86 86),Z4026⟩,⟨Z1069,Z2017,Z3091,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4141,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2080,Z3220⟩,⟨Z363,(R u82 Z1329 82),(R (R Z2298 u47 47) u173 173),Z3769⟩,⟨Z598,Z1507,Z2653,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2921,Z4048⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1197 32),(R u34 Z2137 34),Z3328⟩,⟨(R u1 Z420 1),Z1381,Z2354,Z3868⟩,⟨(R u79 Z645 79),(R u32 Z1618 32),Z2700,(R Z3993 u103 103)⟩,⟨Z941,(R u34 Z1911 34),Z2966,(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1254,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3493⟩,⟨Z489,(R u32 Z1413 32),Z2499,Z3914⟩,⟨Z720,(R u98 Z1737 98),Z2762,Z4012⟩,⟨Z1025,Z1959,Z3003,(R Z4109 u103 103)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1286,Z2240,Z3639⟩,⟨(R u79 Z539 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨(R u32 Z793 32),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2875,Z4030⟩,⟨(R u18 Z1077 18),Z2025,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4125 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1088 18),Z2037,(R (R Z3119 u123 123) u128 128)⟩,⟨Z316,(R u18 Z1297 18),Z2265,Z3661⟩,⟨(R u79 Z550 79),Z1481,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3938⟩,⟨(R Z799 u15 15),(R u34 Z1810 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4036⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1177 u95 95) u119 119),Z2100,(R (R Z3225 u125 125) u128 128)⟩,⟨Z395,Z1341,Z2330,Z3799⟩,⟨Z613,(R u32 Z1515 32),Z2665,Z3957⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z1855,(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z174,Z4162,Z174,Z174⟩,(R (R (R Z1229 u84 84) u86 86) u96 96),(R u98 Z2154 98),Z3422⟩,⟨(R u65 Z437 65),Z1394,(R (R Z2378 u109 109) u112 112),Z3901⟩,⟨(R u79 Z656 79),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z3998 u109 109)⟩,⟨(R Z964 u84 84),(R Z1929 u166 166),Z2977,Z4093⟩⟩,⟨⟨(R u65 Z231 65),Z1265,Z2224,Z3517⟩,⟨Z504,Z1436,(R Z2537 u97 97),Z3920⟩,⟨(R u111 (R u79 Z757 79) 111),Z1746,Z2778,Z4017⟩,⟨Z1039,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3015,(R (R Z4114 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1130,(R (R Z2059 u103 103) u112 112),Z3177⟩,⟨Z329,(R u18 Z1306 18),(R (R Z2272 u107 107) u112 112),Z3704⟩,⟨Z571,(R (R Z1497 u95 95) u125 125),Z2630,Z3943⟩,⟨Z814,(R u98 Z1826 98),Z2904,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2117,(R Z3229 u128 128)⟩,⟨Z401,Z1355,Z2337,Z3817⟩,⟨Z617,Z1533,Z2678,Z3981⟩,⟨Z926,Z1875,Z2948,Z4059⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4166,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1235,(R u98 Z2161 98),Z3430⟩,⟨(R u65 Z447 65),(R u32 Z1401 32),Z2450,(R Z3907 u107 107)⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z4005⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z2991,Z4101⟩⟩,⟨⟨(R u65 Z238 65),Z1273,Z2229,Z3586⟩,⟨Z516,(R (R Z1446 u84 84) u96 96),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨(R u111 (R u79 Z768 79) 111),Z1763,Z2787,(R Z4023 u107 107)⟩,⟨Z1063,Z2013,Z3085,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4138 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2070,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z340 79),(R u82 Z1323 82),Z2285,Z3745⟩,⟨Z585,(R u32 Z1502 32),(R (R Z2646 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z4045⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1190 32),(R u34 Z2131 34),Z3321⟩,⟨Z405,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2343,Z3849⟩,⟨Z637,(R (R Z1548 u86 86) u96 96),(R Z2696 u84 84),Z3985⟩,⟨Z937,Z1905,(R (R Z2961 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u1 Z206 1),Z1247,Z2174,Z3488⟩,⟨Z455,(R u32 Z1407 32),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3911⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),Z2756,Z4009⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z2997,(R Z4106 u103 103)⟩⟩,⟨⟨Z275,Z1282,Z2233,Z3633⟩,⟨Z532,Z1455,(R u98 (R u82 Z2577 82) 98),(R Z3930 u109 109)⟩,⟨Z790,Z1770,(R Z2805 u86 86),Z4027⟩,⟨(R Z1070 u86 86),Z2019,(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4142,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,Z2083,Z3221⟩,⟨(R Z377 u136 136),(R u82 Z1331 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3771⟩,⟨Z599,Z1510,Z2654,Z3953⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z2922,Z4049⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,(R u32 Z1199 32),(R u98 Z2145 98),Z3357⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2374,Z3895⟩,⟨(R u79 Z646 79),(R u32 Z1620 32),Z2707,(R Z3994 u103 103)⟩,⟨Z960,(R u34 Z1916 34),Z2968,(R Z4083 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1259,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3495⟩,⟨Z491,Z1418,Z2511,Z3915⟩,⟨Z721,(R u98 Z1739 98),Z2767,Z4013⟩,⟨Z1027,Z1962,Z3004,(R Z4110 u103 103)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1287,Z2241,Z3641⟩,⟨Z541,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2594,Z3934⟩,⟨(R u32 Z794 32),Z1799,Z2878,Z4031⟩,⟨(R u18 Z1081 18),Z2026,Z3111,(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4131 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),Z2053,(R (R Z3120 u123 123) u128 128)⟩,⟨Z319,(R u18 Z1299 18),Z2269,Z3670⟩,⟨(R u79 Z555 79),Z1490,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3939⟩,⟨(R u79 Z804 79),(R u34 Z1811 34),Z2897,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2111 u97 97) u107 107) u109 109),(R (R Z3226 u125 125) u128 128)⟩,⟨Z398,Z1343,Z2331,Z3800⟩,⟨Z614,(R u32 Z1516 32),Z2670,Z3958⟩,⟨Z917,Z1866,(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z176,Z4163,Z176,Z176⟩,(R (R (R Z1230 u84 84) u86 86) u96 96),(R u98 Z2157 98),Z3424⟩,⟨(R u65 Z440 65),(R u32 Z1395 32),(R (R Z2379 u109 109) u112 112),Z3902⟩,⟨(R u79 Z658 79),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2733,(R Z3999 u112 112)⟩,⟨(R Z965 u84 84),(R u98 Z1932 98),Z2978,Z4095⟩⟩,⟨⟨(R u65 Z232 65),Z1267,Z2226,Z3524⟩,⟨(R Z509 u66 66),(R (R Z1441 u84 84) u96 96),(R Z2538 u97 97),Z3921⟩,⟨(R u111 (R u79 Z759 79) 111),Z1751,Z2779,Z4018⟩,⟨Z1043,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3016,(R (R Z4115 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4135 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1132,Z2064,Z3194⟩,⟨(R u79 Z331 79),(R u82 Z1316 82),(R (R Z2274 u107 107) u112 112),Z3725⟩,⟨Z572,(R (R Z1499 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1184 32),(R u34 Z2122 34),Z3317⟩,⟨Z402,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2339,Z3823⟩,⟨Z618,Z1536,Z2679,Z3982⟩,⟨Z934,Z1877,Z2958,Z4060⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z1236,(R u98 Z2163 98),Z3445⟩,⟨(R u65 Z449 65),Z1403,Z2453,(R Z3908 u109 109)⟩,⟨(R Z695 u142 142),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z4006⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z2992,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2230,Z3602⟩,⟨Z521,Z1447,(R u34 (R u18 Z2557 18) 34),Z3926⟩,⟨(R (R u79 Z771 79) u95 95),Z1764,Z2793,(R Z4024 u109 109)⟩,⟨Z1064,Z2014,Z3086,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4139 u112 112),Z88,Z88⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2076,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z343 79),(R u82 Z1325 82),Z2294,Z3756⟩,⟨Z593,(R u32 Z1503 32),Z2647,(R Z3950 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z2912,Z4046⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1191 32),(R u34 Z2132 34),Z3325⟩,⟨Z406,Z1370,Z2344,Z3854⟩,⟨Z638,(R (R Z1552 u86 86) u96 96),(R Z2697 u84 84),Z3986⟩,⟨Z938,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z4064⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2179,Z3489⟩,⟨Z486,(R u32 Z1411 32),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3912⟩,⟨Z718,(R u98 Z1735 98),Z2757,Z4010⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),Z2998,(R Z4107 u103 103)⟩⟩,⟨⟨Z277,Z1283,Z2235,Z3635⟩,⟨(R Z533 u15 15),Z1464,(R u98 (R u82 Z2583 82) 98),(R Z3931 u112 112)⟩,⟨(R u32 Z791 32),Z1782,Z2859,Z4028⟩,⟨(R Z1072 u86 86),Z2020,(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4143,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,Z2086,Z3222⟩,⟨(R Z378 u136 136),(R u82 Z1332 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3773⟩,⟨Z600,(R u32 Z1512 32),Z2655,Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2932,Z4051⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R u32 Z1200 32),(R u98 Z2148 98),Z3359⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2375,Z3896⟩,⟨(R u79 Z647 79),(R u32 Z1623 32),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3995 u107 107)⟩,⟨Z961,(R u34 Z1917 34),Z2969,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1260,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3496⟩,⟨Z497,Z1423,Z2512,Z3916⟩,⟨Z722,(R u98 Z1740 98),Z2768,Z4014⟩,⟨Z1032,Z1965,Z3007,(R Z4111 u103 103)⟩⟩,⟨⟨Z300,Z1288,Z2242,Z3642⟩,⟨(R u79 Z543 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2597,Z3935⟩,⟨Z795,(R u34 Z1800 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4032⟩,⟨(R u18 Z1082 18),Z2028,Z3112,(R Z4127 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4132 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2056,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z321 u15 15),(R u18 Z1302 18),(R (R Z2270 u107 107) u112 112),Z3691⟩,⟨(R Z562 u107 107),(R (R Z1495 u95 95) u125 125),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3941⟩,⟨(R u79 Z805 79),(R u34 Z1813 34),Z2898,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4148,(R Z113 u131 131),(R Z113 u131 131)⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R Z3227 u125 125) u128 128)⟩,⟨Z399,Z1344,Z2332,Z3813⟩,⟨Z615,Z1525,Z2671,Z3959⟩,⟨Z922,Z1867,Z2946,Z4057⟩⟩,⟨⟨⟨Z185,Z4164,Z185,Z185⟩,(R (R Z1232 u86 86) u96 96),(R u98 Z2158 98),Z3427⟩,⟨(R u65 Z443 65),(R u32 Z1399 32),Z2446,Z3904⟩,⟨(R Z669 u109 109),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),(R Z4000 u112 112)⟩,⟨(R Z966 u84 84),(R u98 Z1936 98),Z2989,Z4097⟩⟩,⟨⟨(R u65 Z233 65),Z1268,Z2227,Z3553⟩,⟨(R Z510 u66 66),(R (R Z1442 u84 84) u96 96),(R Z2539 u97 97),Z3922⟩,⟨(R u111 (R u79 Z763 79) 111),Z1752,Z2781,Z4020⟩,⟨Z1044,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3017,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4136 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1135,Z2065,Z3195⟩,⟨Z332,(R u82 Z1319 82),Z2281,Z3726⟩,⟨Z575,Z1500,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1187 32),(R u34 Z2125 34),Z3318⟩,⟨Z403,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2341,Z3847⟩,⟨Z624,Z1545,Z2681,Z3983⟩,⟨Z935,Z1888,(R (R Z2959 u123 123) u125 125),Z4061⟩⟩,⟨⟨(R u1 Z199 1),Z1239,Z2166,Z3449⟩,⟨(R u65 Z450 65),Z1404,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3909 u112 112)⟩,⟨Z701,(R u34 Z1714 34),Z2753,Z4007⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),Z2994,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z244,Z1277,Z2231,Z3613⟩,⟨Z522,Z1452,(R u34 (R u18 Z2560 18) 34),(R Z3928 u103 103)⟩,⟨Z777,Z1765,(R Z2802 u86 86),(R Z4025 u112 112)⟩,⟨Z1065,Z2016,Z3087,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4140 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2077,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z362,(R u82 Z1328 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3765⟩,⟨Z595,(R u32 Z1504 32),Z2652,(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z2920,Z4047⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1196 32),(R u34 Z2134 34),Z3327⟩,⟨(R u1 Z417 1),Z1375,Z2345,Z3866⟩,⟨(R Z639 u15 15),(R u32 Z1617 32),(R Z2699 u84 84),Z3989⟩,⟨Z940,(R u34 Z1910 34),Z2965,(R Z4079 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1251,Z2185,Z3491⟩,⟨Z488,(R u32 Z1412 32),Z2488,Z3913⟩,⟨Z719,(R u98 Z1736 98),Z2761,Z4011⟩,⟨Z1023,(R u98 Z1950 98),Z3001,(R Z4108 u103 103)⟩⟩,⟨⟨Z288,Z1285,Z2236,Z3637⟩,⟨(R Z534 u15 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨Z792,(R (R (R Z1793 u97 97) u103 103) u107 107),Z2871,Z4029⟩,⟨(R Z1074 u86 86),Z2021,(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,Z2088,Z3223⟩,⟨Z391,(R u82 Z1334 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3774⟩,⟨Z606,(R u32 Z1513 32),Z2656,Z3955⟩,⟨(R u82 Z903 82),Z1852,(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4160,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1202 32),(R u98 Z2151 98),Z3375⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),(R (R Z2376 u109 109) u112 112),Z3899⟩,⟨Z650,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3996 u107 107)⟩,⟨Z962,(R u34 Z1918 34),Z2971,Z4087⟩⟩,⟨⟨(R u65 Z226 65),Z1262,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3498⟩,⟨Z498,Z1424,Z2513,Z3917⟩,⟨Z723,(R u98 Z1742 98),Z2775,Z4015⟩,⟨Z1037,Z1971,Z3010,(R Z4112 u103 103)⟩⟩,⟨⟨Z307,(R u18 Z1290 18),Z2247,Z3644⟩,⟨(R u79 Z544 79),Z1478,Z2598,Z3936⟩,⟨(R u32 Z796 32),(R u34 Z1801 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4033⟩,⟨(R u18 Z1083 18),Z2029,Z3113,(R Z4128 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

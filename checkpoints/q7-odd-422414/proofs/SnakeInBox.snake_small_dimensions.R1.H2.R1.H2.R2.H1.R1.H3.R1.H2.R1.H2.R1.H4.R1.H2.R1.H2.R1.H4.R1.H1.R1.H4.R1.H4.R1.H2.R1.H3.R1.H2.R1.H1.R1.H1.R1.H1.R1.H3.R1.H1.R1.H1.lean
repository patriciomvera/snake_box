import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10469810204) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10846928731713944436742) (lf 129207314768011) (lf 133605831098546)) (node (node (lf 96217938927759) (lf 123157516910646) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 12470404363979179180050) (lf 3285391)) (node (node (lf 10671546503) (lf 136355146301546) (lf 10671546503) (lf 10671546503)) (lf 100617327796375) (lf 53332555767837) (lf 3293509)) (node (lf 17044242358287) (lf 1499295) (lf 136904835915977) (lf 3375481))) (node (node (node (lf 10134610055) (lf 10604027934) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 1062963875027697804) (lf 139104664576181)) (node (node (lf 6493974569610265067656) (lf 133053390143546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610018867) (lf 6241853525) (lf 3244315)) (node (lf 828750302635262088) (lf 101717107875993) (lf 53332555735073) (lf 3293523)) (node (lf 2214846489) (lf 1745101) (lf 130307900334283) (lf 3506559))) (node (node (node (lf 2885804043) (lf 14631067738) (lf 2885804043) (lf 2885804043)) (lf 129204361732267) (lf 113813011087502) (lf 136905641238713)) (node (node (lf 12013723795) (lf 126457662455886) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 66526426865689) (lf 3309863)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3539297)) (node (lf 88521357631633) (lf 1035941177416278150) (lf 132507057873101) (lf 128652524994576))) (node (node (node (lf 95118293049483) (lf 12483674170) (lf 95118293049483) (lf 95118293049483)) (lf 11879686315) (lf 132505178595473) (lf 139104597409980)) (node (node (lf 17044108140551) (lf 128657893703776) (lf 17044108140551) (lf 17044108140551)) (lf 16443220149) (lf 14698561738) (lf 3391803)) (node (lf 1286173) (lf 4094074909) (lf 128108608643239) (lf 3178861)) (node (lf 1368227) (lf 58829979623499) (lf 132506990543024) (lf 10201374744)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 127004935774343) (lf 1053962173263995018) (lf 66528306159669)) (node (node (lf 113811198697611) (lf 16107618358) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 14295916691) (lf 3449251)) (node (node (lf 1253401) (lf 16913399932) (lf 1253401) (lf 1253401)) (lf 3825655861) (lf 68725718491165) (lf 3342663)) (node (lf 88521357615255) (lf 4094107681) (lf 132506789159081) (lf 3187075))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 12322848423588720623686) (lf 136905641074869)) (node (node (lf 7674638256168252833928) (lf 14630469699) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 14295916693) (lf 3408159)) (node (lf 50031738724379) (lf 136901614182553) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 6509830175) (lf 56630151012359) (lf 129758144512202) (lf 86871082516496))) (node (node (node (lf 9597722763) (lf 15436374118) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 53331750412305) (lf 16712007864)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 66526426767385) (lf 3211569)) (node (lf 102814874558603) (lf 12550824107) (lf 133056612294818) (lf 3457383)) (node (lf 123705863954577) (lf 5973352521) (lf 139104396091597) (lf 138548129792016))) (node (node (node (lf 1171471) (lf 15033811040) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 132506252353737) (lf 8658067577)) (node (node (lf 10256524826167014998022) (lf 138553498501216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339772796951) (lf 120410617757850) (lf 3350935)) (node (lf 86322065875085) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 3285391)) (node (lf 434221) (lf 58829979607051) (lf 64329148555347) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 7315497035) (lf 68727597867061)) (node (node (lf 6420178585566483398790) (lf 12482797626) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849681) (lf 14698569875) (lf 3383707)) (node (lf 101715094462613) (lf 66524279136297) (lf 6510338127) (lf 3440975)) (node (lf 10671546511) (lf 1441222253261226016) (lf 1117020816129196200) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 1425571) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 12322848423038629232654) (lf 1135043461982617780)) (node (node (lf 5570224147) (lf 15704342595) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 1720518) (lf 3522847)) (node (lf 50029859659787) (lf 33539064487979) (lf 15101198496) (lf 3490139)) (node (lf 2214830097) (lf 127007486189767) (lf 129207784521898) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 1966243) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 123709085573325) (lf 14020102025498824900700)) (node (node (lf 117108525670547) (lf 126458467762266) (lf 117108525670547) (lf 117108525670547)) (lf 7852204085) (lf 51133398278171) (lf 3326259)) (node (lf 120407194820747) (lf 1548349) (lf 958565) (lf 3260777)) (node (lf 123705863905425) (lf 15638012103) (lf 1135039063399415980) (lf 10939990040))) (node (node (node (lf 43432789794827) (lf 1966254) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 8855446076609906966728) (lf 1056889)) (node (node (lf 87421443301511) (lf 16643981413) (lf 87421443301511) (lf 87421443301511)) (lf 1396146124410372118) (lf 68725987057755) (lf 3473729)) (node (lf 720662262378037388) (lf 139100905971869) (lf 1908841) (lf 3424627)) (node (lf 1482915) (lf 129206509478091) (lf 1666395641519816754) (lf 10940022812)))) (node (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 15906480331) (lf 139104933028083)) (node (node (lf 114908697059469) (lf 12483076154) (lf 114908697059469) (lf 114908697059469)) (lf 1080961229026328744) (lf 1744981) (lf 3277077)) (node (lf 720660063086346376) (lf 8120639529) (lf 6375989279) (lf 3211601)) (node (lf 18144022470673) (lf 811075) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 12483584058) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 114363102478534) (lf 13872528070710125199448)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 133602810945683) (lf 1622166) (lf 3260709)) (node (lf 85231410240267290920763402) (lf 11584825526706189451290) (lf 15101198496) (lf 3408225)) (node (lf 53328528744465) (lf 15503843527) (lf 59930564993069) (lf 119856431841296))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 132505178595529) (lf 16980541676)) (node (node (lf 954862087250813074) (lf 136354072559706) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154611) (lf 12765570287955625000986) (lf 3506487)) (node (lf 6862900449933387776138) (lf 8389107771) (lf 1612345848116297798) (lf 3441003)) (node (lf 319523) (lf 1044949476249747592) (lf 132507057856721) (lf 10201096216))) (node (node (node (lf 96216999387275) (lf 102266795671606) (lf 96216999387275) (lf 96216999387275)) (lf 11879702671) (lf 1728595) (lf 3195139)) (node (node (lf 10268893319) (lf 136354877866086) (lf 10268893319) (lf 10268893319)) (lf 12416639143) (lf 68725718605901) (lf 3178821)) (node (lf 846764701413179532) (lf 1532087) (lf 13282196222757233557544) (lf 3277173)) (node (lf 98967590600866) (lf 129206375243915) (lf 134706483585203) (lf 10469531676))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 10847144904496058220550) (lf 1053962173398221003) (lf 2007157)) (node (node (lf 113810124972175) (lf 12214640694) (lf 113810124972175) (lf 113810124972175)) (lf 3288702993) (lf 12470512450370236071954) (lf 3293443)) (node (node (lf 12282224791) (lf 138554169589866) (lf 12282224791) (lf 12282224791)) (lf 12282290327) (lf 68725987057741) (lf 3342661)) (node (lf 10551960966121102983190) (lf 1433759) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 1695823) (lf 134706483601589)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878454323) (lf 7852466261) (lf 3293467)) (node (lf 1269787) (lf 136901614297257) (lf 53332287299617) (lf 3342675)) (node (lf 53328528793625) (lf 14228750536) (lf 130307900334251) (lf 3539327))) (node (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 1712209) (lf 16712106216)) (node (node (lf 14161207443) (lf 128656685744206) (lf 14161207443) (lf 14161207443)) (lf 8929061900174174208146) (lf 66526963769417) (lf 3162411)) (node (lf 120407194837147) (lf 12685107379) (lf 133606435250403) (lf 3309923)) (node (lf 123705863954589) (lf 1646665) (lf 132507057873069) (lf 16107307024))) (node (node (node (lf 95118293082253) (lf 1425475) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 132506252353741) (lf 139104597409980)) (node (node (lf 30238650343447) (lf 16107962464) (lf 30238650343447) (lf 30238650343447)) (lf 16443154581) (lf 120410617757850) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 8389107765) (lf 128108608413863) (lf 3244397)) (node (lf 1400995) (lf 58829979639883) (lf 132506722107568) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 1679437) (lf 68727329415253)) (node (node (lf 113810124955783) (lf 133053121708086) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 133605361361107) (lf 3482023)) (node (node (lf 48932092846101) (lf 136355683172466) (lf 48932092846101) (lf 48932092846101)) (lf 3825655849) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 10805829787) (lf 1441222253529727024) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 100948774286038799349235726) (lf 1135043461982863540)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 16443416725) (lf 3440927)) (node (lf 32437673615379) (lf 833265998702641304) (lf 106390194929471083827036192) (lf 3391835)) (node (lf 18143888220177) (lf 12027628456416746422278) (lf 129758144512170) (lf 9663963152))) (node (node (node (lf 10403029131) (lf 15704342563) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 53331750395921) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852171315) (lf 12691900403601361141784) (lf 3162419)) (node (lf 120407060603019) (lf 12550758555) (lf 827491) (lf 3178857)) (node (lf 88521223381137) (lf 7047094345) (lf 139104396091565) (lf 85772107743256))) (node (node (node (lf 17043571204107) (lf 1425509) (lf 17043571204107) (lf 17043571204107)) (lf 15906250925) (lf 123709085524113) (lf 8658067553)) (node (node (lf 10256632912558071889926) (lf 15704342629) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1396146674501828646) (lf 120410617757850) (lf 3375425)) (node (lf 103914386186389) (lf 139100906021045) (lf 1044962122311188646) (lf 3482023)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 64329148424243) (lf 138548666662936)))) (node (node (node (node (lf 1543626759) (lf 11678236702) (lf 1543626759) (lf 1543626759)) (lf 8486322024707295297670) (lf 7315529805) (lf 112434528969722038816768052)) (node (node (lf 7600770206283894702214) (lf 113262180548666) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030833297) (lf 16309182611) (lf 3178765)) (node (lf 101715631349911) (lf 66524279136281) (lf 6510338079) (lf 3457359)) (node (lf 720663361889681550) (lf 581699) (lf 1117024664621220008) (lf 3506557))) (node (node (node (lf 110510650499207) (lf 12214255651) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 114912858300615) (lf 2039929)) (node (node (lf 3422773267) (lf 1966147) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 14094483606) (lf 3178789)) (node (lf 50031738740763) (lf 33539064487963) (lf 1843360) (lf 3244381)) (node (lf 53328528777233) (lf 113812943986823) (lf 1941613) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 16241279011) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 132505178595533) (lf 14020102025498824900668)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 51133398212635) (lf 3359031)) (node (lf 120409073901723) (lf 4094124085) (lf 1892455) (lf 3309929)) (node (lf 725166411895472272) (lf 13490512009) (lf 1080994218401956012) (lf 11678187544))) (node (node (node (lf 43432789794823) (lf 16241770610) (lf 43432789794823) (lf 43432789794823)) (lf 11879702699) (lf 8265082710607389065360) (lf 1056865)) (node (node (lf 100615985504407) (lf 16912449637) (lf 100615985504407) (lf 100615985504407)) (lf 12416639155) (lf 53332555816989) (lf 3506497)) (node (lf 846764701413228692) (lf 139100905906333) (lf 66527500755017) (lf 3473779)) (node (lf 1417385) (lf 113813212455051) (lf 1666395641519685682) (lf 11678220316)))) (node (node (node (node (lf 4765048839) (lf 113260301500446) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 13758980237) (lf 136905641320661)) (node (node (lf 97316510998665) (lf 126456320278586) (lf 97316510998665) (lf 97316510998665)) (lf 1080961228892078224) (lf 5973385299) (lf 3211543)) (node (lf 828750302635278484) (lf 8120639513) (lf 1843297) (lf 3260753)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 900812294115631238) (lf 13825064995) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831861259) (lf 936862535504150670) (lf 13872528070710125199416)) (node (node (lf 10403094675) (lf 119860592590926) (lf 10403094675) (lf 10403094675)) (lf 133603213631667) (lf 14094483606) (lf 3309861)) (node (lf 85232590831888008332066826) (lf 1414163272303001642) (lf 1859683) (lf 3440993)) (node (lf 6509830169) (lf 13893165191) (lf 13429720636300764741676) (lf 123154966773776))) (node (node (node (lf 7453250302387237781643) (lf 16912449571) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 114912858284177) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685090997) (lf 12765570287955624935450) (lf 3522871)) (node (lf 8043618172539944263826) (lf 33539064504349) (lf 1612345848116297766) (lf 3457387)) (node (lf 352291) (lf 1663051) (lf 132506789224625) (lf 113259898847256))) (node (node (node (lf 113809185431691) (lf 12214362166) (lf 113809185431691) (lf 113809185431691)) (lf 11745452199) (lf 63228026200147) (lf 3219847)) (node (node (lf 12282175639) (lf 138553901154406) (lf 12282175639) (lf 12282175639)) (lf 12416639127) (lf 51133398229021) (lf 3195205)) (node (lf 1302559) (lf 1532079) (lf 136905372803303) (lf 3309941)) (node (lf 1368103) (lf 129207314800843) (lf 134156727894226) (lf 113260167282716))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 981897982156300426) (lf 68727597867123)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 3288670225) (lf 14698586323) (lf 3326211)) (node (node (lf 12282159239) (lf 16242311282) (lf 12282159239) (lf 12282159239)) (lf 828762948696850582) (lf 53332555702301) (lf 3162439)) (node (lf 10551960966121102983182) (lf 102266796621982) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 13355835527) (lf 128653464518686) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 44535523139655) (lf 139104933028053)) (node (node (lf 7674638256168252850316) (lf 138550948364346) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225475784723) (lf 5973385237) (lf 3522845)) (node (lf 32437673631771) (lf 136901614297241) (lf 106390194929471084095537232) (lf 3178841)) (node (lf 2214846481) (lf 1630279) (lf 130307900137643) (lf 83572547584016))) (node (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 53331750412365) (lf 136905574121656)) (node (node (lf 12013756563) (lf 16107814990) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 53332287234073) (lf 3244331)) (node (lf 102814874558611) (lf 103916399648939) (lf 128658297348258) (lf 3342691)) (node (lf 88521357598865) (lf 5973286983) (lf 139104127639757) (lf 133050571571216))) (node (node (node (lf 112710479126669) (lf 13825851470) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 123709085556881) (lf 1056863)) (node (node (lf 30238650327059) (lf 133055940280416) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 14698561690) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 8389107757) (lf 127558852821190) (lf 3309933)) (node (lf 1466531) (lf 50033081278475) (lf 1085497268139327664) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 5436448843) (lf 68727329415221)) (node (node (lf 113811198697607) (lf 136351656640566) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 133604958691475) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 138554706460786) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655833) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 10805829783) (lf 1441222253529727008) (lf 1117024664621465768) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 138549069316126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 12322848423588720623630) (lf 1117027414004367540)) (node (node (lf 5570207763) (lf 827459) (lf 5570207763) (lf 5570207763)) (lf 63225878437907) (lf 134154714497172) (lf 3473695)) (node (lf 50029859659795) (lf 1116994424628740248) (lf 106390194929469984315408416) (lf 3440987)) (node (lf 2214830105) (lf 12027736542807803314182) (lf 1062978719843958954) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 15704809578) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 53331750363153) (lf 2072701)) (node (node (lf 10182981059645284720658) (lf 123159932829786) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094107701) (lf 1794139) (lf 3277107)) (node (lf 120409073885339) (lf 102816351084699) (lf 860261) (lf 3211625)) (node (lf 123705863938201) (lf 7047159881) (lf 132507057627309) (lf 86871619387416))) (node (node (node (lf 17043571204103) (lf 15436464230) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 132505178546321) (lf 1056893)) (node (node (lf 87421443301523) (lf 1966181) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501828630) (lf 53332555817045) (lf 3408193)) (node (lf 103914654638229) (lf 139100906021037) (lf 127558852591782) (lf 3359091)) (node (lf 1384611) (lf 99740291233316286277107722) (lf 63228563054643) (lf 86871887822876)))) (node (node (node (node (lf 2617368583) (lf 100066161770526) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 7315628109) (lf 112434676543674628493180980)) (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 133605361344659) (lf 3244303)) (node (lf 101715094462601) (lf 3825639449) (lf 6376087631) (lf 3490127)) (node (lf 1318945) (lf 614467) (lf 1925227) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 114912858300559) (lf 66528306077785)) (node (node (lf 5570256915) (lf 16241279043) (lf 5570256915) (lf 5570256915)) (lf 133602945179827) (lf 1720470) (lf 3195173)) (node (lf 50031738707987) (lf 33539064422427) (lf 15101198496) (lf 3318163)) (node (lf 6509830173) (lf 15503794375) (lf 68726792478797) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 114912858316945) (lf 14020102025498824769596)) (node (node (lf 117108525703317) (lf 16107913306) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 50033349713947) (lf 3408183)) (node (lf 120409073868947) (lf 4094124077) (lf 57731273482311) (lf 3342697)) (node (lf 1008894837821505680) (lf 15638077641) (lf 1135037413930401964) (lf 100065759117336))) (node (node (node (lf 9961593089371192508422) (lf 16644423800) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524510351) (lf 8855378520966094717072) (lf 3162371)) (node (node (lf 10671562903) (lf 16108011622) (lf 10671562903) (lf 10671562903)) (lf 101717107957927) (lf 68725718605909) (lf 3522881)) (node (lf 846764701413228684) (lf 851282596235411612) (lf 66527500754985) (lf 3506547)) (node (lf 1482921) (lf 129207314784459) (lf 1666395090623021106) (lf 100066027552796)))) (node (node (node (node (lf 10134560903) (lf 119857371365406) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 15906513101) (lf 136905641320629)) (node (node (lf 114909770817677) (lf 128655343566906) (lf 114909770817677) (lf 114909770817677)) (lf 1466419) (lf 6241820755) (lf 3277079)) (node (lf 828746454143238280) (lf 94300641405253634983526424) (lf 53332555800657) (lf 3162451)) (node (lf 53328528793629) (lf 1679561) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 1138699) (lf 13825761358) (lf 1138699) (lf 1138699)) (lf 10994520700901422022666) (lf 114363102478478) (lf 13872528070710125068344)) (node (node (lf 14161191059) (lf 123159127523406) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 66526963769429) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 1414163272303001626) (lf 63229100089443) (lf 3490145)) (node (lf 6509830161) (lf 127007486173319) (lf 13429788191944442740780) (lf 9664503824))) (node (node (node (lf 9887797121271134789642) (lf 16912769148) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315267629) (lf 132506252353743) (lf 16980541628)) (node (node (lf 1237015) (lf 15033213024) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 12765570287405265141786) (lf 3211577)) (node (lf 8043618172539944263818) (lf 68723570860077) (lf 1612345298024710182) (lf 3506539)) (node (lf 417827) (lf 50033081294923) (lf 132506990739664) (lf 119856968712216))) (node (node (node (lf 87420906365063) (lf 113261912113206) (lf 87420906365063) (lf 87420906365063)) (lf 11745452175) (lf 63227623530515) (lf 3227907)) (node (node (lf 10671546515) (lf 16108044394) (lf 10671546515) (lf 10671546515)) (lf 101717107859607) (lf 68725718605853) (lf 3227973)) (node (lf 18144022454295) (lf 1532063) (lf 132506789404873) (lf 3342709)) (node (lf 56628540153895) (lf 120410416439435) (lf 134156727894194) (lf 119857237147676))))) (node (node (node (node (node (lf 1335431) (lf 16107405340) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 1053955576194228362) (lf 66528306159701)) (node (node (lf 113810124955787) (lf 128655075131446) (lf 113810124955787) (lf 113810124955787)) (lf 1369121227708629008) (lf 16309199059) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 16644964472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 68725987057693) (lf 3211591)) (node (lf 10551960966121102950414) (lf 4094107697) (lf 136905372803241) (lf 3539321))) (node (node (node (lf 11208417415) (lf 16107421726) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 44535523139599) (lf 139104933028021)) (node (node (lf 7674638256168252850312) (lf 13825065027) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284424723) (lf 16443416787) (lf 3359007)) (node (lf 50029859676187) (lf 136901614280857) (lf 106390194929471084095537184) (lf 3211609)) (node (lf 53328528793617) (lf 56630151028807) (lf 129207851638955) (lf 85771570872336))) (node (node (node (lf 5033385995) (lf 15435874339) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 53331750412361) (lf 16712106168)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 3825639475) (lf 66526963769369) (lf 3309867)) (node (lf 120407060603027) (lf 103916399583387) (lf 133056343859362) (lf 3424615)) (node (lf 123705863954585) (lf 7047028807) (lf 139104127639725) (lf 136349106503696))) (node (node (node (lf 918828891648401546) (lf 14631157850) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 132505178579089) (lf 25636634718)) (node (node (lf 30238650327047) (lf 136354475212896) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796967) (lf 14698496154) (lf 3277117)) (node (lf 103914654638235) (lf 8389107741) (lf 127558852821158) (lf 3342701)) (node (lf 1859747) (lf 58829174300683) (lf 1990771) (lf 16107372568)))) (node (node (node (node (lf 89070240874630) (lf 10603487262) (lf 89070240874630) (lf 89070240874630)) (lf 6715398561535624495238) (lf 6241755211) (lf 68727597867093)) (node (node (lf 113811198828687) (lf 138550679928886) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 16309248211) (lf 3547567)) (node (node (lf 84122774184073) (lf 138555109113976) (lf 84122774184073) (lf 84122774184073)) (lf 8120639543) (lf 6510338139) (lf 3408207)) (node (lf 10671579287) (lf 1441222253529661472) (lf 1080992019110232232) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 1425443) (lf 40133852274697) (lf 40133852274697)) (lf 12416524425) (lf 12322848423588720590862) (lf 1135041812513849524)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 14161600663) (lf 3490079)) (node (lf 32437673615371) (lf 1116994424628641944) (lf 1843408) (lf 3473755)) (node (lf 53328528777241) (lf 13893181639) (lf 129758144315562) (lf 11678122000))) (node (node (node (lf 10403045515) (lf 1966115) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 12396576851988690042896) (lf 68727329366109)) (node (node (lf 86321931657363) (lf 14630559834) (lf 86321931657363) (lf 86321931657363)) (lf 3825639445) (lf 51133398278219) (lf 3309875)) (node (lf 120407194820755) (lf 846779546229620890) (lf 893029) (lf 3228009)) (node (lf 123705863938193) (lf 14027399367) (lf 1135039063399416012) (lf 10200834072))) (node (node (node (lf 43432789811215) (lf 15704899690) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 132506252353681) (lf 8658034785)) (node (node (lf 10268893331) (lf 16241279077) (lf 10268893331) (lf 10268893331)) (lf 1396146674501730326) (lf 53332555817037) (lf 3440961)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 127008761233574) (lf 3391859)) (node (lf 1417379) (lf 120410416455883) (lf 1666395641519816786) (lf 10469269532)))) (node (node (node (node (lf 4764852231) (lf 102265185058846) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 14027432139) (lf 112434676557187076642734132)) (node (node (lf 82209907429036952849072140) (lf 123157785346106) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 797232803100295312) (lf 1089990970819895442) (lf 3457297)) (node (lf 6789122479188201341064) (lf 8120639541) (lf 6376087583) (lf 3539279)) (node (lf 18144022470681) (lf 680003) (lf 59930565173323) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 113813078204559) (lf 66528305946681)) (node (node (lf 5570453523) (lf 16643981379) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 14094483606) (lf 3227941)) (node (lf 50031738707979) (lf 32439015923739) (lf 15101198496) (lf 3375457)) (node (lf 2214797329) (lf 13490512007) (lf 68726792478765) (lf 113259361976336))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 123709085573321) (lf 14020102025498287898684)) (node (node (lf 117110136348821) (lf 133055537627226) (lf 117110136348821) (lf 117110136348821)) (lf 12685058227) (lf 12765570287955625001034) (lf 3424567)) (node (lf 120409073868939) (lf 4094124061) (lf 57731273482279) (lf 3391851)) (node (lf 1008894837821472912) (lf 14027399305) (lf 1135039063399170220) (lf 102264782405656))) (node (node (node (lf 87420906365067) (lf 16912859260) (lf 87420906365067) (lf 87420906365067)) (lf 11879702695) (lf 8855446076609772716176) (lf 3187075)) (node (node (lf 100615582834823) (lf 133056342933606) (lf 100615582834823) (lf 100615582834823)) (lf 101717107957911) (lf 51133398294557) (lf 3547567)) (node (lf 846763051944411276) (lf 1135011022429913260) (lf 13282128667113555558440) (lf 3539315)) (node (lf 1482925) (lf 120410282221707) (lf 134706483716307) (lf 102265050841116)))) (node (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 14027432077) (lf 139104664576213)) (node (node (lf 114910844559497) (lf 16107651130) (lf 114910844559497) (lf 114910844559497)) (lf 32439284441139) (lf 7852433491) (lf 3375385)) (node (lf 828750302635278472) (lf 136901614297269) (lf 53332555800609) (lf 3277139)) (node (lf 18144022437905) (lf 1745097) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 1812062219) (lf 14630469667) (lf 1812062219) (lf 1812062219)) (lf 10994736873683535806474) (lf 114363102445710) (lf 13872528070709319761976)) (node (node (lf 10403111059) (lf 13825253454) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 53332287332377) (lf 3162407)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 88521357631641) (lf 15503777927) (lf 139104396091627) (lf 126453501706256))) (node (node (node (lf 86321394720907) (lf 12215238710) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 123709085573265) (lf 16980476092)) (node (node (lf 17044108140563) (lf 126458870415456) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 120410684874907) (lf 3359035)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 128108608643271) (lf 3539307)) (node (lf 811043) (lf 58829174317131) (lf 132506990739632) (lf 123155503644696))) (node (node (node (lf 113809185431687) (lf 119858981978166) (lf 113809185431687) (lf 113809185431687)) (lf 792729753094504590) (lf 63228026183699) (lf 3260675)) (node (node (lf 12282159251) (lf 133056611369066) (lf 12282159251) (lf 12282159251)) (lf 12282388631) (lf 68725987057749) (lf 3260741)) (node (lf 18144022454287) (lf 1499311) (lf 132506789404841) (lf 3252619)) (node (lf 56628540137479) (lf 129206509461643) (lf 134156727763122) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1562488c48f0961 0x156a489c3930732 0x10f248ac1d903be 0x1a9a48bc441079e) (w 0x246637586a78f32 0x1e64375491b8306 0x238c26387e6923b 0x4cc0c1491f920e)) (q (w 0x248e02880909243 0x1bd2492c4550879 0x1a3437946f58d1e 0x1e0a493c6af0722) (w 0x24ae37789298f0a 0x4cc44b492d8c76 0x24c62a18564925f 0x1e0e3c187850e75))) (q (q (w 0x24d631e89338a56 0x61c49bc6a70e6d 0x1a443cb86669273 0x24f63cc87809277) (w 0x1e5a49fc7990e6d 0x250e39b89418f32 0x251e29589458cce 0x1aea4a4c7990dbd)) (q (w 0xe6c0f587010e6a 0x25360de852a9297 0x1574345c68b0e91 0x25064a087808e93) (w 0x24f4369494f8cce 0x25461fd84e0927b 0x13824a9c2270b25 0x8421f4955891e)))) (q (q (q (w 0x115422d83a292af 0x256e34786b092b3 0x1e8a3d0c7a10ccd 0x257635886670d1e) (w 0x1ff24afc357100d 0x12e24b0c38d06ae 0x4cc0c2496381f2 0x20724b3c1a912cb)) (q (w 0x207a4b4c50f0a26 0x25a64b488cd0a2e 0x25ae0d481a50f75 0x25b60f282bf001d) (w 0xbaa365c7890d95 0xf3c25c496f861e 0x25ce22983a292e3 0x61a4bac3cf0782))) (q (q (w 0xb024bbc1a301c6 0x2524375497985aa 0xd641c6833b12f7 0x17724bec66b0352) (w 0x1dfc37e497f8b7e 0x142e285839b0e66 0x16a24c0c6190bfd 0x1c9c26549838b7e)) (q (w 0x1a443c6467b8cf6 0x261639f873c8e4f 0x1e7c4c3c76b0e25 0x262e339881e9313) (w 0x1c524c6c6730fbd 0x1a2436b47158e7e 0x1b5e49b85288d13 0x263e3c787910dd9))))) (q (q (q (q (w 0x26460a3814b001d 0x1cdc4c9c7990e51 0x265e34686e2932b 0x1aa4370c7910dc1) (w 0x265e4cb87309333 0x23a24cdc673112d 0x19cc466499d8cda 0x20e44c88894933f)) (q (w 0x2106420800e9323 0x26440a681450292 0x52642e800e828b 0x3a4c8c845001d) (w 0x1da435c48399072 0x33606681eb0d32 0x199a34cc3b90871 0xfbc273479d8f3a))) (q (q (w 0x574004815a9343 0x57622883a282b7 0xbba4d1c7990da5 0x24ac31e493d927a) (w 0x269e4d186ea934b 0x3a4d4c6890d55 0x1e443c74835906a 0x1a3634686ae9357)) (q (w 0x1abe440830f11cd 0x7ac36e878b0d69 0xacc34086cc8dbb 0x1be41cd46818d72) (w 0x217642e81f8935b 0x1a1e0f586870d79 0x191a35ec0c309c9 0x124425a49af8c32)))) (q (q (q (w 0x26ce062800e9363 0x16aa4dac6190bf9 0x1e6438649b78a86 0x26e63c8872a8e1b) (w 0x14ba4ddc6711055 0x16141d189bd88c6 0x26fe32386490c4a 0x190a4e0c3af087d)) (q (w 0x261c35649c38c32 0x17824e3c42f138b 0x19c447349c98b92 0x15fc2b649cb8ce6) (w 0x19ec37d49cd840a 0x14c048467b8736 0x204a4e7c43f0872 0x13824e8c8650a32))) (q (q (w 0xd5c40649d387fa 0x24743cb49d586b2 0x228248ec667071e 0x21da404c80906ae) (w 0x61a4ebc7f306ce 0x1b7418e4927924e 0x20c4007431d91e2 0x20f641e800e8dbb)) (q (w 0x276646f85131045 0x20a44edc53d1049 0x277e29e88e093bb 0x27864ee851311ca) (w 0x211642285131021 0x278e3ff81271199 0x12d24f2c9750bc5 0x89c2f149e78912)))))) (q (q (q (q (q (w 0xf542c849e98446 0x61a4f5c5e10bbe 0x16bc2a449ed92ba 0x13f446649ef80ae) (w 0x16ba4f8c7ff11d2 0x175a4f9c26304de 0xe8423b49f5883a 0x7d41964477873e)) (q (w 0x1e143b8432d865e 0x27de3cc876c865f 0x178c2ef841d0ba9 0x19544c7838c93f3) (w 0x27f64c7865493f7 0x1b524ffc4850745 0x1db2500c76f0f22 0x1e0c29647278e4e))) (q (q (w 0x1db611883d88a5b 0x280e08080fd001d 0x28161c6897b0679 0x1acc503c7890ce9) (w 0x18f2504c1eb0002 0x18144154a0b898e 0x1dbe3c8876e941b 0x20b2507c30f1201)) (q (w 0x19d40004a0d941a 0xa421f46758cee 0x284630285f28cef 0x1fa2509c14f1321) (w 0x217a50ac30d061e 0xe942594a17861e 0x286e22c83a29433 0x282a347c68f0dc9)))) (q (q (q (w 0x14b6263852d0626 0x1e322a3c1e70a8d 0x16c2372c33d1292 0x1952505c05500ae) (w 0xfec22046e58dca 0x17841ea8472943b 0xc3c1c84a1f8bbe 0x288e2df85aa9443)) (q (w 0x289628885131035 0x289445e8519103d 0x289e4b483fb144b 0x2812514c6030cb1) (w 0x1972502c66506ae 0x1962515c60306a2 0xaa45024a2d8b7e 0x1f3428987de940b))) (q (q (w 0x22042898814945f 0x28ce15485f49463 0x3a51ac6350bdd 0x3bc2594845908a) (w 0x17bc2d98a28946f 0x21a428988129473 0x28f6301865c9477 0x1d6a0aac15509c9)) (q (w 0xb8432c475b8ed6 0xaa419e4a3f8cbe 0x1d5e3c887569483 0x1d62521c459087d) (w 0x17bc2cc87710f0a 0x2916347833a8ee3 0x1772523c57d0bb9 0x1e2438e4a498b66))))) (q (q (q (q (w 0x232a525c6f90e3b 0x11742974a4d8c0a 0x22c04786dc949f 0x29461fd84ea8117) (w 0x12e2529c6250cb9 0x123c2754a55875e 0x1d1e3c2874694af 0x10f23c2c3b90881)) (q (w 0x3fc25a4a59809e 0x24f649e863a94b7 0x2976013802b0965 0x12d252fc3af0871) (w 0xf542974a61817e 0x29960fb829a94c7 0x17742f0822d0b21 0x29a61dd84ba94cf))) (q (q (w 0x12e420b83cf0745 0xb7c3174a6b8a5e 0x12c2536c6430c92 0x28e42cc4a6f8866) (w 0x29c60c685329473 0x15c4539c6030c85 0x29de2b8864894eb 0xb541954a79860e)) (q (w 0x191c118858e94f7 0x1d6c2ce4a7d8c86 0x2a06107856694ff 0x3a0aec45702b9) (w 0x1e3432b47d18fa2 0x281c37c46918d22 0x282237cc39b0002 0x3a14fc29f054e)))) (q (q (q (w 0x11a41d141ed83da 0x2a0e14085e4940f 0x1f4a542c3510cbd 0x12d2543c85f061a) (w 0xfd42734a89891e 0x2a3624584e49517 0x191a547c3fb0871 0x7aa118c6430462)) (q (w 0xaec30046818d02 0x2a463c886a88577 0x69419e89990309 0x250431e4a9386b2) (w 0x2a5630289418cce 0x1e6a54bc9450a4d 0x199c26b8a999372 0x143c33584f11537))) (q (q (w 0xf741f286f8953b 0xf541e7856c87cb 0x2a861378658953f 0x13942708057080d) (w 0xbb44d48186880f 0x19b41b3838c9547 0x19c44d2838c954b 0x14cc0e78474934b)) (q (w 0x2a9e1d0839f0a5e 0x2aa62cf83370be9 0x1ca626b86910e51 0x178a555c4af0959) (w 0x2a443954aad8af6 0x4cc26d89210e57 0xa042b885e29523 0x2abe18d83910c7e))))))) (q (q (q (q (q (q (w 0x136a503c463140d 0x14aa558c3e3024e 0x4940c14937926e 0xe8c24284049567) (w 0x2ade27884da956b 0x16a252cc05714b1 0x2aee1f88ab98b8a 0x186c0fc85c30b25)) (q (w 0x16fc43b4abd8c46 0x2b062e181f8957f 0x191c1188a7d05aa 0x19a455f88709587) (w 0x24de49b8182957f 0x81c562c57f0acd 0x2b26223852a958f 0x1fca565c1a30fa5))) (q (q (w 0x194c27e835102ee 0x25744904acd8ca2 0x2b463cd8666959f 0x2b4e4098acf10c1) (w 0x21dc56ac36f0fe5 0x2a5a56bc4f109e6 0x1e443cd4ad989e2 0x19443cdc6670f1e)) (q (w 0x187c43b84f115b7 0x1c0c1cd4add8c06 0x2b7e08d87d28e07 0x7e42eb82091589) (w 0x15940158566958b 0x187c56281f3157a 0xe842a185fb0c46 0x145c0d18ad2958b)))) (q (q (q (w 0x293c4384ad39026 0x2b4c571c86915c3 0x25740c14ad386f2 0x40c56987d295cb) (w 0x2b4e25a80dd01f6 0x29f2573c0fb0fa5 0x191a560c2311582 0xadc5604ae992f2)) (q (w 0x17fc25a80c115d2 0x143c56e42b78c36 0x110c2974ac18b66 0x2b065608ae295bb) (w 0xbb4293893f0da5 0x2b8e07181a3127f 0x6ec1c6898f0cad 0x6a449f498f86b2))) (q (q (w 0x21dc278885f142e 0x204c28788710b7e 0x263c430493f853a 0x16fc43b84f106fa) (w 0x3d43e9831310e2 0x37442f85b3127e 0x110c294493f896a 0x1e6421e8737131f)) (q (w 0xbb455186d300d2 0x13c442f8a170352 0x204c43885bf10ee 0x24fc26387d301ea) (w 0xa7428784b501ba 0xadc43a8ac10bfe 0x1b4e4338ad31062 0x2a8a49fc79f0ccd))))) (q (q (q (q (w 0x10f40ca8069142e 0x145c438845d0a6e 0x2bae06e885f1026 0x21c21e845d10e1) (w 0x12d4060800f15d6 0x17fc14e86d310d2 0x2b4c15b88751582 0x190a15bc8671062)) (q (w 0xd6443046d38bb2 0x1e5c1ac86909583 0x204c1be866710c2 0x1e5e124896c8d23) (w 0x1e8a569c4430851 0x199c1a08aeb8d1e 0x2bbe1e084b095db 0x3a15bc4e1056e))) (q (q (w 0x12d41e080c107fe 0x20c43008af18962 0x2a9215bc2b70b42 0x1bdc36d4af38dea) (w 0x199c17687a30db7 0x12c401484b495eb 0x2be6221843895ef 0x2bee21e80250871)) (q (w 0x110215bcaf7056d 0x29a41dd8afd8042 0x204c1be8ac095ff 0x2c0e1af833c9603) (w 0x175c0fc8ac70581 0x2b1e2a182670f2e 0x83a582c2f110bd 0x150c55e85670602)))) (q (q (q (w 0xbfc0fd8b04957b 0x7cc2eb857f0ace 0x1e3c3c886d5157a 0x16c40268057159a) (w 0x374060800f158e 0x2b141d085b3096a 0x12ac31186031062 0x187c43b8601053a)) (q (w 0x219c15b85430bf6 0x138402b89b28f1f 0x2b14300878f151a 0xade41882b70a86) (w 0x17ec2ff85431585 0xadc55f88750c36 0x2bdc57742b79062 0x1ebc04188128f1f))) (q (q (w 0x26ce19186488f23 0xe8c55ec5c110e1 0x1e5c12542b7856e 0x10742974abf80a2) (w 0x1562562c3a31587 0x121c1d14ac78e8e 0xadc43885c1159b 0x2bbe0d38812856f)) (q (w 0x1cd43bd4b058f5e 0x2c1e1cd86150e02 0x160c2b382250c91 0x2c2e17985fc9613) (w 0x2c362c182070acd 0x2c3e30e82b50bf9 0x15ba37ec6fd0735 0x190a4a9c56512a6)))))) (q (q (q (q (q (w 0x4cc5804b118af6 0x2c5630c86589627 0x204a58bc9ed1025 0x280c0778acb9596) (w 0x1eba58cc831001e 0x5742974b1b837a 0x21840998340963b 0x2c8601880a2963f)) (q (w 0x136a591c6030ca9 0x1c041cd4b258266 0x204c50184b48e03 0x145c3334a039062) (w 0x180416c8630964f 0x253c31f4b298bf6 0x2cae3c18638929f 0x7e455f861d0bfd))) (q (q (w 0x17742f0858704c2 0x114c2d7843d15f6 0x86c2bc4abf87e2 0x1e3a596c5590aba) (w 0xadc1d18871157e 0x6f43c84abf9062 0x3bc3e947918352 0x299a597c4c7096a)) (q (w 0x21c41d182b708a6 0x218255fc78f157e 0x2cc6099812715aa 0x2ba2525ca4b0735) (w 0x3c2d7824905fe 0x12d457b80c115e2 0x1cfc3984ae99062 0x17fc15b8ae89667)))) (q (q (q (w 0x204a574cabf0c36 0x199a59ac86106fa 0x15c42ac4aeb95d6 0x1fcc0338176966f) (w 0x48c09382430492 0x24840c1835110c2 0x1bdc3c986b10caa 0x14a439e87410e7e)) (q (w 0x1ac63d784f1034e 0x217c3e981bd0a59 0x1ac4409838101ea 0x10cc23085af0f5e) (w 0x3744388a670886 0x13c443a84b50962 0x180c57483a1056e 0x2afc30f88770956))) (q (q (w 0xfec3c7452d8f1e 0x14b6296886709c2 0x21a4358cae10f1d 0x63c272452d8a5a) (w 0x146c2878a3b10ce 0x138428b88668e7b 0x14bc53884331026 0x12c43c7873d10d2)) (q (w 0x2c7a296c52d096a 0x1cf614e82370692 0x1cf44308b010675 0x1cf614e82370692) (w 0x1e4e09381291669 0xa5a58fc0d50959 0x7d443889eb08c2 0x14412282c1087a))))) (q (q (q (q (w 0x2bc400785af0492 0x2bdc3c780c105fe 0x2ba415b8831096a 0x1012296c52d0bfe) (w 0x2bc62d585a900b2 0x2b9a575caeb0679 0x1962573ca170636 0x19a443b8b358c3e)) (q (w 0x2cee32c88769673 0x37425b4b3d89e2 0x250c29444b7874a 0x14b24a1c4f1164e) (w 0x2afc57488751672 0x2a6426c452d856e 0x15c42ef4a998cce 0x2bdc0074abf8502))) (q (q (w 0x10142728ae9818a 0x164c5404b2780b2 0x3c12582bd03e6 0x254c59383bd12da) (w 0x18042fd83a10c36 0x98c125496d80b2 0x1bc5494345868a 0x21843d7881313a2)) (q (w 0x48c1a6846f0316 0x1014272852f0a66 0x293c14e805910ca 0xe8430f896d10ee) (w 0xd362fd86011062 0xe8c4b6c4170a5d 0x26dc2a185a9069a 0x2a324e8c2b70a5a)))) (q (q (q (w 0x1014300883115d2 0x2ada540c3a100b2 0x1e3439886551626 0x1b7c37187990e7e) (w 0x143c1a4873d10c2 0xee425846df89e2 0x16a44db8a810e63 0x1cf629682b70a86)) (q (w 0x219c32f86df10ed 0x21a439e83a307ea 0xf6c2fd860313a2 0x18042d48059068a) (w 0xadc29689b70a86 0x15ec2ee46df9062 0x197c59488710e7b 0xd141a683a3082e))) (q (q (w 0xd16418860100b2 0x19ac43a861910ed 0x1b7c1a288690cde 0x150c4db85fb0b52) (w 0x27b21a2c2b70a5a 0x2624333434d80de 0x1b7e03781848a5b 0x12e438983a5085d)) (q (w 0x27b43cf80dd0ed6 0x612389c06f0cce 0x1eba39fc06f138e 0x79c2a2479980de) (w 0xb0e0f282c28a8b 0x84a107c1e1041d 0x79c2a4421383c2 0x92e0f1824a8a93)))))))) (q (q (q (q (q (q (q (w 0x842126c1e30499 0x794160421183c2 0x1e7e0f289788583 0x8fa043c0870115) (w 0x15342bb408b83b6 0x15de2a88614847f 0xfb21d6c3930759 0xe541f543ed872a)) (q (w 0x15e62a6857887d7 0x184a30ac5510c2d 0x77415946138aa2 0xac60ee82b08567) (w 0x802157c1dd055d 0x153c2de420183b2 0x16ee2a785ba8b7b 0x120a240c3970901))) (q (q (w 0x76c11e4483872e 0x80e0ec8202847b 0x14fa1d5c3930755 0x77c2a0453f83be) (w 0x185e28989768a83 0x2482418c0ef13cd 0x143c55b49218a2e 0x259e289896692ef)) (q (w 0x27ba18ec8570639 0xe541f2497983ce 0x26262878ad887cb 0x1cfa49bc513126d) (w 0x144c4a1473f8a32 0x271e2898ae29287 0x2341c6830001 0x19e400046858d0a)))) (q (q (q (w 0x19f633e80008cf3 0x7aa000c67f0001 0x1ad40f5467f8d66 0x1ad635b81ea8d67) (w 0x7aa35bc6b903d5 0x1bec1cd41eb8d76 0xe6e37f839a8d73 0x1a5a333c7a30ccd)) (q (w 0x1bdc35246978ed6 0x1aee3c487048d4b 0x1b0a35fc7890d7d 0x1e2c33c46c38f12) (w 0x1ace3c586b28cf3 0x1d3a35cc78b0d71 0x1dfc33e46f78efe 0x1ad63bf86b48cfb))) (q (q (w 0x1c6a37dc77f0df9 0x1da43a846fd8ed2 0x63b480008dff 0xe6a35bc7690d6d) (w 0x1cd4351439b8ed2 0x1c1639a87208d47 0x1c02341c7350d05 0x1ba436847018e6a)) (q (w 0x1a1637486848da3 0x3a0f0c1e1001d 0x79c00741f183e2 0x78e0f1800e83cf) (w 0x3a0f2c1e5001d 0x204400741ef83de 0x1c6e424800e8dd3 0x3a390c855001d))))) (q (q (q (q (w 0x1fc4007473590a2 0x1d4642c800e8e9f 0x3a3b4c84d001d 0x1c0fc400f8f5a) (w 0x2e00581f8800f 0x14fa006c00d03f1 0xe642a041f98732 0x7e62a581f88a7f)) (q (w 0x2a4229fc54b0a7d 0x1544bc45418a2e 0x1dfe33589888ed7 0xd123c4c66b1285) (w 0x14436e478b959a 0xe9421c47a3887a 0x1fc633688768f5b 0x1e2c408c9bd10e1))) (q (q (w 0x7cc2c885e29093 0x2c0a2c8c5d504d6 0xbdc3cf484d8252 0x214606084b485ef) (w 0x1ac242ac5450bf5 0x792358c3a3090e 0xe3242cc00b000e 0x2044358494386ae)) (q (w 0x25e609487f28d63 0x252a4c4c5c914cd 0x1baa4dec5730aea 0xcd42ce49d19276) (w 0x27be1c08812866b 0x1b3a540c0dd0969 0x25b42704a8d8d06 0x2ade1fb84e69523)))) (q (q (q (w 0x1802548c48f1521 0x612566c5fd094e 0x204a56cc431138a 0x14c2044ae3830a) (w 0x2c0e21f843915d3 0x17742f1826b0ba9 0xe9429684289627 0x101c43383e30962)) (q (w 0x21bc297844310ca 0x14b635887311092 0x1974593c26f0ba5 0x121c2964b398cb2) (w 0x101c433452d8746 0x2cfe4328515090e 0x14b459f84870e61 0x14b61d186b11092))) (q (q (w 0x2c42424c3650d0d 0x1e642164b3f8c36 0x16623ccc44308de 0x20442964b418a76) (w 0x2d0e0e785348a5b 0xe42560c3791581 0x1a143914b4593a2 0x3400386dc968f)) (q (w 0x1d5c2cc4b498016 0x2d3620c865e9697 0x2d3e25d83bf0db9 0x2d46091847909c9) (w 0x2cfc5a9c67110e9 0x1ac429683a310e2 0x11fc1f2452d9022 0x145426c84db0d63)))))) (q (q (q (q (q (w 0x2d561d284289023 0x19425abc79b0ca9 0x1bd41c64b598b66 0x2d76572881296b7) (w 0x10c25afc9d10719 0x17ac26c4b61930e 0x1b844dc8655109a 0xd7c49d8ad10f1a)) (q (w 0x17ac32a4b638252 0x1fcc255817296cb 0x48c59881270cba 0x2da6253865c96cf) (w 0x175a5b5c1831025 0x2b7a5b6c5b104ce 0x2b7e1838ae70636 0x1d4a5b7c0dd0971))) (q (q (w 0xd445af4b718e02 0x2dd643b8b738cba 0x1bc093895d0309 0x71c0e688130fe6) (w 0x1c043b24b77832a 0x2dc25bcc25f0b76 0x18ec215823f07ba 0x1aac3568929130e)) (q (w 0x1bc4938187050a 0x3742a98a711026 0x12c425a878f074a 0xe8c24c886310d6) (w 0x1ebc2218a4f10ca 0x74a1eec52f08de 0x12b432e8a7102da 0x65425a83dd0c06)))) (q (q (q (w 0x1ebc5bb87d30636 0x293c432852f08de 0x1bc0c3416d8746 0x1a7c53886a71026) (w 0x219425a80dd021a 0x14bc23787af149e 0x293c5bb8864821b 0xf76297846f0f5e)) (q (w 0x1a7e359874d047d 0x275c55284fd13f9 0x1c4c40981c30fe6 0xc6c0ca864d0c0a) (w 0x5b42538b7293af 0x110c0ca89d710ee 0x1ebc1ee87d30636 0x21941d1852f08de))) (q (q (w 0x5b62968873149e 0x275e1bc80e310bd 0x1bc430895b030e 0x18f458083590f0e) (w 0x2dd418d8605134a 0xbc264810d094e 0xf743e9831b02da 0x2194297846f0f5e)) (q (w 0x14b443983a3149e 0x21d44388533032a 0x43602986dc805f 0x12d457b80bf0db9) (w 0x1384272805702db 0xe8c264c48507bb 0x217c07b81188f0f 0x218436e82a90062))))) (q (q (q (q (w 0x1b7207bc14d0296 0x27f626f8a5915f6 0xbe017878710cd 0x1e663d087150f31) (w 0x219c28a8ae110c9 0xbe1d1802f0992 0x2a960a8814f0db9 0x2d8c57289d710c1)) (q (w 0x204c3e9812709fa 0x2a9c0e481d10fe6 0x21cc299819508ea 0x275e1d1852f0a5a) (w 0x14cc0ca87131025 0x11bc3d7844310ca 0x1c4e297886713ae 0xaa437589491099))) (q (q (w 0x218442f8a87071a 0xdf41c08b010fe6 0x6540bd81c3038e 0x14b44398713109b) (w 0x2d22389c8670a66 0x19742e389d785b6 0x189411886470cb2 0x2d8c389887696c7)) (q (w 0x204a389c3a3005e 0x14cc438884d0f32 0x21941f1852d10e6 0x1b4c593452d8a5e) (w 0x21dc31286590cba 0xe8c017852f0a5a 0x2b84433871310de 0x14b63128b38805f)))) (q (q (q (w 0xba389c6250cb1 0x92a017c3a30992 0x11e425a4347868e 0x213630186468f33) (w 0xbf425a4b27860e 0x1454264886696e3 0xbc57083a310ca 0x49c27e84d8805f)) (q (w 0x180c3028b3a95c3 0x2dce170865e9677 0x1cb25bac2e10c59 0x15c42ee4b77865e) (w 0x24a45bec63916f7 0x197a396c4d70e5a 0x12c25bac65916ea 0x2e061d28b7f88f2))) (q (q (w 0x2c6c1c74b8389ae 0x177c2ee828108ce 0xdcc12585aa970b 0x197c3f985f715ae) (w 0x1cb25c3c4f3167a 0x16f2396c3db082e 0x167c5c4c59904ae 0x197c1a88b849717)) (q (w 0x16cc5a04b8d8b92 0x187c2438b3d0bf6 0x17ea5a0cb8d0746 0x16641d1853b0c3e) (w 0x110c2ee85b30b92 0x2d0426b852508f2 0x1d5c4c286390ae2 0x1e8437a89291372))))))) (q (q (q (q (q (q (w 0xf8c333879d15a2 0x1ebc4c2894c9683 0x17745c284670de6 0x2d242bf85dd0886) (w 0x197c310835106e6 0x13cc3f985c9167a 0x6ec18d8b5a929b 0x3542cc87d30ebe)) (q (w 0x12b42d983510a76 0x121c59e865d0bf6 0x1fcc4a683a30c3e 0x172432c475f89e6) (w 0x264c5c1842896b7 0x2e0e29287370e1a 0x17842bf82691691 0x196c5c184430bba))) (q (q (w 0x2e1652584829707 0x149405a8447088a 0x2ccc4c284d709b6 0x2e3e2d985990eba) (w 0x16a25a0cb4110e5 0x2cf45c385f707f2 0x2e462fb8a2c970f 0x2e1c5c8872d0b51)) (q (w 0xd1423c84870746 0x21d45a0886f056e 0x1d7c42a472d90e6 0x21bc1d183e3090e) (w 0x215659e8a2d0b92 0x2e3c32d82d71705 0x21bc29d854507c6 0x121c1a285fb0bfe)))) (q (q (q (w 0x21545ad83a30932 0x21ac438872d0c06 0x219c432887510c6 0x197a396c87310ee) (w 0xf8c54d485595ae 0xeb600b83ac9537 0x2cec2558adf1281 0x159a56bcb3d16ea)) (q (w 0x18fc4b7857103f6 0x217c50b88610552 0x2cee409838106fa 0x111c02080730df1) (w 0x15941d284290862 0x11fc2f486390ae2 0x21b459d8b6709ba 0x16642ce83a30a7a))) (q (q (w 0x218c43585b30b92 0x16542a483e3105e 0x179c56b4b418bce 0x2d044374ad790ea) (w 0x1d5c38a8ad70b7e 0x1e8436d89291372 0x21d4333879d15a2 0x21a443884ed09de)) (q (w 0x88411f4ad790ca 0x17a45a0c9410c72 0x2e2c3ce89290a7a 0x1ae437d874d0ec6) (w 0x1d5c1f18a9b08f6 0x2b9c25c45e995a2 0x15c459d863f0abe 0x16fc2ee8a670352))))) (q (q (q (q (w 0x111c22285e910de 0x24a44c285250886 0x1e743d08a970db6 0x21dc431886b0cce) (w 0x217a5adc87510e2 0x2e0e1c088610552 0x21944348ad716b5 0x14f42cc4ad790ee)) (q (w 0x16fc43783e316b7 0x2b5c3964b878b66 0xe32396c86710d2 0x197c255835115be) (w 0x2b5e43a8b3d16ea 0x10b4214853d0759 0x16fc43783e30b32 0x1c5456b85b310e2))) (q (q (w 0x2b443d086f50eae 0x1ae438385e70cce 0x21ac277851f0a3a 0x21d425e84c310c6) (w 0x2e4e07a84b4971f 0x10bc09180690325 0x12e423c83a509b2 0x6a440980f51726)) (q (w 0x2e4c5b38812972b 0xf8c54d84db08f2 0x17242df83a310de 0x2b7c171865a972f) (w 0x2d241c7839106a2 0x1ebc14082950526 0x14a422184490bc2 0x2e562918b9495bf)))) (q (q (q (w 0x21944388b9715be 0x199c37a84c70fa6 0x261438a8ad11372 0x2cc432f4b978f42) (w 0x21945c78b969733 0x204a5c7c87510ce 0x14a40bfcb9302fe 0x261423c84db085a)) (q (w 0x1e8454d89b90e2a 0x14a25cbc3e315a2 0x26e438a8985172a 0x135a5cacad10f42) (w 0x11e45cdc5a907b6 0x136a5cec3450a86 0x16643ae8b3316ce 0x17ec5c9853b1026))) (q (q (w 0xe8c1f1861f090e 0x16cc15b85c910de 0x26142918ade96cf 0x199c3d08b950dea) (w 0x219426387d316ce 0x21cc43a886710e2 0x2c7a5b3c877171e 0x47a58fc61f090e)) (q (w 0xc1c5c68ae70466 0x18845a48351071a 0x172432f8373167a 0xe8c4e884f30fe6) (w 0x13cc3f98871163e 0x2e3c4398b670a3e 0x21a439684c70fa6 0x1cb643b886710ea)))))) (q (q (q (q (q (w 0x1d9a4e8c4790975 0xdc432d4b678d0e 0x18e40da86030fe6 0xa5414985711692) (w 0x11243d785e10bba 0x261449485250886 0x21dc3d0879d152e 0x2e3e5ce8a66971b)) (q (w 0xa545cac2931691 0x2e8655484dc973f 0x10b421487070759 0x2e8e261851d0d72) (w 0x17a25d2c1bb0fa5 0x17a62928447088a 0x19425d3c1bb0719 0x181456d4ba99356))) (q (q (w 0x16cc15b88731757 0x12c40618496975b 0x2ec61da8baf8972 0xe741cf8af10a8e) (w 0x146c43b872d0b7e 0x2ed60d48b009767 0x2ecc3028bb78caa 0x21d456889ab0bce)) (q (w 0x2b7e2df8ade9767 0x194432a825f0b75 0x2b7c43b860504bf 0x14a422286fb0ec6) (w 0x108c431886b1766 0x26ac33386f510e2 0x21d425e84c315a2 0x4c4084adf90de)))) (q (q (q (w 0x204c0938ae5030a 0x1ebc0e581c50fe6 0x21ac0ca85290892 0x1d8c2dd4811905e) (w 0xed42be85648b77 0x10c403986849767 0x12c440983a50262 0x1c5441788631726)) (q (w 0x1e8459983e309b6 0x1c0c54d847f08f2 0x204456f8b97088a 0x130c25e84c70fa6) (w 0x1a34266886310d6 0x21d43d089851666 0x21dc2df8b8c9023 0x2e362b88a4895bf))) (q (q (w 0x2b7c30286390ca2 0x2b444d5879d1252 0x1e844c285250886 0x8842db81ea95bf) (w 0x18e43288655059a 0x11ec3028a950e02 0x2b7c4378a9b0bd2 0x20442928447088a)) (q (w 0x2b444c289291356 0x218c43587a10f3a 0xb364388875105e 0x17c22f4c39f1761) (w 0x2afc1c848118a76 0x21841bc8a170c76 0x3ec1074abf86b2 0x2e8a5d8c02715bf))))) (q (q (q (q (w 0x16fc5c3886f07c6 0x13b4277886310d6 0x259a5dcc4f110ee 0x21843d7881300de) (w 0x2b5c42a81cb037e 0x13cc3f984f110ee 0x21d426387d30a3e 0x1c5437a87571772)) (q (w 0x1e843338ad10d1a 0x21c416688750bce 0x72c55787d292cf 0x14ac22184490f5e) (w 0x21b45d9872d032a 0x108c2df8b870a92 0x21dc2f384cd0a36 0x2b5e43a87a1130a))) (q (q (w 0x2e1e396839f16e9 0x2ee643b851b032a 0x11243d781cb170d 0x146c2118bb90a56) (w 0x110c5574b8790ee 0x2e1c3e981bb0a56 0x26142f384cd15ae 0x24a43ab88750f42)) (q (w 0x199c3ce8ad10dea 0xb3427884f30fe6 0x1592166c96710e2 0x3ec25c4967876a) (w 0x196c5988812955f 0x11e42fb80f509b2 0x12e256bc4b10972 0xe745784b87876a)))) (q (q (q (w 0x2eee38f84829773 0x136c1cd8813025a 0x11e44dc84451726 0xf8c54d8ad1172e) (w 0x2eca5cbc86310d6 0x6a43484bbd8a86 0x2f0605a8482977f 0x15642128a9d12ee)) (q (w 0x1c0438f87430a7e 0x2efc29484450736 0x26ac4c286510c6a 0x2b443d087471372) (w 0x16cc431886b0f3a 0x2ef443685bf10ee 0x1f4c5cb886f056e 0x21cc26184bd098e))) (q (q (w 0xf441e785dc977f 0xe745788ad71787 0x133428d81950e5a 0x188432c4ad790ee) (w 0x1ebc11682931692 0x110c22485e10bba 0x26e44c28ad70a52 0x21cc2118ad10f42)) (q (w 0x131c3e98b9710de 0x21c45df84c3097a 0x2b5e43b8875059a 0x121c1d184671635) (w 0x177a5e2c345171e 0x12e25e3c5e107aa 0x6a44098bc981ea 0x7aa5e2cbc51786))))))))) (q (q (q (q (q (q (q (q (w 0xe3c10c8bcb86ca 0x14fc162855b0722 0x1d0c149886d1692 0x2ef414085710b12) (w 0x17842ee87010f5e 0x110c2228449171e 0x26e44c28bc50a52 0x2b443d086f50e8e)) (q (w 0x218c43586670f3a 0x2e5c4378873105e 0x130c25e84c70fa6 0x21d41668871177e) (w 0x2ef415b4ad795ae 0x2e5e24384b4971f 0x135a5dfc2810721 0x10a25e0c9771782))) (q (q (w 0x258a1d6c42d075a 0x2ee45ce4bcd877e 0x2f2a5cec4cd0a86 0x14fc21285590aea) (w 0x1c0438f87431782 0x184430784450736 0x261432886570a4a 0x1e843a389b91356)) (q (w 0x21b41e1879d15a2 0x16fc5c782b710ee 0x20bc431886b0b2a 0x21da307c5b310e6) (w 0x127c1d186510b92 0x10c2308c5b30932 0x6ec2aa87d302fe 0x184431c8bb310da)))) (q (q (q (w 0x111c2228b85093e 0x166429280b50a76 0x26ac38a898509b6 0x11e449489b90eae) (w 0x1e7456887a1152e 0x183c43783e31536 0x5fe431886b0b66 0x18fc5e28381150d)) (q (w 0x17740d485711026 0x2614292844310ea 0x1e8454b89291372 0x5fc439879d15a2) (w 0x21d41668ad710e2 0x2e1424f8b7c8c1f 0x2d42218447088a 0x26e44c284db0a4a))) (q (q (w 0x1e7456887a11252 0x183c43783e31536 0x21d4431886b02fe 0x5fe4388ad7059a) (w 0x27ba307c5431651 0x2e4c5ae46118352 0x2b5e23c84d10162 0x6fc5aec0f50325)) (q (w 0x1374091812d1026 0x1a4020868515ae 0x2e8c214842d0752 0x26e43ab87150b3a) (w 0x21bc1f18ad10f42 0x20bc2d988710b7e 0x13cc3f984f110ee 0x130c381851d0a3e))))) (q (q (q (q (w 0x13b4277886310d6 0x16a256bc4c70fa6 0x4d41584b7d8a86 0x7ac128833f0676) (w 0xe341c78317061e 0x85433386f50d1e 0xdcc1b888611692 0x2b5c32f885506a2)) (q (w 0x21dc27987f3105e 0x1c04166851f09e2 0x21d4261839b0d9a 0x13b4277886310d6) (w 0xb442bb42b182fe 0x121c2fd4ad78c7e 0x14ec5d9875e9783 0x2e3c43783e30b32))) (q (q (w 0x1d7e27888770b66 0x285c1da82070ad9 0x2d244a083a30afe 0xdcc1b886030c3e) (w 0x1d5c3af865f167a 0x253427987f315a2 0x21cc43a84f110ee 0x5fc43882b1059a)) (q (w 0x253630f8bc08ebf 0xe3256bcad70c71 0x1bd44a0857705a6 0xdc08f45778cce) (w 0x2b9c18d87d30396 0x1ebc2bb8ae7860e 0x155421484490a42 0xf0c1cd877915ae)))) (q (q (q (w 0xf8c2cc894d0746 0x16fc2e4886f0a8a 0x21cc431886b0b66 0x13cc3f984ed09de) (w 0x1e7449484f110ee 0x1e8438a8ad10eae 0x2b9c3d7457790da 0x21d40ca81bd0e5a)) (q (w 0x110c541472d8a36 0x15c4396852b071e 0xd4430189410c72 0x26142bb865f167a) (w 0x1e743d086f51252 0x108c438875f0cce 0x13cc3f984cd10ea 0xb340bf84f110ee))) (q (q (w 0xed42b6417f8562 0xb3631085fc8563 0x17742ef8b9f08e5 0x15c45ba839f0742) (w 0x196430182e10c72 0x2d022bbc8750cbe 0x1ae43a6879d1252 0x9841be824a8e5b)) (q (w 0x10042f7853b0b56 0x50c27284e708f2 0x110c29581a91026 0x14323a6c5dd0bbe) (w 0x17ea286c6fb0e66 0x2dc240473388f2 0xd123afc5f10bde 0x5b2541c48f177a)))))) (q (q (q (q (q (w 0x2b5e27084e50802 0x2b9e2e083f50b51 0x1b741df8a5d0ad9 0x13842728401028e) (w 0x16fc2648b7494bb 0x29742e089fe967b 0x52c36e474d8e9a 0x297627084e70922)) (q (w 0x1d342a48565077e 0x15c41e3842907b6 0x1cb431c83c3088e 0x218c43585e70c0a) (w 0x1c543ce8929065e 0x1cb62a987a1130a 0x138427283f702d9 0x123c54184070e9b))) (q (q (w 0x21d4211872d10e6 0x13fc281817f10ce 0xe3a396c5070fe6 0x7ac1b2865304ba) (w 0x20bc4358521062e 0x10a402183ec8a43 0x155429e83ed885e 0x1c2c38e85210ebe)) (q (w 0x15cc37d8701135a 0x2a5430286390aea 0x199c37a886310d6 0x26ac3ce8929065e) (w 0x140c3d0871515a2 0x123c1ee452189fe 0x1cb4290886c87bb 0x219c1ee887310ea)))) (q (q (q (w 0xb2290c87102fe 0x40403e83b70066 0x6140fd8813154a 0x109421387af0aba) (w 0x48c0da852b0892 0xf6c1ef84e70a1a 0x14f42f785990c0e 0xe8c1e18bb310da)) (q (w 0x15242038479090a 0x16cc2df85c910de 0x108c431886b0aee 0x199c4ad851b10ea) (w 0x1e74494832f0e8e 0x1e844c28ad10eae 0x5fc433852110ee 0x21ca016c8710bce))) (q (q (w 0x2b2a019c86707ba 0x148658c810101f2 0xb60bf802d0065 0x2e8c1ed8bcd14b9) (w 0x12f4431886b10da 0x1b72019c4c70fa6 0x2b5c4b185558922 0x3e452e472d8802)) (q (w 0xfb41d284b90e5a 0x1474019853d10de 0x218c43586fb0e16 0x131c3e984c3097a) (w 0x141c3f9850310ce 0x1e8419787150ebe 0x18144d6871d0f3a 0x130c431886b0a06))))) (q (q (q (q (w 0x2ecc1d14033897a 0x2dd42a485c907db 0x3d45b54acb967a 0x2b2c4384b1981ba) (w 0xcc43b886d0992 0x219c2f38875005a 0xd1c2724b4182fe 0x16ac25382630802)) (q (w 0x28b45ba865f0b52 0x151c43b88710b7e 0xe9425c43478aa6 0x48c31a8b190ab2) (w 0xf6c23c84e70bde 0x16cc2e48599080e 0x179c43a84c916ea 0x16625b5c86f0a7a))) (q (q (w 0x219a5c7c415081e 0x1d1c333895b16d6 0x2b443ab879d065e 0x21dc5a0834710e2) (w 0x219c21185e70066 0x131c3e9851f02fe 0xf744398875005a 0x1d8a016c17f10ce)) (q (w 0xe2432a40338dee 0xd1e56889ab1282 0x25040d489ef142d 0x3142908b4e8a3f) (w 0x101c27084e507ee 0x1bde2af84b0818b 0x27be2478a830189 0x17fc4f78ad70a89)))) (q (q (q (w 0x1814439848f0bf6 0xd1e54b83470c06 0x101a4f7c4c91595 0x11e450bc5770b92) (w 0x25fc437853d0bde 0x146c43a86390ae2 0x21b43ce8929065e 0x3da541c5e713de)) (q (w 0xf6c3f984e702d6 0x12442cc81b50bea 0x285c32e85b308f2 0x1f4c0ca851b0aee) (w 0x3de43785e70376 0x3da2bbc1b50fe5 0x180c516886f0a7a 0x179c4f7886d1506))) (q (q (w 0x1d5c3ce8929065e 0xed425840f795a2 0x17fc0628544942f 0x147c3018a2d0bf6) (w 0x21dc07b8873091e 0x110c22487af068e 0x1e8454b89850a4a 0xb443a842310e2)) (q (w 0xd12062c17f10ce 0xd1207bc60f073e 0xaa43724347942e 0x55c3f9886106be) (w 0x217c27581230296 0x2bdc36e80fb0802 0x131c3e98b2f096a 0x1c9c3af451f8c0a))))))) (q (q (q (q (q (q (w 0x1d9438e81f904be 0x97e38089ad0e86 0x204c23681a70f5d 0x261407a83d90a52) (w 0x3ec10787750072 0x258c25c856d0bde 0x2ecc1da857d0a76 0x97c20584450746)) (q (w 0x165428f8479090a 0x12f4261886310d6 0x181426387d310ce 0x181455f40398aa6) (w 0x1e7449486670dea 0x1d7c2cb83ad0a46 0x1ae44d687070e3a 0x194432a85b30b6a))) (q (q (w 0x1e8419789ab0e2a 0xe4437879d15a2 0x130c431886b0aa6 0xe64398605097a) (w 0x2ad436e83b70e59 0x131c3e9851f0922 0x108c2d4840107ea 0x97e30286510b66)) (q (w 0x16d41d6ca4b0ebd 0x194412f886f0a7a 0x1e74568832f1356 0x181401c886d0a8e) (w 0x219c431886b10e6 0xb41ee84bd0986 0x21d4062817f10ce 0x1d7c05b8b46805b)))) (q (q (q (w 0x18d40ff85ef0be2 0x217c2ac855d007a 0x2bdc07d83a50dba 0x218c59784b50962) (w 0x131c3e984bd105e 0xf7c2dc85988073 0x1a1433a87030cfe 0x1b7415581fd007a)) (q (w 0x12e407d80f910be 0x15642ad83a50752 0x17bc2fa86350c12 0x21ac01c84790922) (w 0x12f4261882f10c6 0x14f426387d310ce 0xcbc3ab89ef10da 0x21bc3ce8ad10e8e))) (q (q (w 0x21d40628873167a 0xb443b817f10ce 0xb60bf886707ba 0x3d4062c1a91025) (w 0x97e0a58a5682ff 0x64a016c02d10e1 0x1ebc078814300fa 0x6d40de87d30fe6)) (q (w 0x147e40981950376 0x148e2b783d10acd 0x12e22dccb7b0ab1 0x1b5c0c146e5877e) (w 0x1c1e4b186dc8daf 0x1b72393c6eb0721 0x32a396c0f901de 0xd6448e4775819e))))) (q (q (q (q (w 0x285e31b865493df 0xba52bc53b0bdd 0x2a0e297846908c6 0x2afe1cf83cf175d) (w 0x17ca565c0dd0f31 0xf6c2734b3d88f2 0x2d1e2e48b749683 0x25064a08a2b0719)) (q (w 0x21c40168a8310d1 0x28ae56584d8805b 0x191c58083070719 0x16ac11b833a969f) (w 0x218442f85b30552 0x2c041be83810d22 0x2dae56886e11026 0x1b1635a86c50115))) (q (q (w 0x11410e830904a2 0xcec19e838d071e 0x2b4433386e10dea 0xe04430885f0552) (w 0x20bc4358b0106fa 0x21dc2ca881310e6 0x2e7e08086e496f7 0x100455a83d114d9)) (q (w 0x139c26484b907ea 0x1f4c55280f515ae 0x2dec40981bb0a3e 0x14a256bc02d0846) (w 0x2b5c4344945928a 0x2dee114864895af 0x177c31382691692 0x16fc516857b0cbe)))) (q (q (q (w 0x17cc2c08a729747 0x139454584790746 0xcf41ab87f294e7 0x2d8c53981230286) (w 0x1e74568832f0dc2 0xe04430885f0552 0x29ce016881306fa 0xe8c5e38281071d)) (q (w 0x16a4312835107ea 0x2f162df8a2d0cbe 0x217c15483570679 0x2f2e1be838110c2) (w 0x199c37a8bc510e1 0x219c4398a730a8e 0x2e8c4384a73805a 0x2b541254ba3805a))) (q (q (w 0x16ac2008263036a 0x2b562df865f0b52 0x29cc5d1854710e2 0x219c4348ad710ce) (w 0x105c2ea85de94e7 0x139c0f9822313d2 0xe040158aa5041e 0x21c42bd85650ace)) (q (w 0x2d442fa45d5805a 0x218442f82a9067a 0x204c580837d0702 0x17bc3278598954b) (w 0x1394273847907b6 0x193e28387f30286 0x2b4419786e11549 0x1754436853d0f3a)))))) (q (q (q (q (q (w 0x21dc437881310ce 0x1756539854910e6 0x2e0a552c02b041d 0xf6c51c4ad786fa) (w 0x28e627284e708f2 0x2a962b38aa50ac9 0x2a945c1c57b10e1 0x252a5e7c3811612)) (q (w 0x2f3c0164bd1879a 0x50c5e587f2979f 0x1b843ab8a390246 0x14f43ce8ad1065e) (w 0x15244398bcf10da 0x19125e5c86710de 0x17525e7c5870652 0x175653988131796))) (q (q (w 0x180c33386f5169d 0x2b444d58b010caa 0x2c065848aa494e7 0x15ec58884a714d9) (w 0x192417c8aa4969f 0x11ca17cc5671612 0x177c2ee8229172a 0x18a427085a11797)) (q (w 0x19245a7839f0742 0x15ec17c8b1114da 0x2f4e438802d0846 0xe8a5eac5c10b51) (w 0x13245368bd78b0a 0x2f4c438854715ce 0x92a5e9c867005a 0x16042b24bd980aa)))) (q (q (q (w 0x259e2c0896697b7 0x29b25ecc34b17b1 0x2d225eec39f0b0a 0x27cc32f4bdf8452) (w 0x17141d14be18b8e 0x2b5656a8bc497c7 0x139c5f08bd90b61 0x1bd456a8870978b)) (q (w 0x151c01688670cce 0x2b565e988691746 0x2efe1838bbf178d 0x159c552848516e1) (w 0x15ec5848a6d0c92 0x15562aa84b096e3 0x13925e9c3590719 0x2f962488bd9828e))) (q (q (w 0x297652e83f70dba 0x2dc60168b7110e1 0xe3a52eca5d0fe5 0x15245b84be786b2) (w 0xe84253840696e3 0x19d25f4ca6d0c86 0x27b457280b300e2 0x6740018a5c97d7)) (q (w 0x182c4d68beb0a42 0x3742f785f50816 0x132425c84790746 0xe941d483a70962) (w 0x2f745f485710ab2 0x108c417886310d6 0x1d1c29e8877005a 0x2dc4436879d065e))))) (q (q (q (q (w 0x21c4437887310d2 0x297656a85d510ce 0x15625b8c57b05f1 0x11e41d285ef14ea) (w 0x2b9406e84b50972 0x1d1c0168a390246 0x2b443ab879d065e 0x2dc443681a90a7a)) (q (w 0xbf41074a75805a 0x12e42b58027044a 0x297453a88708ad7 0x175456a886f0a92) (w 0x1756434887310ce 0x2976313831f0c89 0x197253ac3f51571 0x29b256ac62706d6))) (q (q (w 0x21c25f4c39f07aa 0x17562ea8a839506 0x19fc361c6c30479 0x1e7419785ee97d7) (w 0x1f4c23c8b9297db 0x29cc29d81bb0bea 0xcbc4098b6b15ae 0x13c44398b6b8f3a)) (q (w 0x21dc434802d0baa 0xe845ac8bca97df 0x29b432486030c52 0x21c443b857b1622) (w 0x24ec3c684230bd2 0x1334434887709e2 0xf925acc02d0baa 0x1b743c48011088e)))) (q (q (q (w 0xe8c30584890352 0x16cc2e082490ca2 0x4b42d485b110c2 0x2a7426c83db0266) (w 0x21ac5ee878f08f2 0x21dc2788423105e 0x2ccc49d878d005a 0x151c43985d50f42)) (q (w 0x21a45f78b5910e2 0x1e2651581828c17 0x2d22515c31f0c8d 0xdcc32f4b599612) (w 0x2e8c3054bef8b8e 0x161c5bd85de9747 0xd408f4b7b8b7e 0x9843138b4897e3))) (q (q (w 0x16ac20b85e1145a 0x16fc5bd85a915e2 0x2fd65f787f297e7 0x2e8c2a38bf310e1) (w 0x133401684230c16 0xe84017460b8baa 0x2a0c3054ba3873e 0x2fce503897e8c17)) (q (w 0xe9c02285b50df1 0x15642cf85990752 0x21c42bd886d0a7a 0x2ccc3a3875712ee) (w 0x1e74568847b08fe 0x218c4358a9b0f42 0xf8c439802d105e 0x15c42ea84f110de)))))))) (q (q (q (q (q (q (q (w 0x16cc5e5887097ef 0xe8430186290ca2 0x29b43218649073e 0xb4211893b0f1a) (w 0x21dc5fb85d509e2 0x2d225e5c60b10d2 0xb25fbc37106e6 0x11fc3424bf99706)) (q (w 0x1c0c4308ba10476 0x21ac27784ed10aa 0x16cc2cf882f10c6 0x2dfc54d4bfb8b32) (w 0xe941d483a717f6 0x2fe4436853d0ab2 0x2ccc3a3832f0eae 0x21cc3d0879d15a2))) (q (q (w 0x1754305886f07c6 0x2ff62b88bcb10d2 0x2d625ffcb991025 0x2d525acc8710b96) (w 0x21c42ee85650886 0x190c3138b5596b2 0xc945d387d296b3 0x17c419882a910be)) (q (w 0x190c3248603060e 0x167c2d9885510c2 0x2d64436853d0b32 0x1bac38a832f0eae) (w 0x24ec3d0879d15a2 0x21bc1f1854910e6 0x2f2c43485d50c16 0x2d525accbfd005a)))) (q (q (q (w 0xf8c2a487a10e2a 0x189c2ea860b10de 0x2f2c0168bfd0c86 0x2cc43c9813896ab) (w 0x8f4363834f0d46 0x17c414e833710c2 0x95c02286430c06 0x16642cf8123046e)) (q (w 0xcbc3ab847f09b6 0x1e745688a9b1666 0x2d54436853d0f42 0xb45e58bfd16b2) (w 0x182c43783e310e6 0x2e0c53641398baa 0x1e4e09c8ba3005a 0x16e45aac3a5175d))) (q (q (w 0x1d5c50385990b66 0x1e7456888710e8e 0x13343c9886d0a7a 0x182c43783e310e6) (w 0x16e609c8ba30baa 0x15ac1d28ad30a5d 0xf8c2a487a10e2a 0x19242ea860b10de)) (q (w 0x15ae016813917f2 0x95c59680330b79 0x16642cf83cb0826 0x1d1c3ab84290ab2) (w 0x1e843ce8ad10e2a 0x15ac436853d16aa 0x4e45d185b90c9a 0x21ac305886f07c6))))) (q (q (q (q (w 0x1754266802d0c66 0x11ec358403390e6 0x1fcc5fb865c8273 0x13cc5fa456b89e6) (w 0x17565fb86628b73 0x1e72305c4430bc5 0x110c2f046b1865e 0x28ae30e8a2a8f27)) (q (w 0x60a2bbcbf70aed 0x10642704ad381c6 0x19442218a4896b3 0x13c439b878d0a4a) (w 0x15ec58886031276 0x2926434802d10e2 0x2e1422383c50851 0x16d44bb849b016a))) (q (q (w 0x2e7443783e31536 0x190c30186510b66 0x1e843c687151666 0x108c431886b1276) (w 0x13c401680330bce 0x29265fc8a4910d2 0x21bc2a287331535 0x2d241938ba48e67)) (q (w 0x21840ba89789707 0x16bc4f9824304ca 0x14a40ca8b830246 0x16a429d8559084a) (w 0x11e426c84d707b6 0x16143998345056e 0xcc323823110e2 0x1cdc43484f1005a)))) (q (q (q (w 0x1d1c3d08b331276 0x21dc524886d0f3a 0x17dc5cd42658ae2 0x1e3a212c34508f2) (w 0x10944378a9b08f2 0x19442d988710b0a 0xcc21182650c06 0x1e3443484f1005a)) (q (w 0x29243d08b331276 0x2ed45df426590ee 0x109601984f1084a 0x10a424d83c51709) (w 0x8a45ca47338a4a 0x110c22485e50f5e 0x16d44bb80b50e66 0x109443783e31536))) (q (q (w 0x194432a85b310e2 0x190c32486030c3a 0x1e3438a8b3304ca 0x24ec3d086eb0e6e) (w 0xcc2f3886310d6 0x21a443b84f1005a 0x9941ee886684cb 0x170c5ef42658066)) (q (w 0x196a212c5dd0bc6 0x2e0c2bb85e58b96 0x197413789d68aef 0x18641188647162a) (w 0xb6016803304ca 0xb2019c54312cd 0xf6c3d6402d9506 0x1cce1dc856484cb)))))) (q (q (q (q (q (w 0x1eb6034808715c5 0x204c04380fd13cd 0xebc03483a312ca 0x280a4bcc439087a) (w 0x25dc26b813308f2 0x264c4bc83db07fe 0x149c3a0873712b6 0x92a4bbc02d10ca)) (q (w 0x1e4421e497984ce 0x2a74290879893af 0x275e4eb83db07fe 0xe94436853d0ab1) (w 0x280e21c869913cf 0x11e439889e70961 0x280c1ed8a9d13cf 0x92441886dc9493))) (q (q (w 0xe8c30b85b10fa6 0x1a641d780690a8e 0x92621c843d15f6 0x7f40ff83651411) (w 0x271c177838d0542 0x37439687d3150e 0x11e439884b510da 0x9241ed83ff09ae)) (q (w 0x204c3c48131025a 0x264c1bc837d10be 0x218437a895b0db6 0x149c4bb87410e6e) (w 0x2194417886310d6 0x16a230bc873005a 0x1a641248547157a 0x2a1c2f68af48493)))) (q (q (q (w 0xe9406e872d0ab2 0x1cc425884b510da 0xf6c1ff8a9d08f2 0x21841bc885f0492) (w 0x275c53987890266 0xb44328a4910de 0x1e84599868d0ae2 0x926439879d0e8e)) (q (w 0xa1e14386b30d91 0x17b61dd89570971 0x21c2124c24910ed 0x1e3432885b30bba) (w 0x92432186031276 0x189453e424990ee 0x17142df83a30d67 0x1a641d785470b52))) (q (q (w 0x2d8c1d146c98872 0x135c23c84b1075e 0x1b2636483db07e2 0x280c1ed89e709ad) (w 0x2a5c12c8bd092af 0xa840d4838d0722 0x2b5c17d881310be 0x11e423d840b096a)) (q (w 0x17bc2f883a30436 0x14f41d283af0aba 0x1894183886d175e 0x190c32487330c06) (w 0x21bc2a489570ae2 0x20bc431886b0d92 0x924266802d10ca 0x1e84599893b0dd6))))) (q (q (q (q (w 0x21cc3ce832f0e8e 0x9261cf86b28437 0xf6c23dc07b0881 0x12e423b8a9d0e5a) (w 0xee42bd8479175e 0x1ace26688690e62 0x2daa364c4a70745 0x24ec39b85290352)) (q (w 0x21a410d844310e6 0x1c94265497790ee 0x2ebc1d584990d76 0x156400d83a5078a) (w 0x21b429e84cb8ab6 0x21cc43285710d66 0x1ace3e984cd0c66 0x1aee3218603176d))) (q (q (w 0x1d1c4bb86b310dd 0x21dc35d85250f3a 0x110c39b85290376 0xb449d878d0436) (w 0x2d8c5d746b390d2 0x10cc55c46bb8772 0x1c9655f8baf0746 0x92432382310aed)) (q (w 0x1aec2a387250c4a 0x12e45d8856e8aef 0x1c961dc87330b06 0x17c40d48ad71025) (w 0x132c2b886430c06 0x1524392886d0a7a 0x18cc439857710de 0x1acc43281bb0fa6)))) (q (q (q (w 0x1d1c19785250a52 0x110c49d879d0e6e 0x21a401684cd0436 0x1fc03d86dc8437) (w 0x8404389228997 0x135c1ed84410b5a 0x12c425c84790912 0x15dc21985a88aef)) (q (w 0x14a439b89930b5b 0x1ace221802d10ca 0x1acc39c85b31751 0x1852359c4430a52) (w 0x1ce62f785f50596 0x204c0d389390a51 0x1a426581910f5e 0xfec21c84410886))) (q (q (w 0x248e06e802d10ca 0x6ec1f7898f1405 0xe8c2b887370e8e 0x1ccc49d879d0fa6) (w 0x21bc2a4872512ce 0x124424284b91246 0x219443987310772 0x129c4a84725805a)) (q (w 0x14b629683a29273 0x86c433872510d1 0x12441a584ea8e4b 0x10f402886dd0496) (w 0x2fa43c3434b8bda 0x99c1a58bc5083a 0xd2e1fd85a90b62 0x29b41d08b1310e1))))))) (q (q (q (q (w 0xff41d285548f0f 0x17b429e8a030ab2 0xebc3a683a28aab 0x18942f784790962) (w 0x15c432187870c06 0x21cc437853d0aaa 0xf415586848e9b 0x148438485f510be)) (q (w 0x12e41d5847901f6 0xe941e2801b0962 0x20bc43185590ab6 0x17bc0bf87988757) (w 0xeac2b886430c06 0x14a429281bb0fa6 0x5fc221874c82ff 0x1e7439b8747065e))) (q (q (w 0xd2c437853d1276 0x21cc433802d10ca 0xd2e38983a282ff 0x1c94436854702fd) (w 0x10fa0bfc8690436 0xee434c85ed021a 0x1c260c388128437 0xee410d80c30971)) (q (w 0xb4432821b8e62 0x3740c887088e27 0x17145ba470980d2 0x148425c47258746) (w 0xcbc52b85768e9b 0x1e843ce8bad1666 0x21dc302802d10ca 0x11e423084a7145a)))) (w 0x1cc42f4821b175e 0x219c01688650772 0x57790e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(22,95666102321231),(23,1013422079767593088),(25,1121529913650503881),(28,503677390255537157385878224133682094620761),(67,113810124980367),(69,1342130966025822218),(98,95668115611681),(102,2028448950009426134912252296470546),(123,76171477315286115515252910),(134,914326391666892934),(156,2332724719933924086383570313297926),(162,707150362641645626),(164,1134987379708313724),(170,120410617634963),(173,981886983952629915),(174,123709286916303),(182,115460399128714),(191,75264561504044324181753948),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(252,194620672491619),(256,1324087979945549830),(257,1324114368224616454),(263,819750800968704134),(264,1035927981128999046),(265,1035927981531652230),(269,127007553347758),(280,16712106153),(286,1342104577746755594),(287,1621353597059530792),(292,1139547611030405333),(293,837765199746654346),(294,1053944578930204810),(303,1094495119531548811),(306,114363101438023),(323,30225064172449968842620944),(335,16616688732438838669006218255830958086),(343,11289668611578937106450),(344,127558852616358),(345,11289920815357093109778),(347,1094505017351143598),(349,1094498968359362743),(352,837769598330101906),(353,1089973376486105234),(358,1139544311555596466),(379,837771247530205330),(380,1121523866068074670),(398,614054529363309102598229131288),(406,136351858475160),(407,3449203),(410,109411771653769707727052827),(418,1094503916161794222),(419,1094503917571162286),(421,1139547610761756872),(422,38689094571355955815170065),(461,14794739153262386675778),(469,4126125174991408466812711281528585526507585569),(470,61479147849322818512665291973406031938),(494,16309248174),(498,2028466290842674116885172300431366),(501,12175256455500821782538),(502,1085494518957637836),(515,1053962723422486732),(530,72846451646445526441164974),(571,1080987070167130256),(573,932356186828841099),(576,1522266157712302098),(577,1522279351851835410),(603,14093443095),(612,14698586286),(613,932340790176391311),(645,2028478672963555933725056765018140),(646,2515266406971510306941989988876316),(655,8080457604843490779166),(656,783709357552181281),(657,127008761258150),(662,9335174029561348849864),(671,194621209395299),(672,27808651491856696322809878),(674,15705358563),(675,16242229475),(676,16242262243),(682,7261644918716285364030318878457959),(693,76473560885451966210875483),(699,40214035515109827181687921747860111452),(700,1621361843598065704),(712,5111781311226231937892173995409608),(726,3858350184950827897573148478245340107720327259),(732,76473228844061388218015835),(733,1783485382936592428),(734,1639378441399271468),(746,9335151509360161915037),(754,1139544862318100653),(756,133056410894537),(758,13960339591),(773,132506721845329),(775,76171477315286115515269330),(776,100616991678497),(777,13724918087124272185396),(778,13724936103172250435636),(779,22107832885339562107619401965976203131647110610976),(807,503678055052076747761843985121332245045341),(819,28992077918),(826,14351864145614343323654),(827,936862532081139847),(828,14499438098204019736582),(829,297135835857880420980431011864),(830,14647012050793696149510),(831,14315123789751604543522),(832,2312442300355490579888528234397714),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,3449143),(837,3481959),(838,3514655),(839,3547451),(840,52592996082728572103131166),(843,3481873),(844,127007553347786),(847,259998239548003133278107533346),(849,3318043),(850,3547421),(851,3383583),(855,1117015865104793657),(856,24898437214),(857,175868523089595406737874147504974012832203351089963040),(858,14647165183078376472610),(859,14794739135668052885538),(860,14499591248083033849922),(861,626472924439956034361161801902),(862,120406859243667),(863,3186983),(865,1751932143837470730),(866,262473513392650549699564290058),(868,134704336044232),(869,3186995),(872,3350835),(873,1121530463809020113),(875,2596388618048186500197491214073878),(877,3547447),(878,95667310641286),(879,86441664446133808216096785),(880,3416379),(882,15503376519),(884,711649014735487006),(890,3547457),(891,128108608643282),(892,2028448957264014187361744988487686),(893,14647165200672710262850),(894,3285329),(895,3285353),(896,14942313105852063088706),(897,15052993570294320398402),(898,3318099),(899,891808393999827082),(900,10552321319519751225376),(902,3383631),(905,1040445874809864286),(906,3514703),(909,1035908187906162790),(910,3187027),(912,1089951383434608754),(914,9335169527061300281544),(915,1855553418979311648),(916,2596457946921700691196017059119164),(917,2842911),(918,95667780509834),(920,15503868111),(921,127558852821199),(922,131951194357894),(924,921139219441970303187357958226),(926,1121528814205984976),(927,24181431293125797785845777),(931,3449191),(932,1914086473058533414),(934,891808392992792609),(935,702641815480746012),(936,1116972981198831736),(939,3416427),(941,3481963),(943,111838108835827811588194388),(948,1053922586415644778),(949,1090000867430719627),(950,7674750867052342616200),(951,3416435),(952,35063092006408789468790858),(954,63475173277808086433841299),(959,563003285842886688),(961,3088737),(962,127007486197902),(964,856740948849987863269226045466),(965,1094503915759141038),(967,126457931743432),(968,932340789974671393),(969,132506990280785),(971,8966176068551625236614),(973,25569525854),(974,28186771550),(975,837771247731761298),(976,28723642462),(977,62871780481830026556358790),(982,708164270802527116120000036890),(1000,684627416971264024),(1016,16912859265),(1028,1089973374874959933),(1032,1666456664482406450),(1048,14295441555),(1050,819735405792378934),(1052,837749804301860922),(1054,927821796849270862),(1056,981864992377716826),(1058,8264852994036614611039),(1060,123617277192007761833295906),(1062,16711614581),(1064,14094327955),(1066,76473265796096880548749403),(1068,810746350761476242),(1070,1135006073687965820),(1160,16309248198),(1161,196819561537603),(1162,196819561537571),(1163,113813011112078),(1164,2629919),(1165,11843233051280771596310),(1166,576512433376854048),(1167,1117024664016846937),(1168,10551947470165694996502),(1169,39050514714161952884110308254054858844),(1170,932357836364718222),(1171,316941061880069820791631560718),(1172,3449209),(1173,3088705),(1174,11843386222602074521656),(1175,8264979067335235330075),(1176,1094503917638443206),(1177,113945981302062516168949792),(1178,2596448045819348736853068325781536),(1179,316941969755170267668999782422),(1180,1103511116020621519),(1181,27717009502),(1182,316949224343213723158590046230),(1183,28455207006),(1184,792358094423645471338249256992),(1185,11806492700365767835677),(1186,4722803383716721328160),(1187,4722803383716452892704),(1188,3383611),(1189,2028448957264014187371642338213922),(1190,139104530219221),(1191,4722911475605470642232),(1192,129207314825423),(1193,9150666051479267770566),(1194,16309248202),(1195,487341842760855334619383509428149047492699),(1196,116562259992721),(1197,3547423),(1198,19261292638),(1199,131951864815675),(1200,792347517355773034457127649312),(1201,13288808583),(1202,86441664500191847218667534),(1203,136904701657289),(1204,123159933337695),(1205,123154966257695),(1206,15101173963),(1207,1396182408629731366),(1208,14027399318),(1209,1085484072456282312),(1210,8892366588004559020166),(1212,1067455377946534026),(1213,2629947),(1214,37782510797050629058805791),(1215,1139543212648366288),(1216,1139547611231568050),(1217,1139543212648317130),(1218,3514721),(1219,3481935),(1220,76473708761179823231574216),(1221,123155906568222),(1222,123155503915032),(1224,1008886590141939808),(1225,3383643),(1226,2892123),(1227,2842939),(1228,2580767),(1229,123157785616442),(1230,138553498542176),(1231,123159933100122),(1232,120410416455834),(1233,3383607),(1234,4464634531777025081376),(1235,2629943),(1236,2547999),(1237,3416445),(1238,14315123807345938333762),(1239,139104933011640),(1240,14698070163),(1241,136904768413865),(1242,1139547611231699122),(1243,1094504467595583658),(1244,3416411),(1245,136350046101534),(1246,20106703344301110340738612848971055138),(1247,1139547611097473208),(1248,114363102470286),(1249,139104933011688),(1250,2744607),(1252,1139543210836205744),(1253,16644833409),(1254,1085494517078286505),(1255,62871780463815627174445190),(1256,13288783955),(1257,120410617798795),(1258,138548934582331),(1260,1035951070201561183),(1261,8633787858466026315806),(1262,8929278060856559296542),(1263,8634085096041432768608),(1264,73148646171804746002489439),(1265,8265123215508995563547),(1266,72846340956976084891861126),(1268,132505111175335),(1269,9150670557827942449320),(1270,4722789838828884639758),(1271,4722929484504072847392),(1272,9298167939323382202461),(1273,129206173802669),(1274,1135039063399211180),(1275,3383667),(1276,9298244509318241452204),(1277,38690238436154699315347488),(1278,66196474086762586370695314),(1279,120410684883144),(1280,3039543),(1282,284754923200821343185275166746),(1283,132506252378321),(1284,2028404384168011861222355525255174),(1285,129207784136843),(1286,9298275992726473170974),(1287,1117021357562339383),(1288,13651153631026661179442),(1289,67707926288481080732336224),(1290,136349642858551),(1291,940873120095347681622732800057),(1292,14094090311),(1293,1085484072456282316),(1294,1058466322848465038),(1295,72846488503903778604712080),(1296,11806492734450561318944),(1297,1139543212648317098),(1298,123159128031327),(1299,1058469071358771295),(1300,16980476021),(1301,136905506611381),(1302,139104597450987),(1303,1008893188150911000),(1304,1008906382693097526),(1305,13651108582383788974135),(1306,111830102944390724457275474),(1307,115462009725075),(1308,916185046192895401651203825762),(1309,123156980547679),(1310,16980082805),(1311,16980476085),(1312,11585073225236054728730),(1313,1085481323140268174),(1314,1950091627960090666),(1315,1085497268072218825),(1317,12507342888122402275394),(1318,9298086821201158496334),(1319,16175079631),(1320,1058466323049865370),(1321,139104932765884),(1322,13893181590),(1324,114363102093451),(1325,14094360723),(1326,1139547610493149365),(1327,114363102478537),(1328,14094131347),(1329,15638208713),(1330,1080963428250878096),(1331,9150670557827942711496),(1332,115462613680263),(1333,123709286867094),(1334,1135044011537268948),(1335,115462748365003),(1336,15100797079),(1338,1139539913509396685),(1339,16711614569),(1340,16710967353),(1341,833265998635532440),(1342,1121530463741853896),(1343,1914089222441615402),(1344,1720343),(1346,16980475965),(1348,16309248150),(1349,129207314784410),(1350,11326598117525976858630),(1351,1058466322915647686),(1352,133605764063437),(1353,309513421755047010233657466894),(1354,38690238458685344117882936),(1355,4722803383716721393696),(1356,4722789871818260496410),(1357,38689574254288856049926223),(1358,563003285842837578),(1359,127007620407462),(1360,139104597024941),(1361,232749654376493142173167042574),(1362,8560329705972183711912),(1363,1080987619922919581),(1364,7505387856700126030729720984199195),(1365,1098995420422660244),(1366,1121528813870252208),(1367,13289054361),(1368,856686849419560108616812060701),(1369,86441664356061815668711446),(1370,7785453852792479875210),(1371,120410281820299),(1373,1139539913509298381),(1376,100616991907901),(1377,15906644173),(1378,130307229122760),(1379,1896072624640639046),(1380,871548476862227118711013711904),(1381,679959),(1382,133605831123122),(1383,38689094625413994817773590),(1384,27918336094),(1385,86441664338047417159204889),(1386,139104932552885),(1388,232756606401022273084432007182),(1389,4722929496601989464156),(1390,1843281),(1391,6420223634207812018310),(1392,104576695506072249255059485),(1394,4722789838828884672534),(1395,1085496717980950733),(1396,1053962173263995023),(1397,4722789854223926706202),(1398,4722789853673566847002),(1399,783713203090890769),(1400,8707921672962785788108),(1401,1950127361886519325),(1402,4722789852024635015190),(1403,1720455),(1404,113813011087441),(1405,114363102478471),(1406,932356186828890247),(1407,115462614106247),(1408,9187523510829667762350),(1409,8634058125577939419334),(1410,783713206245531681),(1411,2515308503280075497729613917339700),(1412,136904701657257),(1413,1099011914909294775),(1414,1121523315976364201),(1415,1121529913046130869),(1416,136905574195431),(1417,9298244509318241714380),(1418,139104933011692),(1419,52594102900876092815622158),(1420,86444616258517399339532314),(1421,95667176087585),(1422,15101231311),(1423,1139544310682984601),(1424,62870046267194771252543623),(1425,14020628948305098539068),(1426,104575551798932479471476767),(1427,16711065657),(1428,9298276039463033012434),(1429,13023977843319485825112),(1430,891425031574011810672575840326),(1431,7748416218115399753817),(1432,9334903777290224918555),(1433,3514715),(1434,139104530301141),(1435,1612416766616289350),(1436,1139544862251368652),(1437,62480003920864786923007733964240257054),(1438,1666447868389384242),(1439,1121529914053157077),(1440,14698102859),(1441,123709018054801),(1442,576512433108418592),(1443,9335169527061702934733),(1444,98967724851368),(1445,1878060425422848074),(1446,139101979893948),(1447,9298280542513911357651),(1448,14697521179),(1449,16644423809),(1450,133055538430023),(1451,4722929496601049923644),(1452,130306826453197),(1453,13355960682703672369226),(1454,720663361889706126),(1455,576512433376919584),(1456,15680155844453767626766),(1457,1139547610694721710),(1458,940873120095320660024565923891),(1459,13466573562360965169186),(1460,139102516830396),(1462,76171182140359338062610634),(1463,1622039),(1464,1121528813870399662),(1465,139104664518837),(1466,1139547061408858324),(1467,3039579),(1468,269902968788159846498022473789),(1469,1139547611097555113),(1470,1094504467595583690),(1471,1622099),(1472,680007),(1474,282280555201983913344918634514),(1475,15503794326),(1476,901329760961706433388141428779),(1477,110025605586145804856950858),(1478,132505110683753),(1479,1630361895557636173),(1480,9335147008513407738067),(1481,14094164121),(1483,16309198998),(1484,9335115446472711331867),(1487,15503450247),(1488,503678057627796674783938580335646133010491),(1489,123709353738368),(1493,38690238458685345057456220),(1495,133055538430150),(1497,132506655146185),(1500,8707921672962785788105),(1501,1801502528748806162),(1502,1094507216374653129),(1504,134156727894229),(1505,132506990485703),(1506,9335110971468977619118),(1507,132506990485680),(1508,13288857753),(1510,15503401095),(1511,1121530463808463001),(1513,11806492736649853075488),(1514,1085496717980836042),(1515,1121528814004502732),(1516,120410617389203),(1517,1121523315976511686),(1518,1135044011537342665),(1520,139103993151661),(1521,1139541013624946888),(1522,14698127507),(1523,11806492736649853009952),(1525,247605539200120032794440384522),(1526,4722888963654916227154),(1527,139103992914077),(1528,6789163015433339715729),(1529,9335137998015416770772),(1531,1139514621251879069),(1533,2268364312648779157644852073799253228896760648434318901254),(1535,9335115446477208117275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1e1cf83af175d 0x16c43ccc0510879 0x148430b497787fe 0x1b7424484b5165e) (w 0x16fc1d1887712ee 0x21d42f68a670b82 0x185e2a3802d10ca 0x16b2359c6050d65)) (q (w 0x264c35988770b7e 0xe8c0de85290e6e 0x110c23084530f5e 0x15dc2a387870c2e) (w 0x219c016886510ea 0x5fc434887110e6 0x12e424889228aef 0xb443283b90e62))) (q (q (w 0x2eac43b45ad90d2 0x151c2d485b30b7e 0x21cc0bf88750b5a 0xb4432857707f6) (w 0x132c23b457790e2 0xee43988baf0912 0x12e439687d28b5b 0xfc45ea4617898e)) (q (w 0x25dc2f686dc8d67 0x248e06389fc8e5b 0x263e1fd895109ce 0x2cec0de8b990f11) (w 0x15c431c860510ee 0x24a401688650e66 0x1cec4ad86db1326 0x21a429287410e6e)))) (q (q (q (w 0x110c433887310ea 0x254c23087af0bb2 0x1c4c1ea817f0772 0x21942bb85490e66) (w 0xc56f4713805a 0x131c30b84b90fa6 0xe8c24287308e77 0x86c1ea895308a6)) (q (w 0x15bc113873b0e26 0x21d443483b90e66 0x21942bb854902fe 0x181432a4713805a) (w 0x135c29089d08f13 0x10e421f83db00a6 0x10f40418b1a938f 0x16640d483db1026))) (q (q (w 0x27461d78a670b66 0x2a5c43889c7938e 0x2ccc29e802d10ca 0x21b456887570f42) (w 0x135458c84b493af 0x16cc2f7859908f2 0x271c4ab8a670c6a 0x131c3c387d310e2)) (q (w 0xb4432886713ae 0x1e84599868d0a7a 0x1d5c3ce832f0e8e 0x21cc43a886d15a2) (w 0x10e41fe874c89ab 0x2a5c43889d10e9b 0x1d5c29e802d10ca 0x15524abc86d15a2))))) (q (q (q (q (w 0xe423c85ef0c6a 0x219426a84cd12ae 0xcbc3a3853d005a 0x21cc43a886d0f3a) (w 0x1ebc5c98aee8073 0x21c42f7846108f2 0x131c3e983ab0c6a 0xe422185250a52)) (q (w 0x1cdc29e802d10ca 0x1e7419787471276 0x21bc439887510da 0x5fc43485770e26) (w 0x15d40fe855a8073 0xeae1ed843c82ff 0xe8a26ac3af0689 0xec436e8345091a))) (q (q (w 0x110c10d43bd877a 0x1c043bd86128aab 0xe8c1f88b7c8aef 0x150c019894d056e) (w 0x1c4e1be80c48c27 0x1cb24abc48f12a1 0x24c44a9849307aa 0xd1e1dc8543068e)) (q (w 0x1cb616984a30aed 0x1b744e3c3ff0879 0x124c52d49d18996 0x121c30d85fa93af) (w 0x195c396865093cf 0x135626a84b08e5b 0x27424feca9d10cd 0x132c22d843f0766)))) (q (q (q (w 0xe8c1f8892493a3 0x10e2492c9d10996 0x114c50d49d187e2 0x1cc42fb87329407) (w 0x2c4a50dc57b1622 0x29261d184590b0a 0x16bc22985ed0f45 0x124c24382b70746)) (q (w 0x116452f47a389aa 0x135c1ed87a314af 0x6f429387371326 0x121c24989250f5e) (w 0x255c26a886708f2 0x124c25a492590d2 0x1ec265852112af 0x14844ab86dc94b7))) (q (q (w 0x148652d843d07e6 0x6f44f387af1492 0x1cdc29284430bda 0x24942a28a971276) (w 0x21c401c88691436 0x1092292c02d10ca 0x109632186490c3a 0x1b742c283ff0f45)) (q (w 0x135424985ed084a 0x109626a84871406 0x165c23c848f13f9 0xe943848559096a) (w 0x2e122cbc439087a 0x1b7426b80ab0936 0xf6c1f783f310ce 0x16cc2ee85710b2e)))))) (q (q (q (q (q (w 0x21ac29483c90e5a 0x1cdc2f685e710c6 0x2ccc346893b0f1a 0x21b43ce87470f42) (w 0x21d4212886f1436 0x165e205802d10ca 0x165c0de85210f5d 0x148601688650bda)) (q (w 0x14842cbc9e71491 0x286c212854510ee 0x1486016886510ea 0x151429084530b2d) (w 0xb44328a1b084a 0xe4434852510ea 0x178a290c87110ea 0x1b4c58a45258452))) (q (q (w 0x9a432d45978c32 0x17245a4872d8bc2 0x25342fe83a305aa 0x8c432384250a8a) (w 0x186432185851622 0xe443a85210b2e 0x1096016886510e2 0x8e36e80230add)) (q (w 0xee434c8ae9087d 0x86c2438a028a43 0xebc58145978e62 0x1e2a4fec39d124b) (w 0x10e23d1c7a307e2 0xebc2f6843f021a 0x135424987a308b2 0xf420586f8821b)))) (q (q (q (w 0x1b741d1801901ca 0x32424382eb05da 0x17f42fd885f053a 0x195c30186371582) (w 0x299c2d986910ca2 0x18cc417886310d6 0x2b444d5879d0d12 0x130c25e84430bda)) (q (w 0x1cdc2a285270a52 0x21942cb810d1276 0x10642c8440b805a 0x118452d8a67087a) (w 0x18cc20581bd0f5e 0xb4432810d0b2e 0x2444581440b90ee 0x102c1ce8459075e))) (q (q (w 0x4360168865021a 0xef42468023087d 0x150c35989770746 0xb5c1604023868a) (w 0xe40868868877b 0x2ffa086c42510e2 0x219c04387ad0b92 0x121c24784930746)) (q (w 0x1d044ad87090976 0x10e402986170a4e 0x102e0168865087e 0x17242a2894d0745) (w 0xee453382b7091b 0x18cc01688650816 0x25343988544856f 0x114c1d1878b090e))))) (q (q (q (q (w 0xade0168865056e 0x8e2df802314cd 0x10fc2658493146d 0xee42468a668817) (w 0x1ebc23080230816 0xadc0dd81bd0fa6 0x8e01688650c66 0x1d044ad87090971)) (q (w 0x10e402986170a4e 0x8c22c83af087e 0x2f1a15bc02d10ca 0x1e4421f440b8b7e) (w 0x8c15b83af08b2 0x21944388425021a 0x8e01c8869005a 0x292201cc6cd055d))) (q (q (w 0x15ec399410d88a6 0x15642b88b12856f 0x10fc21e83a507de 0x18e42218932884b) (w 0x15bc2bf873a891b 0x27fa2c8c3b90e66 0x263c4a8845308b2 0x21a401184f110ce)) (q (w 0x1232348c02d10ca 0x15c443a821b0c0a 0x2922246c733056e 0x139c27283ef090a) (w 0x109403481850246 0x1d7c1e58a4a884b 0x109443a86050c72 0x1dbc3a3852b0886)))) (q (q (q (w 0x1e7439b87810d1a 0x14f449d87a115a2 0x218c435848d10da 0x13c4433850309fe) (w 0x21bc43b88690046 0x21d2246c02d10ca 0x4322c8c2b70b22 0xeb2086c4250992)) (q (w 0x43443a86050986 0x1e74346876f0e8e 0x21b429e87a115a2 0x218c435848d0b22) (w 0x13c4433850309fe 0xb443288690046 0x1a442a4886f10ee 0x43643b887310e2))) (q (q (w 0x27021d6c23b0b3d 0x12441d1808708b2 0xfbc2728871090a 0x434409814309ce) (w 0xb443285070fe6 0x8c43b84f110ce 0x1dbc327410d90d2 0x21bc29e8ad10eae)) (q (w 0x1fcc0a184e707f6 0x8c27888670a0e 0x1096016886510d2 0x13c443383dd0219) (w 0x436434802310ee 0x1102246c49517b1 0x86c1dc83ff0b5a 0x60c5988660892b))))))) (q (q (q (q (q (q (w 0x254c06e84a70b42 0x1e1c25c8af7175e 0x1d044ad86bb0882 0x219408688670772) (w 0x125c57f464f805a 0x193c265843508ee 0x219410d84950dba 0x2e7c36e4495805a)) (q (w 0x204c043844107fe 0xb443283b9092a 0x12e40618730892b 0x219424a864f8772) (w 0x15542954495805a 0x21a40168865092a 0x1a645a68520892b 0x1cdc5fb852b0886))) (q (q (w 0x15bc2b2893b044e 0x13cc3f984950a92 0x8c086886910ce 0x125601688650772) (w 0x177c290c2230ad9 0x16fc32f8bf70afe 0x198625387308aab 0x114c2ec83a30cc6)) (q (w 0x2ecc1138bf70436 0x15542a4856f0aca 0x13cc3f9810d092a 0xee4434802310ce) (w 0x92a24ac02d10ca 0x21542d485ab07fe 0x1a122dcc5bf0b72 0x15643b3847f0036)))) (q (q (q (w 0x16f45d0823b0ab6 0x177412b88610ae2 0x17242cc859f10aa 0x218c21c8b0307b6) (w 0x219c277864d105e 0x32a00dc86f0a7a 0xa740488aab027e 0x2424480d10c06)) (q (w 0x10f43d685ef0bea 0xf6c26984cf012a 0x1c642cc83a3089e 0x177435c85b30b92) (w 0xeec2ac85710796 0x110c00d83a5075e 0x1d5c3b787470a56 0x1e7439b868d1666))) (q (q (w 0x14f449d87a115a2 0x151c43885b910de 0x218c435849510da 0x1fcc43984ed09de) (w 0x434434886709e6 0x32e01688650046 0x110443a83ff0c2d 0x2ebc2aa85ad16c6)) (q (w 0x34643483b90436 0x3442a385b910e1 0x21a443384f30fe6 0x34601688650046) (w 0x9c10782fd0c8d 0x12e42538953044e 0x15bc2b28591175e 0xbf61dc87310bd2))))) (q (q (q (q (w 0x189411886d30ba9 0x61c0368bfa892b 0x3d458c881309a6 0x131c3e984b901ba) (w 0xe8c24a88750986 0x118422984590f5e 0x219c27987f30036 0x2e2a00dc86f0a7a)) (q (w 0x2cb431a85ef099e 0xf3438087530eca 0x21c400d83a50ab2 0x2ccc3ab876f0e8e) (w 0x1e84568879d0d1a 0x152417e886d0a7a 0x21ac06580d110de 0x1934016886510c6))) (q (q (w 0x21cc27684ef021a 0x6e434802310ce 0x17ca065cb2b0a55 0xe845a340d18c06) (w 0x1256194864885fb 0x8437245558b06 0x139c220804f0dba 0xee44a883fb0922)) (q (w 0x11022c8c02d10ca 0xfbc4d086dd009e 0x193c25c83a3004e 0x15bc10d83d50992) (w 0xee42c885490e66 0x164601688650036 0x204a1d8c3b117b5 0x48c3d68185029e)))) (q (q (q (w 0xfec5e245ad80d2 0x43400d802d10ca 0x5b22eac5910a8e 0x5b230bc92314b2) (w 0x10741d1416d93a6 0x180c1e786590d23 0x11e426f85ef0882 0x16b430b84c902da)) (q (w 0x43429e87571472 0x1e843468ad10ede 0x164443685d510de 0xb4432801b10e6) (w 0x5b630983468037 0x13544388b910b71 0x21a4011802d10ca 0x25fa1a3c10d0036))) (q (q (w 0x2fdc1a2858908b2 0x16fc516865f0bee 0xd1627987f30b72 0x21921a3c34710cd) (w 0x6c438802d0b2e 0x172458a8a668993 0x15144a689fd0746 0x14ac221887109ab)) (q (w 0x219426487a1130a 0x21a4086801b005a 0x7cc2e94347868e 0xc0c2fb820f0cb2) (w 0xc1ea8a9f0e66 0x121c20b84090746 0x1a40c88b168993 0x12e406e84c90882)))))) (q (q (q (q (q (w 0x5b41dc821b0e62 0xb4432810d0036 0x1864118856a82db 0x6c2cb816c8437) (w 0x13520b6c02d10ca 0x2c7c43883451406 0x21d4263816d0fa6 0x43401688650436)) (q (w 0x219c27987f30036 0x4361a388690046 0x6e08683dd0035 0x13c443383b90e99) (w 0x2194434801b0046 0x312086c877005a 0x21cc086886d084a 0x316434801b10ee))) (q (q (w 0x1ebc062846110e1 0x6c0168865037a 0x10cc38340c590d2 0xe8c24584e113a6) (w 0x2c12086c45508b6 0x1b720b6c4cb010e 0x10f421f83fd0776 0x1fcc062848d02da)) (q (w 0x21dc27888670a0e 0x2194434801b0046 0x4343d7416d805a 0x123400d81bb0fa6) (w 0x219428387f3018a 0x21dc2788867005a 0x6f40b6802310d2 0x2fda062c8690036)))) (q (q (q (w 0x43605280a30456 0x5b652c805f02ea 0x106420d810d0cbd 0xeec36e88310746) (w 0x10f421f816d075e 0x11840dd87d3032a 0x219c27987f310e2 0xb44328023018a)) (q (w 0x21943c888690036 0x1ebc434801b005a 0x8e434801b037a 0x3b4062c3fd0db9) (w 0x50c0c9851f09ce 0x18440ca83850352 0x21940dd87d30e26 0x21a400d8023005a))) (q (q (w 0x2194434801b0f22 0x6c0da87f3005a 0x18144d2401b90d2 0x43607781188047) (w 0xcfa0b6c5e70f0d 0x2e8c58e421b932e 0x6e00d802d10ca 0x191a016c6cb0565)) (q (w 0x19cc434422b8c4e 0xd1e3f8801a868b 0xd121eec0e31545 0x188432d441b8a5e) (w 0x106e20d801a884b 0x281c31285d90cb1 0x116e38a875c88ab 0x281c31284550c85))))) (q (q (q (q (w 0x21c420d8b5308ab 0x6e00d8345068e 0x13621a2c68f067d 0x150c4a943478252) (w 0x9c06181e08837 0x132e1dd84b88993 0x129416780ad0199 0x136410e825b0216)) (q (w 0xe341c7816502c6 0x1cdc37a86a51326 0x20d2056c3570e82 0x10dc27540cd827e) (w 0x42e0a784910976 0x16c209fc31b1119 0x137c22041638a86 0x3320b2ca690776))) (q (q (w 0xfec43f40cd8282 0x4ac097868484b7 0xc5c1b1838c859f 0xe341688654886f) (w 0x4c434142d186c6 0xc541c644a5825a 0x119c4e444bb86a6 0x34005883489ab)) (q (w 0x147e13b856c89bf 0x205226fc00709bd 0x224220456b8706 0x164616b865c8b13) (w 0x165e27380c709c1 0x1e4a2d6c2050acd 0x23c21f45b98b66 0x175620b84088ba7)))) (q (q (q (w 0x1e8229ac45f0a69 0x2ec0bc46118ce6 0x9ac32f461382ea 0x89c108461784d2) (w 0x2df42a18b6c8d4b 0x1aee13485e08d73 0x5c40b9826d00cd 0x49c28b81848e0f)) (q (w 0x1c4e2488a608e13 0x138238cc4cb1449 0x10fa39dc3a3090a 0x211203fc3bb00fe) (w 0x13923a0c0ff020a 0x1d3624887138e26 0x211425a80bf09d5 0x289425883bb12d2))) (q (q (w 0x13ae4b48a2513a6 0x13ac1fe87131089 0x289425883bb12d2 0x1c4e15485f089d7) (w 0x10f43b2c0891475 0x21144ba83a307e6 0x12442a983bb075e 0x28944b484eb090a)) (q (w 0xff42f688448f0f 0x280c51289690872 0x12142488a250f0e 0x1c623c3c96909d6) (w 0x1e1c41347198042 0x1c643b288448f0f 0x1ad438547198882 0x17bc50082ee8e17)))))))) (q (q (q (q (q (q (q (w 0x190c3248603060e 0x9a4108827e8ecb 0x208a3c5c37503e6 0x1e4651287870e62) (w 0x1e1c41183b90e31 0x25a43c88491144a 0xe8c26485228e33 0x289c1f783fd0a92)) (q (w 0x123c24284b90e32 0x208c1dc89690f22 0x12e238cca250f0e 0x28ea3c3c4b10992) (w 0xa2c4f5479186f6 0x295c4b9479383e6 0x13c27347a38872 0x110401087ad908a))) (q (q (w 0x114c47147af8972 0x13ac24283a3144a 0x1fc638c851312d2 0x1fc42f687ad0879) (w 0x25a42758491144a 0x1eb41d787ae8f5b 0x25a42758491144a 0xc4c32488e68f5b)) (q (w 0x1ddc36d82ed060e 0x1e4444b82a90bea 0x258c51788e508f2 0x28c406e8491108a) (w 0x27841ea84b90e82 0xebc3c38a9f13b2 0xff424283ef0746 0x123c38c8513144a)))) (q (q (q (w 0x1eb4513896909d6 0x1eb41fe88450bda 0x25a42758491144a 0x1c6620b847289d7) (w 0xb023a0c0c103c9 0x18042fd879185b2 0x17562ea843e8f5b 0x18023d7c5b70ca5)) (q (w 0xb6430047f1891e 0x18023f9c48f0bf6 0x1fce24787f30582 0x83a417c38309d5) (w 0x21162b2856f044e 0x219a42ac3b90971 0x6c41c74861905e 0x143c434486b86ae))) (q (q (w 0x284a430c82f10c2 0x20bc434486d82a2 0x21c61ea864890df 0x21de2d889790b51) (w 0x21bc288882f10c9 0x24ce07e87d09247 0x13aa4a9c3b90add 0x6442754087810e)) (q (w 0x42c04389228323 0x644275892310c2 0x46c24280da810f 0xc1c18687d11726) (w 0x42c0da8a048217 0x79c0f887f30e42 0x42e41a88390e9e 0x20bc085816510c9))))) (q (q (q (q (w 0xdf41c0886f0a22 0x64c0a881430246 0x42e275808710c2 0x1b741fe815109cd) (w 0xed41d141658202 0x42c0b288648323 0x1444430882f09d6 0x3f40c9410b90de)) (q (w 0x13ac043810b029e 0xee4422408790c2 0x53e29e85ee8217 0x596043818b09d5) (w 0x21e043818d09d5 0xbaa275c76f0be5 0x124406246dd8552 0x132c43384b509ce))) (q (q (w 0x20bc04388690a1e 0x192447c408782ca 0x2822062c3070626 0x12e20b2c3990a96) (w 0x21c491482f87a2 0x8c416d832a810f 0x25c449248618c8e 0x1dbc2fa4869873a)) (q (w 0xeae22183aa90df 0x13921d9c3b31485 0x15ec2b3492396d2 0x25a629e88d2924b) (w 0x17724b9c53d0be1 0x10642d849758b0a 0x4943fd49778b56 0x201a4bcc8931036)))) (q (q (q (w 0x263e44f8827024a 0xe8a4cbc5c30b55 0x90c4bb89a593ce 0x191c16a88590f3e) (w 0x17f42fd80c90462 0x270633689088487 0x44c29b80870035 0xf541bd882f0656)) (q (w 0x191c16a879f0486 0x17ec06486430462 0x291433342438bfa 0x1a0c36349c986b2) (w 0x1c390423d847a 0x1c41c49d98016 0x1ba24f0c00d0016 0x279e00680070016))) (q (q (w 0x159a4fec5430add 0x172c3c94a058a86 0x9042e385aa9427 0x18ae32f862a9437) (w 0x289627884f31019 0x289e46c84c70fb9 0x1fda517ca070bc5 0x177a518c89709e6)) (q (w 0xf8c2144a378b7e 0xe945b0872e9473 0x141c46d472f89ae 0x231a512ca250ffa) (w 0x14f44424a3b949a 0x27c651289f09487 0x289625a8af7020d 0x2916232846b0745)))))) (q (q (q (q (q (w 0x139a524c241132d 0x29362008a4b8296 0x46252cc3a108e5 0x19845014a5b806e) (w 0x16fc5b98a2c8cc3 0x29862bd85de94bf 0x204a35dc5cb0d75 0x29a62e58bc70516)) (q (w 0x1014002815909c9 0x158413f80530126 0xdb4131899713e6 0x197c13485df06e6) (w 0x18943c984a708c6 0x172c4098659140e 0x1e8438a842c8f27 0x1e1a4f9c51507c6))) (q (q (w 0x10a413f805b074a 0x1e844f9871500d2 0x56c201851507c6 0x1e4c4128407103a) (w 0x196425386251376 0x98c2218a0708c6 0x206c1b6837304da 0x172c32f82691026)) (q (w 0xc3409087cc80b7 0xdfc00188150076 0x139c2cb80db02b2 0x207418381f303ee) (w 0x26141c6852909e6 0xe8433387a10dea 0x11cc0ea87190ce6 0x204c02d8087103e)))) (q (q (q (w 0x6c41b683510886 0x197c1b987ed0f52 0x27aa02dc5cb14d2 0x114c1a586590cc2) (w 0x14a40568a9683ab 0x16a056c4f30252 0x197c13481f303aa 0x2b202dc5cb14d2)) (q (w 0x19cc0da8821101e 0x139402b8158815b 0x1f3441881d589c2 0x177c2b880cb098e) (w 0x196425386031056 0x19cc056881d0696 0x21c40f83a3036a 0x1fb402d846f08ce))) (q (q (w 0xdb41b98269102e 0x172c2218a690cbe 0x189c1b5865a80b7 0x32e19785f4815b) (w 0x74a1b5c6270c85 0x281c297440386de 0x1ac635885f08cc3 0x27741e78b7f17d9)) (q (w 0x159c2e488230746 0x207c33985df0bc6 0x20a42a48661010e 0x186431282250452) (w 0x2dec11886490c06 0x1e4e56a89e70b0e 0x208c15489dd0d61 0x8941918567102a))))) (q (q (q (q (w 0x161c5bd86490a92 0x205c30c88290c06 0x146c04386730f26 0x189411846b18462) (w 0x1ac440f86610f27 0x203e16d865c8d63 0x16fc32d4a698c4e 0x189c534864694e7)) (q (w 0x1ac635889e71507 0x2072543c6270cb1 0xf8c26d4ab987c6 0x2afe23683a2957b) (w 0x125c5d780050781 0x2b5e1b8865c9583 0x90c2fe82f30c8d 0x2c2c12142f38b42))) (q (q (w 0x13c440e4adf8a86 0xb04004887695c7 0x279c103c207040a 0x17ec300861d0f2e) (w 0xd440bb4ae98a86 0x81c2b34aef8fda 0x99c3cb89e70afe 0x150c5be85b10d72)) (q (w 0x2bfe0648850840f 0x2bfc582c3bf0dd1 0x124c3744b0b80b2 0x2c2c3008b17877e) (w 0x2c12585c54300b2 0x2b34200848b10a2 0x2c2c4bb83b50746 0x13f457748518a86)))) (q (q (q (w 0x24ec3c686510ca6 0x20b430184ab0cd2 0x15c243894d0bf6 0x20742028515009a) (w 0x16cc1da83a310a2 0x150c58585ab12ee 0x214641583b91036 0x25342fd8623040d)) (q (w 0x150c1d08acd090e 0x16c41238812840f 0x2ca2577c54310a2 0xefc58b820717c6) (w 0x2bbc4288b7d0a86 0xac5744207876a 0x99c4f385830ace 0x2146103854316fa))) (q (q (w 0x105c20c873d104d 0x186c1d1897710a2 0xed42a182070c3a 0x2c5c2fd4851962e) (w 0x16c2428c54310a2 0x214412285ab05e6 0x1922179c543040e 0xe8c2c0852305ea)) (q (w 0x9144bb82f30c36 0x214415a8b0d13ce 0x2c02179c543040e 0x25dc1d1858106f6) (w 0x186c30e82c10f2e 0x214400480030a86 0xbcc12182f3040e 0x642179c2070a86))))))) (q (q (q (q (q (q (w 0xbcc56682f592ee 0x14bc04347978a86 0x91458489e695d3 0xbcc2fe861d0f2e) (w 0x81e2a1820710a2 0xbce2e0857d0745 0xbcc2c9839d0d71 0x17f4566861d0c42)) (q (w 0x2df442289e7056a 0xc02c8247048a 0x24c42a1856f044e 0x150c2b78787040e) (w 0x124c3004245840e 0x16e02d85e0856b 0x9142d585bf104d 0xdec16046b98a86))) (q (q (w 0x17f440981f70416 0x89c2c9839f0c62 0x7dc10389310ade 0x16ac35c89770bae) (w 0x2692105c543048a 0x81c498820b0b02 0x82e2a1824512ee 0xbcc4f386231781)) (q (w 0x15bc113820b132e 0x9142d582071262 0xae4566420b8a86 0x89c4cb82f313ce) (w 0x16ac10389310ade 0x188e1058543048a 0x106e1cf861b0835 0x2ca435cc5810745)))) (q (q (q (w 0x17ec4f385c70836 0x15bc11380c90572 0x25dc2d582071262 0x188c1058543048a) (w 0x279c2e386308417 0x7dc31085d68837 0x2b341d185810836 0x25dc311820b0bfa)) (q (w 0x15bc11382450b56 0x81e2a182071262 0x12e2105c05702bd 0x19cc4ce42278606) (w 0x19cc1868b44848b 0x1d2449f43038376 0xf542c9441b8a7a 0x1d2626387cc8c47))) (q (q (w 0xb642fc80c90585 0xe7c1d084748587 0x12c41e8878e8bf3 0x30417f879087a3) (w 0x2b3424384b50bf6 0x1e5e2c389f88f23 0x207a409c19715a5 0x21464b587a9037a)) (q (w 0x16ba4b5c5c50cbd 0x4824cec417083a 0x14cc44049a581a6 0xb6c0c7816e93f3) (w 0x63e06989a50232 0x3cc07680f11069 0x3ce3368be681db 0x2162569c5171649))))) (q (q (q (q (w 0x11644ba4859801a 0x1e26334878888b3 0x2b824bac5151561 0x146436f4ab18a2e) (w 0x259628b89648dbf 0x184221bc669086d 0x77c0b246118a26 0x2b861cb8b8482cb)) (q (w 0x8f22bbc5510aed 0x7cc3cb423d83b6 0x63e0df818e8f2f 0x27ea0dfc6691529) (w 0x19b416849fb8cda 0x26f62a689bc85a3 0x27ba54ac5151535 0x19b44e449ef8cda))) (q (q (w 0x19f434a80749393 0x2b3431885fc80eb 0xc00281588c63 0x2a6e52285308d2b) (w 0x139a577c53d0ab5 0x99c1264b0187f6 0x12e2582c5a500b2 0x148c2c94b0b8782)) (q (w 0x1641254b0d8ace 0x1ba258bc5ab0b52 0x175a58cc08d0112 0x1d4258dc5ab12ee) (w 0x1d46003800b001a 0x16a592c3e30b3d 0x129c25a405b8b96 0x2cae05f81069653)))) (q (q (q (w 0x1792596c485080d 0x79a597c5cb0c56 0x2cc6003800b001a 0x18ba59dc00d03c1) (w 0x94c5f5462f894e 0x1b9e35b86e6968f 0x139a5a6c48f15ed 0x2c8c323414d829a)) (q (w 0x18ae315865a9647 0x17c25a9c6250c8d 0x9ac2d54b618ede 0x1e6c3c44b639636) (w 0x81c412479b8cd2 0xaa417642079052 0x2db61c187d296d7 0x1f42499c1011265))) (q (q (w 0x2dce003800b001a 0x1da2550caa10cb9 0x2dfe006800b000e 0x2e0e006800703c5) (w 0x3400580071079 0x2e2e2c38648970b 0x25945c8c1250ff9 0x15ec5524b93830a)) (q (w 0x2e460998b90972b 0x2a5a5ccc66f1289 0x225c3eb866f098e 0x1c4c84b9b810e) (w 0x19a5cec00b001a 0x2e860bc81730096 0x1fb25d1c66f128d 0x206a5d2c1290266)))))) (q (q (q (q (q (w 0x1fda5d3c5150a2e 0x68c3dd4ba9824e 0x1c38d4bab833e 0x27625d6c00b001a) (w 0x123c27249d9801a 0x2b6628c8ad89763 0xe325dac7410969 0x78a5dbc30d0342)) (q (w 0x41a5dfc0ef01f2 0x240018327063e 0x91431389ca9783 0x2ac63958ab0978b) (w 0x241a14cc2290531 0x241604bcb8ce2 0x2d161878b4497a3 0x2f5619383291709))) (q (q (w 0x9c6138826b0149 0x21225ecc4ff0e01 0x13fc381484986c6 0x10042d84bdb8a06) (w 0x2b262618ac897bf 0x80a5ecc50317b1 0x2bc1594be38032 0x24b6301892c97cf)) (q (w 0x166a5f4c069087d 0xfec2cb4bf58eb6 0x2bee1fd8afa97ef 0x19d25fcc49b0905) (w 0x15ec3224bfb825e 0x16ee35a85ba8c8b 0x199a35ac46f0bc1 0x6a45af4345868a)))) (q (q (q (w 0xfc42d74bfd8a26 0x39c33a4bff8b82 0x300e11b827e9803 0x144c09984f10dad) (w 0x15fc51b4c058cd6 0x30262e5865e980f 0x1852605c0691805 0x1afc33f4c0d893e)) (q (w 0x2cf63018b3c981f 0x1972608c6031459 0x257436f4c138c32 0x15741e3857892bb) (w 0x4ac5fd43c78ab6 0x30022bcc67f0abb 0x17241d14bfb81ca 0x30563128a029803))) (q (q (w 0x30362f88c0d0be9 0x7ac0fc86090be1 0x187c32e4c178e86 0x306e2df85e09833) (w 0x178a5a1c46f1685 0x1542734c1d88ba 0x9ac2d74c1f8b62 0x17345eb4c2184c2)) (q (w 0x2afa2e6c5e10bc6 0x2afe2e6846788ce 0x308e16f82db0cb5 0x291a612cae70695) (w 0x2d9c2de4a4788da 0x104620885bc96cf 0x309e2be846d0bc5 0x14ca614c755078d))))) (q (q (q (q (w 0xc3c3fa4c2b83a2 0xace54682b2985b 0x2a3648784f111b1 0x4f633e86a10279) (w 0x19f626f85871111 0xace0ee80b30565 0xc2c350c2850721 0xda63738368985f)) (q (w 0x13c432a46e78592 0x30ce184867e9863 0x4f603880730279 0x162e1d1858b0c91) (w 0x30d6137826914c1 0x2d5a61bc5830ad9 0x4fc3ea4b5789e2 0x2c5c1413f942a))) (q (q (w 0x189c1938646942b 0x182e2b8860a9707 0x36a61cc4010b5d 0x1ee205dc0bb0956) (w 0x20b206dc7c909e2 0x49c46a4ae395c6 0x19d43b04c3b900e 0x14142808702987b)) (q (w 0x20541878b5e8a03 0x15ec32445059056 0x31063468708987f 0x194432a841316f1) (w 0x26e420684da8ca3 0x2de62778ad1128a 0x2f6a621c06302e9 0xb6442c4c459092)))) (q (q (q (w 0x31260998878988f 0x310a625c06502e1 0x184c1054c4386e6 0xdc40b946138842) (w 0xc845f84c4d81a6 0x3ae34d80ea8643 0x2b6234dc0d30235 0x28a5f8c393072a)) (q (w 0x184c0ba4c4f80be 0x31461548aea8c27 0x314e0da81bd0f4d 0x4e626d813909b1) (w 0x3156193861d0c8d 0x202a62bc0410d05 0xc3c4644c2d985a 0xc3c3a84c5990fa))) (q (q (w 0x343a74c5b89be 0x278262ec00b000e 0x217262fc37306e2 0x1cd2630c3270652) (w 0x318e0058007001a 0x213c47688b31295 0xddc136817098cb 0x1e563ca865484db)) (q (w 0x1cf209bc1370d05 0x4d409b4c678e32 0x162e124858a826f 0x25d2274c47909d1) (w 0x98450a497589e6 0x1fda634c22d04c3 0x10824bac89d12ea 0x20b204dc09f0136))))))))) (q (q (q (q (q (q (q (q (w 0x1e9a635c8a512ca 0x1f32636c7b3024a 0x2102637c1a90376 0x31c6006800b000e) (w 0x31ce3eb84c71145 0x6e60d381b90f99 0x6e43d481a30f49 0x21de1fd88768373)) (q (w 0x2c5a63ac8591369 0x31ac46d4c778b7e 0x229409988da98d7 0x31ee20c85e098f3) (w 0x11ea030c06102ed 0x1c59d447b87fe 0x28c444a4b3b8016 0x18b6594862c9463))) (q (q (w 0x2ca63fb81271129 0x1ff212fc40104bd 0x16c263ecab31242 0x10741384c7f83c6) (w 0x228a138c5d10b9e 0xb8c05d45cf9736 0x23e0478b188177 0x317a171c0f51265)) (q (w 0x145451c45d186de 0x14462888ac89267 0x2faa51cc1f7165d 0x76c5a34ac983b6) (w 0x16ee2a785ba9633 0x2d9a597c1cb0a65 0x19bc49a4b478a9e 0x144e28986d6926b)))) (q (q (q (w 0xa7a36bc67317f9 0x19ac5ab429f83ba 0x257628c895c96af 0x30c2288c66f0a21) (w 0x145455e466f8cd6 0x2d163388b44957b 0x2d5a55fc293157d 0xdcc604450f8a1e)) (q (w 0x4e628a813896af 0x285252cc39f14b1 0x65c4034b6784ce 0x4a44684b9b904e) (w 0x401c4beb9006 0x2e6e5cd87e68073 0x10f25fec3a516dd 0xcf213ac5af04ea))) (q (q (w 0x317e1af8c31824a 0x2072640c4f311b1 0x2c6a641cba51722 0x3fc4d84c8583c6) (w 0x32260dd87d6990f 0xe8a645c37f0035 0x271a4d0c3af1342 0x91c5ef49c780f6)) (q (w 0x323624385fe97bf 0x1fb2647c1cb02dd 0x206a648c1b50352 0x6a44114c938352) (w 0x325e0d486e8992b 0x315a64cc0370145 0x21d262bc1eb0026 0xe7c5854c9b86fe))))) (q (q (q (q (w 0x1643cc4b0b892e 0x2c2e58584b48f33 0xe8a350c3190d41 0xaf415a49899312) (w 0x288c1318a38856b 0x288c31842bd98ee 0x79c0f181f103ca 0xe7420c8a668c63)) (q (w 0x2be220ccb030872 0x1bac4a04af987b6 0xe945e449419276 0x31de24881489793) (w 0xa1a16cc2d90b21 0x75c5d045918632 0x327616d83749743 0x327e0de81bb0f49))) (q (q (w 0x1d3a650c461138d 0x146445d474f836a 0x23125d3cba7103a 0x20f2651c8270a32) (w 0x138228cc6e90a32 0x145c4134ca58802 0x187c646451791aa 0x329e029843e991b)) (q (w 0x2c72654cb9702b9 0x29bc2704cab8492 0x52c1b9806094df 0x26cc0e980d90016) (w 0x1382030c00914ba 0x12143c74cad87ee 0x12d41a88b68995f 0x32c60a88ab696d3)))) (q (q (q (w 0x55e1fb815709cd 0x193c3c381e712a5 0x10fc029864f8772 0x32b665684069967) (w 0x1456432851510cd 0x572433cca5080d 0x9c2b74ca5890a 0x146265ac6e5077e)) (q (w 0x12d42728867017e 0x118c503848515ee 0x14665748ca3010e 0x329428c8a6f15d1) (w 0x146628c808715d2 0x21c574845d0a2d 0x83a28bc519174e 0xf644f48277003e))) (q (q (w 0x7e2be85e30ada 0x139228ac3830a29 0x65429b45198312 0x145c28c84b494df) (w 0xe8424584068a33 0x2e9e0f78c848917 0x2e9a28ac5150a2d 0x6444884ba783ce)) (q (w 0x8c453d85fc9223 0x14cc0434a7b8c8e 0x328e0e38532990b 0x2cfc65bc4870f1d) (w 0x18a419586489973 0x32ee5888b090af6 0x32f630c88611825 0xba65fc3cf0961)))))) (q (q (q (q (q (w 0x70c299402f8706 0x330e2df8af09983 0x1464273848514d5 0x145c642818b031a) (w 0xba0c5c515010e 0x115c22885170cca 0xbe57480870316 0x240c4658abd11b5)) (q (w 0x62e0178504810f 0x114601280210971 0x14160d2819b0f4d 0x1456017813309b1) (w 0x145228bc06f0f91 0x207a28cc9210e56 0x6e60dc87df1756 0x2382332cc931179))) (q (q (w 0x6f43db4ae98352 0x6a440e47b7917a 0x2ba657488249757 0x321640e819b0ff9) (w 0x2a5a649c1a10f95 0xe0c00d4cc5805e 0x38c48d4cc7805e 0x27ba48dc02f176e)) (q (w 0x187458849ef805e 0x332e23c8a9c9993 0x327c3ef81b70f75 0x33363958abc993f) (w 0x285a645c02f1915 0x2b4454b86d71356 0x2eac4664a17805e 0x2c8e1838b22952f)))) (q (q (q (w 0x86e099821b0a29 0x12e24d9c5871365 0x7f41774bab8322 0x30417b43118622) (w 0x190c2af85fa85ef 0x2c862288b20999f 0x2322649c19b1925 0x19c446c4cd18ce2)) (q (w 0x258e1db896299a7 0x207a49dc02f1275 0x324664887ff0336 0x12d43d680c10c01) (w 0x309e1488c2699ab 0x19fa086c0cf0219 0x2e9419e4cd7862e 0x2476017891c99b3))) (q (q (w 0x336e3368671121d 0x1fb25afc02f16bd 0x324e64987cd035a 0x61266ec66d11b5) (w 0x2782666c02f199a 0x286266fc293052a 0x11e43974a1988f2 0x1cbe01784b50972)) (q (w 0xdec00dc02f0035 0x8161028c3699c3 0x8361df820d0add 0x8261df82090ad9) (w 0x2d123cec02f0f39 0xdec4324b45805e 0x1fb40d887a8986f 0x239c0d4882a99c7))))) (q (q (q (q (w 0x22040d4881499cb 0x2a660178a9899cf 0x197a55ccab91049 0x18641184ce98b7e) (w 0x31d65988c7499d7 0x338a676c5870bb9 0x28ec46445058a0a 0x338e0fd827e9477)) (q (w 0x61c177828100d2 0x1bd44ad86db0722 0xbc0c14cef805e 0x61e01781868307) (w 0x149a295c02f0a55 0xbc0c24527805e 0x136e01784da830b 0x135a26cc02f09b1))) (q (q (w 0xbc29444d7805e 0x137601784dc8a53 0x10ba216c02f0859 0xbc215442f805e) (w 0x10a601784288857 0x27b2218c02f0861 0xbc49349ed805e 0x2a8e0178aa2924f)) (q (w 0x2a4a394c02f0e51 0xbc0df4a93805e 0x2ace0178ab2837f 0x199a57ac02f15e9) (w 0xbc5684667805e 0x1e8601787a095a3 0x2bb249fc02f127d 0xbc5724aed805e)))) (q (q (q (w 0x251e017894695cb 0xd1a4e4c02f1391 0xbc20d4347805e 0x2fb60178bec8837) (w 0xc0a49ac02f1269 0xbc4a24303805e 0x204e0178812928b 0x2e4a56dc02f15b5)) (q (w 0xbc3cd4b93805e 0x2bae0178aea8f37 0x2e625d1c02f1745 0xbc5bc4b99805e) (w 0xd16017834496f3 0xf721a6c02f0699 0xbc62843dd805e 0x31f60178c7c98a3))) (q (q (w 0x2b3a4a7c02f129d 0xbc4a04acf805e 0x250662087a0805f 0x1962620c66d1219) (w 0x33ce3128cf18da6 0x310422ac4550a5d 0x33d633688fa9883 0x178267bc66d1195)) (q (w 0x20b2610c5c31842 0x293c65c4cf98cda 0x32e66208661073e 0x1f2267dc66d1205) (w 0x48c39f4cfd8cda 0x1aa44dc84d899ff 0x60c4908ba889b3 0x340603781869753))))))) (q (q (q (q (q (q (w 0x6a681c3ef0d31 0x11443274d0584fe 0x341e4ad8d0088a3 0x5c25fecbfd085d) (w 0x2b2c26e4d0980be 0x12fc26287029a17 0x2f4a687c2cf1a1b 0x11d2688c9651232)) (q (w 0x612689c65f1586 0x21ae092886b1232 0x1c8268ac07b087d 0x1614364472187fa) (w 0xb0a364c6490c8e 0xb0e323830506f2 0xc161d1862913b1 0x345e22284ef0a51))) (q (q (w 0x61268cc9c5085d 0x37c3424d1b824a 0x347e14887c49a3b 0x348624e80b50df1) (w 0x2c42691c5850bc5 0x9ac5564d258c4a 0x170c5304d278e7a 0x20a41c188729a53)) (q (w 0x256c3334d2b8352 0x34be0ca85329a5b 0x199a627c07b189d 0x34bc4724d318dea) (w 0x5040b84d2b9a56 0x54c2734d3380be 0x17562ea844082a7 0x2dde2fa8b7709b9)))) (q (q (q (w 0x137269ac6b11055 0x30f42de472b8e56 0x1c5c4ad8184987b 0x2cc1d4823c9a6f) (w 0x244c554804504ae 0x2c942cc85f50ab2 0x1d5c3b7874709ba 0x14f438787111372)) (q (w 0x331c67c470f87c6 0xf8c387842d00de 0x33dc2378cfd0886 0x121466e847919ea) (w 0x1e3c25386430ae2 0x117465c85e717ba 0x336c12289c1140e 0x1c3c5788cfa8e1f))) (q (q (w 0x1e3c24284a70da6 0x32e42f38bdd0a8e 0x281c22e846319b6 0x3402387c2451382) (w 0x33e2388c06f1a32 0x3741d28711031a 0x1c3c5a784b50962 0x336c65c85e7032a)) (q (w 0x33dc2378cfd0886 0x14cc12289c108ba 0x916122852f048a 0x6a387c6731739) (w 0x2f1438789c18516 0x26fc32486470b0e 0x293c4e54cdb848a 0x190c5e2870e99bb))))) (q (q (q (q (w 0x91422c85850b96 0x1724611870e88b3 0x293c11484590746 0x1cb466e8cdb048a) (w 0xe8c2e485dd0c82 0x914527822908b2 0x116666e8cdb1406 0x178c2f085851801)) (q (w 0x91466e8a0308b2 0x1cb633988e288b3 0x197222cc459163a 0x191c08982fb10c2) (w 0x924312853310aa 0xbee1228bcb0e5a 0x1c3c430c5cb0cb1 0x191c1188a4f05b6))) (q (q (w 0x116417d8cdd0c4a 0x19741224b1d848a 0xbec66e8625163a 0x228a17dc24508b2) (w 0x2d6c47c44598ce2 0x242a58ec9011216 0x19cc46f4b5b8ce2 0x308e33988e09803)) (q (w 0x220266dc5870a49 0xaa444f4cdd8ce6 0x2f14193864a99eb 0x33e633988e499ef) (w 0x1fa267dc6711201 0x19cc45e4cfd8ce2 0xab45bb4d1985f6 0x8e461e4b7788fe)))) (q (q (q (w 0x4d45bb4c3d8476 0x1c3c191879e96ef 0x26d42fd82d50192 0x1eea16ac9cb048a) (w 0x31045ad479f8ce6 0x3106338888c96b7 0x14ca69cc2fb1189 0x44c4d74d3b839e)) (q (w 0x34f61d28baf0972 0x227c32e82a901a1 0x1cb4299814d02ce 0x34612284e108f2) (w 0x1cfa0a6c1c90a65 0x1f0c2fc8c3b1a7a 0x71c61581cd104e 0x110c5e582fb048a))) (q (q (w 0x1cb429981950a5e 0x4cc1b7889e8393 0x209c0e9873f02ee 0x125c05e80c7198e) (w 0x11d4561841f162a 0x2f2c1228971096a 0x235429981950886 0xbec2fc87c30392)) (q (w 0x209a05ec72d0a5e 0x2f406e871114e2 0x65429784430f86 0x318a05ec72d0a66) (w 0x91456a865d06da 0x171c6314d3d9796 0x197432c852d05b6 0x191c1188bcb048a)))))) (q (q (q (q (q (w 0x11ac2328a450c4a 0x1cb42978bcb048a 0xc8c1378c6288cb 0x2c546098cbd1456) (w 0x2f41d28baf135e 0x9140e484650bf2 0x1cb42978bcb05f6 0x2a843208060817b)) (q (w 0xc7c0828c630e6a 0x29145e582450206 0x1cb429981130a5e 0x1cfc1c0882680c3) (w 0x29ac1d284e70246 0x110c64380610972 0x29143e18533032a 0x18605e872d0a5e))) (q (q (w 0x29ac1d28cff09cd 0x71c08988270972 0x65422180610656 0x14bc52287c30a66) (w 0x2f2c39680bd14d2 0x2e7c39a4061848a 0x290444441c99962 0x1aa408e86e101f6)) (q (w 0x74c34a86df0076 0x2ec44f81c9104e 0xd441b9836d0246 0x105c32f84e70b2e) (w 0x11d42c78c631586 0x192443889050c4e 0xbec03089af0c8e 0x2f429981951796)))) (q (q (q (w 0x14bc52287c3048a 0x3e40f640618e5a 0xdd405d8157023a 0x105c32f84e70b2e) (w 0x21c411984751586 0xbec0e683290c92 0x7d439685330a5e 0x2f2c122823103e6)) (q (w 0xdd44b88d128177 0xbec27381530312 0x91439685330a5e 0x4745388a6a823b) (w 0x7cc0fa853303a6 0x1cb42978a450176 0x37468387168177 0x1bc1ed8a6b085a))) (q (q (w 0x4140688888823b 0xe9435484b90ede 0x52c39f86df03da 0x47427385970246) (w 0x110c05d81c3104e 0x1f0c05e8533032a 0x2414396852f148a 0x91403082310c32)) (q (w 0x34f464e40619796 0x197455086470462 0x9140308aa70c4a 0x1863968bcb05f6) (w 0x2c4405dc3d10c85 0x17242df8406817b 0x180c29e877081a3 0x16cc5d986431802))))) (q (q (q (q (w 0x270c2a48cf91846 0x9142df83db1396 0x54e3128ac0823b 0xb544d741578cb2) (w 0x4da0c4c9cb048a 0x245448984dd0752 0x1d1c599877b0ab2 0x1dc43ac875d0c2a)) (q (w 0x62467c853d0b32 0x18941628ad51336 0x1c3c60085450932 0x16142c3857b0746) (w 0x184122864d0ae2 0x308c1f189cb0c66 0x726503873c826f 0x101c58e83e319a5))) (q (q (w 0x16cc2ec85690eae 0x197c1d286a9094e 0xdbc3888d010cba 0x110c23781d30f8e) (w 0x26ec17d852f0cc2 0xbf42998195198e 0x33ec12280611396 0x116417781fb0a92)) (q (w 0x272c0308b5b16d6 0x310467e80e3027e 0x100a119ccc71376 0x16fc297865f08de) (w 0x2d6c5b584590466 0x38c12289cb0a66 0x4fc66389bb19fa 0x1982119c0611882)))) (q (q (q (w 0x19c411942d5991a 0x272c176829d05aa 0x38c09f824500c2 0x331c4dd8c4119fa) (w 0x1f1c237852e8467 0x272c29981951a02 0x310467e80e300c2 0x1a343388cc71376)) (q (w 0x12c2119c2330db2 0x33ec14eca2d094e 0x261c21683e305ab 0x1c2439f86ad074a) (w 0x14cc0ca8cd3024e 0x331c4dd806f048a 0x18429784430cc2 0x271436f431f9396))) (q (q (w 0x13941ed8123085a 0x110c18f848509c2 0x202c0ca852f0cc2 0x19c43e3806f039a) (w 0x272c030853303a2 0xb5218fccc71376 0x10b421783e3074a 0x26ec4b286ad130e)) (q (w 0x11642218661032a 0x14bc2998cc706f2 0x1844e5831f0466 0x19c43e34233848a) (w 0x3440b3865e85ab 0x8cc669848509ca 0x11bc0e982d500de 0xbec18f852f0cc2)))))))) (q (q (q (q (q (q (q (w 0x272c2998cc71376 0x10b20b3c24500c2 0x13941ed81231a6e 0x33cc233423389c2) (w 0x1840b3824505ab 0x172423c8136863f 0x306c1e885b30b96 0x91455685e30bc2)) (q (w 0xc7c0b3806105f6 0x1bc00d879f0522 0x331c030898b133e 0x59c030824508aa) (w 0xc7e31286d2826f 0x1c3c253880f0d91 0x161c2e580d10746 0xbec2f185e10b0a))) (q (q (w 0x1bc3cf829109aa 0x4dc22a898b0036 0x9140308cc702ce 0x262c037879f05aa) (w 0x184663816708aa 0x2f143214137848a 0xc8e2df8c2485ab 0x139c1d283db0861)) (q (w 0x61406e81230972 0x1dcc4ad8987030e 0x8c438743798eee 0x308a201c2451542) (w 0x2dc4600853d1306 0x14ec154899b06f6 0x18412285ef0be6 0xb6c201442f82ce)))) (q (q (q (w 0x100e122865d0c8e 0x30045bd853d1845 0xdec1b68b710e1e 0x14ec0b38061048a) (w 0x116656585f288ab 0x55451244659546 0x1c3c2f7832908f2 0xaa44cd836d08aa)) (q (w 0x322c66e830708ca 0x4dc663898b06f2 0x186467c86270c06 0x5560b382450806) (w 0xc8c23c814f1845 0x16141e88c010a8e 0x18417d8649187e 0x4dc663898b06f2))) (q (q (w 0x100c30c8cf90c06 0x10ba0a7c167048a 0x3441d18479023a 0x19040aa865f0b92) (w 0x189430c8cf9029e 0x33741bc84030c06 0x59c03082fb1916 0x331c4c58245026e)) (q (w 0x262c0d0898c823b 0x5562c38494829f 0x5543878bc515ad 0x4746488b57029e) (w 0x9140b38cc700c2 0xd2c24280d0823b 0x14bc330846308d2 0x18417d8245023a))))) (q (q (q (q (w 0x2dec2a4411d82ce 0xde62c389c31612 0xf8c0c389c50861 0x267c66e8c2301c6) (w 0x2ebc330898d074a 0x8c432486250652 0x26cc08e813716f6 0x270c66381f30d62)) (q (w 0x9140b380610b0e 0x1840aa814e8807 0x14cc2018167198e 0x1c3a201c403032a) (w 0x2e0c387442f96ae 0x34bc648814f16ae 0x59c6638061048a 0x14f45a5414f8806))) (q (q (w 0x259467c85b30d52 0x266c609866307c6 0x297c56a83711846 0x2d5c600870f178a) (w 0x59c03082450af6 0x262c0a78403026e 0x115608e899f198e 0x91422a82d5085d)) (q (w 0xb56201816700c2 0x167c5c789151879 0x1d1c1d48b770b32 0x333456c853d0eae) (w 0x33e435486ab17e2 0xf8c0c48b930266 0x2b5461185451336 0x19340fb8bc514be)))) (q (q (q (w 0x262c0a78137048a 0xb5408e899f198e 0x1842bd8c010ae2 0x55c3c7418982ce) (w 0x62438785cb162a 0xbec12285850af6 0x474201816700c2 0x62633989e282af)) (q (w 0x55c4e18b5515b1 0xb540c4824502ce 0x262c0a78137023a 0x2f846114189998e) (w 0x18940c483db07c6 0x267c0b382450c86 0xf720c4c157023a 0x33744cd83070552))) (q (q (w 0x297456a864b131a 0x6243878bc519ee 0x9140ab89c319f2 0x53c201813702ce) (w 0x19820abccc71316 0x172c0c4c6590c4a 0x59c0ab824505ab 0xdac5bf43dd80c2)) (q (w 0x14bc0c485bf0bb2 0x1894369852e885f 0x914030816702ae 0x115603081570cc2) (w 0x1196099872b12c9 0x2b620e4cd250391 0xf8c09984651702 0xf7466386b1085e)))))) (q (q (q (q (q (w 0x1840ab8403029e 0x11ae1228167026e 0x14bc23ac4430859 0xf8c0c286ad130e) (w 0x14bc234878e892b 0x55c17d84550392 0x15a6122816700c2 0x2b662e80ad0fed)) (q (w 0x15a4331846902a5 0x49c05685d10a5e 0x11540e4846b092a 0x9141ee86b1085e) (w 0x47409b8cc705f6 0x32e42f3814f0806 0x2b6030816702ae 0x189c32e82db137d))) (q (q (w 0x914030815702ce 0x4dc16a8c70826f 0x4742018157015a 0x186122806102ce) (w 0x334468c81890489 0x1b4c0308d3905f6 0x334429786610c4a 0x18469c8d1905f6)) (q (w 0xa2c4324061848a 0xde45c285cb14c2 0xe8a056cb110c4e 0x1cf459885c90762) (w 0x189c0568a031a4e 0x2b65888d2506f2 0x6f408ec93b0e4d 0x2e745a48291001e)))) (q (q (q (w 0x340058007149e 0x172c1838cdb0c4e 0x177432486430502 0x166209bc0610bc6) (w 0x1d1c3ab855904ca 0x276429e879d15a2 0x21645bf8bad136a 0x16cc2e585bf1662)) (q (w 0x4dc2c3857100c2 0x54e2998b9c829f 0xe442e981a50d61 0x15642f882e7074a) (w 0x1bac3a3832f0ab6 0xdfc33e893b0f3a 0x15c403086470c06 0x21644da89d90a7a))) (q (q (w 0x288c00387691692 0x2c0068a151662 0x6f40a941578b0e 0x55c183811d032a) (w 0x2eb45a48291001e 0x184006800b000e 0x178414081370b0e 0x27042f0400d829e)) (q (w 0x2b4541814f001a 0x4de0308b5e801b 0x118422e835110a2 0x2d4c501414f801a) (w 0x53e006814f060e 0x18444b89430ffd 0x197c18f8a0282a7 0x22520a7c00d029e))))) (q (q (q (q (w 0x33c20abcc7d1752 0x2bc2006c00d182a 0x197a0b3c5a9082e 0x6262e58a2304c6) (w 0x726006837f10c9 0xc1c2ac84b715e9 0x1d1c32186470ae2 0x17d430184790f3a)) (q (w 0xcbc46082a90be2 0x2b40e4887d0f3a 0x224a122c061001a 0x344638245186e) (w 0x17941b682c0848b 0x17f45c18bd50192 0x26bc30c8a7b0bf6 0x912064c00d0392))) (q (q (w 0x151406488c70a7a 0x2b400688c10b2a 0x32451688c28193 0x1edc48e41c9801a) (w 0x28dc5f984670502 0x98c5c2858719da 0x189c312865f06a2 0x16fc0308a230392)) (q (w 0x72600680c91186 0x16fc0e48b150a8d 0x2b400680c91186 0x3260d0891a815b) (w 0x204a0e4c4eb15a1 0x29fc49f4245824e 0xb56278852684cb 0x5c217dc57f0bc5)))) (q (q (q (w 0x157c321431f819e 0xec63ad893e86f3 0x1a7a1eec2c90d01 0x7342994403843e) (w 0x115617383c6885f 0x992234c7150f41 0xf8c26e426587c6 0x12de030896088d7)) (q (w 0x2c424d80430df1 0x2ccc5bc834715a6 0x1e8434681850026 0x33141e4812515ca) (w 0x8e45044347928a 0x61419f80410026 0x1b843d0868d15ca 0x141c4a244eb95a2))) (q (q (w 0x18448e45698cd6 0x174e3028ada8b1f 0xe34141828519ad 0x66c4a145e5871e) (w 0x3fc08287348bf3 0x4160308ad081ff 0x228a1d8c3b10b3d 0x18408e4615861e)) (q (w 0x225464284b68c83 0x2354099889e896f 0x198e20a85ba8c97 0x1a560f985cb13d5) (w 0x91234fc2a915d9 0x269c5e942459562 0x166445846b196d6 0x342a37cc3950732))))))) (q (q (q (q (q (w 0x932384c9210266 0x9fc3cc82670b4a 0x178c2f083b90d4a 0x99e03f843d087e) (w 0x2f4a2d2c70911ad 0x98c2d546a59a62 0x2be4289470f8cbe 0x7aa388c1330a82)) (q (w 0x1a0c19e871786a6 0x3940738071053e 0x1a3c4ad8ae5030a 0x99a393c0610cce) (w 0x11841bf8291010a 0x1cb6696896484cf 0x1cfe48282670035 0xc2c1aa85790309))) (q (q (w 0x24744ad80e70612 0x18433389ed023a 0xc3c61f890a8eb3 0x1244390475d860e) (w 0x48c25a84cb09ce 0x3744b2818511ae 0x34ac33389ed12b6 0x1c860308cc71052)) (q (w 0x2fec19e83530cfd 0x157461947718302 0xa7c3b88ae515ea 0xa7e03086670d1e) (w 0xa7c14183551239 0x18449d86eb185e 0xe423b8c06b00da 0x1dc439047738eba)))) (q (q (q (w 0x34ac42988ef116a 0xdfc4458cc71052 0x1cfc3e288a10036 0xffc12385b08e43) (w 0x29244bb83048e7f 0x192432385470b0e 0xc3c4858bdd187e 0x1a941bf888b060e)) (q (w 0x9f40308d2b121a 0x1a964968a2c860b 0x1d74530838d1216 0x15c4674854706a2) (w 0xc142df8a371446 0x184695827904fa 0x347a13cc37f1116 0x15c40918a370dbe))) (q (q (w 0x180c253863b09ca 0x331c4148d2b145a 0x1bbc49486eb0d4e 0x1d74692890b0b4a) (w 0x18466388291a56 0x288c2a3837f1116 0x1a9c2df85af07b6 0x2dd2182c6eb1326)) (q (w 0xc141d184170e7a 0x288c2a385bf0b5e 0x102c2be851e860b 0x1dca28fc5bf1786) (w 0x1846958a370502 0x242c1408a208afb 0x15f42b0857b04fe 0x288c2a3851f060a))))) (q (q (q (w 0xdfc44580611a56 0x151c1918166860b 0x306c20585bf14c2 0xc3c352838c8647) (w 0x33a41a883231216 0xc141398a370ae2 0x222c46380611a56 0x198a13cc27906fe)) (q (w 0x194c32a830584ba 0xc3c48586470c06 0x2f4c183821d0612 0x214c375878d01e6) (w 0x24ec1ac80611a56 0xdfc4458279121a 0x6c2ca890500c2 0x4cc59688d684f3))) (w 0x214c47788b50e4e 0x231c66388291a56 0x191c3a11116 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,1139547611097325646),(7,657604719695413264),(13,174),(15,8892371089404626256054),(17,37783396492985339107278880),(22,14352080331592878678034),(23,9334629028575696060448),(25,1121529913650503881),(28,1338782651207984607975840436797446),(45,9335137965575863779358),(48,129),(58,193138594659002634868287946758),(63,114363102011527),(67,856730678146176996341057290266),(69,1342130966025822218),(71,932341339932188702),(77,8707786551777073176713),(86,139104932995150),(93,1121530463070601422),(94,1121530463808798926),(98,8560325134194445836313),(100,4722636729085937795097),(101,1896078671618916402),(102,6715331001493094449206),(104,9335137999114055860430),(109,9298140877039728304144),(117,14462490561363849658374),(118,716156463526002742),(121,1441220604195110944),(123,76171477315286115515252910),(127,131953677492362),(130,416),(133,8523413689381267292294),(134,720662262310920328),(142,70372502667296),(155,4026990624),(156,57491443542417847953778846112267059206),(158,14955417426364607916704153666395979791),(159,136351656902713),(162,707150362641645626),(164,1134987379708313724),(166,15100797073),(167,9335174030109292347470),(169,96722330548270654896406560),(170,136905372278937),(171,86446239720617418101612566),(173,981886983952629915),(174,123709286916303),(177,1094503917571096746),(178,29922832695026112912244742),(179,8707921672962785812686),(182,119860660609139),(191,13208413748962376736809),(193,1288047087694594070),(194,1288047087694594062),(195,1288047087694561294),(196,1139543212648317101),(197,74960116142588953004081182),(199,6678437513345541177480),(200,127007821758663),(220,1008893188151312417),(223,563016481593032760),(228,576524531696025650),(234,8080619762471717273746),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(252,194620672491619),(256,1324087979945549830),(257,1324114368224616454),(258,1121523314097250473),(259,1040418382992457758),(260,127558852354183),(261,8043694749126906568850),(262,127008761045127),(263,819750800968704134),(264,1035927981128999046),(265,1035927981531652230),(269,27808651527886044909617183),(275,13289054375),(277,139104932528309),(280,16712106153),(281,66196436616743308373516302),(286,19949416044135956002979846),(287,1621353597059530792),(289,9187577560622870315190),(290,37782289539703984942719001),(292,1139547611030405333),(293,837765199746654346),(294,1053944578930204810),(301,8670902071378999722038),(303,1094503916765421707),(304,98967926169768),(306,4722852930459380867114),(307,1085481322133446801),(310,623978908407807981102010941588),(312,76171182140358783877128334),(314,71335294263840300300902575),(316,1090000316265283643),(323,30225064172449968842620944),(332,1080965627274182828),(334,1139543212648210630),(335,1115127104275570395223909618900013957127421958),(343,11289668611578937106450),(344,127558852616358),(345,282270278373146871828672757766),(346,133605830877331),(347,1121528813870399695),(349,1094498968359362743),(350,626472622208528154501192302766),(352,837769598330101906),(353,9187428909396083916950),(358,1139544311555596466),(359,123615100291544634567647238),(360,14020966716625668972576),(362,106390195055573522862243872),(364,16980025523),(369,87421308977176),(377,8892398125847945208020),(378,8671010170416454492330),(379,102266997989527),(380,1121523866068074670),(381,1085494517749383337),(382,1139547061408899277),(385,53330005327897),(386,32947139713105627372126242),(392,11437526317883373985814),(398,614054529363309102598229131288),(399,5903665253401217884300),(400,6752269527285920612497),(401,4908922544404990573319067793719336),(406,136351858475160),(407,3449203),(410,109411771653769707727052827),(418,576493741612023834),(419,174241189181089344768597269868398887821341),(421,1139547610761756872),(422,4722722284834474082321),(436,2515266397298923014271456770277404),(437,139104932921525),(444,1121530463137849543),(461,14794739153262386675778),(469,113808983597131),(470,13355924648406880313355),(472,576519582752784426),(473,1085481323139809415),(478,851282596369686674),(483,108816532174561988472799270),(488,128108541395150),(494,2312442301262406305528384630046738),(498,2028466290842674116885172300431366),(501,12175256455500821782538),(502,1085494518957637836),(513,259998239548003133278443110434),(515,1053962723422486732),(517,1139543212648112304),(520,1639378441399263276),(524,614091105900292572028834799814),(525,4722884455657577693222),(530,1139544312226742453),(532,1504246261309063238),(533,12322785372643846045710),(534,1504246261309063182),(535,15100780697),(536,1504245711217672206),(539,1441220608355901472),(552,127007485714570),(554,7302553858654304744000000899833896),(556,1666395641519423511),(557,2974031),(562,27506087995559712257204238),(563,132505379938449),(564,2744448),(565,12765628834200420999194),(570,1504317179809054734),(571,1080987070167130256),(573,1058459725174284427),(576,1522266157712302098),(577,1522279351851835410),(581,1094503367010066638),(582,133605360902291),(586,557105359801759038414996586510),(594,122407096840658888262115334),(603,96722109187342873920225336),(605,11806492700365566509081),(612,116009685147786),(613,13892763783),(618,1139543210634641553),(619,1558296054712647754),(620,1292583676697788442),(621,1558296054712582170),(622,1558295504352788506),(623,819754099772031030),(628,120410080493651),(629,11693206324639258850398830625206598190873434079250),(640,123314123386407213708361757),(642,86871888756769),(645,2028478672963555933725056765018140),(646,2515266406971510306941989988876316),(647,563013731606028348),(648,12987052816778052313120),(649,316941969902744220258676195350),(650,12765561280206010277919),(651,9297807599670978142223),(652,27808651527885493341773846),(656,1044962120431968425),(657,127008761258150),(658,1085495067505270953),(659,12987084341976316444704),(660,12987084341976316379168),(661,12987084341976047943712),(662,9335174029561348849864),(666,123708950970513),(671,194621209395299),(672,27808651491856696322809878),(674,15705358563),(675,16242229475),(676,16242262243),(682,136904701190297),(686,117570471193471488694116358),(692,563003285104230429),(693,100067302621214),(699,297140974714950986839901093940),(700,16616688732437931716369072554770653190),(708,932356186829086859),(709,76473745650164370754699433),(711,4026925088),(712,299611714755715430779455815696),(715,14698496147),(726,1044962122311000233),(732,132502963200081),(733,32947139636544433371283490),(734,1639378441399271468),(742,9187564032779745624237),(743,74961665795205130460020768),(744,1139514620849135674),(745,4722929499351238410332),(746,8634058125027579117706),(754,7870367246532081557994390608412689),(756,133056410894537),(758,13960339591),(764,11806492700365767827485),(773,132502963167313),(775,76171477315286115515269330),(776,28723388447),(777,39216647955993635042601702099306913932),(778,1116994966062047287),(779,16979992749),(785,1117024664621293736),(789,9335169527061367193780),(790,1117027414004105366),(791,1135041812513841332),(792,74962367019223544285446278),(800,3758489632),(802,1121530463808970936),(805,1080983769818849307),(807,127007485673606),(808,517250467903347457704092858406200857395266),(816,16175079636),(817,32947139713105627036581922),(818,1008919576832491553),(819,3539072),(823,14020088509750865256508),(826,14351864145614343323654),(827,936862532081139847),(828,14499438098204019736582),(829,297135835857880420980431011864),(830,9187527987488173162550),(831,14315123789751604543522),(832,2312442300355490579888528234397714),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,3449143),(837,3481959),(838,3514655),(839,3547451),(840,130306356682952),(842,9335169526511208628397),(843,3481873),(844,127007553347786),(845,6789217058629136621718),(847,4722884429266077171738),(848,11806492734449621663761),(849,3318043),(851,3383583),(855,1117015865104793657),(856,316950433231937187657113927702),(857,1085496717980852429),(858,1085497267669303441),(859,14794739135668052885538),(860,1121524415823773900),(861,1139543210836074669),(862,120406859243667),(863,3186983),(865,1751932143837470730),(866,262473513392650549699564290058),(868,1121528812528042168),(869,3186995),(872,3350835),(873,1121530463809020113),(875,53330340937759),(877,3547447),(878,11437499272096421175334),(879,10551893412126692425745),(880,3416379),(882,15503376519),(883,2515266397298923009767857142906908),(884,711649014735487006),(890,3547457),(891,128108608643282),(892,199027308986435),(893,14647165200672710262850),(894,3285329),(895,3285353),(896,14942313105852063088706),(897,15052993570294320398402),(898,3318099),(899,61661120465599488792330378),(900,104582635344143837456236575),(901,12212194965348715659298),(902,3383631),(903,1139540463869247661),(904,34397790624978191144923723938559942678),(905,13651113095330338922551),(906,3514703),(907,122105197404644304371384354),(908,8265082710607321956496),(909,1035908187906162790),(910,3187027),(912,133054800019570),(914,9335169527061300281544),(915,136126074233618888819594204262700767502362),(916,316950432973831408656149200956),(917,1292583126337929242),(918,4722776342873476685838),(919,5534437603311664840718),(920,15503868111),(921,127558852821199),(922,131951194357894),(924,921139219441970303187357958226),(925,120410215104712),(927,1058470171138973835),(928,98416425255046),(931,3449191),(932,5829855740962542395422),(934,1794195),(935,5756041752418271895585),(936,1116991675178483832),(939,3416427),(940,2028404386284037909946376149786638),(941,3481963),(943,111838108835827811588194388),(946,616564261504849560192244039702),(948,1053922586415644778),(949,1090000867430719627),(950,7674750867052342616200),(951,3416435),(954,63475173277808086433841299),(959,563003285842886688),(961,3088737),(962,127007486197902),(963,13288923274),(964,14020088512500852293692),(965,38219138714800128892264596842663231622),(967,126457931743432),(968,133605831123130),(969,139104932765865),(970,15938563409164618137660),(971,9298280541963685331113),(972,114363102224523),(973,563016481593065532),(974,3440768),(976,3506304),(977,1085484072322023622),(982,8966135548799832473746),(983,114852675792886373519163437),(1000,684627416971264024),(1016,133605831172274),(1017,8966135553747634798738),(1028,1089973374874959933),(1032,1666456664482406450),(1033,10551785325185745502233),(1047,15638012054),(1048,14295441555),(1050,819735405792378934),(1052,837749804301860922),(1054,927821796849270862),(1056,981864992377716826),(1058,8523413684433464967302),(1060,15089999657227509891106),(1062,16711614581),(1064,123155906691105),(1066,15503843478),(1070,1135006073687965820),(1072,139104597450925),(1075,986403780941152395),(1076,1053962173465305238),(1077,316930483483928229463072055310),(1078,8265127720761850642528),(1079,1878064273109434418),(1083,71032730817082911062605962),(1160,1094501717742616780),(1162,196819561537571),(1163,113813011112078),(1164,2629919),(1166,70372771102752),(1167,1117024664016846937),(1168,10551947470165694996502),(1169,1139531116543705242),(1170,1121528813870399654),(1171,38687692479194765440761870),(1172,3449209),(1173,3088705),(1175,8264979067335235330075),(1176,1094503917638443206),(1177,12322906976431257542726),(1178,36574286124865180886564896),(1179,316941969755170267668999782422),(1180,1103511116020621519),(1181,3383424),(1182,316949224343213723158590046230),(1183,3473536),(1184,4722776328030002585614),(1185,11806492700365767835677),(1186,576514084792041504),(1187,576514084523606048),(1188,3383611),(1189,2028448957264014187371642338213922),(1190,139104530219221),(1191,576527279736946744),(1192,129207314825423),(1193,127008761307302),(1194,16309248202),(1195,16308682899),(1196,116562259992721),(1197,3547423),(1198,4722722284834474115089),(1199,131951864815675),(1201,13490135175),(1202,10551947470165694996494),(1203,136904701657289),(1204,8634058074443668545626),(1205,139103993176252),(1206,15101173963),(1207,1396182408629731366),(1208,14027399318),(1209,13651113095330943262770),(1210,7018293135022669957784852675117087),(1211,129207784546474),(1212,7600896314770914394139),(1213,2629947),(1214,37782510797050629058805791),(1215,1139543212648366288),(1216,1139547611231568050),(1217,1139543212648317130),(1218,3514721),(1219,3481935),(1220,76473708761179823500034248),(1223,1080966175754780699),(1224,1008886590141939808),(1226,2892123),(1227,1085496717980573866),(1228,2580767),(1230,129206643695786),(1232,986404880519848090),(1233,3383607),(1234,6789217058629136621704),(1236,2547999),(1237,3416445),(1238,14315123807345938333762),(1239,139104933011640),(1240,14698070163),(1243,1094504467595583658),(1244,3416411),(1246,2454431560583041301546289728946210),(1247,1139547611097473208),(1248,16174686381),(1249,139104933011688),(1251,1058460275534078091),(1252,68723436568618),(1254,1085494517078286505),(1255,62871780463815627174445190),(1256,1058460275534569670),(1257,120410617798795),(1258,138548934582331),(1259,16308953235),(1260,1089970077414260850),(1261,8633787858466026315806),(1262,8929278060856559296542),(1263,8634085096041432768608),(1264,837768498281513018),(1266,72846340956976084891861126),(1267,810742502202261534),(1268,132505111175335),(1270,576478346570022926),(1271,68723436552224),(1272,1135030266030686301),(1273,4722848418062922276878),(1274,1135039063399211180),(1275,3383667),(1276,100066296332342),(1277,4612208486565724749856),(1278,1094503917571063974),(1279,120410684883144),(1280,3039543),(1281,132505379938511),(1282,1094503917638443174),(1283,132506252378321),(1285,129207784136843),(1286,9298275992726473170974),(1287,1117021357562339383),(1288,13651153631026661179442),(1289,9335169526511208620205),(1290,98967590625448),(1291,316950433453469273119013470239),(1292,10067009607),(1293,1139539913509036205),(1294,1058466322848465038),(1295,72846488503903778604712080),(1296,11806492734450561318944),(1297,1139543212648317098),(1298,945855987910377618),(1299,9150566928848098377817),(1300,16980476021),(1302,139104597450987),(1303,1085495068646342832),(1304,8265123232005697019962),(1305,13651108582383788974135),(1306,111830102944390724457275474),(1307,1139543212648366256),(1308,9335169527061702738093),(1309,9298276038911934242894),(1310,16980082805),(1311,16980476085),(1312,11585073225236054728730),(1313,8486321992267675230262),(1315,1085497268072161425),(1316,1085496717980590253),(1317,120410080518283),(1318,129207314391179),(1319,16175079631),(1320,1058466323049865370),(1321,139104932765884),(1322,13893181590),(1323,132505044336841),(1324,1008923428546789520),(1325,7416311777694326096017),(1326,1139547610493149365),(1327,139104396075189),(1328,1121528814205984944),(1329,15638208713),(1330,1080963428250878096),(1331,9150670557827942711496),(1333,123709286867094),(1334,1135044011537268948),(1335,15101198369),(1336,15100797079),(1337,1139544862318485692),(1338,1139539913509396685),(1339,16711614569),(1340,16710967353),(1342,1121530463741853896),(1344,1720343),(1345,16980582581),(1346,16980475965),(1347,139104932954293),(1348,16309248150),(1349,129207314784410),(1350,9298276025712023183453),(1351,1058466322915647686),(1352,133605764063437),(1353,37781108803954884980383758),(1354,4722848418613416312911),(1355,1008926173902356513),(1356,576511335945879578),(1357,123709286514833),(1358,563003285842837578),(1359,127007620407462),(1360,16980541613),(1361,16926990841650492131688462),(1362,8560329705972183711912),(1363,1080987619922919581),(1364,7505387856700126030729720984199195),(1365,1098995420422660244),(1366,1121528813870252208),(1367,13289054361),(1369,10551803340134145040406),(1370,7785453852792479875210),(1371,120410281820299),(1372,8634058098081557733406),(1373,1139539913509298381),(1374,12765628834750780792858),(1375,1121528812594897041),(1376,73148498570860252624437448),(1378,130307229122760),(1379,1896072624640639046),(1380,30225285546889652440727562),(1381,679959),(1382,133605831123122),(1383,4722776342873476685846),(1384,3408000),(1385,12765561280205473407007),(1387,139104596959389),(1390,1843281),(1391,9187577560622870356153),(1392,34458075586179676921987090),(1393,9298140884736309698590),(1394,576478346570055702),(1395,1085496717980950733),(1396,1053965468711075873),(1397,576493741612089370),(1399,13208386729564038815782),(1400,8707921672962785788108),(1401,1950127361886519325),(1402,576491542320398358),(1403,1720455),(1405,1058466322915647623),(1406,932356186828890247),(1407,1466515),(1408,129207314800794),(1409,8634058125577939419334),(1410,130305752514731),(1411,2515308503280075497729613917339700),(1412,136904701657257),(1413,73148498570856949995421830),(1414,9150666051479267508390),(1415,1121529913046130869),(1416,136905574195431),(1417,9298244509318241714380),(1418,139104933011692),(1419,8707921672960638042284),(1420,30225396254380090508771338),(1421,9298240006267967209642),(1423,1139544310682984601),(1424,7674566194725924208775),(1425,114857139918467956908458041),(1426,13355924648408021327914),(1427,16711065657),(1428,8043618171433854951451),(1429,6715326496793754263686),(1431,123705595469969),(1432,124806650757288),(1433,3514715),(1434,139104530301141),(1435,1612416766616289350),(1436,1139544862251368652),(1437,98967590600871),(1438,1666466566462398514),(1439,1121529914053157077),(1440,14698102859),(1441,132506251927697),(1442,66524144861216),(1443,37480722140563735033741346),(1446,16309248135),(1447,9298280542513911357651),(1448,14697521179),(1451,139104395567261),(1452,130306826453197),(1454,720663361889706126),(1455,70372771168288),(1456,1878064824006230066),(1457,9298240006267967250602),(1458,940873120095320660024565923891),(1459,130304208887976),(1460,139102516330557),(1461,11437499272096421175318),(1462,10671554584),(1463,1622039),(1465,810742502202212376),(1466,1139547061408858324),(1468,4722803382066446860314),(1470,1094504467595583690),(1473,139104932503705),(1474,927840490828922958),(1475,15503794326),(1476,901329760961706433388141428779),(1477,136905372401833),(1478,132505110683753),(1479,1630361895557636173),(1480,981870484633411611),(1481,86446239585456102966550542),(1482,75264524642109965081100456),(1483,16309198998),(1484,544988887400448032),(1485,1080950782457741345),(1486,1008905284121591904),(1488,4543764887579862523620333416775824),(1489,544988887132012576),(1490,711654509138894875),(1491,9298240006262598221958),(1492,86445058993852977741291542),(1493,127007821758614),(1495,133055538430150),(1496,16309248154),(1497,132506655146185),(1498,115460734533766),(1499,11806492700915456532505),(1500,8707921672962785788105),(1501,1801502528748806162),(1502,1094507216374653129),(1503,94018513068170),(1504,9187311814154826997899),(1507,132506990485680),(1508,10671562823),(1510,15503401095),(1511,1121530463808463001),(1512,837769598330101899),(1513,11806492736649853075488),(1515,1121528814004502732),(1516,122408351372412926619615298),(1517,123315045737123898500644930),(1518,1135044011537342665),(1519,1058470171944280203),(1520,139103993151661),(1521,1324114368224616471),(1522,14698127507),(1523,11289920815357093109783),(1524,114363102445583),(1525,8486484144393913065499),(1526,576524531696156754),(1527,139103992914077),(1528,2914887322415409610766),(1530,1914089222441812010),(1531,129207314800787),(1532,1522279352187379730),(1533,117570471175457090184601610),(1534,1504246261308645390),(1535,1085496716705767594),(1537,792729752825872427),(1538,309514329630138465305336471574),(1539,9335137998015349260457),(1540,139104395690157),(1541,792729752825061391),(1542,921139219441970303187357696050),(1543,10884029392041627942946),(1544,139104396075125),(1545,139104933011644),(1547,549957784193497929607120731413282958934050),(1548,139104530112700),(1549,1139543212648169648),(1550,1085495068646301872),(1551,1058470171944501387),(1552,1085496716772851885),(1555,1085494517279613073),(1556,123323642009937538569273382),(1557,15100747921),(1558,1116992773615460380),(1559,11806492698165737947153),(1560,11584825526706189361181),(1562,1121528813870096557),(1564,1062978719373934731),(1565,1080983767805583387),(1566,20605244982255134494965230216925036550),(1567,136905372786872),(1569,9334831712004035788945),(1570,2535548817784198423396314847182882),(1571,134702188298408),(1572,6863008500583537827867),(1573,7563885732483294199953),(1574,9334867740801054752921),(1575,62871780292669494613074056),(1576,4722884429816101527578),(1577,85771571437601),(1578,136905506594969),(1579,16616688715104353277841031299877453839),(1580,1117005969499996217),(1581,9150404814659709632569),(1583,11585118260681968443421),(1584,9298280511173198815356),(1585,131953476337832),(1586,72538648572195291275821096),(1587,5050916749743348250800121921994896),(1588,128105185681579),(1589,708177872841491411418101317646),(1590,6862891436128740794384),(1591,86871619936289),(1592,981883686357368922),(1593,9150422813660022513722),(1594,9335174031206992150696),(1595,9298145417475747004540),(1596,9298140900131283918875),(1597,1085481873164558512),(1599,8670987639219748421766),(1600,9150566911255912357917),(1601,981871590654828571),(1602,981871590655082529),(1604,837753100084658209),(1605,183),(1606,139104530112690),(1607,56825306493165181198278796),(1608,123155906789409),(1609,86871888822305),(1610,1035914782559707169),(1611,5829828728713110102049),(1612,62871558931738411075223692),(1613,16644497528),(1614,851282596570955932),(1615,123155504037921),(1616,1085496716705276043),(1617,15100797081),(1618,1013430326843285711),(1619,936862535571259531),(1620,1094498418536603798),(1621,9335174029561080586447),(1622,1053962723422486667),(1623,1035948325114331336),(1625,8523332624589384106118),(1626,15503999111),(1627,1094501167584100552),(1629,75264524642109967161540760),(1631,14094573769),(1632,15100797085),(1633,76473450479738995181469900),(1634,576514084792107040),(1635,159),(1636,1121529914053157045),(1637,950328247362216010),(1639,9187577560622601748679),(1642,1094498968359354550),(1644,94906506713487256108621874),(1647,8892168412026620747834),(1648,187),(1649,792729753094307879),(1650,1117015863494377505),(1651,1008906382692761633),(1652,139104396075196),(1653,139104933011625),(1655,8782716688778993129001801920798742),(1658,1080966172868272179),(1664,10551893412126692392977),(1665,1040451924406165709),(1666,96768433111182),(1668,5903665253400882323595),(1670,123314123386405014953541657),(1671,136129065463146919050731739747913897811974),(1672,316950432346493472117511938062),(1674,936862535235281035),(1675,106390194929469433955590176),(1677,10551803340134145040398),(1678,1012654900665982928595003195398),(1680,16617236416925606785221221818539524102),(1681,1121528812326690992),(1682,1139547611097522389),(1683,1121528813870252205),(1684,9187564045425672847533),(1685,16241279009),(1687,1843233),(1689,5903674262249404506251),(1690,9335137963375833579550),(1693,15100780689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16740918b4111ad 0x94412e833f04ca 0x1d5c333868f04b2 0x2da4486426595a2) (w 0xbbc5e9838d01ba 0x9941918217043a 0x1bac47f88c71a56 0x18433386db1276)) (q (w 0x1cc14f43239116 0x1d641aa830b00e2 0x24ec375838f0722 0x964275451f80c2) (w 0x39428f872703d2 0x184333895b0306 0x222c191851e83d3 0x34ac6638829118e))) (q (q (w 0xc8e45a88ef10a6 0x1f145e984d51219 0x1bac39386df043a 0x184333895b1276) (w 0x331c414851f0502 0x22d447788531a56 0x139c20b8c7a8ac3 0x1584091813311ae)) (q (w 0x147c140806104ca 0x214c6958cc71052 0x1c222b0c8b511de 0x331c4148d2b07c6) (w 0xbac198838c8afb 0x16960308217043a 0xc1c18786c91215 0x7a41ef83348d4b)))) (q (q (q (w 0x18ec25e8575137a 0x2b443ab8781005e 0xd4432e860306a6 0x18449d86eb071a) (w 0xca406c8ba083d3 0x189c2f189d908da 0x7a448585850d92 0xd444048b570cba)) (q (w 0x1a945e9838d121a 0x101c5d9849111ee 0x1524330826511ca 0x2f1c2d9893b0dd6) (w 0xc8c1d1857d11ae 0x147c14089050ac2 0x20a4439837f1116 0x23bc4298d2b198e))) (q (q (w 0x256c3d08b33116a 0x9e447f80610cce 0x3664508721118e 0x7a650189391459) (w 0x1af2132c3fb183d 0x38c5674279817e 0xcd60e58a5a8647 0x245a1efcaa708e1)) (q (w 0x68440f446d87f6 0x237a2b0cc6f0fbe 0x25cc469457d93be 0x1af64b988048d4b) (w 0x125a384c0610f41 0x1c9e3238721894e 0x214239ecae3103d 0x15223acc1950142))))) (q (q (q (q (w 0x1d764a9878507fe 0x208c4ee8b610209 0x346c41647719052 0x10fa3b9c8a5101a) (w 0x5c23cfc441082e 0x17ac33747b78246 0x26e44d5833d0a2a 0x259409986a90dc2)) (q (w 0x329c3d1451589e2 0xa442f145eb9406 0x1f1624284e48f47 0x32404c5870bc5) (w 0x18642fd400d8846 0x20a63368bd2901f 0xb52429c1c11a65 0x274c65642d58cd6))) (q (q (w 0x21664e988668cd7 0x1a8229ac1d10a69 0x19b468846a18ce2 0x1b160ed86c490cb) (w 0x100a433c19b10d5 0x19b435844038a9a 0x21ae2e4865e8d63 0xf7a438c3971a41)) (q (w 0x76c61e43df873e 0x19ce3398a169117 0xe3a017c671005d 0x1a9c375838f80c2) (w 0x19a42e94671830e 0xf7e1d083de8ba7 0x1fa450c30f1029 0x1a4421e48b592b2)))) (q (q (q (w 0x17dc2584691922e 0xd761ae87ae918f 0x13de27d84f70e01 0x1fda28bc5171059) (w 0x133428384e7028a 0xbde17b85fe8f5f 0x333a2ffcc89112d 0x31a42ee48d78c36)) (q (w 0x25dc2e081670bc2 0x1f74071887e91cb 0x20b463c808691df 0x56c0258178810f) (w 0x9b40b9404b82be 0x1f5c18d88a282b7 0x22ec099889284db 0x4cc23548f79036))) (q (q (w 0x1f7c191889691ff 0x241640f88cd1102 0x612485cbd10495 0x1802489cb931652) (w 0x57a15fc493057e 0x240494917809e 0x1cf44a24093800a 0x69c22489449237)) (q (w 0x6540ba8c90925b 0x2286450882a9273 0x241a30ac61510f1 0xd1a4b0c889061e) (w 0x2394661434789e6 0x119c1e7847292e7 0x11ce2ef85e30b92 0x262e609826f1629)))))) (q (q (q (q (q (w 0x23644c6c30f1051 0x166422d842c9327 0x246e48d881e88b7 0x27543fb83671149) (w 0x18863108ad69337 0x267e024891702ed 0x1972025c04b02e5 0xf3c1d1861f0686)) (q (w 0x16c20b9c52f0962 0x1e624d3c5a916ce 0xaa448649b388ba 0xcfe19f834106b2) (w 0x314c3ff81b10f75 0x150c58489a68683 0x20261478808921b 0x26d630e8b0f0485))) (q (q (w 0x1d0405f81e70c01 0x2bdc20084b509ca 0x4624ddc955091e 0x2f6a4e2c031038a) (w 0x272e293852b088e 0x1144e9c2510d89 0xe8a4eac33d0676 0x105428549d990d6)) (q (w 0x2776047801a8a17 0xb0a4efc9ab0209 0xc9425c84b50ac6 0xd9c3cd42c381f6) (w 0x221c51089008ac7 0x47c16e811893c7 0x49c5d287f685bb 0x60a4f5cb91112a)))) (q (q (q (w 0xd5c3fd44d989b2 0x285e02984209413 0x21fa510c1a50f61 0xa3c6034a2b9892) (w 0x209c0cd8806948b 0x17b465986988337 0x296e2f38bdc8d33 0x104e20684130b31)) (q (w 0x88611082190ab5 0x2ab2387c5c70e1d 0x31d2534ca61083a 0x304c4d78ceb05b6) (w 0x121c5da8acc935f 0x239657388e494f7 0x29fe3e581b50fbd 0x29fc0dd81ad0ffd))) (q (q (w 0x227429e889a94ff 0x290e52188869563 0x10c2561c0610ccd 0x4fc1774ad58e2a) (w 0x2b66346870895af 0x209a4d7c98b135d 0x205256dc7c3034a 0xffc2c44a219442)) (q (w 0x1f4078819295db 0x2be609984dc81e3 0x238a08ec2810239 0x19da587c8270352) (w 0x280c20c46778042 0xffc3cc85ae8833 0x30c05f8a508f33 0x2ca66978c90963b))))) (q (q (q (q (w 0x143a0fac1f514c9 0x18de5af8cc50c6e 0xba4441887b09d5 0xa1416381db015e) (w 0x2d7c1a28aeb15ca 0x19b6336835913de 0x29960a080770325 0xe8c1e788c71765)) (q (w 0x270c1d180331626 0x15ec5348b3f1622 0x2cec59889248067 0x2c4e3cf83a2918f) (w 0x191a596c3b90d31 0x121c30d84b505ee 0x92a5a4c3a305ef 0x170461085e104ea))) (q (q (w 0x92e2298bff07e2 0x14962c385250c91 0x1e3a2c3c39f196d 0x124c1de4b4b997e) (w 0xef630c880f0bfa 0x40407e815103cd 0x4062478a8909ca 0x304a0e0c1c114c9)) (q (w 0xee458943bd877a 0x17f64ca84d68773 0x186639884870771 0x7521bcc3790961) (w 0x40624787f30202 0x203e1d188d70961 0x235e258855f19a9 0x12c446b855f057d)))) (q (q (q (w 0x26562218b8c91af 0x76c0ef8b251095 0x21d41c1882a94cb 0x60c036855c90eb) (w 0x77c2cd4b13830e 0x12ec2bc4b5383b6 0x3661bd80d88af3 0x302243bc26510ed)) (q (w 0x18449d4b5586da 0x13725b0c6eb16b7 0x2ccc0968ae50162 0x36443940b18f42) (w 0x2b9419982ec81b3 0x1e8633386db01c6 0x21ce62f89991a35 0x266622080590ba9))) (q (q (w 0x2d7a5b3cd1d1a19 0x252a5b4c849061e 0x9641e484bd05a6 0x24a41c6894f0c76) (w 0xb4e49d86eb0f3a 0x2f6438084bd1989 0xa0c226844b03d6 0x24ec37584370d42)) (q (w 0xeec04684408793 0x1bc432408d87f6 0x8b611685208897 0x2b945af833315e9) (w 0x67c680444d80c2 0x219661a83768a43 0x11e427383db1551 0x11f42fa494b89ca))))))) (q (q (q (q (q (q (w 0x1d8c33a86fb054a 0xa962de8b470ec2 0x1f4a23ec37f027d 0x11740b345bd86f6) (w 0x19842438b4a8df7 0x194a3b1ca4f0a5e 0x1e3418b853d0b76 0xa0c1428bed09f2)) (q (w 0x24ec3cd891d16be 0x1e9423c87dd0c0a 0x11bc5a5848501b2 0x14bc3308763032a) (w 0x1f5c1ac8533149e 0x1f3c3f486690b7a 0x10b227cc7e30fd6 0x1f3403786df09a6))) (q (q (w 0x65427e87cb0386 0xf6c2d487e489a7 0x26e426984d7152a 0x24fc568895b130e) (w 0x11e43ee86d30cce 0x121425385470f4a 0x110c2378b4b00c2 0x14bc29986610ec6)) (q (w 0x134e3ed84f90fd6 0x134a27cc19515e5 0x117459644d3949e 0x1fac27e85628b7b) (w 0x112a2b1c0d90fd2 0x6c1bd87d708fa 0x158c3e581c30f9a 0x134c2de87db032a)))) (q (q (q (w 0x1fac297846f0f4a 0x11a6234893288fb 0x1e5223ec47d0a65 0x13e627e84f906ce) (w 0x1f342258ce10fad 0x1f6c27c87cb0386 0x11bc3d284d30b7a 0x14cc0ca87eb0a5e)) (q (w 0x2c44183860300c2 0x112e269847d187e 0x2bdc42c82790fa1 0x1f7423ec485096a) (w 0x14bc2318a070896 0x122c23487dc8897 0x13e633487db0fca 0xaec53882bf1449))) (q (q (w 0xe9427c85430f22 0x121c3f484b50962 0x110c503844b167e 0x1fac26985bd0a5e) (w 0x30417f82c08577 0x121c16c84b502e6 0x14bc3308463191a 0x197a160c2bb02e7)) (q (w 0x16cc3e587d706de 0x125422d81270266 0x330c3f2853d07c6 0x36429981950fba) (w 0x110c1d082c10a8e 0x1e943e6806f0fc6 0x293c3ed852f08de 0x8ca17fc2bb0cc2))))) (q (q (q (q (w 0x1f3403782ff090a 0x1f6c2218533032a 0x14bc23787a5149e 0xe7c65742338cc2) (w 0x1e3a17fc661149e 0xdbe3308a4f073e 0x1a842cc82570549 0xe9c1d484fb0082)) (q (w 0x27cc37a832f0eb6 0x1e7449f8469152a 0xf8c29e83b10cce 0x13dc3bd8738854b) (w 0x2a54152832f074e 0xdbc23c879d08d2 0x1f7466187e50a7a 0x33043e5806105fe))) (q (q (w 0x110c23787a50466 0x1264527852f0fb6 0x1f8c2a386610742 0x19343f087d90f9e) (w 0x36415d8533032a 0x2b5c3ea42338582 0x15bc06e810303f6 0x199c1d286db0972)) (q (w 0x1842ca84690a92 0x28b40c6862c8207 0x40e08187e514be 0x297c5f78a4516e5) (w 0x1bc4f9801b0fca 0x349408187cd03a6 0xb0415d85330cc2 0x18411985bd0fb6)))) (q (q (q (w 0x118c23e4103812a 0x1f720c6c52f0cc2 0x11bc3d284430206 0x40e3f3818d0a5e) (w 0x6361ac8b231051 0x8ce0378bfd1a01 0x1e6c62884d10391 0x362152c6050552)) (q (w 0x13bc4d642bb93fa 0x2db463742c189da 0x1fc406c42ff8fbe 0x1a7c5a881c886df) (w 0x1bc43e43a78552 0x1bc46443a98f62 0x1d2c1e3444b8f8e 0x11f6071810288b7))) (q (q (w 0x36224ac60101b1 0x281c2f0417382e6 0x122e24580d889a3 0xd6e1ad82a30679) (w 0x202a269c98101b1 0x11f227bc875024a 0x255c06c44f9885e 0x257c0cd891c89f7)) (q (w 0x2d9227ec061113e 0x24ec5758a990f1a 0x3324463456380c2 0x9742dd45bd9a4e) (w 0x1ea40d087a48c03 0x6dc0d287cc8ccf 0xd6419e41b78cce 0xc244ea46678266)))))) (q (q (q (q (q (w 0x362334c21d0552 0x150c4da46d3936e 0x1d263a4882a8e73 0x362247c48f01b1) (w 0x187406c42b98572 0x17ee2fd80d88c3b 0x15222a1c54301b1 0x17dc06c45498bce)) (q (w 0xe4603083908bef 0x125a1c5c0610715 0x18429544978bce 0x149e03085268a57) (w 0x18f230fc61f01b1 0x18431f463d80c2 0x18e603086388c7f 0x36231dc0610c75))) (q (q (w 0x124c06c4487890e 0x195e03086568927 0x14a2329c0610ca5 0x18432a452980c2) (w 0x186e30d80d88cab 0x27b21c6c0610719 0x184493477b80c2 0x1dae2f3876a8f2b)) (q (w 0x29b22a3c5e70a8d 0x18439447a58bce 0x1ea60308cc48e53 0x3623e8c06115e9) (w 0x18449b47d3962a 0x247659a80d88fe3 0x362493ca9101b1 0x179c5ba460f8c1e)))) (q (q (q (w 0x24de2f38bae9267 0x36249dcb3f01b1 0x2ef406c494d929a 0x24c649880d892af) (w 0x1e724c0cb1f01b1 0x18449f479d80c2 0x3de07b80d8927f 0x2b924dbcacd01b1)) (q (w 0x2df406c49ed80c2 0x17a62f385e893e7 0x1c924ebc9d701b1 0x179c17e47258bce) (w 0x12ee03084ba85fb 0x362246c48d01b1 0x90c06c47f38fe6 0x251e03089468487))) (q (q (w 0x36220dc0610835 0x1845f649fd95be 0x29b65a680d8944b 0x144a4a2c0611289) (w 0x179c51c451380c2 0x1e463c880d89473 0x18aa166c2cd01b1 0x1eb406c462b8bce)) (q (w 0x29c60308aea8f5b 0x362548c061176d 0x2a2406c4a959762 0x2b3660980d89513) (w 0x25720b1c16301b1 0x1840c5495d80c2 0x194603086508317 0xd12568c06116f1))))) (q (q (q (q (w 0x184617434580c2 0xd36030834c95af 0x18b256fc06118a1 0x1844a7462d8bce) (w 0xad615a80d8929f 0x2b3a15ec5e70579 0x18c406c4acf80c2 0x2b9665480d88c63)) (q (w 0x322575c5e71615 0x335406c40c980c2 0x25564aa80d895e7 0x36257ac06119dd) (w 0x18454c49119222 0x28ee2f38a3a9533 0x345a585c5e7169d 0x179c5604b1580c2))) (q (q (w 0x270e4e180d89583 0x17e2317c5e70c5d 0x18443345f980c2 0x1a7e030869e90cf) (w 0xc8a275c06109d5 0x1844a1432380c2 0x281650280d89287 0x1792388c0610e21)) (q (w 0x1844a045e580c2 0x24f6030893c9283 0xd1a1d8c0610761 0x179c393434780c2) (w 0x1dc62f387708e4f 0x1d720e4c0610391 0x179c390475d8bce 0xd76030835c8e43)))) (q (q (q (w 0x3624c5c98b01b1 0x26ec06c4b1f98ea 0x243648680d89377 0x362310c62101b1) (w 0x179c19f49b5936a 0x179e030872c867f 0x246a396c0611395 0x97c06c491b80c2)) (q (w 0x2416030890484bf 0x278a15fc2bf01b1 0x18408e49cb80c2 0xef61de80d8823b) (w 0x362080c10101b1 0x18449649e39832 0x203e40780d8925b 0x36231bc0610c6d))) (q (q (w 0x26bc06c46198c32 0xbde17b80d8935f 0x36253dca7b01b1 0x1842bc4b23972e) (w 0xce01980d88af3 0x3622c3c58701b1 0x1843d048d791ae 0x2c603080b08f43)) (q (w 0xb4a59ac06116d1 0x1841e442d380c2 0x1d8e3b180d88793 0x632234c06108d1) (w 0x184152418d80c2 0x2cfe5a480d8854b 0x362030c061074d 0x16f406c43a7884a)))))))) (q (q (q (q (q (q (q (w 0x16f662a80d8884b 0xe3a06cc73901b1 0x19fc1aa833904a2 0x1bd4185830905d2) (w 0x257c44f43398d1e 0xb0e1618648871f 0x2c9239ccc8111cd 0xc3409b4b478a7a)) (q (w 0xa34144800a9693 0x24fc29e8bf48513 0x2d2e1ac8652851b 0x226a5a6c47911fd) (w 0x1f425a7c89d0836 0x2d7e1868b518552 0x194a5b2cc2b0f61 0x142e30287890a16))) (q (q (w 0x123c20b89bb080d 0x2d944404b6992aa 0x3b25b2c1b50362 0x2db60c980a300be) (w 0x20d25b8cc2b19cd 0x1dc03e80cd063e 0x2dce5ae80998132 0xe0c30b8299023d)) (q (w 0x119c5b9814101da 0x8a408b429981aa 0xdc41b980ed09be 0x28414c817910a6) (w 0x5a44e241178132 0x17c0768193019a 0x271204cc099022e 0x17c066816901da)))) (q (q (q (w 0x26604c80a316da 0x3b441a80cf0231 0x26604c807700fa 0x3346218c4d09bd) (w 0x2dc404c8031006a 0x2d943fa4099832a 0x53444040998132 0x1fd40cb81af102a)) (q (w 0x220208bc0990faa 0x2643ea81bb1a76 0x45e5108099822e 0x45c0de8cc11101) (w 0x220208bc0990f62 0x6cc3ea88151946 0x45c3fa81ab0332 0x1f5204cc0990f62))) (q (q (w 0x6c43d881ad1856 0x45e3fa81b51102 0x47a0a6c19516b9 0x339c0a6814101da) (w 0x53608b8195165e 0x1f603b807d1069 0x2cbc0a680cf19ce 0x4860ca8121022e)) (q (w 0x33c0b480f11069 0x17c0ca80ed0232 0x35454d40f1822e 0x3e40778834829b) (w 0x45c0a6811900be 0x3c60788ce7032a 0x323c0a6c26906ed 0x504050837d031e))))) (q (q (q (q (w 0x34bc67380ed00ee 0x3c408b8099032a 0x339a04cc1210222 0x119c44440ed8a66) (w 0x46406a80f10146 0x3c608b81950132 0x33c078807d01d9 0x45c0ca80990232)) (q (w 0x339c040885e80fb 0x45a040c117165e 0x3345ae4099965e 0xc408b819519ce) (w 0x1f604c808100fa 0x1ec40ca81bd13f1 0x6ec440407d80fa 0x1f603e87d51a5e))) (q (q (w 0x1dea040c2911a45 0xd6409b409980d2 0x33643c807d111e 0x8ca076c56b10bd) (w 0x1a3438a852f0886 0x1f4527887d0e12 0x34ec66087b1102a 0x26ac32940f19112)) (q (w 0xdec55241118dda 0x4862788944822f 0x119c503871912a9 0x9a45e386bb1406) (w 0x5062e5891d0cbe 0xa0432483070c81 0x4dc17385f082d3 0x226c44e8ab115de)))) (q (q (q (w 0x63e3ce832f0e8e 0x17cc0cbc12309d1 0x63a0d5c2a915be 0x2afc20b81ab0682) (w 0xcbc3018b570d76 0x16141a585710f3a 0x98c2a38a230cc2 0x172c32f8351186a)) (q (w 0x2a84312814116aa 0x172c32f82690bbe 0x6d42998896831f 0x1fdc30a8137032a) (w 0x5f41c1805a8357 0x2b7c134813716d6 0x1b6c0c78a3906a2 0x21d202dc1411586))) (q (q (w 0x16c1878c2d024a 0xd441728adf0036 0x5040c78a3906e6 0xdb41a882e50356) (w 0x5040c78a3906e6 0x7dc1b6862a80b7 0x34bc6638c908283 0x5f62e5865f06e6)) (q (w 0x7cc530828b1729 0x6ae345893e831f 0x1de43aa84551819 0xc2418586b70d0e) (w 0x6b45428136835b 0x193444c8837035f 0x1d1c0be85cb049e 0x6c6670879d065e)))))) (q (q (q (q (q (w 0x18cc0d88b551561 0x4da0d8c5470312 0x50430a81b386a2 0x197a0dac5cb1472) (w 0x6d40d8889b06da 0x6c60be85cb05ca 0x2fac401835715bd 0x288c4b481ac836b)) (q (w 0x4a40ed8237119e 0x250c520833b061e 0x5f4127864d06ae 0x1a3c37a82a90a8e) (w 0x1e7419787471586 0x16c5ab81b1036a 0xa6629e88048253 0x196c30181890d79))) (q (q (w 0xa640d641898b96 0x98c09b8a23061e 0x1fbc400818906a2 0x1d1c19781b50252) (w 0x151c0d882a90f3a 0x2d5c0be824f0c9a 0xa04530412980b6 0x62609b858f185a)) (q (w 0x28e43018811031d 0x54a0d8c5cb0cb6 0xc3c09b41538d5e 0xd4461a8a4109ee) (w 0x5f417282a90362 0x2b0c347812916ae 0x15220d8c79d065e 0x172c0c78c3519d2)))) (q (q (q (w 0x24a4514863a831f 0x228c30a838d0dde 0xe320dac5df0ae2 0x6d2131c63b1256) (w 0x28e41a882690362 0x5f4094818f0282 0x98a094c2e50b96 0x1ce40c44141861e)) (q (w 0x16c17289450282 0x177c2b88b5702fa 0x172c34a85e10886 0x6240a088e68313) (w 0x5f42e585df0ae2 0x197a0bec1291316 0x5f62e5817d04d2 0x21820c4c2810b1d))) (q (q (w 0x13420bec17d0c06 0x172c48e865f04d2 0x172c542812902fa 0xbb45f182ea8253) (w 0x21fc2f3881482fb 0x69c007418f90f2 0xa4400d41a79322 0xdbc0608a888363)) (q (w 0x2fc54441b58fe6 0x139402b8a6d106a 0x1f4a131c48f12aa 0xa4453442998b7e) (w 0xdde197879c86db 0x231a20bc6db1585 0x115661f8b1105be 0x239a268c28f0516))))) (q (q (q (q (w 0xc3c1c644e9951a 0x2b0c37a838a89ef 0x15ae2ba863a8717 0x1ec2e5cc971321) (w 0x17f4294461790a2 0x1ec4ac843a8bfb 0x6540b885048877 0x196e099872a8c57)) (q (w 0x18663ae8a9f0c31 0x1dea32dc65b1241 0x124315469597d2 0x15c0b84049809e) (w 0x196c44b404f809a 0x734027462b919a 0x1af60e58d088d77 0x110422183db0bf9))) (q (q (w 0xa601080290cee 0x5245118b1f0b19 0xe8c54e803707b2 0x79c0f781f107b6) (w 0x264442081e303da 0x345421c89d1020e 0x11e44ac88b5165a 0x121c2578c8b0186)) (q (w 0xdec567883887b3 0x23c0448841034e 0xf6400d80c301ba 0x338441c458d81f2) (w 0x1ba442081a7159e 0x3e42c6844107fe 0xf6425780c301ba 0x17f627880288b1b)))) (q (q (q (w 0x17dc38cc5a10cb1 0x4fc08e827e8bef 0xb3416b83a6823b 0x2c141398235142a) (w 0xcb42fb8a1b023a 0x2c4c4d6411d9386 0x22a441f88cf112a 0x1a3463c84f10a06)) (q (w 0x27b44a384a101b6 0x246c06dc9450e12 0x6e406e8905023a 0x1104013801d07b2) (w 0xe8c1ea83c30886 0x121c25780210f3e 0x41c00d837b0bda 0x760618c8b0b1a))) (q (q (w 0x47631589eb0a25 0x1f3440b830d0d61 0x27c408e8815105a 0xdec0af81d70e0e) (w 0xc0dc847901ba 0x1c8451683db020e 0x2b8c014411d8186 0x6a014c81f103a)) (q (w 0x11042218477023a 0x322c08380210bda 0x24dc25483a10186 0x1c4208ec4af003a) (w 0x26440a4883909e2 0x8d6670801b15da 0x21041ff80990881 0x110c0904235846a))))))) (q (q (q (q (q (q (w 0x20b437483ff0872 0x8d611a881f103a 0x273c034877b011d 0x8d45168477087e) (w 0x37408e80f910a2 0x7449b80c30e42 0x28b439a411d895e 0xf6c1a88728846b)) (q (w 0x16ac2d8834f0b66 0x136428c81231072 0x210411a814909e2 0x1ba40f387411322) (w 0x11e406e80f9177e 0x8d600e80c30e42 0x233c3ee8d0f1129 0x17f428188a9107e))) (q (q (w 0x27b44a2894718f2 0x374315801101ba 0x47403f844319c2 0x12bc010844107b6) (w 0x322c11a81070052 0x18aa014c4790186 0x1c644a942cd99c2 0x289c4a342d78492)) (q (w 0x2dac40a432d919a 0xdec639813f159e 0x2b0c36d801b01ba 0x207a196c32d128e) (w 0xa416b832d059a 0x110c230844107b6 0x8d4083807f0042 0x1c84645847901ba)))) (q (q (q (w 0x12bc00e89370186 0x172a00ec4c9023a 0x1584061801d01f2 0x12bc08e847b003a) (w 0xa6576801a803b 0xa40f181e70b61 0x7450e83fb0042 0x61a00ec4af0186)) (q (w 0x843748991192e 0xa606180dd00d2 0x12bc384868d0882 0x1fc2c4801a80ff) (w 0x2cc01c407f895e 0x17d4554803f0596 0x443bd89ed144a 0x20d403e88871486))) (q (q (w 0x1e74197883310f6 0x224201cc1050eae 0x95c11e811d86f6 0xaa447e859f0b32) (w 0x1e7419785f50556 0x113211ac1050eae 0xdec324889d060e 0x8f63f284c71202)) (q (w 0xdec55880c516d5 0x14ac11e853d0fc6 0x27b401f82350afa 0x4407c81b90ef6) (w 0x1b6c5ad873701ba 0xfe2a489531586 0x7b40f7829b04fd 0xf5401c803f03c6))))) (q (q (q (q (w 0xa400d843f0886 0x11e406e87090d1a 0xe8c1ed84af0186 0x13244a9848507de) (w 0x742a4807f07fa 0x26201cc48f1916 0x280c33b843f034e 0x12bc06180dd0072)) (q (w 0xe603f83fd090a 0x1c243468029087d 0x1214257803912b2 0x209a014c07f07fa) (w 0xa437480210766 0x1fc1f783fd0746 0x1962014c0c3090a 0x2a742cc882d0b66))) (q (q (w 0x110201cc1050eae 0x276c01c83db13ba 0x207441284790e42 0x280c2f686e88073) (w 0x209c01c84870bd6 0x7425780c31046 0xee201cc81f0052 0x1a642648451153e)) (q (w 0xcdc016403f895e 0xbc405982c1058e 0x1b6c26e84d705de 0x1c2456183b11666) (w 0xf0c1ea87330a76 0x1e141dc81fb07b6 0x206441084790c32 0x2774243881d103e)))) (q (q (q (w 0x30c06e8487007e 0x209464588150052 0xe42578699003a 0x2284358882c805b) (w 0xdec40b865910a2 0x209c15b84610bb2 0x254c2b280270216 0x1a6401687210a92)) (q (w 0x30c06e88150072 0xa400e84af1916 0x236418786b0805b 0x181449e40398cb6) (w 0xe601c88a30c2a 0xfe46d865b1149 0x1fe43f865b10f1 0x1964428803f0072))) (q (q (w 0x17642c4837b07b6 0x159408582b70ae2 0x113201cc4610a92 0xfe32d88d9061e) (w 0xfc30a8af51585 0xf6c428803f80fe 0x2242c48999179e 0xe4109821106f6)) (q (w 0x2c0c3c381fb08c2 0x27b201cc9370742 0x42c109407f93d6 0x1fa04cc02706f6) (w 0x15c35e80991922 0xe423b807b0882 0x1e1c01381071606 0xb4645847901ba)))))) (q (q (q (q (q (w 0x742a480c30e42 0x12bc49b84a90742 0x13c64840398052 0x176c53e4057832a) (w 0xf6c02b803f0c86 0x16244cc827f1606 0x11e406e801b0112 0x30c390816d005a)) (q (w 0x12bc49b84a90742 0x152401c89530052 0x32a03fcc8b003a 0x20e429e879d0552) (w 0x2bf441a87690e36 0x30c23c807f0812 0xa425789370742 0x742a4803912a6))) (q (q (w 0x1a5201ccce11916 0x26bc06d407f81ba 0xe8c315803f0786 0x16244cc879f07b6) (w 0x11e43bd80690036 0x1fc243844312b2 0x7401480dd19c2 0x322c2578039005a)) (q (w 0x121c4ac88508133 0xe8a062c0990072 0x10ec1f9804d1932 0x121c062885100f6) (w 0xc08384af0072 0x322c04c81950186 0x69c07c81b8809b 0x1dec03485d480f7)))) (q (q (q (w 0x12bc06180dd00f6 0x134016801d0052 0xb4257807e803b 0xe4243801d12b2) (w 0x2564257843e8053 0x7601c8487003a 0x30c00e80210c2d 0x6943bd401d8052)) (q (w 0x84042808f001e 0xa606180dd00d2 0x1754016cca5087d 0x7425780290073) (w 0x41c29a80908053 0x30c01480390042 0xa600e84af1916 0x1194048837b1071))) (q (q (w 0xf6c29b819503a2 0x11e454784391082 0x322c0838069095e 0x7401480210dd2) (w 0x10d42d840398186 0x840f181e70072 0x2bd2010c0290186 0x2b0c00d8c5b032a)) (q (w 0x193c41a8a7d0a66 0x78c0f681ef03e2 0x322c06180dd0dd2 0x574253845708ba) (w 0x12bc010801d087e 0x19741a8858e8073 0x9fc1408b631a5e 0x6cc0bb404d8a8e))))) (q (q (q (q (w 0x14cc0ca81d3027e 0x29f4026824100ce 0x12a422b845d08be 0x1360ae8487094e) (w 0x8b419586470c45 0x254c2d3827f03ea 0xdec0af804d0ada 0x117c3cf8441143a)) (q (w 0x10fc0ae84a708ba 0x8401c80f90036 0x322c06184c90052 0x1102010c01d095e) (w 0xa602485050d76 0x191c413837b007d 0x129c01485330226 0x117c0ae845d0952))) (q (q (w 0xb421f83db00b2 0x41c00d80890b12 0x12bc00e80210006 0x30c23c80dd1916) (w 0x86258801d998e 0x2392014cac70f39 0x7442a402d8d66 0x16e437c40398e62)) (q (w 0x41438a87570852 0x16541ca83930e12 0x1c240378ad4807f 0xe541c983831032) (w 0xfe01f82910f6a 0x6a024c37d1031 0xfe01c88a7007e 0x1ab44c38add0855)))) (q (q (q (w 0x2d0c3da806f0a42 0xe4c21787d908fa 0x4945f8404d872a 0x1bc0cc837b1122) (w 0x22a409187c480b3 0x1f641b382450192 0x306c0e882f31172 0xa4429b86b50bc6)) (q (w 0x1fe402c87b508de 0xfc4588397009a 0x13c411b821a809b 0xe8c454835912ee) (w 0x150c4ab8791036a 0x1661bd8891072e 0xd64414866901e5 0x1ddc37a868f00f7))) (q (q (w 0xe6402c82a90bea 0x22441728397115a 0x22c402688ab06f6 0x13445304059807e) (w 0xd44674407f8b7e 0x502047c4f7010b 0x33a42b883511822 0x1b4a048c5bf0bbe)) (q (w 0x27dc04882731466 0x1fc45b808f0dd6 0x224402c88b90b7e 0x22c41cb839906f6) (w 0x13445581a9007e 0x13401c88a6809b 0xe5c1cc8a32809b 0x136026886280b3))))))))) (q (q (q (q (q (q (q (q (w 0x1fe1cb839515f1 0x2c5a024c04d0091 0xe8c2e0802d03ee 0x20644ab83830f22) (w 0xfc4588543009a 0xddc02c403f8092 0x224201fc03f0093 0x13440c803f06fa)) (q (w 0x1362478950807f 0x1bc22187a30f69 0x13445384310852 0x1c24599807f1152) (w 0xe541c9893f130e 0xdec44883831032 0xe641c980290ae2 0x474024803f115e))) (q (q (w 0x29dc2ac402990c6 0xc3c45b879d0e8e 0xfc45783990726 0x26542cc4049860e) (w 0x261c3ad85590852 0xe4c3ce893f0e8e 0xfc4578399072a 0xe42026c0291162)) (q (w 0x2b0c37a8049037a 0x11843da85df0502 0x15c42ee845d1156 0xe4c3ce87470ab2) (w 0x24fc3ad85990b66 0x22bc01488b10732 0x1344538395007e 0xfe06e8a888053)))) (q (q (q (w 0x21ea014c0291165 0x1982014c02906fe 0xa44314049873e 0x13643781048053) (w 0x139202cc3571861 0x1b9203fc3f5156a 0xe8a013c2bb004e 0x9ec3c8897714c6)) (q (w 0x211449882bb06f6 0xaea013c0270a86 0xbd2013c027044e 0x191a048c0270a86) (w 0x266048861b13fa 0x3da061c4870121 0x265c623857f0b5a 0x150c2fd8091136e))) (q (q (w 0x1eb2062c0990186 0x2c342c98301022e 0x3142eb81f3096a 0x26dc1cf89770da6) (w 0x30c04c85430122 0x30e219852e8133 0x26400480c5880a 0x150c013897702c6)) (q (w 0x10cc55383748133 0x197416c852f0686 0x26451185c70c3e 0x1b4c0b18091136e) (w 0x59a048c0270a86 0x2662a1852f02ba 0x2641d080c315e1 0x266013854313e6))))) (q (q (q (q (w 0x150c4db83490f21 0x2b1404c40918122 0xed401340918122 0x4c40c240278122) (w 0x119c2f0409180e2 0x156450c85f48133 0x61448c83908187 0x36e22285288197)) (q (w 0x3de273859702b1 0x6da083c49303c5 0x42e2b08c931a76 0xa427784ed160d) (w 0x47669d87c8822f 0xfe425a86e5020d 0x2eac4bb85c513e6 0x183a083c543129a))) (q (q (w 0x150c004849314f6 0x57e5918baa82bb 0x5740f182470035 0x150c0af89770dca) (w 0xfe44da890c82bb 0x41c0ae854302be 0x83c0f9890a820f 0x125450282b904f6)) (q (w 0x124c15f82b511ae 0x25dc372810703c6 0x18e2083c54302be 0x5762b98559078a) (w 0x1e920afc5450369 0x2fec160419994b2 0x1ea434684470122 0x6960148709128e)))) (q (q (q (w 0x147416083c508d1 0x297c4b941a78052 0xbb44d481828367 0x74641782b08373) (w 0x734086822f0235 0x160c10441ed819e 0x7c61c7813683df 0x94410e8c571a35)) (q (w 0x7c427e868d0546 0x1c244f68a71068a 0x227c41388ed109e 0xa40cd838f100e) (w 0x12d20f9c98f03e3 0x14f447e41f581de 0x714041819283ef 0x67c69d87c28107))) (q (q (w 0x2354670889f0646 0x67e66388270e9a 0x1f9c0e2c0ef09f5 0x13ea0cfc19f0413) (w 0x67c444800901fe 0xec1eb853681ff 0x3bc01dc10d03da 0x1600281cd165e)) (q (w 0x227c32582a90371 0x1f9c1868ce1021b 0x1423e8533032a 0x209c07f8c8b1112) (w 0x7c2002c74d198e 0x30ec055801b06f6 0x1466388270e9a 0x27b20cfc1c501ff)))))) (q (q (q (q (q (w 0x2c920f6c88908fa 0x7b20f8c3e31712 0x30ec0cf8b9b1916 0x331c002874d104e) (w 0xb2c1e58116800b 0x18f431f852705aa 0x1aac35389290e6e 0x45e0c187f10372)) (q (w 0x241c08b84931501 0x1d3446a800511c6 0x2224663882711da 0x7d43f3411793ae) (w 0x222408b8313033f 0x45e4eb89070926 0x331c41381a30411 0x45e08b800511c6))) (q (q (w 0x1408b81f5123d 0x103426d41178926 0x144c3548ae11372 0x1314278818309b2) (w 0x1f9c48481a3097e 0x37406080ef09a6 0x235447680ab096a 0x144718cc7104e)) (q (w 0x2ae08b874d0926 0x242456683510191 0x60c353873705aa 0x2ac0cf81a301c6) (w 0x275c4448493022e 0x331c413874d11aa 0x2002c00511c6 0xa434140018052)))) (q (q (q (w 0x30601486848157 0xe6a064c0290a19 0xa438041178052 0x68e01489ac833f) (w 0x19d20f6c0290e05 0xa433c41f58052 0x83e01485768413 0xb3a109c0290949)) (q (w 0xa44de421b8052 0x8b60148bd8844f 0x2fea117c02917b5 0xa42ae42358052) (w 0x9060148500847b 0xaca122c0290ca1 0xa409e429b8052 0xac6014888a827b))) (q (q (w 0xa7a159c02909d5 0xa428f429f8052 0xade014867a856b 0x1d215cc029068d) (w 0xa439640758052 0xafe01485788577 0xb4a165c0291625 0xa41e442cd8052)) (q (w 0xb4e0148c44859f 0x2d9a160c0290581 0xa428542d58052 0xb5e5f382ee8053) (w 0x27aa133c37b04cd 0x67415c42d982f6 0xae6004899e833b 0x324428285351925))))) (q (q (q (q (w 0xbd6092834485e7 0x1a4451f878b0cbd 0x52c1bd84e1090a 0xff43c28c8b00aa) (w 0xaca180c0890006 0x2054443807d1106 0x2b7c0ee82a3055a 0x8445a7821514e2)) (q (w 0xe1d2800303f6 0x994001818904fd 0x266c09185890a8e 0x154179837b0602) (w 0x2241fe87851916 0xff44aa814b02a2 0x2402001c3fd09ce 0x240c443889d131a))) (q (q (w 0xe001801a8113 0x79c0018bf718fd 0x240a0c4c5970006 0x85642d88f30566) (w 0x23a2132c1f50345 0x2bba179c82d0352 0x1e6412541ab8356 0x19fa125c4530b82)) (q (w 0x163c32083650632 0xc065ad86eb086e 0x209a195c3e70759 0xd4c33f82350706) (w 0xcb642788ed113e 0xcf619d80450679 0x6844718b2f0fcd 0x209c0cd8adb0352)))) (q (q (q (w 0x33c01887348337 0xd0e0e5811b023e 0xd1e53882e913d9 0xd54345832f0359) (w 0x24fc3ce86410a7a 0x23f45a289ef0b1e 0x4321a4c84f11da 0x1b121a7c30d01c6)) (q (w 0x1a7c2f383550082 0xc2418582a914e2 0x8ec2d2829e86cf 0x1a7c2f386eb0db6) (w 0xd241bbcb5b1586 0x23f442788ed11ea 0x23141bb82b486f7 0x213c476837b0072))) (q (q (w 0xd5409b437791fa 0x43407388d506ee 0x227a086c89f0c96 0x1f0a1bbc64b15be) (w 0x8d401e806b0686 0x213c0c2818301ba 0xc2c33f818395b2 0x192c42788ed060e)) (q (w 0xd541a9834f0fce 0xd0e44f8377071e 0x213c33f864b0305 0x4320c1c38f11da) (w 0x318c566810d97de 0xd440c183270652 0x227c1ac8909071e 0x1f9c1a78acc8307))))))) (q (q (q (q (q (q (w 0x227c1ac89090306 0x7d433f418386a2 0x2bec1fd818886fb 0xe0e2a187ac8313) (w 0x28da0d4c1a9102d 0x18a446343938522 0x30e21cacb1102aa 0x3f44d84247848e)) (q (w 0xe5e67a888881fb 0x6e215bc3cd056d 0xb7c588439981c6 0xc4c1cc439b987e) (w 0x25ec27b43138552 0x8d416043999482 0x1a344c280910a22 0xb06278885b11e6))) (q (q (w 0x3021d3c4030c75 0x4c23f81ed07d2 0x27b454c8ad109b6 0x1c2459981271282) (w 0x10b42078944824f 0xeb63848715088a 0x4e214ac29505f5 0x3aa09cc18500e6)) (q (w 0x248403980eb8412 0x68a104c09112ca 0x24411a81a5097a 0xa1a17dc7090d1a) (w 0x25bc1a98355042e 0xb721d9c4f7168a 0x29421dcc0f90062 0x1b721e1c491028e)))) (q (q (q (w 0x4cc2b143c5882e 0x434e80e88793 0x1c1db876c81d3 0x1e03280630746) (w 0x2142031c1951641 0x65403183cb8a6e 0x14dc2b04063998e 0x331c0ca806307ab)) (q (w 0x331c0ca83d480c7 0x46406a800687ab 0x214401883b9023e 0x18c1ea80f90a62) (w 0x3242003ccc7032a 0x331c0ca80070a6e 0x18e64a88de800f 0x21420d4c1a9112d))) (q (q (w 0xee666381950a66 0xc42b08d3b1925 0x66a018ccc70772 0x3e408c80d508ce) (w 0x1c64885610062 0x331c697819510a2 0x12440a384e2800f 0xc452585ca8063)) (q (w 0x324207ccc91000e 0xa2400d411997ca 0xe8c01b80a1028f 0x14c1fb80d301aa) (w 0x4642e5805f00ae 0x32442b08007032a 0x53207cc0f910a2 0x17c35e817501a6))))) (q (q (q (q (w 0x3e669780f88233 0x3d40c9805309cd 0x2d045e4843080a7 0x20f403487090e2a) (w 0xbfc17180830326 0x26440de81bb001e 0x34bc0ca80fd000e 0x654029400f81f2)) (q (w 0x70406e8b5e80a7 0x1f454a82ff193e 0x3c02985ff0702 0x2642007c0f91a5e) (w 0x3d40c980770e9e 0x1c0078a7f0682 0x3e4697819501fa 0x50c3a7886c801f))) (q (q (w 0x3f4697800f02a2 0x2b7a007c00701f2 0x3fc39a40539906 0x2b7c1c48b5080ef) (w 0x107c18f84968107 0xdc400540f58742 0x1cf43c440f986e6 0x27dc347878d0cce)) (q (w 0xaa430285f30eee 0xd6425a810708f2 0xe0c1ac82a481fb 0x158407e80ef095e) (w 0x1f40078a970352 0xe5207eccc705e6 0x10741d184710b86 0x119c06a86bc81ff)))) (q (q (q (w 0x144087875882a3 0x11c44ce86bd0232 0x6540b3876b02a2 0x2144648805f0ac2) (w 0x3bc25785cb0706 0x322c07e8ce501fe 0xf3c00383c1001e 0x1466638d2f0ac2)) (q (w 0xe8407a80c7092d 0x12d40838b0b08e2 0x65407e8ce500a2 0x1c1e08c910ac2) (w 0x34bc0078c8b079e 0x11a45744051998e 0x3c54b844300a2 0xe946638d2f0cca))) (q (q (w 0x1554598816680a3 0x3d65c180ff17de 0x24cc1c2839307bd 0x3d40b385430abe) (w 0x110c1d2846915d2 0x1c1e08a970cca 0x15846488851079e 0x3d60078cc71a5e)) (q (w 0x3d420e85bf08e1 0xe94645846915d2 0x3c54b86650886 0x34bc1e78051198e) (w 0x3d624384b080a3 0x12e406e87b70105 0x3f606a80f5032a 0x1584557807d08ce)))))) (q (q (q (q (q (w 0x3fe4288c9100be 0x34120a8c0dd16a1 0x245c02a838b0502 0x59e025817106a2) (w 0x51c05080790709 0x6540b380d3021e 0x2144648805f0ac2 0x339418782ef03f6)) (q (w 0x2b0c36d807d01ba 0x27c5e089a482cf 0x1b4c574409f8512 0x137413f83e30422) (w 0x5c420e812300aa 0xd401b810f08e2 0x65403c809f0142 0x324402f86650ac2))) (q (q (w 0x2ccc0b3801b10a2 0x15845578a970e12 0x6a400385cb01fe 0x12c449b84790972) (w 0x3c0288cc71a5e 0x1c2e5805f01fa 0x1f40d488511922 0x34bc2b08051155e)) (q (w 0x3bc25c4079998e 0x34bc2b0805100f2 0x11845874051998e 0x1e60288cc710a2) (w 0x117c0db842f0a09 0x146663805100f2 0x29ba03cc1950795 0x99c00d409f80a2)))) (q (q (q (w 0x1e4133819a8143 0xe1203cccc700a2 0x1e603c8cc71916 0x299a07eccc70215) (w 0x18145a540ff9772 0x14407f819a82cf 0xbcc0b385b30a8e 0x339403c8b5b0f1a)) (q (w 0x27c66381a9001e 0x6c1bf807c81ff 0x2ba429e85f10552 0x339430281050ede) (w 0x6a403182f301fe 0x7b207fccc7013e 0x331c58741938d0e 0xe7c533419b813e))) (q (q (w 0xf8c2cc85b31266 0xbf46618ae90a7a 0x4143ab8a970a8e 0x3fc0cd866500c6) (w 0x144663800f013e 0x310c08c40ff80f2 0xb7411489170016 0xf4c08f80a90146)) (q (w 0x1440ca84b90782 0x7142e5805f001e 0x2ca4003807901fa 0x66e663885101fe) (w 0x51e08781470151 0x238a0dbc05f01a6 0xe8c21084f10b82 0x137454c83e315d2))))) (q (q (q (q (w 0x2ccc54b8479090e 0x3e43c782f30e12 0x245c0518035006e 0x5c40bc804f0246) (w 0x172c02f819b036e 0x1c0ca88510cca 0x3c6638b2900a2 0x1e407e80ff038a)) (q (w 0x13e02881950a72 0xc1c39383d10c91 0x37407d807d16a2 0x2b0203cc00715d6) (w 0x33c41884b5066a 0x2144648807901de 0x31c62540798ac2 0x33c41884b50746))) (q (q (w 0x2cdc32140c781de 0x12d425c8721074a 0xb8407c814c81fb 0x45408786470096) (w 0x14f43ce874701fa 0x313c0528ae9006a 0x172c30b805f138e 0x1c03c816d018e)) (q (w 0x158403188511922 0x13c0ca85370352 0x18e0078cc700a2 0x9ac06a809b0745) (w 0x46400581790416 0x29401a8037029a 0x172c30b805f189e 0x21446488561032a)))) (q (q (q (w 0x53448b80a480f3 0x26e02f804b0d7a 0x46207ec195036d 0x3fe05480a3122e) (w 0x3f425c83c107a6 0x172c03c805f0136 0x18c4d785bd038a 0x2144648800f000e)) (q (w 0x65402885370ac2 0x3fa027c04f198e 0xcd4063406380be 0x1e606780ef032a) (w 0x65403c803b10a1 0x2ca40778cc7000e 0xc94161403b998e 0x12d406a849680f3))) (q (q (w 0x20c1a880dd02f2 0x12d2041c19515be 0x3e424b8063021e 0x48c35e817501aa) (w 0x155403c807d0106 0x6a4028800f032a 0x1c01d85cb00be 0x13c04f88511922)) (q (w 0x640744063998e 0x2dac099813503b2 0xaa4187808312de 0xf40d4810900fa) (w 0x1c01d85cb00be 0x2b0c36d88511922 0x331c04f800f152e 0xb6c07c809a80f3)))))))) (q (q (q (q (q (q (q (w 0x125c06a811b0096 0x65407d8321096a 0x21446488051001e 0x331c01d809f0b96) (w 0x1e4672407d800e 0x1f404f8cc700c6 0x1e655580f480c7 0xe8c21081b104e1)) (q (w 0xb8416d811b00f2 0xdc13480f90016 0x28c0528163006a 0x15c025891700aa) (w 0x3c028819502e2 0xec2e5805f009e 0x27c4288c91000e 0x51a025c063198e))) (q (q (w 0x172c02f8051032a 0x34c42880070076 0x331c04f8c910096 0x2a4114811e80ab) (w 0x285c0524057806a 0x3e4005814d04de 0x12e41da83a300ae 0x13c028819500aa)) (q (w 0x1c01d85cb00be 0x12c06a80d310a2 0x13e663809f1922 0x2c1d1826b0c25) (w 0x28c0528035006e 0x3540278939122e 0x172c02f804b01a6 0x65404f8c9110a2)))) (q (q (q (w 0x144663800f000e 0x3384663810b0076 0x3e4ef8652800f 0x83a01ac3070c91) (w 0x18dc16884470946 0x4843bf866f0ac6 0x26ac568835909e2 0xee5ad86eb020a)) (q (w 0x12e4f68acb1531 0x1cdc5678b1505f5 0x1cc10d404f96b6 0x251c305894e80a3) (w 0x15e1cf891080ab 0x1974481405f901e 0x7e2031c6030c0a 0xda43af86dd0aae))) (q (q (w 0x67c3a2824109de 0x1e60f586870e0a 0x1e4150845905d9 0x18c31d821f05a6) (w 0x2d6c3c088eb1096 0x2b0c36d81050ede 0x9641a884bd0986 0x15c42f188fc80f3)) (q (w 0x18c22182810c76 0x4dc1a88079128a 0x1e0437582e51396 0x106a031c63316b6) (w 0xec200bc015002e 0x6a022c045008e 0xd645a44047840a 0x1f62a181b280f3))))) (q (q (q (q (w 0x1b02022c0450309 0x2332041c2030156 0xe1c334409b925e 0x1a6a051cb6b013f) (w 0x7d43a540a9864e 0x2d6c375807a818f 0x26203dc1050dc2 0xd640c540cf8522)) (q (w 0x20ac54987c681a7 0x303c0be40d59146 0x34e069882c81d3 0x3d629f80c10e89) (w 0x21e43fa819d10fd 0x136a07cc8831066 0x202a07dc945084e 0xaa43f788010766))) (q (q (w 0x1bd407d8a3109e6 0xe6207ecac30db6 0x225446c87fd06ae 0xdfc0a980f901fa) (w 0x1a3437a81850dbe 0x1c24561801b1372 0xb640bd8c91020a 0x3e607c888081fb)) (q (w 0x201207fc99b026d 0x13b4279848311fe 0x407d871f1462 0x29940c2809102a6) (w 0x26e43ab868d0dea 0x1c2456180e701ca 0x5ec64889ed020a 0x41a085c0f905b2)))) (q (q (q (w 0x41e16c89ed01ba 0x1ff437a835709ed 0x42c561889511b2 0x5ec64880f9020e) (w 0x99207ccc8b01fa 0x1543bd84bd00e6 0x1904288828105f6 0x226441b86151146)) (q (w 0x4cc0968a2b162a 0x1a3404889850136 0x28fc59840fd8e12 0x16fc0d98a4516ae) (w 0x21e428882fa820f 0x261458a88991146 0x8d40d3410b8e12 0x2234480810f834a))) (q (q (w 0x1c24346809111e2 0x221c5a684b4822b 0x152c0f888ea8233 0x8d417d811b8ec2) (w 0x42c08a85110232 0x2444c28b1501f6 0x374384868d030a 0xeca08fca6513da)) (q (w 0x239c44081358552 0x299408f88dd112e 0x193407e86df020e 0x4143ab89b90846) (w 0x1b6c37a87090d1a 0x3e607c837f1586 0x1444083c365074d 0x13dc30284370c82)))))) (q (q (q (q (q (w 0x31e441b86151146 0x261404d81331456 0x1e0456186f50e12 0xb04447411f96b6) (w 0x27b407d84e909e2 0x51e384868d030a 0x536440898d11d1 0x51e0a3889711ce)) (q (w 0x26e42a980f9023e 0xdfc56186f5020a 0xecc224823281f3 0x225446c887f0552) (w 0x3e441f88cf119a 0x1c2438a868d06fe 0x1c56186db0dea 0x42c44b40f98036))) (q (q (w 0xf8c05881f4823f 0x24444188870346 0x46a0b1c7090d1a 0x14440b1804f046a) (w 0x2c5407d811509da 0x27b40488a65130a 0x1c24346818500e6 0xd444f189d8822b)) (q (w 0x22043dd84f7184e 0x1b7c08f811511ce 0x19341bf80fd13da 0x1bd4384868d1372) (w 0x4143ab8a651586 0x6c21180f900fa 0x51c1bf80fc80fb 0x1bd408289b906fe)))) (q (q (q (w 0x1c00d807d1586 0x12e41da89d880fb 0x11341a880dd13c6 0x1bd443f830f09ee) (w 0x236444a8c8b1586 0x3e403e817b152e 0x13dc645887e81f3 0x236c56183590dea)) (q (w 0x2a5c44a88d901f2 0x21e203ec17b00fa 0x46e04780f986fe 0x11f41a68d3b0f65) (w 0x30ac3d94147885e 0xb645d486df08fa 0x1a341bf8879028e 0x51e03e801b0e12))) (q (q (w 0x22342258c2b08f9 0xea414886b482c7 0x20020b8c08f0b7e 0x11f402c83b3085e) (w 0x5c453281190552 0x3741bf806f0846 0x6c1bf81630036 0x1b844dc87570db6)) (q (w 0x179c0828ac30dd6 0x1f42118b5b159e 0xd645204163828e 0x274a0b8c88d121e) (w 0x13e407841759106 0xab418d80ea82f3 0x3364029813703ba 0x1c456781791336))))) (q (q (q (q (w 0x41437085e700e6 0x6c1bf817102f6 0x4cc0b181050dc2 0x14e003807d028e) (w 0xd4432e861f0cc1 0x30ac09f85f882c7 0x2eea0bcc3a90fea 0x2c424e81958002)) (q (w 0x2241f188ff157a 0x1cc00d837f02e6 0x2440a381330bce 0x1d5c34686f514ca) (w 0x4143848ac31372 0x1c03e8053004e 0x12dc21788ee80a7 0x5ce21787dc828f))) (q (q (w 0x66e0bd8c850342 0x21fc18781470899 0x2b0c37a801b06fe 0x14c44a88d90336) (w 0xe62029c17b00fa 0x23c43e407d86b2 0x1bd402980391192 0xa7a0a3cc8b1586)) (q (w 0x39c1aa82170476 0xe645a2869f0dba 0x21f462c8acf0bce 0x224c47b88c91186) (w 0x1b6c0bd88bf1076 0x51c01c819b9586 0x232a0a3c0531916 0x224c464887d131a)))) (q (q (q (w 0x18540df88a4833b 0xe40ce41a19146 0x51c6458ac30dea 0xd5438b414780a6) (w 0x7d405585e50d42 0x2d5c3108b30836f 0x25c41da801e8377 0xd4406e89e313b2)) (q (w 0x21f462c8137089a 0x14c44981471916 0xb2414d401f8072 0x27b43e8806b00da) (w 0x4da036c1370ef6 0x232c1ac8c8b18b2 0xe400f80531126 0x7c01c88ba803f))) (q (q (w 0x19fa00fc00700a6 0x130c0d24053846a 0x51e567804f809e 0x23144718c8b1112) (w 0x2354476884f113e 0x1f0a0dec01f120e 0x1bc0e0c47d1856 0x322c2f38acf1112)) (q (w 0x231444f88d5037a 0x7e0038039003e 0x6f622285030a51 0xe8c51684a709c9) (w 0x194a0fac2fd0816 0x80e21b879b0cc6 0x80a102c1f90ebd 0x1aa435389ab0dd6))))))) (q (q (w 0x16c52f89e08407 0xf6c3d7420b948a 0x26141d285290856 0x1bcc37284b90e1a) (w 0x1e541c880dd0dd6 0x14a43c1863a841f 0x130c1b182d30806 0x8b43a94211926a)) (q (w 0x8440a089fb047e 0x130c1078283050a 0x154c4528605126a 0x228c41b8899003e) (w 0x1124037861510f2 0x107c8971126 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,131951261270042),(3,33),(5,98967590600843),(6,139104932995279),(7,68727262249020),(11,517972787932028935),(13,174),(14,14161666199),(15,1117019715812147231),(16,13893157015),(17,37783396492985339107278880),(19,1058472921126355058),(20,517249969361716922252418954640481151582236),(22,1085496717980836020),(23,1139477232084254752),(24,120410080518291),(25,1121528813869990002),(26,16712007737),(28,1892559),(29,37782510941178462122278938),(31,14697775127),(34,86442144147048117584379915),(35,136904701427881),(36,16175079625),(37,414381195644887066),(38,63228495937586),(39,164713282907300588284508478824441612328983),(40,123615579906890551015989263),(41,2028377149487147582856308617043978),(42,72844274430684240670031904),(43,1040451924137681010),(44,1414162721943052317),(45,1139543211574140983),(47,9187519000631897063538),(48,8080196385067437056042),(49,4746383463504526401792493467656224),(54,282267860447734166629275320337),(58,23575307942155871548686342),(59,1080987614889164915),(60,562982392705581081),(61,37783175091530654948974624),(62,37783396492969395852935194),(63,71032472504116885889171594),(64,9187564030580252598417),(65,30829084315358019092299782),(66,139104396075069),(67,7018337715373481954060030612308060),(68,792357796619918102712984354848),(69,1342130966025822218),(70,1058466322848276615),(71,96723400707168341942788128),(72,10551947481160811274251),(73,927828394523099279),(76,1085497266796888209),(77,8265123232001669980187),(79,777461105199692869254003482673),(80,16174932113),(81,6369444173131509922946491580030998),(84,9187293788211378331798),(85,1823976541990764550),(86,139104932995150),(88,409868250168680467),(93,1121530463070601422),(94,1121530463808798926),(96,1841990940500246534),(97,916183833466578105988018880562),(98,8302016730051875758218),(99,1625818158386462726),(100,307039356319764441765379637276),(101,2066251526631850197006),(102,1135009372893020214),(103,1085497266796880017),(104,9335137999114055860430),(105,76171477040524195503800350),(106,5030498143158111526688189019537422),(108,1121525515335147634),(109,12986944727638216384544),(116,51509653890049997393332488773183012898),(117,16321753051493542756696070),(118,12214255646),(120,123707273224246),(121,1441220604195110944),(122,34458297014635613919461382),(123,8080583733674698309770),(124,102266325909558),(125,856683827031219585549185794063),(126,337600155522743525643207075318131165749275),(127,1135009371148189728),(128,8080511673881502826610),(129,15100739608),(130,416),(131,511805451490984383320660867154115488522274),(133,337591016228111690787915248042127814549527),(134,344405636585889132083635024732124864577567),(135,1193225997186932651771756305909334795612250122),(136,1445724207648178236),(138,33070332911130015918315105878572698774638919147546),(139,1805998431794724936),(140,7018293133813522750213142809591839),(141,6490997543674864377344016712679456),(142,1135030811692597264),(143,337597330142431757359596737468186002448407),(144,563003285842821152),(147,1282438506385870561152142138621458365651607581),(148,139104395567159),(154,53175407677990016747974210532250222608),(155,4026990624),(156,3858418221483236265264885407569734608315736090),(158,1825612476385536330874805383479311),(159,136351656902713),(160,4464634540573118095392),(162,707150362641645626),(163,20106601917395091343323788918999220255),(164,1134987379708313724),(166,792357795734240164254402961440),(167,9335174030109292347470),(168,680106769611423799),(169,792356586808438597562869219360),(170,136905372278937),(171,86446239720617418101612566),(173,76169189635252962353954964),(174,113652235457531251960594505),(175,8634112174819372351602),(177,1139543211976310845),(178,29922832695026112912244742),(179,14020088512500852424763),(180,136904768364576),(182,119860660609139),(184,777502516148259315945191202842),(185,1013429773462618136),(186,450642212826580781818586660874),(188,53174150426113624603866135247999721487),(190,93702598165047054264844328),(191,13208413748962376736809),(193,2776769484514542246416970295562509913109561375),(194,1288047087694594062),(195,1288047087694561294),(196,129207314809039),(197,9150404802557564420126),(198,114859759901061978576609312),(199,65893320177534707198853134),(200,127007821758663),(201,247613398103517349159771635746),(202,34457485285838776661262342),(203,120410079911963),(204,623997043992400840645837717619),(205,337598992326523045658965520909663547424799),(206,792357796619792001923417751584),(207,1824012830304206920),(208,76171477058551791911370810),(209,1747451636638908488),(210,16617317566374689056132723329823137815),(211,960673812940915499691307376719),(212,1008908581716049953),(213,517972787999858726),(214,4126125166683064173639764228620411048397471778),(215,276899574096467042551266164047659264938238759592542240),(216,16174686353),(217,9335137998015014060238),(218,1017933924792713330),(219,53171574250564517535711672885842100230),(220,16926990841650492131721238),(221,9335137993613074735218),(222,12987070831176561827872),(223,563016481593032760),(224,8855450495535393464336),(226,10268860530),(228,63779392602162),(232,127007083249814),(234,8080619762471717273746),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,9335137998014544224463),(245,14905419600110310195234),(246,1837523629186318408),(247,136904701190279),(248,901329760961706433389148102732),(249,8855274911783164207122),(250,626472622171607635956560248947),(251,1080992561147732067),(252,194620672491619),(256,1324087979945549830),(257,390664928867130294257962794742765569982496),(258,7505368117057444026128615544143956),(259,1040418382992457758),(260,47521746744197034613650580761506676754),(261,5132046387855723455063258500120631),(262,127008761045127),(263,2810231493508846234917437925558201104174669841),(265,14942272545964605792262),(266,343043508290350041451459899711208093335570),(269,15089702383366206349318),(272,1612345298024603689),(275,299613227610234533879222730786),(277,139104932528309),(278,14942425704640249831496),(279,15053106169082507141192),(280,16712106153),(281,100955857835763100998164497),(282,14351814606019314769930),(286,14351832620417824284678),(288,15052993577442286829597),(289,9187577556224219463794),(290,7707625169460216035147098670899272),(291,1062978719373975691),(292,1139547611030405333),(293,1085496716705767610),(294,1053944578930204810),(301,8670902071378999722038),(303,1058466319492538482),(304,98967926169768),(305,120408737988662),(310,1116994972370288697),(314,71335294263840300300902575),(316,14698078355),(323,30225064172449968842620944),(326,517973337956999210),(330,1085494517749325969),(332,1139547611097555058),(333,34456525915544701768908806),(334,1139543212648210630),(335,136122750940485778154724214206602305159174),(343,11289668611578937106450),(344,307042076919304344603996602374),(345,145657469609199642671983077534381105168402),(346,247611886318976968973818789919),(347,36271648855103250889277464),(348,539798683504848137909903155339),(349,1010265462141132823407404638240),(350,626472622171607639805522198643),(351,435578046205519662110949182453532078579718),(357,963203790936997240536834424849),(358,164713947582160565438961470180779509432352),(359,2535600812172690388554471153336337),(361,309515236545922659105659748386),(362,16617317561419300461217300369379508230),(363,6288304630892586417713187142393894),(364,981886983817388059),(378,270248416054075421),(379,136903493369970),(380,1121523866068074670),(382,1139547061341495411),(384,117270416733627991049125920),(385,53330005327897),(386,32947139713105627372126242),(392,11437526317883373985814),(393,299616248301339463385859964953),(398,614054529363309102598229131288),(401,3357573164031870754841),(405,13355924648407215857675),(406,4868238871463770421848793187278858),(407,3449203),(412,71952335094390630085134960507564015639),(414,1414163272303001611),(415,94909974516707936260407322),(417,594277112176858269958474563615),(418,32989308600346),(419,18136064266755552825303066),(420,594281945260645027912400371744),(421,1139547610761756872),(422,355801964828868625),(423,594277112176858268857419423769),(429,11585073224685896048666),(430,14020088509751536082989),(435,19109802622441665846501988808920391706),(436,2515266397298923014271456770277404),(437,139104932921525),(438,9187564043224904753297),(439,124259512238194),(443,72543592795026644483366943),(444,1121530463137849554),(445,2676407966336750356629760034552116330610507782),(446,247603725516224686323537100806),(454,175925887434784),(455,131953878859837),(456,175925618933792),(459,1080966177365057587),(460,36574249064727902658232346),(461,136905372786869),(468,7600878292668978028559),(469,113808983597131),(470,436892599731879950),(472,58830449360938),(473,53175407677985481763499624481373290512),(478,9335174021861546049650),(481,1058466322848129171),(482,517946396499173414),(483,108816532174561988472799270),(484,37783175028475312430604319),(488,128108541395150),(494,2312442301262406305528384630046738),(498,2028466290842674116885172300431366),(501,12175256455500821782538),(502,1085494518957637836),(515,1053962723422486732),(517,1139543212648112304),(520,1639378441399263276),(521,1630361895557537869),(524,614091105900292572029103235270),(525,517972787932479526),(530,9187564043225106022514),(534,1504246261309063182),(535,15100780697),(539,1441220608355901472),(549,9150512881256066441231),(550,2176968032515577339926),(554,1121528813869957288),(557,117279012911864392695742502),(563,132505379938449),(565,12765628834200420999194),(566,1058466322848489614),(569,626470506219332373586554446000),(570,1504317179809054734),(574,1013393482733314071),(576,1522266157712302098),(581,1053962723623813234),(582,120407060537458),(583,14698569842),(585,14161174642),(605,1441184319908610073),(612,116009685147786),(613,13892763783),(616,1121528813869998255),(618,1139543210634641553),(622,1558295504352788506),(623,819754099772031030),(635,1441218405239021600),(636,1013396231512383511),(637,10067533938),(647,563013731606028348),(648,12987052816778052313120),(650,2535585955985303143781221217329166),(651,9297870661063897899023),(657,127008761258150),(658,136905372598441),(662,9335174029561348849864),(672,27808651491856696322809878),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(682,136904701190297),(692,563003285104230429),(693,13872496542763081728041),(702,8634112177563386011744),(707,126458133069938),(709,76473745650164370754699433),(711,4026925088),(712,299611714755715430779455815696),(715,14698496147),(722,792375319070627035314632597536),(733,32947139636544433371283490),(734,136901345615986),(742,9187564032779745624237),(743,74961665795205130460020768),(744,1139514620849135674),(745,563016481593196636),(755,409860003831472142),(756,127008224387187),(758,13960339591),(764,1441184320109928477),(768,32947139636544433706827810),(775,76171477279255118197964914),(776,28723388447),(778,1116994974383554617),(781,136905641074802),(782,136905640812658),(783,139104664330354),(790,1117027409843110003),(791,1135041810433212531),(792,74962293205176722878677106),(797,1693419988130267192),(798,1693419988130136120),(800,3758489632),(802,1121530463808970936),(805,1080983769818849307),(809,1711436585663037500),(810,1711436585662906428),(811,1711436585126035516),(816,16175079636),(821,128657559011467),(822,450647957179610338971116322833),(824,2213825479221526577166),(825,37783396411922744837668895),(830,9187527987488173162550),(831,14315123789751604543522),(832,2312442300355490579888528234397714),(835,15089887040847405711394),(836,3449143),(838,3514655),(839,3547451),(843,3481873),(847,517946396431958042),(848,1441218403963764753),(849,3318043),(850,916146359274931756155043266610),(855,1117015865104793657),(856,37783174879837282938126358),(857,1085496717980852429),(859,14794739135668052885538),(860,1121524415823773900),(863,3186983),(865,1751932143837470730),(868,1121528812528042168),(869,3186995),(872,3350835),(875,53330340937759),(877,3547447),(878,11437499272096421175334),(879,10551893412126692425745),(880,3416379),(882,15503376519),(883,2515266397298923009767857142906908),(890,3547457),(891,128108608643282),(893,72846488553454371031695569),(894,3285329),(895,3285353),(900,428),(901,12212194965348715659298),(903,139103993348269),(905,13651113095330338922551),(906,3514703),(910,3187027),(914,9335169523211465982067),(919,5534437603311664840718),(922,131951194357894),(925,120410215104712),(927,1058470171138973835),(931,3449191),(932,9150296712870456139806),(934,1794195),(936,1116991675178483832),(939,3416427),(945,132506588029042),(946,616564261504849560192244039702),(952,70730646661362233630933022),(953,708177871660773688811612012558),(954,63475173277808086433841299),(957,17594266599438),(959,563003285842886688),(964,14020088512500852293692),(967,126457931743432),(968,124259109650546),(969,139104932765865),(971,9298280541963685331113),(973,563016481593065532),(974,420),(976,18438295717155610491609113),(978,1135044010866016371),(982,8338874179505261527154),(983,542278794823679445675146977338),(994,14698586266),(1000,30790016974870),(1028,1121528812326477993),(1031,9187518995683692052594),(1033,10551785325185745502233),(1044,1441220604195176480),(1047,15638012054),(1048,14295441555),(1050,819735405792378934),(1052,837749804301860922),(1060,15089999657227509891106),(1062,16711614581),(1068,120410617774219),(1070,1135006073687965820),(1074,76171514199764861837590708),(1075,2176931990524217401358),(1076,1053962173465305238),(1077,139104395829436),(1080,2028471242300489109506482273075206),(1081,37781108803955435071840270),(1082,16643981342),(1083,8670987648569691291822),(1104,1116992773749678110),(1123,9187564043223227007144),(1147,8043708259925788049435),(1154,554663030920027897868583698464),(1160,1040451924674576498),(1161,86446239720617418101612558),(1162,196819561537571),(1169,1139531116543705242),(1170,1121528813870399654),(1171,123709756645490),(1172,3449209),(1174,436899746691670033),(1176,1058473471284658290),(1177,1139547061006008435),(1181,1121528813870293106),(1186,53332488618016),(1187,53332220182560),(1188,3383611),(1189,7505387888133931411227947395670043),(1190,139103389261938),(1194,14698496114),(1196,116562259992721),(1197,3547423),(1198,355801964828901393),(1199,131951864815675),(1200,136355549462585),(1201,13490135175),(1203,136904701657289),(1205,139103993176252),(1206,15101173963),(1207,1396182408629731366),(1210,7018293135022669957784852675117087),(1211,129207784546474),(1212,7600896314770914394139),(1214,37782510797050629058805791),(1215,1139543212648366288),(1216,1139527814250438770),(1217,1139543212648317130),(1218,3514721),(1220,76473708761179823500034248),(1222,11806479223651947700256),(1223,1080966175754780699),(1225,792356586586802898517040226336),(1229,138550948626493),(1232,986404880519848090),(1233,3383607),(1235,1058470170803470504),(1237,3416445),(1239,16980582514),(1241,1085491219147350155),(1245,15772377202),(1247,1139547611097473208),(1248,16174686381),(1249,139104932921458),(1252,68723436568618),(1254,1085494517078286505),(1257,32040223802816536584192010),(1258,6368939089060312379133258705018920),(1261,8633787858466026315806),(1264,837768498281513018),(1265,139102516641906),(1266,72846340956976084891861126),(1267,810742502202261534),(1268,132505111175335),(1270,17594266632214),(1271,68723436552224),(1274,1135039063399211180),(1275,3383667),(1277,4612208486565724749856),(1279,120410684883144),(1280,3039543),(1281,132505379938511),(1284,927827290380279867),(1285,129207784136843),(1286,9298275992726473170974),(1287,1117021357562339383),(1288,13651153631026661179442),(1289,9335169526511208620205),(1290,98967590625448),(1293,1139539913509036205),(1295,72846488503903778604712080),(1297,1139543212648317098),(1298,63779392733266),(1301,8043618185727237677083),(1302,139104597450987),(1303,1085495068646342832),(1304,8265123232005697019962),(1306,111830102944390724457275474),(1307,1139543212648366256),(1309,9298276019114752237646),(1310,16980082805),(1311,16980476085),(1312,11585073225236054728730),(1313,8634112154473641828406),(1314,9335137998015349252265),(1315,1085497268072161425),(1316,1085496717980590253),(1318,129207314391179),(1319,16175079631),(1321,139104932765884),(1322,13893181590),(1323,132505044336841),(1325,1135044011469906035),(1326,1139547610493149365),(1327,139104396075189),(1328,1121528814205984944),(1330,1630431714076123171),(1331,9150670557827942711496),(1332,1121528813870227632),(1333,123709286867094),(1334,14697947250),(1336,32989308665882),(1337,1139544862318485692),(1338,1139539913509396685),(1340,16710967353),(1342,1121530463741853896),(1345,16980582581),(1347,139104932954293),(1348,14698070130),(1349,129207314784410),(1350,9298276025712023183453),(1352,1441184869798633497),(1354,14698102898),(1358,563003285842837578),(1359,127007620407462),(1360,16980541613),(1361,16926990841650492131688462),(1364,7505387856700126030729720984199195),(1365,1098995420422660244),(1366,1121528813870252208),(1368,8634112156672665083962),(1369,10551803340134145040406),(1371,120410281820299),(1372,8634058098081557733406),(1373,1139539913509298381),(1374,12765628834750780792858),(1375,1121528812594897041),(1376,69521278363136448215449715),(1377,432),(1380,30225285546889652440727562),(1383,409860003831472150),(1384,436899196801646618),(1385,12765561280205473407007),(1387,1441182120080048145),(1391,517946946456313882),(1394,1013424829016227954),(1395,1085496717980950733),(1401,1017928976990388338),(1402,1072108970797892674968132771862),(1403,1720455),(1407,1466515),(1408,129207314800794),(1412,136904701657257),(1413,9298280541963484291187),(1416,136905574195431),(1418,12986944727088460570656),(1420,30225396254380090508771338),(1421,9298240006267967209642),(1422,1058466322848080019),(1425,14295416946),(1427,16711065657),(1429,6715326496793754263686),(1432,124806650757288),(1433,3514715),(1434,1012672735531866478068896120864),(1436,1139544862251368652),(1437,98967590600871),(1438,1666466566462398514),(1439,1121508470824583282),(1441,132506251927697),(1442,66524144861216),(1443,109412029908202684592807978),(1444,32989040082969),(1448,517946396499173398),(1449,199018853261347),(1452,130306826453197),(1453,413),(1456,321),(1460,120410550681714),(1461,11437499272096421175318),(1463,1622039),(1473,139104932503705),(1474,927840490828922958),(1475,15503794326),(1477,136905372401833),(1479,1630361895557636173),(1480,981870484633411611),(1482,75264524642109965081100456),(1484,544988887400448032),(1486,1008905284121591904),(1489,544988887132012576),(1491,9298240006262598221958),(1497,132506655146185),(1510,15503401095),(1515,1121528814004502732),(1519,1058470171944280203),(1520,139103993151661),(1527,139103992914077),(1532,1522279352187379730),(1537,792729752825872427),(1538,309514329630138465305336471574),(1539,9335137998015349260457),(1541,792729752825061391),(1542,921139219441970303187357696050),(1547,549957784193497929607120731413282958934050),(1549,1139543212648169648),(1550,1085495068646301872),(1556,123323642009937538569273382),(1557,15100747921),(1558,1116992773615460380),(1567,136905372786872),(1580,1117005969499996217),(1581,9150404814659709632569),(1584,9298280511173198815356),(1585,131953476337832),(1586,72538648572195291275821096),(1587,5050916749743348250800121921994896),(1589,708177872841491411418101317646),(1590,6862891436128740794384),(1592,981883686357368922),(1595,9298145417475747004540),(1596,9298140900131283918875),(1605,183),(1613,16644497528),(1614,851282596570955932),(1616,1085496716705276043),(1621,9335174029561080586447),(1623,1035948325114331336),(1626,15503999111),(1629,75264524642109967161540760),(1635,159),(1637,950328247362216010),(1647,8892168412026620747834),(1648,187),(1649,792729753094307879),(1650,1117015863494377505),(1652,139104396075196),(1664,10551893412126692392977),(1665,1040451924406165709),(1666,96768433111182),(1677,10551803340134145040398),(1682,1139547611097522389),(1683,1121528813870252205),(1684,9187564045425672847533),(1690,9335137963375833579550),(1693,15100780689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc107820b0035 0x82e645801f10f2 0xa2c3208a5f18b5 0x287c1408c8b148a) (w 0x5ec1c282fd0b7e 0x95402e420f9916 0xcec04b81bd0d26 0x252434b8985046a)) (q (w 0x1bac37886f3025e 0xd6407980d50ce2 0x243c154844910ce 0x215c44687c70896) (w 0x2d14447405d82f6 0x1d0c102409793de 0x45e08b819f0e3e 0x232202ec09700b9))) (q (q (w 0xb2a02ec05d012e 0x19fc3468211846a 0xa0c04f83090dc6 0x2ac3634229850a) (w 0x25f4073823f8116 0x4bc09582290d62 0x243c154828301aa 0x215c44687c70896)) (q (w 0x8ca06ac17b11e2 0x2b0c384895b0e2a 0x305c500817c8453 0x31dc25a417d8d82) (w 0x5f4055803d0dca 0x2a8c06e80e501ce 0xaa41878283050a 0x223c42d88f30f92)))) (q (q (q (w 0x112411442558aa6 0x124452688348453 0x3743fa86e5096a 0xa141018d011a36) (w 0x7c41987b10506 0x82c1ac8c8b0b2a 0x8b40be42038c0a 0x87c1e681db04a2)) (q (w 0x25f401189fb0a9a 0x80c154830f0282 0x154c12a83590c0a 0x83c02e80d5003e) (w 0x80e2ca8c8b0416 0xc3c03e81810d61 0x5ec10183a90a2e 0x82c107805d01aa))) (q (q (w 0x232a02ec5951916 0x17445f887d00f6 0x83c1058c8b0b2a 0xf344d5802880bb) (w 0x504014c6ed0942 0x2634439802313f6 0x1bc1ac86050552 0x1eec47488810d5e)) (q (w 0x17446e88e7117a 0x7c266820b041e 0x301c4f0405d9916 0x35602d8a5f19be) (w 0x68c3a1871d0409 0x144425e81168407 0x24a44c2863d037a 0x1bac37786f313ee))))) (q (q (q (q (w 0x7c26685530722 0x181444b88931132 0xd8c08341179146 0x68409b87810986) (w 0x181430a883716b6 0x45c083c8a3114a 0x185444b80d5114a 0x7c2ca855310f2)) (q (w 0x1d4206ac05d1916 0x223402d801b148a 0x137c37b8a1a80b7 0x6c1488a45146e) (w 0x1394091805b0732 0x297c32f84a706a2 0x16fc52383a3145a 0x165403d405b85fa))) (q (q (w 0x45e446890f11e2 0x144427f822d0405 0x26ac4c28789037a 0x1bac37686f313ee) (w 0x3a101c6051106 0x20a410e828704ba 0x1814101843701e6 0x220c419888f06b2)) (q (w 0x3e2ca84cd0aa6 0x1fe526807f09cd 0x48c0658c0b067d 0x37440681d100fe) (w 0x25bc5b5805903f6 0xe4437589a31292 0xf1203fc30f0552 0xd541a98287042e)))) (q (q (q (w 0x23cc42d830f012a 0x944055817c8197 0x2dac19d8019042e 0x1bac4d1894912de) (w 0x4bc09580cb09ee 0xc3c15485950aa6 0x8fa065c8f310b6 0x1b840c2833f00e2)) (q (w 0x1b7436c86d50d1a 0x3940738287042e 0xe640dc835506a6 0x216c479807f0196) (w 0x6c14880950b2a 0x8ba03fc30f0552 0x39c261854d0182 0x27ec097812b03b6))) (q (q (w 0x25f435880230282 0x1fc1ac860500fa 0x45c00782a9061e 0x17404a80d500b6) (w 0x21c2007c01f1916 0x39c50884c30a06 0x27dc01189fb025e 0xaa41ac807d0d62)) (q (w 0x316451d88cb0dd6 0x22fc41d819d10fa 0x35402d8117001e 0x3e00f8c8b00ba) (w 0x5044fd81250051 0x181403e898d0046 0x23a444086af06b2 0x16c00788dd11ce)))))) (q (q (q (q (q (w 0x1334645805d01aa 0x8e44f800f803e 0x86c3a281f90099 0x293423c87350022) (w 0x5ec091898f09ca 0xa63a6884f0b2a 0x1f9c5268bcd0e69 0xa41cc831312be)) (q (w 0x7c3a683971112 0x3c6458553120e 0x1ec487400f8046 0x2442011c8f1111a) (w 0x7c2a18a75129a 0x123c3c8860e8053 0xa600f80290a86 0x622007c039001e))) (q (q (w 0x16fc499404d83d2 0x2cac217815880b7 0x2bdc25a885904f2 0x19841d0848509ca) (w 0x322c0bd801f001e 0x10042648a9e80bb 0x139c2728a6b0e4a 0x227a03ec52f0f8a)) (q (w 0x30ac3d3407f80ba 0xc4c1ab810312ba 0x40a04ac8890732 0x32e07881cd0626) (w 0x25443e8a090731 0x1f429981230196 0x4941cc888880fb 0x2e9a04ac8071336)))) (q (q (q (w 0x12e41df84b50922 0x29341878b5101ba 0x7c007809501e2 0x7c007807f00fa) (w 0x3e645805d120e 0xa202ec2ab0279 0x3e0038039001e 0x101c1f68485003d)) (q (w 0x3c2a4801f05fa 0x101c5d989fe8053 0x27fa03ec54905fa 0x1fe0a584e5156e) (w 0x223440582a900b1 0x8a414340959146 0x272410e83090472 0x243c15482b51052))) (q (q (w 0x215c451888d11ce 0x1bac044819d11e2 0x32e645800f16b6 0x225c43c81071689) (w 0x216c479813481ab 0x20cc2c84107911e 0x20a421b835d1106 0x8a40838605131a)) (q (w 0x1a245ad878d0dd6 0x3540a680970f3a 0x1f40ce80890196 0x2d6c375801f0aa6) (w 0x3a203ec00f1916 0x1b741aa8353042e 0x25841cb8b4509ee 0x1bac42788ed1112))))) (q (q (q (q (w 0x227c3ce868916b6 0x154c03e8c8b120e 0x12f415d407d800e 0x32e0de851103da) (w 0x346c55980710469 0xcea064c0c90346 0xe403e40d58472 0xd5c1a385f880fb)) (q (w 0x45e5ad86eb024a 0x123c0688b690bc1 0xd1c0918a9481a3 0x34448783591052) (w 0xad41408b5b0dd6 0x7c46488f110ae 0x228c0bd8ce500fa 0x4d64838c8b111a))) (q (q (w 0x5061c289cd0375 0xdba09ac0390269 0x123433581e503ce 0x1354203414d891e) (w 0x2d1411482810f66 0x56643c848f1126 0x85c36882d712dd 0x261434482870196)) (q (w 0x1e74114836304b2 0x22945a286d70c22 0x224c41b889902b2 0x4d4007861510f2) (w 0x56603e801f1916 0xc3c0bec03f0899 0x5341df81408313 0x6241314141836a)))) (q (q (q (w 0x6260738186829b 0x1f400f814d02b1 0x23a20accc8b026a 0x4dc3ff83590282) (w 0x225c44086af022e 0x3c00f817b02b2 0x53444f8c8b00fa 0x322c09a807d003e)) (q (w 0x27b203ec039000e 0x302028c77b00a2 0x30602880e701ca 0x346c61581170751) (w 0x1a3430a813f185a 0x322c03e8709026e 0xa6014899b026b 0x27b441b805d1125))) (q (q (w 0x5845a887d10ef6 0x10bc02ec13f08fa 0x7c266802901e2 0x4d2014cc8b00fa) (w 0x172014c029071e 0x14cc01480f1039a 0x322c03e801f099a 0x1fd40bc8d1a8053)) (q (w 0x3c245866080bb 0x3e00f802900fa 0x1bac02e8117100d 0x176384868d16b6) (w 0x174078896102f9 0xa4645807d113e 0xaca007c00f003e 0x220c41982c7015e))))))) (q (q (q (q (q (q (w 0x49408b80591566 0x4dc2c78c2d043a 0x1a3c384868d1336 0xe4007401f9586) (w 0x25d444b400f800e 0x21e2014c8951126 0x28ac08a405d9916 0x322c43f888110fa)) (q (w 0x414599875700ba 0x3c2a381b30e12 0xd5c17a407d8c9a 0x13940918344826b) (w 0x28b432f84a706a2 0x288c11b80f900b6 0x3c2a385bf057a 0xcdc159405b80fa))) (q (q (w 0x16cc36b828d0632 0x180c32e865906a2 0x17d42f782ad0546 0x221c521840708f2) (w 0x2204441888d1066 0xcbc02e8c8b110a 0x1f417e805b0f3a 0x2d84047405b801e)) (q (w 0x3e602d88a300fb 0x3e4516860300c1 0x151c51181b3046e 0x51a030c05b001e) (w 0x28240ed87fd1002 0x254520869f022e 0xb9416c802902a6 0x1c245998b5b0dd6)))) (q (q (q (w 0x1b9a014cac30d1e 0x2d1c0bf87d104a2 0x2ac408f8b4509ee 0x228c44e86151136) (w 0x225444c88371126 0x1d1c5ad86eb05ca 0x3c08287570f3a 0x452014c02902c2)) (q (w 0x3e63848b330266 0x1bc49683ad0191 0x1a941d985110c0e 0x20fc46788d911a2) (w 0x1cdc37582e501f2 0x1a24384868d16b6 0x326154879d065e 0xeca07cc19b1175))) (q (q (w 0x210c46e88e70dbe 0xaa407c80c90136 0x2d6c37582e50052 0x1e7434487090d1a) (w 0xa600781050eae 0x1a1c0cf824101b5 0x17c2064c36103d6 0x36e1b486090592)) (q (w 0x5fc12c84bd0192 0x2d1427b8511005e 0x225c30a889b1562 0x226441b88931146) (w 0x1cdc37582e50c9a 0x1e74197874716b6 0x283c29e88f88193 0x19741a8813709ee))))) (q (q (q (q (w 0x11e42fa85f30c06 0xcbc5ad86eb080e 0xbf406482a90f3a 0x3c02d80610052) (w 0x10cc14e40298c9a 0xfec0b68a670746 0x151c35985bf1306 0x1fda02dc029001e)) (q (w 0x20dc44c8a31024e 0x36a030c895112e 0x12f4261806102c2 0x13dc140825900aa) (w 0x21e430a8b4502fe 0x20dc44c864d1916 0x2ac444d889d112e 0x1d1c4518ac30dea))) (q (q (w 0x3c02d879d065e 0x32652b873a80c3 0x16cc2cc80db87b6 0x21e427b83510cbe) (w 0x1d5c03082fd1916 0x2ac456181050dea 0xa400788a3113a 0x2c4158406180b6)) (q (w 0x179c00983b10b32 0xb5415b40f9959e 0xe944a384990ab2 0x10f422084431406) (w 0x1d5c07c83db07d2 0x2b4403480130e8e 0x2b3c29e879d020a 0x23e448081330bce)))) (q (q (q (w 0x3c478885711b2 0x2b4c20a80f8824f 0x1afc0d141418b32 0x156435085730402) (w 0xe943dd84990836 0x10f422084611406 0x1d5c0a083db07c2 0x1bd403480130e8e)) (q (w 0x2b3c3ce81051666 0x237c3848ac30bce 0x233447088dd11ce 0x133c51a41418afa) (w 0xe945cc8ba30ab2 0xf6c21e84410886 0x1d1c197875701f2 0x1a43ce810515a2))) (q (q (w 0x28ac4438a43031e 0x49c645888510fe 0x1934007817b0282 0x3e6030805b0052) (w 0x1a7c0348c030035 0x30a0a0c1330bce 0x2344352853d0c6a 0x1540fd80630282)) (q (w 0xcbc14080dd12de 0x2d1422686890e8e 0x49c18782a90f3a 0x16c014864d001e) (w 0x1d202ac06101f2 0x8ec375829f0d42 0x2d6c00b80e50472 0x237c2f38acf0d3e)))))) (q (q (q (q (q (w 0x238442188dd11ce 0x3e402a88cd0136 0x16c0148423001e 0x6bc446405580c2) (w 0x166464d82390b66 0xcbc3ab80db0762 0x14f43ce81050e8e 0x23c442b88f91202)) (q (w 0x30e17e864d001e 0x2aa207ccc8b110d 0x322c52184b308f2 0x10fc034818701ba) (w 0x48c3e28a031342 0x1e7419787090d1a 0x196451f862c824f 0x322c52185990b66))) (q (q (w 0x3e409389ed01ba 0x59206dc2fd01b6 0xf6c2cc859d0476 0x18c07285b30192) (w 0x113400c82170cbe 0xd441a98355005e 0x2d1427b830f12de 0x1a243ab80db0552)) (q (w 0x2d6c3ce81050dd6 0x15406182fd001e 0x66014805b00c2 0x6a031c1231295) (w 0x1b74126828119c6 0x22043578129168a 0x18c0c280691916 0x1a34344832f0eae)))) (q (q (q (w 0x2384384879d020a 0xc06180190afa 0xa402d806100aa 0xa644f8019801e) (w 0x6400d837f1111 0x614605869e80ab 0x25bc14081fb0c96 0xaa400d8907168a)) (q (w 0x1c24346801900aa 0x19fa02ac79d0d12 0x16e099823d119e 0x223202ac0550051) (w 0x4bc196406186fe 0xecc1aa81fd0dbe 0x6c27b844d0dba 0x322c4448961072e))) (q (q (w 0x231442788ed11ea 0x1c243468b5b0dd6 0x241c007879d0d12 0x21da014c0290032) (w 0x2c02031c54706fe 0x37426540c38246 0x25844448735089a 0x322c44f80030e9a)) (q (w 0x6602a80190052 0x21e430a856b1669 0x224c30280cb1916 0x20dc45188a51136) (w 0x2d6c3c087371132 0x194a014c00f0032 0x8f436f40558c02 0x7fc10b82870cfe))))) (q (q (q (q (w 0x13dc4b7835306aa 0x223c479885b0552 0xc6430040c991f6 0x20a421b86531066) (w 0x18144c681bd06b2 0x67401180970192 0x1cdc37580291916 0x1c243468b5b0f1a)) (q (w 0x165400c879d0d12 0xc641824023801e 0x27bc21b86550ca6 0x23a430283591052) (w 0xa644b884311ce 0x2d6c375878d0046 0xf22011c5950032 0x32648788d9151a))) (q (q (w 0x32443b807b00c1 0x23c4451890f06b2 0x130c12240618b2a 0x13c4090877f097a) (w 0xb4a064cb5b0f1a 0x13dc31d85d30aea 0x21e430a85b30986 0xfec03185a90342)) (q (w 0x226c30280c9112a 0x151c44c8837114a 0x2d6c3c086eb0b2a 0x1042d2805281b7) (w 0x13dc19f835306aa 0x2b3c6458097111e 0x31e4479885b18d6 0x2d6c375817b11b6)))) (q (q (q (w 0x1e7434487090d1a 0x16ea029cac30d1e 0xc64281825d107e 0x10dc33986530a1e) (w 0x18141ac89ef1052 0x2d6c3c686eb00a6 0x3e611e867e80a7 0x1a84141835301ce)) (q (w 0x41c27b80a3067e 0x59c479885b111e 0x16c404b85b3046e 0x14c1fd80630b52) (w 0x16542a3806101b6 0x1a245ad878d0dd6 0x3c561868f0f3a 0x2d6c375878d0052))) (q (q (w 0x8e01185950032 0xc1e1808d1071 0x16d4167844e8053 0x32c18085d3128a) (w 0x1b4436586fd045a 0x2512029c6cd0d9e 0xb4c25e82270826 0x5fc0d0863b06ca)) (q (w 0xabc172830f09ee 0x5742f880b700a6 0x1d1c1978757086e 0x41437a89850f02) (w 0x1c245128b5b0f3a 0x226c5588ac30c0a 0x20dc451889d114a 0x1c8c24040539132)))))))) (q (q (q (q (q (q (q (w 0x39424f86870282 0x17c41a9835503f6 0x5fc14087d10bea 0xaa418784f70dba) (w 0xcbc645888f012e 0x1e7437a86db0e8e 0x216c4818ac30a7a 0x14c47d890f11e6)) (q (w 0x18600780190046 0x18e11c85b70b35 0x4bc33f8211050d 0xdfc44681710612) (w 0x1d5c10e80630036 0x27bc09b868d0d1e 0x1c2429e8ac3020a 0x23c442b88f91202))) (q (q (w 0x8c029806106b2 0x152065c00f0032 0x1e3428183170632 0x2d6c4f78673026e) (w 0x64a02ac84b06b2 0x2214441883302ba 0xc5c18c835d1486 0x1d1c28184ff061e)) (q (w 0x4dc02a87810f1a 0xd645ad879d0ce6 0x1840658c8b0c0a 0x3c00c802300a6) (w 0x2e3c24e819280a7 0x10dc0ae835d043a 0x1d1c3ab81370f36 0x289437587810f1a)))) (q (q (q (w 0x1e74082835913de 0x237c474860516b6 0x225c42188dd11ce 0x8c029857d11c2) (w 0x232200cc00f0032 0x293c297844b08ea 0x4d438a880b1a76 0x16a411b83db0e12)) (q (w 0x8e2a385bf1446 0xcc42cd84110761 0x1a1c3b3877d181a 0x1e74197835306aa) (w 0x8e412e859a80a7 0x18610b81aa80ab 0x4dc3208053043e 0x10bc09f40cb8a7a))) (q (q (w 0x1d5c0658c8b012a 0x240456181050d1e 0x215c47880190046 0x243c451800f11f2) (w 0x4c02180aa8047 0xcc44f681850762 0x1df460682ad0666 0xd4c1aa868703d6)) (q (w 0x1e7419787090d1a 0x8e01189068087 0x2565ad86eb0235 0x36e401842f0fc5) (w 0x48c60d81f50df5 0x16fc2c783450502 0x33a41a88a23046e 0x3c2a382bd012a))))) (q (q (q (q (w 0x1ac0c240958032 0x38406f82bf0156 0x7ac33f82870596 0x37c142811c81bf) (w 0x10bc3f5831b0c82 0x22944cd835306aa 0x2d6c375885b11e6 0x274a070c7090d1a)) (q (w 0x20343b981350082 0xc6c18c87eb085e 0x38409b858f062e 0x22940bd87090d1a) (w 0x11f45b5410791e6 0x165404a81068237 0x198204ac0190046 0x1b7c48981231246))) (q (q (w 0x224a083c42f00de 0x30ac3d98107149e 0x93208ec7090d1a 0xd3457a89791366) (w 0x5fc23e8813050e 0x1fdc1b0837f10f2 0x1c243468ac302f6 0x20dc44c879d0e8e)) (q (w 0x9b432082590fae 0xda416487d0824f 0xdfc43c817f08fa 0x1d1c509812702c2) (w 0x226c41b88990f3a 0x9b432082591562 0x47600d8351023a 0x47409b8c8b0c29)))) (q (q (q (w 0x3c04a80190046 0x41c52787fa823b 0x41e2178c2b0f4e 0xc6c384868d0206) (w 0x49e1ab83510032 0x1f2c06f857500c1 0x201440187ef1002 0x5061bf80f080c3)) (q (w 0x2d6c375811b00c2 0x1e7434487090d1a 0x1c2434681070c82 0xd4c1aa81270036) (w 0x8c00c835106ae 0x18608e800f012a 0x7aa083c37f1859 0xab4055837f1106))) (q (q (w 0x76c12880410026 0x4d45598d1b00b2 0x1a3c384868d020e 0x13dc2c7801b1586) (w 0xc6418b8b5b0dd6 0x50400c4107826e 0x18427b81070036 0x8c5ad86eb023a)) (q (w 0x164156821480c3 0x1fac217880d024a 0x4dc18b831b0632 0x2294561868f01c2) (w 0x8c00c809500c2 0x1f9a04ac89f00c3 0x10bc1c740e18636 0x8fa08dc0e1020f)))))) (q (q (q (q (q (w 0x9440208013055a 0x2acc68d805903b6 0x1a3c384868d026a 0x10bc403411d9586) (w 0x386070811d024f 0x34ec3e1828501bd 0xe3c42788ed0fce 0x1c243468b5b0dd6)) (q (w 0x46c320835506a6 0xab40f94107820e 0x1a3c0bd880700b2 0xc6c3f3842f1586) (w 0x6404a8107026e 0x37a011c0610046 0x12ec5a187c70506 0x474405842f0fd2))) (q (q (w 0x228c4f78829043a 0x2d6c37588f110ae 0x10b202cc7090d1a 0x16cc03785d3081e) (w 0x177c3d984431126 0x89c69d85e3183a 0xd9414084c10ae2 0x19040df863b1336)) (q (w 0x193413687d7026e 0x1c2438a87810032 0x2d6c37584370c0a 0x3c44d88370046) (w 0xc64284860080c3 0x4dc2c7879b0ca6 0x184217899b0fee 0x18143c6864d106e)))) (q (q (q (w 0x642ca8059086e 0x1860118b5b0dd6 0x177c2dd85711229 0x16cc12e841501b6) (w 0xa0410e811d0636 0x27bc414879b0ca6 0x181421b806106b2 0x1bac3c6874700b2)) (q (w 0x8c0078b5b0f3a 0xe3202cc5950032 0x37a030c5b30222 0xc7204ac21d062a) (w 0x202c172812506b6 0x2543f4842f003e 0x1bac347875700aa 0x41409b821d0d1a))) (q (q (w 0x1c245ad853d1586 0x228c480835913de 0x3c478885711f2 0x164011864d0032) (w 0x194c2db86b6812b 0x10bc157899b0d9a 0x1934136830f0632 0x174a06fc8371132)) (q (w 0x126c11385b5171e 0x4dc0df863b06ca 0x10dc2f880b701be 0x1e043c6832f0eae) (w 0x1e740828a250dd6 0x226c44e8ab116b6 0x16ea05bc605106e 0x322c00f40df9096))))) (q (q (q (q (w 0x97408180df085e 0xc5c18d8653082a 0x4dc3cd878d043a 0x18143268b5b13de) (w 0x16404a80b706b2 0x7e011800f0032 0x241c1ac80e1026d 0x1274632405993de)) (q (w 0x23d429e8a2502ba 0x194c20a825d00b2 0x1e343a3821d062e 0x27bc09b879b0f02) (w 0xd643028b5b0f3a 0x7c00c8907113e 0xaca00cc023001e 0x27b453880af0546))) (q (q (w 0x1bac047805c803f 0x228c63c864b16b6 0x224c64580fc8047 0x21a202cc51b112a) (w 0x278c57983a3003a 0x21e427b835110d6 0x228c00c80591916 0x3c2a28b5b0dd6)) (q (w 0x760118c790c96 0x225c011c7630c95 0x7600c800f003a 0x25ba02ccc8b1455) (w 0x39c02d805d83fa 0x113412c83530666 0x20fc5a2830f09ee 0x1a245ad86eb0266)))) (q (q (q (w 0x236446880590f3a 0x76007801d0266 0x10fa02cc0191529 0x48c02c40959406) (w 0x279425c401d803a 0x21ac1d18963105e 0xa041a887d71646 0x21e45a284f701c6)) (q (w 0x1bac452801b06fe 0x227c4f680dd16b6 0x3c451801d0032 0x2de1d7898880b3) (w 0x15144a68a030832 0x4542df80ce81bf 0x179c464801b0896 0x1fa44c087091666))) (q (q (w 0x13e447388d90646 0x27b444681171016 0x2da070c90f1916 0x1a407080951406) (w 0x45c40589810bce 0x223446c83230fd2 0x1d5c483890f1916 0x7400c800f020a)) (q (w 0x187c067409580b2 0x23c51683850752 0x11ca047c17b0b7e 0x12e405bc3a3105e) (w 0x13dc140835110d6 0x146c5ad86eb168a 0x12e433080b6819f 0x13dc140835110d6))))))) (q (q (q (q (q (q (w 0x2de5ad86eb168a 0x21fc443846b10f9 0x25343d68479016e 0x1bac27d808f0a8a) (w 0x61406e8b3316b6 0x322c4f687090d1a 0xe8a047c00f0032 0x12e412583af1646)) (q (w 0x1ac0db40b781be 0x37405b808e81bf 0x23e00c800f13da 0x23b446a804f1111) (w 0x13e4f688c5109e 0x1b7c44481c111c5 0x23144f687090d1a 0x2540478c8b009e))) (q (q (w 0x1d2027c01d00b2 0x1cd4072803d01be 0x213c4768889000a 0x37426580130846) (w 0x16404a808f0032 0x2d6c37589ed009e 0x322c384868d030a 0x14cc4744005803a)) (q (w 0x216c47988cb028e 0xdc1d1403d91b6 0x256405280a700ca 0x1f2459181cb007a) (w 0xa0440680df0fd6 0x25c08b80e501c6 0x1bac06e8c8b111e 0x2d6c4f680690026)))) (q (q (q (w 0x23cc42d88db0bce 0x7400c8095000a 0xfc4f6400580b2 0x16002801d0032) (w 0x322c4468347026d 0x228c1ac88d90266 0x18d4166401d800a 0x48406481bd0622)) (q (w 0x1cdc04d811f0efe 0xc3c5a2879d0d12 0x263444a88371132 0x8c5ad86eb1456) (w 0x28ac4c6889b0b2a 0x1dd201bcb5b0dd6 0x18c424980ef15fe 0x17b43d9889f1942))) (q (q (w 0x4842e78443059e 0xb64091809b09e2 0x8c44a88371132 0x2d144c6803711ee) (w 0x2d6c375817b1456 0x11f4217899a8047 0x225443c811f09ee 0x19345ad86eb106e)) (q (w 0xc640ba4037800a 0x25c414898d068a 0x1654038803706b2 0x27b45ad86eb086e) (w 0x6400e8023030a 0x3c64587090d1a 0x225a01bc0050c9a 0x10f42218ae50242))))) (q (q (q (q (w 0x225459183a307e2 0xf606e84b9075e 0x20cc057804101d5 0x263453883450636) (w 0x67401e83591052 0x6140348013006e 0x1bac346802313da 0x3c6458b5b0e12)) (q (w 0x7400c80050c9a 0x137427a8194803b 0x1c41f18abd0162 0x1a340c280131666) (w 0xbb2011c9ed0e12 0x19fa01bc31107ba 0x39c11a829b00ba 0xde098812d006e))) (q (q (w 0x14c201ec4f10095 0xf444b81cd15ca 0x374071819d0fae 0xd9401b89ed0046) (w 0x185421b84f71336 0x228c44d889510f2 0x1e743448899106e 0x3c5ad86eb0112)) (q (w 0x322c00e80050c9a 0x4cc4c940238032 0x82443f40379456 0x2bc020801300ea) (w 0xd140c2834703ba 0xdc33689ed14e2 0xd64414813f0212 0x224384868d0046)))) (q (q (q (w 0x143268b5b0dd6 0x194a002cc8b003a 0x4f200ec5510a9e 0x8e3e8877b0166) (w 0x48c00c8a950009 0x1400c803f13da 0x6652a83a2800b 0x123c004825f03a9)) (q (w 0x30141d585408013 0x1c002403789e2 0xa04042858e800b 0x15ec0cc404b946e) (w 0x13c0b48aac809f 0x166002857b0096 0x25fc321862508cd 0x349c14a845480bb))) (q (q (w 0x56c04e817680cb 0x27b40ab88650246 0x2c4406e82df0956 0x1a3458584b5187e) (w 0x1d600284670e12 0x15ec02c805d00ca 0x34941d14059800a 0x2a1c4e08b3a80cb)) (q (w 0x19453485c90446 0x216002892512ce 0x2ab44f48277052d 0x2494042804f1a4e) (w 0x13e00280590a92 0x231c1488a5d1729 0x15ec6938aad052a 0x2146928466810b)))))) (q (q (q (q (q (w 0x2ab414882f8810b 0x1642a4804f0af6 0x13c0428075000a 0x13e00280590a92) (w 0x109202cc57b1385 0x134400d40758a4a 0x1402780330113 0xe1c0868c62809f)) (q (w 0xad45c18555071e 0x22241a787e715be 0x231444f884f11da 0x13c64580050c96) (w 0x22241ac8ade811f 0x2563258909113e 0x25e44a81211149 0x13c0478c8b0129))) (q (q (w 0x4cc01d8908811f 0x27646a889f118a 0x272039c0730311 0x13c047809d935e) (w 0x13e02788e3000a 0x7c412b86c30ec1 0x1d5c58a80910b32 0x41439b868d0762)) (q (w 0x22745ad870907c6 0x7a052c8931562 0x1d5c065822100a6 0x1e74082853d0e8e) (w 0x230445f883b1186 0x1e3a00fc0050c66 0x4843bd84271996 0x126400883e4814f)))) (q (q (q (w 0x12e43978ac10782 0x29c06e81810f1e 0x111c09c8a5b025a 0x1c24090868d1666) (w 0x20dc452889309e2 0x161459f40a79132 0x119c2f085e30b82 0x29e0538894815f)) (q (w 0xbac140823719c5 0xaa41b382b5067e 0x232c479885b0036 0x4cc034803d111e) (w 0x1a3c3ce86890bce 0x1ec46d40b39586 0x29c05988cf10fe 0x2ce2a385950366))) (q (q (w 0xd4c1aa85a50305 0xd0c1bb82b50d3e 0x1bac42788ed1112 0x143ce868916b6) (w 0x231400281330166 0x227c46a80050166 0x322c02780050166 0x2be14880ae8167)) (q (w 0x224c2c382290f66 0x8a401d87c8816f 0x8a43dc403b8266 0x161c4d780af0076) (w 0x26bc01e88ca8077 0x2dc01d88bb11ee 0x322c027817b070a 0x2cc04e80b3000a))))) (q (q (q (q (w 0x1934053403b800a 0x2760028895014a 0x22c2a581a70349 0xd543be86c7181a) (w 0x30411a80ab06a6 0xaa434f8a4101ca 0x4640488a6501f6 0x374009803d003e)) (q (w 0x18cc0998acf0bce 0xcbc3848b330d1a 0x1d5c561868f0f3a 0x7e04e8005020a) (w 0x17d430184790179 0x234c154853d0d4a 0x27400f88d110fe 0x7e002879d065e))) (q (q (w 0x464520835506f5 0x2b0c34787091666 0x2b3c00980dd0266 0x227c46a88c50bce) (w 0xec645804f003e 0x1dfc5fc8a9c803f 0x438f89af114a 0x1a34058809100e6)) (q (w 0x21e444e870907c6 0x43a000c8371126 0x23cc42d80870122 0x2ccc481888f1196) (w 0x1c24567803d0d1a 0x4cc2a2817b077a 0x93c63840878002 0xc242de8b8b00b6)))) (q (q (q (w 0x1f7418383470616 0x236c1ac80791052 0x2d6c375883f135e 0x22ec384868d00e6) (w 0x16e043889510fe 0x7c02d808711a9 0x322c02780050076 0x2e7409488e8803f)) (q (w 0xce40aa80a91052 0x1eec11a88e30396 0x37403780710ffe 0x2b3c2f381170dd6) (w 0x22044828b5b1586 0x237445e88cd0136 0x322c00f88971086 0x139200fc00502f6))) (q (q (w 0x18bc25a403b9616 0xc1c61f404f9622 0x15e1ce805680df 0x212038c14b156d) (w 0x1762bd805d0a92 0x3742b4802313d9 0xe6c0278443060e 0x22940d88aad187e)) (q (w 0x20dc11487b300ba 0x1426688791126 0x9dc53480648047 0x12c2a489251766) (w 0x2982025c57b070a 0xd64183860300c2 0x223c61f8b1109a2 0x13c183815080bb))))))))) (q (q (q (q (q (q (q (q (w 0xe1402e8c3f0736 0x8c002817b0096 0x192436483d08047 0x119c04083a28097) (w 0xc1c09b835114a6 0x12e14884d50096 0x224c11487b30036 0x16fc53a8a1e80bb)) (q (w 0x32c02a81ac80c3 0x1843e080658a7a 0x1ef43d582b50502 0x151c11487b10f7e) (w 0x19343ce832f0e8e 0x6c319804b015a 0x8c082875700ba 0x12e002801f1916))) (q (q (w 0x2c6456482510b1d 0x16640d583e703fa 0x16cc2b882c5051a 0x26455f85e313c2) (w 0x119c44c82911012 0x1ecc44e8ab10036 0x21e41d1822915ce 0x32bc2a3889b1126)) (q (w 0x19f4162828680bb 0x27bc0318221157e 0x3343d88a430f4a 0x220c419888f110e) (w 0x1863ce8747110a 0x874040c309050d 0x27bc414853d00c6 0x1efc3de87ab0f82)))) (q (q (q (w 0x2165ad86eb0f92 0x21e475807b1205 0x14f406582390359 0x1d1c47d88f3051a) (w 0x22e5a9879d065e 0x7410e82510101 0xd644f788291392 0x16cc0438b530116)) (q (w 0xaa404282910132 0x18cc1d18ae700c2 0x151c5ad878d0dd6 0x32bc02e82290036) (w 0x2c9c2f8406194b6 0x232c29e82a91052 0x18446188c110fa 0x32bc02e83a315ce))) (q (q (w 0xcbc5ad86eb14b6 0x1d5c02585470f3a 0x7c0028023020a 0x11e43b240239916) (w 0x15b425880dd03f6 0x12e2c083b5170e 0x191c11885d11939 0xd2c3128a530b8e)) (q (w 0x227a02eca750746 0x5ac64e40618046 0x121425685c70c8e 0xd2c3128a530f8a) (w 0x29d44b380818746 0x79c0f78b30810b 0x180c23c83788117 0x24629d85f10bea))))) (q (q (q (q (w 0x1cd204cc8ed0569 0x14b43a6880700e2 0x24408b820d12ce 0x6c3ce832f0552) (w 0x22241548091010a 0x322c030879d065e 0x1c6002801f0046 0x1cd405183b716dd)) (q (w 0x1a24476874d056a 0x246561868f0f3a 0x211c36e8a790ab5 0x1d1c34481d903be) (w 0x244040409b8f3a 0x16540028bdf14ea 0x19603283488123 0x24447a88ed11fa))) (q (q (w 0x1d1c32686330036 0x4143ab879d065e 0x1f6a048c0050a8e 0xc1c19481370f42) (w 0x29d45418b850b16 0x27608b87fb17de 0x11e459c8b590cb1 0x28e2f885f50c06)) (q (w 0x230404e88c30a7a 0x184154809b0122 0x1e7419780231112 0x1c42a38c8b003e) (w 0x21640f34071800a 0x121425a8af704f2 0x24435c87a48123 0x322c01188888123)))) (q (q (q (w 0x944095837c8137 0x2b7c19e830b0612 0x2641ac88291392 0x1bac42788ed1212) (w 0x1cc561868f16b6 0x26615487090d1a 0x8c038809b00c2 0x227a030c023118a)) (q (w 0x26646288890132 0x2d644aa836d18cd 0x15c247880f070a 0x51405f81008137) (w 0x13345448a6d09ca 0x29b40f3409d891e 0x1d34403807f014b 0x26c04e811700ae))) (q (q (w 0x7c0bd8263036a 0x15e00280611916 0x1fe10c81d90105 0x17e247892700bd) (w 0x12d425c84850321 0x4ac03f82f08107 0x191a03fc2a916d6 0x98c515409b8c36)) (q (w 0x104129823e813b 0x2b7c34f80e503b6 0x77c07a40138026 0x224c000810a8083) (w 0x15140da8895106e 0xebc01080188003 0x340463640198746 0x1a340bd89ed12f2)))))) (q (q (q (q (q (w 0x11e405d40a78e12 0x2a62f885f50c06 0x205c41182a913b6 0x17c2057c79d065e) (w 0x29f4411860313b6 0x1e74197816d0072 0xd7c42686548163 0x2ce5ad878d0a0e)) (q (w 0x208c4ed8a0d0e25 0x6d440e40bd902e 0x306147801a817f 0x6a064c27b0035) (w 0x9cc00d40df84fa 0x38e524801a81c3 0x6a075c2750035 0x1cfc00d40ef97be))) (q (q (w 0x236046801a81eb 0x6a07dc32d0035 0x291400d40fd848e 0x2de05b801a8203) (w 0x209a00dc0290035 0x1f44134029800a 0xb94002881701a6 0x21d203eccc7000e)) (q (w 0x61203ec07d000a 0x2cf41e841078026 0x16c2084c6490c8e 0x5b41fd846d01be) (w 0x151c55d82490746 0x1c444b410b80fa 0x152c2f8410d902e 0x20bc321410f8aa2)))) (q (q (q (w 0x11e40e4860314fa 0xc1c5b580dd096a 0x1b6c44f82a90212 0x1f43ce832f1586) (w 0x42e03e89af0216 0x39c33f823d020d 0x1904226825906a6 0x43c561895b0dae)) (q (w 0x41e154879d065e 0xcbc087807b1211 0x42c2ca81118f3a 0x456003889f0552) (w 0x31ac63c801313d9 0xcbc087807b105a 0xaa4561879d12b6 0x44615481108027))) (q (q (w 0x71c4cd8b490205 0x52208cc5330386 0x203400183c3011a 0xd1a08dc82d022e) (w 0x20a441380c38186 0x2d6c375811b06b2 0x47e0858908823b 0x20a41ac864b068d)) (q (w 0x47c4138b5b0dd6 0x47644f810b023a 0x1cc02880411851 0xd1c09788f5118a) (w 0x7743ce874712b6 0x275415382e905ce 0x874561868f0612 0x74375882913de))))) (q (q (q (q (w 0x761ac8b5b0f1a 0x4744dd801f104d 0x30c4144051822a 0x1bac085811b06b2) (w 0x2422061c89f16b6 0x18cc2ca80c3003a 0x227c08a810b00fa 0x5cc5c8401d904e)) (q (w 0x1e441483470266 0x2d6c375811f06b2 0x209c00e889f00a2 0x195a00ec007198e) (w 0x6c046899b0f5e 0xfec45285a90b66 0x2d6c3c6801d009a 0x191c16d816e8037))) (q (q (w 0x35c41881d700ce 0x278441c80a10c52 0x1acc07180f50746 0xf409182d90bda) (w 0x149444a88a502da 0x6c00680970886 0x1f444b8547102e 0x2b408d401b803a)) (q (w 0x1654009807b0846 0xaa4087801d001a 0x6c03e879d065e 0x13c40c6400d998e) (w 0x6e5ad878d0dd6 0x92c026c2f70031 0x3603e801d001a 0x114c1f880eb0bc1)))) (q (q (q (w 0x2c7425a40518b82 0x23424285b103c6 0x1922033c00307f6 0x32046c09b17ae) (w 0x3600e8a4f000e 0x8e44b8023102d 0x9841a8862714e5 0x8dc205833b0182)) (q (w 0x2b9c2df8a230696 0x296c65783a28183 0xd2c070840a8187 0x30c57385bf1446) (w 0x151c573800d00fa 0x4c01140c3803a 0x151c06181b30b2a 0x331c003800d003a))) (q (q (w 0x35e63081088187 0x331c44b80b7102d 0x48c545808c816f 0xfc41489ed060e) (w 0x1bac00688cb1036 0x1f400e829916b6 0x240e280a4807f 0x331c1728009836a)) (q (w 0xc0c3f540a58186 0x1e8454840e193de 0x1bac41687eb061a 0xb9c22d40eb96b6) (w 0x4bc095823d0082 0xc241a3807313aa 0x1f3c3f087cd0616 0x1e41ac88290fc6))))))) (q (q (q (q (q (q (w 0x165405280e101d6 0x256c5ad86eb0c66 0x1e743a38ac30d1e 0xa6400680b7007e) (w 0x30c03e801d198e 0x1e400487de807f 0xa6405b803f11d2 0x30c66382e5001a)) (q (w 0x2072004c07d003a 0x205c416881f0036 0x3400489af003e 0x1c03e80c3198e) (w 0xfe06081b28013 0x1060d9804900b9 0x205c024c1c31335 0x1ecc1838233071a))) (q (q (w 0x110c231846f0d92 0x296c297878f0a66 0x7444985470082 0x2d6c3758009001a) (w 0x1c2438a8ac312b6 0x124299404180fa 0x35c18380eb071a 0xcbc5ad86eb0212)) (q (w 0xfc03d82a90f3a 0xcbc02082a9021e 0x1654561879d0d1e 0x38c004800d00fa) (w 0x243b1801d0a8e 0x205a004c007003a 0xe4004400d998e 0x85c0ec80e8803b)))) (q (q (q (w 0x190436e835506a6 0x43c56186db026e 0xfe154879d065e 0x10603e80850011) (w 0x126004803900e1 0x154c024803f102d 0x8ac4f3405d8012 0x1c3c02e83070092)) (q (w 0x12603e80091612 0x2403e804b0101 0xc45f0808a8097 0xfd407e8a3f01ee) (w 0x1f4004804b0b8a 0x12602480318a76 0x1760048039011d 0x17a41d186251541))) (q (q (w 0x1ee3c983a280e7 0xfa024c04900b9 0xd401f4081861a 0x12602488268117) (w 0x207c02e80310081 0xdac46340418092 0x1042bd81290202 0x12a020c00900fa)) (q (w 0x2403e80850a76 0x12e2f4807a8093 0x1060038cc70081 0x2cec4d380c50add) (w 0x2e5848a830016 0x25dc51f8b091429 0x1c3c042800b0b8a 0x189454f83a28017))))) (q (q (q (q (w 0x1924118852f044a 0x50c1ba405d8b06 0x174545896b0062 0x104541800b1662) (w 0x122018c07d0012 0xc60188be107ea 0x12a024ca831661 0x12e004807d0062)) (q (w 0x160c3248307026d 0x124025896b06a2 0x2403e80410016 0x1cc03e400b800e) (w 0xc600580310012 0x2c018896d17c1 0x2e4555400b8082 0x2c65a8083174e))) (q (q (w 0x18a400483a301de 0x28542b785230746 0x1f458d8b090192 0x782018c0090016) (w 0xac01d874d1416 0xc42bd89250aca 0xae004800b00fa 0x165c5058cb503c5)) (q (w 0xac1fa897709ce 0x65c2fa402b8012 0x1e7419782a90d3e 0x225c03088168063) (w 0x8dc2d380308077 0x24401540318a76 0x106004807d0016 0x1382024c1a90075)))) (q (q (q (w 0xc444f404b9616 0x1041fa802b0b5e 0xee663803a8063 0x1e7419785f50552) (w 0x2d640038d0308f2 0x2c004803113ea 0x12c020802b0a76 0x2403e804107ea)) (q (w 0x1654009402b8016 0xc600e80488027 0x25c22180891559 0xc666380308083) (w 0xc4015800b0025 0x231a009c007198e 0xae61f8555064e 0x7401d85950221))) (q (q (w 0xa4c0cc40318016 0xc42bd8d271a52 0x2c004807d003a 0x40a009c0070026) (w 0x14cc0e685530102 0xcbc087809e8063 0x1e7401f858f0d1e 0xc44cd82a91586)) (q (w 0x242a98595113e 0x20e2018c0130016 0x341401282b90126 0x74c2d185a109c2) (w 0xac5848225008e 0x2246948a61118e 0x154c01f4025987e 0x11bc4328025060e)))))) (q (q (q (q (q (w 0xb7c3d284ab0a5e 0x2c2c2998b11187e 0xc42bd80130016 0x96004807d003a) (w 0xc1c01281c301fd 0x240188c3f0a66 0x1c03e80130016 0x7402b88e28017)) (q (w 0x240058595040e 0x17c0134013998e 0x2c004807d0026 0xf3c03a4013800e) (w 0x24c4016861b0746 0x4c2bd80d90486 0x2403e800b0a86 0xa4057800985ca))) (q (q (w 0x132c1dd80208017 0x4c3a687348027 0x15f405140138006 0x1e74197800b00c2) (w 0x7600480490552 0x7441382e50131 0xe1c56f40138026 0x23f41a4864b0196)) (q (w 0x4143ab884f11ea 0x1e7419782a9021e 0x2c4319864d0012 0x227c15480130052) (w 0xb9404a401d8012 0x76413801d0026 0x4c00e801f0015 0x23d2005ccc7000e)))) (q (q (q (w 0x1d5c3a3884f00ca 0xcbc154810f020a 0x32ac00240138f3a 0x331c0058009104a) (w 0x8629e88f4803b 0x28c012c1f711e9 0xaa4004879d065e 0x45c06d4027913e)) (q (w 0xae01f8823061a 0x2b7a016c0051419 0x183410e801101f2 0x1dc1ac882900c6) (w 0x213c48488270692 0x1bac015853d0be2 0x2c082875716b6 0x1e7419782a9021e))) (q (q (w 0x2401380870006 0x2a2001ccc7113e 0x1e7419780870042 0x842f8802d0552) (w 0x243ce832f010e 0xc013889f0552 0x5b453e4003998e 0xa4008c5f10c06)) (q (w 0x331c015801d0a7a 0xc005879d065e 0xb200ec89f0552 0xac29e85f10022) (w 0xaa4043879d065e 0x2400e800b0006 0xa2001ccc7113e 0x17c423c86030176))))) (q (q (q (q (w 0xaa447e80210bea 0x227c001879d065e 0x13dc43a40118012 0x2daa00ecb5b0dd6) (w 0xc3c27b832b01f6 0x4c012805502fe 0x23d447e8349118a 0x1b6c5ad86eb0c9a)) (q (w 0x1d5c3ce87471586 0xc44f8009020a 0x2c08c80108007 0x1405e40038006) (w 0xe00380028017 0x46097801500fd 0xb940078cc71141 0x27b2007c553007e))) (q (q (w 0xaa4178877b0022 0x3744138ac30db6 0x180c0e48479096a 0xfc18382a90c8e) (w 0xc2a9889f001e 0x32001c007198e 0x331c4134011800a 0x26ba00ac0050027)) (q (w 0x15a00ac0150006 0x5448440218072 0x9e0da801e804b 0x20a41a381b50c95) (w 0xc172802506b2 0x2d6c3758545113e 0xe4001c0130012 0x9402b8012804b)))) (q (q (q (w 0xe00388e30006 0xc44f8117024d 0x3ac03c87e68007 0x227c00a88270006) (w 0x1dc2001c007198e 0x740078351147a 0x4415480050012 0x1f42007ccc7000e)) (q (w 0x2ae406e859d0662 0x6440d80d1019e 0x21ac3f685b31302 0xd5c3a482810cbe) (w 0xbc320875706a2 0x20ac17281050316 0x205c40f88a1104a 0xc002800905ca))) (q (q (w 0x460038cc7001e 0x3c00281630315 0x331c00182e50022 0xb940af400f800e) (w 0x225c01088168023 0x108c0a74013998e 0x3c001810d002b 0xb942a283bd198e)) (q (w 0x4e009800f0012 0x238200cc0b50275 0x7640fe80cb020e 0x2b0c36d86dd007e) (w 0xaa408781050eae 0x53a00ec79d065e 0x238404f8071056a 0x43c561868f1096)))))))) (q (q (w 0x743ce832f0552 0x18cc00981291a6a 0x24001864d001e 0x9606a81ac8043) (w 0x2b0c347853d0086 0xcbc154810f0e8e 0x1c2014c30b0f3a 0x4a469a88df002a)) (q (w 0x56001800f0c66 0x7643bc86ff078d 0x5429e8029181a 0x74184830b0042) (w 0x4a432680091a6a 0x1e7419787470c66 0x4c154800f0006 0x2b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,318542514921514165190253972799999411740695),(1,16107651127),(2,16644522015),(3,33),(4,15772106807),(5,7505115550092952816782716517113911),(6,12482723870),(7,139104865435703),(8,8634112174819371794487),(9,9335061409872038256672),(10,626467181378009361698209062944),(11,517972787932028935),(12,85232591070579888161513482),(13,9187041551993199353888),(14,38884462443505409016990947868940697631),(15,8265123243002826063903),(17,596754806382348026503324188704),(18,18582415905333118220104280278158453193389778199536065030012962),(19,559616605203786631450422673439),(25,1121528813869990002),(26,16712007737),(27,4198810400709563766922617561538582),(28,1892559),(30,4612122917621169643546),(31,4243210536554540228640),(32,5111783787106089075642048535019552),(34,86442144147048117584379915),(38,1121510120360460402),(39,76171514199764861233315955),(40,132506923425997),(41,492749472769627472280687993799906548842530),(44,1139547611097522290),(45,2776770848303358736521728455844616102369034271),(48,67707446794710361238143007),(49,13356005718149585920045),(51,1058470171944591567),(54,282267860447734166629275320337),(55,136905372786745),(60,562982392705581081),(65,127008291520662),(67,76170960229920369300398112),(68,136905372786865),(69,75264192078230903557906464),(70,1121528812058116210),(77,136903493353586),(78,6863008513227921547291),(80,16174932113),(83,62266542601589531305304086),(85,1823976541990764550),(86,139104932995150),(89,9187307279764779655197),(94,61481906586361469475084013708197158942),(95,68311171816763969575272478),(99,1625818158386462726),(101,492749472769627472280798683270448347889696),(102,1135009372893020214),(105,76171477040524195503800350),(111,1400975),(117,76168156491464247265910816),(118,12214255646),(120,123707273224246),(121,1441220604195110944),(122,129207784562827),(130,416),(135,203417369485362),(139,265742616732360733),(148,139104395567159),(154,32438411845661),(155,4026990624),(185,1013429773462618136),(195,1288047087694561294),(218,1017933924792713330),(245,14905419600110310195234),(264,7890565455356656166736593024065546),(265,14942272545964605792262),(282,14351814606019314769930),(301,8670902071378999722038),(305,120408737988662),(323,30225064172449968842620944),(326,517973337956999210),(407,3449203),(414,1414163272303001611),(419,18136064266755552825303066),(454,175925887434784),(461,136905372786869),(478,9335174021861546049650),(483,108816532174561988472799270),(501,12175256455500821782538),(535,15100780697),(550,2176968032515577339926),(574,1013393482733314071),(613,13892763783),(650,2535585955985303143781221217329166),(658,136905372598441),(674,15705358563),(675,15436898419),(676,15705333875),(711,4026925088),(734,136901345615986),(742,9187564032779745624237),(782,136905640812658),(800,3758489632),(802,1121530463808970936),(809,1711436585663037500),(816,16175079636),(822,450647957179610338971116322833),(831,14315123789751604543522),(832,2312442300355490579888528234397714),(839,3547451),(849,3318043),(877,3547447),(878,11437499272096421175334),(879,10551893412126692425745),(901,12212194965348715659298),(931,3449191),(939,3416427),(952,70730646661362233630933022),(971,9298280541963685331113),(974,420),(1000,30790016974870),(1044,1441220604195176480),(1050,819735405792378934),(1060,15089999657227509891106),(1062,16711614581),(1070,1135006073687965820),(1123,9187564043223227007144),(1170,1121528813870399654),(1181,1121528813870293106),(1197,3547423),(1229,138550948626493),(1247,1139547611097473208),(1248,16174686381),(1252,68723436568618),(1261,8633787858466026315806),(1264,837768498281513018),(1271,68723436552224),(1281,132505379938511),(1303,1085495068646342832),(1313,8634112154473641828406),(1319,16175079631),(1321,139104932765884),(1325,1135044011469906035),(1332,1121528813870227632),(1336,32989308665882),(1368,8634112156672665083962),(1377,432),(1387,1441182120080048145),(1391,517946946456313882),(1412,136904701657257),(1425,14295416946),(1453,413),(1557,15100747921),(1567,136905372786872),(1605,183),(1629,75264524642109967161540760),(1635,159),(1648,187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2401217 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1a3c29e80530049 0x4143ab87471586 0x1e7419782a9021e 0x331c00a40218616) (w 0x241728545077a 0xc1c3224015801e 0x231c0fd86270dba 0x4a42a48b090ace)) (q (w 0xa0401940258af6 0x9402c40298c82 0x2b0c36d8009002a 0x4e00780030026) (w 0x4dc1a88a530cc1 0x56001800f0026 0xc1c00989bf0005 0x3e003800f002a))) (q (q (w 0xcbc0028cc70179 0x4e004800f0f3a 0x2b0c4ad806b0089 0x8d415587d0802b) (w 0x1d541e381ff0156 0xd9442481eb0cfe 0x2d6c375838d06c6 0x17c2012c79d0e8e)) (q (w 0x1e74197802b909a 0xf1c00b80c6805b 0xaac17482e7030e 0x540128307005a) (w 0x8c05087b315ae 0x256c5ad86eb102e 0x18cc3ce87471586 0x226441b80030026)))) (q (q (q (w 0x226c0048ab1113a 0x5e663800f114a 0x1bac414801d1059 0x8447d401d96b6) (w 0x642fa402190b6 0x208c4ed801b0166 0xa1c3518211103e 0x76c12881eb0cfe)) (q (w 0x27bc4e48adf067a 0xc24185802106b2 0x256c043801d060e 0x43c3198ac30d1e) (w 0x663ce832f0552 0x20a401f885b0195 0x4143ab8b5b0dd6 0x1e7419782a9021e))) (q (q (w 0x5c6638018803b 0x4e0098009001e 0x4a00bc84d0ca5 0x540124013800e) (w 0x14cc0e787b315ae 0x2d6c375838d1336 0x2444e8899106e 0x14319800f114a)) (q (w 0xc52780128033 0x29c174802c8047 0x1f5c21780231856 0x1400c8307061a) (w 0x245588013102e 0x2a009ccc71136 0x1dc2005c009001e 0x19fc1438211109a))))) (q (q (q (q (w 0x27bc19e81db04a2 0xc2c01083591392 0x18cc00e83070612 0x2b0c347895b0016) (w 0x4c154810f010e 0x24007879d065e 0xf2005c007198e 0x6d40f588950426)) (q (w 0x1f4417580e7042e 0x2b0c36d854505ca 0x19040058899106e 0x1bac1c6836506c6) (w 0x3c452800916b6 0x1b407286808027 0x665ad86eb15ae 0x2840fe800105dd))) (q (q (w 0x4c00c87b3050e 0xe34320836306ca 0x2d6c375800b05ca 0x20dc0048ac30db6) (w 0x3c452889b1132 0x27042e640018006 0x6630e86468027 0x280c292801313c2)) (q (w 0x225c00083070136 0x600280030016 0x400ec1b500b5 0x151400182e5000a) (w 0x3444b800b0012 0x11f403687b28003 0x266c299842f039e 0x2d6c375800b071a)))) (q (q (q (w 0x26c3304021801e 0x140108023860e 0x400680030016 0xb9400280d28003) (w 0x4c42e400d801e 0x2c8c02d8a030b7a 0xa0406e8797036a 0x15141728641089a)) (q (w 0xc000800b0012 0x6442e4021801e 0x23422985250026 0x2c001809b001e) (w 0x3ac0108307003a 0x151400782e511d2 0xc006800b0012 0x16cc00b40138002))) (q (q (w 0x1e3404684530bc2 0xb94013830716b6 0xa0400580030a8a 0x1bac414835913de) (w 0x4c000800916b6 0x2fa009c001001a 0x4c416881f0036 0x2c2a282e5001a)) (q (w 0x4e0008009001e 0x5e075842f1019 0x46004800b0021 0x4cc00881730ff9) (w 0xd6403c8829068e 0x2d6c3758117002e 0x20a2008c001001e 0x34008882d0046)))))) (q (q (q (q (w 0x2d6c375800b0026 0x331c0018001001e 0x3440b4001800e 0x2e0038cc7000a) (w 0x20a006c93b0cc1 0xbbc14080dd14d2 0x7ec56186db0c82 0xc0048549124a)) (q (w 0x104037800b0002 0x2c001800f112e 0x15ec2a9808b0002 0x1c00580010006) (w 0x401480028023 0x2c2bd80350016 0x1c00880030002 0x32ec089804e8023))) (q (q (w 0x15ec61f8a2f0736 0xb942a485330112 0x3c00080110016 0x2c00680030012) (w 0x600880030002 0xe0008c8b1029 0x2664580011111 0x132c25a84891069)) (q (w 0x19c43f803701ba 0x151c07a8879111e 0x108c0568a5b0746 0x2400280510002) (w 0x145412d85b08017 0x151c005806901be 0x108c056888f06b2 0x21e40048815000a)))) (q (q (q (w 0x14402680011102 0x40048815000a 0x2c52780088017 0x1c2a005c039198e) (w 0xcec2da83eb0546 0x36031828d0b3e 0x4cc00683370055 0xd643368307043a)) (q (w 0x1a3c197875701e6 0x54375888f019a 0x2b4561879d020a 0x20cc43c8a4316b6) (w 0x444288871106 0x274336400d800a 0x1ec400683bd111e 0x2421180050142))) (q (q (w 0x42a2888710f2 0xe400080ed0016 0x98a002c0071916 0x322c00f888100c2) (w 0xa1a004c0050002 0x94410e82c70dbe 0x4dc2c78a7112b6 0x4941ab8ac3026a)) (q (w 0x20cc441887d0fea 0x3c4002800110f2 0xc64580090002 0x6708cc7000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h56 h59 h61 h95 h96 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3953,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z938 u23 23),Z1898,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,Z1182,(R Z2086 u43 43),Z3324⟩,⟨⟨(R u107 Z556 107),Z4160,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1381,Z2342,Z3639⟩,⟨Z735,(R u127 (R u95 Z1598 95) 127),Z2681,Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R Z1955 u110 110),Z2998⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,Z1239,(R u34 Z2128 34),Z3445⟩,⟨(R Z617 u108 108),Z1428,Z2450,Z3704⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),Z2732,Z3885⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3998,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1053,(R (R Z2010 u111 111) u119 119),Z3112⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2239,Z3505⟩,⟨Z646,(R (R Z1473 u31 31) u61 61),Z2513,Z3764⟩,⟨Z805,(R Z1795 u97 97),Z2782,Z3913⟩⟩,⟨⟨⟨Z281,(R Z4018 u23 23),Z281,Z281⟩,(R u82 Z1103 82),Z2047,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z517,Z4136,Z517,Z517⟩,(R u82 Z1332 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3591⟩,⟨Z671,(R u32 Z1512 32),Z2624,Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),Z1860,(R (R Z2909 u119 119) u128 128),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,Z953,(R Z1903 u97 97),Z2969⟩,⟨⟨Z342,(R Z4046 u56 56),Z342,Z342⟩,Z1211,(R u107 Z2094 107),Z3333⟩,⟨⟨Z565,(R Z4164 u56 56),Z565,Z565⟩,(R u32 Z1395 32),Z2349,Z3651⟩,⟨Z751,(R u32 Z1618 32),Z2692,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),(R Z1979 u55 55),Z3007⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,Z1248,(R u98 Z2152 98),Z3462⟩,⟨Z628,Z1440,Z2459,Z3733⟩,⟨(R u32 Z787 32),Z1765,(R (R Z2747 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z2020,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),Z2243,Z3546⟩,⟨Z652,(R u95 Z1484 95),(R (R Z2539 u97 97) u114 114),Z3789⟩,⟨Z812,(R u34 Z1810 34),Z2793,Z3917⟩⟩,⟨⟨⟨Z300,(R Z4025 u23 23),Z300,Z300⟩,(R u82 Z1113 82),Z2054,(R u63 Z3265 63)⟩,⟨⟨(R Z534 u43 43),Z4140,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1344,(R (R Z2327 u110 110) u125 125),Z3613⟩,⟨Z702,Z1525,(R Z2643 u119 119),Z3823⟩,⟨(R u18 Z894 18),Z1872,Z2920,Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3962,Z88,Z88⟩,Z967,(R u34 Z1911 34),Z2978⟩,⟨⟨Z347,Z4051,Z347,Z347⟩,Z1218,(R u107 Z2103 107),Z3341⟩,⟨Z594,Z1403,(R u63 Z2390 63),Z3683⟩,⟨(R u95 Z767 95),(R u32 (R Z1631 u31 31) 32),(R Z2697 u114 114),Z3875⟩⟩,⟨⟨⟨Z172,(R Z3982 u23 23),Z172,Z172⟩,(R u82 Z1011 82),(R Z1984 u55 55),(R Z3017 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3467⟩,⟨Z633,Z1452,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3739⟩,⟨(R u32 Z791 32),Z1778,(R (R Z2752 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4010 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z2039,(R Z3198 u61 61)⟩,⟨⟨Z492,Z4127,Z492,Z492⟩,(R u18 Z1303 18),Z2283,Z3561⟩,⟨Z659,Z1500,(R u34 (R u18 Z2561 18) 34),Z3797⟩,⟨Z821,(R u98 Z1828 98),(R Z2801 u114 114),Z3921⟩⟩,⟨⟨⟨Z315,(R (R Z4030 u23 23) u56 56),Z315,Z315⟩,(R u82 Z1121 82),Z2058,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z543,Z4149,Z543,Z543⟩,(R (R Z1367 u31 31) u59 59),Z2332,Z3617⟩,⟨(R Z719 u110 110),Z1545,Z2647,Z3837⟩,⟨(R u82 Z903 82),Z1881,(R (R Z2934 u59 59) u61 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3967,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u98 Z1937 98),Z2992⟩,⟨⟨Z383,Z4057,Z383,Z383⟩,(R Z1230 u96 96),Z2117,Z3417⟩,⟨(R Z613 u108 108),(R u32 Z1412 32),(R u63 Z2402 63),Z3690⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z187,Z3986,Z187,Z187⟩,Z1032,(R (R Z2005 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1271,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3493⟩,⟨Z639,(R Z1468 u31 31),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3759⟩,⟨Z795,(R u107 Z1789 107),Z2763,Z3908⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z2043,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4131,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1323 82),(R Z2299 u61 61),Z3578⟩,⟨Z665,(R u32 Z1504 32),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1850 u108 108),Z2897,Z3926⟩⟩,⟨⟨⟨Z329,Z4034,Z329,Z329⟩,(R u95 Z1163 95),Z2064,Z3319⟩,⟨⟨(R u107 Z547 107),Z4156,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u95 Z1372 95),Z2337,Z3632⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1592 95) 127),(R Z2673 u56 56),Z3847⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1888,Z2948,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z940 u23 23),(R Z1899 u97 97),Z2965⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,(R u32 Z1196 32),(R Z2088 u43 43),Z3325⟩,⟨⟨(R u107 Z557 107),Z4161,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u95 Z1384 95),Z2343,Z3641⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1599 95) 127),Z2682,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),Z1958,Z3001⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,Z1242,(R u34 Z2131 34),Z3447⟩,⟨Z618,Z1429,Z2453,Z3706⟩,⟨Z784,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2733,Z3886⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3999,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,Z2011,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1286,Z2240,Z3517⟩,⟨Z648,(R u95 Z1474 95),Z2525,Z3773⟩,⟨Z807,Z1799,Z2783,(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z287,(R Z4020 u23 23),Z287,Z287⟩,(R u82 Z1107 82),Z2051,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z518,(R Z4137 u56 56),Z518,Z518⟩,(R u82 Z1334 82),(R (R Z2324 u110 110) u111 111),Z3595⟩,⟨Z694,(R u32 Z1513 32),Z2630,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,(R (R Z2910 u119 119) u128 128),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,Z1905,Z2971⟩,⟨⟨Z344,Z4047,Z344,Z344⟩,Z1212,Z2096,Z3335⟩,⟨⟨Z581,Z4165,Z581,Z581⟩,(R u32 Z1399 32),Z2351,Z3665⟩,⟨(R u95 Z753 95),(R u32 (R Z1628 u31 31) 32),Z2693,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1980,(R Z3013 u114 114)⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,Z1251,(R u98 Z2163 98),Z3463⟩,⟨Z630,(R Z1441 u96 96),Z2460,Z3735⟩,⟨Z788,(R Z1768 u43 43),(R (R Z2748 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4007,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,Z2026,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,(R u18 Z1297 18),(R Z2247 u43 43),Z3553⟩,⟨Z653,(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z814,(R u34 Z1811 34),Z2794,Z3918⟩⟩,⟨⟨⟨Z302,(R Z4026 u23 23),Z302,Z302⟩,(R u82 Z1115 82),Z2055,(R u63 Z3267 63)⟩,⟨⟨(R Z536 u43 43),Z4143,(R Z536 u43 43),(R Z536 u43 43)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z703,Z1533,(R Z2644 u123 123),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,Z2922,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3963 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z969,(R u34 Z1917 34),Z2989⟩,⟨⟨Z348,Z4053,Z348,Z348⟩,Z1224,(R u107 Z2106 107),Z3372⟩,⟨Z597,Z1404,(R u63 Z2392 63),Z3684⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114),Z3878⟩⟩,⟨⟨⟨Z174,Z3983,Z174,Z174⟩,(R u82 Z1012 82),Z1985,Z3071⟩,⟨⟨(R u1 Z423 1),(R Z4095 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3488⟩,⟨Z634,Z1453,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3745⟩,⟨Z792,Z1779,Z2753,Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4011,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z2040,(R Z3199 u61 61)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u18 Z1306 18),Z2285,Z3572⟩,⟨Z660,(R u32 Z1501 32),Z2594,Z3799⟩,⟨(R Z824 u96 96),(R u98 Z1829 98),(R Z2802 u114 114),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z318,(R Z4031 u23 23),Z318,Z318⟩,(R u95 Z1157 95),Z2059,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,(R u95 Z1368 95),Z2333,Z3618⟩,⟨(R Z720 u110 110),Z1546,Z2655,Z3839⟩,⟨(R u82 Z906 82),Z1882,(R (R Z2935 u59 59) u61 61),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3969,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R u98 Z1938 98),Z2994⟩,⟨⟨Z391,Z4059,Z391,Z391⟩,(R Z1234 u96 96),(R u34 Z2119 34),Z3424⟩,⟨(R Z614 u108 108),(R u32 Z1413 32),Z2435,Z3692⟩,⟨(R u32 Z780 32),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3993,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1043,(R Z2006 u111 111),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1274,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3495⟩,⟨Z640,(R (R Z1469 u31 31) u61 61),Z2488,Z3760⟩,⟨(R u32 Z796 32),(R u107 Z1790 107),(R Z2776 u56 56),Z3909⟩⟩,⟨⟨⟨Z244,Z4015,Z244,Z244⟩,(R u18 Z1088 18),Z2044,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4132,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1325 82),(R Z2300 u61 61),Z3579⟩,⟨Z667,Z1506,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z2904,Z3928⟩⟩,⟨⟨⟨Z330,Z4036,Z330,Z330⟩,(R u95 Z1166 95),Z2070,Z3320⟩,⟨⟨(R u107 Z548 107),Z4157,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u95 Z1373 95),Z2338,Z3633⟩,⟨Z724,(R u127 (R u95 Z1594 95) 127),Z2678,Z3848⟩,⟨Z917,Z1892,(R (R Z2959 u123 123) u125 125),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R Z1900 u97 97),Z2966⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,(R u32 Z1199 32),(R u107 Z2091 107),Z3327⟩,⟨⟨(R u107 Z558 107),(R Z4162 u56 56),(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z1391 u123 123),Z2344,Z3642⟩,⟨(R Z748 u31 31),(R (R u95 Z1600 95) u96 96),Z2690,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),Z1959,Z3003⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,Z1245,(R u34 Z2132 34),Z3458⟩,⟨Z621,Z1430,Z2456,Z3725⟩,⟨(R u32 Z785 32),Z1746,Z2736,Z3895⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4000,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,Z2013,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4110 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2241,Z3521⟩,⟨Z650,Z1478,(R (R Z2537 u97 97) u114 114),Z3774⟩,⟨Z808,(R u34 Z1801 34),Z2787,Z3915⟩⟩,⟨⟨⟨Z288,(R Z4022 u23 23),Z288,Z288⟩,(R u82 Z1108 82),Z2052,(R u63 Z3235 63)⟩,⟨⟨Z524,Z4138,Z524,Z524⟩,Z1341,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3596⟩,⟨Z695,(R u32 Z1515 32),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,(R Z2911 u128 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u34 Z1906 34),Z2972⟩,⟨⟨Z345,Z4048,Z345,Z345⟩,Z1214,Z2100,Z3337⟩,⟨⟨Z590,Z4166,Z590,Z590⟩,(R u32 Z1400 32),Z2354,Z3680⟩,⟨(R u95 Z756 95),(R u32 (R Z1629 u31 31) 32),(R Z2695 u114 114),Z3873⟩⟩,⟨⟨⟨Z139,Z3980,Z139,Z139⟩,(R u82 Z1009 82),(R Z1982 u55 55),(R Z3015 u114 114)⟩,⟨⟨(R u1 Z415 1),Z4087,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1254,(R (R Z2166 u108 108) u110 110),Z3464⟩,⟨Z631,(R Z1443 u96 96),Z2461,Z3737⟩,⟨(R u32 Z789 32),(R Z1770 u43 43),(R Z2749 u119 119),Z3899⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,Z2029,Z3177⟩,⟨⟨(R Z483 u2 2),Z4124,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1299 18),Z2276,Z3559⟩,⟨Z654,Z1490,(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z816,(R u34 Z1813 34),Z2795,Z3919⟩⟩,⟨⟨⟨Z305,(R Z4028 u23 23),Z305,Z305⟩,(R u82 Z1119 82),Z2056,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z539,(R Z4145 u56 56),Z539,Z539⟩,(R (R Z1364 u31 31) u59 59),Z2330,Z3615⟩,⟨Z709,Z1535,(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R u82 Z901 82),Z1877,Z2932,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3964,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,(R u34 Z1922 34),Z2990⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,Z1227,Z2109,Z3385⟩,⟨Z599,(R u32 Z1406 32),(R u63 Z2396 63),Z3686⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),Z2700,Z3879⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,Z1021,Z1988,Z3085⟩,⟨⟨(R u1 Z424 1),Z4097,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1265,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3489⟩,⟨Z637,Z1455,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3756⟩,⟨(R u32 Z793 32),(R u107 Z1780 107),Z2761,Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),Z2041,(R Z3200 u61 61)⟩,⟨⟨Z498,(R Z4129 u56 56),Z498,Z498⟩,(R u82 Z1316 82),Z2294,Z3574⟩,⟨Z663,(R u32 Z1502 32),Z2597,Z3800⟩,⟨(R Z827 u96 96),(R u98 Z1837 98),(R Z2804 u114 114),Z3923⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4032 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1158,Z2060,Z3317⟩,⟨⟨(R u107 Z545 107),(R Z4154 u56 56),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1369,Z2335,Z3619⟩,⟨(R Z721 u110 110),(R Z1547 u96 96),Z2656,Z3840⟩,⟨(R u82 Z907 82),Z1886,(R (R Z2938 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3971,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),(R u98 Z1943 98),Z2995⟩,⟨⟨Z394,Z4060,Z394,Z394⟩,Z1235,(R u34 Z2122 34),Z3427⟩,⟨(R Z615 u108 108),Z1418,Z2446,Z3697⟩,⟨Z781,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z194,Z3994,Z194,Z194⟩,(R Z1044 u23 23),(R (R Z2008 u111 111) u119 119),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4105,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,Z2235,Z3496⟩,⟨Z643,(R (R Z1470 u31 31) u61 61),Z2499,Z3762⟩,⟨(R u32 Z797 32),Z1791,(R Z2779 u56 56),Z3910⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4016,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1089 18),Z2045,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,(R u82 Z1328 82),(R Z2302 u61 61),Z3582⟩,⟨Z668,Z1509,(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,(R (R Z2906 u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨Z331,Z4038,Z331,Z331⟩,(R u95 Z1169 95),Z2074,Z3321⟩,⟨⟨(R u107 Z551 107),(R Z4158 u56 56),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1375,Z2339,Z3635⟩,⟨Z725,(R u127 (R u95 Z1595 95) 127),Z2679,Z3849⟩,⟨Z926,Z1893,(R (R Z2960 u123 123) u125 125),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3957 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R Z1901 u97 97),Z2968⟩,⟨⟨Z341,Z4045,Z341,Z341⟩,(R (R Z1205 u23 23) u56 56),(R u107 Z2093 107),Z3328⟩,⟨⟨Z559,(R Z4163 u56 56),Z559,Z559⟩,Z1394,Z2345,Z3644⟩,⟨(R Z749 u31 31),(R u32 Z1617 32),Z2691,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3977 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1962,Z3004⟩,⟨⟨Z404,Z4079,Z404,Z404⟩,Z1247,(R u98 Z2151 98),Z3460⟩,⟨Z622,Z1436,Z2458,Z3726⟩,⟨Z786,Z1752,Z2745,Z3896⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4005,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,Z2016,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1290 18),Z2242,Z3524⟩,⟨Z651,Z1481,(R (R Z2538 u97 97) u114 114),Z3787⟩,⟨Z810,(R u34 Z1802 34),Z2788,Z3916⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4024 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),Z2053,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,Z1343,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3602⟩,⟨Z700,(R u32 Z1516 32),(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),Z1868,Z2912,(R Z3936 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3961,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z964,(R u34 Z1910 34),Z2977⟩,⟨⟨Z346,Z4049,Z346,Z346⟩,Z1215,(R u107 Z2102 107),Z3339⟩,⟨⟨Z593,Z4167,Z593,Z593⟩,(R u32 Z1401 32),(R u63 Z2385 63),Z3682⟩,⟨(R u95 Z762 95),(R u32 (R Z1630 u31 31) 32),(R Z2696 u114 114),Z3874⟩⟩,⟨⟨⟨Z159,(R Z3981 u23 23),Z159,Z159⟩,(R u82 Z1010 82),(R Z1983 u55 55),(R Z3016 u114 114)⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1256,(R u107 Z2211 107),Z3465⟩,⟨Z632,(R Z1445 u96 96),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3738⟩,⟨Z790,(R u107 Z1777 107),(R (R Z2750 u119 119) u125 125),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4009 u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R Z2034 u56 56),Z3194⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,(R u18 Z1302 18),Z2281,Z3560⟩,⟨Z657,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3795⟩,⟨Z818,(R u98 Z1826 98),(R Z2800 u114 114),Z3920⟩⟩,⟨⟨⟨Z309,(R Z4029 u23 23),Z309,Z309⟩,(R u82 Z1120 82),Z2057,(R u63 Z3270 63)⟩,⟨⟨(R u107 Z542 107),Z4147,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1366 u31 31) u59 59),Z2331,Z3616⟩,⟨Z718,Z1536,(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R u82 Z902 82),Z1880,(R (R Z2933 u59 59) u61 61),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3965,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R u98 Z1932 98),Z2991⟩,⟨⟨Z377,Z4056,Z377,Z377⟩,(R Z1229 u96 96),(R Z2115 u97 97),Z3395⟩,⟨Z612,(R u32 Z1407 32),(R u63 Z2398 63),Z3688⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),Z2706,Z3880⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,Z1023,Z1997,Z3087⟩,⟨⟨(R u1 Z426 1),Z4099,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3491⟩,⟨Z638,Z1464,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3758⟩,⟨(R u32 Z794 32),(R u107 Z1781 107),Z2762,Z3906⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),Z2042,(R Z3201 u61 61)⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,(R u82 Z1319 82),(R Z2297 u61 61),Z3575⟩,⟨Z664,(R u32 Z1503 32),Z2598,Z3803⟩,⟨(R Z828 u96 96),(R u98 Z1838 98),(R Z2805 u114 114),Z3924⟩⟩,⟨⟨⟨Z328,(R Z4033 u23 23),Z328,Z328⟩,(R u95 Z1160 95),Z2063,Z3318⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,Z1370,Z2336,Z3620⟩,⟨(R Z722 u110 110),(R Z1548 u96 96),(R Z2670 u56 56),Z3841⟩,⟨(R u82 Z910 82),Z1887,Z2946,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3972,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R u98 Z1944 98),Z2997⟩,⟨⟨Z398,(R Z4061 u56 56),Z398,Z398⟩,Z1236,(R u34 Z2125 34),Z3432⟩,⟨(R Z616 u108 108),Z1424,Z2448,Z3703⟩,⟨Z782,(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3997,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1046 u23 23),(R (R Z2009 u111 111) u119 119),(R Z3096 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2236,Z3498⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),Z2511,Z3763⟩,⟨Z804,(R u107 Z1792 107),Z2781,Z3912⟩⟩,⟨⟨⟨Z275,(R Z4017 u23 23),Z275,Z275⟩,(R u18 Z1094 18),Z2046,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z513,Z4135,Z513,Z513⟩,(R u82 Z1329 82),Z2320,Z3589⟩,⟨Z670,Z1510,Z2623,Z3809⟩,⟨(R u18 (R u1 Z840 1) 18),Z1855,(R (R Z2907 u119 119) u128 128),Z3931⟩⟩,⟨⟨⟨Z333,Z4040,Z333,Z333⟩,(R Z1178 u119 119),Z2083,Z3323⟩,⟨⟨(R u107 Z554 107),Z4159,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u95 Z1379 95),Z2341,Z3637⟩,⟨Z726,(R u127 (R u95 Z1597 95) 127),Z2680,Z3854⟩,⟨Z937,Z1894,(R (R Z2961 u123 123) u125 125),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

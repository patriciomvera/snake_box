import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136902151184565) (lf 1108012517094375590) (lf 12214255646)) (node (lf 954862087250813074) (lf 1876181) (lf 1666395641519816754) (lf 12483076154)) (node (lf 105563922071704) (lf 1712209) (lf 139104597409980) (lf 105563922071704)) (node (lf 11611234445) (lf 1558296054712647706) (lf 3244397) (lf 11611234445))) (node (node (lf 40133852274697) (lf 103366643826842) (lf 132506789159081) (lf 1425571)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 68727597867093) (lf 136352327729216)) (node (lf 1482925) (lf 63228026183699) (lf 3195173) (lf 1482925)) (node (lf 11215908654132547092496) (lf 68725987057693) (lf 3408249) (lf 11215908654132547092496))) (node (node (lf 42333143965709) (lf 139100906021045) (lf 129207784521898) (lf 12886327360)) (node (lf 121506840682651) (lf 129207314800843) (lf 2040055) (lf 15704342624)) (node (lf 8486322021408760414342) (lf 16443449557) (lf 3522881) (lf 8486322021408760414342)) (node (lf 7852171285) (lf 1585320401323098144) (lf 11678122000) (lf 7852171285))) (node (node (lf 114909770817679) (lf 1581121) (lf 8855504637150434525356) (lf 113261912113206)) (node (lf 53328528793617) (lf 15906513101) (lf 136905641238713) (lf 53328528793617)) (node (lf 129204227498123) (lf 1108007568218308758) (lf 3408225) (lf 129204227498123)) (node (lf 1107986675685277846) (lf 958565) (lf 15369175064) (lf 1107986675685277846)))) (node (node (node (lf 1204363) (lf 136902151184537) (lf 66527500755017) (lf 13825064990)) (node (lf 100615582834823) (lf 113812943986823) (lf 134706483716275) (lf 131953878499386)) (node (lf 417827) (lf 62127843418129) (lf 2015454) (lf 417827)) (node (lf 1062952877763674252) (lf 120410684874907) (lf 3441009) (lf 1062952877763674252))) (node (node (lf 1138699) (lf 68723570860061) (lf 9150666052578913616040) (lf 12483584058)) (node (lf 50031738724379) (lf 15638077641) (lf 136905641320661) (lf 131955220676686)) (node (lf 1368103) (lf 16309248211) (lf 3326245) (lf 1368103)) (node (lf 133602945179827) (lf 121510733389981) (lf 3506553) (lf 133602945179827))) (node (node (lf 1171471) (lf 106115557138589) (lf 68727060930637) (lf 1425504)) (node (lf 6936696433977169445004) (lf 1053955576194228362) (lf 16577880247) (lf 15705350250)) (node (lf 7046897705) (lf 14967054547) (lf 3342661) (lf 7046897705)) (node (lf 16443154611) (lf 1859683) (lf 113259361976336) (lf 16443154611))) (node (node (lf 10134659219) (lf 12953551032) (lf 62129454063665) (lf 15369420854)) (node (lf 53328528777241) (lf 1695823) (lf 1121531563521933496) (lf 53328528777241)) (node (lf 129205167022219) (lf 53332287234073) (lf 3514795) (lf 129205167022219)) (node (lf 66524279136281) (lf 2007269) (lf 10469228572) (lf 66524279136281)))) (node (node (node (lf 1105927) (lf 9150418326558640242840) (lf 108807751456828358694338600) (lf 1875998)) (node (lf 12282159239) (lf 15503777927) (lf 1108019665061036210) (lf 113262583201856)) (node (lf 1466531) (lf 132505178595529) (lf 3482023) (lf 1466531)) (node (lf 11745443982) (lf 990912328639266970) (lf 3539313) (lf 11745443982))) (node (node (lf 11476770955) (lf 68723570810909) (lf 1630362445917274154) (lf 1335392)) (node (lf 102814874558603) (lf 50033081294923) (lf 134706483601589) (lf 126458467762266)) (node (lf 100616656707719) (lf 5973385299) (lf 3162419) (lf 100616656707719)) (node (lf 133602945163411) (lf 1135028616763703500) (lf 3391869) (lf 133602945163411))) (node (node (lf 113809185431687) (lf 139101174472861) (lf 132507057873101) (lf 15704899690)) (node (lf 10551681742394114621454) (lf 5167996941) (lf 2039929) (lf 16913309820)) (node (lf 15637881001) (lf 14967054487) (lf 3457357) (lf 15637881001)) (node (lf 3825655859) (lf 106994141370980030466244642) (lf 85772107743256) (lf 3825655859))) (node (node (lf 12013723795) (lf 581699) (lf 1657386792259289136) (lf 133053121708086)) (node (lf 35736342700049) (lf 114912858300559) (lf 1711436585663037532) (lf 35736342700049)) (node (lf 8633913991695749628042) (lf 14564368537) (lf 3408231) (lf 8633913991695749628042)) (node (lf 136901614297269) (lf 1612345848116297766) (lf 105563585773596) (lf 136901614297269)))) (node (node (node (lf 11208351879) (lf 103916399648939) (lf 136904835915977) (lf 16241279006)) (node (lf 119309428072601) (lf 7047028807) (lf 2007157) (lf 126456722931776)) (node (lf 1417379) (lf 941365585509941392) (lf 3522833) (lf 1417379)) (node (lf 62125695672337) (lf 53332555816989) (lf 3473779) (lf 62125695672337))) (node (node (lf 13624270987) (lf 106115557187757) (lf 129758144512202) (lf 16644333688)) (node (lf 981870491076804746) (lf 58829979639883) (lf 9298262528114529304756) (lf 136354072559706)) (node (lf 127005338427527) (lf 14832804051) (lf 3350935) (lf 127005338427527)) (node (lf 8929061900174174208146) (lf 1827035) (lf 3506557) (lf 8929061900174174208146))) (node (node (lf 927820697673220230) (lf 532511) (lf 130307900154029) (lf 16912859260)) (node (lf 53328528793629) (lf 14832738507) (lf 1693419988130136120) (lf 136355548954736)) (node (lf 102816082665643) (lf 1108007568621060294) (lf 3473755) (lf 102816082665643)) (node (lf 135802102669479) (lf 1089999767986790562) (lf 100065759117336) (lf 135802102669479))) (node (node (lf 14161436819) (lf 1679561) (lf 16175169744) (lf 12482797626)) (node (lf 106113677893785) (lf 936862535504150670) (lf 139104664527069) (lf 106113677893785)) (node (lf 4094042157) (lf 1117012018828214424) (lf 3359083) (lf 4094042157)) (node (lf 101717107875993) (lf 127008828350631) (lf 138548935098396) (lf 101717107875993))))) (node (node (node (node (lf 1138823) (lf 136901614280857) (lf 1908841) (lf 12482723870)) (node (lf 954862087519248530) (lf 125358554317000) (lf 1666395641519685682) (lf 15369453626)) (node (lf 105563922071696) (lf 44535523123217) (lf 139104597278908) (lf 105563922071696)) (node (lf 15906218155) (lf 1558296054712582170) (lf 3285391) (lf 15906218155))) (node (node (lf 110512261243017) (lf 103366643761306) (lf 9150666052579048063176) (lf 12214255651)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 68727597867061) (lf 138551351017536)) (node (lf 1876141) (lf 16309199059) (lf 3227941) (lf 1876141)) (node (lf 1466419) (lf 139103053766869) (lf 3424633) (lf 1466419))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 1941613) (lf 1425475)) (node (lf 121508719730843) (lf 129206509461643) (lf 16712130743) (lf 16107044960)) (node (lf 1384489) (lf 16443482325) (lf 3547567) (lf 1384489)) (node (lf 12416622771) (lf 1585320401323032608) (lf 100065222246416) (lf 12416622771))) (node (node (lf 936828446616682632) (lf 35738221944865) (lf 9298226494919463764140) (lf 119858981978166)) (node (lf 53330676293663) (lf 15906611405) (lf 136905641107641) (lf 53330676293663)) (node (lf 102816082649227) (lf 1777753) (lf 3440993) (lf 102816082649227)) (node (lf 1107986675685179542) (lf 1876195) (lf 126454038577176) (lf 1107986675685179542)))) (node (node (node (lf 1335435) (lf 7084382990303170461848) (lf 66527500754985) (lf 14630469662)) (node (lf 10268893319) (lf 15503794375) (lf 134706483585203) (lf 133053390143546)) (node (lf 811043) (lf 62128917192777) (lf 3162371) (lf 811043)) (node (lf 96218744414351) (lf 999920078253867210) (lf 3457393) (lf 96218744414351))) (node (node (lf 5033271307) (lf 68723839311925) (lf 1925227) (lf 12886237248)) (node (lf 50031738740763) (lf 15638143177) (lf 136905641320629) (lf 138552290541646)) (node (lf 100617059377319) (lf 16309182611) (lf 3162411) (lf 100617059377319)) (node (lf 133603213615283) (lf 139103053766813) (lf 3187075) (lf 133603213615283))) (node (node (lf 43432789811215) (lf 139101174472885) (lf 68727060930605) (lf 1425509)) (node (lf 8117414157133615939724) (lf 1053962173263995018) (lf 2023655) (lf 16108003440)) (node (lf 12416524455) (lf 14564352199) (lf 3375433) (lf 12416524455)) (node (lf 12685090997) (lf 63229100089443) (lf 9664462864) (lf 12685090997))) (node (node (lf 12013707411) (lf 106115490054304) (lf 1657386792527921232) (lf 126456051843126)) (node (lf 35736342732817) (lf 1504246261309063238) (lf 1121531563521802424) (lf 35736342732817)) (node (lf 6862972516324592599178) (lf 66526963769369) (lf 3162467) (lf 6862972516324592599178)) (node (lf 66524279119897) (lf 1892455) (lf 11678220316) (lf 66524279119897)))) (node (node (node (lf 11208302727) (lf 9150449853405433495704) (lf 136905372803303) (lf 15435874334)) (node (lf 819738705199775878) (lf 1035941177416278150) (lf 1108019665060905138) (lf 119859653066816)) (node (lf 1859747) (lf 132505178595473) (lf 3514795) (lf 1859747)) (node (lf 11745411214) (lf 999919527894007962) (lf 3359091) (lf 11745411214))) (node (node (lf 13624254603) (lf 68723570745373) (lf 1630361895557480490) (lf 15704809578)) (node (lf 120409073885339) (lf 58829174317131) (lf 139104933028021) (lf 128657491050586)) (node (lf 127005875314855) (lf 5704933397) (lf 3244349) (lf 127005875314855)) (node (lf 133603213598867) (lf 995415378645057692) (lf 3416479) (lf 133603213598867))) (node (node (lf 113811198713999) (lf 9298010295745849426076) (lf 132507057873069) (lf 16107552880)) (node (lf 1318945) (lf 6241787981) (lf 66528306077785) (lf 133056342933606)) (node (lf 15637749897) (lf 14967005383) (lf 3359055) (lf 15637749897)) (node (lf 101717107957927) (lf 133606435250403) (lf 10200793112) (lf 101717107957927))) (node (node (lf 14161207443) (lf 614467) (lf 132507057856721) (lf 136351656640566)) (node (lf 53328528744465) (lf 114912858267791) (lf 1711436585663037500) (lf 53328528744465)) (node (lf 1417261) (lf 16711885001) (lf 3457383) (lf 1417261)) (node (lf 106115288719529) (lf 1612345848116068390) (lf 119857237147676) (lf 106115288719529)))) (node (node (node (lf 13355835527) (lf 103916399583387) (lf 136904835915945) (lf 16643981342)) (node (lf 7969714099905612644488) (lf 5973352521) (lf 68727597867123) (lf 128655746220096)) (node (lf 1417385) (lf 1728595) (lf 3522845) (lf 1417385)) (node (lf 62126769446953) (lf 68725718605853) (lf 3309941) (lf 62126769446953))) (node (node (lf 11476885643) (lf 106115557187741) (lf 129758144512170) (lf 16912769148)) (node (lf 1286173) (lf 50033081278475) (lf 9298276040562678857908) (lf 138553095848026)) (node (lf 127005875298439) (lf 16443416787) (lf 3375425) (lf 127005875298439)) (node (lf 1482805) (lf 14967070927) (lf 3539325) (lf 1482805))) (node (node (lf 1187857) (lf 483383) (lf 139104396091597) (lf 102266795671606)) (node (lf 35736342749209) (lf 15906480331) (lf 1693419987324829752) (lf 35736342749209)) (node (lf 129204361732267) (lf 1108007568621060246) (lf 3539291) (lf 129204361732267)) (node (lf 100617327796375) (lf 827491) (lf 102264782405656) (lf 100617327796375))) (node (node (lf 7748434236364146507923) (lf 1745097) (lf 16175136976) (lf 113262180548666)) (node (lf 106113677893777) (lf 999913480378728590) (lf 139104664527037) (lf 106113677893777)) (node (lf 7315267629) (lf 1794139) (lf 3441003) (lf 7315267629)) (node (lf 136901614297257) (lf 1108013067185963206) (lf 286750) (lf 136901614297257))))) (node (node (node (node (lf 1204359) (lf 106115288604825) (lf 66528037642343) (lf 12885426206)) (node (lf 1237015) (lf 1630279) (lf 1666395090623021106) (lf 126456320278586)) (node (lf 105563922038928) (lf 62128917192783) (lf 139104060407996) (lf 105563922038928)) (node (lf 12684992653) (lf 1558295504352788506) (lf 3375473) (lf 12684992653))) (node (node (lf 900812294115631238) (lf 102816283967642) (lf 8855486620552901755048) (lf 12215148598)) (node (lf 1269787) (lf 13490512009) (lf 112434528969722038816768052) (lf 119860592590926)) (node (lf 1876149) (lf 120410819158163) (lf 3260709) (lf 1876149)) (node (lf 92484965266054652776169490) (lf 121510733455517) (lf 3449251) (lf 92484965266054652776169490))) (node (node (lf 918828891648401546) (lf 139100906021037) (lf 68727060930667) (lf 13825851470)) (node (lf 121508719763613) (lf 129207314768011) (lf 16577880295) (lf 16912449632)) (node (lf 3825606697) (lf 14832803989) (lf 3178821) (lf 3825606697)) (node (lf 12685058227) (lf 1585320401054597152) (lf 102264245534736) (lf 12685058227))) (node (node (lf 936836693155233932) (lf 11806208974138999439392) (lf 9298240007367613317292) (lf 12214599734)) (node (lf 18143888220177) (lf 14832738445) (lf 136904835801273) (lf 18143888220177)) (node (lf 129205167055019) (lf 53332287332377) (lf 3473761) (lf 129205167055019)) (node (lf 1107986125593821334) (lf 1908965) (lf 128653061865496) (lf 1107986125593821334)))) (node (node (node (lf 1335443) (lf 9150449853405433594024) (lf 66528037642313) (lf 786462)) (node (lf 12282175639) (lf 15503843527) (lf 133605898215603) (lf 136351925076026)) (node (lf 1368227) (lf 62128917192721) (lf 3350935) (lf 1368227)) (node (lf 96218677297294) (lf 999920078253867162) (lf 3482023) (lf 96218677297294))) (node (node (lf 2885902347) (lf 68723839311917) (lf 1630362445917470794) (lf 13825761358)) (node (lf 102814874558611) (lf 15638012041) (lf 139104664576213) (lf 14630518874)) (node (lf 96218610196615) (lf 133605361344659) (lf 3326251) (lf 96218610196615)) (node (lf 102816619585683) (lf 139103053717661) (lf 3219847) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 106115557073053) (lf 110016382146554406048989228) (lf 1876142)) (node (lf 8117414155484147122316) (lf 1679437) (lf 16577781943) (lf 16242221170)) (node (lf 11342766217) (lf 14564352151) (lf 3457353) (lf 11342766217)) (node (lf 16443187381) (lf 106993846205060452603936802) (lf 15369109520) (lf 16443187381))) (node (node (lf 14161191059) (lf 12953551008) (lf 1657386792527921200) (lf 128655075131446)) (node (lf 53328528777233) (lf 1504246261309063182) (lf 1121531562716496056) (lf 53328528777233)) (node (lf 8633859947400709554314) (lf 66526426767385) (lf 3342691) (lf 8633859947400709554314)) (node (lf 106115288719541) (lf 57731273482311) (lf 100066027552796) (lf 106115288719541)))) (node (node (node (lf 13355786375) (lf 9150449853405299277976) (lf 132506789404873) (lf 15704342558)) (node (lf 88520954929289) (lf 1646665) (lf 1099011914909499570) (lf 12885688384)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3547567) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 1810525) (lf 3391859) (lf 96218677297294))) (node (node (lf 10403045515) (lf 95507501207548606221221916) (lf 130307900334283) (lf 16107462768)) (node (lf 120409073868947) (lf 58829979623499) (lf 9298276040563618513076) (lf 131956025983066)) (node (lf 100617059360903) (lf 7852433429) (lf 3277117) (lf 100617059360903)) (node (lf 6863008549520194945170) (lf 1135028616763703452) (lf 3441021) (lf 6863008549520194945170))) (node (node (lf 113811198697611) (lf 532539) (lf 139104127639757) (lf 16241770610)) (node (lf 18144022470681) (lf 100344827939109294114947084) (lf 1693419988130267224) (lf 136354877866086)) (node (lf 1400875) (lf 14967005335) (lf 3490127) (lf 1400875)) (node (lf 101717107957911) (lf 1053968771944571042) (lf 10939990040) (lf 101717107957911))) (node (node (lf 12013756563) (lf 811075) (lf 132506990739664) (lf 138550679928886)) (node (lf 53330676293657) (lf 122609573945487) (lf 1711436585662906428) (lf 53330676293657)) (node (lf 4094009387) (lf 16711884953) (lf 3506535) (lf 4094009387)) (node (lf 106115288719513) (lf 1612345298024710182) (lf 10469769244) (lf 106115288719513)))) (node (node (node (lf 11208417415) (lf 102816351084699) (lf 136905372803273) (lf 16912449566)) (node (lf 7969822190145161576596) (lf 99135754527527676485877768) (lf 68727329415253) (lf 131954281152576)) (node (lf 1482921) (lf 63228026200147) (lf 3359007) (lf 1482921)) (node (lf 62125695639569) (lf 68725987057749) (lf 3252619) (lf 62125695639569))) (node (node (lf 13624369291) (lf 139101174472891) (lf 1062978719843958954) (lf 12215238710)) (node (lf 85837127663781805736280084) (lf 99740291179273090748661770) (lf 16712130803) (lf 1876064)) (node (lf 6715398561535624495238) (lf 14295916693) (lf 3440961) (lf 6715398561535624495238)) (node (lf 4094107701) (lf 1827023) (lf 3383707) (lf 4094107701))) (node (node (lf 26939175854089) (lf 483359) (lf 139104396091565) (lf 105565330604086)) (node (lf 53328528793625) (lf 13758980237) (lf 136905775456473) (lf 53328528793625)) (node (lf 102815948431499) (lf 1108004269683425430) (lf 3318163) (lf 102815948431499)) (node (lf 828762948696850582) (lf 860261) (lf 105563317338136) (lf 828762948696850582))) (node (node (lf 1220629) (lf 1745101) (lf 1990771) (lf 119859250413626)) (node (lf 106113677861009) (lf 999913480378695822) (lf 139104664395965) (lf 106113677861009)) (node (lf 4094009357) (lf 50033349713947) (lf 3457387) (lf 4094009357)) (node (lf 136901614297241) (lf 1108013067185963174) (lf 1335326) (lf 136901614297241))))) (node (node (node (node (lf 1335431) (lf 136902151184553) (lf 62129454243913) (lf 548894)) (node (lf 10268893331) (lf 56630151028807) (lf 134706483716307) (lf 128655343566906)) (node (lf 352291) (lf 53331750412305) (lf 2023647) (lf 352291)) (node (lf 15906349229) (lf 122610379350171) (lf 3408241) (lf 15906349229))) (node (node (lf 900812294652502150) (lf 1548349) (lf 9150634525732254580904) (lf 12482723875)) (node (lf 50029859676187) (lf 14564335817) (lf 139104933028083) (lf 128656685744206)) (node (lf 1026919682631073954) (lf 133604958691475) (lf 3309861) (lf 1026919682631073954)) (node (lf 102816619602099) (lf 139103053766861) (lf 3473785) (lf 102816619602099))) (node (node (lf 918828892453707914) (lf 139100906021021) (lf 68726792478765) (lf 14631157850)) (node (lf 121508719730837) (lf 981897982156300426) (lf 2023667) (lf 15436914790)) (node (lf 7046832169) (lf 16443416725) (lf 3293509) (lf 7046832169)) (node (lf 12148170901) (lf 12986944727638820388896) (lf 105562780467216) (lf 12148170901))) (node (node (lf 936836693155217544) (lf 106115557171361) (lf 62129722695729) (lf 12214640694)) (node (lf 35736342732825) (lf 15906480269) (lf 1121531563521933528) (lf 35736342732825)) (node (lf 129204361715851) (lf 66526963769417) (lf 3490145) (lf 129204361715851)) (node (lf 1515577) (lf 1941733) (lf 131951596797976) (lf 1515577)))) (node (node (node (lf 89070240874630) (lf 9150449853405433594008) (lf 66528037642281) (lf 827422)) (node (lf 12282159251) (lf 13893165191) (lf 1108019665061036242) (lf 138550948364346)) (node (lf 1400995) (lf 132505178595533) (lf 3449251) (lf 1400995)) (node (lf 11745444006) (lf 999920078253801626) (lf 3506545) (lf 11745444006))) (node (node (lf 5033517067) (lf 68723839311901) (lf 1630362445917470762) (lf 14631067738)) (node (lf 120407060603027) (lf 1663051) (lf 139104664576181) (lf 15369715802)) (node (lf 127005338443943) (lf 1089990970819895442) (lf 3211569) (lf 127005338443943)) (node (lf 133603213631667) (lf 139103053652125) (lf 3375485) (lf 133603213631667))) (node (node (lf 96216999387271) (lf 139101174472877) (lf 139104396091627) (lf 15436464230)) (node (lf 2214846491) (lf 7315497035) (lf 2023607) (lf 16644874360)) (node (lf 15637749927) (lf 14967054535) (lf 3162443) (lf 15637749927)) (node (lf 16443220149) (lf 106994141352965631956762658) (lf 131951059927056) (lf 16443220149))) (node (node (lf 10403111059) (lf 12953518240) (lf 1657386792527724592) (lf 131953610063926)) (node (lf 53330676293661) (lf 1504246261309030414) (lf 2072701) (lf 53330676293661)) (node (lf 8633913990596238000266) (lf 16711885013) (lf 3359079) (lf 8633913990596238000266)) (node (lf 101717107974297) (lf 1612345848116297798) (lf 102265050841116) (lf 101717107974297)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 132506789404841) (lf 16107044894)) (node (lf 119307817394327) (lf 5436416071) (lf 1108019114164240562) (lf 15369502784)) (node (lf 1384611) (lf 132505178546321) (lf 3383707) (lf 1384611)) (node (lf 62126769446957) (lf 68725987057755) (lf 3424627) (lf 62126769446957))) (node (node (lf 11476787339) (lf 106115557187765) (lf 130307900334251) (lf 16241680498)) (node (lf 120409073868939) (lf 58829040082955) (lf 9150688575524852891828) (lf 133055537627226)) (node (lf 127005875364007) (lf 14564368595) (lf 3309885) (lf 127005875364007)) (node (lf 8929043885775664726162) (lf 1135028616763637916) (lf 3473789) (lf 8929043885775664726162))) (node (node (lf 113811198697607) (lf 532535) (lf 139104127639725) (lf 16644423800)) (node (lf 35736342749213) (lf 14027432139) (lf 1693419988130267192) (lf 131957099724906)) (node (lf 10994520700901422022666) (lf 14966907031) (lf 3359067) (lf 10994520700901422022666)) (node (lf 101717107859607) (lf 1089997568963535010) (lf 11678187544) (lf 101717107859607))) (node (node (lf 14161240211) (lf 11953940565911115726914) (lf 16175169768) (lf 105565599039546)) (node (lf 53330676293649) (lf 8191291231262545068174) (lf 1711436585126035516) (lf 53330676293649)) (node (lf 3020251149) (lf 136903762026649) (lf 3342697) (lf 3020251149)) (node (lf 136902151184567) (lf 128108608413863) (lf 15369207836) (lf 136902151184567)))) (node (node (node (lf 13356032135) (lf 103366643826858) (lf 136905372803241) (lf 1425443)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 68727329415221) (lf 133053792796736)) (node (lf 1876137) (lf 63227623530515) (lf 3178789) (lf 1876137)) (node (lf 62126769446929) (lf 68725987057741) (lf 3375481) (lf 62126769446929))) (node (node (lf 13624500363) (lf 103916399665309) (lf 129758144315562) (lf 12483674170)) (node (lf 85837127663781805736280076) (lf 129206375243915) (lf 16712130791) (lf 15435874400)) (node (lf 8486285992611741450374) (lf 14832836821) (lf 3473729) (lf 8486285992611741450374)) (node (lf 7852236853) (lf 1585320401323098192) (lf 9663922192) (lf 7852236853))) (node (node (lf 82209907429036952849072140) (lf 450591) (lf 139104127393965) (lf 12214362166)) (node (lf 35736342749201) (lf 14832771277) (lf 136905641238745) (lf 35736342749201)) (node (lf 129205167038635) (lf 1108007568620961942) (lf 3375457) (lf 129205167038635)) (node (lf 1107986675685277862) (lf 893029) (lf 119856968712216) (lf 1107986675685277862))) (node (node (lf 117108257235091) (lf 1876173) (lf 1666395641519816786) (lf 12483035194)) (node (lf 88521156264080) (lf 999912930287337614) (lf 139104597410012) (lf 88521156264080)) (node (lf 12684992683) (lf 1558296054712647754) (lf 3506539) (lf 12684992683)) (node (lf 106115288703129) (lf 1108013067185733798) (lf 1425438) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ba36dc2a70505 0x16f428e456f8b7a 0x178e1b585e28a3b 0xdac2f346dd880a) (w 0x15022f3c6d90d86 0x178c35f45158a2a 0x16942d145418daa 0x168c2d285888bc7)) (q (w 0x1b0e1e983fa8d7f 0x158a36ac2570c79 0xf1436fc5a30b4a 0x1352371c4d90dc3) (w 0x14742af46e5880a 0x151c2ae85268a3b 0x15ca373c277022a 0x52c0f045738a22))) (q (q (w 0x1bae0a784288dd3 0x1b6a376c01705f9 0x4d40f146ef85ae 0x6bc10f46f18112) (w 0x17fc0b286028de7 0xc3407983c48deb 0x197412f86048def 0x38c06f85ca8cbb)) (q (w 0x172e12a863e81bf 0x1be608881b3001d 0x12ea298c5ab0a61 0xe421f46fb839a) (w 0x60c28046fd8322 0x104c23b46ff82fe 0x1c0e09b83fc8e03 0x49a382c4cf0a11)))) (q (q (q (w 0x16cc2b0470783fe 0x1c2e1e187098b62 0x16ba386c4cb0a11 0x94430e470f8a2e) (w 0x15a42b347118c0a 0x15562b485548e27 0x346068851d0785 0x3a28ec25b0c05)) (q (w 0x155a38ac0ad0162 0x1c662af87178b7a 0x16ba317c62f001d 0x18ec007471b8e2e) (w 0x18ae315800e8e3b 0x3a318c631001d 0x93c13646298c52 0x1c1e10287068e3f))) (q (q (w 0x782390c137031d 0xfa427f4723899e 0x974302472587ce 0x1894007472784aa) (w 0x1ca609b81e48c4b 0x16c21d3c3a70505 0x53c093472b8b66 0x144c2b383c28e5b)) (q (w 0x1b4431d87068a27 0x9da397c239047a 0x44410f47318a8a 0xfa42804733821e) (w 0x1ccc383873587ce 0x1b4431d81268e67 0x7fc10287330c77 0x1cde12f85fe8e67))))) (q (q (q (q (w 0x143429447398c7a 0x1324284450d822a 0x1cee01a81948a53 0x87c03a81d3001e) (w 0x180239ec1590446 0x129c275473f84ae 0x1d0e11c82688e83 0x13b41f484ab0e59)) (q (w 0x87a396c10d09d6 0x10fa3a2c2210076 0x1c241e3474782ca 0x1d262538490878f) (w 0x154a3a5c3d30875 0x1d362af85538b7a 0x97431f474f85de 0x4dc1ff47518bfe))) (q (q (w 0x1d5609b81948ea7 0x1d5e2ff82590c81 0x88a3acc40507e5 0x3a39dc1630e76) (w 0x18b4007475b8c42 0x18641e586148c5b 0x1d7e0e380828ebb 0x1d861f183e9091d)) (q (w 0x1d8e02a81630321 0x109a09fc10d027d 0x1d9623c84770552 0x87a3b3c12b0325) (w 0x13a23b4c237034e 0x11ea3b5c3e507d2 0x162a3b6c2a70556 0xe6c35645118a22)))) (q (q (q (w 0x10fa2fac5f50d8a 0x15e2362c17f030e 0x474107476f8b7a 0x484108420f8426) (w 0xc6c1c942138236 0x16942cb4771855e 0x1dd611c826c8ee7 0x180a3bbc5bd0b25)) (q (w 0x1c3c2c94779844a 0x13d428785b48b27 0xf9c231450f8b46 0x132c26386d28b47) (w 0x70c0e582208da7 0x168639585a08e1f 0x1362285c5ab0a15 0x126c30d477b86d6))) (q (q (w 0x12043bb859e8efb 0x16542d985708eff 0x1df63be861c8b2b 0x5c60b8874302d9) (w 0x15e628b8579085d 0x17fa2c3c72b0b0d 0xc441414781832a 0x1e1624d84f48f07)) (q (w 0xf5a3bdc1e90ef5 0x11023c3c11307c6 0x11023c4c03b007a 0x64a3c5c0370072) (w 0x5940c8478d803e 0x132426683d68f1f 0xe8e1d183a68f23 0x6421d3c58d0af9)))))) (q (q (q (q (q (w 0x740c9479382fe 0x1e5e24c85008f2b 0xbf23ccc1f304d1 0x16942bd479b8622) (w 0xd0c28245978b2e 0x153e2d5854e8b4b 0x13da3cec23d0a05 0xca41c9479f888a)) (q (w 0x1e8e222846e8f43 0x8523d2c28f06c1 0xce414147a78236 0x13ac0a884248f53) (w 0x52c09f47ab89ce 0x1ebe0f287ad83c2 0x9b22eac5d5001d 0x13da3d8c26f0396))) (q (q (w 0x151228bc5170b5e 0x613b80010a16 0x142e27e81cf0975 0x89208bc117001d) (w 0xf8c1ea47b3835e 0xed413e83b687ab 0xede18683c4876b 0x7923dac5690b1d)) (q (w 0x49a3dbc1af0992 0x7940e5815f0296 0x1324110822503c2 0x131c28447b9835e) (w 0x1ef61a1848e8f77 0x13aa3a0c4bd0e81 0x19623dfc4e702a2 0x24400747c18a06)))) (q (q (q (w 0x6bc24b47c3811e 0x131c26583d68f8b 0xac415d800087af 0xac61e9848e8003) (w 0x13fc0e58187024d 0x12da15dc4eb0f7e 0x118a3e3c1c90916 0x145c2ab446385c6)) (q (w 0x1114216451786fe 0x5415280268f93 0x1f2e209847a802b 0x13a23e6c0f904d5) (w 0x29c1c147cf897e 0x16342ac47d18572 0x10cc1bf857d0fa7 0x73c10f457d8572))) (q (q (w 0x1b8426d47d58392 0x1f5e20286e186d6 0x159a3ecc3970705 0x66c23647b58f6a) (w 0x1f760d784908fb7 0x12ea3edc40f0fb5 0x114c21447df88ae 0x12c425481270fc3)) (q (w 0x49c27587e08fc7 0x124419b81a903a6 0x141c14187e3091e 0x1f4c1c247e1829e) (w 0x18fc23580ab0b16 0x17fc32487b9060a 0x1934310831b06aa 0x1f7c09343858c8e))))) (q (q (q (q (w 0xe1424784970392 0x9ec20a84190ca6 0x100c0a7813d0fc2 0x193431083fb0802) (w 0xe1622183d30a0e 0x88c20ac23b0ead 0x2ac053863f0bd6 0x16bc2de85570fb2)) (q (w 0x12b432c839709e2 0x123c32482830932 0xe141a9828b0bfe 0xf422186450c8e) (w 0xabc16182c5057e 0x141c32684410876 0x114c09342bf87a6 0x13ac3df87ab0386))) (q (q (w 0x12a4249836f0a0e 0xc1423542c58a0e 0x1ee606e85fe870b 0x141c25482b10589) (w 0xb160b487b28563 0xdc41ae47b38ea2 0x1ce21b8c5d7011a 0x105c1fe47b38f66)) (q (w 0x12b409384650266 0xafc24781610962 0x9f4326862107a6 0x6bc3a841618a0e) (w 0x159c1b583c0857f 0x2342dc85690bae 0x89c1ae865909ea 0xe6424c8341095a)))) (q (q (q (w 0x6bc2f58493043e 0x141c31087510e2a 0x12c632483b90c8e 0xec25887b906e1) (w 0xac432b82930f66 0x193431083bd0c92 0x58639c81610a0e 0x110437c818302d5)) (q (w 0xd72158c507092e 0xef43e183718526 0x6c424983410a0e 0xac41e987370c7a) (w 0x18840b0800f0a0e 0x13c438d87d88563 0x17fc32483970156 0xb1a055c3bb0c8e))) (q (q (w 0x196431f80ab0772 0x125c24c84ad0df2 0xac41578435091e 0x141c13e844302c2) (w 0x196412385ea8157 0xe5c3e083970732 0x89420a80b882c3 0x1f140d78437043e)) (q (w 0x78a158c0050006 0x9ba20ac13103f2 0xe540b0443583ea 0x12c611d87cc82c3) (w 0x2ac28382b10ea1 0x97c31e40ab8772 0x2ae2ff80ab0563 0x14222a4c54904ed))))))) (q (q (q (q (q (q (w 0x9ba055c4c70156 0x1afc23547078e0e 0x1c5606c85fe8d7f 0x1cde23587b5077d) (w 0x9ba3d9c6d50c81 0x16e427b47b983ce 0x13b23e0c5670ad2 0xafc39c47cd83f6)) (q (w 0x1cb41b183c0857f 0x7cc2f581df01b2 0x87c09384bb0476 0x1d443ab863d0ed2) (w 0x193431085ff04be 0x13c42d885b30ac2 0x124c24b8499086e 0x11642218397057e))) (q (q (w 0x2ac14184550cb2 0x7409f47d38c9a 0x1f7e0ef81e10fb3 0x77c0f0811d0fb1) (w 0x1f4e3e986488fb3 0x1f4c32383b90715 0x2ac14182e305b6 0xc1439b40ab8c9a)) (q (w 0x2ae26380aa8fa7 0x15123f0c7190785 0x151613b856b0b56 0x33e1e180cf0701) (w 0x16cc2de85610aae 0x33a2abc5b10b5e 0x162c2c685590aca 0x1eac32b840508d6)))) (q (q (q (w 0xe5c2ab84f10932 0xa0c18284550cb2 0xd242ff86450c8e 0x19341de83b90646) (w 0x193c055831b0886 0x1d42067c6530a12 0x19222abc757047a 0x1c1c2eb40cf819e)) (q (w 0x34c07180dd0c82 0xa0a2b5c64d0c42 0x1146228858b8646 0x33e055864d019e) (w 0x106c1fe814b09d9 0xa0c22c81268b63 0x13ac2d9c33b0956 0x1f4a2dec3d30b62))) (q (q (w 0xef41fd86450806 0x6a4248470786a6 0xaec28147d38956 0x129c14183370672) (w 0x16c42d942bb88aa 0x2ac1b180cf07a6 0x1c1a22ac6210c9a 0x194c06783d30886)) (q (w 0xaec32c83970a12 0xaee310864d0156 0x70c09384590b15 0x11542d885bd0922) (w 0x33c1e982bb06c6 0x1924310864d0156 0xaec19486468577 0x161c27842bb8156))))) (q (q (q (q (w 0x1bac200445588d6 0xd4c284458787f6 0xf4c15d85870156 0x882067c64d019e) (w 0x104c27342bb839e 0x193422880ce8b17 0x78a055c4c70156 0x129c27f40cf83ee)) (q (w 0x1d0c1a8872c88a3 0x6bc0fb872303be 0x97c31e87510eae 0x10922d9c5090bfe) (w 0x1bae27685bd829e 0x124c3e186fb0e45 0x1c1e3a881af02d2 0xa1c13bc54704ed))) (q (q (w 0xf2429383ef0aba 0x128c0a2848f022a 0x136c23884990942 0x16a42ba858f0dca) (w 0xefc22585670ad2 0xfbe18284050e6e 0x123c24b81c90975 0x2340fa81e08a4f)) (q (w 0x97c31e81af0a8f 0xdac2eb87510eae 0x187c321839707de 0x163e2ff86570c96) (w 0xefc396c6df09a9 0x141428083950932 0x6bc2a385d68f87 0x97c3e1863d06d6)))) (q (q (q (w 0x19642ab87510eae 0x191432383050b1e 0xef41dc86490bfe 0x194c32b8405059a) (w 0x2ac2d985090c9e 0xf0a166c64d0506 0x12c2a3c2ed0e9a 0x13bc38382b08b1f)) (q (w 0xac62ff864d0c42 0xac432c85570a09 0x11e416b82df087e 0x193414180ab0b66) (w 0xee428442b1859a 0xb5e3a783c4859b 0x1b52383c4490e6d 0xb1a36ac5cb035e))) (q (q (w 0x1d3e21d8439007e 0x10141f783050e0d 0x1c1e08d876487df 0x124a2b5c64d0ad6) (w 0x7d439147c3857e 0xdac31e85d7011a 0x194c1f7875704be 0x17fc325861f0c86)) (q (w 0x9a21f7c3970c9e 0x1d9427a81f3044e 0x97c2b4863d0b72 0xc041e185670eae) (w 0xe5c1f784790ad6 0x126425684890cb2 0x1914323874f0f86 0xef41dc86490bfe)))))) (q (q (q (q (q (w 0x9f42d986570a12 0xac6055864d0562 0x1ce21f7c23b0441 0x54413445678992) (w 0xac626382b08ad3 0x5ae10c817f02d5 0xee42b5c4c50a11 0x16ce13e803f058e)) (q (w 0x15aa3e1c28d06b1 0x10e43a585b3077a 0x16ce15880ab07a6 0x138413486d50c81) (w 0x16c40d8813c8dab 0xff400f834f001e 0x141429386d507f6 0x125c01f816b091e))) (q (q (w 0xb64310874b098a 0x10e432685b30506 0x15ac15880ab07a6 0x740ef403f8562) (w 0xf4163416b83c2 0x13aa158c43f044a 0x1ac3af45b383ee 0xf5608983d48c43)) (q (w 0x4f20dcc1110371 0xfa425b413d821a 0x12e61f484b8896f 0x6da1ecc11307b1) (w 0x43c0b741b78222 0x5b6087816c82df 0x12d20a0c10d0281 0x4440da44b587d2)))) (q (q (q (w 0x1b561f486fa836b 0x118225dc3e90975 0xf94211446187ce 0x10961f284248847) (w 0x1192214c3e50851 0xf94213446587ce 0x1bee2668752884f 0x1e423a9c3b90f41)) (q (w 0x13243e2475f8226 0x1e861f487c68f23 0xf5a285c3430a15 0x12fc2c543d78226) (w 0xaf613982bc8b17 0x1292208c3dd0821 0x4240d244a587c2 0x6961ef844c8213))) (q (q (w 0xf3a083c10702ad 0x42c1e641578216 0xf3e08583d0879b 0x10521e8c3bd0f49) (w 0x1cbc39940898112 0x5c60878170882b 0x2226c4bf0b61 0x46439e400184e6)) (q (w 0x147e28f81148b63 0x452290c5210229 0x149408a45238a46 0x14962a6829c822b) (w 0xb5214ec54b0539 0x163429242d58aa2 0xb562c682d48a4b 0x146a28cc5430a31))))) (q (q (q (q (w 0x16ac295451b8a86 0x14862d685208a57 0x452291c59d0a45 0x157413b41158b06) (w 0x14b629c852c84ef 0x3a086c10d001d 0x43c00741138226 0x446088800e821f)) (q (w 0x3a08cc119001d 0x18dc00745398bfa 0x152e31a800e8a87 0x3a2a6c639001d) (w 0x1c093400f8c66 0x2e0058126800f 0x55a006c00d024d 0x9d41e6412784ea))) (q (q (w 0x9d613a83ce82af 0x55a093c3db024d 0xf6c13a415787b6 0xf361f183d884eb) (w 0x142a1e7c33b0f41 0x109c23d43d987d2 0xf6e23c85a30236 0x1904285c1f70c79)) (q (w 0x1c088455184b6 0xb8c23c455d8016 0xa6e14d86e68b07 0x5b22c6c45b08f1) (w 0xec05c459d8076 0x5fc0b645ab8442 0x1ef22d6c2250442 0xcec24b45fd8672)))) (q (q (q (w 0x61c230433b8922 0x1c6c1c146338a06 0x12a6254858a8c6b 0x1f422c5c24d04d9) (w 0x1c3ad46378736 0x85231cc00b001a 0x19063db81e10266 0x1d6a38dc23d0a09)) (q (w 0x1d6a397c08f0122 0x7d42eb47338522 0x619080008e7b 0x145a190c72b0ae1) (w 0x142a28bc4450572 0x81c31c450b84be 0x15422b8c64d0402 0x9922a8c63f0b96))) (q (q (w 0x119228ac5bb0a2a 0x79c13445cb8306 0x1e9600c810c8f43 0x193a287c50f09b1) (w 0x19423dec63d099a 0x126c32c47c58796 0x112c22486e68f8f 0x111e22386e68fc7)) (q (w 0x13fa373c44508d5 0xe6c1c046338c66 0xa141b047e5814e 0x1fa632686388fcf) (w 0x161a3f5c41708ed 0x1d2c1e981690e66 0xfc19580ab0c9a 0xeb41d782828e67)))))))) (q (q (q (q (q (q (q (w 0x11c40a284d68e97 0x111427847ed881e 0x6962c081a48fdf 0x11da2c0c28b07f5) (w 0x10e23f8c4790552 0xc8c24747f387a6 0x1242191c4c7095a 0x3ec13647f5895e)) (q (w 0x15de28685768fef 0x19523fcc4c70599 0xf023ddc49b0f76 0x1fba3fdc4f50e12) (w 0x9e423247ef8936 0x1fcc22080ab0306 0xa8c1fe47fd87a6 0x8f411147ff8802))) (q (q (w 0x12ec36a87d89003 0x1fcc16c874e8fb3 0x2c411147f387a6 0x88a402c1691007) (w 0x77a403c23902be 0x20a404c4c9035e 0x1a605080a300d2 0xa0a041c3a10785)) (q (w 0x172a050c3a9074a 0xe9621c844105c6 0x9a21d4c54f0e61 0x1f041e1454f83ee) (w 0x1cc61d082290b97 0xdce1b9836f0505 0x106625f84190b01 0x160619f82df0db5)))) (q (q (q (w 0xe32104c20909d9 0xe842e540af815e 0x115c12285048b97 0x12cc12085028db7) (w 0x203602380629017 0x87c1118075036d 0x204620183fa901f 0x23c409c1ad03c9)) (q (w 0x205e0e784b8902b 0x12fe25f841b0f99 0x144e2dc83010a25 0x1fa2000c31d0001) (w 0x78c3918133034e 0x1f360b4815f0e5e 0x1c661e087190705 0xfa40cc34f07f5))) (q (q (w 0xa8636182a10696 0xd2e0d7815f043d 0xe2e17182db0715 0x882361c7130afd) (w 0xc14373481b835e 0x12ac0d584928dcf 0x9d62a28274903b 0x1f7a2a2c45d0a01)) (q (w 0x1484297481f835e 0xa3c376835e9043 0x107c209813e8ddb 0xc3407683c29047) (w 0x209e3da846e904b 0xb0c220803705f5 0x20a4376875a9053 0x20a636f83c08ddb))))) (q (q (q (q (w 0x1432415c27b0765 0x87a0cbc1970336 0x1b943de419b847a 0x166c25247bd8ef6) (w 0x8f413644a584ee 0xc3e18787828b37 0x7823c1c1b30449 0x20b60d784930daa)) (q (w 0x1ea21d6c3ad0a05 0x1ed41e247a985b2 0xcb4057482f88d6 0x20c61de8508815f) (w 0xef41af80730f85 0x161a146c28d0996 0xf123e1c3fb0556 0xc2c206872d8e5a))) (q (q (w 0x20ce1de86448617 0x88241ac27d08c1 0x116c1b948378df2 0x20ee26084e69073) (w 0x6822aac5550afd 0x14bc177852500ba 0x127c3f18521050e 0x187c321864b093a)) (q (w 0x1444235847102f6 0x5ee11d875080bb 0x12761d087c10781 0x1fa226ec4dd0a11) (w 0x193a292c743046e 0x14940a1841b00ba 0x157c2a982610ea2 0x5ec2f583a109ea)))) (q (q (q (w 0x9a411385610e56 0x9bc06983c50aca 0xfa02ec403060a 0xaac02e86550692) (w 0x159428886e70ca2 0x191418280d3078a 0xd8c272826f0806 0x17615f8654807f)) (q (w 0x194c26e83bd007d 0x1cca01fc6490cb2 0x126c3288655098a 0x1cac27b84f5088a) (w 0x94c1d083c10ac2 0x34c113817b0bd6 0x46c0a8826f04d2 0x195c2118429023a))) (q (q (w 0xd8c32486590ca6 0x12e201fc03f0556 0x137627484238682 0xafc12f81df0c79) (w 0x130c28447338bfe 0x20f62ff825f0c7a 0x209e1868827076d 0x17ac3fdc3a10ff5)) (q (w 0x20fe11380d302f6 0x9ba420c1f70e71 0xd8c32c8269107e 0x210428384e90932) (w 0x210e01f8649107a 0x175c1db86df0f79 0x34c07d80f90b82 0x1b94265864e8dbf)))))) (q (q (q (q (q (w 0xe841e085630bc6 0x34c24d86df0bd6 0x1b7c2b386548dbf 0xd8c324826b0a12) (w 0x1c541e045678cae 0x20fa38ac7130dbf 0x19242b3826f0f76 0x13d22b3c65706c6)) (q (w 0x1f8c29a839d046a 0x13643f681eb022a 0x158c288872b0bc6 0xedc12e85650ac2) (w 0x17042eb85ff061a 0x192c05d80fb01f2 0x112c130861f0c86 0x7ae069849b0616))) (q (q (w 0x120418f81d10211 0x15b4298815708fe 0x4263f1850d0a3e 0x13641188229081e) (w 0x178c27a84d50dca 0x15842b187770e56 0x17ac1d083c10abe 0x192c24d830b03d6)) (q (w 0x1114069861f0c86 0x141c15041578896 0x4a41e483f083a3 0xafc39981eb8922) (w 0x74432784050543 0x1cac27b84450ca2 0xf042af85610ade 0x126424d83a10caa)))) (q (q (q (w 0x34c0bd883f0bd6 0x141c134822704de 0xd8c32486530ace 0x15ac32741d18cae) (w 0x1c542d4430b880a 0xc2c0f3836309b6 0x7cc31e430b8742 0x93431f87e904b6)) (q (w 0x143a12dc1cb0476 0xc2c32a431f8936 0x96c2f583a1063e 0x79c1b1826d044e) (w 0xc7e0aa842e8617 0x126c1cec56b0ca9 0x158c32785e309b2 0x170418683b70fae))) (q (q (w 0x34c0f3836301f6 0x143e18580990bae 0xade21782b7020d 0x101424d839d0c9d) (w 0x158c2f184db09b2 0x143c2f583a10782 0x79c1b1830b01a6 0x11bc18288328617)) (q (w 0x103425184a10fc6 0x178c26d84d9081e 0x192c2b285630a22 0x136a1cec61f0c86) (w 0xe74287c4f708ce 0x15842b1872b0bc6 0x96c2f583a10dbe 0x13da12dc1e7044e))))) (q (q (q (q (w 0x14d42a48235073e 0x5cc08a850d0fc6 0x103c20684a30942 0x7cc26d84d90fd2) (w 0x18f439585e303da 0x97412f85610ac6 0x3ec2e085ff076e 0x187c321864b0176)) (q (w 0x45606981e704c2 0x14bc0d0805b01fd 0xe7427b81790a42 0x103425184a10fc6) (w 0x178c26d84d9081e 0x1b7c2b085630e56 0x26408a85eb0742 0x79c185825b04da))) (q (q (w 0xfc421865703a2 0x194c30f86430c96 0xd8c32482610cb2 0x128c25087e2807f) (w 0x74616e80448133 0x8a4207840d0211 0x135437282330462 0x13d43f784f109b2)) (q (w 0x1cac2af87770936 0x4262b185e30ac2 0x55e24d815709e1 0xabc3fe82b70ca1) (w 0x1060d0804105aa 0x97c06e873d0c79 0xe840bd85ea84b7 0xb5626084ea856f)))) (q (q (q (w 0x103409982a10c9d 0x50c26480990e66 0x1d4412f85250c7a 0x187c321864b0bfe) (w 0x195c0ab86550932 0x20fc27b849905aa 0x15bc3958269044e 0x194c1e0855f0ac2)) (q (w 0x192401f826f01a6 0x141c41e41578cb2 0xa8627a849909d6 0x68c37687c50901) (w 0x77c32a8787011e 0x193c0a7873303c6 0x12fc1de84ed0932 0x149431e84c10f7e))) (q (q (w 0x19142ff875104be 0x1c4c1e18301060a 0xa842d785b90eee 0xa86134822701a6) (w 0x1cac27a809909ed 0x14941e181430ac2 0x3f42e08751061a 0x195c1b3836b0bae)) (q (w 0x55c13482270542 0x194c30f86430c96 0x192401f826f01a6 0x130c276403f8cb2) (w 0x17ac0bd826882af 0x192432c803f0742 0x19541ce856a807f 0x1364202849b0c9e))))))) (q (q (q (q (q (q (w 0xa862b185e309b6 0xb762a882390ae1 0xa8439585e30a1d 0x17fa185c5610ac6) (w 0x195c18583c104b6 0x79c136822705ba 0x96c15b826c84b7 0x7d439c425b8ca6)) (q (w 0x195c1b585d7056f 0x10212dc25b1082 0x1524297852b024e 0x148428f864f0ada) (w 0x103423484a10a1a 0x19540a38467080a 0x42411884db09b2 0x1dbc2f181790452))) (q (q (w 0x15942b182a10bd6 0xf0418581150abe 0x194c30f86430c96 0x34c0f382610cb2) (w 0xfc12d88410cae 0x195a020c6590c92 0x454084c5ff0a16 0x194c02083a10bd6)) (q (w 0x1964324803f04b6 0x1041b581088083 0x192401f82b70bae 0x74039810c807f) (w 0x64c09c83d48083 0x58c111410982ca 0x96e1b58672822b 0xa86206840f0fc5)))) (q (q (q (w 0x64216ec2b90cc5 0x2c312430b80a6 0xd9e0038669001a 0x64a1cec3c91021) (w 0x11dc337440d809e 0xe6c2818674881f 0xb6c1634467872a 0xbb2163c4410876)) (q (w 0x19a41b344698e9a 0x12fe102826e86cf 0x142e12481ff04d5 0x9aa287c1b30441) (w 0x130433945218492 0x53c0a0452586d6 0x6ac25584908a5f 0x134e26984f08957))) (q (q (w 0xd9a298c12f031d 0x87a29ac239046e 0x63a03ac22300ea 0x154631e81910032) (w 0x12402b82ed0cc1 0xf4400b82f68acf 0x14417e42f7851e 0xf1c3cf4051851e)) (q (w 0x1041af428f861a 0x5c088404186b2 0x165424042fd80e2 0xf1e038811086b3) (w 0x78a1e8c329092d 0x53c09e4595826e 0xeca09ec3fb0802 0x1706281850105c6))))) (q (q (q (q (w 0x147a30fc76b0d9d 0xa8c1af451f8a56 0x1dc424242a38556 0x6c200452b8866) (w 0x1684279463f8032 0xa26144879a8b43 0x1f72321c1c50371 0xb6c2204645894e)) (q (w 0xc14417464b8876 0x11a623483c48ca3 0x114c21d46df860a 0xe643f083828dcb) (w 0x2c00385428ddb 0x184400645438d9a 0x1c087818e8e2b 0x2c003810d0016))) (q (q (w 0x18a239ec6110e67 0x1d36341800b000e 0x184400580070a71 0xd9c12f87718e2a) (w 0x147628e86008f37 0x1c541b3825f0e79 0x14e21b3c36704be 0x63c00c803500ea)) (q (w 0x1c560ac82230322 0x6440c780350f49 0x1e9603a81590e7b 0x1eee0ac822302b2) (w 0x7d41b387bd8472 0x1fa20ffc20503fe 0x7fc15b43678472 0x97c12e865a83ff)))) (q (q (q (w 0x1d36006874c856f 0x7fc3e2c2b70a39 0xae437641ff83ea 0x1f8e0b1810e8fc3) (w 0x1cca3f6c0750e79 0x1fb41114733801a 0x18443dd87328fdb 0x197412c873e8ffb)) (q (w 0xe6c28a879e8cbb 0x12da117c22f01d6 0x141428ac5010686 0xc2422282748e7f) (w 0x11b414b877d0942 0xfcc1f884d708e2 0x14fc2b785e30a22 0x3ac132853b0a7a))) (q (q (w 0x1ff411382430bd2 0x4a4307860709de 0x63c09b8613080a 0x67c30d877102b2) (w 0x99612285b081d7 0x9d615c86350f3d 0xac43c3827d1059 0xe6c13a86150876)) (q (w 0x29405a80770c16 0x90c0c385e9044a 0x182429c87fd044e 0x3ac2df8053009a) (w 0x63c09b81350322 0x3ae30e877102b2 0x185c3b281870ff9 0x76409a826501d6)))))) (q (q (q (q (q (w 0x63c09b81d703a6 0x1dc40ac861103ce 0x1dfc26b40eb8c06 0x18643ae877d04cb) (w 0xa5e30d81a3035e 0x1862158c5a109ad 0xc2624c877d0922 0xa5c10f82270562)) (q (w 0x101430a861d088a 0x3ac30242978c36 0x7f40f787570e4e 0x3ae0ff865d03f2) (w 0x1c1f9c00d0c55 0x14ee34b815902c6 0x1fb229ec73d0445 0x1d5c0f781f90a76))) (q (q (w 0x96432e87270cee 0xfca29fc1ff01d6 0xfce34b80070016 0x19dc29d82450fd9) (w 0x9641f987570e4e 0x19740f781f901d6 0x101415845a183fe 0x1c1c34e42b1888a)) (q (w 0x1a8434b849b0562 0x1b522d8c2590d32 0x1a7c36ac4910676 0x79c21583d50b62) (w 0x13d22d8c2590d46 0x18d61cd84990c6a 0x2d403b86930926 0x10ec39e82af0f0e)))) (q (q (q (w 0x2942d8869b0e8e 0x4dc0e981d9044a 0x17c40c782590d46 0x14fc1138243030e) (w 0x19dc29d83f30b42 0x7f40fc80eb04b2 0x1c9c3ab865d03de 0xb842d140eb83fe)) (q (w 0x9d20fec47708f6 0xc1c37641ff872e 0x1362054c0a90572 0x74c106453f9052) (w 0xe4a106c14b0386 0xae42a345a180f2 0x72c10f4547860e 0x1dfe0a5818e8b63))) (q (q (w 0x91422b85150db5 0x16962d284b68a2b 0x1c1a36dc3990a8d 0x1e4c111481188ba) (w 0x70c2d8482d82b2 0x6360a5818c8b63 0x1aa22d2c5a50969 0x17e2417c307061a)) (q (w 0x6522fcc3970732 0x3a42eb483d826a 0xdac2ef483f8bd6 0xa8c21345df8d72) (w 0xb5e18382d68547 0x3cc420c30d0fad 0x15e62bc855e9087 0x103e22182a1081d))))) (q (q (q (q (w 0x1436286856d024d 0x1bb2175c2b905d5 0x1b0c2194845860a 0x1b0e1cc82b90782) (w 0x14ae3b787770a55 0xc6c21985970909 0xe541c7838d055e 0xf2c295855f0786)) (q (w 0x133c09a81e48a57 0x80410380068b2f 0x212618383c4908f 0x212e38781b70441) (w 0x17e42f983a10d75 0x17e625385008be7 0x102417785530539 0xd9a010c3030042))) (q (q (w 0xb8c230429d846e 0x140c28081650607 0x9ba1b3c1cd0b62 0x21362ec840981d6) (w 0x174c075826f0cb9 0x213c12f884c909f 0x3b436d484d8cba 0x189412f853881db)) (q (w 0x213e0b282c68db7 0x95e33182570d25 0x19922f9c5f30be9 0x185a2fac60d04be) (w 0x14fa337c66f04be 0x18641b580e90efa 0x1972428c61b0bd2 0x1f94331485384da)))) (q (q (q (w 0xcb612f831b065a 0x9bc1ea81650efd 0xcb424a8493098a 0x13d433884990df2) (w 0x158438b872b0f0a 0x1ce41b583c10abe 0x1e6c1138009000a 0x213406a8239046e)) (q (w 0x17b411e86750742 0x1974429823b04be 0x2156103826e865b 0x2400286f90da9) (w 0x19cc196866490af 0x8dc3cd885504be 0xcb632e88530472 0xac430984cb07f9))) (q (q (w 0x18541e681fd0cde 0x18643be877f02ca 0x180430d81e90c3a 0x10ba42cc1510296) (w 0x13143b783fd0792 0xac427986130b5e 0xcac24942b1888a 0x131c42b485b898a)) (q (w 0xac424c885b07aa 0x59430a81fd0cde 0x7a430e877f02aa 0x5440a586010c36) (w 0x215419688590df2 0x8e411e82370f36 0x213442982270cba 0x9bc00480050e72))))))))) (q (q (q (q (q (q (q (q (w 0x13141ea42b18cba 0x1d424a849302ca 0x140a196c50f00ee 0x734181c5010606) (w 0x13dc20784da898b 0x15842b1872b0bc6 0x14fc1e084a10946 0x188c32f836b0742)) (q (w 0x5940fe440f8cce 0x103c332450f831e 0x21540a880d50ce6 0x89c11d85350bda) (w 0x197442681e704da 0x103e32e826f04be 0x1974207859b0ce9 0x3cc413440f84be))) (q (q (w 0x4e40c940f386d6 0x4b420648538c7e 0x5640b1810f0ee2 0x13c026810c90af) (w 0x215e42b8191031e 0x184c30a86f50a61 0xdac1d08841051e 0x89c10b860d01ca)) (q (w 0x39630d861d03ce 0x19bc07288570b7d 0x21540a581510a1e 0x8f411b87710bd2) (w 0x9b413782390476 0x213432e82b1081e 0x5c3ca40e58e72 0x77c158c3c7051f)))) (q (q (q (w 0x1e5628386f583c6 0x1d2c16f83a30765 0x61c38a48418686 0x124c31a860a8e2b) (w 0x1dc2f4861d016a 0x90c12280a50e7a 0x6bc10f8225044e 0x1b9231ac6110ebe)) (q (w 0xe5c30646e582b6 0x16f2426c61d09ee 0xaae27484eb0556 0x12e41a0827b0dd5) (w 0xb4c14d46eb8556 0x11ac0bc8145037a 0x6f623684f309e2 0xc6214dc3f10c25))) (q (q (w 0xec11042d384fa 0x11b60e481cf0faa 0xf0a42ac183031d 0xdc0b74859860a) (w 0x8f4134485b8326 0x217e16f83b290bb 0x210628088410a09 0x1b12430c45d0fe1)) (q (w 0x1c9c3014863855e 0x21844208245049e 0x1402420c45d0c22 0x1972430c4b30482) (w 0x1304275820103e2 0x2ec1bd83b3067e 0xe8c3a5860b0bd2 0x12cc308847b083a))))) (q (q (q (q (w 0xdee430880b05c6 0x184423985811075 0x12cc405886106f6 0x202e103885c86f7) (w 0x20ee23b86111071 0x7ec32e4861883e 0x130443084ed040e 0xdee1bd8771083e)) (q (w 0x107c28e81fb02ad 0x804393486186f6 0x21843b884b305aa 0x13fa16ac37b0c06) (w 0xdee26f86111072 0x1c9c41cc24b04d1 0xcfc2c6828290c3 0x184420e837b0b02))) (q (q (w 0x20ec16a437b85aa 0xc4c07f42d586f6 0x14740f68860883b 0xcb40b645818c06) (w 0x87c110803b0172 0x70c134458d8356 0x182415c860a9077 0xc5c18984310746)) (q (w 0x3042af80ff0ede 0xe0a430c26d077e 0x182430588658572 0x157c1de83870e2e) (w 0x3d426783c10a12 0x2941ca86050cba 0x11ec1808860870f 0x554306836b070e)))) (q (q (q (w 0x186c308821f0442 0x140c1ca85d305aa 0x140422786150886 0xe1e18b828285ab) (w 0xe3216ac24105a9 0x3a42e9438d8166 0x93c3b885e9040a 0x9bc13681cb0e22)) (q (w 0xff2430c60509de 0x210423c48678836 0x14e43c581909083 0x13c1e34869826a) (w 0x21ae0c981e303be 0x21b61d0870b09e9 0x77a437c1f70e85 0x133c3e2487183ee))) (q (q (w 0x85c3e24873842e 0x21de0fb815690eb 0x9ba43cc8730a11 0xdac2e9487b83ee) (w 0x21ec30d887d8c1a 0x9ba43dc87504ba 0x21ec393487f83e6 0x122c03c81b890f7)) (q (w 0x164c27948818392 0x220e1b5860c8b27 0xfc2442c8730599 0x93c13443218642) (w 0x21644188608910f 0x11e40c387329113 0xc044448617083e 0x13d42dc87130786)))))) (q (q (q (q (q (w 0xe5c1348227039e 0x222624c861101a6 0x21ac01bc037031d 0x3fc3b8812b0ece) (w 0x9a430e8711049e 0x1834444861d0966 0x186c2d9887703ee 0x174c1b1860d06d6)) (q (w 0x221c1bd44b38c16 0x77c03881b886f7 0x4ac3b841b983c6 0x12cc43a47118372) (w 0x1c9c43d825510e6 0x85c3a8888504ba 0x1dc40ad88688967 0x2a40d4848d0c2a))) (q (q (w 0x1e4304860b065e 0x1c8c0f183bd0772 0xa94267835f06ba 0x1834075827b0046) (w 0x3f42df80d306c6 0x102404a80f90bd2 0x147412a86050ea2 0x8e259825d042e)) (q (w 0x78c09581350049 0x3f407580950046 0x18143a884cf0812 0x85c28e84b304aa) (w 0xef4149402384ba 0x9ec19e835d06b6 0x27c09b81350c42 0x133c1b181e303c2)))) (q (q (q (w 0x13d42898478812b 0x187412983a1030e 0x9a41bd8227039e 0x1872054c4990bd2) (w 0x73c3b8888710da 0x252129c499044e 0x102407c8023011a 0x181428e84b301d6)) (q (w 0x85c3a8825504ba 0x17a418680828047 0x34c07e80f90b7e 0x93412487708107) (w 0xa960b386fc812b 0x11201bc0370325 0x8043b8432f85ce 0x53c0c9433d840e))) (q (q (w 0x102620f81fc86bf 0x18521e8c4c707a1 0x4bc39944b384be 0x1832289c3e307aa) (w 0x37e06f85bf01ee 0xf5a07bc3e30ebd 0x103c15b43d787c6 0xce01981d0856f)) (q (w 0x16f20e8c3e708c5 0x3e4285440f87ca 0x142e25e874888c7 0x14228ec4c90c89) (w 0x342ae4051877a 0x16ce26185b28abb 0x165a2dec1231021 0x132440f45978122))))) (q (q (q (q (w 0xbde1de82f68c8b 0x149a28ac1210a29 0xf8425245278ec2 0x1bf626787ae894b) (w 0x1022155c76b0555 0xf7415044098236 0x2661ef80988543 0x1f32010c2870041)) (q (w 0x13840544749899a 0x12ae25e84aa8153 0x1c1a196c1b30659 0x71441d47078246) (w 0x67e0cf822e8ebf 0x1d22010c36d0041 0x60c230422f82ca 0x1d26096819286db))) (q (q (w 0x20b40b1855d0db6 0x12ea3d7c7390446 0x1d0a3e6c23d046e 0x1a0c3a648118426) (w 0xcec25d84908e9b 0x207e39987e88677 0x11ec23c83e5030e 0x9b43d881f3105b)) (q (w 0x20ee180887504de 0x20e2434c7130781 0x8a424e483983da 0x21ae0c1816e8453) (w 0x21aa114c0230451 0x1d72435c18f006e 0x167c2b783f10922 0x186c13d84db0976)))) (q (q (q (w 0x7b40ec81d3084e 0x25413481e703ee 0x4dc095861307aa 0x21d4011886b0252) (w 0x17a420182170ea2 0x974221861d0452 0x21ce0f6826890db 0x184404a887b8e66)) (q (w 0x1543ca8704910b 0x22143b381f30256 0x21b418384530c12 0x8a42f480fb0b7e) (w 0x11ec41d80d310ea 0x85c3a884790886 0x20ee12e861d0602 0x1cca436c4cf03bd))) (q (q (w 0x1422444c1f303da 0x9e42d1488b81ee 0x97441d860c8b47 0x21ac09587329077) (w 0x20ec22e844f0b02 0x85c3a8861108f2 0x1c9c180887504ba 0x223620181fc9077)) (q (w 0x223e13481c503c1 0x1d3a448c8890e66 0x153c3b2474f87ce 0x64409181830f26) (w 0x1d9e0c981370ece 0x224e0f981ed0fd1 0x22561f283e708ed 0x9b444bc06108f1))))))) (q (q (q (q (q (q (w 0xdc0bf818300b2 0x100244cc137031e 0x6c423c83cd05e6 0x63c0f2815b0306) (w 0xcdc020489b826e 0x21ac179830f06c2 0x1d94151845308f6 0x1541de85391136)) (q (w 0xc2437140418c22 0x9b40e980d30c1a 0x114c0c383d510d6 0x20ec01187650b7a) (w 0x184444481e70c36 0x21d4393875103e6 0x10444c821704ba 0x1844444876703e6))) (q (q (w 0x1c9c10b875104ba 0x21ac3b2404190ea 0x133407b81d90dca 0x1c4c1e2860c81ef) (w 0x100c26d85a905e7 0x60c136847701a6 0x4d4184c18f02fe 0x186c41d80230082)) (q (w 0x7cc44480f703ce 0x1c9c3a8825d0c22 0xc22020c21710ea 0x79c444804103ae) (w 0x1c9c41d88750046 0x186c10b87510c22 0x1c84383404184ba 0x1d92184c18702fe)))) (q (q (q (w 0x10e2372c1370256 0x16417a82f11116 0x190a178c0370326 0x5c0f181dd0992) (w 0x5bc1788643800a 0x64c0c7803700c2 0xc2430884790dca 0x13cc17985b882df)) (q (w 0x142426486190efa 0x21ac227861d0f2a 0x34c41d8023006e 0x9a40b78443044e) (w 0x1c9c3a8804104de 0xbc610b825d10ea 0x1832179c5a3084d 0x1ccc2c0861d0e62))) (q (q (w 0x5bc22180d30c22 0xbc409588850bd2 0x85c3a882690612 0x9bc12e883b10ea) (w 0x10f2020c7270082 0xfc41bb875d0dde 0x1e1c12984030b66 0x17a407f84770c26)) (q (w 0x5fc094813700c2 0x46c3b3824d030e 0x1d4430887110372 0x15bc13484c3042e) (w 0x97430683c50abe 0x9bc069883b0046 0x1c9c43a804103ee 0x6e6047853882df))))) (q (q (q (q (w 0xfc40c8875d02ce 0x4a407f861300c2 0x7404b84030826 0x22442d984e903be) (w 0x4840e781c50492 0x157c2b7816f023a 0x20ec011860d078a 0x85c3a8825d0c22)) (q (w 0x9bc06982690986 0x1c9c43a804103ee 0x17a4114860c812f 0x110c0c388850c3a) (w 0x11ec23c841f06f6 0x9a410b875104ba 0x1040fb826f01a6 0x3fa0b7c72710ea))) (q (q (w 0x1d9c2d9806106ea 0x107c04a87710152 0x1d44134816f0c1a 0x9bc069825d042e) (w 0x1c9c43a804103ee 0x129c279861c8153 0x11dc27484430932 0x7140f581de8453)) (q (w 0x104c0548613039e 0x15bc39582290806 0x18341e2855f0ac2 0x34c113816f012e) (w 0x7dc261826f04d2 0x97441d87270082 0x14e2020c8750046 0x77c321809780e2)))) (q (q (q (w 0x2a60c9803703c6 0x2542f487fb0c19 0x4dc15584990256 0x85c26187510152) (w 0x34c13482270082 0x1c9c43a81f704de 0x129c30e825d0046 0x9a405481370556)) (q (w 0x85c3a8872703ee 0x21d4261804104ba 0x7ae395879e82df 0x4dc15542298ac2) (w 0x85c3a842538986 0x1bac127877085e3 0x94c09b812b039e 0x153c30f82f10152))) (q (q (w 0x85c0b7872703ee 0x130c268804104ba 0x94c0f140a990ea 0xec39e416f8986) (w 0xff43ff842885e3 0x1c4c37b860c86ef 0x174c20184db0b52 0x1bec2df86170c36)) (q (w 0x6c4087801b009e 0xf8c444815b079a 0x79c07581f306ee 0x8c12e81e303ca) (w 0x133439380a90082 0x64c01b818f10ea 0x34c29f860c86f7 0x1874282826d072a)))))) (q (q (q (q (q (w 0x167c3b7842f088a 0x8c249849909b2 0x186c02086170e4e 0xf3430a80a904ba) (w 0x56c0bf81830792 0x7cc0f6877106ee 0x43c0ef807303ce 0x5541bd8017078e)) (q (w 0x13340c9818f006e 0x2a4020887504ba 0xbf40ef437b8e4e 0xf540ad888903c6) (w 0xdc0c7819307c6 0x10f601b86f485fb 0x174c30988430c19 0x13c2df86170c36))) (q (q (w 0x43c054804104ba 0x125a2c0c0eb03ce 0x16040d881e500e6 0xdc0c78193087a) (w 0x21d4393837b05fa 0x21d400b81b885fb 0x1e5c240443d84ba 0x187421e81e50346)) (q (w 0x1dbc3bb842f088a 0x185420284db0b3e 0x186c30986190eba 0x21d4011825d0c2e) (w 0x60c0f380a90082 0xdc1bd815b02fe 0xbf40c781550326 0x9740f981ed0ee2)))) (q (q (q (w 0x25a17ec72710ea 0xbf40f181df002e 0xdc0c9887504ba 0x183204bc875099e) (w 0x56c0c442fd860a 0x111404a80430c2a 0x2184074861d0bd2 0x183437b83c50b7e)) (q (w 0x8c17e846b0886 0x1c4c2d3851104aa 0x2a430d84050b52 0x4dc30980410c2e) (w 0x7b43b880eb0ba6 0x21d404b812b0e4e 0x56c30a404384ba 0x14c30e8191088a))) (q (q (w 0x1bdc1e285bf10c2 0x10430b82550046 0x1444235860d04ba 0x174c2d487130b4e) (w 0x1c9c0f6877101d6 0x136c02186090256 0x184c0208617080a 0x8c43a8097026e)) (q (w 0x25612e80a90c36 0x14c0c8818100c9 0xc0430686f70b7e 0x1dc40218609012a) (w 0x1c9c07581ed0ba6 0x136c2d487130256 0x2a430d84050046 0x4dc30980410c2e))))) (q (q (q (q (w 0x9bc12e8875012e 0x10e39387b90e4e 0x221c134824b0ee1 0x5140f380990c3a) (w 0x1d6423884db050e 0x158c2b785110bc6 0x1cb4328855f0aca 0x4ac0948023078a)) (q (w 0x10142fd860701a6 0x4dc30980a90c36 0x10c17e8875012e 0x97439380410c2e) (w 0x974304825d0c1a 0x8c1de88788047 0x1042011c2170ea2 0x224c13540418aee))) (q (q (w 0x1961cc87188087 0x25602b80550a71 0x119204bc4cd0b29 0x153204cc43b0c96) (w 0x1b3c003800b001a 0x99c0f987fc8153 0x516011860303da 0x4ac0c7821903b9)) (q (w 0x9a43a182370e66 0x8c3018895028a 0x10bc24a875c8303 0x16bc04f876f00da) (w 0x127427b87cd06c6 0x11e41ed844304fa 0x107c10c8155044e 0xf5430a81530842)))) (q (q (q (w 0x105c309818f02ca 0x8dc3a187330a1e 0x217430e83a1112a 0x180c134823b0bd2) (w 0xcdc04f42178046 0x85c187807f00f6 0x8ec069805301fe 0x17d40a982190436)) (q (w 0x8dc3a187330a1e 0x64c0c78269112a 0x604011860310ba 0xdac221849c842f) (w 0x3f403085d308f2 0x142fa821700b2 0x1874113818101a6 0xdc0c9823b0bd2))) (q (q (w 0x2174287841f0c36 0x9a411b87430e66 0x85e44a80230c06 0xacc25084a3088d) (w 0xbb427a84f7050e 0x15842a9872b05de 0xe8418383c30abe 0x956263833a8437)) (q (w 0x16fc304821b0be9 0x184c10b8857012a 0x107c20b86150c36 0x64c28781650092) (w 0x183c2fd8607031e 0x1874113818101a6 0x50c11d85e910ba 0x9a411b87430e66)))))))) (q (q (q (q (q (q (q (w 0x85e44a80230c06 0x110c18085cb0be9 0x85c0a7847708f6 0x8ec399861d0bd2) (w 0x1d0c42e8227046e 0x8c301889504d2 0x1fb210bc18101a6 0x17cc428425d82ca)) (q (w 0x1c3c19680ad016a 0x7f40a887fd039a 0x79c03a8159067a 0x180c12e80eb0ba6) (w 0x58c3f642878046 0x180c14385390567 0xdac29f42878046 0x17d4133828685df))) (q (q (w 0x140ac853c850f 0x17a4059860a85fb 0x1c4c1e083a1072e 0x1ff426d870f0b52) (w 0x186c201815106d6 0xa1c17e833d03fa 0x174c0f380d30c3a 0x180c133825d01d6)) (q (w 0x136a143c5f50046 0x100c1ca83379052 0x79c0e682d50a06 0x174c1b580230c06) (w 0x1264371437b81d6 0x11ec06083010a06 0x84442b815101fe 0x79c069821d06f6)))) (q (q (q (w 0x186c1b580230c06 0xf6e07585d30bea 0xe541d585470c15 0xc0437184990a06) (w 0x12402b847b0c12 0x1ebc0a885bf01fe 0x1c3c110821110ae 0xcf430d836b07b6)) (q (w 0x225400282fd0fda 0x3ac2e981e701a6 0x17d4133825d0c2a 0x10460118603050e) (w 0x3fc188874b0199 0x116c0308059008a 0x1ac23b847b0326 0x84436d81510296))) (q (q (w 0x88c387822102c6 0x3fa022c0eb112a 0x64c1ed8061015a 0x5440a5877f08f6) (w 0xc4607580230c06 0xc443fe875f06f5 0x34c19e861b008a 0x180c14385f504ce)) (q (w 0x2102188c4110046 0xa1e143831108ba 0x22220c0c181042e 0x2254072826f0eea) (w 0x85c0a28286842f 0x21420a2c0230c06 0x7a42fa83a104aa 0x102420b861b07aa))))) (q (q (q (q (w 0x1c4112816503fa 0x1dc442e861d00de 0x8ec2f48743046e 0x174c300814504d2) (w 0x8c30182170302 0xf0c22187c083d3 0xe8412ac30708ee 0x16fc2fa8609029e)) (q (w 0x1b6c42b8763006e 0x217430e822701a6 0x17a43a182370ee2 0xa3c0a282690476) (w 0x8c30182170302 0xa1c04381e8850f 0x8c30182170302 0x4ac01b81b883d3))) (q (q (w 0x8dc3b8828f03d2 0x6040a282690e86 0x5160118603042e 0x1f820c0c2670441) (w 0xee41c941e9814e 0x19b416481e90cc6 0xc4c0c8866102ca 0x2407f831500c2)) (q (w 0x1f14069807300de 0xc0412f86650bda 0x1ce0a2808f010e 0x19d420f825b0939) (w 0x9a442e82270a6a 0x21c2ec8181042f 0x1cc23d84790886 0x51412f85ed0cca)))) (q (q (q (w 0x1f14069807100de 0x23c3e283ef011e 0xc22039c07100de 0x9b415b888903ee) (w 0x18a2043c89504de 0x75c0c7803702b2 0xa3c44a80231112 0x18404680fe8303)) (q (w 0x46c3b3824d105a 0x1cc0c082690242 0x9a12dc145010e 0xdbc2d94027855a) (w 0xaa418a84270506 0xc40fe802700c6 0x3fc026819102ce 0x4dc095828f112a))) (q (q (w 0x924125808d006e 0xdc095874d039e 0x9a414780230c52 0x51404380730302) (w 0xdc08b403184b6 0xc411b87330256 0x22540c0826904b6 0x5140438073051e)) (q (w 0x6dc3a986628063 0xe840688225014e 0x12c01c82370cea 0x170c33285ed060e) (w 0x64439e826910ba 0x3ac07e80f90cc2 0x1894049876302c6 0xa3c03980310f8a)))))) (q (q (q (q (q (w 0x21c069825f010a 0x53c12a4031828a 0x1ce3b180370cc2 0x19c41ea83270929) (w 0x1e140b28219061e 0xd7c339818f00b2 0x11e43f5841f029e 0x13dc24c844308ee)) (q (w 0x1cc36d889509ea 0x19d407c85ed0742 0x9a4113853510ba 0x3f42e1866501d6) (w 0x97c04380d30f8a 0x29c3314085828a 0xef405e82830716 0x27c03e806d00fe))) (q (q (w 0x11e433081530842 0xd8c180830708f6 0x146c38983c10786 0x1b6c04285bb0b72) (w 0xe840398031112a 0x217433a80f90bda 0x3ac13482270a6a 0x1f1407e85c30cca)) (q (w 0x51412f808701a6 0x19cc10d866a80db 0x107c20b866d0cc2 0x143c0b2804900ae) (w 0x1b4096818f0326 0x89c29a86750286 0x21742e186650bda 0x3f407c82690e86)))) (q (q (q (w 0x1f1404380d301d6 0x97c33386230cbe 0x8ec07f406d828a 0x5143e2806d010e) (w 0x159c1d582dc80e7 0x157c24c85530a06 0x3fc1b583c50dc6 0x11ec28783010cca)) (q (w 0x79c42381510ce6 0x19b4330807304d2 0x64c0b28057009e 0x225408d812d031e) (w 0x17643e2808701a6 0x1ce0a2825f00da 0x140c38780c101fd 0x1b8203ec1cd0a1e))) (q (q (w 0x100c2fa807f860e 0x64c02785c300fa 0x79c2ec808701a6 0xbf442382110ce6) (w 0x14d4134806d112a 0x51412f87c500e6 0x7a41d1866280fb 0x7f418083170a06)) (q (w 0x97c336889508f6 0x11cc13c880c810b 0x17b407f8085084e 0x199444a876501a6) (w 0xfb42bc409f84be 0x34618382d7078a 0x170c025807f06d6 0x19b4332809f01f6))))) (q (q (q (q (w 0x644221815502ca 0x64009866b0eca 0x21c069807d0272 0x19cc0f380030bb2) (w 0xbf44238211039a 0x14d4134806d112a 0x51412f87c500e6 0x7f41d6830e8027)) (q (w 0xb2a03ec89508f6 0x9e414482f90776 0x27e001842708e6 0x27c23d807d0839) (w 0x4e400f81650eca 0x198402b81930322 0x211c10881cd0026 0x1cc29a826905fa))) (q (q (w 0x514043825f112a 0x11a009c06d0f8a 0x14c031401f85ce 0x9c00f80ff008f) (w 0x21c20e847b08f2 0x564009816300da 0x88200fc1450f8a 0x343af801f015a)) (q (w 0x51412f88950a6a 0x1f140b186db02b2 0x1140fe401f8026 0x2b41348151040e) (w 0x5640a280870476 0x4c3e281630db6 0x110c10b85f4804f 0x107423d847902a2)))) (q (q (q (w 0x34c00f80270bda 0x97c03685d9010e 0x1f4200fc7c5028a 0x2d438b866308ce) (w 0xdac26d870f0b3e 0x340e682010ce6 0x97c0f3826702a2 0x225c1af40638806)) (q (w 0x9a410b85350886 0x225433280ff00c6 0x17643e2808701a6 0x198400986db00da) (w 0x18e0a2825f0bda 0xa0c05a83250721 0x21418b866309f2 0x225433280ff03d2))) (q (q (w 0x97c2f6866d01a6 0x11dc23d82e10602 0x8f416487c503fa 0x11dc23d81fd05c2) (w 0x19b4036808700c6 0x1f140b186db02b2 0x97c00f86610026 0x223403f4073828a)) (q (w 0x79c1008673008a 0x9a42e18665001a 0x8ec07d80ad004e 0x1b6c00f866100e6) (w 0x34c44a816302b2 0x1b42ec87c5010e 0x7e009814504be 0x9e3e280350445))))))) (q (q (q (w 0x8ec01380750db5 0x1160c880130f8a 0x7f2039c05301fd 0x14d411c807d829e) (w 0x97c01a80271002 0x6440c787c5028a 0x104c4084027803e 0x18423d80630a5e)) (q (w 0x114039802700b2 0x19b400f818f0322 0x1f140a2808704be 0x14d200fc01300da) (w 0x1b6c23d8075029e 0x21c12f804d00c2 0x6440c78013028a 0x3fc3e2801f02ca))) (w 0x1f1400f8165008a 0x4e0368145010e 0x7e13481d3043d 0x13c013031e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2332724719933924086383570313297926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,132504104648879),(10,109412682498185),(15,7121289991998452088999),(16,36573806428446221117038606),(17,59),(19,8892199941622730186922),(24,132504104591511),(25,111611974123661),(27,11745411211),(31,138554572808366),(32,2434149150677748454006948261855266),(33,7121289989798824870048),(35,7674777876003038527624),(40,114363102011527),(46,12013912178),(50,29319808829433623911571482),(52,534854176828936409132123234440),(57,7637740264971700469903),(58,103366643761299),(62,9298244509314214863015),(63,299612925157396172342818971665),(65,871568124268244830591187165214),(67,1085473624813731871),(68,1107986124989735047),(74,932341339932188702),(75,1040432681274695830),(76,9298240006267967209642),(80,1026942225773822109),(84,1116991675178483832),(85,1094505017351143598),(87,8966117539901095518355),(103,9187586540330844209302),(104,147019763064197092817194210100238543364110),(111,9664208929),(114,12550848672),(117,1515673),(118,32342344752912628822712334),(121,36574175493945280184918033),(123,41211078221260508592906122172170608808),(131,1342104577746755594),(132,8375664078813198925959),(134,91819019944070),(135,94018043199622),(136,98416089710726),(137,124804368777350),(138,846779546028163211),(140,95117554827398),(147,194621209362531),(158,74357461319984127709397126),(159,1035923583082487942),(160,1035927981128999046),(162,132504104591390),(171,1121523865061097655),(176,9002853376764601409627),(181,1107986675685277831),(182,1053937981860438154),(183,75264635363083714307678358),(184,8633945522390900760714),(189,106115557081245),(198,833262149740863630),(203,123616834470152191827386402),(205,1139516821147631786),(207,309519165923762277076787503121),(210,14610325769466728251436),(218,837769598330101906),(219,1089971177462849682),(220,824241754198818846),(222,34714767393885933500583382057903757640672481845282),(232,1135037413930541228),(245,15385147569556775731260),(254,1135039612953886892),(255,309519165923789312969746645018),(260,9187586561773535764633),(262,1116998273120755879),(263,1116998273120780440),(265,1116994424628682904),(276,13023964328121953124412),(279,8671010148974098571435),(297,75264635363083714307678375),(299,119859653820506),(302,129205234262191),(306,36574286205938771480215602),(314,309519165923766794971609792538),(315,14942313105852063088706),(326,127008090218643),(327,11745288327),(331,2810231496001351600628095543968409836231000094),(333,13208904641871515795486),(334,869298644482113704),(336,2535600816102142132265419658395682),(337,74962477663656445845242006),(338,129758144094347),(341,75264709168105197135134887),(344,98418035974282),(345,103366643802251),(349,1103484725191131290),(350,12175328513094859710474),(351,16308920494),(354,8966176068551893532811),(355,8670987648019868237962),(358,2015451),(361,959381633421082768),(362,42041784871398479021154815372195725342),(373,12322906976431257542726),(375,36574286124867378299011097),(376,96217670500491),(377,623996741945458426917663637672),(379,9076743954549949677703),(385,9335151511563211866284),(388,9150670531986265071789),(389,113811198918801),(399,1630397080600928354),(400,1715928639545819174),(401,139104530219221),(406,9003105586046356021395),(407,1067447679351627914),(411,36573843403009611417452576),(413,76171477328801312108085426),(414,1121502422503882782),(421,8966176069101918019757),(428,1616856045618741298),(435,626470202364397343411522625708),(438,1080994218401956011),(440,609136020532974245455309488262),(441,136904500256972),(443,74962477695182193261084838),(450,13577312604388730871887),(451,8892357580805304320145),(454,8191345281055680061597),(462,1108012515214565475),(466,9298240006267967611082),(467,3481963),(468,12212194982943049449538),(474,138553297944732),(475,12987016787981636993041),(483,98416425255046),(486,16242262243),(487,136355885244595),(488,133605831172274),(490,15705358563),(491,2023651),(492,136355885326525),(505,864790096045736000),(518,96218408689799),(519,1080992019110232231),(522,7121285487298574753916),(524,136904701657289),(529,1135041812513890484),(530,1080992019110232232),(532,1117024664621220008),(538,106115154313369),(550,1121523315976634537),(552,1139547611231781084),(554,37783212016548400826384464),(560,1080994218401956012),(561,106115020071065),(564,29319698112943136232964110),(566,134702725243019),(594,297140974714950986839901093940),(596,9187573055923462799573),(597,1121529913046163637),(600,869297544769020057),(601,15704342583),(602,1135043461982863540),(603,1117027414004367540),(604,1135041812513849524),(605,1135043461982617780),(607,106114214789273),(610,76473413581726355199271084),(617,114852565094403134571905113),(622,623997044508990752148120076468),(645,1139547611231699122),(646,282281160255261575416230772770),(648,3481969),(649,8634098642579275219111),(650,9335169527061300076717),(651,309519165923766794971811274812),(652,3547409),(653,3547421),(654,9335174031210079281335),(655,11031603344631304355874),(656,869295895300276381),(657,14647165183078376472610),(658,9113511280876987007001),(659,76171477328801312108347602),(660,16309272759),(661,302207132565953805141456416732451109683232),(662,3350827),(664,127005338452137),(668,80273610948638),(669,58035339234529919429312576),(671,36574286124867380446691360),(672,1117019161626460249),(673,8929034874177625145458),(674,1139544862318100653),(676,15052993570294320398402),(677,1080944184179867760),(678,1116972981198831736),(679,136902151209143),(680,100066967740470),(681,3383631),(682,2974031),(683,16980091054),(686,1026919683100868776),(692,128106058186921),(693,16309346526),(695,3383655),(696,1121502422503899308),(697,3481959),(702,32342381650910976496230442),(705,132505983910093),(707,614092617278932528298211213510),(709,106114483224733),(710,4949509652880304352908220803940508),(711,240188175867049786649616834577),(713,1670904189016703036),(715,100617260753031),(717,139101174456480),(718,1053937981860438171),(720,8191340768108123209875),(722,9150688575525389566132),(725,65893393987040003142942866),(726,8633918497494601515146),(728,102816753819818),(729,1121530462130938039),(734,1139547061341700269),(736,9335151499467107565724),(746,684627416971264024),(751,9150566928848098377817),(753,3449209),(755,1117024659184681049),(761,138553096110173),(762,1491040),(764,1139547611231781052),(766,1108019114164330709),(783,135255299653752),(784,116560246309013),(786,819735405792378934),(788,837749804301860922),(789,864771402066083904),(790,927821796849270862),(791,981864992377716826),(792,80273610948704),(793,9335151511563212128460),(794,4929187614989225839203931833057310),(795,104576695564619044209549341),(796,1026919682765324456),(797,1135006073687965820),(799,1108012517093924999),(800,337600986675638861939604409389070704378006),(802,73450729886136926427529384),(808,34156139369260888915304480),(814,1573046),(823,16107618416),(863,1697919189174255696),(865,2170460493158237499332609477705757),(866,129206173802669),(873,16576823398),(874,76171477328801312108126386),(877,100065357152390),(878,69518842983037269615321177),(879,34155733468823776722681870),(881,36574286124865180886564896),(882,74962293209725405503021223),(883,111225787599529900205940815),(884,9076622340864785834134),(885,41875732796355807458372374231394975911),(886,29319808793404826892607514),(888,9076626847213594812551),(889,1094478076094898346),(891,12987016787981636935697),(892,1094477525801844870),(894,8486326530506415587462),(895,139104596893867),(896,136905372827879),(897,9076843046387410460847),(898,1818807),(899,1117025214578606253),(900,3121505),(901,1715924790516776992),(902,1892574),(903,102816753819802),(905,3514721),(906,1067455927769473054),(907,3383643),(909,1139540462862344379),(910,1134987379708313724),(911,139101174341792),(912,127005875364010),(913,101167352135830),(914,16980418780),(916,9076838516396282732694),(917,3416445),(919,100616992120970),(921,1026919682832433320),(922,16980418748),(923,34156139369260889183813712),(924,1491118),(925,846779546028261515),(926,96218677207186),(927,9335169527061367193780),(928,1139547611231617208),(929,106115422945453),(930,103366643826827),(931,1062978718233223343),(932,96218609991815),(933,1139536064882999453),(934,837768498281513018),(935,8671001163217602461900),(936,1523886),(937,133605361270938),(938,1040432130981970062),(939,1573038),(941,95667310641286),(942,1089999759597133854),(943,12953493683),(944,135256239546578),(945,113812004266123),(946,9150670557827942875304),(947,8892199938873145794702),(948,869297544702107818),(949,136905708314808),(950,16175014089),(951,3383659),(952,98967590600734),(953,3449203),(954,106115422855328),(955,3383667),(956,801734202495549470),(957,13872496542762679066649),(958,1135043453391888414),(959,101716571013289),(960,93469629595678),(961,1094477525197996179),(962,14020088512500852293692),(963,16242229475),(964,129207784136843),(965,129207784038539),(966,109413152178311),(967,129205167054990),(968,1094498968359362743),(969,103915594293390),(970,8228076619822955544714),(972,106115490046121),(973,100067639132328),(974,1139544860908855483),(975,14020088508102268911676),(976,12953550905),(977,13577366650333239574576),(978,6936818041063988347035),(979,9150449853405299318936),(980,1026942225236975816),(981,616568497505117774933978185928),(982,609136019315345003808002588806),(984,12953493664),(985,12886393006),(986,3023201),(987,1094477526070509718),(989,103366643802285),(990,106115422871725),(991,1121531563521802409),(993,614092617278932528298211352774),(994,1523894),(995,1135002771730112627),(996,13356005721448725102666),(997,136905372786896),(999,1121530463204991160),(1000,104576031414278396255133725),(1001,9187586567821520724149),(1002,134702725243050),(1003,299615645461932312132019552281),(1004,5111781312737684342291344024551598),(1005,13577348635934797078569),(1006,9076897096180008706231),(1007,74357424237336549335089320),(1009,842269349062525062),(1010,12765709898993713274909),(1011,1108007568217915463),(1012,98967724851368),(1014,103366643802282),(1015,114852565094406983399596124),(1016,16175169737),(1017,73450951463264434129682638),(1018,9335160520411197120690),(1019,106115489833105),(1020,1990875),(1021,37783211944479808718897181),(1022,6936818043812901617694),(1024,1139516821147566234),(1025,846779545692643467),(1026,1058449279075721355),(1027,1058452027854921882),(1028,1094477526137757862),(1029,1139547607875936425),(1031,8929070911221921120426),(1033,9076640358011872919699),(1034,1107988324952621203),(1035,1135041812513849533),(1036,9076843046387410788569),(1037,1094478076094898330),(1038,9187586567820447015093),(1039,125356406571176),(1040,11252964273515818975266),(1041,9187564044322335940742),(1042,12987016787981905403921),(1043,34156139337730741036646417),(1045,995415378108162204),(1046,1085481872090628264),(1047,1080977166776803345),(1048,2015439),(1049,14966702158),(1050,1080994218402029740),(1051,8965964399367460831366),(1052,139101174423733),(1054,824254950485901447),(1055,783712107270774817),(1057,36574175471427282584936465),(1058,279803768687284843354467311642),(1059,9187505475537685807239),(1060,12986944725439192760337),(1061,73146948904731627220058258),(1062,14020660462505091891230),(1063,71032730812578761746538634),(1065,1108012517094187143),(1066,130303873360038),(1067,6899893027717365506078),(1068,12987016787981905813536),(1069,8633913992245572624550),(1070,139101174456504),(1071,995415378645098652),(1073,129205301256267),(1074,12765628834750780792858),(1075,9187586561224450842790),(1076,1932097572630626336),(1078,101167352135846),(1079,1121502422638190765),(1080,9187586540330844307622),(1081,106115490046133),(1083,1121523865061171383),(1085,68915893008023661850230952),(1086,83571004612638),(1087,106115154387104),(1088,134704335896755),(1089,66526426415129),(1091,139101174431917),(1092,8412584594056745967788),(1095,9076667380160534061206),(1096,609135415221392596515834626198),(1097,869296445190422700),(1098,1974501),(1101,40878649503091509957671538484676026511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11611c82370e65 0x22540c7812b004e 0x4ac0ee40278026 0x22241348219008a) (w 0xc444a802702b2 0x133c44840278026 0x4c0958031112a 0x12641ba85b280c7)) (q (w 0xf0c2b0872b09ea 0xc04011867f0742 0x1a3c2f7806101fe 0x221c184824d105a) (w 0x89c03181210ece 0x21c069802304d2 0x4c0958027028a 0x1b61dc82a280c7))) (q (q (w 0x1b423d806101fd 0xf2c36a868a80db 0x18dc2ac83a7085a 0x19ec036867d0572) (w 0x3ac34285ef00e6 0xf5401186870d1e 0x41c251851e80db 0xa420580d10dc6)) (q (w 0x19ec02c807f060e 0x171402486810c4e 0x1a2a039c36b0046 0x1a3c24c849b0922) (w 0x2bc1e5868a810b 0x15bc20183bb07e2 0xe5c2cf847b0cfa 0x14fc26c8301072a)))) (q (q (q (w 0x15431480850dc6 0x3ec33f836b00e6 0x114c34383d500da 0x1c1c346868f0886) (w 0x176c0b987670b7a 0x22240fb81d903a6 0x1a1403181e701d6 0x4a40958135026e)) (q (w 0x21c06988950046 0x9c0098031028a 0x226c0c1870680c7 0x225444481f301ee) (w 0x1ce26781e280db 0x8c02b862900da 0x1b601b8193031e 0xc4009806300e5))) (q (q (w 0x171403f867e80e7 0x11dc23c840300c2 0x3ac44485db0306 0x1b433d807303ce) (w 0x34c44a80230d1a 0x4c0188145010e 0x18c0c9818f004e 0x9c26180ce804f)) (q (w 0x9e018801300c6 0x21dc2748341102d 0x202c018c41f0a9e 0x1dac3af81af0aba) (w 0x1ce443784c303ee 0x1422030c0270ea2 0x130c43b806386a2 0x7840ef801d1046))))) (q (q (q (q (w 0x1ce426181f700c2 0x1bc1104061804e 0x1d44117876880db 0x882039c73903da) (w 0x4843b4807f8b3a 0x47409f8073046e 0x7b40f081df003a 0x9c3a8875f0e72)) (q (w 0x1ce0138739099e 0xdac24d87a10a7d 0x191c324865902c2 0x12d432a85d70cae) (w 0x1cc03080270ea2 0x214227873e810b 0x1c6a043c07300c2 0x1e64003409f889e))) (q (q (w 0x1d6c04f833b07c6 0x8840af80c1015a 0x21c0d784c9043e 0x1ce411d80f9100a) (w 0x9c3a8807300c2 0x7cc0f040af81a6 0x5a405c806f001a 0xc5c05540cf82be)) (q (w 0x11dc23d808d01fe 0x7840ef8645029e 0xf4c067821f04ce 0x6bc264833b07c6) (w 0x1d4403980610e72 0x1c8a055c0af004e 0x1cbc0f140cf811a 0x1d6c0988739099e)))) (q (q (q (w 0xdac3fd40d18e72 0x23424d85d701ef 0x195c2f586490cb2 0x1ce40f181df00ba) (w 0x192405386ec822f 0x213209fc6470bd6 0x4fc305860d0e16 0x110c1808441055e)) (q (w 0x4cc23b847b0f0e 0x17cc39c8117029e 0xb1209fc739099e 0x1ce40b4813f0156) (w 0x89c05780d300c2 0x1d443a1863904d2 0x4fe0138073112a 0x6b4391808f0e71))) (q (q (w 0x1d0c31c813f01a2 0x1cc01387390ea2 0x2ac40340d1912a 0x99c0f980850c72) (w 0x1cc39c80d101d6 0x34c44a80270ea2 0x11e4256885e810b 0x140404f80eb010e)) (q (w 0x21442e8557089e 0x34c0138751015e 0x1dd40f98638810b 0x1d4444a808504de) (w 0x21603980270e72 0x1d4413787751125 0x1ce2043c0270e72 0x21a204fc0271126)))))) (q (q (q (q (q (w 0x136c32c85a9072e 0x11ec23c840308ba 0x126c02e821e8157 0x11dc0c1845d0cb2) (w 0x158c2f184db0806 0x2ac18083c50dc6 0x79c069864906d6 0x175c323865704ce)) (q (w 0x184013875101d6 0x1b5202ec09f010e 0x1d0c3f4409f835e 0x1cc013875100ba) (w 0x1ce08d807c80bb 0x5ec03984cf022d 0x7cc134885d044e 0x1ce43a8808500ba))) (q (q (w 0x21c0698061004e 0x1ce426782cc80bb 0x1512013c02700ba 0x87a02ec45d0b4a) (w 0x126429f40618306 0xe8429f4073872a 0xc84279407d86d6 0x2222042c4450796)) (q (w 0x9b2043c2670f76 0x2222043c087008a 0x126c36840ab87c6 0x150a057c6cf0d9a) (w 0x342a6871d0936 0x2be05780070016 0x44a068c1650875 0xf8c003800b001a)))) (q (q (q (w 0x133409b8376822f 0x50e0d3855c827f 0x19b20a2c00d0219 0x14cc11a41538966) (w 0x97c2f641618a46 0xcf4134417b8bd2 0x16fc07981818c36 0x3ec013866f0ba6)) (q (w 0x39432e85f501f2 0x20c433040f38f8a 0x164428c805f0096 0xc34413846f0a4a) (w 0x3cc12f85c30bb2 0x5ec07d80f90bea 0x5e4225823302fa 0x1f1407280d302e6))) (q (q (w 0x89c32e80270cde 0x8d40dd81b68097 0x14dc11080790652 0x9dc1dc80b3071a) (w 0xe541cb839f0cc6 0x1bdc1e1836906ca 0x89c07280d30046 0x17e18686670cbe)) (q (w 0x1fbc14a849f0081 0xe54050852b0906 0xe4c1c786710636 0x11ac157819d0ea6) (w 0x19b422284310f46 0x8840aa81650346 0x34c1dc80b30446 0x19a4333862301ca))))) (q (q (q (q (w 0x6fc0b04041861a 0x11143d184f1033a 0x154436d40a18046 0x19b40b2880500ea) (w 0x10433183970142 0x199c31182270e72 0x157c3bb876f061a 0x158439585650a22)) (q (w 0x170c07c85d900be 0x5ec07285f501f6 0x984013866f0096 0x185202fc7c50cba) (w 0x1cac05080f384ba 0xf0c2b285610a22 0x89c06982610e72 0xc3430785fb0096))) (q (q (w 0x3ec02f825f0b7e 0x1f14072817b0bea 0x28632e80270cde 0x4b416480950325) (w 0x2043b8810f04fa 0xcc06681c700d6 0x1ae1dc838e8067 0x58c0b281590066)) (q (w 0x182c05982230442 0x97c0508395072e 0x3ec07c85f500be 0x39439c865d02f6) (w 0x198a019c2270f8a 0xbfa02fc60b04be 0x17d2050c0570f1a 0x58601980cd8742)))) (q (q (q (w 0x5ce338849b0ce5 0x97c0bcc77d0c31 0x9a20b9c4ef02e6 0xf405c417d840e) (w 0x182201ec0750446 0x203a0cec66104be 0x1ce43e2879b02b2 0x28628380a0836f)) (q (w 0x6fe309825f0cd5 0x8820e3c40509ad 0x9a20ecc0b50b42 0x89c0eec0ff01d6) (w 0x1f1407280330176 0x20840d041e98cba 0xe142378147828e 0x97433641a1860a))) (q (q (w 0x7a402d81a1088a 0x1ce412f86230cce 0x8c4025822704c2 0x21642b285110066) (w 0x5843e280e501a6 0x17d432e80270cde 0x68422280f2842f 0x12c11382610e72)) (q (w 0x159428880330462 0x1f1407280d310b2 0x1974013866f02c2 0x85c30785fb0bea) (w 0x3cc02d81dc81e7 0x89c32e87c501ca 0x282079c0330176 0x88424884950712))))))) (q (q (q (q (q (q (w 0x4b43cd81ab0b1a 0x6440c9810902b2 0x1d8c19680950db6 0x28639c87c504ba) (w 0xcf407f81590615 0x39432e826901d6 0x5ca07fc7390f8a 0x67407f84990142)) (q (w 0x89c01980bb01e6 0x20c3bd85d28143 0x16e42da87130bc6 0x3fc30d80a109e2) (w 0x9c33787c501ca 0xcc05d82270cba 0x3cc0ce85f502c2 0x51c23540a18c02))) (q (q (w 0xef417d40ff88de 0xabc07f83010213 0x5540b2866d0862 0x7a402d80530322) (w 0x157c2b2876f0a22 0xcc118804b04c2 0x28412f86670c46 0x1ce432e80270cde)) (q (w 0x12e079819d0f8a 0x5f436d828d0281 0x17641b5867300a2 0x170c02980fd0326) (w 0xf0c1b18301061a 0x97c3b1804b0782 0x1f1407280d30142 0x89c32e80270cde)))) (q (q (q (w 0x3cc0ce85f502c2 0xb0401e404b8e72 0x11140a981650e8e 0x3cc0ce804b0886) (w 0x1f1411380330176 0x1974013866f0e72 0x1ce43f687c48067 0xa6420284a48097)) (q (w 0x13d40e0833504e2 0x16bc05e83f507e2 0x156438b851b0ae6 0x1e0c05283830ab6) (w 0x6fc3c386db08fa 0x14c4096839b0252 0x8ec3cd817b031e 0x17c0258239046e))) (q (q (w 0x39406982c30582 0x1d1c15784490066 0x110c0b2843b0792 0x19bc22281530f8a) (w 0x12e39c865d004e 0x2d42fa884500bd 0x1e1c36d8783014a 0x63c1528531025a)) (q (w 0x8dc11d879b02f6 0x19bc07280d30472 0x59421d865d004e 0x1ce43e28747055e) (w 0x59402587ed033a 0x1ce4221844502a6 0x1974013866f0f8a 0x19bc18285f48097))))) (q (q (q (q (w 0x2162028c65d004e 0x17d41d084f70e12 0x34c3f6823b02f6 0x12c019866f01ca) (w 0x1f1432e80270e72 0x101c1d4405b833a 0x9cc15e833307ba 0xe041f882d10056)) (q (w 0x15bc05f80bd0706 0x16ec2d7851b0e2e 0x2d402f839b09ee 0x6fc3c38783014a) (w 0x5ec36d83c90a62 0x15c09480990f36 0x63c11c82370476 0xba43b187ed0322))) (q (q (w 0x1ce4277842b00b6 0x19bc3e280e501a6 0x12c019865d004e 0x1dc263849680b7) (w 0x15c36d86f90f06 0x63c28987630322 0x197411c823700b6 0x19c2050c7390f8a)) (q (w 0x54c3ae83cb04be 0x3ce29685488177 0xfc408383dd080e 0x9cc199842f02ee) (w 0xe0c1c082d10056 0x15bc3b780bf017a 0x16ec2d7851b0e2e 0x2d402f839b0f3e)))) (q (q (q (w 0x3940698023014a 0x1974013866f0f8a 0x41a015c04b0066 0xe040bb833301e6) (w 0x9cc01180bf017a 0x121430c402f805e 0xad401780a706fa 0x2f61dd8392805f)) (q (w 0xfc41ee8407005d 0x146c38b856f0eee 0xe6c3cf85bb0b5e 0x34c15780bd00be) (w 0x9c33787c501ca 0x10bc3e480330cba 0x3343cf85af0ede 0xac11281a300f2))) (q (q (w 0x9c33780a10176 0x16c0a9804b0066 0x15c36d818f0252 0x8ec0bd87630322) (w 0x8dc3cd8531037e 0x1ce43e2865d0472 0x64402b86db00ea 0xae39c87c50ec6)) (q (w 0x29405981ff00bd 0x1f1411d82230bea 0xcc32e80270cde 0xac0ce805b02a6) (w 0xe841148858805f 0x674017817b0bea 0x34c02d81530056 0x9c33787c501ca)))))) (q (q (q (q (q (w 0x422015c0330cba 0xc342e1802f80a6 0xf0c157819d0602 0x1dbc389843110b2) (w 0x34c3cf85af0b72 0x1974013866f01ca 0x54c0aa804b0066 0x1ce43e2802b02ca)) (q (w 0x10c4157806a80b7 0x1e6a035c5af0ede 0x19cc3df84eb0386 0x1e61b1852506d6) (w 0x1dbc3bb85110081 0x209c2af85650332 0x13cc24c8079078a 0x1764110830d00d6))) (q (q (w 0x3ec07c80b30b86 0xe5c0bd805f0476 0x34c02d83950742 0x1974013866f01ca) (w 0x5640aa804b0066 0x1f14015816502a6 0xe3a020c5f50e72 0xe5c02f83b90166)) (q (w 0xe54066817b0bea 0x39404185f480b7 0x1974013866f0f8a 0x672035c04104be) (w 0xf0c42c8301005e 0x39406987390bea 0x1974013866f0f8a 0x17d418683c2805f)))) (q (q (q (w 0x10c4157802f0b7e 0x34c3cf85af0ede 0x1974013866f01ca 0x54c0aa804b0066) (w 0x1ce43e2802b02ca 0x602017c04104be 0x16fc2fa83b706d6 0x394069823b01f6)) (q (w 0x56432e80270cde 0x97c3e287390056 0x33401740798082 0x16a017c07902f6) (w 0x1cac218879f055e 0xbc2af85610ede 0xcc32e80270cde 0x5940a981550096))) (q (q (w 0xbe39c87c50056 0x5ec2b083a103d5 0x174c07c806b0bea 0x54c020825f005e) (w 0x19bc019802b02ca 0x197439c80e5004e 0x69c42b402b8f8a 0x1324249402f83c2)) (q (w 0x132426181788067 0x12e07580ce8083 0x89411182430285 0x202400e81e080b7) (w 0x50c0f0406b835e 0x14e203cc01d0262 0x25c3aa80170072 0x10ec15786350f0e))))) (q (q (q (q (w 0x180c0b287150e8e 0x7c40ef40398046 0x20e30887710286 0x6f2050c159031d) (w 0x135426b847f0662 0x178c3b985850b5e 0x1014217857b0ede 0x183c2fd86070eba)) (q (w 0x2ce30c8615088a 0x77c038828f0a71 0x2cc30d40bb83c6 0x10630e84c30082) (w 0x19743db828f0371 0x8c301875702c6 0x18fc40a85388167 0x1c3a05ec0230c06))) (q (q (w 0x794147853900de 0x58c30887710286 0x8c301865d02b2 0x205432e40bf8eae) (w 0x11a2066c0230c06 0x183430583070002 0x17ec18d83610772 0x14043be40018c1e)) (q (w 0x10bc26c84430932 0x16643bb83a70b3e 0x840788001090a 0x6c02786090b7e) (w 0x68c10c8049012a 0xa3c09a85970326 0x55430285390022 0x180c0b2861502c6)))) (q (q (q (w 0x174c0f387570046 0x1974267861b01d6 0x182c1dc81d88003 0x8c30182af0572) (w 0x101416a86168023 0x180c26c84db0efa 0x186c07581e70046 0xef417f4021839a)) (q (w 0xa1415780110c12 0x15bc3b783f50866 0x1dc40e580210b3e 0x334094812b0316) (w 0x5640aa8001035a 0x8c30181650c2a 0x4632e84cf0eae 0x133c00887030c25))) (q (q (w 0x59423e83cd0cba 0x463ab80230c06 0x4a409b856f0535 0x54426d80bf0b3e) (w 0x79c3ab865d0806 0x73424840218c36 0x4ac09b877107aa 0x59432e81af0166)) (q (w 0x8c301875702b2 0x133c01080108167 0x564095877103e2 0x197409b86130eba) (w 0x1d5c011860302ca 0x7c430d888308fa 0x180c0ac812b0ee2 0x3ac2e987570046)))))))) (q (q (q (q (q (q (q (w 0x220c00040118cba 0x3ac2e9861b019a 0x64c05e86130eba 0x58c00884cf079a) (w 0x8c30181650cba 0x20a000c47d0eae 0x133c008800103f6 0x180c3ab81590cba)) (q (w 0x48426240018046 0x140c26384b68023 0x4c230827d05c6 0xac30e865d0e72) (w 0x140426385a48043 0x1ff408d880b0042 0x99c30e825d0022 0x1ce4072802b0026))) (q (q (w 0x133c01186030cba 0x18341b583368043 0x99424c8503072a 0xa5c3ae826d01a6) (w 0xf341bb8613080a 0x8407585d303ce 0x7dc30d80270c2e 0x74c0d186f30c32)) (q (w 0x7b43b88239043e 0x17fa041c0230c06 0x12041e4843b0e2a 0x21f426c859f0eee) (w 0x68c04185150efa 0x186c07581e7043e 0x8e4379861903ee 0x8c30181ed0ee2)))) (q (q (q (w 0x20c0ac85fe8107 0x8c30181ed0ee2 0x2f61cd82748107 0x2f429c80b50c15) (w 0x8c30180a5006a 0x90c2f48227044a 0x89205ec0230c06 0x16fc0cf860b016a)) (q (w 0x2f4304809500a6 0x17a43ab81590c0a 0x25601186030486 0x10ec15786350f0d) (w 0x63c09b81870d8a 0x2f6011860302b2 0x14e4149807706b9 0x894284803505ea))) (q (q (w 0x20b427280230c06 0x25430b84770fe2 0x74c0eb80bd0c2a 0x1e4c0c78019026e) (w 0x1dc410a8159030e 0x79c01186030396 0x20c3ab802101d6 0x180c09087fc812b)) (q (w 0x25404187570046 0x1bc2cb8538817b 0x430c40bf83ca 0x841ea809f0003) (w 0x8c301816509de 0x4dc05f40cd8eae 0x87c1108163019a 0x1d5c01080230c06))))) (q (q (q (q (w 0x2f40a1877103e2 0x8c3018611012a 0x2cc00040958106 0x20c010821f0003) (w 0x1ff2059c0230c06 0x8c3018757034e 0x72c1228770817b 0x2fc04180bc817f)) (q (w 0x8c30180950c3a 0x25430e80bf0166 0x63a041c0230c06 0x1d5c0a580210002) (w 0x1402000c08303e6 0x84413c81cd06da 0x1ce2041c1510852 0xbbc2fa4095831e))) (q (q (w 0x1362059c0d3072a 0x10c42bd85e310fa 0xbdc0ce805f0572 0x118417082db0ea6) (w 0x1b6c059871b0886 0x3ac2e981e71096 0xc0c24c86150042 0x394133802b0c3a)) (q (w 0x432e87390026 0x12da059c0230c06 0x2f6181873f106a 0x8741e781b30165) (w 0xc0c0b181550c36 0x1874075821302ca 0x4c07282670056 0x180c000865d0e72)))) (q (q (q (w 0xa441ff40b38046 0xc3437140bf87aa 0x3ec2df85f506d6 0x19bc07585d303ce) (w 0x34c32e87390026 0x8c301800101ca 0x2e405f83d0819b 0x1b0c0ce40f18db6)) (q (w 0x21f41e483bd0bea 0x1dc02f84970a12 0x2cc11080f1016a 0x18540b1815501a6) (w 0x1264066817b0106 0x8404a81650606 0xac30e80eb0426 0x1ce400980e504ce))) (q (q (w 0x186c01186030cba 0x73405e40218002 0x2540b283030042 0x1ce400980eb0426) (w 0x8c30180e504ce 0x4015861d0cba 0x20e10087fc8043 0x99c39c8021040e)) (q (w 0x180c000865d01ca 0x20c39c40218046 0x432e80e504ce 0x840a580230c06) (w 0x84c1b382108107 0x1874010814b0106 0x394015801304ce 0x3ac000865d0e72)))))) (q (q (q (q (q (w 0x1872000c0230c06 0x180c32e802b10ba 0x1d5a009c0010046 0x8c301885d0e7a) (w 0x180c03a82230002 0x5c0f140218046 0xa9c27640838032 0x4ac0c740958552)) (q (w 0x9143b885570167 0x8c30180210482 0x69c26e40218026 0x8c301880903be) (w 0x8400984c30002 0x6bc0d384b8819b 0x89401a879281e3 0x108c3b886f301e7))) (q (q (w 0x4c010834101e2 0x13a43ea80230c06 0x17fc09585390986 0x180c0008013019a) (w 0x1e40ef40cd8046 0xd0421180f10242 0x1844066806b09d2 0x130c00080230c06)) (q (w 0x1d5a03cc0210026 0x4d409d82ab004e 0x404187810986 0x1e426f80130986) (w 0x3fe0c785fe819b 0x1c4c30680df1091 0x1d7430483f10aea 0x50c2df80390ec6)))) (q (q (q (w 0x18440f0802f035e 0x130c00080230c06 0x9c30283630026 0xbc2618062805f) (w 0x412981370c26 0x4a40a785ff09be 0x1e420180cd0a72 0x1de2017c0ff0026)) (q (w 0x76c0c740638046 0x4c39e806300f3 0x8c3ea860280c7 0x401784c309d6) (w 0xd641f840cd8026 0x68c0d786190eba 0x18c01c812903c2 0x180c0668771031e))) (q (q (w 0x13ac24c84030046 0x55c20986130986 0x18e0098001005e 0x130c00080831079) (w 0x3cc10f40cd8026 0x109409b803681bf 0x180c06f80f104f6 0x33429c80210046)) (q (w 0x130c276801300c6 0x13ac0098001005e 0x4c000802f0986 0x130c00084ea8043) (w 0x843b887d50026 0x8601780230c06 0x17fc01080b30025 0xbe03782248043))))) (q (q (q (q (w 0x130c01081ad03c2 0x4c00080230c06 0x89403787228043 0x180c00981ad0002) (w 0x89439e80638046 0x3362ff80230c06 0x184412280b30285 0x8c30180cd0026)) (q (w 0x1014383861681e3 0x12042cc857307e2 0x184c01c81870eba 0x4a409581370286) (w 0x1844078877d031e 0x18c010861b0002 0x3340d786190346 0x17fc01186030026))) (q (q (w 0x126c20280848043 0x8c3f686028073 0x9a2031c7570042 0x8630280210002) (w 0x86010826100c5 0x78400e806f0a71 0x180c01d821d03be 0x8400980010046)) (q (w 0x4c0d6822080c7 0x21603180230c06 0x14e409a80830325 0x58c0098001010a) (w 0x8401186030eae 0x185c05e80408107 0x180c0b2815902aa 0x184c26180210046)))) (q (q (q (w 0x20a020c013099a 0x4a041c013099e 0x20c10c87570b2e 0x21601186030042) (w 0x1c8a066c2f303f9 0x4dc0ef40f1811e 0x214078853881e7 0x4c00080830432)) (q (w 0x180c010875702c6 0x133c03140838046 0x4c01186030442 0x1dc409585fe80c7) (w 0x180c031817f046e 0x20c01080130046 0x18e009800110da 0x50c0ac880702e1))) (q (q (w 0x87404180010c22 0x180c00980630042 0x10405d40858046 0x6bc04180270002) (w 0x4c40108219034e 0x18c0d68539010a 0x17fc01186030026 0x78c09981428003)) (q (w 0x17fa020c4cd03c2 0x180c010800102c6 0x1c243c240018046 0x131c41840218782) (w 0x20e2c9848080c7 0x2162d8877f022d 0x2ee0f881fb022d 0x175207fc2bb0fb9))))))) (q (q (q (q (q (q (w 0x1c2f0800b001a 0x1c00741098bc2 0x4b6364800d0016 0x141c0fc812b03c5) (w 0x5860ac8074828f 0x5c60068007021d 0x7cc0b9c1170675 0x187c40f417783ee)) (q (w 0x9a4125824f09a2 0x13ec23b41798982 0x6060bc841f04d2 0x107c0c084c109d1) (w 0x63c2b8417982f2 0x34003810d021e 0x8041f3845d0016 0x14020c0c179040e))) (q (q (w 0x2254399418b847a 0x81c10087e90333 0x13842a2419f82f2 0x67c127817908ee) (w 0x1c31841798302 0x60635e800b001a 0x150a0cfc24b04d5 0x6ac3fa41a1801a)) (q (w 0x3ce28380f28373 0x73c236806d0219 0x7340ef81e1003a 0x20dec1c90a0e) (w 0xf9427341c184b2 0x74c0c741c387d2 0x6bc01941d9843e 0x77609087a68067)))) (q (q (q (w 0x14320f4c13710a9 0xefa0f5c49b0946 0x58c06f41ff89a6 0x85e20987ce81bf) (w 0x69210dc12f10cd 0x216c29841a58a46 0x8be25385028453 0xe1a118c4c30fa5)) (q (w 0xdc1584235862a 0x25e09b809703be 0x72615581c90dd5 0x9560e681cb0a01) (w 0x4d412cc0370f29 0x9860b1880284b7 0x792132c5070de1 0x34003800b021a))) (q (q (w 0x10fa133c5070286 0x61c380427188b2 0x57e0af827084e7 0x173a02bc0570329) (w 0x9c641785c9060a 0xac009825f0ce9 0x9d620d83fe8027 0x9de06280c10441)) (q (w 0x5aa13ec1590321 0x2c0b8416b8a0e 0x3400580b882e3 0x1d14122800a850f) (w 0x7e40f782668513 0x186122806083f3 0x6f612081bd0a01 0x7e628381f903c1))))) (q (q (q (q (w 0x68203fc07f043d 0x4340ef41a18d9a 0xa56003800b051b 0x9fc14083b30e49) (w 0xa663da8858852f 0x89214dc3470c41 0x892151c55d02e2 0x13b2153c171050e)) (q (w 0x57411142a98826 0xaae0a187de82bb 0x572153c55d054d 0x157414a415d8486) (w 0x44414642958a0e 0x7e60d781f8851b 0x6a60f781a9019d 0x87c3a2816b021d))) (q (q (w 0x5440a583fc83df 0xd2c0fc42b18a0e 0x1a9c22286a883f3 0x1c006854a856b) (w 0x3642f842b78016 0xaf61cc87d08577 0x172160c0b10c55 0xd2404e405d849e)) (q (w 0x15740b9409d86aa 0xa9e1dc82a682e7 0xa520b9c50702e5 0x9c01f4295801a) (w 0x1d44075885d0587 0x3742ee42c98eae 0x3d42e942cb81c6 0x206422642cd81c6)))) (q (q (q (w 0x1c31742d18a0e 0x1742006c00d0016 0x17a216ac0dd01b2 0xb5616a85d301d2) (w 0x3215bc6cb056d 0xdac346400d8d5e 0xb6e1de867a85af 0x177a16bc2d70bb5)) (q (w 0xee42f942dd8772 0x32c1a2808085c3 0x187c2ae40818192 0x176090805c8193) (w 0x9a2065c2390695 0xb7c1d84121849a 0xb9e07d858a849b 0x5de26481ed02ed))) (q (q (w 0xbbe04780910225 0xaaa179c24910e5 0xaae0fb876b10de 0xc217ac3e507f5) (w 0x1c37e403183e6 0x1c0a242f78aba 0xd3424740078016 0x17120a2c4a70e82)) (q (w 0x1a3434286891086 0xbde0f982f685f3 0x7f608d841703f9 0x1ad217dc1690519) (w 0xbe42ed42fd8f3e 0xbfe261887085f3 0x420aec0b102b9 0x106c16840118396)))))) (q (q (q (q (q (w 0x1760bc805c85a3 0x2fa036c07100d9 0x69c07f40bf87ae 0xc60bc803081ff) (w 0x1f2180c8950ec9 0x42c0f5407d81d2 0x42e1ef81a481d3 0x7220a2c4bd0289)) (q (w 0x132403541a58ed6 0x72626487dc80d7 0x20720f5c4cd0e05 0x132407f4309897a) (w 0x25e266809681ff 0x27a018c4c30061 0xf84074409f8992 0xb4e13d82d281d3))) (q (q (w 0x21720cfc1ed033d 0xbde11e873505ee 0x1fea088c1ad0221 0xa743a8430b8936) (w 0x3360668300853b 0x662021c29d0085 0x10e43f80430f62 0x20e24d83cb0105)) (q (w 0x4fc0ccc1f3012d 0xc060f68520853b 0x1942186c5fd0a4d 0x7cc399430f880a) (w 0xc4e443855c8623 0x1a1a18ac1ad01e1 0x6c40784317854a 0xb2c166860481e3)))) (q (q (q (w 0xf5407f833a8597 0x3fe0d784c9058a 0x6bc26487ad0f6d 0x8c0e08676858b) (w 0x44c04f828c859b 0x63440443218992 0x2dc01a82870256 0x1bcc1128241048a)) (q (w 0x177201ac1af02c6 0xb02025c36b0096 0x181406c85f1015a 0x8840d6810e816f) (w 0xaec30240d98446 0xa1e2678814831b 0x59415dc1ad0449 0x3bc07185e88583))) (q (q (w 0x38c29c40ef831a 0x2de07780b7015a 0x1c1a04dc1030135 0x45406c418d88a6) (w 0x3fe07f832081b3 0x2de07780b1016d 0x1aa077c5fd0761 0xcac24b4115813e)) (q (w 0x11d20d8c4c90362 0x1f0a192c3e507ce 0xf422042f585ea 0x149c3d483a4807b) (w 0xb8c21c43278bfa 0x1f1c32a432985b2 0x9ae423826a865b 0x1d4217ec2fd0d65))))) (q (q (q (q (w 0xb4c12643318326 0x182c071869285a7 0xcce38b886481c7 0x17c42ee80d50c09) (w 0x36e06d85d081ab 0x3d634d80f50bc9 0xec219ac3e30e9d 0x160a13dc27904f6)) (q (w 0x17f41d8833785be 0x3ba19ec3d50677 0x3be3f983d305c6 0x932186c3c90619) (w 0x9a2126c7cb0952 0xec406285fd0156 0x1d440c683370086 0x1c41b84043876a))) (q (q (w 0xa141ce4005800a 0x1444175842d0dce 0x16bc2db85530ede 0xae43cf8445060a) (w 0x70e0e187aa80e3 0x45a06bc0d701b5 0x3e4231858b097e 0x3e615c87c881b7)) (q (w 0x63a07ac0f50d81 0x45c0f284890dfe 0x2340a38137027e 0xa1626382c90352) (w 0xf943b0835307f5 0x1fc2175c4c707c6 0xc8c1d94341889e 0xd163f983d305c6)))) (q (q (q (w 0x6d21a3c2791055 0xc4c0f04005800a 0x2340fa81a9028e 0xd043a54147898e) (w 0xa720d4c3af066a 0x6bc3ec41b587a6 0x39c2f4429d8392 0x35606a80d70ba6)) (q (w 0x9ec19f87cb06f1 0x6ac0ac855c81af 0x31413b822301cf 0xc1c2c743138182) (w 0x171433f82b90683 0xc4c33d86870c06 0xb4c192847b082e 0x20da192c0d3072a))) (q (q (w 0xcdc1b9435984c2 0x88c073822086bf 0x7740b1808481cf 0x23c046809f0642) (w 0x4dc2cb81e51012 0x1974042c4c7035e 0xb4c3e582cd013f 0xc8609c840c85a7)) (q (w 0x2c4056810f0e79 0x744380809e8163 0xc8405883590486 0x1d5c1da82cd05a6) (w 0x74637c85ac8163 0x4ee09d80910f6d 0x206c01d80ad021d 0xb7c06b42d38de6))))))))) (q (q (q (q (q (q (q (q (w 0x93419f83750762 0xf54263833a81af 0xc942c540b18162 0x1d7c0fe817305ce) (w 0xcfc24983d50952 0xec419c83430bfa 0x131c2848895066e 0x6ac0b9424d8046)) (q (w 0x206c109417380fe 0x5cc2c587430182 0x7f42b582c905d6 0x93416141738476) (w 0x9b20d5c0b1076a 0x7f40b982138626 0x1abc263833d0476 0x2c401181ab0cfa))) (q (q (w 0x35c19e40b1876a 0x3a2058c4c70162 0x16bc07c84f10fb6 0x156438b8511074e) (w 0xae428b837f045a 0x7fc37340d7888a 0x1dbc38985850b5e 0x3a618284450afe)) (q (w 0x19fc074830d01f1 0x1a2434680d70636 0x19ec343868f0cee 0x35e1f584c7072a) (w 0x9841ac80ad0225 0x1d5c04f80d681f3 0x1eda04fc0230162 0x35e019813306aa)))) (q (q (q (w 0x161442c82630f45 0xc142bf876f0e26 0xb4199858482e7 0x14b40cb81070f46) (w 0x1f2421881270ada 0xc14116822b02e6 0x19fc15c8071088a 0x1a0434786770d12)) (q (w 0xfac313867b0d0e 0x6540ac8116805b 0xd741ff80170836 0x44a0b9c2910272) (w 0x1dfc1ab816300f6 0x1efc27683ff0912 0x90c08b812f0836 0x5cc07c80c3018e))) (q (q (w 0x10ba03dc4c70612 0x31e35586a7056a 0x1b0436b80f510b1 0xe9c2af80c70afa) (w 0x45c2ac87170406 0x2940aa81590702 0x31e1e48221043e 0x31c11f8243022d)) (q (w 0x123424387bf09d6 0x131c1ca807b0636 0x45c0ac818880f7 0x3e409c80bf0836) (w 0x31e0978274817f 0x31c08b8243017d 0xd3c17182e50612 0x1c3403d83730692))))) (q (q (q (q (w 0x11f4263802d07c6 0x43c10f407b872a 0x9841ac86f9015a 0x90c10d82a2817f) (w 0x9fc42980bf0186 0x1ec2fe84ab0762 0x131c23e8395005a 0xed404f80b10046)) (q (w 0x2ec09981de805b 0x4ec169407b835e 0x2e0ae800a813f 0x191a016c02d0ead) (w 0x21633e8257010a 0x100c1c280e30531 0x2fc148813907fe 0xf2418f40c7898e))) (q (q (w 0x4bc10d876f031e 0x90c17e800d0b5e 0x131c0638227047e 0x191c35a86b3088a) (w 0x1aec33e80850d5a 0x8c1ca802d0d4a 0x41a016c0b1076a 0xcac29686290052)) (q (w 0x17f429388530ada 0x10c41e4812702ea 0x111403880e90f92 0x1a24346867f0572) (w 0xe5433d86870d1e 0xa61f584c708fa 0x4e41ff85690851 0xa411d80bf0522)))) (q (q (q (w 0x2c413d803f098e 0xa61da802d0046 0xf2421781550fd9 0x8ec26380bf10a6) (w 0x111435680e90c8e 0x19f435986b50d72 0xe5401486a50d76 0xb405883b50046)) (q (w 0x21607083408053 0x89c30187f70b8a 0x19fc15c84c700e2 0x19ec343868f0d12) (w 0x3042c5826a80e3 0x5f405f82eb01ce 0xfc063c23b0ad6 0x191a038c39500e2))) (q (q (w 0xa4038867d018e 0x2c41da8023005a 0x1444373867e8053 0xae4202837f0ab2) (w 0x1a3c344868d0d0a 0xb61ca867b0d0e 0x1c61ea81150cb9 0x30c06280ff01c9)) (q (w 0xb41958071017e 0xed405885270636 0xa41ea85fd0046 0xa743d94071898e) (w 0x149c18d802d00e2 0xa41ea84c70bfa 0x12c2038c0230162 0x45400940c7840a)))))) (q (q (q (q (q (w 0x2fe11d83d5017e 0x1c405f829d0025 0x2c41da8023005a 0x131c2fe85270636) (w 0x17a016c02907aa 0xc1422a84990392 0x1ac422284050d5a 0x19f435986b50d72)) (q (w 0xe5401686a50d76 0xa41ea80b10046 0x5f4062887e805b 0x7dc11881210e9a) (w 0x1c61ea82cd0f8a 0xb4c06187e30449 0x6c43ab81af0b2e 0xed401680710cba))) (q (q (w 0x2fe01483d50046 0xfc11d817d0425 0x1c41d8827f017e 0x17f405883b50046) (w 0xb4263802907aa 0x124c3af80048053 0xce41a1833f0086 0xcdc1d8827b01de)) (q (w 0x1601484c7059a 0xa32015c02b0d1d 0xa940f380f104b6 0x1cdc06e84430fae) (w 0x180c06d82d70bb6 0xc14202802b0e0a 0x3bc33f83270d0a 0x1434482cd04f6)))) (q (q (q (w 0xa41da84c7072a 0x8c346867b0d06 0xb643a340058ea2 0x8ec3f6402b85c6) (w 0xce41a180330cba 0xed40b2802b0762 0x1ce4016c0050052 0x9fc14083b08087)) (q (w 0xce41a1803280e3 0x32c0bb81ee8163 0xcac3ab823b0e0a 0x6bc05887d90066) (w 0x1401680ef0086 0x1601483b5098e 0xec41b983430385 0xcc2016c07104f6))) (q (q (w 0x7541ae82930036 0xd0c275849303a6 0x131c19b83b10672 0x3bc002835f04f6) (w 0x4c03884c70052 0x78c09a828c8087 0x59c05d82ef01e2 0x10e421f875102b6)) (q (w 0x10c01682e305b2 0x131c01480ef000a 0xc5417d402d8026 0x10fc0af80bb00d6) (w 0xec417182d90872 0xa4002802d0162 0x1be2002c013098e 0x16ac0cd4029806e))))) (q (q (q (q (w 0xcac245802d847a 0x1c611e825c8087 0x2fe19183290765 0x30e0dc843704a9) (w 0x31611e827704d9 0x14437682b902a5 0x42fa80a700e2 0x5ec02f8739033a)) (q (w 0x394069865d000a 0xae404240db8f8a 0x59433685c301c3 0x42fa880104be) (w 0x3ec02f8739033a 0x197407280db0182 0x3063e28005072a 0x1bca06dc2450f75))) (q (q (w 0x302071c81b0076 0xbbc2c340e58a52 0x4dc01a87b706ae 0x13f406b4035898e) (w 0x35e0d787450512 0x2e2073c1af0c81 0x35c0e880e7011e 0x4ec1428035037a)) (q (w 0xb8c1a38297098e 0x2e201ac0b10766 0x7241ec881b01c6 0xcdc01a83d50362) (w 0x2c400280e50766 0x77201ac0c1059a 0x165c035816d0592 0x91c16986f301c6)))) (q (q (q (w 0x1416681af006a 0x9141a540358182 0x1edc09882c48173 0x6f40b482a705de) (w 0xb8c16c802b087e 0xa5c05f83450766 0x1406080b90162 0x4c406182148057)) (q (w 0x24403587b703f2 0x91c19a82d30de6 0xb34072802b075e 0x30400284c7006a) (w 0x17bc12887f6806b 0xf042af8717057a 0x51c2ed82d701ba 0x180c04287510b8a))) (q (q (w 0xe5415c85090cfe 0x1ae33d8683098e 0x16f437280ab04b1 0x4a412c40ab889e) (w 0x10143eb83f103ce 0x1a140558689060a 0x19ec05f83450792 0xb5c1e0855f0ade)) (q (w 0x1d440a385db01ba 0x19fc30186830d1a 0x19f403586870a12 0x131c0608035000a) (w 0xbe2055c3950046 0x9440da87f70f42 0x1d440a380ab0352 0x1ac34385090cfe))))))) (q (q (q (q (q (q (w 0x8c26386830cfa 0x1ae0608035000a 0xf541fc837906b9 0x23c0d8881303ea) (w 0xd1c0168043062a 0x2c40d784c70b82 0x1401a80c5047a 0x10e060806b035e)) (q (w 0xb4c0cf809105ed 0x14240158277013e 0x66c02180cb02ca 0xd403581af047a) (w 0xae0608005098e 0x904122807b022d 0x131c09d811301c6 0x129c019832b0a3a))) (q (q (w 0x1d041a681e0806b 0xd41ea80b90176 0x131c28e81af0066 0xa941ea4035894e) (w 0x5bc0cc814505de 0x92c12787510e9a 0x16cc1b982e30bf2 0x1a0c16681f702f2)) (q (w 0x30401584a7006a 0x43a002c023000a 0x133c0f28597011e 0x50c2d881e08057) (w 0x1dfc0f1403584ce 0x50201ac0350256 0x1cca00cc1910032 0xf2021c2070402)))) (q (q (q (w 0x24178403d82ca 0x58402c87928013 0x892035c35b077a 0x6b4267806b00ee) (w 0xc540f8853b07e6 0x8c33b8135021a 0x1ae32e87570256 0xc540f8853b0575)) (q (w 0x8c33b8135021a 0x1ee32e87570256 0xa4c0c2829f00cd 0x541de87ed0202) (w 0x2b403b835d06b6 0xfcc29d806b00f6 0x4ac09b84cf03e2 0x4d4086831501d6))) (q (q (w 0x8c33b865d0eae 0x1a840258694802b 0x4340d68363002a 0x19dc32e8757026a) (w 0x1c3c33b404b8046 0x14ec11240678046 0xc540d6812b00ce 0x19743ab8135021a)) (q (w 0x1f9a033c0230cee 0xf2c34883f5077a 0x1c5c2b7869b0fa2 0xf04157855f02be) (w 0x1a5434f839900ca 0x5427183730066 0x4a4302869703ba 0x12c26781370d32))))) (q (q (q (q (w 0x17c405a8693014a 0xc5407580ad01aa 0x19c03b80230cee 0x1d5c32e8135021a) (w 0xef415c8690802b 0x1a6a032c70500ca 0x1e1c34a8065007a 0xfcc0e681cb0066)) (q (w 0x1a4c2f880d5002a 0x2d4056807701d6 0x12c0338315014a 0x4d40118677021a) (w 0x19743ab812b026e 0x7a43798786802b 0x1d1c01a8441030e 0xabc15c869b02ca))) (q (q (w 0xcbc23b403d8d2e 0x1b7c082869d0102 0x64c0a88049009e 0x8740d382190aba) (w 0xa1c0f281e3021e 0x1a5c01a8163002a 0x19743ab80230cee 0x16a025c2cb0a0e)) (q (w 0x46c0ac82430f4a 0x19dc34b803d0096 0x141c32e87570046 0x43c04780148097) (w 0x4d4011867702c6 0xc2a02dc7570cba 0x1a7c2f886a306d6 0x90405b85dd0d42)))) (q (q (q (w 0x13ac0198227047e 0x8941a88355011a 0xd42d887d5043e 0x4ac1f9814300b6) (w 0x8c33b8697026a 0xce283865d0eae 0xd6019818f0ead 0xdac076804b0be1)) (q (w 0x13c2ee86a10b8e 0x64c04481fb0092 0x2440d3855d03c6 0x58c087802b0d36) (w 0xcc143803502ca 0x1d5c01186770d2e 0xef434885070cba 0x19dc3ab80a10057))) (q (q (w 0x13413e40338046 0xe6404285c7006b 0xf400a815d0be2 0x1d5c30280230cee) (w 0xef434885070cba 0x46200ac0330056 0x5404781db01be 0x19dc0158033026a)) (q (w 0x1a4c32e87570046 0x6b401740158d2a 0x14241dc80148057 0x1e200ac65d099e) (w 0x6b4086402f82c6 0x133c0f181e1026a 0xf62d8880e8067 0x123a00cc019031d)))))) (q (q (q (q (q (w 0x70400a404b897a 0x13e123821e802b 0x141c0e781c50925 0x19611b826880b7) (w 0x1eea033c23b0fed 0x61c12e406b84e6 0x1ee12a873e80ef 0x20610b84230551)) (q (w 0x1c8a042c4cd0e51 0x1b2c0a182b70396 0x8e400a40898256 0x4d406c40898112) (w 0x58415b408f8112 0x27e095826903da 0x27c2a5803b003d 0x4d4044808f002a))) (q (q (w 0xee0b1818f003f 0x72c0f98239056d 0x141c3824089802a 0xec0448032811f) (w 0xee04781e48067 0x69c3cc87bd0e65 0x1b2c01980150076 0x1ef4188401f803e)) (q (w 0x4405e403384b2 0xadc0f980148077 0x2240f680148113 0x22600f81d70142) (w 0x7c015873d0449 0x152a015c01f00f2 0x2441e34079862a 0x2240b184cf03be)))) (q (q (q (w 0x1e200fc02b003e 0x2240b1801f026a 0x13740ab401f8056 0x1e6022887a8057) (w 0x1e408e812b0065 0x192019c5cd0f7a 0x8e40ec406583da 0x203cc74302b2)) (q (w 0x130c015408984be 0x130c01882aa8057 0x24604881108063 0x5204fc163031d) (w 0xc43ab40a182f2 0x69c0d780a10102 0x2440ea84c3013e 0xbc048403183b6))) (q (q (w 0x1d5c018803e805f 0x754017875710ba 0x7ec20f802a805f 0x78c02081a48057) (w 0x130c2ae81fb0056 0xae01781a7035e 0xb0a017c83f0c91 0x1944419403180f2)) (q (w 0x194c327836b080a 0xb2432b86490bae 0x166c1e680d306ee 0x7dc03d85150886) (w 0x8e408d850703a6 0x1d0c0d7805d00f2 0x1e642ae40318062 0xc40d3823d0e6a))))) (q (q (q (q (w 0x195c19680f68083 0x19242eb802f0bd6 0x1040d782c90cb2 0x112017c23b044e) (w 0x86401780b3112a 0x4b42228082805f 0x32409f80990d8e 0x157431d81a1022e)) (q (w 0x7c05981a30a0e 0xbc01f81a7035e 0xc413482270432 0x344364401f8082) (w 0x167c3bb84810796 0xdac363889309b2 0x4241f283e707fa 0x45c0c080a9015e))) (q (q (w 0x7d40f9855d0342 0x141c00f81e703a6 0xc40d381af0346 0x187c015401f8082) (w 0x10400f84d103ee 0xa5200fc5070062 0xb0c015c0650256 0x141c268861f0e86)) (q (w 0xbe0fb801f05fe 0xc63a2806d0eb5 0x5ac015802f047a 0xbfc30f874303c2) (w 0x7c28384d103ee 0x141c01881e0805f 0xb0a018c01f02d6 0x1d0c0158031047a)))) (q (q (q (w 0xae00f850703be 0x33409680390d95 0x1b44094806f0582 0xfa41f181c90342) (w 0x1b1c367811f024a 0x58c00482248063 0x77c1138031021a 0x1d0c0b5850703c2)) (q (w 0x3cc1f483e70316 0x7c01582690c9a 0x19c2fb4009805e 0x1b2c421803300fa) (w 0x224c0f586c7112a 0x7240c580af0da2 0xf9c36786bd0bc2 0xf8c1f4812307ca))) (q (q (w 0x7b40fa81e7005e 0x21a015c00903e6 0x1cc282403183e6 0xb0c32b836b0a02) (w 0x9b406986490bae 0x224c11c821f0306 0x79c0fa802b0062 0x2600f802f0012)) (q (w 0x7e3fc80630009 0x140428288390b4a 0x4ac0f982588057 0x1ccc1dc8296805f) (w 0x93c128824b005e 0xbc399402b8056 0xc61f3824f0496 0x1e641f388390e65)))))))) (q (q (q (q (q (w 0x1a22018c02b0062 0x210c2ed40338046 0xcc01186850b8a 0xce44381e708ba) (w 0x1a2416b830f0cf5 0x14c01180398d0a 0x7d406981910066 0x1c7c22e81e90306)) (q (w 0xac2218031110e 0x8c346402b8012 0xae01580318012 0xce16a80d30869) (w 0x42201fc0dd0ee1 0xc042c5803f086a 0xfe01980d310fe 0x10601780230e99))) (q (q (w 0x7b406781c504d1 0x1d441798040808b 0x16c13440538012 0x2194085405d83da) (w 0xb6c0a482cf0542 0x14fc26a84f10466 0x1a2c24d8021063a 0x29c18d838300ba)) (q (w 0x6ec02985ef0fca 0x1c5c31386790082 0x178c2b0872b0abe 0x1a3c1cb83c10ac6) (w 0xac018803f0046 0x8c30180090ea2 0x11416b40538012 0x1d44020802300a6)))) (q (q (q (w 0x38418b40418012 0x61c3c985c500b2 0x9bc134860301fa 0xb6c0fa8265077a) (w 0x24347839705ae 0xc5c02c40458056 0x3f40c38793057a 0x48413782690bde)) (q (w 0xef416d81f504ca 0x218c34340538c06 0x17bc05382bd0706 0x180c16d812104d2) (w 0x7a4229803880b3 0xabc0ad843f0886 0x29c15e83830d0e 0x6343eb86888073))) (q (q (w 0x56c0c781370d0a 0x171418380e10d0e 0x79c01c85ef05ce 0x180c02985db00b2) (w 0x157c38b82db077a 0x1a3c1cb80450782 0xac018803f0082 0xae01180090ea2)) (q (w 0xca01cc0230cf9 0xe2019c0d30b16 0xe601580090772 0xab42e280470cf5) (w 0x103c4128859012a 0xd8c2dc88770e26 0x1a2424c87fb09ea 0x17bc01383a104a6))))) (q (q (q (q (w 0x89c0c280330d1e 0x221c090809704b2 0x8c01c81f70a9e 0x19fa019c0090a0e) (w 0x2401980398046 0xe600480388067 0xfe0f68507111d 0x1aec35b82dd0041)) (q (w 0x16c2d980310056 0xd541a8808d05c2 0x89c12481cf0772 0x7b401c883904d2) (w 0x7b413780d3007e 0x187c01782948043 0xc628384d103ee 0xc4015802f0019))) (q (q (w 0x8401c80330772 0x340048750801b 0x3600685088043 0x842015c0550c49) (w 0x3ac02180110296 0x1fb411e816504d2 0x4c3de823d004e 0x1d4015402f802a)) (q (w 0x2f2015c057032a 0x9a40218011098e 0x1424017802b02ca 0x1ef411e8669004e) (w 0x196c31e80150026 0x19841de825f0046 0x52000c00104be 0x23c28480010012)))) (q (q (q (w 0x343a840098002 0x54000808f0012 0x2601087048003 0x19bc006c0270029) (w 0x8602880008023 0x12a011c4cb10a5 0x1dc0684027894e 0xbe08180a28057)) (q (w 0xf9c366800509fd 0x243ab403187d2 0x1f143ce80128067 0x7c01cc0150012) (w 0x213c3c5878e807f 0xb1c3c482228083 0x11619180128087 0x114023c0090029))) (q (w 0x12e0d78012808b 0x157410888870029 0x4bc0144051835e 0xbac15f80510053) (w 0x4b8096 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,78),(2,133605495619790),(3,1026919682631073959),(4,1581239),(5,8412557569709195894923),(6,241),(7,1053922586415644778),(8,1491056),(9,2064566),(10,192),(12,1035927981598785704),(15,1990877),(16,1491025),(17,127008761045127),(19,1139547611231699154),(20,73450766779622324530651270),(21,1058470169796796589),(22,76472601740338977031028882),(23,534848132199730245746365169800),(24,1139536614437535858),(25,1499310),(26,842269349196734603),(27,11745411211),(28,1999068),(29,626472622208523650349258973356),(30,8929070911222122463402),(31,1999091),(32,8670987648019868377263),(33,71032730812578761813745834),(34,16309305557),(35,183),(37,5030639290388401132826326971121798),(39,1139513522008703133),(47,14631223386),(48,1139541010403442861),(52,534854176828936409132123234440),(53,9187564043223696793773),(56,1139539911294541999),(63,8633923006042299809964),(66,1040432131183337622),(68,55),(77,534848131166699065170480726152),(78,8228198217561643622548),(99,869297543762387097),(109,139100771705005),(139,124806650757288),(158,74357461319984127709397126),(169,15704965226),(184,1026919682631098536),(190,136902151209129),(219,1089974476131958952),(223,15436529766),(227,13872496542763753201720),(260,9187586561773535764633),(262,1116998273120755879),(263,1116998273120780440),(276,70730683680983610035609766),(279,1139547611231649980),(282,1085492868750647441),(302,129205234262191),(312,1080977169931051089),(327,11745288327),(333,134702188167317),(339,68916999808162835327156380),(344,1040455773703315625),(345,103366643802251),(351,16308920494),(356,1425561),(360,1121523315976691881),(373,133606166798559),(378,74962477695182193261486278),(385,9335151511563211866284),(443,74962477695182193261084838),(490,15705358563),(522,7121285487298574753916),(524,136904701657289),(552,1139547611231781084),(554,37783212016548400826384464),(560,1080994218401956012),(605,1135043461982617780),(645,1139547611231699122),(649,8634098642579275219111),(659,76171477328801312108347602),(672,1117019161626460249),(677,1080944184179867760),(682,2974031),(686,1026919683100868776),(753,3449209),(755,1117024659184681049),(762,1491040),(784,116560246309013),(790,927821796849270862),(791,981864992377716826),(793,9335151511563212128460),(796,1026919682765324456),(863,1697919189174255696),(873,16576823398),(877,100065357152390),(878,69518842983037269615321177),(881,36574286124865180886564896),(884,9076622340864785834134),(892,1094477525801844870),(909,1139540462862344379),(910,1134987379708313724),(912,127005875364010),(924,1491118),(925,846779546028261515),(929,106115422945453),(932,96218609991815),(936,1523886),(939,1573038),(950,16175014089),(959,101716571013289),(968,1094498968359362743),(974,1139544860908855483),(987,1094477526070509718),(990,106115422871725),(991,1121531563521802409),(994,1523894),(1020,1990875),(1070,139101174456504),(1088,134704335896755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x122c14582f506b9 0x7c26386330506 0x137c1ae405185d6 0x13aa029c4c7091e) (w 0x82c02983490916 0x131c1fd813d0f7a 0x24c17582d10aba 0x4a02ac1b3035e)) (q (w 0x12c02a8353004e 0x9404d404b835e 0x2c14d803500ab 0xfec10486f906ae) (w 0xdd420c82c9098e 0x15e17582d10aba 0xd414d8025005d 0x157416487430016))) (q (q (w 0xc141cb8454804b 0x18b438e854b088a 0x1384012800f0c5e 0x9c24c80570806) (w 0xee41de84c7091e 0xac1ba84190366 0xbac168855d00d6 0x152007c04b0592)) (q (w 0x1ef400580350c42 0x157400783550df2 0x114168841906ea 0x3e02582c905d6) (w 0x83404e80db0a4d 0xd43de86210206 0x114263800b006e 0xbac37c855d0592)))) (q (q (q (w 0xb24014800f0096 0x2e0d785f50096 0x2e0058023057d 0x3e12280610a09) (w 0x12ec27081e10025 0x10040a78007001e 0x12441aa835307f6 0x7c263800b092e)) (q (w 0x1f12003c2eb008a 0xd5424884e103c2 0x1c24b835307f6 0xb2410a400b898e) (w 0x1f14004808503c2 0xd4c1fd8401029e 0x131c24b800b06aa 0x220401c400b800e))) (q (q (w 0x8e00f80070016 0x115c1bb81db00a1 0x46c263845d08be 0x5fc3908032804b) (w 0x7c25380250a0a 0x13841ab81e2804b 0x13b2014c3fd0802 0xfea015c34f07ee)) (q (w 0x76c0e9802b00a6 0xa6263848f0052 0x4cc0f183570801 0x12ec012855d0562) (w 0x2c17580450052 0x1f142638023091e 0x11c0094007800e 0xcac0d984968017))))) (q (q (q (q (w 0xdc1644023898e 0x11440c3855c804b 0x1f12014c50b045e 0xd243df402b808e) (w 0x131c25380270052 0x11f40058031003e 0xb2013c3bd0772 0x2c1dc8015018e)) (q (w 0xfc245802b0046 0x2c01680148053 0xb601580230772 0x150436e86bf038d) (w 0x224339402f8dc6 0x179c371402f805e 0x17d4138802f0db2 0x9a40f3800d0886))) (q (q (w 0x5413680d301f6 0xa401682470a0a 0xef40058007003e 0x122c24c80270056) (w 0x1ba43db4029807e 0xd5401f848b0052 0xc62014c02b098e 0x11ec22d8235053e)) (q (w 0x1dfc164402d88ee 0x141438d8219041e 0x11840b48042805f 0xce001829304f2) (w 0x131c24b8193057d 0xb401986f90036 0x11f40188007008a 0xac24b83bd0772)))) (q (q (q (w 0x131c247800b09f6 0x125c14782be806b 0x1b6c263803506ba 0xde01587910046) (w 0xc39d82c90125 0x13ec01a835d006e 0x7c0a58151005e 0x46c01380230016)) (q (w 0x1e44263848f092e 0xaa001c02b0052 0xbe26384970df2 0x644034804d0205) (w 0xacc0a68247047a 0x22c0178163004a 0xa400580450592 0x1d5a012c0030056))) (q (q (w 0xc005885d0326 0x940498017003a 0xac01180290f22 0x1be400d87488007) (w 0x5e282811b0066 0x116c14184210059 0x5200bc505002e 0x7c00b801b847a)) (q (w 0xee423e800b0062 0x1c0158497077a 0xa4263800306ba 0x131c24b82bf008a) (w 0x6c00540038052 0x105413440178056 0x5c27780150236 0x118200dc02b0016)))))) (q (q (q (q (w 0x6c1bc82790eda 0x1141dc83bd0082 0xc08d80270056 0x7c00580170a0a) (w 0xc1a48497057e 0x3c31c4003898e 0x13c1534017857e 0x6200dc55d02e2)) (q (w 0x6c0078159035e 0xc40158003002e 0xef423e80070016 0xe2001c01f0772) (w 0x1e001801f0912 0x7c003800f0015 0x1f12003c003022e 0x1c015400f8012))) (q (q (w 0x10b42aa82ec800f 0x8f4244807e802f 0x144c11440198f3a 0xaa00dc11b07aa) (w 0x1ce200ec01500e2 0x7400a80238012 0x54c15c8016803b 0x124000805f0042)) (q (w 0x6422185130326 0xf2400f83b90e36 0x5400480070236 0x1d4200bc003003a) (w 0xc00e80170036 0x540048013000e 0xfc25780128007 0x19c2001c0470006)))) (q (q (q (w 0x1e00a80090112 0x4e1f586d30a11 0x22400a80090ce5 0x6623e81b6802f) (w 0x1a00dc7f9000d 0x14003401d845e 0x7e23e803c800b 0xea001c003000d)) (q (w 0x5f400c400788fa 0x6fa00cc015047a 0x11c00840258012 0x9e42e800a8023) (w 0xc0c00381cd0031 0x34004801f02b2 0x8c013800b047a 0x8f4011825d001e))) (q (q (w 0x71a003c00f0016 0x21742c481e70bc6 0x110c00b840508d6 0xe438d801d0932) (w 0x6c0098005004a 0x44010823d0006 0x2400082e90016 0x5400487c5000e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h31 h55 h59 h61 h79 h88 h95 h97 h107 h112 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1433,(R Z2646 u119 119),(R Z3964 u79 79)⟩,⟨(R Z509 u66 66),(R u98 Z1742 98),(R (R Z2934 u59 59) u61 61),Z4057⟩,⟨(R (R Z826 u79 79) u112 112),Z2011,(R (R Z3225 u125 125) u128 128),(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1108 82),(R (R Z2299 u47 47) u61 61),Z3813,(R u82 Z1108 82)⟩⟩,⟨⟨Z159,(R (R Z1496 u95 95) u125 125),Z2692,(R Z3982 u23 23)⟩,⟨Z616,(R u98 Z1827 98),Z2977,Z4077⟩,⟨(R u82 Z910 82),Z2083,Z3489,(R u82 Z910 82)⟩,⟨(R Z1203 u23 23),Z2345,Z3859,(R Z1203 u23 23)⟩⟩,⟨⟨Z262,Z1533,(R (R Z2752 u119 119) u125 125),(R Z4019 u23 23)⟩,⟨Z701,Z1892,(R u127 (R u107 Z3050 107) 127),(R Z4136 u112 112)⟩,⟨Z967,(R u98 Z2157 98),Z3619,Z967⟩,⟨(R u18 Z1308 18),(R (R Z2458 u47 47) u64 64),(R Z3900 u23 23),(R u18 Z1308 18)⟩⟩,⟨⟨Z388,Z1606,Z2802,Z4038⟩,⟨Z786,(R u98 Z1943 98),Z3112,Z786⟩,⟨Z1059,(R u107 Z2222 107),Z3759,Z1059⟩,⟨(R Z1390 u95 95),(R u34 (R u18 Z2561 18) 34),Z3933,(R Z1390 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1439,Z2655,(R Z3969 u79 79)⟩,⟨Z546,Z1779,Z2947,Z4061⟩,⟨(R u18 (R u1 Z838 1) 18),Z2027,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1126 u88 88),Z2320,Z3828,(R Z1126 u88 88)⟩⟩,⟨⟨Z194,Z1510,Z2699,Z3986⟩,⟨Z628,(R u98 Z1837 98),Z2994,Z4110⟩,⟨Z917,(R u107 Z2102 107),Z3496,Z917⟩,⟨Z1265,Z2364,Z3863,Z1265⟩⟩,⟨⟨Z300,Z1538,Z2767,(R (R Z4025 u23 23) u112 112)⟩,⟨Z718,(R Z1901 u97 97),(R u127 Z3057 127),Z4144⟩,⟨(R u18 Z985 18),(R u107 Z2197 107),Z3641,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),Z2488,Z3906,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2878,Z4043⟩,⟨Z790,Z1958,(R Z3119 u128 128),Z790⟩,⟨Z1069,Z2241,Z3763,Z1069⟩,⟨Z1404,(R u98 (R u82 Z2587 82) 98),(R Z3940 u79 79),Z1404⟩⟩⟩,⟨⟨⟨Z88,Z1444,Z2671,(R Z3974 u79 79)⟩,⟨(R u107 Z558 107),(R u107 Z1792 107),(R Z2960 u125 125),Z4067⟩,⟨(R u82 (R u65 Z864 65) 82),Z2043,Z3335,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2327 u125 125),Z3832,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1519,(R (R Z2724 u55 55) u61 61),(R Z4000 u112 112)⟩,⟨Z652,Z1854,Z3001,Z4127⟩,⟨Z951,(R u34 Z2119 34),Z3553,Z951⟩,⟨Z1277,(R Z2376 u112 112),Z3874,Z1277⟩⟩,⟨⟨Z333,Z1542,Z2782,(R Z4029 u23 23)⟩,⟨(R Z746 u47 47),(R u34 Z1912 34),Z3071,Z4152⟩,⟨(R u82 Z1011 82),(R u107 Z2203 107),Z3675,(R u82 Z1011 82)⟩,⟨(R u31 Z1342 31),Z2513,Z3918,(R u31 Z1342 31)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2884 u55 55) u64 64),Z4047⟩,⟨Z794,Z1988,(R (R Z3198 u61 61) u64 64),Z794⟩,⟨Z1075,(R u107 Z2253 107),Z3786,Z1075⟩,⟨Z1424,(R (R Z2616 u55 55) u59 59),Z3946,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1478,Z2681,(R Z3978 u79 79)⟩,⟨Z610,(R u34 Z1802 34),Z2965,Z4073⟩,⟨(R u82 Z902 82),(R Z2059 u112 112),Z3399,(R u82 Z902 82)⟩,⟨Z1198,Z2333,Z3839,Z1198⟩⟩,⟨⟨(R u65 Z233 65),Z1528,(R (R Z2747 u119 119) u125 125),Z4014⟩,⟨(R Z666 u79 79),Z1866,Z3016,Z4131⟩,⟨Z962,(R u98 Z2148 98),Z3613,Z962⟩,⟨Z1286,(R u127 (R u107 Z2420 107) 127),Z3878,Z1286⟩⟩,⟨⟨(R Z348 u79 79),(R u63 (R u31 Z1563 31) 63),Z2789,(R Z4033 u23 23)⟩,⟨Z781,(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),Z4163⟩,⟨Z1051,(R u107 Z2217 107),Z3738,Z1051⟩,⟨Z1376,(R Z2539 u97 97),Z3923,Z1376⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1735 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4051⟩,⟨Z815,(R Z2007 u119 119),Z3220,Z815⟩,⟨(R u18 Z1087 18),(R Z2275 u112 112),Z3801,(R u18 Z1087 18)⟩,⟨Z1428,Z2636,Z3960,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1436,Z2647,(R Z3965 u79 79)⟩,⟨(R Z510 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2935 u59 59) u61 61),Z4058⟩,⟨(R (R Z827 u79 79) u112 112),Z2018,(R (R Z3226 u125 125) u128 128),(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),(R (R Z2300 u47 47) u61 61),Z3823,(R u82 Z1109 82)⟩⟩,⟨⟨Z187,(R (R Z1497 u95 95) u125 125),Z2694,Z3983⟩,⟨Z617,(R u98 Z1828 98),Z2978,Z4078⟩,⟨(R u82 Z912 82),(R u107 Z2093 107),Z3491,(R u82 Z912 82)⟩,⟨Z1235,Z2361,Z3860,Z1235⟩⟩,⟨⟨Z287,Z1534,Z2753,(R Z4020 u23 23)⟩,⟨Z707,Z1894,(R u127 Z3051 127),(R Z4137 u112 112)⟩,⟨Z970,(R u98 Z2160 98),Z3620,Z970⟩,⟨(R u82 Z1316 82),(R (R Z2459 u47 47) u64 64),Z3901,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z402 u88 88),Z1620,Z2804,Z4040⟩,⟨Z787,(R u98 Z1948 98),Z3113,Z787⟩,⟨Z1063,Z2223,Z3760,Z1063⟩,⟨(R Z1392 u95 95),(R u98 (R u82 Z2577 82) 98),Z3934,(R Z1392 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1441,Z2656,(R Z3971 u79 79)⟩,⟨(R u107 Z547 107),(R u107 Z1780 107),Z2948,Z4062⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,Z3317,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,(R Z2323 u125 125),Z3829,Z1167⟩⟩,⟨⟨(R u1 Z201 1),Z1513,Z2700,Z3988⟩,⟨Z634,(R u98 Z1839 98),Z2995,Z4113⟩,⟨Z948,(R u107 Z2106 107),Z3517,Z948⟩,⟨Z1268,Z2365,Z3866,Z1268⟩⟩,⟨⟨Z309,Z1539,Z2768,(R Z4026 u23 23)⟩,⟨Z721,(R Z1903 u97 97),(R u127 (R u107 Z3061 107) 127),Z4146⟩,⟨(R u82 Z998 82),(R u107 Z2198 107),Z3652,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z2499,(R Z3909 u112 112),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1655 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4044⟩,⟨Z791,(R (R Z1979 u47 47) u55 55),(R Z3120 u128 128),Z791⟩,⟨Z1070,Z2242,Z3765,Z1070⟩,⟨Z1410,Z2594,(R Z3943 u23 23),Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1445,Z2678,(R Z3975 u79 79)⟩,⟨(R Z559 u79 79),(R Z1795 u97 97),(R Z2961 u125 125),Z4069⟩,⟨(R u82 (R u65 Z866 65) 82),Z2047,Z3337,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2328 u125 125),Z3833,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1520,(R (R Z2726 u55 55) u61 61),Z4008⟩,⟨Z654,Z1855,Z3004,Z4128⟩,⟨Z952,(R u34 Z2126 34),Z3601,Z952⟩,⟨Z1280,(R Z2377 u112 112),Z3875,Z1280⟩⟩,⟨⟨Z336,Z1551,Z2783,(R Z4030 u23 23)⟩,⟨Z777,(R u34 Z1916 34),Z3085,Z4155⟩,⟨(R u82 Z1012 82),(R u107 Z2207 107),Z3680,(R u82 Z1012 82)⟩,⟨Z1369,Z2525,(R Z3919 u79 79),Z1369⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),Z2897,Z4048⟩,⟨Z795,Z1991,(R (R Z3199 u61 61) u64 64),Z795⟩,⟨Z1076,(R u107 Z2257 107),Z3789,Z1076⟩,⟨Z1425,(R (R Z2619 u55 55) u59 59),Z3951,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1481,Z2682,(R Z3979 u79 79)⟩,⟨Z613,(R u34 Z1810 34),Z2966,Z4074⟩,⟨(R u82 Z906 82),Z2064,Z3458,(R u82 Z906 82)⟩,⟨Z1200,Z2339,Z3848,Z1200⟩⟩,⟨⟨(R u65 Z237 65),Z1529,(R (R Z2748 u119 119) u125 125),Z4016⟩,⟨Z671,Z1867,Z3017,Z4132⟩,⟨Z963,(R u98 Z2151 98),Z3614,Z963⟩,⟨Z1288,(R u127 Z2422 127),Z3879,Z1288⟩⟩,⟨⟨Z353,(R u63 (R u31 Z1566 31) 63),Z2793,Z4034⟩,⟨Z783,(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64),Z783⟩,⟨Z1053,(R u107 Z2219 107),Z3741,Z1053⟩,⟨Z1381,(R u34 (R u18 Z2551 18) 34),Z3924,Z1381⟩⟩,⟨⟨Z455,(R u98 Z1736 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4053⟩,⟨Z817,(R Z2008 u119 119),Z3221,Z817⟩,⟨(R u18 Z1089 18),Z2276,Z3805,(R u18 Z1089 18)⟩,⟨Z1429,(R Z2641 u119 119),(R Z3961 u79 79),Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1437,Z2652,(R Z3966 u79 79)⟩,⟨Z512,Z1746,(R (R Z2938 u59 59) u61 61),Z4059⟩,⟨(R (R Z828 u79 79) u112 112),Z2019,(R (R Z3227 u125 125) u128 128),(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1119 82),(R (R Z2302 u47 47) u61 61),Z3826,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1499 u95 95) u125 125),Z2696,Z3984⟩,⟨Z618,(R u98 Z1829 98),Z2989,Z4104⟩,⟨(R u82 Z914 82),Z2097,Z3493,(R u82 Z914 82)⟩,⟨Z1256,Z2362,Z3861,Z1256⟩⟩,⟨⟨(R Z296 u66 66),Z1535,Z2755,(R Z4022 u23 23)⟩,⟨Z713,Z1898,(R u127 Z3055 127),(R Z4140 u112 112)⟩,⟨(R u18 Z981 18),(R u98 Z2161 98),Z3632,(R u18 Z981 18)⟩,⟨(R u82 Z1319 82),(R (R Z2460 u47 47) u64 64),Z3902,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z403 u88 88),(R Z1632 u64 64),Z2805,(R Z4041 u112 112)⟩,⟨Z788,(R u98 Z1949 98),Z3117,Z788⟩,⟨Z1064,Z2236,Z3761,Z1064⟩,⟨(R Z1393 u95 95),(R u98 (R u82 Z2583 82) 98),Z3935,(R Z1393 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1442,Z2664,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u107 Z548 107),(R u107 Z1789 107),Z2958,Z4063⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3328,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z2325 u125 125),Z3830,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1515,(R (R Z2721 u55 55) u61 61),Z3994⟩,⟨Z650,(R u98 Z1841 98),Z2997,(R Z4124 u112 112)⟩,⟨Z949,Z2109,Z3525,Z949⟩,⟨Z1273,Z2374,Z3868,Z1273⟩⟩,⟨⟨Z329,Z1540,Z2776,(R Z4027 u23 23)⟩,⟨Z722,Z1905,(R u127 Z3062 127),Z4148⟩,⟨(R u82 Z999 82),(R u107 Z2200 107),Z3656,(R u82 Z999 82)⟩,⟨(R u82 Z1329 82),Z2511,Z3911,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z4045⟩,⟨Z792,(R (R Z1982 u47 47) u55 55),(R Z3122 u128 128),Z792⟩,⟨Z1072,Z2243,Z3774,Z1072⟩,⟨Z1421,Z2597,Z3944,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1446,Z2679,(R Z3976 u79 79)⟩,⟨Z596,Z1799,(R Z2963 u125 125),(R Z4070 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3339,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2329,Z3835,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1521,Z2732,Z4010⟩,⟨Z663,Z1860,Z3013,Z4129⟩,⟨Z960,(R u34 Z2137 34),Z3602,Z960⟩,⟨Z1282,(R Z2378 u112 112),Z3876,Z1282⟩⟩,⟨⟨Z342,(R u63 (R u31 Z1557 31) 63),Z2787,(R Z4031 u23 23)⟩,⟨Z778,Z1929,(R (R Z3092 u59 59) u64 64),Z4156⟩,⟨Z1023,(R u107 Z2209 107),Z3686,Z1023⟩,⟨Z1370,(R Z2537 u97 97),Z3921,Z1370⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z4049⟩,⟨Z796,Z1993,(R (R Z3200 u61 61) u64 64),Z796⟩,⟨(R u18 Z1081 18),(R u107 Z2259 107),Z3791,(R u18 Z1081 18)⟩,⟨Z1426,(R (R Z2620 u55 55) u59 59),(R Z3952 u112 112),Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1490,Z2690,(R Z3980 u79 79)⟩,⟨Z614,Z1824,Z2971,Z4075⟩,⟨(R u82 Z907 82),Z2070,Z3460,(R u82 Z907 82)⟩,⟨Z1201,Z2341,Z3854,Z1201⟩⟩,⟨⟨(R u65 Z238 65),Z1530,(R Z2749 u119 119),(R Z4017 u23 23)⟩,⟨Z694,Z1875,(R u127 Z3045 127),(R Z4134 u112 112)⟩,⟨Z964,(R u98 Z2152 98),Z3616,Z964⟩,⟨(R u18 Z1299 18),(R u127 (R u107 Z2425 107) 127),Z3881,(R u18 Z1299 18)⟩⟩,⟨⟨Z359,(R u63 (R u31 Z1569 31) 63),Z2794,Z4035⟩,⟨Z784,(R u98 Z1938 98),Z3105,Z784⟩,⟨Z1057,(R u107 Z2220 107),Z3756,Z1057⟩,⟨(R Z1388 u95 95),(R u34 (R u18 Z2557 18) 34),Z3925,(R Z1388 u95 95)⟩⟩,⟨⟨Z459,(R u98 Z1739 98),Z2912,Z4055⟩,⟨Z820,(R Z2009 u119 119),Z3222,Z820⟩,⟨(R u18 Z1093 18),Z2294,Z3806,(R u18 Z1093 18)⟩,⟨Z1430,(R Z2642 u119 119),(R Z3962 u79 79),Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1438,Z2653,(R Z3967 u79 79)⟩,⟨(R u107 Z542 107),Z1752,Z2946,Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,(R u127 Z3258 127),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),Z2306,Z3827,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1500,Z2697,Z3985⟩,⟨Z622,(R u98 Z1836 98),Z2992,Z4109⟩,⟨(R u82 (R Z916 u66 66) 82),Z2100,Z3495,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1262,Z2363,Z3862,Z1262⟩⟩,⟨⟨(R Z298 u66 66),Z1536,Z2762,(R Z4024 u23 23)⟩,⟨Z716,(R Z1900 u97 97),(R u127 (R u107 Z3056 107) 127),Z4142⟩,⟨(R u18 Z983 18),(R u98 Z2163 98),Z3639,(R u18 Z983 18)⟩,⟨(R u82 Z1322 82),(R Z2461 u64 64),Z3903,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z405 u88 88),Z1644,Z2872,Z4042⟩,⟨Z789,(R u98 Z1950 98),(R Z3118 u128 128),Z789⟩,⟨Z1065,Z2240,Z3762,Z1065⟩,⟨Z1394,(R u98 (R u82 Z2586 82) 98),Z3936,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1443,Z2665,(R Z3973 u79 79)⟩,⟨(R u107 Z554 107),(R u107 Z1790 107),(R Z2959 u125 125),Z4064⟩,⟨(R u82 (R u65 Z862 65) 82),Z2040,Z3333,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z2326 u125 125),Z3831,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1516,(R (R Z2722 u55 55) u61 61),Z3998⟩,⟨Z651,Z1852,Z2998,Z4126⟩,⟨Z950,(R Z2115 u97 97),Z3546,Z950⟩,⟨Z1274,Z2375,Z3873,Z1274⟩⟩,⟨⟨Z332,Z1541,Z2781,(R Z4028 u23 23)⟩,⟨(R u31 Z727 31),(R u34 Z1911 34),(R u127 (R u107 Z3063 107) 127),Z4150⟩,⟨(R u82 Z1000 82),(R u107 Z2201 107),Z3661,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2512,Z3914,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z4046⟩,⟨Z793,(R (R Z1983 u47 47) u55 55),Z3177,Z793⟩,⟨Z1074,(R u107 Z2252 107),Z3784,Z1074⟩,⟨Z1423,(R (R Z2615 u55 55) u59 59),Z3945,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,Z2680,(R Z3977 u79 79)⟩,⟨Z598,(R u34 Z1800 34),(R Z2964 u125 125),Z4072⟩,⟨(R u82 Z901 82),Z2056,Z3341,(R u82 Z901 82)⟩,⟨Z1197,Z2332,Z3837,Z1197⟩⟩,⟨⟨(R u65 Z232 65),Z1527,Z2733,Z4012⟩,⟨Z664,Z1862,Z3015,Z4130⟩,⟨Z961,(R u98 Z2145 98),Z3603,Z961⟩,⟨Z1285,(R Z2379 u112 112),Z3877,Z1285⟩⟩,⟨⟨Z345,(R u63 (R u31 Z1560 31) 63),Z2788,(R Z4032 u23 23)⟩,⟨Z780,(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64),Z4158⟩,⟨(R Z1044 u23 23),(R u107 Z2214 107),Z3733,(R Z1044 u23 23)⟩,⟨Z1375,(R Z2538 u97 97),(R Z3922 u23 23),Z1375⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4050⟩,⟨Z797,Z2006,(R (R Z3201 u61 61) u64 64),Z797⟩,⟨(R u18 Z1082 18),Z2265,Z3800,(R u18 Z1082 18)⟩,⟨Z1427,Z2630,Z3954,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),Z2691,(R Z3981 u23 23)⟩,⟨Z615,(R u98 Z1826 98),Z2972,Z4076⟩,⟨(R u82 Z909 82),Z2074,Z3488,(R u82 Z909 82)⟩,⟨Z1202,Z2343,Z3858,Z1202⟩⟩,⟨⟨(R u65 Z239 65),Z1532,(R (R Z2750 u119 119) u125 125),(R Z4018 u23 23)⟩,⟨Z695,Z1888,(R u127 Z3049 127),(R Z4135 u112 112)⟩,⟨Z966,(R u98 Z2154 98),Z3617,Z966⟩,⟨(R u18 Z1306 18),(R (R Z2456 u47 47) u64 64),(R Z3897 u79 79),(R u18 Z1306 18)⟩⟩,⟨⟨Z377,(R u63 (R u31 Z1572 31) 63),Z2799,Z4036⟩,⟨Z785,(R u98 Z1942 98),Z3111,Z785⟩,⟨Z1058,(R u107 Z2221 107),Z3758,Z1058⟩,⟨(R Z1389 u95 95),(R u34 (R u18 Z2560 18) 34),Z3930,(R Z1389 u95 95)⟩⟩,⟨⟨Z489,(R u98 Z1740 98),(R (R Z2933 u59 59) u61 61),(R Z4056 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2010 u119 119),(R (R Z3224 u125 125) u128 128),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1107 82),(R (R Z2297 u47 47) u61 61),Z3808,(R u82 Z1107 82)⟩,⟨Z1432,(R Z2645 u119 119),(R (R Z3963 u23 23) u79 79),Z1432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (lf 90119) (lf 1414163272302936090) (lf 132507057856721) (lf 90119)) (node (lf 14161191059) (lf 15638077641) (lf 8658034801) (lf 14161191059)) (node (lf 19596214312) (lf 999917878962176150) (lf 3293509) (lf 19596214312)) (node (lf 62126769446959) (lf 1071984270166769830) (lf 131951059927056) (lf 62126769446959))) (node (node (lf 11208417415) (lf 68723570860061) (lf 134156727894194) (lf 11208417415)) (node (lf 5838659603) (lf 14832738507) (lf 3457291) (lf 5838659603)) (node (lf 126456052375686) (lf 14967087315) (lf 3514795) (lf 126456052375686)) (node (lf 32439284441139) (lf 136355549880520) (lf 126454307012636) (lf 32439284441139))) (node (node (lf 13624369291) (lf 175926223011888) (lf 136355885498580) (lf 13624369291)) (node (lf 1269787) (lf 114912656949392) (lf 3309867) (lf 1269787)) (node (lf 129205167055019) (lf 14832803997) (lf 3342701) (lf 129205167055019)) (node (lf 102266796662930) (lf 1062978719843958954) (lf 1523770) (lf 102266796662930))) (node (node (lf 3154239495) (lf 6912925767) (lf 14020102025498824769596) (lf 3154239495)) (node (lf 121506840682637) (lf 7852433491) (lf 3506487) (lf 121506840682637)) (node (lf 26941189349391) (lf 16242262243) (lf 3375485) (lf 26941189349391)) (node (lf 100617260679318) (lf 16175194347) (lf 1966192) (lf 100617260679318)))) (node (node (node (lf 1204359) (lf 102816351084699) (lf 1085498367919390896) (lf 1204359)) (node (lf 14161240211) (lf 7181279307) (lf 3187075) (lf 14161240211)) (node (lf 56628540153895) (lf 66526426882133) (lf 3440975) (lf 56628540153895)) (node (lf 62126769446929) (lf 62129454243881) (lf 100065759117336) (lf 62126769446929))) (node (node (lf 110511187435657) (lf 68723570810909) (lf 68727597867123) (lf 110511187435657)) (node (lf 5838921751) (lf 15906611405) (lf 3440927) (lf 5838921751)) (node (lf 1400875) (lf 14832787611) (lf 3424615) (lf 1400875)) (node (lf 63225475784723) (lf 1630362445917470794) (lf 1425454) (lf 63225475784723))) (node (node (lf 9731940491) (lf 175930450911280) (lf 13872528070710125199448) (lf 9731940491)) (node (lf 3959644179) (lf 1522263958689046546) (lf 3457327) (lf 3959644179)) (node (lf 1548459) (lf 139103053717661) (lf 3482023) (lf 1548459)) (node (lf 4094074931) (lf 62129722712141) (lf 138550948364346) (lf 4094074931))) (node (node (lf 95667109314694) (lf 127007083520135) (lf 139104127525053) (lf 95667109314694)) (node (lf 1812127759) (lf 14832836821) (lf 3473723) (lf 1812127759)) (node (lf 1360113478899384334) (lf 1612345848116297798) (lf 3383707) (lf 1360113478899384334)) (node (lf 16711688345) (lf 16040943791) (lf 128658296356966) (lf 16711688345)))) (node (node (node (lf 2617368583) (lf 103366643761306) (lf 63228563054643) (lf 2617368583)) (node (lf 86321931657363) (lf 13758980235) (lf 3293443) (lf 86321931657363)) (node (lf 56628540137479) (lf 136903762043093) (lf 3277139) (lf 56628540137479)) (node (lf 16174686383) (lf 13282160193960348811304) (lf 126454038577176) (lf 16174686383))) (node (node (lf 5033287691) (lf 12685107357) (lf 68727597867061) (lf 5033287691)) (node (lf 100615582834823) (lf 1712209) (lf 3178789) (lf 100615582834823)) (node (lf 58827831861259) (lf 122060556353690) (lf 3309929) (lf 58827831861259)) (node (lf 63225878437907) (lf 131407546245323) (lf 117659958689846) (lf 63225878437907))) (node (node (lf 3154255887) (lf 696397) (lf 136905641238745) (lf 3154255887)) (node (lf 10537361555) (lf 16309199059) (lf 3162419) (lf 10537361555)) (node (lf 1450125) (lf 1859683) (lf 3342709) (lf 1450125)) (node (lf 30239992635415) (lf 139104396091627) (lf 131954281152576) (lf 30239992635415))) (node (node (lf 7674638256168252850316) (lf 1646665) (lf 139104060407996) (lf 7674638256168252850316)) (node (lf 157231907782670) (lf 16443416725) (lf 3375425) (lf 157231907782670)) (node (lf 1071953480082866318) (lf 131407277777123) (lf 3506559) (lf 1071953480082866318)) (node (lf 16644571288) (lf 70926084186217) (lf 131957099724906) (lf 16644571288)))) (node (node (node (lf 9597689991) (lf 35738222026781) (lf 1666395090623021106) (lf 9597689991)) (node (lf 3691192343) (lf 5436448843) (lf 3482023) (lf 3691192343)) (node (lf 100617059360903) (lf 136903762043033) (lf 3490135) (lf 100617059360903)) (node (lf 12953460881) (lf 136904835915977) (lf 102265050841116) (lf 12953460881))) (node (node (lf 10403045515) (lf 16980123837) (lf 136905641320661) (lf 10403045515)) (node (lf 819738705199775878) (lf 7583965201) (lf 3326245) (lf 819738705199775878)) (node (lf 15772016811) (lf 1810525) (lf 3457387) (lf 15772016811)) (node (lf 102816619585683) (lf 131407411962059) (lf 131953610063926) (lf 102816619585683))) (node (node (lf 122891) (lf 1745101) (lf 2072701) (lf 122891)) (node (lf 12550627467) (lf 16309182611) (lf 3359031) (lf 12550627467)) (node (lf 1941645) (lf 194621209395299) (lf 3449251) (lf 1941645)) (node (lf 1396146124410372118) (lf 139104396091597) (lf 1753174) (lf 1396146124410372118))) (node (node (lf 5570224147) (lf 14027399367) (lf 1949918) (lf 5570224147)) (node (lf 106113677861009) (lf 1540279456911474710) (lf 3547567) (lf 106113677861009)) (node (lf 35737416622121) (lf 127008828350631) (lf 105562780467216) (lf 35737416622121)) (node (lf 33539064422427) (lf 13577380161132188991536) (lf 138554572243056) (lf 33539064422427))))) (node (node (node (node (lf 155655) (lf 1414162721943142426) (lf 132506789224625) (lf 155655)) (node (lf 10403111059) (lf 14027399305) (lf 8658034753) (lf 10403111059)) (node (lf 1368103) (lf 999917878962077846) (lf 3342661) (lf 1368103)) (node (lf 62125695688721) (lf 1071983720075411622) (lf 136349106503696) (lf 62125695688721))) (node (node (lf 13355901063) (lf 35738221977629) (lf 134156727763122) (lf 13355901063)) (node (lf 47832446984211) (lf 15906480331) (lf 3244315) (lf 47832446984211)) (node (lf 3288670247) (lf 14967087307) (lf 3162467) (lf 3288670247)) (node (lf 63225610018867) (lf 1925227) (lf 131951865233436) (lf 63225610018867))) (node (node (lf 13624500363) (lf 1441222253865304112) (lf 138554908754132) (lf 13624500363)) (node (lf 1946378259) (lf 1728595) (lf 3359023) (lf 1946378259)) (node (lf 129204361715851) (lf 16980353229) (lf 3285391) (lf 129204361715851)) (node (lf 133053390700723) (lf 1071985919098699946) (lf 126456320278586) (lf 133053390700723))) (node (node (lf 385039) (lf 6912794631) (lf 14020102025498287898684) (lf 385039)) (node (lf 6936696433977169445004) (lf 14564368595) (lf 3522871) (lf 6936696433977169445004)) (node (lf 26941189316623) (lf 1892455) (lf 3391869) (lf 26941189316623)) (node (lf 12953510041) (lf 16175194343) (lf 1982578) (lf 12953510041)))) (node (node (node (lf 1204363) (lf 846779546229620890) (lf 1085498367650955440) (lf 1204363)) (node (lf 14161436819) (lf 7181262859) (lf 3195139) (lf 14161436819)) (node (lf 30239724199943) (lf 66526426882073) (lf 3457359) (lf 30239724199943)) (node (lf 11216124835161333628944) (lf 66527500755017) (lf 105563317338136) (lf 11216124835161333628944))) (node (node (lf 109961364447366) (lf 12953559227) (lf 66528306159701) (lf 109961364447366)) (node (lf 47832446984199) (lf 183623811153934) (lf 3473695) (lf 47832446984199)) (node (lf 32438747488267) (lf 14967005387) (lf 3457383) (lf 32438747488267)) (node (lf 32439284424723) (lf 1630362445917470762) (lf 131953073193006) (lf 32439284424723))) (node (node (lf 10537279629) (lf 12953559201) (lf 1693423836756607080) (lf 10537279629)) (node (lf 3959644171) (lf 1522279351851835410) (lf 3506479) (lf 3959644171)) (node (lf 1400973) (lf 139103053652125) (lf 3391859) (lf 1400973)) (node (lf 7852236853) (lf 68727060930637) (lf 1572928) (lf 7852236853))) (node (node (lf 1187857) (lf 127008023044231) (lf 139104597410012) (lf 1187857)) (node (lf 19193348118) (lf 16443449557) (lf 3506491) (lf 19193348118)) (node (lf 1360112928808026126) (lf 1612345848116297766) (lf 3408255) (lf 1360112928808026126)) (node (lf 12886392984) (lf 16040911023) (lf 131956831289446) (lf 12886392984)))) (node (node (node (lf 4764852231) (lf 102816283967642) (lf 1666395641519816786) (lf 4764852231)) (node (lf 116558434312338) (lf 129206375243915) (lf 3326211) (lf 116558434312338)) (node (lf 10846928735012546469894) (lf 119311441764505) (lf 3293523) (lf 10846928735012546469894)) (node (lf 106114751783057) (lf 13282196226605859799080) (lf 131951596797976) (lf 106114751783057))) (node (node (lf 2885902347) (lf 16980091067) (lf 66528305913909) (lf 2885902347)) (node (lf 118207768879239) (lf 7583965261) (lf 3195173) (lf 118207768879239)) (node (lf 1342130966160039946) (lf 122060556288154) (lf 3342697) (lf 1342130966160039946)) (node (lf 11289668611578937106450) (lf 131407546245291) (lf 1490998) (lf 11289668611578937106450))) (node (node (lf 139279) (lf 178126521466952) (lf 16712114409) (lf 139279)) (node (lf 10537361547) (lf 16309215443) (lf 3277107) (lf 10537361547)) (node (lf 1941681) (lf 63229100089443) (lf 3252619) (lf 1941681)) (node (lf 170427993702438) (lf 132507057873101) (lf 133053792796736) (lf 170427993702438))) (node (node (lf 7674638256168252833928) (lf 5973286983) (lf 1139544861982818492) (lf 7674638256168252833928)) (node (lf 88521223381137) (lf 1761367) (lf 3408193) (lf 88521223381137)) (node (lf 1071953480082833550) (lf 128108608643239) (lf 3539327) (lf 1071953480082833550)) (node (lf 1531963) (lf 62129722695729) (lf 136355146301546) (lf 1531963)))) (node (node (node (lf 10134610055) (lf 68723839311931) (lf 134706483716307) (lf 10134610055)) (node (lf 5838675991) (lf 7315497035) (lf 3514795) (lf 5838675991)) (node (lf 127005875364007) (lf 136903762026649) (lf 3539287) (lf 127005875364007)) (node (lf 16174817457) (lf 136905372803273) (lf 105563585773596) (lf 16174817457))) (node (node (lf 11476787339) (lf 139101174472861) (lf 139104664576213) (lf 11476787339)) (node (lf 963853893275631750) (lf 132505178579089) (lf 3162407) (lf 963853893275631750)) (node (lf 12550758539) (lf 68725718491165) (lf 3539307) (lf 12550758539)) (node (lf 133603213631667) (lf 1071986469458690250) (lf 136351656640566) (lf 133603213631667))) (node (node (lf 3154239499) (lf 14228750536) (lf 68727329366077) (lf 3154239499)) (node (lf 837755303000948874) (lf 1089988771796639890) (lf 3408183) (lf 837755303000948874)) (node (lf 1062952877965000844) (lf 133606435250403) (lf 3539321) (lf 1062952877965000844)) (node (lf 12282388647) (lf 16980517101) (lf 136353804124246) (lf 12282388647))) (node (node (lf 3422773267) (lf 14564270279) (lf 8658067577) (lf 3422773267)) (node (lf 88521156264080) (lf 1540279456911376406) (lf 3178821) (lf 88521156264080)) (node (lf 26941189333009) (lf 1071984270166999238) (lf 1179664) (lf 26941189333009)) (node (lf 32439015923739) (lf 13577380161132188794928) (lf 138555109113976) (lf 32439015923739))))) (node (node (node (node (lf 141838208024582) (lf 103916399648939) (lf 1085498367919587536) (lf 141838208024582)) (node (lf 12013723795) (lf 15638143177) (lf 8657969217) (lf 12013723795)) (node (lf 30239724216359) (lf 999917328870719638) (lf 3244363) (lf 30239724216359)) (node (lf 35737416572945) (lf 1908841) (lf 138548129792016) (lf 35737416572945))) (node (node (lf 13356032135) (lf 68723839311925) (lf 133605831098546) (lf 13356032135)) (node (lf 3691175943) (lf 14832771277) (lf 3359007) (lf 3691175943)) (node (lf 7046766631) (lf 14967087259) (lf 3309923) (lf 7046766631)) (node (lf 32439150206995) (lf 59930564976683) (lf 138548935098396) (lf 32439150206995))) (node (node (lf 15944059559947) (lf 175930450911292) (lf 138555110105300) (lf 15944059559947)) (node (lf 1946378251) (lf 63227623530515) (lf 3408175) (lf 1946378251)) (node (lf 129205167022219) (lf 14832738461) (lf 3375473) (lf 129205167022219)) (node (lf 133053122240658) (lf 1941613) (lf 128655343566906) (lf 133053122240658))) (node (node (lf 96216999387275) (lf 127008023060679) (lf 139104664527069) (lf 96216999387275)) (node (lf 8117414157133615939724) (lf 14832804051) (lf 3359035) (lf 8117414157133615939724)) (node (lf 1360113478899417126) (lf 57731273482279) (lf 3416479) (lf 1360113478899417126)) (node (lf 16711688375) (lf 16175194287) (lf 2031736) (lf 16711688375)))) (node (node (node (lf 9799024774) (lf 103366643826858) (lf 1085497268139327664) (lf 9799024774)) (node (lf 7748434236364146507923) (lf 1486246156249423882) (lf 3227907) (lf 7748434236364146507923)) (node (lf 56628540203047) (lf 66526426865689) (lf 3490127) (lf 56628540203047)) (node (lf 12953460911) (lf 66527500754985) (lf 117657945423896) (lf 12953460911))) (node (node (lf 1812062219) (lf 106115557187741) (lf 66528306159669) (lf 1812062219)) (node (lf 100615582834835) (lf 183623811121166) (lf 3490079) (lf 100615582834835)) (node (lf 58827831894059) (lf 14966939803) (lf 3539303) (lf 58827831894059)) (node (lf 63225878470707) (lf 1630362445917274154) (lf 102266795671606) (lf 63225878470707))) (node (node (lf 918820095555379338) (lf 12953460897) (lf 1693423836756607064) (lf 918820095555379338)) (node (lf 10404224881745549475850) (lf 14430150867) (lf 3522863) (lf 10404224881745549475850)) (node (lf 1941675) (lf 1135028616360984732) (lf 3424627) (lf 1941675)) (node (lf 11363716799950764785684) (lf 1639371844329750604) (lf 126456722931776) (lf 11363716799950764785684))) (node (node (lf 88520417992845) (lf 117661167575174) (lf 139104597409980) (lf 88520417992845)) (node (lf 19193348110) (lf 16443482325) (lf 3522875) (lf 19193348110)) (node (lf 792729753094504590) (lf 1612345848116068390) (lf 3441023) (lf 792729753094504590)) (node (lf 16644571318) (lf 1080995317913796782) (lf 136354877866086) (lf 16644571318)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 1666395641519816754) (lf 2617434119)) (node (lf 116558702747794) (lf 15772246155) (lf 3350935) (lf 116558702747794)) (node (lf 10847144907794660253702) (lf 136903762043081) (lf 3342675) (lf 10847144907794660253702)) (node (lf 132504104607919) (lf 136905372803303) (lf 138548666662936) (lf 132504104607919))) (node (node (lf 5033385995) (lf 139100906021021) (lf 13724936103172250435636) (lf 5033385995)) (node (lf 118209782145171) (lf 7583965257) (lf 3227941) (lf 118209782145171)) (node (lf 1342130966965346314) (lf 120960373571738) (lf 3391851) (lf 1342130966965346314)) (node (lf 11289920813158069854226) (lf 130307900334283) (lf 126456051843126) (lf 11289920813158069854226))) (node (node (lf 3154255887) (lf 1679561) (lf 16712114393) (lf 3154255887)) (node (lf 12550643867) (lf 14430134419) (lf 3309875) (lf 12550643867)) (node (lf 1548429) (lf 194620672491619) (lf 3375481) (lf 1548429)) (node (lf 170427993702422) (lf 16175177963) (lf 136352327729216) (lf 170427993702422))) (node (node (lf 1812127763) (lf 7047028807) (lf 3129472) (lf 1812127763)) (node (lf 106113677893785) (lf 48934106587159) (lf 3506497) (lf 106113677893785)) (node (lf 1071952929991475342) (lf 131407143526599) (lf 95667175669776) (lf 1071952929991475342)) (node (lf 33539064487979) (lf 70926084186161) (lf 138554169589866) (lf 33539064487979)))) (node (node (node (lf 11208351879) (lf 33539064504349) (lf 134706483585203) (lf 11208351879)) (node (lf 47832447000599) (lf 7315628109) (lf 3547567) (lf 47832447000599)) (node (lf 127005338427527) (lf 136903761928345) (lf 3342685) (lf 127005338427527)) (node (lf 16174686353) (lf 131957033582792) (lf 117658213859356) (lf 16174686353))) (node (node (lf 13624270987) (lf 16980091037) (lf 139104933028053) (lf 13624270987)) (node (lf 10805780629) (lf 132505178546321) (lf 3211559) (lf 10805780629)) (node (lf 15772115115) (lf 1567303803253391388) (lf 3178861) (lf 15772115115)) (node (lf 133602945163411) (lf 1071986469458690218) (lf 138550679928886) (lf 133602945163411))) (node (node (lf 3154239495) (lf 1630279) (lf 14020102025498824900700) (lf 3154239495)) (node (lf 1286173) (lf 5973385299) (lf 3424567) (lf 1286173)) (node (lf 1433647) (lf 15705358563) (lf 3187075) (lf 1433647)) (node (lf 12282388631) (lf 16175177933) (lf 1884262) (lf 12282388631))) (node (node (lf 5570256915) (lf 15638012103) (lf 8658067569) (lf 5570256915)) (node (lf 105563922071704) (lf 1540278906820018198) (lf 3195205) (lf 105563922071704)) (node (lf 62125695688745) (lf 1071984270166999206) (lf 126453501706256) (lf 62125695688745)) (node (lf 1414163272303001642) (lf 13577380161131920359472) (lf 1414163272303001642) (lf 1414163272303001642))))) (node (node (node (node (lf 1138823) (lf 103916399648923) (lf 1085498367919587504) (lf 1138823)) (node (lf 12013756563) (lf 1663051) (lf 3162371) (lf 12013756563)) (node (lf 56628003282983) (lf 1777753) (lf 3359055) (lf 56628003282983)) (node (lf 62126769446953) (lf 66528037642343) (lf 85772107743256) (lf 62126769446953))) (node (node (lf 84122371432583) (lf 68723839311901) (lf 2007157) (lf 84122371432583)) (node (lf 5838659591) (lf 15906513101) (lf 3408159) (lf 5838659591)) (node (lf 7046832169) (lf 14832787659) (lf 3342691) (lf 7046832169)) (node (lf 63225878454323) (lf 58830516477995) (lf 105564793733166) (lf 63225878454323))) (node (node (lf 86321394720907) (lf 1441222253865304112) (lf 2039929) (lf 86321394720907)) (node (lf 3959660571) (lf 63227757748243) (lf 3440943) (lf 3959660571)) (node (lf 1450155) (lf 16980353181) (lf 3457393) (lf 1450155)) (node (lf 133053390676114) (lf 68727060930667) (lf 131953878499386) (lf 133053390676114))) (node (node (lf 96216999387271) (lf 118210990497927) (lf 139104664395965) (lf 96216999387271)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 3391803) (lf 8117414155484147122316)) (node (lf 1360113478899417102) (lf 57731273252903) (lf 3359103) (lf 1360113478899417102)) (node (lf 16711606425) (lf 16040943847) (lf 2064508) (lf 16711606425)))) (node (node (node (lf 1543626759) (lf 103366643826842) (lf 1990771) (lf 1543626759)) (node (lf 46732801122323) (lf 15772262603) (lf 3260675) (lf 46732801122323)) (node (lf 56628003266567) (lf 66526426767385) (lf 3162451) (lf 56628003266567)) (node (lf 11879702673) (lf 66528037642281) (lf 1245208) (lf 11879702673))) (node (node (lf 2885804043) (lf 139101174472891) (lf 68727329415221) (lf 2885804043)) (node (lf 118207768879251) (lf 183623408467982) (lf 3522847) (lf 118207768879251)) (node (lf 58827026554891) (lf 122060556353738) (lf 3178857) (lf 58827026554891)) (node (lf 63225610002451) (lf 1630361895557480490) (lf 105565330604086) (lf 63225610002451))) (node (node (lf 1171471) (lf 106115489988768) (lf 1693423836756508760) (lf 1171471)) (node (lf 102814874558611) (lf 133605092925651) (lf 3244337) (lf 102814874558611)) (node (lf 1548465) (lf 1827031) (lf 3539315) (lf 1548465)) (node (lf 1499191) (lf 1639378441600868428) (lf 128655746220096) (lf 1499191))) (node (node (lf 6493974569610265067656) (lf 126457260597382) (lf 139104597278908) (lf 6493974569610265067656)) (node (lf 19193315342) (lf 14832803989) (lf 3350935) (lf 19193315342)) (node (lf 1071953480082866342) (lf 1612345298024710182) (lf 3473791) (lf 1071953480082866342)) (node (lf 16644489368) (lf 1974385) (lf 138553901154406) (lf 16644489368)))) (node (node (node (lf 4764917767) (lf 35738222026805) (lf 1666395641519685682) (lf 4764917767)) (node (lf 1237015) (lf 128656552321162) (lf 3449251) (lf 1237015)) (node (lf 10847144912192706764806) (lf 119311441666201) (lf 3424599) (lf 10847144912192706764806)) (node (lf 132503030849681) (lf 132506789404873) (lf 100066027552796) (lf 132503030849681))) (node (node (lf 80396297311661228071944203) (lf 12953559197) (lf 139104933028083) (lf 80396297311661228071944203)) (node (lf 118209782145159) (lf 5436416017) (lf 3309861) (lf 118209782145159)) (node (lf 12550791339) (lf 122059885199514) (lf 3441003) (lf 12550791339)) (node (lf 11289920815357093109778) (lf 130307900137643) (lf 128655075131446) (lf 11289920815357093109778))) (node (node (lf 3154239499) (lf 1745097) (lf 136905574121688) (lf 3154239499)) (node (lf 12550627475) (lf 133605092909203) (lf 3391797) (lf 12550627475)) (node (lf 1941693) (lf 194621209362531) (lf 3424633) (lf 1941693)) (node (lf 170427993604118) (lf 16980484331) (lf 138551351017536) (lf 170427993604118))) (node (node (lf 3422740499) (lf 7047159881) (lf 1958111) (lf 3422740499)) (node (lf 106113677893777) (lf 1540279456911474758) (lf 3522881) (lf 106113677893777)) (node (lf 1450033) (lf 131407143526567) (lf 102264245534736) (lf 1450033)) (node (lf 33539064487963) (lf 13577380161132188991568) (lf 136355548954736) (lf 33539064487963)))) (node (node (node (lf 13355835527) (lf 68723570860085) (lf 134156727894226) (lf 13355835527)) (node (lf 3691175955) (lf 14027432139) (lf 3383707) (lf 3691175955)) (node (lf 100067236438150) (lf 1117012018828214424) (lf 3318163) (lf 100067236438150)) (node (lf 1466419) (lf 136355080093896) (lf 1277980) (lf 1466419))) (node (node (lf 11476885643) (lf 1581121) (lf 138555110105330) (lf 11476885643)) (node (lf 7969714099905612644488) (lf 131955422757064) (lf 3162411) (lf 7969714099905612644488)) (node (lf 102816082649227) (lf 16980353237) (lf 3244397) (lf 102816082649227)) (node (lf 133603213598867) (lf 1071986469458493610) (lf 105565599039546) (lf 133603213598867))) (node (node (lf 122887) (lf 6912811079) (lf 14020102025498824900668) (lf 122887)) (node (lf 51131384569883) (lf 6241820755) (lf 3473719) (lf 51131384569883)) (node (lf 26941189349415) (lf 16242229475) (lf 3219847) (lf 26941189349415)) (node (lf 12282290327) (lf 16980484301) (lf 1917034) (lf 12282290327))) (node (node (lf 5570453523) (lf 14564335817) (lf 8658067521) (lf 5570453523)) (node (lf 105563922071696) (lf 999917878962176198) (lf 3227973) (lf 105563922071696)) (node (lf 35737416622097) (lf 1044962122311188646) (lf 128652524994576) (lf 35737416622097)) (node (lf 1414163272303001626) (lf 132507191877809) (lf 1414163272303001626) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16a22fec2d305fd 0x169a2ffc57b0306 0x15e22d3c1830312 0x15d62d385750302) (w 0x12922d3c27f04b5 0x156426344a58ad2 0xe1c2f246018a52 0x15a427846038bba)) (q (w 0x13de24e84f68c0b 0x126c27a46078492 0x155a27ac4ad0492 0xc5c12d45578ab2) (w 0x18262b484c2862f 0x11d2305c3870891 0x159a24fc49f0ace 0x15a4272460d8ad2))) (q (q (w 0x14ae24c852a89cb 0x18342aa460f86de 0x18462aa844a8c1b 0x1512261c6050985) (w 0x12ba309c5670ad2 0x4340b24615893a 0x182630485448c2f 0x92230cc1bb0419)) (q (w 0x15c423a461b8302 0x11d424e85728ae3 0x152425544af895e 0x40c0f0461d8992) (w 0x2cc181461f86de 0x188e09681668c43 0x1342312c1bf0019 0x6d425884d18aba)))) (q (q (q (w 0x86c12141b58202 0x5f41c783f88487 0x9e413f8302871f 0x5c401e83be87f3) (w 0x18a630e80ec8c4f 0x18ae0a4814d08d9 0x1012316c0f50b95 0x10dc211462f87a2)) (q (w 0x18ce1cd84568c63 0x76231ac5490a15 0x1484286463783f6 0x137231cc4cb0a1b) (w 0x15942794497892e 0x34c00644dd8ac6 0x1594273463b81a2 0x179a31ec4a709cf))) (q (q (w 0x1254281463f88fe 0x11d2320c4b904a6 0x54c127456d8ada 0xc5a321c23908e2) (w 0x126426443138626 0x13c42b484d8862f 0x75c24d84e089b3 0x156428b4645895a)) (q (w 0xbec323c4a90a2f 0x192e24b84a88c93 0x11d426485490add 0x1332326c1690993) (w 0x63412744cd893a 0x46c0f0464f8472 0x194e1a1825a8ca3 0x12b232ac5650ac5))))) (q (q (q (q (w 0x8e4127449b8936 0x40424a84b8895b 0x12e6117820e892b 0x136a32bc2d50601) (w 0x10dc210465989ce 0x141e2b485068cb7 0x12aa2b4c43708ad 0x11ec2f2465d8c6a)) (q (w 0x198624085e48cbf 0x198e2e584830bc9 0x19962f3864f0b51 0x8e4333c19b049d) (w 0x192632480ee8cd3 0x1692284c5590a11 0x159a335c21b0432 0x159e23a82470c0a))) (q (q (w 0x3ba302c38706d9 0xd4c2ef44f589ea 0x5a430e80ee8cdb 0x101c140839e8cdf) (w 0x31c2d046718812 0x12bc07746738b86 0x198633085e08ceb 0x19de13f82850815)) (q (w 0xefa24cc4990a8d 0x8022a3c14902ae 0x92233cc221025a 0x15642a6467b82fe) (w 0x19f60cf820c8a9b 0x121a227c555089d 0x14258867f8aba 0x1a0e09786818202)))) (q (q (q (w 0x5aa2a5c5650a95 0x40c1b74685825a 0x59c26182468d0f 0x122424380048d13) (w 0x12262148416890f 0x13b2345c5650989 0x4341b7449d893a 0x1396272856089db)) (q (w 0x11aa346c3d10779 0x19640e9468f884e 0x1a461e8846a8cb3 0xcbc349c33f0ca5) (w 0x1a5e17584408d2b 0x1a3a26cc4d903a9 0x842347c413078a 0x1442bd46998652))) (q (q (w 0x1a76213846e8d37 0x13a429cc5490a71 0x5240a7817089d3 0x1a860d681fe8d3f) (w 0x13a61d684e90401 0x136c351c5650a69 0x1a9e24e81fc8d4b 0x59a354c3970809)) (q (w 0x1a2c29a46098c12 0x1a2e17684708a6b 0x11ba287c55d0a1d 0x5fc2c046ab845e) (w 0x16ae0ae81810b56 0xcda356c3c708c5 0xf1c1fd46af85a6 0x15662ac85288d63)))))) (q (q (q (q (q (w 0x96a359c2210b35 0xa8c14b46b585d2 0x1ae602082968d6f 0x115a35dc19f03c1) (w 0xd4c2e746bd8886 0x1a3c1d446bf8b9a 0xe761ce84568d1f 0x13ea360c31702cd)) (q (w 0x13ee12980050cfe 0x19fe1f583e906b9 0x1b0e0d081ab0d01 0x84a362c1bb03c1) (w 0x8ac10846c78376 0x190632081008d93 0xc02365c2eb08d5 0xc4c31046cd85a6))) (q (q (w 0x1b3e176841e8c43 0x1b46182827b0601 0x1b4e19b82a10661 0x109236ac09b01d5) (w 0x183422646d78376 0x1b66214860d88ea 0x1b6e14082790701 0x1ae619886b9065d)) (q (w 0x1b760ea864b01dd 0x91236fc15708d5 0x1102370c47f044e 0x7ec20c46e3883a) (w 0xf1c1d441fb875e 0x1b961ca840a8753 0x1012373c3850815 0x3aa374c40b02a6)))) (q (q (q (w 0xa541e146eb818e 0x1bbe32581d48ddb 0x15aa378c56b08e9 0x158e23a85630aca) (w 0x140c129456b88ba 0x1bce2b0845e8a07 0x86c12284dd08c5 0x1376290851888c7)) (q (w 0x80c28cc49d0ae5 0x9bc17f452188ea 0x138e27c84e28deb 0x13e623a81d50ae6) (w 0x8e17f80230601 0x2a407546f58dea 0x184e30984748def 0x11ba37cc38706d1))) (q (q (w 0x13fc12946df8dbe 0x1bee1ca845689ff 0x94a37ec43708d5 0xa3c19745018a02) (w 0x1c06222841e8dff 0xda41b781250725 0x15be2b78474824b 0x142c2a484ab01d9)) (q (w 0x1c0e02982ad0a17 0xcba382c3e108f1 0x36419b470785d2 0x146628c84748e13) (w 0x7fa385c0a903a9 0x142429445198a32 0x14a61ca84048a13 0x1aba386c05301d9))))) (q (q (q (q (w 0x120430546af869e 0xe3e240838e8c17 0x12248c4910009 0x122c00244938926) (w 0x123624680048917 0xda002c48f0009 0x12c408040378942 0x12862598100891f)) (q (w 0x402258c4b50201 0x135c0e64101896e 0x94e27e8252839b 0x73223ac57308e9) (w 0x152401b41cd8aca 0x12ce2ae8522806f 0x12fa25ac55d0975 0x157c24544b78aba))) (q (q (w 0x12862af84a08917 0x1232129c55f04a5 0x154c258448d8aa6 0x12ee2a984fe8963) (w 0x144a002c5430009 0x147c24844bf8a3e 0x135e28f85008923 0x1b8a249c4ef0925)) (q (w 0x11fc12144ef85ce 0x13f60ee81c08487 0x91227fc49f0c21 0x52410745018432) (w 0x147e04482130a27 0xfea291c49f09e1 0x124426a45438c26 0x152617286ce89ab)))) (q (q (q (w 0x154e21082e70849 0x11e22aec50b055d 0x10e437d455f87c6 0x15ce11b824e8acb) (w 0x922308c4450845 0x124c28a46cf8a46 0x1c3e11784708dc7 0xcc22a1c3c70a85)) (q (w 0x1b1a388c0c10586 0x3aa289c1bb0a26 0x93a363c5710936 0x148c1224713842a) (w 0x1c5e0a683c28e2b 0x3238cc0970605 0x109c209471b803a 0x14c626b85308e3b))) (q (q (w 0x104a38fc4930a65 0x8ac12747218a96 0x10f423547238336 0x1c9e1ea84068e4b) (w 0x11aa394c01f0609 0xd2c12d472b8882 0x12542a0472d8692 0x1b2e17486ca8e5f)) (q (w 0xf3222ec3c708b9 0xe5c1bd43cd8a7e 0x101a398c26507c6 0xeea399c4090502) (w 0x107a39ac3e706b6 0xeea21dc43b059e 0x18ba1e9c3d3051e 0x5241de462f87c2))))))) (q (q (q (q (q (q (w 0x1ce61a7855e8e6f 0x117239dc34f08f1 0x34c357445d8852 0x1cfe1f384788e7b) (w 0x1d061c1827d06f9 0x83a3a1c22f0421 0x714109474581aa 0x9fc142862e8e8f)) (q (w 0x2cc057800c8e93 0x236048808c8e97 0x147a048c21b0acd 0x4f4108451f8116) (w 0xf2c1fb474d8456 0xa1c19943cb8566 0x22414b83328e9f 0xb6e35c82db0016))) (q (q (w 0xd061a2834104b5 0x47a1a2c7170775 0xf642354025804a 0xb0c143868e8777) (w 0xdea347c3310666 0x782012c37d004a 0xc4412d41c7838e 0xc6c12d437b862a)) (q (w 0xa942d3431b863a 0xe6c35e431d85d2 0x86c12245a784ae 0x840ef811e8d7b) (w 0x11c238bc30306fe 0x99438b47518476 0xf5c11984708e2f 0x84404381c48ea7)))) (q (q (q (w 0x104a3abc20d0eab 0x1b1a3acc56d0a9a 0x8f4238475b8182 0x8323afc3d70ebb) (w 0x10923b0c1bb027a 0x674206476385b2 0x3aa1eec3dd0ecb 0xa8c19747678132)) (q (w 0xd0c37e47698552 0xd3c3b4837a8ed7 0xa9412d476985a6 0xdec3b4876a8edb) (w 0x1dae11282448ed3 0x1ba3b7c2250929 0xf6c23647718096 0x96c1ec86fc8ee7))) (q (q (w 0x1dde16886930eeb 0x11b23bcc0070171 0x79c012477b87ae 0x1a4c392825a8efb) (w 0x1dfe27784728e4b 0x1252230c42908c1 0x4241b54781830e 0x2a40774783871a)) (q (w 0x1e1e0cc824e8f0b 0x96a21cc439083d 0x1d261e887490d96 0x1df23c4c4d30365) (w 0xeba3bec477072a 0xf64395478b8262 0x2740eb472b84b2 0x11ac18e84568f1b))))) (q (q (q (q (w 0x1e4604c86dc8f1f 0x75a3c9c49d0401 0xf6c206479589c6 0x54c23647978336) (w 0x1e6e09f82108f33 0x59a3cec12902cd 0x32c24944c38986 0x5e4247479f8192)) (q (w 0x1e8e10b82448f43 0x8423d2c1790201 0xb8c20f47a781aa 0x19c0b947a985d6) (w 0x1eb60c881708f57 0x1ebe0b9814702e9 0x15ca324c09b0c91 0x21c10647b18332))) (q (q (w 0x53c20447b38422 0x19e427286ac8f6b 0x1a4c19844e58442 0x1ee60c886708f6f) (w 0x1826358812d0c11 0xb023ddc3a90bcd 0xba419847bd853e 0xb943b642e984b6)) (q (w 0x1092172c3370666 0x9ec137476d8382 0xb54137c3050602 0x1efe169842485ab) (w 0x1d1a3b6c2d30ed9 0x1b4c17447c1827e 0x1f0e0a6840685d3 0x177a3e2c11f0705)))) (q (q (q (w 0x1f262e087c7825a 0x96a32cc65903fd 0x182c2f247cb84ca 0x43c08386808f9b) (w 0x1f460c185768f9f 0x5923e9c54b082d 0x6b40e947d5899a 0xa1413e83028faf)) (q (w 0xee61dc87068fb3 0x1c1e00e801f0705 0xc14180826505d1 0x1f6e228846a85d3) (w 0x1b9a3eec10d0bb9 0x87c0fe46e78562 0x40c35d421f8342 0x1f7e1e3845e8d77))) (q (q (w 0x1012022c0450d01 0x8141e047e18736 0xc9e235846d064e 0xcca1e0c4690d31) (w 0x11e234cc3c308ee 0x1a621d8c3b10656 0xf061e0846f040e 0x81423c832108dd)) (q (w 0xc9c1d883c10766 0x108420f808b0382 0xa8c1e14205886e 0x9841564327877a) (w 0xf0615c83fc8767 0x16ca34cc0630ce9 0x31c2d147dd8fba 0x31c2cf47e38b8e)))))) (q (q (q (q (q (w 0xf841ea83bc8fcb 0x1fa605486dc8fcf 0xf0c1de83b1083d 0x107c04581c1027a) (w 0xb4c20f43b18842 0x16cc3f485d88787 0xfa41e185a900c6 0xec6210819f0762)) (q (w 0x86c353c6a708e9 0x1fb61ef86b88fd7 0x1c6a3f7c4770d71 0xe60b8816f0072) (w 0x4dc38dc2110f66 0x11b417684408fe3 0x7823fac4710fe7 0x1112058c1190162))) (q (q (w 0x5ba3fbc4210aa6 0x1d0413647f987ca 0x1ff61ad83828ff7 0x8cc1eb87f30ea5) (w 0x1ffe11987568fe7 0x11c2345c68b0881 0x18ac1768801829a 0x1ee61f287b89007)) (q (w 0xfa409c83d70779 0x4dc34f8210900b 0x10fe345843e900f 0xe7a345c67f0841) (w 0xb5c13747d98fb2 0xcdc36982969013 0x202e1f38380852f 0xd72406c1c5041d)))) (q (q (q (w 0x11b2407c3e107c6 0xd4c2da4811886e 0x205601e86ae9027 0x11c240bc06702d9) (w 0x5240a688198d26 0x1fc61f487f09037 0xb0240ec15702a6 0x5ba40fc25704b2)) (q (w 0x208623b814d02a6 0x1aa23d3c2350f4d 0xf8c20346a987c6 0x1a4c2354823872a) (w 0x209e1a380fa904b 0xe7a020c04101b5 0x36e204840d07c6 0x1a4a1cfc69308dd))) (q (q (w 0xaf412d4829857a 0x142628483689057 0xba2416c12d0755 0x18e40b442e9869e) (w 0x197e32f85e6905f 0x15ba31fc63f0b95 0xe82307c3530c1e 0xc2c2c748318502)) (q (w 0x20ce2ec85e50617 0x20d617f827d0de9 0x11e201dc03b02dd 0xd3c181483787d2) (w 0x189e0a186269073 0x11e201dc03b02e5 0x18d42b7483b87d6 0x17f61a785fc907b))))) (q (q (q (q (w 0x14a21e9c3e107a5 0xc2c2ec452987c6 0xf7615d83dc8617 0x1182358c47d0d61) (w 0x11f4356446188f6 0x1dae23d876a8d5b 0x1392313c3e90c4d 0xfa43f744e588fa)) (q (w 0x1b6623d86d88fdf 0x11721e5c47d0795 0x2c3e0445d8902 0x20fe242861a8f83) (w 0x1faa048c47f0121 0x11f430447eb88fe 0x1ca600d87288c13 0xdaa420c119038d))) (q (q (w 0x5340b7484386a6 0x211e130836c908b 0x2126027810302e5 0x212e1f2811b0ce1) (w 0xdf61be87410741 0x17ca1d0c2b90af5 0xe0a426c5e9070e 0xb9c18047fb8ff6)) (q (w 0x76e0ed820c909f 0x1fda428c083041d 0xf6c23848538376 0xf6c21f877290ab) (w 0x21660a6820c90af 0x5b242dc04d02b5 0xb9c22141db83b6 0x110e21485ba85cf)))) (q (q (q (w 0x8a42ec3870895 0x30c249485f85a6 0x35419940c3818a 0x218606c8212818b) (w 0x842431c2950e11 0x33c10548658462 0xd3c18240cf845a 0x13bc194846e8417)) (q (w 0xc1413d86b490cf 0x18643f946b58602 0xc7a3f9c22b027a 0xae4358486984f6) (w 0x11bc194841e90d7 0x21be0a987f490db 0x118623d856308c1 0x1aba2b1c1ad03a9))) (q (q (w 0x1eca357c03f0086 0xf6440c4871826e 0x1334311487384b6 0x10542a684a890eb) (w 0x13a609684e890ef 0x43441686a503a5 0x92352c1ad06a6 0x8bc106487987c6)) (q (w 0xa6c170853090f7 0x105413a81270726 0xdac1b783af0832 0xd4c09686a502ca) (w 0x137c29c852b062e 0x6b40e984db0a96 0xf843464531821a 0x1a961ca88788d1b)))))))) (q (q (q (q (q (q (q (w 0x163605480990b19 0x10341278829104d 0x66c0f4846d08a6 0x16da413c3db0472) (w 0x101a414c5ad025a 0x209c238487d88a6 0x16c2413c3db0472 0x16262c685890136)) (q (w 0x19ba2c6c10d0fad 0xa1c1d645b1821a 0x1f5423a487f878a 0x16ec08685ec8fab) (w 0x21d643a84749103 0xb4c36986b50661 0xa142fe4883869e 0x9fc2fe427d84fa))) (q (q (w 0x11f42b7488584f2 0x222603182ae910f 0x2a40eb488b84c2 0x1d9e0638766911b) (w 0x762447c181048d 0x18c07748918356 0x225604c858e9127 0x176244bc34f0bb1)) (q (w 0x226e1a788998152 0x15d62d585750ba1 0x18622d5c3c71059 0x150a44ec22b0276) (w 0x20822a1c47d0572 0x14941ab489f8236 0x45600a81149143 0x9b2451c14302e1)))) (q (q (q (w 0x9b63a083830e0e 0x121a1c1c5390755 0x12c41e647418196 0x22960a68822879b) (w 0x229e1e38383110d 0x1c523c9c79308e9 0x1592454c47f0436 0x6241e048ab860e)) (q (w 0x22b607a85728783 0x22b2457c3e508f1 0x18f407848ad831a 0x121a459c2011163) (w 0x1ccc39648b5814a 0x1a4a45bc3db08e2 0x482234c4690e66 0xb8421a4121803a))) (q (q (w 0x22e625a848e886b 0x39a45dc0c703fd 0x10dc237415982b2 0x22fe2328456917b) (w 0x19de1cd86770e66 0x2172460c0c70e19 0x12bc386485d8902 0x20b2462c0c71187)) (q (w 0x9d41c948c786a2 0x762464c36b06de 0x1d02465c16b01d2 0x22c410147418192) (w 0x4143a0848e9163 0x148410f88cb0216 0x11d424e84e3099a 0x22d604f88b4843f))))) (q (q (q (q (w 0x1a9a466c35906d5 0x10d420c46a7825a 0x1b6c3544435882a 0x22c0e046a987c6) (w 0x1dee11c877a919f 0x15e02e80570921 0x23461e883e10811 0xdfe405836106fd)) (q (w 0xefa469c61d02cd 0x20aa46ac14702a6 0x4b40fe482b8576 0x2366399881891af) (w 0x211246dc3d30e49 0x5dc36748dd8206 0x186e291861a91bf 0xf3a397c72f079d))) (q (q (w 0xaf420548e18536 0x6042b348e3872e 0x239e15d872491cb 0x1254474c5331191) (w 0x1d8e0de876291d7 0x83a0dbc4d5036d 0x35443244d58eb6 0x52c073475b826e)) (q (w 0x3fc06a823110ca 0x128c06640bd817a 0x18740b540cd891a 0x534108414b81de) (w 0x148e29186e08947 0x179c2e5859f0c7e 0x2f605e80f30c3b 0x40c0b181730b51)))) (q (q (q (w 0x6da432c177009e 0x61412441b780f6 0x2a437786f691db 0x23be13084ec8ddf) (w 0x201c2d448f18ab2 0x55c0a7882291e7 0x23de019816a91eb 0x16a247cc0530ce9)) (q (w 0x18c47948fb8d32 0x1bbc3f480c1009e 0x135247ec5b3033e 0x23f40f4824b0cbe) (w 0x78c05e85b30152 0x13c433d40bd817a 0x1d6c2d484d5893e 0x18742e580f30af6))) (q (q (w 0x78c47e475b8c7e 0x23fe23e85e091fb 0xc9447e824b041d 0x5c205ec0bd0eb6) (w 0x4f43f3475b831e 0x23f604d88928fcf 0x105a326c10d0c99 0x8cc42c469d8d3a)) (q (w 0x1e763ce820c90b3 0x1e9c1a382351001 0x1d560a687549203 0x240e08682610c1d) (w 0x24162388325041d 0x1a22251c2330945 0x2362483c17f00aa 0x8cc2518211028e)))))) (q (q (q (q (q (w 0x8cc42a490988ee 0x178448483251217 0xedc35b490d890a 0x128c3fa40438086) (w 0xede119820f0376 0x1ccc20482a50581 0x128e23b88d8854b 0xeca35bc83d0555)) (q (w 0x18fa417c10d105e 0xf643ed490f90aa 0x234439987bc8fb7 0x234623b83d1077e) (w 0x22323aac75510b1 0x12c072485989c6 0x244e1a080e49223 0x11c248ac21502b5))) (q (q (w 0xd2e11e834b07be 0x12ac0cf83170f39 0x1e7605487850dba 0x2a434c890d0c7d) (w 0x79c2ec85a90b66 0x12d408b490d8bca 0x1dac0b5888b0f42 0x3342f38033006a)) (q (w 0x18c0f980dd1202 0x187206ec5a902f2 0x1b3c06080dd076e 0x13dc26685b301da) (w 0x29c050849b0a1a 0x1a642b884751136 0x120c22385a900c6 0x239206ec5d9121a)))) (q (q (q (w 0x5dc12043b7890a 0x1a4c2cf86770432 0x177a120c477068e 0x178c09684370d22) (w 0x167c06386a11166 0x9044878215047a 0x12942f084e709e2 0x18fc3318485094e)) (q (w 0x2a403186990f0a 0x1e8c24742418b66 0x13dc05380ed0e82 0x11d434c81790936) (w 0x18c33186cf0ae2 0x3742e0824103ce 0x146206ec5a90bb2 0xd3c06e4241835a))) (q (q (w 0x9b623b826c81bb 0x1cda28cc10d108d 0x233c210461d88ee 0x55c1de4421883e) (w 0xcd616183348cef 0x11c206ec0dd0b95 0x43442146918646 0x177448188968d43)) (q (w 0x1cde2ef85b30bc6 0x1d5611787550fe9 0x17742e084970b19 0x1e8e2b685b30bc6) (w 0x1984423c23910ad 0x7a43aa87a31117 0x16a23aac5a901ba 0x7a432f47378e6e))))) (q (q (q (q (w 0x1cde06e87550e6e 0x1a623aac0a90ac5 0x1e8e2d485b31136 0x22c2459c23b10ad) (w 0x18c459859f018e 0x4b40f486611136 0x1782458c5e3035a 0x179c32f847d0efa)) (q (w 0x16cc2e088b10efb 0xd842d480dd0bbe 0x1982458c7a30e6e 0x1df411781e910ae) (w 0xd8439b87a31162 0xc94364473781ba 0x8bc1278643028e 0xf6c152890a8c87))) (q (q (w 0x3b2152c4770336 0x3e4127477d8c2a 0xa96117819b054a 0x1e8e2e3812d0be1) (w 0xe141b383810bd1 0x1e8c1fd83fd074a 0x40c15582ad04ba 0x133431a816902ce)) (q (w 0x127c23a856f0a8a 0x31c3c9436788ee 0x15cc32f82150b3e 0xe962e081e9049e) (w 0x170409686690336 0x1b0c145803687f7 0x6ac0bd810b008a 0x80c0b3816b043a)))) (q (q (q (w 0x12ac27383170402 0x18c06380ed094e 0x3d407c859f0af6 0x19841b34037825a) (w 0x15ec1d0881100aa 0x5dc11c819902a6 0x177c2e08037095a 0x15430440458bc2)) (q (w 0x5dc0cc857b0742 0x178402285e7074a 0x1704096803707f6 0x177c39b85a901ba) (w 0x17fc2a140378b66 0x150c2bd40458af6 0x8ac12781770332 0x190c2f387230bc2))) (q (q (w 0x5ee01b85df01ba 0x17fc1a7879d0bb1 0x16cc11782a50bc2 0x5ec07c8063006e) (w 0x225a152c5a901ba 0xdc0bd82a5017a 0x1f442e3403788ee 0x3d4460859e82f7)) (q (w 0x3740f18036854b 0x2344399881a806f 0xf4433480f9049a 0x1cd42f1436788ee) (w 0xaac22582870852 0x18d42aa82b1070a 0x127c20484070ce2 0x18c0cd83d50ade))))))) (q (q (q (q (q (q (w 0xd9c32f85e70bca 0x7a42d4803708ee 0xa415f436781ba 0xa6038806f053e) (w 0xd7c19582570c21 0x20c414f880b057e 0x6400f81c100e6 0xf40348009003a)) (q (w 0x5542a3861d0052 0x3e4127823902ae 0x7a41b3803708ee 0x23142bd401981ba) (w 0x8dc00fc5c10b3e 0x3d400f40298cc2 0x198400c8029049e 0x6606e81e906ce))) (q (q (w 0xa1c2f083a10d6d 0x640cc806311aa 0x11dc0f483670cc2 0x6606e85a9006e) (w 0x235412780bd0bb1 0xd3c192832d0ea6 0xdc23b822b0e9a 0x5aa00cc01901ba)) (q (w 0x78c00c401f8992 0x8ac3c3401981ba 0xde13085ea8053 0x24a01ec3db0945) (w 0x1a607180e505de 0x1d82039c2610c91 0x6c36240bd8456 0x37641388468037)))) (q (q (q (w 0x1ae2071c7a90e01 0x396222825905da 0x1ec215fc3790609 0xddc1ae42ed81ee) (w 0xbbe36281e510a6 0xcae05a80b70019 0x71c0f0808b05d1 0x71e0e381e1010e)) (q (w 0x66c20683f91031 0x209c3ec823907b6 0x1c3a174c47907c6 0x127c22743678652) (w 0xdd421d831e86ef 0x9ee180830504f6 0xc7e18088690609 0x11e21bcc38706ed))) (q (q (w 0x10fc3bd43a587da 0x11021fdc23907ae 0xfb221fc697109e 0x1ad423740bd817a) (w 0xd74429443f887e 0x83c0a68366889f 0x8bc0dd86190dae 0x128e21487de86cf)) (q (w 0x59a256c3c70ad5 0xee43d444c98c52 0xee6169885f063e 0x39616980e50785) (w 0x1bc03882830055 0x1be11b86668057 0x15d2038c34f10bd 0xf8c471423782ba))))) (q (q (q (q (w 0xf0624283c08a87 0x1b3a2a3c08510a1 0x8f445b45758906 0xb4c1dc826e8c13) (w 0x18461e385de8773 0x19d404d81e30b1d 0x18a62ec80630c3b 0x8bc3fa814d0e85)) (q (w 0x177c39f85dc8c6b 0x192606387028c87 0x33a333c09b0dd5 0x180c1bb40cf8372) (w 0x51c12746978616 0x1b1611786190d6f 0x3ea36bc1b90019 0x36406a800d00ce))) (q (q (w 0x4dc43881db0422 0x46c1f5837c83b7 0x1c0e00287888e03 0x18a439ac8af0b51) (w 0x1d4e1f483bc8e6f 0x17822b9c18d0ae5 0x1a5e0f185e50d2e 0x1e1e31485a91076)) (q (w 0x1e1a227c705089d 0x17fc2f047378e6e 0x179c25185de8f0f 0x13fa251c5e30bc2) (w 0x17942f384290c06 0x1c6227fc5e30bc2 0x41c320471984ba 0x67c3df43c98792)))) (q (q (q (w 0x1cda320c2210d4e 0x39627f835d01ca 0x125429281071199 0x112c218850309ae) (w 0x126429585550796 0x221c24f830f061a 0x17742c7860306f2 0x16a420781e30746)) (q (w 0x178407284ff106e 0x1252072c5e50bce 0x140c1c784a30452 0xc3419d85450ac2) (w 0x1b64256849f061e 0x178c2c783c70852 0x1c32083c5df0b3e 0x78c08342298182))) (q (q (w 0x39439f85a90bce 0x1cfc1b087010bc2 0x2274006410781ca 0x11e417780b7016a) (w 0xb4c19742ef8e7e 0x13a419c82870677 0x88406383c709ca 0xe3e2cf85c10bbe)) (q (w 0x16a2110c2211175 0x41c39f82ef071e 0x179c2f0873701ca 0x1782083c0e51076) (w 0x179c022c5df008a 0x35403442ef81ee 0x78c0a88147019e 0x8b439f82ef049e)))))) (q (q (q (q (q (w 0x21d2034c10701ca 0x17d42e485850306 0x16a403185e1008a 0xbb4072873f00d2) (w 0x1794072883b020e 0x1a604b8698808b 0xb0c36c83070602 0x10a41a9854b0826)) (q (w 0x17742f185df0de2 0x1cdc38285e70b52 0x1142af85e5008a 0x167c32085de819f) (w 0x16a41ae85c10bce 0x11422787370e0a 0x30444140e5819e 0x19d424d809701da))) (q (q (w 0x3dc2bd80510ae2 0x1cdc06785a901ca 0x33c03780e4819f 0xc08b406f808a) (w 0xe25081b5097a 0x22bc022855f00dd 0x18a42d44045808a 0x774433843e80df)) (q (w 0x1fd41ef814d10f6 0x114037822f0c6a 0x33c05e8478819f 0x3961178856817b) (w 0x394382835d06cd 0x76a05ec045017a 0x114117824d03c6 0x21bc12740e5817a)))) (q (q (q (w 0x396022822f01ca 0x2f407281370c31 0x1a6a05ec045045e 0x17042ef86230332) (w 0xf22072c4cd02ee 0xc3c416836b085a 0xde41a9844b061a 0x17942c785df0c06)) (q (w 0x17042f085e30bba 0x15642ab86f10d46 0x2f42d481e30ada 0xee2083c04507f6) (w 0x156c30a80ef012e 0x18c3bd84270896 0x78c2f085e50c06 0x11e42d48629074a))) (q (q (w 0x1772083c045020e 0x5462f085e506f2 0x167c06083470d1d 0xc0c04b86eb0d8e) (w 0x152c2ac836904ba 0x1bc42b6849b0d46 0x180c2f183530ae2 0xc1c2e085dd0bbe)) (q (w 0x41c34b883702a2 0xdba05ec0bd008a 0xb0c12e84190d76 0xc020ccc3010606) (w 0x2f416987bf03ba 0x41c34b883706ba 0x2f62f08151060e 0x114314806905d1))))) (q (q (q (q (w 0x2f445785a9017a 0xcac20d830480d3 0x18ac037836706ea 0x6ec30c820f007e) (w 0x1a41178479019e 0x40c0e3403f808a 0x18c34c816b012e 0x17040968475099a)) (q (w 0x874001406f8b52 0x167c06382010406 0x59c0be85ff01ee 0x129c25584e7062e) (w 0x9ec04b80ef0296 0x11e40f1806305a6 0x1704096806f081e 0x16a431485e10c86))) (q (q (w 0x1a41b181cf007e 0x1b144374003808a 0x93a01fc22f049e 0x16a411c847501ca) (w 0x1a439f8003007e 0x157c034883b008a 0xe440a400380d2 0x228a01cc6af02e2)) (q (w 0x2d416a403f80ca 0x1961198210808b 0x192034c13f10c1 0x83a037c0d90276) (w 0x35c00640bd8dae 0x1bb2072c0d9019f 0xcc2083c3e90286 0x3f40154151868e)))) (q (q (q (w 0xfe1f4803e8057 0x17342e9860f0b9d 0x1a340a4885681fb 0x71e1ea87b8836b) (w 0x2f20edc1490d19 0x36400640bd8f36 0x21c04484248403 0x22609b8174810f)) (q (w 0xea10ec291065d 0x87435c422d8206 0x9360d181d2843b 0x96612c82d10d71) (w 0x17e2040c0810125 0x16ba049c48108f6 0x9ee03185cd0b62 0xa4623d847d0bed))) (q (q (w 0x13f200fc10d003d 0x24c2fd42d5810a 0xba630885e08127 0x3aa133c2670c41) (w 0xf8439942ed8c8a 0x1f1c2d442ef87a2 0x24e1488092861b 0x18c2e6801f0b5d)) (q (w 0x47608e87aa8523 0x16e2174c2e90bcd 0x179a187c5eb021a 0x1914449432b91fe) (w 0x20621bac09906cf 0x2242d4437987a2 0xe3e0b885a88113 0x1dd21d2c4dd05f5))))))))) (q (q (q (q (q (q (q (q (w 0xaba1dcc4370c66 0xbf21e4c2610a12 0x8bc3ab43cb8c8e 0x10c602980ee87f7) (w 0xab221fc721094d 0xce4356444f8e32 0x128e32e82ac8903 0xdec255c34f0601)) (q (w 0x135e06380ec895b 0x1eb2022c34f0089 0x234c07744e587ca 0x13ea27ec05109d3) (w 0x1b9227dc2df00fa 0xf6c3da44ff87c6 0x149621e86fa8a13 0xcf22adc61501dd))) (q (q (w 0x4b4290433d8a3a 0x12a424b888c8a3b 0x23540a786908b0b 0x12022d8c47707ae) (w 0x1ccc4124481842a 0x53c40c45ff829e 0x198c23b84090fc2 0x172c24285e10c7e)) (q (w 0x167c32485c08c23 0x1774304823304c2 0xe6c1ca84031032 0x178431f866308ee) (w 0x176430882b1090a 0x13a2304c5cb0af6 0x242404d85c1025a 0x642ef83250b1e)))) (q (q (q (w 0x6442d884710b52 0x18242038177029e 0x18fc23b857b00a6 0x172c2ec84850bc2) (w 0x182615e88e6864b 0x10f4415834f0649 0x18fc30884850bc2 0x11a2192c5cb0cc6)) (q (w 0x17fc2364469829e 0x172c24285e1064a 0x222192c63f08ee 0x22623b804f00c6) (w 0x17fe0d680c70ddd 0x172c24283db0bc1 0x17ca192c63f064a 0x1f0c272461186a6))) (q (q (w 0x128c21846218322 0x12142e544a380a6 0x14c42d946298bc2 0x18ce2ee85df0bc6) (w 0x18d631f823308d9 0x17741d583530bc5 0x19062e085df025a 0x11e2321c53d079d)) (q (w 0xb1c38f4647864a 0xbdc092805b0022 0x145c2ac862302ca 0x190429d8537099a) (w 0xfbc3318447025a 0x178c1a981f30c52 0x4962ee82610bbe 0x59621b846505b5))))) (q (q (q (q (w 0xb1e31483db0c7d 0x67c060887701d9 0x198c22a86348c83 0x53c4084635858e) (w 0x5dc31a85c1024a 0xc542ec82c7081a 0xc1c31f8271050a 0x16a41f083e30cc6)) (q (w 0x496314864707ca 0x115431f86930dbd 0x11aa092c1250cc6 0x103422882850ca6) (w 0xf1436586290cc6 0x11b2138c63f024a 0x9c422a863f029e 0x4963318125078a))) (q (q (w 0x49431483ff0c8d 0xb8c3a486b884e3 0xc94142c82b0576 0x49418e86290c7e) (w 0x104c3be854e8577 0xb0c060842706a6 0xcbc172846b0bbe 0xa9c3de832507a6)) (q (w 0x207c3ba85e30582 0xb1e331863f0c52 0xa9c41185dd06be 0xaec40f82c10eea) (w 0x18a4331863f04e2 0x9c6092827f063a 0xc9413882850d35 0x49418e86290c7e)))) (q (q (q (w 0xa160c8862884e3 0xa9c14287db080d 0x16a41f282bb0582 0x49418e827f04e2) (w 0x49631f86630c52 0xd72138c63902d5 0x26c251428586e2 0x25604a80be8577)) (q (w 0x1bec05fc83508ad 0x16a434d82c68583 0x1774206840707ca 0x11c447a814f06be) (w 0x15a412a834307ba 0xb8e31f8663024a 0xaaa172c46708ad 0x1edc14380c10a16))) (q (q (w 0x18c39a431d865e 0x10321b8c629064a 0xe6c0ce83dd917e 0x198c1a1833f04b6) (w 0x114631f81250c52 0xfbc3ab86330b81 0x11ae33184470c52 0x6642ce88fd0b0d)) (q (w 0x31c2a585590936 0x131426384cb012e 0x4b431184fd0992 0xd4c1b88125064a) (w 0x83432082108333 0x11ac0f381990b82 0xb940a38773084e 0x16a42af85dd06a6)))))) (q (q (q (q (q (w 0x178c1a38371064a 0x5dc2b4862f0bbe 0xcfc12d839b07ba 0x49431486630686) (w 0x66631f84510af6 0x6641f288bf0fc1 0xd0c19f825b0736 0x18fc33181250c52)) (q (w 0x2a41fc85d88333 0xc940868367012e 0xaee13082ba85cb 0x25c161843f0861) (w 0xaec2ec830305fe 0xb942d981e70b1e 0xf942ee85a906a6 0xbbc20388230bbe))) (q (q (w 0x18fc2b485e3064a 0x15ec22b842704f2 0x18a41cd82b1057a 0x11e215dc1250cc6) (w 0x115c23282bb07fe 0xcfc12d839b0332 0x18a409283250686 0xb6a0ccc63f0cc6)) (q (w 0x95412b83b90e0a 0x198c0cc863f064a 0x96a16dc629024a 0x115c21e83db05c6) (w 0x18a409286630c7e 0xd7c30482c685c7 0xb8c1ca84010bba 0x18a416d831d0eee)))) (q (q (q (w 0x66419283710cc6 0xb1e17982b10c7e 0x14a431783d902c9 0x59637d8525072a) (w 0x1edc14380c10ab9 0xf4446d42e5865e 0x185406080ec863b 0xda4143852d0666)) (q (w 0xc742ef83530792 0xb943bb85e306be 0x98416d82e3070a 0xbcc16381650bba) (w 0xdc43318629024a 0x59631f8199064a 0xb3412d84530775 0x6641718395106a))) (q (q (w 0xc943318629024a 0xaec20641258c7e 0xe6c1ed8471029e 0x18fc3318629024a) (w 0x4960b285d90332 0x172c2e085010b3d 0x15342b64165824a 0x4e43ad4199882a)) (q (w 0x11dc0c681728577 0xb6e26e82fc858f 0x19da171c7d30de1 0x5ba172c4770272) (w 0x252179c40306e6 0x1c6a04ac25704fe 0x9fe09b822b031a 0x1bca17ec5390add))))) (q (q (q (q (w 0xc761e3847d093e 0x60441f80630985 0xd9e09b85a8864b 0x4860b8812102dd) (w 0x186a1b8c08b0389 0x3e40144373890a 0x54c40887568773 0xeee1f2812082a7)) (q (w 0x2521e4c1250d9d 0x109204ac28301fe 0x103207fc20f0652 0x12bc07642839056) (w 0xad4159850287b3 0x9841d285708567 0xe96214856a856b 0x10619780410661))) (q (q (w 0x46405e87b30401 0x80409f80ce8403 0x33e1198119017a 0x49406785230bf1) (w 0x8c42d1822b0ba2 0x33c08c80bc819f 0x4940f28092819f 0x46407280ce8127)) (q (w 0x17440928244819f 0x8060a7816e81cb 0x13c407281e50005 0x80423b8215093e) (w 0x494117809281cb 0x4fc067809381ca 0x1c06c80bc81cb 0x11dc13f400781ca)))) (q (q (q (w 0x2f43308002817b 0x8a42c040bd83ca 0x5b410a80670422 0x126c3678177048a) (w 0x49423a84f70ae2 0x3409b80bd0ba2 0x78406780070372 0x24c1064007819e)) (q (w 0x1c0ef81dd026e 0x24e09286f0800f 0x197a05ec2fd075d 0x1482067c1251116) (w 0x85c24740e5835a 0x13e407488b503fe 0x49423a849d0d86 0x8fc1e4413f847e))) (q (q (w 0x35c28f82968373 0xd1c06241df8016 0x78612a8266818b 0x1e120ffc0510cdd) (w 0x662100c0a90796 0x1cc2c7419986a6 0x1772039c5dd0bb2 0x5741f642298cda)) (q (w 0xdec18d80ba84ab 0x99e09285708177 0xbf62fc81810bad 0xcbe449865d1111) (w 0x1762198c3a10bc1 0xebe1a786990136 0x1cea0a0c1410ea5 0x53442543c988ee))))))) (q (q (q (q (q (q (w 0xc2a1e5c2c702e2 0x179430183770792 0x176404d86748617 0x46c163804f069e) (w 0x17840f1858f0616 0xf2a163c1e50cc2 0xf2185c18d08ee 0x187401ec65f0472)) (q (w 0x13c0c6834f0bb2 0xb1e0f282c70616 0x16a400c83af0b1d 0xc2e16381e50cc2) (w 0x18540cd803d08e9 0x642c7830b11fa 0x16a40f2834f0bb2 0xc342e0403d858e))) (q (q (w 0xab615c82ac858f 0xfac3fd87070f5d 0x10dc3cc42b98236 0xc3632f80028617) (w 0x8cc1ed80ff08e1 0x49438a40ff8376 0x6e00e801a875f 0x173c2e681990ba5)) (q (w 0xa8c238401d824a 0xa8e1a1872a8333 0xe7e12b843d073d 0x5fc2f882830afd) (w 0x4642d442838302 0xb4c15f835c8793 0x8d43a242bf8f7e 0xcee1a7833a8797)))) (q (q (q (w 0x1121eec437083d 0x11fc35e40458012 0xffe242888e87f3 0x49208ec3eb0239) (w 0x120c47644018cd2 0x50640e81408807 0xa0a179c3e305e5 0x494123428382ee)) (q (w 0x49407e4247847e 0xe9623d83a481fb 0xe221fc47f08c5 0x49447d400b8016) (w 0xa4609282908073 0x16a2038c31900e1 0x14c100445180c6 0x20ec2d4420184c2))) (q (q (w 0xb400881b688c7 0x1bdc446870b0446 0x185427182450f0a 0x1efc2ec401189ee) (w 0xbfe20d82fe836f 0x198442a824b0801 0x106e01e80028803 0xf418644018802)) (q (w 0xf445744018802 0x12c4267818a88d7 0x1fcc1ae80fe8317 0x106a07fc22f10ae) (w 0x3fc186441b8cc2 0x3fe20d803d0abe 0xbdc28d86150ccd 0xb0c2ec883304c2))))) (q (q (q (q (w 0x11b62c784250f7e 0xc7c419806300e5 0x167c23684ef03ba 0x17042d485dd068e) (w 0x33c2a482390ee6 0x1c14200855f06ba 0xc0f1846b01fe 0xe20d803d061a)) (q (w 0xf60c6869f049d 0x13e2001c1e50005 0x1ce2d9858f0132 0x1092067c1390241) (w 0x188207fc2d7037e 0x26436341bf88ee 0x1bf20eec5b30b1e 0x112a0f1c8bd02ae))) (q (q (w 0x19842f085e50c06 0x163c044879083cb 0xc942f040898b66 0xc361d082aa85af) (w 0x15ea01fc18f007d 0x89c2e4431f8862 0xbda192c66b0b32 0xa5439e42f784c2)) (q (w 0xe8618c8300852b 0x9e03380270ee1 0x19e02a8183105d 0x60e13083530df1) (w 0x11dc0278063071d 0x12a424b8562871f 0x15e411b886a8803 0xd3c40442378ba2)))) (q (q (q (w 0x103c2d3441b8012 0x11b635b821088d7 0x4ae095805b003d 0x13fa051c0a31121) (w 0x170a153c823054e 0x16da23dc5c506a6 0x1bbc2d9447d9026 0x120e096861688ff)) (q (w 0xaba1c9c5330725 0xe9c47844858a1a 0x20f4157801f0ada 0xf9c3fe44a384c2) (w 0x12c62608134895f 0x130e1a782d30e51 0x1a82264c49b04cd 0x184c1fe44cb870e))) (q (q (w 0x15543e685dc87fb 0x8a43dd44cf893e 0x1682277c5e10bbe 0xbe2113c5ef044e) (w 0x2442042f989ba 0x9140bb89148a03 0x38c011450b8492 0x185c02b88a081c7)) (q (w 0xd5a28dc12d0c46 0x4042598057003e 0x16ac28d817d091e 0xbfc3984357825a) (w 0xd3c374825b04f2 0xdec2b286fb07c6 0x1bd213cc395054e 0xd3c12b8311059e)))))) (q (q (q (q (q (w 0xb3e1a7870484af 0x135a17fc0a90295 0xbbc1bc43118c7a 0x123e1f288d886f3) (w 0xeba0acc2f102b1 0x2b40f842f1847e 0x172a0f8c003001a 0xa1c0fd43af8006)) (q (w 0x5441a382c30666 0xccc240821083f7 0xea41d582870252 0xb1420c43a9878e) (w 0x14fc24384bb0352 0xfcc1e7872f0a7a 0x9d40188013024e 0x1334421816b0faa))) (q (q (w 0x152c2b7852b08ea 0xd4c05e829b0de2 0x6a6214831c8027 0x10c20c4c1890121) (w 0x231a162c053089e 0x12bc2f1431d878a 0x81610285e2879f 0x6b43eb815f03f9)) (q (w 0x87e096821e83fb 0x6b40d081ab06ad 0x15bc10f84cd0a72 0x1efc2f1435788ea) (w 0x39438882e287e7 0xca41ee444f835a 0x10743554481917a 0x1fb4387441d8652)))) (q (q (q (w 0x11941a1885a895f 0x107420f80d9095e 0x12040f783b901ea 0x19fc09b86c9041a) (w 0x1fc4127800308ee 0x3d60c6827f045e 0xc07a81370ffd 0xc04481de81eb)) (q (w 0x5343fa81e9027a 0x2408f84b9033e 0xc11787ff101a 0x9a4006408981ea) (w 0x40c06b869306fe 0x16a409480630296 0x241423c83ed0b12 0x4f407a80dd0276))) (q (q (w 0x7a431584530e1e 0x824117814d0fea 0x22600187ff0112 0xc315843703dd) (w 0x8340cf847e8277 0x11b435b82098182 0x9a6001822f0bb2 0x11e4363880f0cc1)) (q (w 0xca42d980a9084a 0x83c106814d0e1e 0x8bc2ec847f033e 0x7a407a80190112) (w 0x1443f4420d8006 0x12e40cf85b30af6 0x16a42ec820d0182 0xc13480f901ea))))) (q (q (q (q (w 0x4ec10486c880a3 0xc2ec808900a2 0x19c2f04051845e 0x16a42ee85b30af6) (w 0x13f42bd40678662 0x492044c5a9058e 0x54c12740f58e46 0x3d41958661045e)) (q (w 0x4a409280030f92 0x21b4142856881eb 0x204445e82a906f6 0x1d0c3ab873b086e) (w 0xcac330822f00a2 0x4a409dc1250006 0x19f40ea41538f92 0x1f2409284970496))) (q (q (w 0x224a07ac0f50252 0x16ca07ac0f50952 0x83609282098006 0x197c125c1e90b1d) (w 0x192c0764269824a 0x1774086806303a6 0x67c060834f0abe 0x264134887b0e86)) (q (w 0x83407a80a90bb2 0x1f24092812902a6 0x185c30086a081eb 0xc5c031816a82a7) (w 0x177408681d309be 0x49400185b307c6 0x176403187e884d3 0xc2d982690e76)))) (q (q (q (w 0x9a6092819f01ea 0x75404e84ad0bb1 0xd441d5853b09c6 0xb540e0808b07ba) (w 0xaa41e2814d0276 0x177c0cf88bd1022 0x7a42c780030b66 0x12aa142c1250cc2)) (q (w 0xfec2a3862b08aa 0x70c0e2837100a2 0xc1348661050a 0x1e420e1c12501ea) (w 0x7a42c7820d00c6 0x70c0cf81250cbe 0x49411c832a8387 0x70e0e18269050b))) (q (q (w 0x97412d88ab05f5 0x9a608183810db6 0x4340f483750b1d 0xaa6092865f041a) (w 0x138c28b82691119 0x17642c4853b0a6e 0xf1413c81e90756 0x102c1a88361054e)) (q (w 0xe54352819b080e 0x9a6092800307c6 0x83413482a90bb9 0x3d40ae85df0cbe) (w 0x9e621285e284d3 0x492153c40101d5 0x14d41d542a98472 0xb1e086835302d6)))))))) (q (q (q (q (q (q (q (w 0xb5615483db1031 0xb1c1b088790bb9 0xc2d9815d081e 0xbee09285df01ea) (w 0x16cc36d810305fd 0x49400188850bb2 0x43413883b285ff 0x22142ec82ff0bba)) (q (w 0xc2d982fb0bc6 0x49407a82b105aa 0xb0c100427184d2 0x178c44284250bb2) (w 0xf8c40785dd05f6 0xaf42bd828104e2 0xc2d981c305aa 0x1e5a138c269024a))) (q (q (w 0x1efc2ec8519070a 0x5ac2f184c70ab2 0xd742ee810d058e 0x16cc2ef81c301ea) (w 0x9c413481250006 0xeac1a888788503 0x5dc0b384c50d46 0x3d40ae83970816)) (q (w 0x9c409280030bbe 0x372140c28107c6 0x49413482b1881e 0xaa42a98872858f) (w 0x5dc1ed80da85ab 0xeac29d84cd02ce 0xb1c2f182d506a2 0x70c07a82710502)))) (q (q (q (w 0x9a409288270bbe 0x9c60cd812481b7 0x37620780dd0249 0xb0c2bd8201036d) (w 0x7bc21285dd01f2 0x23641f1880f0cd2 0xf1413880dd0bc6 0x16cc154806301b6)) (q (w 0x9a441381c30006 0x6840c540db824a 0xa2c36140dd8b8e 0x3741fa85c1075a) (w 0x42c07784a70d46 0x1e440a584e9020a 0x8fc07d806b0132 0x36c2d985df01ea))) (q (q (w 0x93c2c781250006 0x49406d866103d2 0x196c18e881080d7 0x5ec29d81ad0bc6) (w 0x2643c880890ab6 0x70c0ae806b01ee 0xc2d985df049e 0x36c33081e90b1e)) (q (w 0x151c05c406b824a 0x115419483010046 0x12e40a6862b08e2 0x7a4035805110f6) (w 0x70c09280030cc2 0x21ea011c47701b6 0x5442cf406b828e 0x30416180c70113))))) (q (q (q (q (w 0x17040d68203082e 0x19842d9830b0bc6 0x1e6421384770006 0x13142a584e701b6) (w 0x1ac07a817702ce 0xcac09281c30046 0x104413c402381b6 0xcaa05cc2c306a2)) (q (w 0x126c3b340dd81b6 0x8c11c80dc81f7 0x14c2011c063024a 0x131435183ab07e2) (w 0x111c30b835302a6 0x94229879881bb 0xc2e080dd0bba 0x178c0bb802301ea))) (q (q (w 0x70c035830b06c2 0x2412012c12502ba 0x49443d8479029a 0x376011873a80d7) (w 0x136c27380c70405 0x42e04e81ad0ac6 0x18c445e832108f1 0x167c07b869a8297)) (q (w 0x178c0d6810b0dba 0x3742ec809d0296 0x7a42c7806b0b82 0x3d40928025049e) (w 0x16cc2ef80230386 0x49411c81250006 0x36c19580db0cc2 0x9616182f88047)))) (q (q (q (w 0x1ae26f852b0a31 0xf840cd83d510f9 0x1c9a04ec1250046 0x36e1f081250336) (w 0x176206ec2cf0bb1 0x14b41a784e30f1a 0x3d61a8836b0e0a 0xec42f1806b0fad)) (q (w 0x1f9c2e0809d0006 0x4340f4858f01ea 0x208c06d83850bba 0x8c10683d50336) (w 0x1ae01180dd024a 0x10dc001813d07f5 0x3ec270409d8ef6 0x167c04e85c10fae))) (q (q (w 0x10dc23885e3068e 0x7a42c7877b07ae 0x1cfc2ee810d0656 0x1ac2d9834f0046) (w 0xa1204ec1250006 0x16ca04ec09d00d6 0x170400185d90bfe 0x10dc2f1809d00a2)) (q (w 0x11c41a3859f0ef6 0x49411c802307ae 0xde2035c06b0656 0x49401182a90336) (w 0x8e03586610cbe 0x16a43308195091d 0x19841ed81250046 0x67c345884480d7)))))) (q (q (q (q (q (w 0x40c0ea84371022 0x100417684970bc6 0x17043b380c70952 0x7a42c78099031a) (w 0x1ac2d980230b52 0x4ea04ec1250006 0x36e01185a9026e 0x5c420b82c30fdd)) (q (w 0x1e4426d804f0a96 0xf7c0a681ad0ac6 0x11bc23885e3084e 0x2742cf834703c6) (w 0x163c04c80db0b82 0xc2d9818d03d2 0x1ac41380230b52 0xa84026406b824a))) (q (q (w 0xefc23880e100da 0xf5c0b8815b0c4e 0xfa4327818d0272 0x49401185a900d6) (w 0x197c026c1250472 0x1b6026832a80d7 0x26404ec64501dd 0x40c03581e90b1e)) (q (w 0xf940b8804f0ff2 0x49401185a9032a 0x136026832b041a 0x36e08481110d85) (w 0x114c09b80030841 0x208c1ae83e5080e 0x1b40928195029a 0x8c2d4813900d6)))) (q (q (q (w 0x40c3d740dd809a 0x1e44295804f1086 0x17042b181ad09be 0xe1409c85df026e) (w 0x208c2ee83e5080e 0x163c04c8195029a 0x8c2d4804d03d2 0x8e035820d024a)) (q (w 0x1b401180dd0bc5 0x912026c8c30047 0x106c2f1406b8046 0x173c0d485d080db) (w 0x18c1ec40dd8bae 0x11dc01e40e18046 0x40c31b80f0807b 0x4a40b8816f009e))) (q (q (w 0x8c1fe40f188ee 0x3ee42685f081eb 0x178a084c2d30bc5 0x108c2f1410b883e) (w 0x4ee1ad85e2824b 0x178a0a5c40f0881 0x103c1b0414d8c4a 0x56e011824882a7)) (q (w 0x178a0b8c40f0389 0x8c226417b886e 0x68601184488317 0x178a0dbc0230895) (w 0xb642f141c385a2 0x80601183f6838b 0x178a106c02308bd 0x6f42f141bb8376))))) (q (q (q (q (w 0x9160118674837b 0xd7a124c02309e9 0x8c27c4269881e 0x9e621d85e284e3) (w 0x1832140c023093d 0x8c23a42858046 0xb1e011856c8553 0x15c2168c0230de1)) (q (w 0x8c2b742d38046 0xb662a485e285ab 0x178a176c0230d8d 0x1da42f142f98bfa) (w 0xbfe011868885f7 0x1d1a185c76d0bc5 0x103c3e0431d881e 0xcae011860e8643))) (q (q (w 0x178a1adc0230eb1 0x196c2f1435f8fee 0xdd61e185e286c3 0x178a1bdc40f10ad) (w 0x20442f143818c32 0xe5e20787f4872b 0x178a1d6c6af0bc5 0x22142f143b18ec2)) (q (w 0xf0e44185e28773 0x1a9a13ec27d0bc5 0x8c2b343d58046 0xf7e011867a87b3) (w 0x1a621f6c0230c99 0x8c3c943f18046 0xfde011890687eb 0x1d5a1fdc02311f1)))) (q (q (q (w 0x10842f143fd881e 0x90601182408803 0x13521bbc02306ed 0x103c07e440b8046) (w 0x10463b185e281fb 0xa8a0dac40f0369 0x2c2f142a3881e 0x21e04385e28017)) (q (w 0x178a00fc023003d 0xcec2f1425984b2 0x106e01186068677 0x178a1bfc40f06fd) (w 0x15a42f143dd87ba 0xb9e20782e6883b 0xad2072c02301c9 0x8c05e42b58046))) (q (q (w 0x460118010817b 0x178a00ec40f0039 0xafc2f1441f8a26 0x1c603885e2857f) (w 0x178a171c02305c5 0x103c3ff401b8036 0x108e21c85e28843 0x14720f1c1e30bc5)) (q (w 0x8c03944258046 0xa5614a85e280e7 0x178a0eec02303b9 0x8c09540ff81fe) (w 0x10de01188de8257 0x140221cc0230945 0x1b342f1443b881e 0x1126011850a8883))))))) (q (q (q (q (q (q (w 0xdc2225c023099d 0x38c2f14371881e 0x95e12b85e281c7 0x4a207c4c30bc5) (w 0x8c10f40138046 0xd5e0118356843f 0xf02011c023089d 0x42414b43c18c06)) (q (w 0x113e21481b6889b 0xe0e16a83530705 0x69c46b81cb05c5 0x16b20d3c2a9093a) (w 0x72e2e285c30d42 0x114e2d781ad0039 0x17342e786a10b5d 0x10960d6842488ab))) (q (q (w 0x49222fc21905e1 0xb0c0854125833e 0xcee147833a88cb 0x11b627986550419) (w 0xf6c0f184690729 0x9f41dc840488d3 0x1ccc0cd81ec880b 0x1a4c1ed81cf101e)) (q (w 0x11d62ba85ca83db 0x7fc08186a91101 0x16a423a85830152 0x5dc0ce819b0322) (w 0xb520cdc3db039e 0x18c21c419d8a56 0x17642d485df0bba 0x1ccc17783e507c6)))) (q (q (q (w 0x1a4c1ed85d90336 0x9ec26c815a8337 0xf940cf85a902ee 0x1cc404b8797081a) (w 0x9f41dc840507e6 0x66c1a781090d6a 0xf6c0e7869303da 0x30437b415b8686)) (q (w 0x7b617885ca8337 0x56c2388239042a 0x1e3c206415b87b6 0x53c39281ff8736) (w 0x78c0bd83950686 0x1a4a0adc3db02b6 0x1dcc0a783db03fe 0xf6c21b840c83ff))) (q (q (w 0x1541f642398736 0x1560bb81910b52 0x23641f283df0b51 0x8e4415857b00aa) (w 0x119c19f85cb0bba 0x13dc1ed81ff0d26 0x1560ad82b10552 0x2520ffc2bd0ec9)) (q (w 0x7ac08f80090042 0x14a441186a90322 0xe6c0ff81cf00aa 0xac41a383db0d26) (w 0xbc42df400982b6 0x105c060833480ab 0xa7c02a81ad0482 0xb1c2a684270a12))))) (q (q (q (q (w 0x8541cd87250562 0x56c48583db08e2 0x1eda04ac0090dbe 0x90420b80c10586) (w 0xf942d481cb035a 0xe141cd809508ee 0x15342ac8427039e 0x524134868d058e)) (q (w 0x11c410a86df11ea 0x56c004890b07b6 0x91c1ea8282812b 0x47e0e781ad08a6) (w 0x16fc2bb817f07b1 0x20ac1f285a9023e 0x13dc04a840d080e 0x10f4134868d0552))) (q (q (w 0x23d40a78149084e 0x11c448586df042a 0x56c15883db0012 0xdec10a82f08013) (w 0x90204ac15b0012 0xac404a859b018e 0x241bd823d042a 0x854158805502b6)) (q (w 0x56c004837b0466 0x1560bc88ea8013 0x2561f281370241 0x4560ea811503a5) (w 0xf0a08fc3990839 0x2161f98087010a 0x109c09240878616 0x4963bc844c8243)))) (q (q (q (w 0x5bc136813902a5 0x56e08d847702e6 0x175a0b9c0dd0ba9 0xe0a0bfc3250d66) (w 0xfc42d441cb878e 0x7ae05b843a83ab 0x16fa0ffc2db05a5 0x75a0bfc17f064a)) (q (w 0x31c0ee40db81b6 0x167c11585c10467 0x7a40c68573049e 0x109c08542398006) (w 0x17740e0808b10ba 0xeac1a8837d06be 0x17840b78129026e 0x193c0c685e50006))) (q (q (w 0x25c1a782be8117 0x74c0eb85d9033e 0xba40458103111a 0x1a8c16384970aae) (w 0x16cc11c864f05a2 0x1702045c5df0006 0x8ac2cf819f0442 0x19fc127857306be)) (q (w 0x12742f3818d0116 0x22e11c864f0552 0x179c04587130351 0x177c2f0818d0c9e) (w 0xd7a045c2390bca 0x31c32c819f035a 0x19c445682f30b3e 0x85400185b303de)))))) (q (q (q (q (q (w 0x57433284590b82 0x40c0ab84070812 0xf9439181490ff2 0x42e0458195049e) (w 0x52408588230775 0x22c0ca824f02ae 0x32c06d408b8006 0xb1c13882ed092e)) (q (w 0x16cc2ee80950b82 0x13c081809c812b 0x25445284e50ff2 0x16cc0f4858f0132) (w 0xfea04ac1950006 0x16cc39d85d90152 0x22c0f780f90af6 0x256001809507ca))) (q (q (w 0xc3204ec0990489 0xc7a06dc57b00a6 0x126c063859f01ee 0x176405482d305da) (w 0x9fc2e080030b66 0x167a085c73b0116 0xc07b80f90466 0xfec1528894826f)) (q (w 0xb4c24d81370af6 0x4de00185b30b82 0xc2d9809d0b1d 0x179204ec57b00a6) (w 0xc64281844b0856 0xf0c144825f060e 0x30c06d82ad058a 0x143404b80a50182)))) (q (q (q (w 0xb4c1fd804d0936 0x14c04e862d0b3e 0x16cc11f857b0662 0x177c04a85e10116) (w 0x42c1f585dd08ee 0x67c25c409d8006 0xea416185e70832 0x11dc1908229052e)) (q (w 0xb1c2a6808b026e 0xb4435182810ac2 0x1784001810b07d6 0xf0a04ac5df012a) (w 0x30404a80ff024a 0x4dc33f847703ba 0x27407c80030216 0x254165408b8116))) (q (q (w 0x17c06080050a22 0xbb416e807d00b2 0x98415a81ff048a 0x177404585d90152) (w 0xc2d9810b07d6 0x1f437182ca8117 0x98415a81ff05ba 0x914176802d00be)) (q (w 0x1b540fb870a805b 0x1442e5409580d6 0x26c124409d8bce 0x1ae2061c1e70b1e) (w 0x5fc0f640db869a 0xbac1a484728217 0x163c04c82ec824b 0x5260c78816826f))))) (q (q (q (q (w 0x179c2f081890b81 0xc120abc5cb0af6 0x5fe1a7826b0212 0x16e030805b090d) (w 0x5ac07080331169 0x1dc0e487a100b6 0x17dc0eb81d30aea 0x125c1b985b9061e)) (q (w 0xbc416a8317058e 0x6e40b1885880b7 0x18605482450552 0xe2c1b482730341) (w 0x6260cf827082c7 0x167c2e080c70099 0xe3c26b418d8af6 0xfd424d81770252))) (q (q (w 0x86406382d307b2 0xc641a786568353 0x9ac1e741dd815e 0xe82010c17f0042) (w 0x20c036417f869e 0x7b629983908107 0x17c20f7c21500d5 0x6b4138423386a6)) (q (w 0xc3c3ca82a88473 0x3b2120c5b90b52 0x92627880c1094a 0x486142812104e1) (w 0xaea12fc34f0881 0xc18e426d87d2 0x33e1f480ce84e7 0x7e612381f902cd)))) (q (q (q (w 0x210a07fc0ff010d 0x304070419d833a 0x98433980ec848f 0xd4430f427b855e) (w 0x5d213ec411037a 0x41c0a183510d0e 0xfa4027827d001a 0xbdc21384648287)) (q (w 0xa2c3c541758c16 0x23c0d281cc84fb 0x94c25082170866 0x23e08984bd0916) (w 0xb4a0d2c0130705 0x74a0e6c261090a 0x80c094816f0206 0x5be0d684e109d6))) (q (q (w 0x74e0d981c900d5 0x6b40dc886503b1 0x2352101c2a909c6 0xd0419d42538526) (w 0xd3c368825a8507 0x5b60b685a88527 0x52a057c0af00d9 0xa320a5c62b1006)) (q (w 0x2f2146c48d0a0a 0x23ca14fc033006a 0xa961f880c1009e 0x63c11e8801071d) (w 0xfe42f342ad868e 0x16a418f82ad056b 0xfc424d84f10b3e 0xb4c14081a9048a)))))))))) (q (q (q (q (w 0x26c00185cb0b82 0xab61a785d90b1e 0xaee060804f100d 0x78c20e83990d25) (w 0x172c07b803c857b 0x138c2cf857b012a 0x14c2d4849b09e2 0xa0415480c7009e)) (q (w 0x4dc12283f105a6 0x17041a785d90136 0xf415685b2807b 0xa94122403d8b1e) (w 0x163c04d847705da 0xf61a7803d0bb2 0x23bc0ec819f0171 0xd1c2cf4095821a))) (q (q (w 0xb4c01281208173 0x3de432888c804b 0xaea090c1c30845 0x3dc0dc41c388ee) (w 0xaa427184770b96 0x16cc169849b0f0a 0xebc21b815a81ef 0x3dc01e8019069e)) (q (w 0x2a42d9415b912e 0xab60f3803c854b 0x71a15dc0a70d01 0xafe01e801902b6) (w 0x40c41081390ea5 0x17942ee82610c0a 0xf400c82690bc2 0xafc2ec82c70ab2)))) (q (q (w 0x16ca15fc34f02b6 0xaa427185c10eaa 0xd3c15f85d9055a 0x9a401e80190282) (w 0x1b9c1b642bf82b6 0xb1623b82610766 0xdb40278385037d 0x6fe0c88261058a)) (q (w 0x40c0c88821080d 0x9841b4832b070a 0x15642ef85dd0452 0xafc0ad8477058e) (w 0xf400c834f0bb2 0x323 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1581239),(2,220453289410566),(3,1080966727188471920),(4,16980516919),(5,8781618549774399660146),(8,130870426222781319541612573),(9,2515303550009019421672902249234470),(12,14966702233),(13,842273745229897842),(14,70730646814484620961644594),(15,463901001343385614),(16,1058472920454586482),(17,67103500078485134052352042),(18,4464625524579582271510),(19,53199193144131744341041287),(20,106115422748817),(21,475422173577717847109814812806),(22,62679075708950),(27,1080990361923018823),(28,12886327318),(29,1071953480082833547),(30,1826968),(31,129204361502859),(32,8191345276106266869906),(33,15906463915),(34,126458267099283),(38,213009),(40,139102583791803),(42,59485386977857125768531098909794492454),(43,222654258888719),(45,9150666050926558060591),(48,47833118335023),(50,139100771664026),(51,8855473083362116239447),(52,102816284008587),(53,21475369020),(54,1035946121862733938),(55,16980074635),(56,1121514514984001650),(57,12215058482),(64,116562393759893),(65,1035946122198278258),(66,124259243548786),(67,1017931725769457778),(68,1139532765609541660),(69,15705055407),(70,63475173277808086433841299),(71,4649870083188351113624716001408170678120693766),(72,68723839295536),(73,3408064),(74,886458763679773548573985464342),(78,117660294545472),(81,11437373171306787553299),(87,1035946122064060530),(88,824256600088977543),(92,16980353052),(93,9187455941986816770182),(94,58830449360938),(95,75264635318068610969821394),(97,9187302755272283783182),(98,1139532765072941213),(102,2139948428184489377798),(103,1058472368484516015),(109,76170960711863813679972508),(110,623994323982949520452337795132),(112,385050),(113,623996741539576004203577925746),(114,517946396431958042),(120,6288255146238597554532786523955222),(122,62129386946608),(123,122608432889943),(125,9150666053128802877545),(126,70730646814484068185931814),(127,1017931725500735602),(128,27112407080),(131,129207784300683),(132,14430134386),(133,138551351525532),(138,93702598165046504173453352),(142,1040428282691068039),(143,9335174024612338540658),(144,136904366006386),(146,9335115470120399896733),(149,463903200903553035),(155,10200997914),(157,129208120270962),(159,19647221532258392560713734),(160,129207784399023),(161,59487719630770793872679081333079195663),(164,788223404419457159),(165,1139547057784447091),(166,842271545871089778),(168,1139532765609566362),(169,15705333875),(171,1135039060379123856),(172,74055451198996003905839258),(173,127008559857779),(177,113652235457531251960594505),(178,175934746869916),(182,792727004046802990),(183,1059748611208594692855975829530),(184,100067571810419),(185,623996742056138868812214173756),(186,7627032830268672713277070407041111),(189,139104933027954),(191,1121514518809354390),(193,108203325485551235583762519),(196,12012937238),(197,206716307144792),(198,12483526800),(200,132506117996659),(204,1139531665762771132),(205,157240565358647),(206,517972787999858726),(208,1693419988130267224),(210,307043890308155370335036063782),(211,4243233067197262110767),(212,122599909056541),(218,9335169526511544582259),(219,206716307144808),(220,532528),(221,102816619585650),(222,100617327632498),(223,886466022326605140822948765734),(225,1004405532985090063),(226,14161174642),(227,1117025214511497391),(229,4612203994514123972650),(230,56630687907854),(233,96725355269309309462667282),(234,1425430),(237,1139543212648317117),(238,136903627317395),(239,128657760149651),(240,999917328266371207),(241,139104932823154),(242,1693489815441162356),(245,7932937721842857205875),(246,15053047625036465766440),(247,21476384833),(248,1116993323036393606),(252,792372901440366748789819793422),(253,503678055741797515926379177390889671024667),(254,777520040665260331767813251119),(255,47834259308566),(256,1657386792527921232),(257,71935329310973804155158543),(258,9335174026812032729202),(260,1581110),(261,118211594469526),(262,1711436585663037500),(270,1053964373361049739),(271,4612167936026800963631),(272,1414199006430904349),(275,9298194926832661831741),(276,128658296430691),(278,1071953480082612263),(281,8855491060922825105507),(283,911196411547415071453704880175),(284,63225878470678),(288,8855473083362115977238),(289,1441220604597854256),(290,180238),(291,1269807),(292,21543215118),(293,16711688216),(294,1396179110094872614),(297,1071985917689208971),(298,1080995317913796655),(299,1121522765482598514),(300,1053964373361074290),(303,118761685434482),(307,3506368),(308,15436898419),(310,129204361502862),(311,8486502191235264069766),(312,3691397142),(313,7121285479051029528691),(316,1139534964968824946),(317,827030392925076498823437172750),(318,1630361895557357579),(319,130854837248175),(320,413),(321,8670938101276738822258),(322,8121122904),(326,3911052058430999183366),(328,8486367065094702358570),(329,968390482211733654),(330,1058464120469282930),(331,1053964372689502346),(335,58830448975883),(337,1139547061341495411),(338,12214525975),(339,517946396431826966),(340,432),(342,16711934135),(344,139104395731059),(345,224307956056145),(346,175938772410427),(348,1040455773099319471),(349,3209967677997861453834),(350,1139547610426310770),(351,129207583113331),(352,75264635367608206870896850),(355,420),(359,16175161559),(360,416),(361,428),(362,424),(363,131945757794346),(364,124259646742642),(369,63779392602162),(370,1058470172212830383),(371,138554908500083),(372,138554573144173),(374,213014),(375,1139543212648112304),(376,532540),(380,118761685827698),(381,1139547609486778482),(382,9298239982621621100591),(383,2398346971951317467150),(391,8855473083357954695207),(392,173177041035278),(393,119311441690777),(395,3481903),(397,136903761952921),(398,6899902032168378056819),(400,6899902034917157068915),(403,1071985919098724522),(405,517972787932479526),(407,40686628233238),(408,16107307089),(414,1837519780895621148),(416,14832697501),(418,130857656139978),(421,16980222109),(427,4612194984013112729647),(429,63779392733266),(432,1139547610090455154),(435,12550758446),(440,116010692010099),(441,7583834159),(442,134155586953330),(443,8121024600),(444,1139543212648005808),(447,1044962120431878259),(448,846779546565165170),(449,517973337956999210),(457,15053083657681976754216),(459,1139547061005811827),(462,9187577558973267247304),(463,139104932765884),(466,563016481593196636),(468,7708211985078360140937538699092066),(470,118208976740466),(471,1499200),(472,1058449279075934322),(473,1504258906229702670),(475,62126769537071),(480,13577920657409238900753),(481,118207835979890),(484,100616522227758),(485,139100771729565),(486,4132561623149539917864),(489,132506923581645),(490,481918149437308975),(492,4362567728),(494,1139547610090717298),(502,463901001410535438),(504,385046),(505,124259243802738),(506,32989308600346),(507,292766964282376209),(508,175930249584699),(510,846779546498056307),(511,1441214007528095791),(512,1099002566376079474),(513,1441218405574451217),(517,4362461201),(519,118207097659506),(520,124257096065138),(525,29058670640),(527,102816619380850),(528,1139513522277138547),(530,4243233054552609906714),(536,19193315345),(538,921139219441970303187357696050),(543,563009333223759931),(545,9150404784419448447030),(548,1441281634540290113),(551,1693422187489157224),(552,1425423),(554,7261682063566002567025611843829807),(558,114852565094406983399596124),(559,4362559517),(560,563016481593065532),(561,15503966254),(564,1139547611097579634),(565,9298280541962477576307),(566,1445724207648178236),(573,8634112156672665083962),(574,8634112154473641828406),(577,91277847448039477437923375),(579,213856219643910),(580,13651153631026661179442),(581,216055242899462),(584,222652312666118),(585,224851335921670),(586,27447951400),(587,3449143),(588,3481969),(589,3514655),(590,3547451),(594,3383583),(597,118761685926038),(600,1819512527466618890),(602,3186983),(603,3186987),(604,1139516821147631770),(607,3318099),(612,2351296),(613,886401642377635721902182293551),(614,3547439),(616,3186995),(619,157234122432526),(622,3514711),(625,3547447),(630,13208332681418425950255),(631,109417084915129658790273098),(635,3547457),(637,28110587807869520008265734),(639,1121528813870252208),(643,3383631),(646,3514703),(647,3187027),(661,3481959),(668,3481963),(673,1085494517279621265),(677,3416435),(678,3449203),(684,3449191),(687,16175128798),(689,1396179110363324438),(698,8120705072),(706,157785757507622),(708,117659959230487),(710,11437499296285878313007),(728,139103993323697),(767,517961789863288861),(769,136354877808745),(770,13208413754460270542886),(776,9150638968851158327395),(778,3547423),(797,10537361542),(801,1747464832657760332),(808,1040432131183337622),(823,216198623187353614),(824,9150670558927857172656),(825,1035930179346415643),(828,94905289007684416478355482),(832,234209172063862790),(833,32340684347767820887670790),(834,11142315338119445266446),(838,1139543212648317098),(841,16980353224),(842,1139532765609935048),(846,111834973357749775526150194),(849,3416427),(856,13577366650333239574576),(860,1053964373361049804),(863,8634112159971199967296),(864,1914056233065988110),(865,2176963526717463412742),(872,999917328870744214),(873,122059885224090),(875,842273747645841542),(876,68727597850712),(879,16980541660),(880,175930249584669),(885,157234122432534),(890,8486502191785355919560),(891,157236001693722),(892,13208413754460270772294),(895,1058467972988420301),(897,17531416866987303042629638),(898,16175161566),(900,999914579554689163),(901,170430141227058),(902,19193348113),(907,574474002033427431583712354478),(910,1666466560019808338),(911,198463056855046),(914,1139547610761756872),(918,139103053611165),(922,16175054894),(924,16175128791),(925,1949911),(928,213858971246598),(929,1139516821147566234),(933,118207768879242),(934,129205569806490),(935,122060555894859),(936,1139540462862344349),(942,139104060407965),(943,139103993299101),(949,1441220608355999797),(951,1842040971433844776),(958,29058351118),(959,76473708738656327737770163),(960,1842034374364004401),(961,13208413748962376736809),(962,157236001693710),(963,131953073455153),(975,224854087524358),(976,1747432393037717551),(978,1819489987075645487),(979,139100771664029),(983,130853629116558),(987,1139532765609918618),(994,71939609680754869359984774),(997,1040449725651321031),(999,3800263492205931544586),(1003,1396179110363324454),(1006,126456051392551),(1009,1080966175620202523),(1010,10469466139),(1011,132506923581627),(1013,562985691509047338),(1026,139103993348271),(1044,8633913996085943459883),(1045,132505379938449),(1046,13355929156955920621615),(1051,15772401839),(1052,118761685827734),(1053,15503966383),(1055,175929444278319),(1060,1071953480081793039),(1073,1058467972317143179),(1087,1630433370859986986),(1092,183623408468015),(1100,14361747479),(1101,14965727255),(1103,1067480120246591663),(1107,563012083009732650),(1108,8389140539),(1110,106114617417881),(1111,16175055023),(1116,19797540904),(1124,891425031574052344718489354278),(1125,767614100285683728870908674075),(1134,1071987015254663207),(1136,1639378441600868427),(1140,1010267275345448851108805279782),(1143,13208332681419566800943),(1147,11142045110595588571147),(1160,8117414157133615939729),(1161,7379544394185233875084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16cc44d82030489 0x912101c5cb0b82 0xb4c24d80eb0386 0x60c0f385e481d7) (w 0x15641a785d9007a 0x177c2ee85e1058e 0x56e15f815b0322 0x60e0ad84770405)) (q (w 0xf400c80a901d5 0x60c075c34f0bb2 0x17020adc15b0b66 0x17642cf85b30bfe) (w 0x60e1a7815b0006 0x60a0c8c8ad0079 0x56c23b819104fe 0x1d720adc03d0032))) (q (q (w 0xc6c08f4183913e 0xf40f1834b0e5a 0x22a42f3411f82b6 0x1942101c5cb0387) (w 0x47400681f1037a 0x11dc08d818f0076 0x6a42e5403b82b6 0x111208dc59f0b82)) (q (w 0xef4196832302b2 0xae420082e5100a 0x11dc09d83450272 0xf400c815b069e) (w 0x641a38182823b 0x32415d4159807a 0x1c340c2843104fa 0xd442f380910ed6)))) (q (q (q (w 0xec15c81590af6 0x177c2ec803d0032 0x126c2f285c10b96 0x1a8c15484f705a6) (w 0x46c08e834f05a2 0xee1a785d901ee 0xec08f82030b81 0x141c13d403b8236)) (q (w 0x55422484f1094a 0x13c143832308e2 0x4e41eb826d077e 0x6423b818d0b96) (w 0xec1a785d9007a 0x2441a3875e8123 0x55a085c10b0123 0xec01e8019038e))) (q (q (w 0x34404640918122 0x340e281bd015a 0x3cc0c7803f004e 0xf400c810b0122) (w 0x16c4067403f82b6 0xfc01d803d0032 0xfd4088879e811b 0xb2c07881d70a2a)) (q (w 0x126c27181770612 0xf6401281ff0356 0x98413882d30552 0x17942d9821b054a) (w 0x179c2e585c10bba 0x640ad803f011a 0xec1a785d9007a 0xa940164025855a))))) (q (q (q (q (w 0x17640ad80250bba 0x6fa012c03b069e 0x11dc0cb867111ba 0x23a01fc34f0bb2) (w 0x32c0df8299056e 0x100c2f081cd0766 0x5741e080530e1a 0xb442f2803d0032)) (q (w 0x56c2ee802d014e 0x13dc169850d0936 0x156414085450552 0x8b4302408d858e) (w 0x63c01385e1001a 0x2342bd80f3007e 0xb1c2cf850d0ab2 0x179422f826105a6))) (q (q (w 0x11dc2e585c10bba 0xd3c2ec803d0032 0x941ae8411039e 0x1762012c15b0076) (w 0xab4012834f01ee 0x16cc44d802c804b 0x17640ad80250bba 0x107a012c03b069e)) (q (w 0x1a4058800d01ae 0xf400c815b0376 0x56c09d8140804f 0x45201dc03d0032) (w 0x3ac2d9403f9172 0x960128027804e 0x93a046c5850f09 0x6340c980f905ca)))) (q (q (q (w 0x56c045813b0076 0x9401e80190322 0xf445680188077 0x33c045408f804a) (w 0x64047818d0326 0xec0128003007a 0x124c2934019804e 0x6441b402586b2)) (q (w 0xee00c8704804f 0x130201ec019115d 0x16a2047c1330922 0x6423c4091804e) (w 0x23da058c3e7015b 0x17c09f40cf822e 0x6e4122818700b2 0x3ae0e185c081a3))) (q (q (w 0x157a078c21f0b51 0x87400640f78032 0x18c18886788217 0x167c063803d0b52) (w 0x45600c883a8223 0x46e04b80c10785 0xdcc08ec1150b51 0x3ba08fc0f70bc2)) (q (w 0xf0c2ec40ef814a 0x4e608f85ca8267 0x1e820a0c3730bed 0x55607681f90e82) (w 0x55e09c82690369 0x170439a87e501c1 0x43c0aa41598032 0x177403181a70d0a)))))) (q (q (q (q (q (w 0xb0c01e85a90bbe 0x13c40ac83470d72 0x1334169849b0502 0xa8c0ab85c10552) (w 0x167a0aac0190272 0x6406080c703f6 0x1140f5800c82af 0x7fc07481cc808b)) (q (w 0x54419982c3050e 0x304063859f068e 0x8020acc01904c2 0x11cc3c083c50566) (w 0x109c216842b042a 0x7942ba806b068e 0x17942ee838702ca 0x151427881550bc2))) (q (q (w 0x3ac09c82810aaa 0xeac47080bc82ab 0x15042a8843503ea 0xb1c2a68217092a) (w 0x49c091819c82b7 0xd4c17881b902b6 0x3c018849082b7 0x7d417680ed017a)) (q (w 0x154421a81b103ee 0x126c10b84950202 0xc6163854d05a6 0x172a0b2c46d00d5) (w 0x7ec2cd415582aa 0x15342df80c1018e 0x6404986a3058e 0x61601e85a88307)))) (q (q (q (w 0x1772044c0190111 0x4242ec813902b2 0x304063808902aa 0x3a401640898b82) (w 0x2242f3418d839a 0x25c05481328113 0x46608c87ae8267 0x61c09f419187d2)) (q (w 0x1be209fc1b900b2 0x17741308059004a 0xb1c2ac83a30bc2 0x3b417680a1014e) (w 0x16a20c9c2d30936 0x64457819781c2 0x13c0c88450834f 0x9bc169849b01da))) (q (q (w 0x6417680970212 0x109c14285e48353 0xc1c0d4835d06ea 0x6a6176809704be) (w 0x9841f481190285 0x64c2f681410b52 0x13c04b82c70ab2 0xbb4169849b01da)) (q (w 0x42e00c810a8233 0x44c159818701e9 0x122c3028309097a 0x16413081750926) (w 0x178403185dd0c06 0x4641ae85e5039e 0x156426e82810aaa 0x126c076800f058e))))) (q (q (q (q (w 0x6a42ec80a105a6 0x55409c82ed034e 0x1bdc2d940598112 0x49414940a18bb2) (w 0x854020828f076a 0x1ac1ae86930d2a 0xf0c12f86d10106 0x28400c8109010e)) (q (w 0x25c14084f102aa 0x16417682d30936 0xc4a041c0890272 0x97c368835d0506) (w 0x17642ca8109010e 0x117c05480990b4a 0x25c04185c90b7a 0x55409c805905da))) (q (q (w 0x64202cc0190112 0x21c44c4083881e 0x29c37080cc8113 0x634016803500ea) (w 0x6e2050c28109e2 0x13c43b580570f4a 0xd414640578502 0x29c1d982af0532)) (q (w 0x16445485c0806b 0x17c07740598b96 0x1b605a806c80bf 0x1c5a053c3e308d1) (w 0xaf205ac019062a 0x51c1bc40ef85f6 0x11aa07ac1db0d1a 0x8f40734113862a)))) (q (q (q (w 0x11e04080d3008e 0xb0c20c81f705e1 0x914076809704de 0xb1c2a682d30936) (w 0xbec16040818032 0x34e00c810902f6 0x2ec197825d05f1 0x1b4c1438097016e)) (q (w 0x6408483370786 0x5ec17d80be816f 0xb5a05dc0190212 0x16a405885df025a) (w 0x3dc2e080191076 0x177c1148156817f 0x22bc2d480f501c2 0xb1c2a682690b82))) (q (q (w 0xa0427882b50032 0x2e402340e78b82 0x864015826f073e 0x1240f38097042a) (w 0x55c0c782ed05e2 0x13c2ef82c70a9a 0x8a404080530af6 0x7ac1348045020e)) (q (w 0x39c2f083730b52 0x2fc2e080930d46 0x13c415a801900b2 0xc2015c5c10502) (w 0x8a417883690712 0x111c22c80270bbe 0x16a413082c70ab2 0x17840e185dd06e6))))))) (q (q (q (q (q (q (w 0x1a8c01585d901ce 0x170402c80bf0126 0x20ac1a082588057 0x5dc2bd84ff0a86) (w 0x18c09682ff07ee 0x179c2d4821b0222 0x2c42ef80a7007a 0x3bc0e140318032)) (q (w 0x60406140458b82 0x176408a85a900c6 0x170401885e1008a 0x17640ac80e08063) (w 0x16a40e185c101a6 0xc42ee85c1007a 0xd3201ec0590056 0xa54005804104a6))) (q (q (w 0x42404183e9001a 0x109c0b2400b8032 0x2c1ae82e906ea 0x179c10d825700da) (w 0xffa005c5c10176 0x16a403180b70492 0x2ec2f3821b0016 0x178401885c100da)) (q (w 0x26c0f3858e8017 0xf400585d9005a 0x16401580310bba 0xae45485f48017) (w 0x3b2018c7eb0bdd 0x126c02f813f0f3e 0xb0c38e403d85a6 0x10600c86f5073a)))) (q (q (q (w 0x1b7a022c30f0fad 0x702023c415084e 0x1261ee8361038a 0x1bfa027c08b0b51) (w 0x3c42ef40538032 0xd0418980530116 0xb0c2cf83010da2 0x640d684890442)) (q (w 0x8ec161869c80a7 0x3042cf80b902a2 0x16a403180e109ae 0x176402985e71076) (w 0x17040d680970152 0x153424e82390032 0xb1c15480730936 0x17942e081ad05a6))) (q (q (w 0x1a4c3a740538006 0x6412e82651112 0xc0c16687ca80bf 0x65a036c0190602) (w 0x14c1e180c1022a 0x14e04b80a90bb2 0x14e029811503a9 0x14e02980990495)) (q (w 0x6402983f108c5 0x1b2029c0030b66 0x229c2de406d8626 0x11f42db85b91052) (w 0x43410f85ee80e7 0x1cc0d684251196 0x13341638497025a 0xd1c3a840738552))))) (q (q (q (q (w 0x135c1e285970103 0xc2da80630706 0x1f744654083825a 0x4b404181ad084a) (w 0xb1c24b82d30936 0x177c03982a9099a 0x17ba039c00300a6 0x1b0c0ec408386ae)) (q (w 0x20c241810d02fa 0x177c00182410196 0xaa426682c7092e 0x1e1402e86f70152) (w 0x20e2d482d30936 0xd1c040887f0665 0x5f436140818032 0x120c08681d90fc6))) (q (q (w 0x17404180810b42 0x1e1437580c10196 0x4b410480a90dee 0x1cc04385d90bbe) (w 0x125c169849b0b52 0x1a8c15484cd058e 0x14c001835d05a2 0x105417082c880e7)) (q (w 0x2a401640838832 0x142888082805b 0x6b407283530262 0x126c37b82c70a9a) (w 0xbb4052809f05a6 0x1ce04580728137 0xbc0474027804e 0x3e00780e5013e)))) (q (q (q (w 0x1454041858d06a9 0xe8c064879f0a4e 0xfc405480a50a9a 0xb1c24b81ad00e6) (w 0x16a407080270b52 0x4cc1f8402f804e 0x16a401780e10182 0x9e00185b3004e)) (q (w 0x17ba017c019115e 0x434339821f0102 0x10940d680c11196 0x13341638497025a) (w 0x14c16886a30552 0x91442481d880e7 0x3b2040c2c7092e 0xa9c0b7849b001e))) (q (q (w 0x22c03985a8801f 0x1ce00185b30bbe 0x22b42c780990101 0xf8400185b3032a) (w 0xb1c24b87d68103 0x204047c5a90fba 0x6b402980c70b3e 0x9c03980030b66)) (q (w 0x5740ca800e8103 0xf841d180030b66 0x23c040802700e6 0x3e02980030b66) (w 0x3c099808b03a9 0xec00185b30182 0xbc0cb400f804e 0x1a0a007c5c1001e)))))) (q (q (q (q (q (w 0x76402e81af0346 0x9e1638497048a 0xbe1ae80890b59 0x7c01984910961) (w 0x14e04f80a501d2 0x4e416801309d9 0x94055809503fd 0x984477812b0146)) (q (w 0xaa427183a3021a 0x1b4a012c2c70ab2 0x64384405d8032 0x20600c869480e7) (w 0xa5a044c0190f6d 0x64431408b8032 0x25600c8150811f 0x782051c0190439))) (q (q (w 0x640ef40a78032 0x2de00c80e28157 0x8a05fc0190751 0x6406d40238032) (w 0x31600c80c48187 0x13b200cc0190da1 0xc842d44037806e 0x32e0ae87c48193)) (q (w 0x16a201cc15d0071 0x1a42d44007800e 0x19e0ae806680d3 0x1e1a069c1490b51) (w 0x57405a40db82ba 0x1660078058816b 0x3c2df858d0b99 0x38e1b982a909c6)))) (q (q (q (w 0x73c07180450b8d 0x1732022c2a909c6 0x9600785bf004a 0x941b980370bd5) (w 0x8141a880bb0bb2 0xb1c2ac81cf008a 0x172a012c0590122 0x940e18037801e)) (q (w 0xb42f740258b82 0x2c401d8024805b 0x85c091803e804b 0x138c17881b90fae) (w 0x90a01fc1ad0552 0x13dc271849d03fa 0x60c04d40458436 0x3c2e685cf0d7e))) (q (q (w 0x8a4023409b804a 0x153404d845f0172 0x942e081ad058e 0xa2416f833c808f) (w 0x13bc21f803d0832 0xba42f385e10452 0x6b416886a308be 0x172c01282c70a9a)) (q (w 0xac00785c1008e 0x3c2e080470b96 0x8cc2f5402b804a 0x4b42c68030807b) (w 0x4740154031835a 0x11bc21380228057 0x175c10a859b068e 0x4b421283d5018e))))) (q (q (q (q (w 0x17442e781ad06ae 0x94015800f0b7e 0x8e2f0802b06e6 0xae01181cf0091) (w 0x1704077889901a1 0x8c012802b06ba 0x8e2f0803700b2 0x73c043802d0bb1)) (q (w 0xdc01180ea8057 0xfc0ad85de8047 0x4a016c2d10d46 0x173435f812d021a) (w 0xb4435185590b9e 0x240114013858e 0x17640bf858a807f 0x158c38580970132))) (q (q (w 0x1afc20c82c3035a 0x15340d682a909c6 0xfe40164047858e 0xfbc023828109e2) (w 0x8c00785c1088e 0x152016c059004a 0x13c403581b9044a 0x11e16385590502)) (q (w 0x11ec2e185c9021a 0x8c1f7800f0b7e 0x20b2024c025007e 0x1afc00983d508b6) (w 0xb4435185cf003a 0x1142fa4013835a 0xb402480130062 0xaa42718059088e)))) (q (q (q (w 0x4e012803f001e 0xbb404380a10bb1 0x941ae81cf005e 0x170c00785bf0026) (w 0xaa016c03f0b92 0x4c012835d007e 0xb414084f107f2 0x1dbc0f64013806e)) (q (w 0x8c07b8012804b 0x2c01b40138b66 0x2d2005c013001e 0x7cc005400f8732) (w 0x8e1b3800a8027 0x1dfa015c00b0842 0xf2c1a380950086 0x2c06a8235018a))) (q (q (w 0x17d407d844e805b 0xbe14085550be6 0xbc2ee82e90705 0x244027402f8252) (w 0xde03580dc8063 0x13c401b821507f9 0x1794005802f0502 0xae048802b0062)) (q (w 0x84c06483710115 0x4f4005402f8016 0xde0a2800a8063 0x2a01fc14d0015) (w 0x35c005404381b2 0x126103800a808b 0x2a027c2110015 0x84c0054055841e)))))))) (q (q (q (q (q (q (q (w 0x21e009813480b3 0x2a045c0130365 0x8bc00540958376 0x286115800a8137) (w 0x2a05ac2310015 0x1cc00540b98e9a 0x316139800a80e7 0x2a063c7430015)) (q (w 0x23c00540c98f4e 0x3461c0800a811f 0x33206ac3b10015 0xa400540cd8026) (w 0x1e003800a8053 0x2a055c0ab0015 0x4c008406980d2 0x35e20f800a8023))) (q (q (w 0x2a06cc31d0015 0x6c00540dd8fce 0x38e25c800a8037 0x2a072c0130e05) (w 0x2fc005405180a2 0x39e36b800a817f 0x2a04ec09d0015 0x4c0e9406580ca)) (q (w 0x2e037800a81d3 0x1062009c01300a5 0x27c03b807908fa 0xc64053804080a7) (w 0x3409b86f70bb2 0xaa430a85b30452 0x11402182c70a9a 0xac011802f0182)))) (q (q (q (w 0xdd42ec402b8122 0x7942cf84270022 0xaa42aa85b30b96 0x2dc00640118502) (w 0x792017c10901fe 0x2ec21382810aaa 0x192020c35d06ea 0x441ee81e30652)) (q (w 0x2441ae804100a2 0x4601180c90056 0xa4c34981990101 0xb6405140198032) (w 0xdd4084802f088a 0x17405a80c28083 0x4da037c109009e 0x304021803f00e2))) (q (q (w 0xfcc020812100de 0xac048835d0b66 0x172a008c0110046 0x13c10a806b0142) (w 0x18540cd828109e2 0x442ec82a90b66 0xf2406940118046 0x134006802b8af6)) (q (w 0x16403480c1008a 0x19405f85e6808b 0x13401580e680b3 0x11402c80c10086) (w 0xa0416a85610a72 0x24400385df0452 0x5b2003c0110046 0x340a783c90036))))) (q (q (q (q (w 0x25420880d100d2 0x2441ae8023000e 0x110c20940078022 0x1a008c47d0b7a) (w 0x18442f64007830a 0x1e08e80068037 0x8e169850d0555 0x1c056803104a9)) (q (w 0x2e405580d88057 0xa44003402b8056 0x116003805b0087 0x59a026c05b0ba1) (w 0x11202cc18100c6 0x3b2022c1290056 0x17342d780138026 0xe8c02d803900c6))) (q (q (w 0x1c01cc2670936 0x4e009824480b7 0xac01c406980c6 0x132c2e74039800e) (w 0x2062e685d50b5e 0x2041788215009d 0xe402682d50a56 0xe6022802b000e)) (q (w 0x126c022c3a300d1 0x16bc026c5cd04ce 0x20e2034c0070056 0x2a42c585d90632) (w 0x69401380970132 0x115407e838904ba 0x16bc08680690b9e 0x116401c802b0b9a)))) (q (q (q (w 0x1a600382d50a56 0x13a02cc059000d 0xedc10a80590252 0x1a2027c2d5062e) (w 0x1662f0800706e6 0x16ba026c04f0099 0x136026804f86e6 0x124c0d185150105)) (q (w 0x14c05280a90d06 0x72c1c4812f004e 0x173c22a86bf021a 0xb5429585cd0bae) (w 0x24c2a5804f06e6 0xf4023404d809a 0x1744133849b008a 0x16e42f585f9061e))) (q (q (w 0xac0038059009a 0xec015c039088e 0x68c216801c8073 0x9c02980a50d06) (w 0x4341c6832b034a 0x17542d785cf08aa 0x153416a852b0b9a 0x7bc1cb401d858e)) (q (w 0xa042788383078a 0xf60af841a804f 0x10b426980e90829 0x5c002c683000a) (w 0x13c40b0824500a6 0x4bc163854d0502 0xdac1c6836f0b6e 0x14ac23e82a9007a)))))) (q (q (q (q (q (w 0x9c0dc85b505aa 0x242da85bb0b6e 0x116401c801d000e 0x76003802b0562) (w 0x10c0dc817705dd 0xf4c1e881290e4a 0x242d740278d1a 0xa6c2438642807b)) (q (w 0x5ac1c180bd021e 0x1c7a021c2d5062e 0x57c19588c904c6 0x1d414f81790086) (w 0x3841f880630372 0x242da847d0b6e 0x14ac223845907de 0x74013803d05aa))) (q (q (w 0xac13480070562 0xb4c24d8012803b 0x62c13b80248027 0x13c42aa806b036e) (w 0x12443c18100804b 0x14c052812f06a6 0x14ac122801f0026 0x434126854d05aa)) (q (w 0x1c03182c7092e 0x4bc24988e8804f 0x7c02980a5024e 0xb1c2a6824507da) (w 0xb54295810d06d6 0x6c2f98063003f 0x9e00383ef004e 0xe44297850f0591)))) (q (q (q (w 0x6dc17182dd04ee 0x155408281d10db2 0x6da01ec4290502 0x5a40b58683024e) (w 0x14c052803d049a 0xb4c24d82450f0a 0xb5418b82810aaa 0x17a4163854d092e)) (q (w 0x17b42f780630852 0x9e1f78007004e 0x1184106829d09f5 0xf603f80e50392) (w 0xf408780170655 0x126c12280ed053e 0x153420a856105a6 0xb542958163058e))) (q (q (w 0x18c01ec2810aaa 0x11f42dd84430b6e 0x9c2da80110b7a 0x1c01c82c70a9a) (w 0x7a008c01d0056 0xfbc031801306a6 0x244a009c007088e 0x85411380f30096)) (q (w 0x115420582f10afa 0xb9c22b838503d2 0x164408983190956 0x1e1404b80990bb2) (w 0x14ac169849b048a 0x18c009800705aa 0x4400e8039000e 0x28402a40138056))))) (q (q (q (q (w 0x72403585af003f 0x1f3c2178415033e 0xb1c2a6828109e2 0x49c2498392804f) (w 0x6740b4801704ea 0x89417840398656 0xa7c0138038808b 0xfbc12280ed00a6)) (q (w 0xb4c24d85bd088e 0xb1c2a682d5062e 0x18c2db847d0b6a 0x74008801301ba) (w 0x460158269000e 0x42009c6c105a9 0x92008c007048e 0x13c2dc401d8852))) (q (q (w 0x9e0318006804b 0x12442e5824d0f49 0x138c0b58169025e 0x133412280a5013e) (w 0x1a015c0070552 0xddc2f2404b80be 0x20e41c283070632 0x20fc2c9804b06fe)) (q (w 0x13c401581030b96 0x25c169850d0502 0x185407680c10132 0x91405485d90552) (w 0xdcc2e7402b800e 0xae003802b0be2 0x52c1b8800f0111 0xac04d80c701c6)))) (q (q (q (w 0x2a407685d90182 0x1c15482450c2a 0x4401380f702a6 0x3e00880b10b66) (w 0x17da013c0b10021 0xbf40c08179003a 0x7611f82810372 0x16541b981e90bad)) (q (w 0x1b84066402b8bf2 0x20e412e88890516 0x6042f885930632 0x26404f80970372) (w 0x5c400f404b814a 0x143402585cb0156 0xac07680c109ee 0xb4c24d87850bb2))) (q (q (w 0x9c15482450132 0x1c0318007001e 0xacc14582aa803f 0x10b421584950d02) (w 0x5ac0be81d105c6 0x17409482c30026 0x1434055806d018a 0x1c15484cd05a6)) (q (w 0x17ec2ca85d7012e 0x26404f85f50bf2 0x3cc4884013814a 0x85419c80df0b3e) (w 0x162c11b817308ba 0x3042ea85cf0ba2 0x74424485e48057 0x17409482c302d6))))))) (q (q (q (q (q (q (w 0x1334055806d018a 0x1c163854d0552 0x91404c858f012e 0xb4c24d80ed0182) (w 0x15842a280130056 0x2641b1801d0502 0x3043c285d9048a 0x1c169849b01da)) (q (w 0x3c008801f00c6 0x5aa007c007004e 0x1ce42ec40138d06 0x18c169849b0f0a) (w 0x16cc0038011001e 0x4601680c8801f 0x1c00183730b95 0x3040188064803b))) (q (q (w 0x178200fc00701c2 0x1aa00ec00f003a 0xf41ad40278446 0xb612a80ac8057) (w 0xe2018c0f70039 0xd4c14f804302be 0xf615484cd00ea 0x1f3a01ac2610069)) (q (w 0xd4c1128047053e 0xbc403a85df007a 0x6e407083f1088e 0xec1f785dd00c6) (w 0x12d408b8012808f 0xeba009c1790f42 0x3c0038031008e 0x12d40674047803a)))) (q (q (q (w 0x5e43d287a10922 0x5ac1d384148097 0x5c00a808b1112 0x4e3d0801309a2) (w 0x5400bc08702d5 0x1e8402584b70002 0x1434009400180ea 0x1334163854d05a6)) (q (w 0x1222009c0630552 0x91402b807d00f6 0x56163854d05da 0x12e03b807905c5) (w 0x72026c3af001d 0xf420d404f8076 0x3841f885f30bda 0xcaa01ec2a900c6))) (q (q (w 0x10c3e7868304c6 0x106c14f802702f2 0x177c2ee82290b3e 0xaa403184f70022) (w 0xfbc1f880e100ea 0x98c0024011800e 0xa7c021815f0656 0x17d420d835302f2)) (q (w 0x1d401e80110bde 0x73c03183f101c2 0x153415484f707de 0x3c0278007058e) (w 0x1340238031003a 0x106c3b58000800b 0x626684f70bda 0x176a008c0750069))))) (q (q (q (q (w 0xf841d180110e76 0xb4c286800700c6 0x18c1f880e10002 0x1c0e782a90746) (w 0xb7c1e683a4804f 0x22c24482c904a2 0x1e943d084bf09a2 0x13dc3b5841b02f2)) (q (w 0x14340e78011006b 0x18c163854d05a6 0xfc407080750552 0x1f3c25b80168023) (w 0x5e266841b0f42 0x3840008011004d 0xfbc0e7806307e2 0x61d180070552))) (q (q (w 0x105417a83650341 0xd40b5808b0912 0x5c3d0803309a2 0xb4c24d80ed0836) (w 0x15341408555099a 0xaa427b876b058e 0x1f3a008c0150096 0x6c14f8039008a)) (q (w 0x133403185f30bda 0xfc407080750552 0x17a4009841a802b 0xfc407080750552) (w 0x441a9802a8027 0x10a43b580130852 0xaa427b8063002a 0xc402680050002)))) (q (q (q (w 0x3c0e78007008e 0x1ac2000c01d07de 0x162f0809d01b6 0xf9c09d82650195) (w 0x35a007c001000e 0x18c00080ed0182 0xfc40034011800e 0x38408d83f08027)) (q (w 0x4a00ac001000e 0x4200ac0150b12 0x5600a82d30936 0x42412f808f0e95) (w 0x5e00080150632 0x18c2f081810cdd 0x2c400385cb0fba 0x9400b85d90152))) (q (q (w 0x79c00a4017800e 0x6c01d80168037 0x543a5825e802f 0x6e0008109011e) (w 0x5e00b80b100b5 0x4e2ec80a90025 0x5e2d98017059e 0x76278806b0b95)) (q (w 0x85400e84a50021 0x5e000801701aa 0x3412d8037064d 0x840428279001e) (w 0x3e1f380010276 0xd3200ec02d000d 0x8608580730542 0xfa00ec11f0039)))))) (q (q (q (q (w 0x4240ee83f30042 0x4090801500e2 0xfc1d6806e8043 0x1c41f980210c76) (w 0x41ae8121002a 0x47c00e80090026 0x262d980170b96 0x25c09980490031)) (q (w 0x40c483f2803b 0x42400e801706ba 0xd7400083f304f2 0x16cc0098139002e) (w 0x1c03085ca8027 0x4c02085d90b66 0x4e400b835d0002 0x132400840098012))) (q (q (w 0x9ac10540098012 0x2c00680118166 0x3c00a80ab0212 0x2402880030002) (w 0x64059803e801f 0x54084800b07e6 0x14400082790136 0x3c00f835d0012)) (q (w 0x240f480148017 0x2407c8028801f 0xa1c0114013802a 0x424008800d00e6) (w 0x18c05880ab002a 0x3dc0098331000e 0x126400240118002 0x177c003823f05aa)))) (q (q (q (w 0x4c00880090662 0x13b2002c0f70162 0x30412e877d0a5a 0xd44059805d0416) (w 0x6c017800d0626 0x424057808f0bba 0x2c00a80010b66 0x14007800700c6)) (q (w 0x1762006c0090006 0x1c009800d00ce 0x3600280090006 0x1c03187dd0119) (w 0xc00282cf0bb2 0xc2d98009001a 0x1e142d9400d8012 0x1c03182d30936))) (w 0xd7400780410bb2 0x2c0068001000a 0x90006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h79 h86 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1471 u31 31) u61 61),Z2897,(R u1 Z8 1)⟩,⟨(R u65 Z441 65),(R u98 Z1837 98),(R u63 Z3269 63),(R u65 Z441 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R Z2219 u123 123),Z3639,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1191,(R Z2645 u123 123),Z3914,Z1191⟩⟩,⟨⟨(R u65 Z128 65),Z1510,(R (R Z2960 u123 123) u125 125),(R u65 Z128 65)⟩,⟨(R u15 Z525 15),(R u98 Z1936 98),Z3366,(R u15 Z525 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2303 109),Z3763,(R (R Z967 u81 81) u84 84)⟩,⟨Z1236,(R (R Z2699 u84 84) u114 114),Z3955,Z1236⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R Z3015 u90 90) u114 114),(R u65 Z238 65)⟩,⟨Z618,(R (R Z2059 u103 103) u112 112),Z3524,Z618⟩,⟨Z1064,(R u109 Z2362 109),Z3817,Z1064⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2751 u125 125),(R (R Z4056 u48 48) u112 112),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u39 Z319 39),(R u39 Z1763 39),(R Z3200 u61 61),(R u39 Z319 39)⟩,⟨Z712,(R u34 Z2125 34),Z3578,Z712⟩,⟨Z1132,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3873,Z1132⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z2834 127),(R (R Z4137 u48 48) u112 112),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1490,(R Z2909 u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u39 Z1855 39),Z3318,(R u65 Z450 65)⟩,⟨Z926,Z2226,Z3683,Z926⟩,⟨Z1202,Z2654,Z3923,Z1202⟩⟩,⟨⟨Z185,Z1519,Z2966,Z185⟩,⟨(R u15 Z531 15),(R u98 Z1948 98),Z3463,(R u15 Z531 15)⟩,⟨Z1023,(R u109 Z2309 109),Z3787,Z1023⟩,⟨Z1245,(R (R Z2721 u55 55) u61 61),(R (R Z4025 u48 48) u112 112),Z1245⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z1631 u16 16) u28 28) u31 31),(R Z3092 u59 59),(R u86 Z276 86)⟩,⟨(R u15 Z630 15),(R (R Z2086 u33 33) u45 45),Z3540,(R u15 Z630 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2374,Z3830,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u18 Z1293 18),Z2756,Z4064,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1782,Z3223,(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z735 15),(R u98 Z2154 98),Z3594,(R u15 Z735 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2615 u55 55) u59 59),Z3881,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u92 Z1439 92),(R u127 Z2847 127),Z4153,(R u92 Z1439 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1497 u95 95) u125 125),Z2932,(R u1 Z100 1)⟩,⟨Z486,(R u109 Z1887 109),Z3325,Z486⟩,⟨Z937,Z2252,Z3703,Z937⟩,⟨(R u86 Z1212 86),(R Z2670 u50 50),Z3934,(R u86 Z1212 86)⟩⟩,⟨⟨(R u1 Z207 1),(R u86 Z1534 86),Z2978,(R u1 Z207 1)⟩,⟨Z546,Z2011,Z3488,Z546⟩,⟨Z1043,(R (R u109 Z2325 109) u125 125),Z3799,Z1043⟩,⟨Z1254,Z2729,Z4039,Z1254⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z1723 34),Z3111,(R u15 Z308 15)⟩,⟨(R u109 Z651 109),(R u109 Z2096 109),Z3553,(R u109 Z651 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2488,Z3849,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1355,Z2781,Z4075,Z1355⟩⟩,⟨⟨Z403,Z1799,(R (R Z3227 u125 125) u128 128),Z403⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z2163 98),Z3614,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1179 u95 95),Z2621,Z3885,(R Z1179 u95 95)⟩,⟨(R u92 (R (R Z1446 u84 84) u90 90) 92),Z2870,Z4158,(R u92 (R (R Z1446 u84 84) u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1503,(R (R Z2938 u59 59) u61 61),(R u65 Z115 65)⟩,⟨(R u15 Z518 15),(R u34 Z1906 34),Z3335,(R u15 Z518 15)⟩,⟨Z960,Z2259,Z3722,Z960⟩,⟨(R u86 Z1222 86),Z2681,Z3945,(R u86 Z1222 86)⟩⟩,⟨⟨(R u65 Z231 65),(R u86 Z1541 86),Z2994,(R u65 Z231 65)⟩,⟨(R Z559 u79 79),(R u39 Z2021 39),Z3496,(R Z559 u79 79)⟩,⟨(R u86 Z1053 86),Z2329,Z3806,(R u86 Z1053 86)⟩,⟨Z1273,Z2738,Z4046,Z1273⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u98 Z1739 98),Z3177,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u109 Z664 109),(R u109 Z2109 109),Z3572,(R u109 Z664 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3861,(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2793,(R (R Z4115 u48 48) u112 112),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1826 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u1 Z421 1)⟩,⟨Z820,(R (R Z2193 u47 47) u59 59),Z3620,Z820⟩,⟨Z1187,Z2636,Z3903,Z1187⟩,⟨Z1455,(R Z2881 u55 55),Z4164,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1473 u31 31) u61 61),Z2904,(R u1 Z9 1)⟩,⟨(R u65 Z443 65),(R u98 Z1838 98),(R u63 Z3271 63),(R u65 Z443 65)⟩,⟨Z917,(R Z2221 u123 123),Z3641,Z917⟩,⟨Z1192,(R Z2646 u123 123),Z3916,Z1192⟩⟩,⟨⟨(R u65 Z129 65),Z1512,(R (R Z2961 u123 123) u125 125),(R u65 Z129 65)⟩,⟨Z528,(R u98 Z1937 98),Z3445,Z528⟩,⟨(R u18 Z971 18),(R u109 Z2304 109),Z3765,(R u18 Z971 18)⟩,⟨Z1239,Z2700,Z3957,Z1239⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1628 u28 28) u31 31),(R (R Z3016 u90 90) u114 114),(R u65 Z239 65)⟩,⟨(R u15 Z619 15),Z2064,Z3536,(R u15 Z619 15)⟩,⟨Z1065,(R u109 Z2363 109),Z3823,Z1065⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2752 u125 125),Z4059,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u39 Z1765 39),(R Z3201 u61 61),(R u39 (R u15 Z320 15) 39)⟩,⟨Z718,(R u98 Z2145 98),Z3579,Z718⟩,⟨Z1135,Z2594,Z3874,Z1135⟩,⟨(R u92 Z1426 92),(R u127 Z2837 127),(R (R Z4138 u48 48) u112 112),(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1494 u95 95),(R Z2910 u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u39 Z1868 39),Z3319,(R u65 Z452 65)⟩,⟨Z934,Z2233,Z3684,Z934⟩,⟨(R Z1208 u22 22),Z2655,Z3925,(R Z1208 u22 22)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u86 Z1528 86),Z2968,(R (R Z191 u66 66) u84 84)⟩,⟨Z532,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3464,Z532⟩,⟨Z1037,(R u109 Z2313 109),Z3789,Z1037⟩,⟨Z1247,(R (R Z2722 u55 55) u61 61),Z4030,Z1247⟩⟩,⟨⟨(R u86 Z287 86),(R u92 Z1644 92),(R (R Z3093 u28 28) u59 59),(R u86 Z287 86)⟩,⟨(R u15 Z632 15),(R (R Z2089 u33 33) u45 45),Z3542,(R u15 Z632 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2375,Z3835,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u18 Z1306 18),Z2767,(R (R Z4070 u48 48) u112 112),(R u18 Z1306 18)⟩⟩,⟨⟨Z353,Z1792,(R (R Z3224 u125 125) u128 128),Z353⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z2157 98),Z3595,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2616 u55 55) u59 59),Z3882,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u92 (R (R Z1441 u84 84) u90 90) 92),(R u127 Z2850 127),Z4154,(R u92 (R (R Z1441 u84 84) u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1499 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),(R u1 Z101 1)⟩,⟨(R (R Z509 u66 66) u90 90),Z1888,Z3327,(R (R Z509 u66 66) u90 90)⟩,⟨(R Z938 u17 17),Z2253,Z3704,(R Z938 u17 17)⟩,⟨Z1216,(R Z2673 u50 50),Z3936,Z1216⟩⟩,⟨⟨(R u1 Z211 1),(R u86 Z1535 86),Z2981,(R u1 Z211 1)⟩,⟨Z547,(R u39 Z2014 39),Z3489,Z547⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R u109 Z2326 109) u125 125),Z3800,(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z1256 u17 17),Z2730,(R (R Z4041 u48 48) u112 112),(R Z1256 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u92 Z3112 92),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u109 Z653 109),(R u109 Z2102 109),Z3559,(R u109 Z653 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2499,Z3854,(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z2782,Z4076,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z405,(R u34 Z1801 34),(R Z3228 u125 125),Z405⟩,⟨Z814,Z2170,Z3615,Z814⟩,⟨(R Z1180 u95 95),Z2624,Z3886,(R Z1180 u95 95)⟩,⟨Z1447,Z2872,Z4160,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1504,Z2946,(R u65 Z125 65)⟩,⟨(R u15 Z519 15),(R u34 Z1911 34),Z3337,(R u15 Z519 15)⟩,⟨Z961,Z2265,Z3724,Z961⟩,⟨(R u86 Z1223 86),Z2690,Z3946,(R u86 Z1223 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1542,Z2997,(R u65 Z232 65)⟩,⟨(R Z560 u79 79),Z2053,Z3498,(R Z560 u79 79)⟩,⟨(R u86 Z1057 86),Z2349,Z3809,(R u86 Z1057 86)⟩,⟨Z1274,(R Z2747 u125 125),Z4048,Z1274⟩⟩,⟨⟨(R u39 Z316 39),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3195,(R u39 Z316 39)⟩,⟨(R Z665 u79 79),(R Z2114 u97 97),Z3574,(R Z665 u79 79)⟩,⟨(R u86 Z1126 86),Z2525,Z3864,(R u86 Z1126 86)⟩,⟨(R u92 Z1369 92),(R u86 Z2794 86),Z4122,(R u92 Z1369 92)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1827 98),(R u63 Z3265 63),(R u1 Z423 1)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2195 u47 47) u59 59),Z3632,(R (R Z825 u79 79) u112 112)⟩,⟨Z1188,(R Z2641 u123 123),(R (R Z3909 u48 48) u112 112),Z1188⟩,⟨Z1464,(R Z2883 u55 55),Z4167,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1478,(R Z2906 u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z446 65),(R u98 Z1839 98),(R u63 Z3273 63),(R u65 Z446 65)⟩,⟨Z922,(R Z2222 u123 123),Z3665,Z922⟩,⟨Z1199,Z2647,Z3917,Z1199⟩⟩,⟨⟨(R u65 Z130 65),Z1513,(R (R Z2964 u123 123) u125 125),(R u65 Z130 65)⟩,⟨(R u15 Z529 15),(R u98 Z1942 98),Z3460,(R u15 Z529 15)⟩,⟨(R u18 Z974 18),(R u109 Z2306 109),Z3773,(R u18 Z974 18)⟩,⟨Z1241,Z2710,Z3960,Z1241⟩⟩,⟨⟨Z249,(R (R (R Z1629 u16 16) u28 28) u31 31),(R (R Z3017 u90 90) u114 114),Z249⟩,⟨(R u15 Z620 15),Z2074,Z3538,(R u15 Z620 15)⟩,⟨Z1069,(R u109 Z2364 109),Z3826,Z1069⟩,⟨(R (R Z1285 u81 81) u90 90),Z2753,Z4060,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z329,Z1780,Z3220,Z329⟩,⟨Z721,(R u98 Z2148 98),Z3589,Z721⟩,⟨(R (R Z1151 u31 31) u55 55),Z2598,Z3875,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u92 Z1427 92),(R u127 Z2841 127),(R (R Z4139 u48 48) u112 112),(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1495 u95 95) u125 125),(R Z2911 u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z455,(R (R Z1877 u33 33) u45 45),Z3321,Z455⟩,⟨Z935,Z2239,Z3686,Z935⟩,⟨(R u86 Z1210 86),Z2656,Z3929,(R u86 Z1210 86)⟩⟩,⟨⟨(R u1 Z205 1),Z1529,Z2969,(R u1 Z205 1)⟩,⟨Z541,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3465,Z541⟩,⟨Z1038,(R u109 Z2317 109),Z3792,Z1038⟩,⟨Z1248,(R (R Z2724 u55 55) u61 61),Z4034,Z1248⟩⟩,⟨⟨(R Z295 u66 66),(R u92 Z1649 92),(R (R Z3094 u28 28) u59 59),(R Z295 u66 66)⟩,⟨(R Z643 u45 45),(R u109 Z2091 109),Z3543,(R Z643 u45 45)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2381 u112 112),Z3837,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z1311 u28 28),(R (R Z2776 u22 22) u50 50),Z4073,(R Z1311 u28 28)⟩⟩,⟨⟨Z381,(R (R Z1794 u97 97) u103 103),(R (R Z3225 u125 125) u128 128),Z381⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z2160 98),Z3596,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),(R (R Z2619 u55 55) u59 59),Z3883,(R Z1176 u95 95)⟩,⟨(R u92 (R (R Z1442 u84 84) u90 90) 92),(R Z2855 u103 103),Z4156,(R u92 (R (R Z1442 u84 84) u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,(R (R Z2934 u59 59) u61 61),(R u1 Z102 1)⟩,⟨(R (R Z510 u66 66) u90 90),(R u109 Z1898 109),Z3328,(R (R Z510 u66 66) u90 90)⟩,⟨(R Z940 u17 17),Z2257,Z3706,(R Z940 u17 17)⟩,⟨Z1217,Z2678,Z3939,Z1217⟩⟩,⟨⟨(R u1 Z212 1),Z1536,(R Z2991 u50 50),(R u1 Z212 1)⟩,⟨Z554,(R u39 Z2017 39),Z3491,Z554⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R u109 Z2327 109) u125 125),Z3803,(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z1259 u17 17),Z2732,Z4044,(R Z1259 u17 17)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1735 98),(R u92 Z3113 92),(R u39 Z310 39)⟩,⟨(R u109 Z654 109),(R u109 Z2103 109),Z3560,(R u109 Z654 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3858,(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R u86 Z2783 86),Z4077,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1802 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u1 Z417 1)⟩,⟨Z815,Z2174,Z3618,Z815⟩,⟨(R Z1181 u95 95),Z2632,Z3900,(R Z1181 u95 95)⟩,⟨Z1452,Z2874,Z4161,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1506,Z2948,(R u65 Z126 65)⟩,⟨Z522,(R u34 Z1922 34),Z3339,Z522⟩,⟨Z962,Z2269,Z3749,Z962⟩,⟨(R u86 Z1224 86),(R (R Z2696 u84 84) u114 114),Z3950,(R u86 Z1224 86)⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1546 86),Z3003,(R u65 Z233 65)⟩,⟨(R u92 Z603 92),Z2056,Z3500,(R u92 Z603 92)⟩,⟨(R u86 Z1058 86),(R (R Z2351 u45 45) u48 48),Z3810,(R u86 Z1058 86)⟩,⟨Z1277,(R Z2748 u125 125),Z4049,Z1277⟩⟩,⟨⟨(R u15 Z317 15),Z1746,(R Z3198 u61 61),(R u15 Z317 15)⟩,⟨Z671,(R u34 Z2119 34),Z3575,Z671⟩,⟨Z1129,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3866,Z1129⟩,⟨(R u92 Z1370 92),(R u86 Z2795 86),(R (R Z4135 u48 48) u112 112),(R u92 Z1370 92)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1828 98),(R u63 Z3266 63),(R u1 Z424 1)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z2196 u47 47) u59 59),Z3633,(R (R Z826 u79 79) u112 112)⟩,⟨Z1189,(R Z2642 u123 123),Z3912,Z1189⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2884 u55 55),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1479,(R Z2907 u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z449 65),Z1852,Z3317,(R u65 Z449 65)⟩,⟨Z924,Z2223,Z3680,Z924⟩,⟨Z1200,Z2652,Z3918,Z1200⟩⟩,⟨⟨Z172,Z1516,Z2965,Z172⟩,⟨(R u15 Z530 15),(R u98 Z1943 98),Z3462,(R u15 Z530 15)⟩,⟨(R u18 Z983 18),(R u109 Z2307 109),Z3774,(R u18 Z983 18)⟩,⟨Z1242,Z2719,Z4019,Z1242⟩⟩,⟨⟨Z275,(R (R Z1630 u16 16) u31 31),Z3071,Z275⟩,⟨(R u15 Z621 15),Z2080,Z3539,(R u15 Z621 15)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u109 Z2365 109),Z3829,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2755,Z4061,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z332,Z1781,Z3222,Z332⟩,⟨Z722,(R u98 Z2151 98),Z3591,Z722⟩,⟨(R (R Z1153 u31 31) u55 55),Z2604,Z3880,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u92 Z1430 92),(R u127 Z2843 127),(R (R Z4140 u48 48) u112 112),(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1496 u95 95) u125 125),Z2912,(R u1 Z99 1)⟩,⟨Z469,(R u109 Z1886 109),Z3323,Z469⟩,⟨Z936,Z2243,Z3697,Z936⟩,⟨(R u86 Z1211 86),Z2665,(R (R Z3931 u48 48) u112 112),(R u86 Z1211 86)⟩⟩,⟨⟨(R u1 Z206 1),Z1530,Z2972,(R u1 Z206 1)⟩,⟨Z542,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3467,Z542⟩,⟨Z1039,(R (R u109 Z2323 109) u125 125),Z3793,Z1039⟩,⟨Z1251,(R (R Z2726 u55 55) u61 61),Z4035,Z1251⟩⟩,⟨⟨Z300,(R (R Z1656 u95 95) u128 128),(R (R Z3096 u28 28) u59 59),Z300⟩,⟨Z650,Z2093,Z3547,Z650⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u127 (R u109 Z2420 109) 127),Z3841,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1341,(R (R Z2779 u22 22) u50 50),Z4074,Z1341⟩⟩,⟨⟨Z400,(R (R Z1795 u97 97) u103 103),(R (R Z3226 u125 125) u128 128),Z400⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z2161 98),Z3613,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),(R (R Z2620 u55 55) u59 59),Z3884,(R Z1177 u95 95)⟩,⟨(R u92 (R (R Z1444 u84 84) u90 90) 92),Z2859,Z4157,(R u92 (R (R Z1444 u84 84) u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1501,(R (R Z2935 u59 59) u61 61),(R u1 Z103 1)⟩,⟨Z512,(R (R Z1901 u97 97) u103 103),Z3333,Z512⟩,⟨(R Z941 u17 17),Z2258,Z3719,(R Z941 u17 17)⟩,⟨Z1218,Z2679,Z3944,Z1218⟩⟩,⟨⟨Z218,(R u86 Z1540 86),Z2992,Z218⟩,⟨Z558,(R u39 Z2018 39),Z3495,Z558⟩,⟨(R u86 Z1051 86),(R (R u109 Z2328 109) u125 125),Z3805,(R u86 Z1051 86)⟩,⟨(R Z1260 u17 17),Z2736,Z4045,(R Z1260 u17 17)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),(R u15 Z314 15)⟩,⟨(R u109 Z663 109),Z2106,Z3564,(R u109 Z663 109)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3860,(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R u86 Z2788 86),Z4078,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1813 34),(R u127 Z3260 127),(R u1 Z420 1)⟩,⟨Z817,(R (R Z2191 u47 47) u59 59),Z3619,Z817⟩,⟨Z1182,Z2633,Z3902,Z1182⟩,⟨Z1453,(R Z2880 u55 55),Z4163,Z1453⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1507,(R (R Z2959 u123 123) u125 125),(R u65 Z127 65)⟩,⟨(R u15 Z524 15),(R u98 Z1932 98),Z3341,(R u15 Z524 15)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2275 u112 112),Z3756,(R (R Z964 u81 81) u84 84)⟩,⟨Z1235,(R (R Z2697 u84 84) u114 114),(R (R Z3952 u48 48) u112 112),Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1606,(R (R Z3013 u90 90) u114 114),(R u65 Z237 65)⟩,⟨Z613,(R (R Z2058 u103 103) u112 112),Z3517,Z613⟩,⟨Z1063,(R u109 Z2361 109),Z3813,Z1063⟩,⟨Z1280,(R Z2750 u125 125),Z4050,Z1280⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u39 Z1752 39),(R Z3199 u61 61),(R u39 (R u15 Z318 15) 39)⟩,⟨Z681,(R u34 Z2122 34),Z3577,Z681⟩,⟨Z1130,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3868,Z1130⟩,⟨(R u92 Z1375 92),(R u86 Z2799 86),(R (R Z4136 u48 48) u112 112),(R u92 Z1375 92)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1836 98),(R u63 Z3268 63),(R u1 Z426 1)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2217 u123 123),Z3635,(R (R Z827 u79 79) u112 112)⟩,⟨Z1190,(R Z2644 u123 123),Z3913,Z1190⟩,⟨(R (R Z1470 u31 31) u61 61),Z2895,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376620322962) (lf 9298154428528259072156) (lf 105562780467216)) (node (lf 1543675923) (lf 846779546229620890) (lf 129207851638955) (lf 1543675923)) (node (lf 981886983751221386) (lf 15638077641) (lf 16577880295) (lf 981886983751221386)) (node (lf 1035927981128999046) (lf 16443416787) (lf 3309863) (lf 1035927981128999046))) (node (node (lf 7305658333200028598407) (lf 1396146674501828646) (lf 1013431976714698912) (lf 1523770)) (node (lf 86321931657363) (lf 106115557187757) (lf 1135037413930401964) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 5436448781) (lf 1121530463204868280) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 123709622395033) (lf 3506497) (lf 129205167038635))) (node (node (lf 10403045515) (lf 66524816023607) (lf 127008828350631) (lf 2064508)) (node (lf 84628054252200188107210772) (lf 9298023808194401632412) (lf 1666395641519816786) (lf 84628054252200188107210772)) (node (lf 6510092321) (lf 122059348295822) (lf 2015454) (lf 6510092321)) (node (lf 1400999) (lf 999920078253867210) (lf 3318163) (lf 1400999))) (node (node (lf 9731956875) (lf 136902151184553) (lf 128108608430249) (lf 138554169589866)) (node (lf 3959660571) (lf 1745101) (lf 68727329415253) (lf 3959660571)) (node (lf 368681) (lf 8855446076609772716176) (lf 3178773) (lf 368681)) (node (lf 32439284424723) (lf 68725987057693) (lf 3359091) (lf 32439284424723)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 1843297) (lf 85772107743256)) (node (lf 10134659219) (lf 102816283967642) (lf 129207784521898) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 1663051) (lf 2039929) (lf 85837127663781805736280076)) (node (lf 1384615) (lf 16443482325) (lf 3408183) (lf 1384615))) (node (node (lf 92919001325703) (lf 101717107957927) (lf 194620672491619) (lf 1572928)) (node (lf 954862087519248530) (lf 139100906021045) (lf 876647) (lf 954862087519248530)) (node (lf 157232310468622) (lf 14832771277) (lf 1711436585662906428) (lf 157232310468622)) (node (lf 129205167022219) (lf 1008925627771322520) (lf 3260741) (lf 129205167022219))) (node (node (lf 13624369291) (lf 66524816023577) (lf 1044962122311188646) (lf 131956025983066)) (node (lf 101715631349911) (lf 1441187618913452064) (lf 135806129692851) (lf 101715631349911)) (node (lf 53330676293649) (lf 62128917192721) (lf 3227907) (lf 53330676293649)) (node (lf 1417361) (lf 1810525) (lf 3473761) (lf 1417361))) (node (node (lf 1187983) (lf 9150449853405433594008) (lf 136904835670185) (lf 1187983)) (node (lf 3959644171) (lf 15503777927) (lf 136905641320661) (lf 3959644171)) (node (lf 1482925) (lf 1522279351851835410) (lf 3490077) (lf 1482925)) (node (lf 100617462112403) (lf 123709890977949) (lf 3252619) (lf 100617462112403)))) (node (node (node (lf 2617434119) (lf 16443154611) (lf 123710025212121) (lf 105563585773596)) (node (lf 12013723795) (lf 35738222026781) (lf 132507057873101) (lf 12013723795)) (node (lf 103914386186389) (lf 15772262603) (lf 13872496542763149099064) (lf 103914386186389)) (node (lf 1908905) (lf 53332287332377) (lf 3440955) (lf 1908905))) (node (node (lf 1006739467) (lf 828762948696850582) (lf 16242262243) (lf 131954281152576)) (node (lf 3691192343) (lf 106115557138589) (lf 1657386792527921232) (lf 3691192343)) (node (lf 2214830097) (lf 15906480269) (lf 139104664395965) (lf 2214830097)) (node (lf 1417387) (lf 1558295504352788506) (lf 3342667) (lf 1417387))) (node (node (lf 86321394720907) (lf 136902151184567) (lf 66527500755017) (lf 131956428636256)) (node (lf 119309428072601) (lf 175926222979104) (lf 133605898215603) (lf 119309428072601)) (node (lf 123705863938193) (lf 16174948553) (lf 3449251) (lf 123705863938193)) (node (lf 1974441) (lf 53332555816989) (lf 3309923) (lf 1974441))) (node (node (lf 44531361898509) (lf 1414163272303001642) (lf 1925227) (lf 44531361898509)) (node (lf 102814874558603) (lf 7047094345) (lf 139104933028021) (lf 102814874558603)) (node (lf 1324114368224616454) (lf 133055135768722) (lf 3440927) (lf 1324114368224616454)) (node (lf 102816619585683) (lf 139103322218709) (lf 3219847) (lf 102816619585683)))) (node (node (node (lf 13355835527) (lf 12685058197) (lf 123709890961569) (lf 126454307012636)) (node (lf 14161436819) (lf 68723839311925) (lf 130307900154029) (lf 14161436819)) (node (lf 103914654638221) (lf 1053962173263995018) (lf 1121531563521933496) (lf 103914654638221)) (node (lf 12550774955) (lf 136904298930389) (lf 3375425) (lf 12550774955))) (node (node (lf 5033517067) (lf 1107986125593821334) (lf 6913024039) (lf 1917034)) (node (lf 100615582834823) (lf 139100905906333) (lf 16175145169) (lf 100615582834823)) (node (lf 4362346521) (lf 122059750981830) (lf 139104597278908) (lf 4362346521)) (node (lf 1417357) (lf 121510733439131) (lf 3359067) (lf 1417357))) (node (node (lf 1171471) (lf 106115288703129) (lf 132506789404873) (lf 136354877866086)) (node (lf 7969822186296669536392) (lf 696397) (lf 1099011914909499570) (lf 7969822186296669536392)) (node (lf 864779649611399312) (lf 132506252353741) (lf 3383707) (lf 864779649611399312)) (node (lf 12953428113) (lf 68725987057749) (lf 3285391) (lf 12953428113))) (node (node (lf 14026940553) (lf 103916399648939) (lf 7181459499) (lf 14026940553)) (node (lf 120409073868939) (lf 14564270279) (lf 1135043461982617780) (lf 120409073868939)) (node (lf 12282290311) (lf 7852466261) (lf 3227941) (lf 12282290311)) (node (lf 837769598330101906) (lf 139103322218653) (lf 3539325) (lf 837769598330101906))))) (node (node (node (node (lf 1138823) (lf 1482805) (lf 15101321435) (lf 1179664)) (node (lf 1812127763) (lf 103366643826858) (lf 129758144512202) (lf 1812127763)) (node (lf 1286173) (lf 14027399305) (lf 16577880247) (lf 1286173)) (node (lf 1384489) (lf 14295916693) (lf 3457321) (lf 1384489))) (node (node (lf 1122313) (lf 1396146674501828630) (lf 1013431976446263456) (lf 123157785346106)) (node (lf 99516339626131) (lf 106115557187741) (lf 1135039063399170220) (lf 99516339626131)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 2072701) (lf 8117414155484147122316)) (node (lf 12550758539) (lf 136904298930329) (lf 3522881) (lf 12550758539))) (node (node (lf 11476787339) (lf 66524279136297) (lf 135805189808295) (lf 123159932829786)) (node (lf 84628054252200188107194376) (lf 9298010295745849426076) (lf 1666395641519816754) (lf 84628054252200188107194376)) (node (lf 35736342732817) (lf 1712209) (lf 3162371) (lf 35736342732817)) (node (lf 1400975) (lf 999920078253867162) (lf 3375457) (lf 1400975))) (node (node (lf 9731956875) (lf 136902151184537) (lf 136905372803273) (lf 138554572243056)) (node (lf 6107144219) (lf 14228750536) (lf 68727597867093) (lf 6107144219)) (node (lf 160532187676712) (lf 1728595) (lf 3277077) (lf 160532187676712)) (node (lf 63225878470707) (lf 68725718556701) (lf 3391859) (lf 63225878470707)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 1585320401323098144) (lf 105563317338136)) (node (lf 10403094675) (lf 1548349) (lf 1941613) (lf 10403094675)) (node (lf 103914654638235) (lf 58829979623499) (lf 1693419988130267192) (lf 103914654638235)) (node (lf 12416524455) (lf 14832803989) (lf 3424567) (lf 12416524455))) (node (node (lf 110511187435657) (lf 101717107957911) (lf 133606435250403) (lf 123158187999296)) (node (lf 1237015) (lf 103916399599773) (lf 201218144944230) (lf 1237015)) (node (lf 157232310435854) (lf 15906513101) (lf 1711436585126035516) (lf 157232310435854)) (node (lf 1053944578930204810) (lf 1117012018828214424) (lf 3293509) (lf 1053944578930204810))) (node (node (lf 13624500363) (lf 106115288719541) (lf 1108013067185733798) (lf 138553095848026)) (node (lf 119307817394327) (lf 175926223011896) (lf 134706483716275) (lf 119307817394327)) (node (lf 88521223381137) (lf 15101206733) (lf 3293443) (lf 88521223381137)) (node (lf 1974445) (lf 53332555817045) (lf 3490145) (lf 1974445))) (node (node (lf 1171595) (lf 9150449853405433495704) (lf 1080992019110232232) (lf 1171595)) (node (lf 6107389979) (lf 126457260597382) (lf 136905641320629) (lf 6107389979)) (node (lf 12081004712) (lf 133605361361107) (lf 3522845) (lf 12081004712)) (node (lf 133602945179827) (lf 139103053766869) (lf 3424633) (lf 133602945179827)))) (node (node (node (lf 13355786375) (lf 12685090997) (lf 123710025212113) (lf 1277980)) (node (lf 14161207443) (lf 68723839311931) (lf 132507057873069) (lf 14161207443)) (node (lf 121506572230805) (lf 15772377291) (lf 136905775554777) (lf 121506572230805)) (node (lf 1400875) (lf 66526963769417) (lf 3506491) (lf 1400875))) (node (node (lf 2885804043) (lf 1107986675685277862) (lf 1892455) (lf 1785946)) (node (lf 3691175955) (lf 139101174472885) (lf 132507057856721) (lf 3691175955)) (node (lf 4362346525) (lf 8707854109071898132620) (lf 139104127525053) (lf 4362346525)) (node (lf 12684992683) (lf 122610379350227) (lf 3162451) (lf 12684992683))) (node (node (lf 95118293082253) (lf 101717107875993) (lf 66527500754985) (lf 138553498501216)) (node (lf 6789122479188201341064) (lf 12953559225) (lf 1108019665061036242) (lf 6789122479188201341064)) (node (lf 123708011454621) (lf 16175079633) (lf 3482023) (lf 123708011454621)) (node (lf 1581201) (lf 68725718605909) (lf 3342691) (lf 1581201))) (node (node (lf 10035389081661512712200) (lf 1414163272303001626) (lf 7315742819) (lf 10035389081661512712200)) (node (lf 120407060603019) (lf 5436416009) (lf 139104664330421) (lf 120407060603019)) (node (lf 12282306727) (lf 133055538421906) (lf 3490079) (lf 12282306727)) (node (lf 133603213631667) (lf 123709890928797) (lf 3375485) (lf 133603213631667)))) (node (node (node (lf 11208417415) (lf 16443220149) (lf 123709890896033) (lf 128653330300956)) (node (lf 1220629) (lf 68723839311917) (lf 139104396091597) (lf 1220629)) (node (lf 6936696433977169445004) (lf 5436448843) (lf 1121531563521802424) (lf 6936696433977169445004)) (node (lf 11611234443) (lf 123709622493337) (lf 3408193) (lf 11611234443))) (node (node (lf 10403029131) (lf 1515577) (lf 128108608643239) (lf 1966192)) (node (lf 83573018345606) (lf 7084401006900703232156) (lf 132506990739664) (lf 83573018345606)) (node (lf 6509830169) (lf 114362766901390) (lf 139104060407996) (lf 6509830169)) (node (lf 1941677) (lf 121510733373595) (lf 3391835) (lf 1941677))) (node (node (lf 1140973579) (lf 136902151184565) (lf 132506789404841) (lf 138553901154406)) (node (lf 7969822190145161576584) (lf 178126521466952) (lf 1108019114164240562) (lf 7969822190145161576584)) (node (lf 1008894837687255184) (lf 123709085556881) (lf 3211535) (lf 1008894837687255184)) (node (lf 12953395345) (lf 53332555767837) (lf 3309935) (lf 12953395345))) (node (node (lf 14027071633) (lf 103916399648923) (lf 7181262891) (lf 14027071633)) (node (lf 981870491076804746) (lf 15638012103) (lf 16712130803) (lf 981870491076804746)) (node (lf 15503646887) (lf 7852433429) (lf 3309861) (lf 15503646887)) (node (lf 1089973376620331187) (lf 139103053717661) (lf 3383707) (lf 1089973376620331187))))) (node (node (node (node (lf 1204359) (lf 3557187605) (lf 1843423) (lf 123154966773776)) (node (lf 3422740499) (lf 103366643826842) (lf 129758144512170) (lf 3422740499)) (node (lf 85837127537679366701088780) (lf 15638143177) (lf 16577781943) (lf 85837127537679366701088780)) (node (lf 7046766631) (lf 14832836821) (lf 3309867) (lf 7046766631))) (node (node (lf 40134926016521) (lf 1396146674501730326) (lf 1013430876934635680) (lf 126456320278586)) (node (lf 99516339658901) (lf 139101174472891) (lf 925803) (lf 99516339658901)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 1711436585663037532) (lf 8117414157133615890572)) (node (lf 15772115115) (lf 136903761928345) (lf 3547567) (lf 15772115115))) (node (node (lf 13624270987) (lf 66524279136281) (lf 1108013067185963206) (lf 126458467762266)) (node (lf 88520954929301) (lf 9298023808193998979228) (lf 1666395641519685682) (lf 88520954929301)) (node (lf 53330676293661) (lf 53331750395921) (lf 3187075) (lf 53330676293661)) (node (lf 11409866894) (lf 999920078253801626) (lf 3408225) (lf 11409866894))) (node (node (lf 9731956871) (lf 136901614182553) (lf 136905372803241) (lf 9731956871)) (node (lf 50031738724379) (lf 15503794375) (lf 13724918087124272185396) (lf 50031738724379)) (node (lf 1417385) (lf 63228026200147) (lf 3424537) (lf 1417385)) (node (lf 63225610002451) (lf 68725718491165) (lf 3424627) (lf 63225610002451)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 1585320401323032608) (lf 1245208)) (node (lf 12013707411) (lf 35738222026805) (lf 13429734148749316948012) (lf 12013707411)) (node (lf 121506840682651) (lf 1486246156249423882) (lf 1693419988130136120) (lf 121506840682651)) (node (lf 15637749927) (lf 1777753) (lf 3359035) (lf 15637749927))) (node (node (lf 900812294115631238) (lf 101717107859607) (lf 15705358563) (lf 126456722931776)) (node (lf 1677910035) (lf 139100906021037) (lf 1974385) (lf 1677910035)) (node (lf 1318945) (lf 14027432077) (lf 139104664527069) (lf 1318945)) (node (lf 1417261) (lf 1558296054712647706) (lf 3342661) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 101717107974297) (lf 1108012517094375590) (lf 126458870415456)) (node (lf 119309428007061) (lf 1441187618913452064) (lf 134706483585203) (lf 119309428007061)) (node (lf 106113677893785) (lf 16174948557) (lf 3326211) (lf 106113677893785)) (node (lf 1581225) (lf 53332555817037) (lf 3514795) (lf 1581225))) (node (node (lf 1171591) (lf 9150449853405299277976) (lf 1117020816129196200) (lf 1171591)) (node (lf 102814874558611) (lf 1646665) (lf 139104664576181) (lf 102814874558611)) (node (lf 1368103) (lf 133605361344659) (lf 3359007) (lf 1368103)) (node (lf 102816485367955) (lf 139103053766861) (lf 3449251) (lf 102816485367955)))) (node (node (node (lf 10134610055) (lf 12416622741) (lf 123710025212065) (lf 119857237147676)) (node (lf 12013756563) (lf 33539064438813) (lf 139104127639757) (lf 12013756563)) (node (lf 121506572230797) (lf 14698504331) (lf 136905641107641) (lf 121506572230797)) (node (lf 58827831861259) (lf 66526963769369) (lf 3522875) (lf 58827831861259))) (node (node (lf 5033287691) (lf 1107986675685277846) (lf 7047274595) (lf 1835104)) (node (lf 3691175943) (lf 139101174472877) (lf 16175177961) (lf 3691175943)) (node (lf 6509830173) (lf 14966939791) (lf 139104597410012) (lf 6509830173)) (node (lf 15906218155) (lf 122610379350219) (lf 3342675) (lf 15906218155))) (node (node (lf 112710479126669) (lf 136901614297257) (lf 66528037642281) (lf 128658296356966)) (node (lf 7969714099905612644488) (lf 12953559201) (lf 1108019665061036210) (lf 7969714099905612644488)) (node (lf 123705863905425) (lf 15101206673) (lf 3514795) (lf 123705863905425)) (node (lf 1974465) (lf 68725718605901) (lf 3244397) (lf 1974465))) (node (node (lf 79724190736521) (lf 1414163272302936090) (lf 7315742795) (lf 79724190736521)) (node (lf 120409073885339) (lf 7047159881) (lf 1117027414004367540) (lf 120409073885339)) (node (lf 15503532199) (lf 5973385299) (lf 3522847) (lf 15503532199)) (node (lf 133602945163411) (lf 139103322218701) (lf 3391869) (lf 133602945163411)))) (node (node (node (lf 13355901063) (lf 16443154581) (lf 1013431976714764496) (lf 138548935098396)) (node (lf 10182981059645284720658) (lf 68723839311901) (lf 132507057627309) (lf 10182981059645284720658)) (node (lf 8117288054694580748428) (lf 5167996941) (lf 9187586568371679461560) (lf 8117288054694580748428)) (node (lf 15772000427) (lf 136903762026649) (lf 3440961) (lf 15772000427))) (node (node (lf 11476770955) (lf 35737953558569) (lf 135805190037703) (lf 1982578)) (node (lf 100065692762246) (lf 9298023808194401697964) (lf 1990771) (lf 100065692762246)) (node (lf 4362346513) (lf 122059750981774) (lf 1139544861982818492) (lf 4362346513)) (node (lf 15906349229) (lf 122610245066907) (lf 3490139) (lf 15906349229))) (node (node (lf 1140973575) (lf 136901614280857) (lf 136904835915977) (lf 131957099724906)) (node (lf 7969822190145161560200) (lf 1679561) (lf 2007157) (lf 7969822190145161560200)) (node (lf 1008911880453062800) (lf 132506252353737) (lf 3244303) (lf 1008911880453062800)) (node (lf 1080969475229286544) (lf 68725987057741) (lf 3457393) (lf 1080969475229286544))) (node (node (lf 7674566190327676371080) (lf 103916399583387) (lf 130307900334283) (lf 7674566190327676371080)) (node (lf 981886983818403986) (lf 13490512009) (lf 16712130791) (lf 981886983818403986)) (node (lf 15503515783) (lf 14564368595) (lf 3326245) (lf 15503515783)) (node (lf 1089971177462849682) (lf 139103053652125) (lf 83572547584016) (lf 1089971177462849682))))) (node (node (node (node (lf 1204363) (lf 7852204085) (lf 1827035) (lf 126453501706256)) (node (lf 5570453523) (lf 103366643761306) (lf 129758144315562) (lf 5570453523)) (node (lf 85837127663781805736280084) (lf 8560262142083443769480) (lf 1117028513516142774) (lf 85837127663781805736280084)) (node (lf 10920940896786378440712) (lf 16443449557) (lf 3359031) (lf 10920940896786378440712))) (node (node (lf 84122371432583) (lf 1396146124410372118) (lf 1859683) (lf 131953878499386)) (node (lf 117108525703317) (lf 103916399665309) (lf 925799) (lf 117108525703317)) (node (lf 157232310468630) (lf 15906480331) (lf 1711436585663037500) (lf 157232310468630)) (node (lf 15771984011) (lf 1117015867454554312) (lf 3178821) (lf 15771984011))) (node (node (lf 11476885643) (lf 35737953542169) (lf 1108013067185963174) (lf 128657491050586)) (node (lf 119307280507029) (lf 1581121) (lf 1666395090623021106) (lf 119307280507029)) (node (lf 53330676293657) (lf 53331750363153) (lf 3195139) (lf 53330676293657)) (node (lf 1581229) (lf 999919527894007962) (lf 3440993) (lf 1581229))) (node (node (lf 9731956871) (lf 9150449853405433594024) (lf 132506789159081) (lf 9731956871)) (node (lf 3959644179) (lf 13490512007) (lf 139104933028083) (lf 3959644179)) (node (lf 1482921) (lf 1522266157712302098) (lf 3391773) (lf 1482921)) (node (lf 102816619602099) (lf 139103322218715) (lf 3309941) (lf 102816619602099)))) (node (node (node (lf 2617368583) (lf 12148170901) (lf 1585320401054597152) (lf 123155503644696)) (node (lf 10403111059) (lf 35738222026797) (lf 139104396091627) (lf 10403111059)) (node (lf 86322065875085) (lf 14698520779) (lf 1693419987324829752) (lf 86322065875085)) (node (lf 1515689) (lf 66526963769429) (lf 3391803) (lf 1515689))) (node (node (lf 1138699) (lf 100617327796375) (lf 16242229475) (lf 128655746220096)) (node (lf 1677910023) (lf 139100906021021) (lf 7584161873) (lf 1677910023)) (node (lf 2214830105) (lf 15906611405) (lf 139104664527037) (lf 2214830105)) (node (lf 7315234829) (lf 1558296054712582170) (lf 3162443) (lf 7315234829))) (node (node (lf 42333143965709) (lf 136901614297269) (lf 1908841) (lf 128657893703776)) (node (lf 101715631349897) (lf 175926223011872) (lf 135805995344083) (lf 101715631349897)) (node (lf 123705863938201) (lf 15101206729) (lf 3350935) (lf 123705863938201)) (node (lf 1384593) (lf 68725987057755) (lf 3539297) (lf 1384593))) (node (node (lf 1187857) (lf 1531963) (lf 1117024664621220008) (lf 1187857)) (node (lf 120407060603027) (lf 5973352521) (lf 139104933028053) (lf 120407060603027)) (node (lf 56628540153895) (lf 119860996235410) (lf 3408159) (lf 56628540153895)) (node (lf 133603213615283) (lf 139103053766813) (lf 3187075) (lf 133603213615283)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 123710025179345) (lf 123155772080156)) (node (lf 14161240211) (lf 68723570860061) (lf 139104127639725) (lf 14161240211)) (node (lf 121506840682645) (lf 15772246155) (lf 1121531563521933528) (lf 121506840682645)) (node (lf 1342130966025822218) (lf 12691900403601361141784) (lf 3350935) (lf 1342130966025822218))) (node (node (lf 2885902347) (lf 1107986675685179542) (lf 7047274535) (lf 1884262)) (node (lf 100615582834835) (lf 139100905971869) (lf 16175177937) (lf 100615582834835)) (node (lf 2214797329) (lf 14966907023) (lf 139104597409980) (lf 2214797329)) (node (lf 1548461) (lf 122610379350171) (lf 3293529) (lf 1548461))) (node (node (lf 918828891648401546) (lf 136901614297241) (lf 136905372803303) (lf 131956831289446)) (node (lf 7969822190145161576596) (lf 106115490054304) (lf 1108019665060905138) (lf 7969822190145161576596)) (node (lf 123708011454617) (lf 16174948497) (lf 3547567) (lf 123708011454617)) (node (lf 1974417) (lf 68725718605853) (lf 3309933) (lf 1974417))) (node (node (lf 14026940557) (lf 1414162721943142426) (lf 7315742763) (lf 14026940557)) (node (lf 120409073868947) (lf 14027399367) (lf 1135041812513849524) (lf 120409073868947)) (node (lf 127005875314855) (lf 5704933397) (lf 3178789) (lf 127005875314855)) (node (lf 133603213598867) (lf 123709890863261) (lf 3416479) (lf 133603213598867)))) (node (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 1013431976714764448) (lf 1490998)) (node (lf 10182981059645553156114) (lf 106115557187765) (lf 1080994218401956012) (lf 10182981059645553156114)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 1121531562716496056) (lf 8117414157133615939732)) (node (lf 102815948431499) (lf 136904298930377) (lf 3473729) (lf 102815948431499))) (node (node (lf 13624254603) (lf 35737953558553) (lf 135805190037671) (lf 2031736)) (node (lf 1253401) (lf 9298023808194401697948) (lf 64329148424243) (lf 1253401)) (node (lf 6509830161) (lf 122059750949006) (lf 2023647) (lf 6509830161)) (node (lf 15906218125) (lf 122610245001371) (lf 3539291) (lf 15906218125))) (node (node (lf 1215980696489771014) (lf 106115288604825) (lf 136904835915945) (lf 136355146301546)) (node (lf 1269787) (lf 1745097) (lf 68727597867123) (lf 1269787)) (node (lf 1008911880453030032) (lf 123709085524113) (lf 3522833) (lf 1008911880453030032)) (node (lf 1466419) (lf 53332555702301) (lf 3482023) (lf 1466419))) (node (node (lf 1204243) (lf 102816351084699) (lf 130307900334251) (lf 1204243)) (node (lf 981886983818403978) (lf 14564335817) (lf 16712130743) (lf 981886983818403978)) (node (lf 127005875298439) (lf 14832804051) (lf 3162407) (lf 127005875298439)) (node (lf 1089973376486105234) (lf 8265136760400524181660) (lf 85771570872336) (lf 1089973376486105234))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf2332c2ff05c5 0x15b2333c34105ee 0x19a62cc856d8bf6 0x17ec2cc466b824e) (w 0x19a633482ce8cdb 0x168a337c0eb024d 0x19c616885a38aae 0x15cc16885550b41)) (q (w 0x19d62f685ea8ce7 0xb4428586778b3a 0x17ac2f685c68cf3 0x19ee286840f0b8f) (w 0x170a33ec141081d 0x17ac286467f8ada 0x17ec2e145eb8aa2 0x1a0e2fd858c8d03))) (q (q (w 0x181e32b83490c0d 0x58c2d585c10af5 0xc4c1e0468585b6 0x1a2619186648d0f) (w 0x7122bac5570ae9 0x5e411b468b834a 0x7cc141468d8172 0x1a4605582348d1f)) (q (w 0x195e25284a90cad 0x1812349c0eb0251 0x22302c141027a 0x904110469583ee) (w 0x1a6614982ca8d2f 0x166234dc21709f1 0xb34138869d8d06 0x12ea34fc1410526)))) (q (q (q (w 0xdf434446a1891e 0xf141e1841f0842 0x5ec22346898806 0x158c2ec85a88d47) (w 0x16a61a984228ac7 0x172a2ecc5590be5 0x1a962d085cb8b9a 0xd7421146a7881a)) (q (w 0x15462a8858a8d53 0x166a2c5c67f0819 0xb3c355c5f50bee 0x3bc07980088d5b) (w 0x1ac62fd85b88d5f 0x15542c946b38b86 0x163e2fb858e8d6b 0x2235ac6b50b79))) (q (q (w 0x17ca35bc0ed01e2 0x1a9c16746b98d62 0xb6c2b1809c8d77 0xfc41a782e28ac7) (w 0x1af620f842307ea 0xfd435fc34b0841 0x1af41d0839b05c6 0xfc417146bd880a)) (q (w 0x1a9416743f587ea 0x1b0e11d80d88d83 0x3f607f800701f9 0x161a07fc34b05c5) (w 0x19dc28646c58bf6 0x1b2636285988d8f 0x77c13946cb844a 0x15462a885708d9b))))) (q (q (q (q (w 0x18a430f82410c7d 0x1b460bd82388d9f 0x17d21f6c3ed05c5 0x15542b945f58bee) (w 0x15ce0e6816a8aab 0x6dc31086d3853e 0x1b5e0e3816a8dab 0x15f236cc5a705b5)) (q (w 0x15022a7c1630a9e 0x1040e2457d8a06 0x25411480090db7 0x1b760cc82870506) (w 0x1b5a36fc4e70a35 0x6c414146e1839a 0x11c14142a18542 0x69424346e3850a))) (q (q (w 0x1b9e21584848dcb 0x16ea374c4050a81 0x115c31b46eb8bee 0x83411946ed8c76) (w 0x112a377c17b0dc2 0x5ec0e246f182f6 0xcf4175804b0de7 0x71237ac06b067e)) (q (w 0x1b6c14346f78346 0x44c05446db8346 0x1972054c08b0716 0x17721c5c4a9094e) (w 0xf5c32145538aa6 0xc1a2eec6170ca6 0x128a32ec35108b2 0xb841b046f98656)))) (q (q (q (w 0x163413a46fb85be 0x59c134458d8ab2 0x17b42f2426984d6 0xd04191831884d7) (w 0x17ec2f04323867e 0x14a435582cc8bcb 0x1bf60ef82828bf7 0x18f22ecc5d90bc1)) (q (w 0xa1237fc6370a02 0xb32380c20b0426 0x1a7413947038b32 0x1c1e2f785428e0b) (w 0x1c260b180010aee 0x178a385c3950a19 0x13f431f45e38bee 0x1bfc320863709be))) (q (q (w 0x15642f084c28e1b 0x18da2acc59903be 0xb3a2f0c63f09fa 0x13ec31e470f8b32) (w 0x150c00047118c7e 0xbdc17545438a8a 0x6aa2a2c341067a 0x9d2389c1c50362)) (q (w 0x1b4357469d8d3a 0x1c561a882e28d5f 0x14a22abc5570b29 0x914385459589be) (w 0x11c02484888e17 0x1c6624584848e2f 0x122238dc3130681 0x121238ec043008a)))))) (q (q (q (q (q (w 0x123c29a471f891e 0x13f427d842e8e43 0x140c282842e8e47 0xfae1f583ec8e4b) (w 0x7121f6c6c90445 0x78c13946c9808e 0x1ca625b849e8e4f 0x16ce2d385ef0b65)) (q (w 0x16ba395c2db06ce 0xd4c20e45af8bde 0x3fe1a780fe8e5b 0xb8a1a7c38505c5) (w 0x644236430f861e 0xe1c171446d8976 0xaee0db82ba8e5f 0x147a398c39f05c5))) (q (q (w 0x69c0e247338322 0x1cde1a983388e6b 0xb6c00087070b4d 0xd761ae82e28b4f) (w 0x1c1e2118329083d 0xeae16e82e10756 0x184a39cc1f30511 0x102a39dc63301ca)) (q (w 0xd2420746c18d82 0x7cc28182388e7b 0x1b7e27d86de8e7f 0x14e23a0c3130671) (w 0x19fc205474387ce 0x136a3a3c1270e8b 0x7a411a474983e6 0x1d362fb856e8e97)))) (q (q (q (w 0xb323a7c29d0599 0x101439b46c78d8e 0x1d460a682d68e6f 0x19bc2ddc74d0b75) (w 0x14623a6c0eb075e 0xe6c171475389fa 0xe6439843a18742 0xd661ac835c8e63)) (q (w 0xd76108821b0505 0x49a33fc67f081d 0xf3c1d7475581c2 0x1d660c481c48eaf) (w 0x1ace1d686b30815 0xc342a685970b61 0x7cc26a45b18002 0x1d7609682cc8eb7))) (q (q (w 0xa1a3afc3170911 0x154411147618516 0x19fc0934551824e 0x1d8e0d487388cff) (w 0x1d960bb845b088d 0xb6a3b3c2a30ea1 0x1a042c345ad8b5a 0x1a06355852a8b0f)) (q (w 0x1d3e2e785a30e9d 0x6619e80190671 0xb5a12bc2570a35 0x64175476982ae) (w 0x24c11a476b8672 0x1dbe174844c8edb 0x145a3b8c21b0509 0xc443b5451788ae))))) (q (q (q (q (w 0x1dd60c6846a8ee7 0x1dde27581eb09ad 0xb6a3bcc0eb075d 0x101c2a045ab8b56) (w 0xb6e2d982da8ef7 0xf1a2d9c5cd0b79 0x19b42dc45bd81f2 0x19b63a7840a8b73)) (q (w 0x1d3e21083850845 0x1502396c4050e59 0x115c25d477d8a02 0x1e0606f82888eff) (w 0x1e0e11a801b0465 0x1bc2128c2510a35 0x140c3a446f18a0a 0x145e27e85168e93))) (q (q (w 0x1a1a32ec2e50cb9 0xb4c3774687880e 0x1bbe09b866e85a7 0x22a5c54b0001) (w 0x151c000454d8a9a 0x62a480008a8f 0x58a2a4c57702c5 0x15ec0b145778af2)) (q (w 0x61e2c1818682c7 0x159a255c5db0955 0x17b42b245678bee 0x61e2ef81868acb) (w 0x157a2b4c5cd0ad1 0x16942b5455f8b4a 0x15e62f7857e8ad7 0x22a3c5f10a8d)))) (q (q (q (w 0x17a42bb40018bd2 0x15ee2e085b68aef 0x16aa2a5c5c10a95 0x165c2a6457f8b82) (w 0x160e19587288a9b 0x1bd2169c50505a5 0x163c13945978006 0x12860dd84a08b4b)) (q (w 0x16ae1b7809909a9 0x114622884530d09 0x136a229c5a50add 0xc622d2c4d50702) (w 0x16de19f8339008a 0x153a2e0c4a10975 0x1ae41d7454f8536 0x1a0416745cd8a56))) (q (q (w 0xd6c0a884208bb7 0x19dc287415187ee 0x12ec227850f85a2 0x17a61b184d68bbf) (w 0x115c25d848b0bb5 0x17b635c83ac8bb7 0x15022f7c23b05ad 0x17b429445f189fa)) (q (w 0x12fe25f83ac8bdb 0x14a22a8c1e30aa1 0x137c1eb829d0d5a 0x6d60da84a28bef) (w 0x1a4233bc4830912 0x14142a0468183be 0x12342bf85d68d23 0x1ab601680d88baf))))))) (q (q (q (q (q (q (w 0x14ea33bc3130ced 0x113c25d46f58436 0x1e160a286c08e53 0x11b21b4c2db06d1) (w 0xff417147878652 0x62422343fb87f6 0x12362ea848c8f13 0x12ea2eac3630759)) (q (w 0x13523c5c2fb05ee 0x21c1b3478d89da 0x102a043c4c30982 0x21a352c2cd0d4a) (w 0xbec223408785b6 0xa443c242db889a 0x1e3e10681fc8f0b 0xa1a2c5c58b024d))) (q (q (w 0x1e4e0d4879181e2 0x1e561e2809706e1 0xa1a3cbc3590841 0x11642e047998342) (w 0xd8c262445985ba 0x140c0f982328f37 0x122419781b48f3b 0x13743a941b58906)) (q (w 0x17d416685290476 0x10342e785c50b46 0x176e22b85db0686 0xb8a3cfc4910905) (w 0x117422247a188c6 0xe941ce82e28f47 0xe141948664873b 0x1e9624884ba8ccb)))) (q (q (q (w 0xf023d3c0e104e9 0x3bc1e147958f2a 0x1eae14982ce8f53 0x1eb6278824f0a31) (w 0x1ebe24b82ad0a75 0x1ec627882a90a71 0xa0c143809503f9 0x1ece127851a83fb)) (q (w 0x1ed615381e70509 0x1ede24b82b90a75 0x1ee6232818f0a3d 0x1e923ddc2930d81) (w 0x13ac3d947a586b2 0x68414147b389f6 0xbfc22c47bd83e6 0x1f0605881268f7f))) (q (q (w 0xa123e1c32905c5 0x7bc26b47c583e6 0x6dc14147c789d6 0x16ae2d584d28f93) (w 0x19dc0da82e10f29 0x19de0c8846a836b 0x1f2e19c82f90ed5 0xc32343c37d0d0d)) (q (w 0x6d2186c6d90b5e 0x4c06c41b58626 0xcf2009c2eb003a 0xe1434345af8086) (w 0x1e7e188879e8d0f 0x13922e3c5c70815 0xd3a272c57f0bce 0xde4272434f864a))))) (q (q (q (q (w 0xbec19c42098412 0x14ac10485248673 0xdb407b83c68413 0x139619384ba86f3) (w 0x17021a6c34d0e29 0x179e171835108c6 0x173a38ac2dd0ee5 0x11dc13847738ce2)) (q (w 0x12823e6c2930a56 0x13942e044a1864e 0x1286250846c89cb 0x1dba3e7c2e90681) (w 0xdb43d447d182fe 0x5fc174844a8f53 0x117c132851e82ff 0xb943d147d389fa))) (q (q (w 0x1e8e239852685cb 0xa123eac4df0d8d 0x1ad413a47d78d2a 0x1f6e278851a8fb3) (w 0x14e23eec4f10a71 0xe1c27b47df89da 0x15023f1c5190fc3 0x3941d647e589fe)) (q (w 0x1fa627f851e8fcf 0x1fae00d80930011 0x121a3ddc3cf0f75 0x1dcc20747ed834e) (w 0x68c14347ef8492 0x19b61f0866c8fe3 0x1fce14e83e10d81 0x1eaa3fac1a50511)))) (q (q (q (w 0x1a923fbc3cf0d4e 0x1532352c3950492 0x14a23fcc0e701d2 0x81e14c82cd040e) (w 0x1a76149869d0f55 0x1fee1fb83f305c5 0x91e14682470599 0x5aa3fec3270675)) (q (w 0x101c3a047ff8396 0x20060e8816a8e83 0x132401c1c3090d 0x694143404d834e) (w 0x201e0368008900b 0xc54404c06b0681 0x20361be836e9017 0x203e3ac81810389))) (q (q (w 0x1cc2408c01f0389 0x14921ccc3990f4a 0x13642834525879e 0x96416b47a5885a) (w 0x7dc14248138562 0x5460a883a0902b 0x60240bc2b105ad 0x13ac26a41818886)) (q (w 0x254141481983de 0xcbc236481b850e 0x207e0718128903b 0x130a1f5c3eb0785) (w 0x834162482183c6 0x1b2c1684823836e 0x209604880088d97 0xf1c1e2837f0f85)))))) (q (q (q (q (q (w 0x134c10881f88f87 0x5ec11b41f989b6 0x1b2e11f86ca89a7 0x1f0a413c3ef0c25) (w 0xbde1a0833d05ee 0xffa3e1c363098d 0x20a629c8537065e 0x8821b0c32906c1)) (q (w 0x84429b482b83c6 0xdc41bf83c4905b 0x6ec24f43718b7a 0xbec19f45bd8a6e) (w 0x3fa17dc3510b82 0x108207fc42307e6 0xc9c24445c1869e 0x4fc300482f890a))) (q (q (w 0xf8420548318c56 0x20d60c785189067 0x1212249c4930909 0x20e60d088378376) (w 0x13d241dc1a30011 0x13d629d85370712 0x8e241ec19902d5 0x1a6a41fc1790172)) (q (w 0x143234dc4d50b4a 0x6cc14245c78b8e 0x141422648418512 0x211621584469087) (w 0x7f2423c2130505 0xdfc1b74849855a 0x67424b84849097 0x6640db8286909b)))) (q (q (q (w 0x211e1058846909f 0x18761e783d10c39 0x492428c1790389 0xcb61fb8421065a) (w 0x187430a83e10c95 0x192e27385368c3b 0x1222429c32f093d 0x14043d24855834a)) (q (w 0x17a626e85e88f4b 0x215e16e82df0801 0x10b22eec61d0bb9 0x136426b81a50a02) (w 0x187640a80971036 0x205629b88530a71 0x14341e4838d083d 0xee61dc884a90a7))) (q (q (w 0xd6e1ad835f05c5 0x1dd21afc19d0925 0x1dd628c851b060a 0x86c1ae80470509) (w 0xd6422c48598422 0x1bd4390485b85be 0x1dcc20546f5891e 0x217e1ac841c90bb)) (q (w 0x1fa2232c4651069 0x117c3c4483584aa 0xc5c0d384888f13 0x218e0c8844690c3) (w 0x1a419e486582ea 0xb02433c40506aa 0x11ba15fc2bf02d2 0xe5430642c18602))))) (q (q (q (q (w 0x2640ff43958c6a 0x11aa266c211099a 0x18fa434c3010972 0x844119486b872a) (w 0x17662ec852690db 0x8dc119809103fd 0x21be198805683ff 0x47c092853b0076)) (q (w 0xb741d086a890e3 0xbee16e82fa8d53 0x21ce16e83190ccd 0x1da23e0c12f0f81) (w 0x68c412487584c6 0xd7243bc285050e 0xcb41d04879834a 0x21ee05280dc865b))) (q (q (w 0x1aee14881450d75 0x1eb22c1c1bb0b05 0x13f417247ad89fe 0x1816302883085cb) (w 0x6020a6c14d1025 0x13fc3bb4181803e 0x94627f82508eef 0xbda3f9c1450fe5)) (q (w 0x13ec40c42f7880e 0x7de0fb861c9027 0x6d20a3c1470d49 0x13e426a41b5880e) (w 0xa742fd44f98b4a 0x1a961eb85948c3b 0x8dc27f817b0ee9 0xb6c237481989fe)))) (q (q (q (w 0x1ae42ca4831888e 0x86c28c46b9875e 0x134e28284d290fb 0x21fe242882f0945) (w 0x1902440c24b0dc1 0x221631e888389be 0xf12443c08f01f5 0x23c14248898806)) (q (w 0x22360d284849117 0x223e282817b1061 0x3ea448c1e702d5 0x224e40d82870092) (w 0xce623583010671 0x1f3e29f806d0f9d 0x1be637c84410675 0xcfa44ac407078d))) (q (q (w 0xd242064897803e 0x226e28184d69133 0xa0615381e70501 0x8d244ec0650389) (w 0x227e0f9879d0036 0x19ea450c4b50a6d 0xeec44948a38692 0x5c00a82368777)) (q (w 0xb9e173833a802f 0x13de0f981e709ed 0xa22140c0f10501 0x7c411a88a5811e) (w 0x1c7638e868a914f 0x20c241bc83710fd 0x5ec11948a98322 0x14a2456c5051157)))))))) (q (q (q (q (q (q (q (w 0x1daa2f4c3ad0bd2 0x88a457c4070626 0x176426148b183c6 0x93c12a816a8bb3) (w 0x22d615482849167 0x16523b8c7710eb5 0x8da45bc2cf0d56 0x14fc12988b982e6)) (q (w 0x22f60cc881a9177 0x185245fc1e90465 0x1856094869301c2 0x230627d84e70a31) (w 0x1832152c2a50a6d 0xec02b48c38162 0x187a02bc125023e 0xacc16b48c39186))) (q (q (w 0x231e07087c0918b 0x232611f81390599 0x9c41398037032d 0x232e19884a2832f) (w 0x22455c53f1155 0x6c10d88591116 0x14fc10b8233046a 0xfdc1d048598422)) (q (w 0x226a466c61307ef 0x1f641d7489b83e6 0x233e07586328fb3 0x49c05586cd0471) (w 0x16640c5856d0d06 0x80c146824704da 0x2fc13481390a7e 0x27c0614247858e)))) (q (q (q (w 0x150c2d6856105e6 0x9d420780330a9a 0x1a0c2b285cb0252 0xf441e683cb0ada) (w 0x51c2cc859d0b42 0x2bc0568139059a 0xbc40c18684813f 0x137410b851104da)) (q (w 0xf241e683cb0a72 0x19d42e5840b081e 0x142411d859d0b42 0xa3c32082d1058e) (w 0x2fc11d828b0526 0x27c33540ad8272 0x18d431980ad059a 0x91c05f83950272))) (q (q (w 0x27e284823b119e 0x1542056c59905a1 0x18ea057c61f1186 0x1fba061c639094a) (w 0x183431a863f10d6 0x9b62c18534848f 0x86c15d42f18e42 0xf24163826f05e2)) (q (w 0x172c20683e10c82 0xd0c14582cf0b42 0x18d41ab86030292 0x1d6215dc61306a6) (w 0x37c13e812900b2 0xe04189826c85e3 0x5ac17883eb078a 0xaec31082ad0552))))) (q (q (q (q (w 0xf843198641080e 0x172c20683c907a2 0xb3c2cc85a10ada 0xd341a883430516) (w 0x180c1a986350292 0x18a20a4c61306ae 0x108c09681530f56 0x9b639b840505f2)) (q (w 0x18cc2cc856d0d25 0xcf402c83e904da 0x1cdc17c8423025a 0x754314426d880a) (w 0x17e42d187ab0577 0x9b430982970a56 0x217c1e4878b0916 0xb8c17c8423025a))) (q (q (w 0x9b61ac84050e6e 0x1f9c10283770ac5 0x163c375810704e6 0x2fc2b7807f0ace) (w 0x1ac0ac86150012 0x199c00c806900b2 0x3ac09683090616 0x81608182ed0c66)) (q (w 0xbf40ac86c30591 0x157402f85b700de 0x3404d80810002 0x15d42b58693020e) (w 0x1d342df80ab0b46 0x4b40818205075e 0x18e40ca863301d6 0x105420d83c905ba)))) (q (q (q (w 0x15fa000c2c70832 0xa642a7419587b2 0xf741ec85ac840b 0xbc60d38824858f) (w 0x1dba0cac3dd0329 0x5ec45442f382fa 0x7b414242fd8d46 0x65c0b081708617)) (q (w 0x22c40f1882b0022 0x111a0b0c6830d8a 0xf0431941979152 0xd5e0ce816a86a3) (w 0x20821acc0ed0011 0x18da1bbc63d110a 0x1aac16543c18856 0xf3636782d08797))) (q (q (w 0x442a4857902e1 0x18cc3d4861282e3 0xf661e483cf07c2 0x221f5c3cf0819) (w 0x5a427c40198032 0x106e03580088833 0xf3c1ee85e5010d 0x17ec2cc838f0726)) (q (w 0xf1a043c2cd0faa 0x135c26c853f0902 0x3ac34e436d86da 0x3bc1b643c78282) (w 0x13ec367869881df 0x16641e386350dd2 0x18cc07582750d06 0x64c314829301de)))))) (q (q (q (q (q (w 0x1b417b40ef8c72 0x64c1e386330626 0x18da1eec6290c72 0x14d62158511894e) (w 0x1c0a2a7c4a70dfd 0x9d427d86830d9e 0xf7431980df0ef6 0x18a41498141078e)) (q (w 0x166434c43dd8326 0x22222aec6830aa3 0x18cc1f480df0626 0xa4c2ae827501d6) (w 0x13ec36785638326 0xf7431a86290dd2 0x18e40d380ef0012 0x15e6203863281df))) (q (q (w 0x1a0c13a85b781d6 0x185622b87528bf3 0x50436785f90e05 0xbdc40646858c52) (w 0x135c2a086850a36 0x1bfa34cc6290526 0x12f434c86ab8952 0x1aac3744699800e)) (q (w 0x12c02386990c6a 0x3bc23881ab0086 0x84c15f81930c42 0x148c15e821b097a) (w 0x50416740438366 0x9c4341859901df 0x18d234cc6290526 0x78c34c86c38dd2)))) (q (q (q (w 0x165234cc61f0c7a 0x18fc367888510a6 0x22ba2cac63d0a46 0x148424184630966) (w 0x1e7c319839d0626 0x1784253863b078e 0x1b3c12087230be2 0x1664464860d0d3e)) (q (w 0x18a414982710d06 0x12ce29f86390c3e 0x108c1f9830305c5 0xe8c383841f10f6) (w 0x12cc31a814f0b2a 0x164433a86990a7e 0x1664464860d0be6 0x18f40f182710d06))) (q (q (w 0xc0e30f86290526 0x129425486ed0a31 0xfce314869f0d9e 0x53c08e88cd01ad) (w 0x9042f040d78206 0x18d434f83f30952 0xf402380bd01ae 0x11c40d58003000e)) (q (w 0x1664464860d0606 0x18f40f182710d06 0x86c10982190086 0x187c15f81b3057a) (w 0x188431482930a46 0x1dec319403d8326 0x18a40c983c70087 0x35e253863a817b))))) (q (q (q (q (w 0x2d4112800f0255 0x1b1434182750ff2 0xe4c2cc82c70ada 0x1b3c36382cd0bf6) (w 0x504149861f0c7e 0x10ac3c4400f8c52 0x4ae2bb848c8207 0x158c2ae87a70c25)) (q (w 0x2f605e86c28357 0x18a4367875d0b29 0x9d406f836c8433 0xf7431986830012) (w 0x50416683c70b32 0x69c0c986290526 0x1632112c6cf0c72 0xb34309859901c2))) (q (q (w 0xe84211812d029e 0x18cc1f4872c857b 0x1d54337838d0c26 0x26c2b685650182) (w 0x232410f85990b3a 0x183413488c30272 0x187c1a98715057a 0x18a414986cf0c52)) (q (w 0x129c31d88010c72 0x18d431c819d0326 0x1bfc280853f044a 0x26e05e84fb097a) (w 0x18e431482930355 0x137400786350d9e 0x2f427d809b0326 0x108c09682ce8137)))) (q (q (q (w 0xa4c253863b06a6 0x141c1d180c18c6e 0xa4c464860d0a7e 0x13f410c41ab8c3e) (w 0x14fc31482930356 0x6ac07786348357 0x1a0c33a85990be6 0x18f40f182710b22)) (q (w 0xa4c30f80bd0136 0x150204dc1930c52 0x18a40c982930d0a 0xea412e816a817b) (w 0x7440e587bf06fa 0x129431d86150a2e 0x11c42918409017a 0x135c238842d0d86))) (q (q (w 0x188401e809b09aa 0x3be2548636817b 0x18ec0d5c1d10ffd 0x3c27584a50433) (w 0x2f436184dd0326 0x2f6310803d0136 0x2f2112c31b0b59 0xf404d84bd0d56)) (q (w 0x22143d140bd8c42 0xa4c291863f06ee 0x111a134c61f0c52 0x12a431b86ed0382) (w 0xaf425485e0857b 0x17cc1348509094a 0x9c42c8868304d6 0x2f431e843103c6))))))) (q (q (q (q (q (q (w 0x64c01e809b08e2 0x188431482930c3e 0x18cc0758756807b 0x6204dc3090626) (w 0xf241ec83c501e6 0xcfa00cc3cf0c66 0x6205ec46d0f16 0x184c203836b069a)) (q (w 0xf3c1f084d70c66 0x122c293852b09ba 0x1ac42fa809b090e 0x50416685990b36) (w 0xb7c13640f38526 0x9a620283530ed6 0x21fa135c0f30d85 0x9ac31d85350832))) (q (q (w 0x9ae31485230d9e 0x18cc16685b90ef1 0xc2418983c9025a 0x1cc4134872d0846) (w 0x18d41a984050e2a 0x129c31d829301e6 0xc4424340f38c6e 0x1e8215ec49104db)) (q (w 0xe7428d851f09d2 0x8ec11f860d057a 0x18dc253863b01e6 0xb9417140f38c72) (w 0x3cc215882f0b4a 0x18e4314861f04d6 0xf241e7835081e7 0x121c267848b0a56)))) (q (q (q (w 0x1ac42fa809b0912 0x50416685990b36 0x11b2135c53f0526 0xda426c82ed08fa) (w 0x7841ea83d306c6 0x1ac413987790762 0x13ec28084bd0d06 0x183215fc0eb0612)) (q (w 0x166446480c10742 0xbb439740c18526 0xf541e983690e5a 0x1de41d881e10792) (w 0x1a0c35882bf04e6 0xc4c31980eb0182 0x18d41a982690612 0x129c31d82bd04d6))) (q (q (w 0x1bfc280853f0526 0x3cc27d86cf097a 0x3ce31c86290c3e 0x26c31a84050181) (w 0x9cc2c986830b66 0x1224189863301d6 0x78c149842f105e 0x1fe42e940c18c7a)) (q (w 0x9cc1bb80110852 0x1a0c2f286971162 0x78c14985230d8a 0x18fc36785510c7a) (w 0x58215ec61f0c52 0xdc2a585810b0a 0x109c3e18894806f 0x37c07584890c66))))) (q (q (q (q (w 0x1ac42f282730136 0xa4c0a0870f0d06 0x78c31c86290d86 0x108a04dc61f0c7a) (w 0xaf20b0c40506aa 0x187c060843309fa 0x26e04d86390c52 0x17e42a040c181e6)) (q (w 0x62079c29308ee 0xdac1a68459061e 0xf843198613080e 0x135c079852b079e) (w 0x11c4149852309ba 0x1bfc31b84a50c76 0x3a00cc4bd0952 0x18a4149852708ee))) (q (q (w 0xb342cd85f50032 0x1b0c31482930282 0x3e25e84a90dfe 0x10140b085c110cd) (w 0x18d4301885b06a6 0x3ce0968141027a 0xd3406f836b0785 0x122c23b877f04ea)) (q (w 0x6429342bd880e 0xf241e78633057a 0x18dc07982930bb6 0x11c4252863b0952) (w 0x17d436186830a46 0xb342cc859b001e 0x3cc25e86ff0526 0x129431d84a90c6e)))) (q (q (q (w 0x3e291862908e2 0xd343bf849d1001 0x185427584e90bce 0x18dc007823b0d9e) (w 0x148c25284a90c76 0x5440b0400f88e2 0x54630186130033 0xd9a007c00f0181)) (q (w 0x130c26385b509c2 0x2d423c80eb0ff2 0x22c413882730166 0x166436286830bca) (w 0xaf60f18293059a 0x18d42ed83cf0085 0x1bb4306851f0746 0x8ec367823f09fa))) (q (q (w 0x129431d80f3057a 0x18f431482930a46 0x3ce21984710c3e 0x17ec1c683c90e59) (w 0x18f429188850faa 0x3ce07980ee857b 0x188401e80c1001e 0x4cc0a88634801f)) (q (w 0x18340968141027a 0x4401b403d8272 0x20ac13982710106 0x166436286831162) (w 0xdba008c1e3059a 0x18ea01bc4db0b4a 0x306253808383aa 0x54625e85410dfe)))))) (q (q (q (q (q (w 0xda215fc0c10c6d 0x13742f642c785de 0xb9626d84d506c6 0x10ac31c84a50105) (w 0x3ac1e782e50607 0x14fc31982bf0d86 0x3c3108151080e 0xf3c3a286ee861f)) (q (w 0xc6c1ba82c686a3 0x1d5c1d6840b081a 0x15b403f86eb0b86 0x1b434980090ade) (w 0xf3c075805900d6 0x1d44131869a80ff 0x16fc2ba866f1186 0x148c26d8363075a))) (q (q (w 0x18d41e7830301d6 0xafc0a8853f080a 0x184c0a884070c66 0x1884187828b052e) (w 0x5343704263801e 0x17a2181c8c3058f 0x19ba187c5f50dd6 0x54c34443038606)) (q (w 0x37c070861307d2 0xeac10a805686cf 0x11d42d84215902e 0x2cc05a80350636) (w 0x1a4c3ab840d0a56 0x16cc2e585f30cde 0x9cc2c986830aaa 0xc321b5c3cf01d6)))) (q (q (q (w 0x11ec18d836505de 0xeb4205840d0072 0x1bac2e182770eae 0xc0c2b7856d0b1e) (w 0xf3c1b582970c26 0xdae075861f03c6 0x129c30986a50bc1 0x754370863b029a)) (q (w 0x17cc33788c30dd2 0x9cc2c986830aaa 0x18d4075861f03c6 0x2ba1b6c62106d6) (w 0x71c11d816b029a 0x184c0a982d7039a 0x18d41b6828b052e 0xdae31080eb06d6))) (q (q (w 0x17641a0848b1005 0x1dec213843d0e1a 0x18dc0da8313080e 0x18ec25284a70c72) (w 0x78c31e852303aa 0xdac31986210c3e 0x91433d41b58c7a 0x17c42f0870d10d6)) (q (w 0x18dc30684070ef6 0x5ac2538349029a 0x74c0e3863b0c06 0xdb631a81d5039a) (w 0x54c0a685ef015d 0x71c1b6816b06ce 0xa2c14b8613039a 0x18841b58633036a))))) (q (q (q (q (w 0x6d630f863d0a46 0x1832131c00f04c6 0x4d409d8613058e 0x18340a6861286d7) (w 0x180c0b581370262 0xdb60e681d3038e 0x18ca007c00f04c6 0x228a131c0eb06ce)) (q (w 0xfaa1b3c63510d6 0x9ac31c43778692 0x13ec37f86cf0952 0x9ae25e86290a82) (w 0x53c1bec635080e 0x38430980eb0c66 0x9ac1da84868757 0x1f3431a848b0c72))) (q (q (w 0x17d41e483e90a56 0x18cc13881930b36 0x9cc070861301d6 0x18a414985990d06) (w 0xeac344837c84d7 0x18cc138819301be 0x1664341827301d6 0x18a414982cf04d6)) (q (w 0x8fc111426b83be 0x1b14135860d1186 0x77c30f82cf0b32 0x18d2111c6290526) (w 0x9ae0a0803d080a 0x188400786290446 0x64c079809a8447 0x166434182710446)))) (q (q (q (w 0x3c0ef826b059e 0x26e31086290526 0x150a079c4fb0d9d 0xd2c1d04223816a) (w 0x3417785a68697 0xc84018837b0102 0x49c205840d0a52 0x17cc08481070252)) (q (w 0x1a0c2b485550b96 0x3841f082730b26 0x11d4255400d852e 0x17d41a482090afe) (w 0xbbc1c883950866 0xafc2b7858b0636 0xc0c1e7874d06a2 0xdac204863301d6))) (q (q (w 0xc616388c30c1a 0x101c01881d30c05 0xdac006861302a2 0xf3c2c54031897a) (w 0x77c018408181d6 0x6d404d8621001e 0x49a018c09b06d6 0x5aa083c26308a6)) (q (w 0x7340e381518416 0xa2c08341b585ae 0xb1c0a988c3036a 0x26c00781df0c42) (w 0xb0a104c0310c6a 0x55c0da820d038e 0x26c29181071186 0x184c14b80310c6a))))))))) (q (q (q (q (q (q (q (q (w 0x3c0ef86210412 0x2112007c09b06da 0x129c31c86370dfe 0x6440c4863b094a) (w 0x5aa018c4bd03a2 0xeb204dc2b70572 0xe3c1a280eb06d2 0x103431982ed0c7e)) (q (w 0xfbc1fd825d0d82 0x29429c821f0792 0x52c30184bd09da 0x16842e585990d62) (w 0x41e0a78635059e 0x14ec31d83c91131 0x41c0b581bb0396 0x16842e580310136))) (q (q (w 0x18d40a58603059e 0x7843824107829e 0x187c08382cf01ce 0x197431b40e78c52) (w 0x34406786390952 0x14dc10f848f07f6 0x13b405281dd0a72 0xb42067c14b02d2)) (q (w 0x1b3c1e483490d4e 0x72c325853b0c76 0xc4067816b0376 0x53c31a814b0c06) (w 0x1884073828b0c52 0xe72067c00f0c82 0x175426b40d1865e 0x12a42cc86ff0d62)))) (q (q (q (w 0x18cc31c82d101d6 0xf241f7848f0476 0x29429c8537043e 0x12f40e5816b09da) (w 0x46a073c0310136 0x25c0b580a10372 0x10ac26d878d006e 0x18e431b86ff0ef6)) (q (w 0x39c31d84a5094e 0x188425e80310136 0x18a4067800f0c82 0x10140c0833e819f) (w 0x75c0ae81490dd2 0x17a073c0590c52 0x39c0ee810780de 0x123c00040e7836e))) (q (q (w 0x14e429b874307ea 0x72c0ae816b09da 0x18a4309829103ae 0x1bc374815c8003) (w 0x18ec253805f0dfe 0x7142ad80e70002 0x1640c980330a8e 0x4a413a80b3016a)) (q (w 0x16642b686830eaa 0x12f430f8031059e 0x184c07086290522 0x1884067800f0c82) (w 0x42403886ba8003 0xa44167859b0ace 0x19f41c9871080bf 0x16b420383470a82))))) (q (q (q (q (w 0xf441ef83db0c66 0x180c35e863500be 0x15342a3855b020e 0x9d405980b50066) (w 0x1a0c2e587550252 0xb3c2cc85a10ada 0x40708291097a 0x18a400786410c3e)) (q (w 0x631080cf0c26 0x26a02fc3b309ad 0x1c6320806f8062 0x1374273870b0c7d) (w 0x18cc1f780710a72 0x16742b686750cde 0x190431a82d10b32 0xc40b54071847e))) (q (q (w 0x14ec29c81bb09da 0x1c41fc803180de 0x1f02037c61f0c82 0x38416485990ada) (w 0x8fc03786130522 0x1834461806f8c3e 0x18a400786210002 0x1c625486388003)) (q (w 0x33e04d87df02d5 0x129425383c10c71 0x101c2f886ce81cf 0x129425380110c6e) (w 0x4631e861f0c52 0x137431c84790985 0x26c0b585390dea 0x4431d81cb03a2)))) (q (q (q (w 0x9cc13880eb0c66 0xb3c2cc86830bca 0x187c31e81e30c52 0xa2c29c86408023) (w 0x10dc0c281708137 0x1b3c28586971162 0x187c31e81e30c7e 0x41e314828d051e)) (q (w 0x5ac25287b70c71 0x178422381910dda 0x109c0b684390c6e 0xcc09441498a12) (w 0x2d438480e904ee 0x89c11e80e98166 0x41c27881491056 0x19d404d84dd0986))) (q (q (w 0x15b436286830bca 0x78c32085990b3a 0xa34147861f0c7a 0x3a4113409b8c52) (w 0x1a0c2f284c30292 0x18f40f1856d0d8a 0x180c1c6873c81d3 0x6440e7863b0a3e)) (q (w 0x30a083c63503a2 0x17820a4c1cb0f6e 0x41c31d8171894e 0x170c0a4816b03a2) (w 0x14e426e84f101d2 0x8ec3678241047a 0x190430f809b05a2 0x18a4146828f0516)))))) (q (q (q (q (q (w 0x3a60a786bc8137 0x190400886410136 0xd8c1e186328023 0x9cc26280df01d6) (w 0x1882083c6830bca 0x526000800f0022 0x16640c0c2cf0c51 0x18f40f182730d06)) (q (w 0x184c14880e10c3e 0x40a486210c52 0x184c01880108293 0x1664341827301c2) (w 0x18843148641059e 0x460a481df001e 0xc610682110a71 0x48c29e814b10dd))) (q (q (w 0x2340b48211023e 0x8040fd8007012a 0x52c0df886e830b 0x254046811f0246) (w 0x132426681f9000e 0x61429c853b0996 0x4414582910c26 0x3c32086210292)) (q (w 0x431e40118c52 0x187c31081df03c6 0x230c1f682c88003 0x23630f860d047e) (w 0x1d0c1e184dd0f35 0x3ac2f186330806 0x22c4057858901be 0x1904037863d0136)))) (q (q (q (w 0x187c306823f1186 0x23414886130516 0x3c31080110c52 0xc6c2d340118002) (w 0x2d401a806f86ea 0xeb4205840d0166 0x172c33786930ef2 0x9cc2c985550b66)) (q (w 0x18cc176863501d6 0xf241f783fb07f2 0x6040708704811b 0x23630f808d0c26) (w 0x2cc05a803300dd 0x1de41d6840b081a 0x172c093812904ee 0x16842b686830d62))) (q (q (w 0x1de2037c0eb0b32 0xcc01a82770d6a 0x4a405980b50a86 0xe5a019c0eb024e) (w 0x170c1d6840b06ca 0xcc2b7856d0dd6 0x58c2bd86df0c7a 0x90411e83a50a92)) (q (w 0x2fc30f823b0d9e 0xb4431480eb05da 0x18cc176863500de 0x184c1f783fb07f2) (w 0x2341478291051a 0x2361e486290c3e 0xbb431a806f05a1 0xfbc1fd83f90c66))))) (q (q (q (q (w 0x231a037c23f0792 0x184c14880e108a6 0x44046860d00de 0x190430f86210002) (w 0x18a41358629001e 0x461c385388003 0x22c2037c4e70a71 0x18f4122873d0b0e)) (q (w 0x33c30688c310d6 0x73431f861f058e 0x180c0ea863b038e 0x23631a836d03a6) (w 0xebc039831d0db1 0x157c35880230066 0x173c2e180d90aea 0xf442c5840d0156))) (q (q (w 0xc4c24f402381c2 0x1ce3198795064e 0xe4c1c781e30046 0x19ec1b3863d071a) (w 0x13b4279821d042e 0x18fc29c853b09ba 0x8e31d86350692 0x41c01982950a91)) (q (w 0x10342e785c30aea 0x18f403981e307a2 0x137427684f30486 0x184c29c853b0046) (w 0x80c31f861f011a 0x71c0e6816b0566 0x180c31a834906da 0x8e0ea863b03a6)))) (q (q (q (w 0x183446186ef0c65 0xcf2019c2c707de 0x18e2039c66706c2 0x18cc189809b894a) (w 0x16403983090ef2 0xcc30980e10252 0x173c2e185750d62 0xd2401183c9081a)) (q (w 0x18ec0e986030c6a 0x852011c36d03aa 0x2ba067c2c702a6 0x85c31e82d702ae) (w 0x14e406cc2b309da 0x55c30641078566 0x52611d824505ae 0x33c30980e1020d))) (q (q (w 0x8c0a4836d03a6 0x71c0e6816b0566 0x153a067c61f0c7e 0x9643b44107815e) (w 0x18f407385aa82af 0x3640ab80af020e 0xfe41f383f10e76 0xdb40118149019e)) (q (w 0x18fc0ea863b0c3e 0x71c0e6816b0566 0x400786410c42 0x231c41386328047) (w 0x102c2e785750cde 0x187c30688c310d6 0x1c22067c6350792 0x12c402d829508aa))))))) (q (q (q (q (q (q (w 0x155c2a981290e4e 0x172405980b50aea 0xf44206858b0b9e 0x184c07084070c66) (w 0x180c31a8349011a 0x18fc0ea863b03a6 0x4b429d848b0406 0x13b431e821705ae)) (q (w 0x7340b582b30a72 0x2ba046c61f038e 0x55c0a481530e76 0x18f4096808d0806) (w 0x14e410b84ed05ae 0x7340e3816b0566 0x4011863f0c3e 0x236310800f0c82))) (q (q (w 0xb64027809d0209 0x15843bc84a50b62 0x16c20385430c66 0x1d5409480b3016a) (w 0x15d42b586b101c2 0xb1c2e785c30c26 0xdb4067840d017e 0x5ac10183c90c3e)) (q (w 0x18d41a481cd038e 0x74c30181d50c76 0x1884011808d080a 0x8e000800f0c82) (w 0x71c0b582b30fb9 0x3c3208023039a 0xc4c2de405b8002 0xc2419287790c66)))) (q (q (q (w 0x34428d408d8792 0x234039853f0a6e 0x56c070812900b2 0x15d435880330c26) (w 0x103416b85cf0b86 0xd2415984f104b6 0x74c0e3860302d6 0x75431d83c9039a)) (q (w 0x8c310863506d6 0x3c320805b0002 0x98423485208067 0xacc15a853102d6) (w 0xce2039c3f5073e 0x146c290841509fa 0x754278825b05ae 0xc2403983f5073e))) (q (q (w 0x230c097874d0dae 0x1cc0e688750c1a 0xfe41f386130c66 0x3c32086210066) (w 0x16c1e480230002 0x122c1a1877e8003 0x13741c685270cfa 0x18ec37686150a3e)) (q (w 0x2cc111400f8c6e 0xce20285a88047 0xc3a02dc57d0001 0x15e4039c3cf01d6) (w 0x23600085030c42 0x2340ef85b704e5 0x16c2cc86830b36 0x18d41498141059a))))) (q (q (q (q (w 0x64c34e408d8c42 0x2360468640813b 0x174423984350851 0x19d40ca85270a16) (w 0x166c2ce83930bea 0xb342fd87d5010e 0x18d4149863d0282 0x190404688850c42)) (q (w 0x27437940878c7e 0x166c0f58072811b 0x1d640e582cf02d6 0xa4c31d83c70326) (w 0x18d40a085030c42 0x2e417840738002 0xb9431b84d30de6 0xa4c03980e7094e))) (q (q (w 0x3ac1e780010a06 0x18d40a084bd00fe 0x23431b40738c42 0x1fc03986390952) (w 0x12f4310863301d6 0x101c00086350282 0x924306823b00b6 0x16e04386410c7e)) (q (w 0x50414983cf116d 0x188414988b680e7 0x4c38d407f8c7e 0x1abc16f8687014e) (w 0x18e41898795078a 0x184c34886370952 0x18cc03f83c907c2 0x18f431f862100e6)))) (q (q (q (w 0x4e00086350282 0x18d400980730af1 0x16c31f863d0c42 0x21c11d82490c1a) (w 0x16c2009c6410c7e 0xc7c01c805d010a 0x19bc3bc852b04e6 0x3ac3fb83c70d26)) (q (w 0x17d43bd8633079e 0x166c2b686830d62 0x75c16786030b32 0x188432082930c6a) (w 0x11c4000801309fe 0x172c254800e8073 0x22cc2cd85a10bea 0xa4c31a81cb059e))) (q (q (w 0x4c27f86210c82 0xe431c84ad0002 0x18cc1898486801f 0x7240dd860306ee) (w 0x16842e5819d0c6a 0xa4c11d88b3059a 0x400986210c82 0x19ba01cc00f0c76)) (q (w 0x1dec26986330156 0x431084a70c6e 0x1640c986f280b7 0x16642b6805a80bb) (w 0x18843208293059e 0xe4000801309fe 0x18ec04d800f0c76 0x18a40a08629001e)))))) (q (q (q (q (q (w 0x9343ff400f8c6a 0x101c04f860d0027 0x43108541031e 0x17413a40398c7e) (w 0x1ffa02ec0eb0d26 0x91a039c24d04a6 0x1cc43585df0686 0x19bc340827280e7)) (q (w 0xb3c2cc856d0d06 0x13b4400407f81d6 0x216247828b0a6e 0x7ac276805f0c65) (w 0x1504310808500fe 0x10a02fc6f50002 0x10e000862100fe 0x8cc21781c10e3d))) (q (q (w 0xa2c29b82111156 0x7440b5805f0086 0x42a0848f0396 0x10c445086a28087) (w 0x5ac0f58211041a 0x5ec11981cb03a2 0x10c31c84a90c6e 0x1ca01cc0010072)) (q (w 0x10e000863f0476 0x2ac145882d0461 0x1bd41e4874d0fb2 0x40e881c102d6) (w 0x18840758193091e 0xc2418986330086 0x18e4247871f0906 0x1c9431b81cb0952)))) (q (q (q (w 0xe600080390a0a 0x10e10b82130a6d 0x3c31480390c75 0x412781aa8073) (w 0xe343c2861280bf 0x118c28d83c907f6 0x6ac3d684f10dea 0x17c00084ff0c42)) (q (w 0x1eb425486ec80bf 0x18e4000863b0356 0x18d401c863b00be 0x71201cc00f0c52) (w 0x183402c824d06ae 0x5ec319809f0d26 0x63c25386370ef6 0x8ec16885990ada))) (q (q (w 0x17e00085410c42 0x17c039c5050a21 0x2202fc63f0002 0x17c04d407f816e) (w 0x106a02fc0390c52 0x9dc0c986f3002e 0x16c075856f0b1e 0x22ac31981df0122)) (q (w 0x129c31b877b09a6 0x150402dc0010c42 0xe402f800100e6 0x125c0db864a80bf) (w 0x10bc19a86f280e7 0x674242848700e6 0x13fc2a088b3092e 0x13fc02d40738002))))) (q (q (q (q (w 0xc1433b405b8002 0x1502042c6df1182 0x1cc00084ff00b6 0x3c01c805f0136) (w 0xe62828764801f 0x18a431a8141001d 0x53c1d08032801f 0x1c5415e82490c1a)) (q (w 0x420283530afa 0x18a43108293001e 0x834109823280b7 0x1cec1eb86b880bf) (w 0x9a418483130c66 0x15f438a86130c7a 0x4202835300b6 0x18a43108293001e))) (q (q (w 0x1c431b80d70c82 0x188202dc63f0c6e 0x1a0c2b6800100ba 0x100c348405d8b32) (w 0x1c402e863280e3 0x3c02d87ab0002 0x18a431086410526 0x1763f2800080b7)) (q (w 0x16e007840500b6 0x18ec24783530179 0x15b434984a700b2 0x1832038c6370c66) (w 0xa44124861301d2 0x1c42cc82cf05a2 0x16c00785410a0a 0x431086290c7e)))) (q (q (q (w 0x63c0d8815080e3 0x5ec26986f30472 0x16405580ef0a0a 0x18842b686930cde) (w 0x14f2039c6390002 0x7fc17e84b50422 0xb44145823b0466 0x1414351817b059e)) (q (w 0x14140bd82db07ea 0x16642be80ef0862 0x4038863900e6 0x18a4319805b001e) (w 0x18ec37a81aa80e3 0x1c41f38637094e 0x16c00785410a0a 0x1414077405b8002))) (q (q (w 0x402d86390a82 0x1014007405b80ba 0x101401e405b80b6 0x18a402d800f007b) (w 0x1e4126887a801f 0x195c1c5865480b7 0x1c6155816a80bb 0x21bc0914073854e)) (q (w 0x2360d18790810f 0x197a04ec53f0d19 0x1294324409f8952 0x2d60358758815f) (w 0x227205ec499090d 0x79c16240bf834a 0x2f60d080bc819f 0x1d1a068c06d0389)))))))) (q (q (q (q (q (q (q (w 0x117c22540d781c6 0xe1418283a881b3 0x1e0a074c51b0a32 0x125413641058a7e) (w 0x5261a18332820f 0x68424b8893090d 0xc5c2434151880e 0x94c126816a82a7)) (q (w 0x54e0d4815282af 0x8d20a8c2ad02a1 0x35a0abc53f02ae 0xab43cc40d787a2) (w 0x27e04f86588303 0x55a0c2c04101f5 0x115c28f41579122 0x6860cf8286832b))) (q (q (w 0x22d20dcc34300f9 0x6820f0c16b1122 0x15408e41a18556 0x7e627b851a83c7) (w 0x18420fdc46905c5 0x6c40b54201826a 0x6dc0ed816a8363 0x17fa0edc14d0ea2)) (q (w 0x205209fc135027e 0x1352104c1690566 0x85629f820d0436 0x87614286e301f5) (w 0x182a074c0e90a71 0x7fa09dc1410276 0x14fc0bb845f1182 0x88e12787da83ff)))) (q (q (q (w 0x14a2113c31905cd 0x90e320863f110a 0x5aa122c5110c75 0x2dc3a54247829a) (w 0x14140bb886284a7 0x98e18b800884c3 0x6820dfc1bf1195 0x101c38d41a181e2)) (q (w 0x40e27e810284d3 0x1dc2135c0911115 0x52c00c426d83ce 0x7fe12a81fe8033) (w 0xa1a006c1350019 0x140c44f42718776 0xa36281875a84eb 0x1f1a147c5050d45))) (q (q (w 0x140c136429189f6 0x7fe0b381fe84db 0x19b206bc13501ad 0xb743c34135828a) (w 0x14ec29b838907fe 0xa4e1a68728828b 0x1e5a14ac24b1189 0x2215bc41f0736)) (q (w 0x129c32642b983e2 0x91215fc651057b 0x24405d42c38d22 0xb0e0ea82c28123) (w 0xb2633084a90cb5 0x172077c0ef0c71 0x1b4a16cc42f090a 0x12a430d42db836e))))) (q (q (q (q (w 0x12a432342e58c32 0x70c19e42ed8c8a 0xa5c070827285e3 0x9ce125881681c3) (w 0xbf631384a70c49 0x8cc181c1c10505 0x129c318430f9122 0x9b427c431d8c5a)) (q (w 0x7cc2818763085a 0xc7e161800e84db 0xa3401b85310789 0xa14144842d0096) (w 0xab40f0428d8ec6 0x7cc1464321850e 0x67c0f0428d8a06 0x1c146419f8642))) (q (q (w 0xa3615c828483c3 0xa22190c75f00b9 0x143a192c1a503e2 0xc9e3b9840f095e) (w 0xa32100c1410401 0x10bc1904333855e 0x7860f0826c8673 0xa241438493019d)) (q (w 0x18ba067c1a90e3e 0x3ba136c62d0952 0x78421782c3019e 0x124c1408800819f) (w 0x91406780ef0352 0x16ba067c1e1085e 0xc9400441a98096 0xc7c06780ef03c3)))) (q (q (q (w 0xa063f8828c819f 0x2218fc0990ed9 0x184a192c0f701f2 0x1adc314863d0bee) (w 0x33c16186410c66 0xd1407b8008868b 0x3bc21780cf0e2e 0x221a2c2c3001e)) (q (w 0x10bc06780ef0e2e 0x1c7c13e8144868f 0x3b4077842f091e 0x33c1228409068e) (w 0x33e0678325068a 0x3a0a2c0410a89 0x15a067c2c3019e 0x1240a2405782be))) (q (q (w 0x33e2be80ce828b 0x91420481d70c09 0x18fc067c2c3019e 0x7140c7883c82bf) (w 0x1c07c837084fb 0x128418284e4864b 0xc921a2c7cb0626 0x68c4074325862a)) (q (w 0xd263d284d6868f 0xd3609e81330bfd 0x19bc2dd80eb0759 0x18ac09c860e86a3) (w 0x1844097860a86af 0xd8609c8608825f 0x39607282970fb1 0x207214bc4eb0a2d)))))) (q (q (q (q (q (w 0x4cc1b043298652 0x18ac099861686c3 0xd8409742018402 0xd860f7883c825f) (w 0xa121b2c08d0fad 0xd621b0c28706c2 0xd9e34787c5008e 0xd66046835906c9)) (q (w 0x5aa06cc17501b1 0x63c04241758342 0x68615687bc810b 0x8bc00480150389) (w 0x54428436583e2 0xdae0db86da86d3 0x1482072c3d701c9 0x14408e436d8732))) (q (q (w 0x93c436851a86e3 0x1134240843086ef 0x1c05d437b8676 0xcbc09240078006) (w 0xea417180cb0662 0x354332807c8663 0x4921bec1150226 0x2a406a407780ee)) (q (w 0x6943ac40a9883e 0x5541d084248713 0xbfc17c87408717 0x70c0e0837a85ff) (w 0xe460bc868a86f7 0x106a1cbc21704f9 0x7c4452439981a2 0xe6e29f88a683e3)))) (q (q (q (w 0x210a1cfc3690175 0x14fc23243ab82f6 0x3c3d8816a8767 0xeee2dd83b0876b) (w 0xbc212bc4ff04ad 0x9da0d4c1a90632 0x1c941a442f183be 0x1ee218cc4d909ae)) (q (w 0x6dc0b5434989fa 0xf0e254864e8783 0x1b2a111c4ff0445 0x146a058c0b10272) (w 0x1fd21e2c4f1108e 0x83426b43c781be 0xc3a1e9c53f0436 0xa7c0e3853f039a))) (q (q (w 0x1b3c1e58242853f 0x5ec21d843f0a32 0x1732187c629085e 0x1214244848b0612) (w 0x190406f83d7061e 0xd7410682a90512 0xa2c0c4816b108e 0x9bc36a81b7034a)) (q (w 0x16642b6881e861f 0x71402c8133059e 0x18a40d2828b061e 0x30a099c26f0daa) (w 0x26444a83130356 0x3c1438289041a 0x16642b6812901be 0x26602c8629059e))))) (q (q (q (q (w 0x1caa079c50301e5 0xf8c1f282f503ca 0x1f5428584c30982 0x18f444281330486) (w 0x16642f286410c7e 0x167433a859b0bea 0x18d20f2c28b0596 0xf241f0838d0e5a)) (q (w 0x1cb2121c61d0d8e 0x18cc1a98405068a 0xf241f083d70c6a 0x940c342f58c82) (w 0x4ac2eb845102de 0x14ac084804f035e 0x18dc12184e305ea 0x159c2fa81e50856))) (q (q (w 0x19042cd859f0286 0xa9c15482cb0c26 0x1fd414180df0516 0x109c2568471034a) (w 0x75c30181d50c52 0x9631f81ab0406 0x13e00486b70615 0xe2c43d81150e01)) (q (w 0x18d2084c0550742 0x78c1d0412b8282 0xf431441418822 0x5403e403d83a6) (w 0xf4095414381aa 0x18a201ec1d30c52 0xf4301813d058e 0x4ac09886128257)))) (q (q (q (w 0x1832095c03d0c06 0xf4301812b026e 0x1aa43fd82b6807b 0x5be163800e8257) (w 0x49a0c3c18f01a5 0xa40c380ab0cd2 0xa9c088862902d6 0xf414582a30556)) (q (w 0x102a088c6b701be 0xe741e64187879e 0x1904092887100aa 0x18d420581870792) (w 0x18cc06e838d065a 0xa40b2811101ea 0x15b42e185990d6e 0xf406f80ab024e))) (q (q (w 0x6be0b787670c52 0x78e23384610489 0x78c183868b0b05 0xb9a0f1c6b70052) (w 0x1d5c20683090686 0x78c29d8641079e 0x6c08880f50c66 0x1bac35b801d002a)) (q (w 0x49c2b685c30ade 0x44c01e80df0156 0xc240a441e3818e 0x19041e78757081a) (w 0x15bc375803d0a76 0x1ff20a4c56d0b86 0x78c17181490656 0x44c063841f0c6a))))))) (q (q (q (q (q (w 0x18cc0d780a7021e 0x7400a811101ea 0x5bc05581270d6e 0x31e0c7803d01be) (w 0x61c31a83a30799 0x1664314803d071a 0x81411241498b86 0x18fc1c78393081a)) (q (w 0x61c1e78757059a 0x36c31a823b04ca 0x16642e181490152 0xf42b7856d0dd6) (w 0x59c07a863301be 0x5bc35b80290306 0xe82054c629018e 0xa6c16741af8d7e))) (q (q (w 0x17d42a5820702c6 0x173c2e280350b46 0x18d40c383cf0eae 0xe340a486b1035e) (w 0x63c06980db0226 0x2a409481270166 0x2c06f803d0c52 0x1adc01481830c3e)) (q (w 0x5bc07a8633018e 0x2a612f87668017 0xbe41fd8011074d 0x126c39e863a8023) (w 0xf41d1839d0c6a 0x1b3c28640b3871a 0x19430180b30c7e 0x15c42b686750b86)))) (q (q (q (w 0x37c01e80590252 0x14e426e80db071a 0x63c06981130a76 0x190435b8029018e) (w 0x5bc08880a90016 0x150428980108167 0x36c0d781890042 0x63c06981130a72)) (q (w 0x44435b8029018e 0x5bc054800b0c82 0x6ec0b5400b8166 0x85c1334011814a) (w 0x1b3c2f540218a2a 0x49c1d285710c7e 0x4406980ab0662 0xf426e83870042))) (q (q (w 0x19c2014c38d01be 0x102c1ce85cf0d9e 0xa429c83c907fa 0x18d435b8027007a) (w 0xb42014c38d0c52 0x2ac00880d30476 0x15b42e781270b46 0xa43208149030e)) (q (w 0x18cc06f803d071a 0x9c005811101ea 0x6431a816f0d6e 0x4406a40298c52) (w 0x37c01e81270156 0x8ec00880dc8167 0x2cc2b6859905a2 0x9c005803d0052))))) (q (q (q (w 0x46314816f0d6e 0x2ac00a81b90b15 0x103402c81b88053 0x16842b685cb0252) (w 0x36c11d82d10b32 0x14ec32083cf0052 0x37c01e810f0226 0x1adc01380f50c66)) (q (w 0x2ac33582d08053 0xa406e80d50476 0x1adc01380df007a 0x19042e581868053) (w 0x8416885370b42 0xe34314803d0476 0x190408a853a8167 0x15b41a1814900fa))) (q (w 0x2ac00a81270cfe 0x3d431980df007a 0x5bc35b80270222 0xe3400880190c6a) (w 0x2b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523894),(3,10201784459),(5,67102098364651057966178457),(6,563003283695091741),(7,1573050),(8,4807480779478043276324846873813137),(9,1085469227304157337),(10,36890478641339394999606387615995191441),(11,1107986675684991111),(12,1013431972486389905),(16,9039881982802352586920),(17,213858702778378),(18,614091105937172532332927057975),(20,321262447342808145662026564497488676134977),(24,139102986346675),(25,132506252411040),(27,9076892583233995554962),(28,1085494518957400233),(30,33),(33,139104060121269),(38,8670879526440144044171),(39,6936818044361449226374),(43,37222846517228019213326997614924824720),(45,534853270097682713612517580945),(46,16108044518),(47,1107989424464371878),(55,1139547611231649980),(56,851283145991192733),(57,103916399558813),(59,66498631664592116614594705),(63,824242854582894726),(64,37782510941179011878092822),(65,1581168),(66,9335174031211019157673),(67,4807475826508591366795195292188810),(70,103366643654795),(72,98416492470406),(76,66195772939318012137668640),(77,1917041),(78,1004403884255551623),(79,136355147202680),(84,869297543762387097),(86,226503757856800),(87,131956025942106),(88,35737819201561),(89,4787185990474220225630770597470299),(90,11409891467),(94,1058458625931436205),(95,1058448727910523015),(96,1581159),(97,1966314),(103,74961887318280646809296993),(104,11409866887),(107,436899197539819542),(108,1121531562649239721),(112,1414199006430904349),(114,4612095886679368613917),(115,16309313649),(116,626472924587570515497180397720),(119,1917158),(121,135805995057209),(126,119859250954395),(127,8302034753797106172061),(129,1121529913650503849),(130,1004403884255756423),(131,139103993176234),(132,37388756585692602962602792232005247112),(136,6973711520963996377241),(149,8892344075500691628185),(151,105563586494497),(153,8929282581504253976605),(154,4612122915974116999197),(157,105563317608481),(159,85771571437601),(160,4564094347669276504337770494460049),(161,4381515505807781684651155264700551),(162,1035949970488909958),(163,4464548965583463874585),(164,124527366172025989222080603),(166,106115020071065),(168,9335110969817562456220),(169,129758144192651),(171,67404514350052444946505878),(175,9150621010532305518689),(176,123709554950289),(183,12483535001),(184,16576872561),(186,842272097640358027),(191,1108013067185610887),(192,1139539910891774106),(194,981870491076804751),(195,12987070831177367224352),(202,9187586566722344911032),(203,9150693078025170075814),(207,9334894775043940892811),(208,9335147005211651268781),(212,8634076145474074149035),(213,1974452),(216,12080996520),(218,106115490013344),(223,138554573168781),(237,869295893689606289),(240,8670811988389457379462),(248,842273747041968275),(251,1099011912359174291),(252,5111783788616692920817081547940019),(253,1121524414548639913),(254,8929070911221921120426),(255,76473745609628124609700009),(256,123158188490785),(260,9335151511563211907253),(266,1094498969231794357),(268,1474672),(270,8043627195683594010770),(273,1139547609419407541),(275,579421832517491345440417857671),(289,4888370236064159897974610378096669),(290,1966310),(291,869289297358069913),(296,1121530462130938039),(297,9076626847213997465747),(299,1121530462130856089),(304,127008761110697),(305,129206240559238),(308,129207314727054),(309,103366643605651),(310,128658297061440),(312,8154375214670621786268),(313,869295345544462493),(314,1094477526137757831),(318,842274847224807566),(320,846779546565034118),(326,6936818045460759527558),(327,127558852821175),(328,1121529911972421813),(329,132506990575721),(330,1139516820879220896),(331,9187573055923462799541),(335,8228117154419229253813),(336,106115422896301),(338,1139544861982597307),(348,842273747645841542),(349,1974336),(350,126458870505568),(351,131956832206944),(352,1117024664621293736),(353,14899749047),(356,138554170458236),(361,127006546567351),(364,1090003067058569386),(365,12953559227),(370,128658296766492),(371,936859786657513607),(374,128658297274458),(376,1414228693244788762),(377,135255434215559),(379,120410080493710),(381,9298244509317570568334),(382,131956831895610),(383,129207314882761),(385,103366643826855),(390,3911088087781599674378),(396,9150684072475383972018),(398,131956831944768),(399,1108001519159402643),(400,1080990369574109323),(401,8634076145473402552458),(402,1089993170312716427),(403,36574175444400737622622240),(404,9150670554528803823816),(409,76471457997153916479946886),(412,1090003066655424651),(419,8486344547101800751238),(420,1121528813870317737),(421,123709622460569),(422,85771571175457),(423,121510599155912),(424,3394610782212584636438),(427,1008911879848591393),(428,1094478076094685318),(429,123709286916241),(430,134702725243050),(431,132506923581613),(432,1094478076094775450),(434,6899906540716881535114),(435,8965964399369407144070),(436,100616723685511),(437,102815948390539),(438,75264635367615354770301112),(440,66496823744058005491163275),(443,9187586552975228051622),(444,8966117539350199099539),(445,9076888082382476329131),(446,4482808710675648085050571413897352),(452,129205167005838),(456,1058448729051349127),(458,123155503849561),(459,1103484725459468430),(460,93469629628559),(461,8228090131172130373779),(462,136903761952921),(463,824252200498946194),(464,123709622419609),(469,127008761233591),(473,1121530463808905385),(474,9335174018563413737640),(476,121510196109458),(477,1292583126337929242),(480,12685050024),(481,128657893679200),(482,76473745677178270796652714),(483,129205167079451),(489,1094497319091937461),(507,1013431426757140633),(525,9799065734),(592,623996742093032377856596467912),(607,104576400452743212436971546),(617,127005942538390),(634,9335169527061367193780),(648,1884273),(651,1121530463808970968),(658,14020088509751603503195),(674,1035949973643051142),(676,213308745809960),(683,3547451),(684,1445753894462185570),(694,3383583),(697,12953485484),(698,3547423),(702,16309272759),(709,3579082725447983906838),(711,3416379),(715,999913479908810891),(721,3547457),(722,1108019114164265138),(739,36574286124867380446691360),(741,3514721),(750,1135030266030686301),(752,16576872550),(754,3383667),(762,3416445),(763,37783396492986988710068253),(770,123158188392481),(771,8855473062466563088465),(778,1121530463808970936),(782,37783211921949165929889821),(818,14832836817),(823,1288079525166710806),(825,157784281120800),(826,3449209),(828,4464634540573453647904),(835,129207314882773),(837,129205166981262),(839,1094478076094898346),(840,15503966391),(842,1094477525801844870),(843,11437526296992653131814),(848,1139543212648366288),(854,4381495706021261461097490666356870),(856,3383643),(857,29319845736440270149648410),(859,102814874558598),(864,3579082729848245288992),(866,3383607),(868,91269868142731),(871,136352328237113),(872,1108012514208530582),(874,12953559098),(875,12953485480),(877,103366643728523),(878,6936818046562217599110),(880,1581236),(881,103366643826827),(882,129758144315579),(883,1094504467595583658),(884,2015457),(888,127558852591799),(889,127005875323022),(891,102815478431883),(892,5111761502976456159723668949491854),(893,1080987070167130256),(894,103366643761203),(895,16576823398),(896,102816753819802),(905,1053944578527314058),(908,129207784259693),(910,1058470169796722827),(911,1139543212648317098),(913,16712130787),(918,132506252443864),(921,1121531561642492073),(922,129203757498507),(924,1094477526070542490),(927,1094477526070509718),(932,1094498968359362743),(934,3394610777814538125334),(935,1013431976244936864),(937,1121530463204991160),(939,12765709902292852490266),(944,102815746965565),(954,75264709168105197135134887),(955,1121529911972389045),(957,2015451),(958,16309346526),(960,102816283967515),(964,1121531562649469097),(967,1089975025887764626),(969,1058449279075721355),(974,1094477526137757862),(983,1139539913106481325),(984,1139547609687875765),(985,1121529912375042229),(986,842273747780214938),(989,37782510941183410327478304),(990,8966176069101918019757),(994,1094478076094898330),(996,102816283992234),(999,135805189832839),(1000,1108012517094252679),(1001,1121523315305160857),(1008,1135041812513890484),(1009,623997044508990752148120076468),(1010,16711925943),(1012,1121523865061097655),(1013,116009685147786),(1014,129758144315531),(1017,563003285641371677),(1018,129205167079578),(1021,123709890822301),(1023,16174710952),(1026,129205234262170),(1027,9799065738),(1028,122059348295819),(1029,122060489146507),(1030,119861331779730),(1031,1035927981263011974),(1032,109412816633991),(1033,1121529913046163637),(1036,9187577558970179969174),(1037,103366643761299),(1041,1135012671898673308),(1044,76473561110659443088392348),(1047,129207784546474),(1048,74962477695182193261084838),(1049,12987070831177165439005),(1050,1121523865061089449),(1051,1135039063265132714),(1052,129207784399021),(1053,102815814008966),(1055,1107986125593714823),(1056,102816283992218),(1057,1040455772025577638),(1059,102816753819818),(1060,76473487157030168680571050),(1061,121510666330258),(1062,139103993348269),(1063,12550774938),(1066,129207784521915),(1067,1135028616763613340),(1068,1103504516803125429),(1070,3579082729848245256224),(1072,15772434571),(1074,135255434215593),(1076,128108541386920),(1077,136354475475033),(1081,8634076145473603879050),(1083,846779544618852486),(1084,134705946517685),(1086,9187586561771723751605),(1087,9298240006267967209642),(1088,12953526455),(1089,138546586230899),(1090,138554706436213),(1091,981870491076845706),(1094,129758144512187),(1095,9150666051479267631272),(1096,842273747646120104),(1097,8043694750228364476572),(1099,999913477693882503),(1100,12987016787981905428497),(1101,1099011913835569335),(1109,1040454121818611890),(1110,127005942538418),(1113,136901614297260),(1114,1139513522210095258),(1116,1107986675685204118),(1117,1004403333560213654),(1118,103366643785875),(1119,9076626847213997572243),(1120,1139547611231748280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb44011823d0a91 0x49c3ab85a3006a 0x1ac42e782990252 0x5240c386c10ada) (w 0x14ec0d68641079e 0x34c052811302d6 0xa41c680b3002a 0x3d431980df007a)) (q (w 0x9c005861f0222 0x6431a816f0d6e 0x91a008c0110c52 0x2e005801103b2) (w 0x1c2008c10b0221 0x52c0a08121014a 0xe8402a80190822 0x8e3398128802b))) (q (q (w 0x76c02c86290d9e 0x49401380cd00fa 0x5406f80110d6e 0x105c1d183a100aa) (w 0x40a5803d0822 0x29c03b40158032 0xa60a5842506b6 0x45408984130285)) (q (w 0x4435b80270052 0x6c2008c0190296 0xa1c142811b041e 0x14c084816a8053) (w 0x1fec209802b0052 0x6603980190296 0x47c21280a706b5 0x5400880730032)))) (q (q (q (w 0x460e780010296 0x2fc00ac1d70185 0x21da00cc0010036 0x73c03980190d6e) (w 0x22142e340198002 0x203432084d7079e 0xdf429c863f0c66 0x84105825d01ea)) (q (w 0x34c1c6823b0e02 0x13c002802701aa 0x7240b580a50032 0x18d401e853f011a) (w 0x1cc0a581d30022 0x5200dc001039e 0x40e78073100a 0x2e0a5801b0016))) (q (q (w 0xe3411d885d0c51 0x5ac06a80d304b2 0x46c1e4805300ea 0x18d40a5803d023e) (w 0x40e780730022 0x1ada008c0190016 0x56005800100ce 0x19400cc0610011)) (q (w 0x2c00a80110142 0x46109887c8017 0xdba00ac3bd1019 0x136c2d28097077a) (w 0x6e0f78215050a 0x1b9c0dd886502d5 0x10ac3be801b034a 0x8600085010136))))) (q (q (q (q (w 0xa631e80278a22 0x13bc42481fb02d5 0x5c428d83c50a3e 0x425e81a5020e) (w 0x1b3c11d8107073a 0x187c11f860d0482 0x404d81a50c52 0x59c00581dc8057)) (q (w 0xa2c14e81fd0c26 0x2f42fa848b0a56 0x61c18885c50dca 0x12b401e838d073a) (w 0x187c11f860d0d9e 0xf3c00081a50c52 0xd741e081fc8017 0x18d400587d30a36))) (q (q (w 0x17843bd86e90c66 0xac32084a70c6e 0x12f4000809b034a 0x183412086cf0476) (w 0x2e314861f047e 0x6940b481b703f9 0x2e00580288057 0x26c11081a50df9)) (q (w 0xf405640358d8a 0x1a2a029c6290016 0x37c0c4812900b2 0xaa40ef816b0fea) (w 0x26c01a8221055a 0xf4029856d0d8a 0xd600580010c3e 0x1dec18987cf0011)))) (q (q (q (w 0x342029c0f701f2 0x12fc30e405582fa 0x15435b861307ae 0x1fd406f80530c66) (w 0x88425381df0c6e 0xb442cc86c50d62 0x190404d803d034a 0x18a4014800b006a)) (q (w 0x54a005c0010c3e 0x224c03586db0df2 0x15402986b70012 0x12b443f88051036) (w 0x21fc21781c7034a 0x9c16d81a5038e 0x2c00084ad0136 0x20a437d833a8053))) (q (q (w 0x242a080f9082a 0x1a2c0be843f0882 0xa0c0da810d03a6 0x11f40d288051036) (w 0x226431a4035854a 0x3ec2b683e70b86 0xf402c80410252 0x1222029c3c901be)) (q (w 0x12b40298271006a 0x4340e986031036 0x69414181b5100a 0x10bc1388488806b) (w 0xa4018810d006a 0xa0c0fe81b50422 0x69401382db100a 0x2e000800b0136)))))) (q (q (q (q (q (w 0x206c02080d10011 0x69434586d5100a 0x2c0b6800104de 0x1e3c1e340298136) (w 0x15b431980990252 0xb3c30985990266 0x23040fe828b055e 0x1ec41da818f0322)) (q (w 0xa4314803d0f5e 0x40d2868b00b2 0x129431c800b02da 0xcdc06c81dc8063) (w 0x10bc2a0802b00d2 0x20dc39180270057 0x6943458029095a 0x18e4005816d0002))) (q (q (w 0x12b40154035894a 0x2c0b6868b0052 0x14fc00084a50c72 0xac19a84888057) (w 0x129431c868b034a 0xae005816d0002 0x1c74299881b100d 0x14e34581a5090a)) (q (w 0x1c8c2a080270055 0x401a803100a6 0x129431c800b02da 0x4cc04c8632804f) (w 0xa2c157878f0c26 0x6943458029007a 0x18e4005816d0002 0x2fc0ee402b894a)))) (q (q (q (w 0x104004816702d2 0x12b4402881b03fa 0x40d2868b0052 0x129431c800b02da) (w 0xf406f81288063 0xac44284c2806b 0xc401a87f503be 0x5b434580590c7a)) (q (w 0x17942b6863f0016 0x9c36782d10b32 0xa431484a50c72 0x109c0738001007a) (w 0xac01a87f480a7 0x129c31b80210062 0x16642b68053106e 0x16401386cf05a2))) (q (q (w 0x129431c81a50d16 0x2c0b680290c52 0x2e01e8001095a 0x12dc223853f0351) (w 0x206c07b81c1096a 0xaa424d81ed116a 0x1b8a010c48f0356 0x5f434b800903be)) (q (w 0xe640e2402782da 0xba425a84488053 0x9c01481a30012 0x860d582a90042) (w 0x137427982930a15 0x19d40d582a90a6e 0x166436280210b3a 0x8601e824105a2))))) (q (q (q (q (w 0x9e154835d0a6d 0x400580210c75 0x69438f40218c3e 0xa401080ee8053) (w 0xaec000800b0c76 0xea2010c00b0c76 0x97420882f9070a 0x5ac27887530a2e)) (q (w 0x72c2a08445076a 0x3bc27e878908ae 0xa4010863f03aa 0x86005863b0002) (w 0x5b412d80b10c51 0x1d4c0d5825d0c1a 0x115c21985e1088e 0x85c0d540298c7e))) (q (q (w 0x86c10883028057 0xa401581950fc2 0x111c010861f0002 0x18fc22b84330bc2) (w 0x13a014c00b0c76 0x90a015c073011a 0xc60158613053a 0x75431486cf00aa)) (q (w 0x18ec01e81ab03a2 0x190428480010016 0x11241748030806b 0x167433a850b089e) (w 0x70431486cf05a2 0x40d581d103aa 0x1424005863b007a 0x13e0a7812a8063)))) (q (q (q (w 0xa444280310069 0x3ba014c0210c82 0x2c0414031834a 0x18d42928632806b) (w 0x122c374877b0bea 0xb440d284850b36 0xd431486cf01de 0x401e85090a0e)) (q (w 0x14e01480210c82 0xac036889701a1 0x14fc1c687f30c26 0xdb428c85210c6a) (w 0x211c1ae84b7096a 0x6940e881ab090a 0x18fc31d802b81de 0x190400580010c52))) (q (q (w 0x75402980290042 0x18a2029c00b0c76 0x137c31f80350056 0x84320802900a6) (w 0x18f4005863b0002 0xb442ac80248043 0xf40ea86290d9e 0x109c005863b0c3e)) (q (w 0x18fc31e88850002 0x6ac423835d0c2a 0x694005863b085e 0xa600080210862) (w 0x694014848f004d 0x401084310356 0x19e2010c00b0c76 0xd22013c4bb089e))))))) (q (q (q (q (q (q (w 0x123c29d84f50cca 0x10bc22d86a102ce 0xee418c40298862 0x7dc0b381ef06c2) (w 0x14e429b848f0356 0xac27681aa8057 0x2c31d80010042 0xa441db884a8057)) (q (w 0x7dc1d9816b06c2 0x13ec273806f0a82 0x84005863b0056 0xaa40d5402b8002) (w 0x2c31d80010056 0xae005863b0396 0x3ba01ac2db0001 0x11c4005863b08b6))) (q (q (w 0x14ac23a83ae80a7 0x1dec31985dd01c6 0x17d425486ff0dd2 0x12f42cc859b0d62) (w 0xb3c030c6130c82 0xf4029807300cb 0x4145802b0042 0x18d2029c0350c52)) (q (w 0x18341c683a31066 0x1b3c11f80f30a36 0x1904010861f007a 0x18ca037c6290056) (w 0x135c1df83630762 0x37c18480210a82 0x92038c0010fea 0x172c037807109f6)))) (q (q (q (w 0x12142cc85a10d62 0x208c16788470dca 0x187c01e81ab096a 0x2c31d802b0042) (w 0x69401a86290516 0x1cc30980530c72 0x2c31d81d10002 0x86c0058218806b)) (q (w 0x6942164035806a 0x7bc40980538506 0x401084570356 0x1c6005863b006a) (w 0x18d431983cf0759 0x1bfc3be86e9080e 0xc641b184a901de 0x166426e86390d62))) (q (q (w 0xa0c1688027034a 0x7bc06f86290d9e 0x18fc0d5836103aa 0x64425a84b900e2) (w 0x8425e803d006a 0x2c31d802b0c82 0xa7403040278002 0xb4417483590c26)) (q (w 0x18a4000803d0d9e 0x1904010842b0c72 0x7dc00a40358056 0xd414b84eb0522) (w 0xd8414181c10896 0x7bc0ea81d1004e 0x18ec0d585010036 0x4010877d0016))))) (q (q (q (q (w 0xa2c1538064802b 0x6c2158639002a 0x8401e85010efa 0x18a40d580010056) (w 0x56005863b03aa 0x14fc10a80110049 0x18e40f780270c3e 0x172c037802100c2)) (q (w 0x18a414582cf0b42 0x184c10d803d0056 0x6ac1098001054e 0x46005863b03aa) (w 0x164345801f04d1 0x3dc07c80090252 0x1c6200fc0df007a 0x18cc1eb852b004a))) (q (q (w 0x442a084fb003e 0x18e403781a50fea 0x1842b685f50b96 0x184c2cc859b0b42) (w 0xa9c10d8213059e 0x190430f803d0516 0x40d581ef0056 0x18ec0ea86290042)) (q (w 0xc414140118016 0x6ac0f780150022 0x4010800b0c76 0x2e0c781b08003) (w 0xcf419f82f9069d 0x5628286d08023 0x2200fc87f00b9 0x1041b240218642)))) (q (q (q (w 0x1fa2012c22f038a 0x440b040278fc6 0x1084202835500d2 0xa7a008c40506aa) (w 0x2e403f402b8496 0xd604a81848063 0x644013c4ff004d 0x18611581e703e6)) (q (w 0x11ac16f830503f1 0x79c0f984ff004e 0x1a60f381aa80cb 0x8bc0f3836b02d5) (w 0x74402e406180c2 0x10c40d8826100df 0x79c0f9868b06d2 0x13fc15c8017045e))) (q (q (w 0x4ec1ab40718456 0x1c411786da80eb 0x186030807080ef 0x80430280f106e1) (w 0x2d40cf407d825a 0x1c403b827904f6 0x8a4032406180c2 0x1ac05a86f3038a)) (q (w 0x15ca032c0690346 0x5aa038c1c703ce 0x8cc150802b02e6 0xae44080710a7e) (w 0x22ac0ea81c105b1 0x13b402182110466 0x73436b85370a7e 0xad415985728087)))))) (q (q (q (q (q (w 0x1442021c04300e3 0x7341b4847f1062 0x7541088209046e 0x92c29f82330086) (w 0x24035873480ef 0x84410488bf00ee 0x92c29f823303aa 0x21a03bc1d50c76)) (q (w 0x23c044821f0a5a 0x7a4129823502b6 0x17203fc53f0012 0x75403b817b092a) (w 0x20e02181cd02d6 0x14e4276842f10c1 0x45c062815a810f 0x8d4043852d043e))) (q (q (w 0x7ac19c40878a7e 0x5ec041849f010e 0x5e40ea81c100fe 0xa5412581d300ee) (w 0x10c03881cd02d6 0x4fa021c0430376 0x9cc36b407183a6 0x1c609681cd00e2)) (q (w 0xbbc18d83750619 0x1d341a880d70952 0x22ac05586370b16 0xbc00681df046a) (w 0x92c29f80090c26 0x274129864101d6 0x92c021853f029a 0x10bc0c98020801b)))) (q (q (q (w 0x7a40f5817904ee 0x8dc26981df03aa 0x3ac33780ab046a 0x155c2ba824b0a7e) (w 0x18fc1ca840b0b9e 0x360388573001a 0x10c00683cf0c81 0x360e3802b0c42)) (q (w 0x392010c4a70ca1 0x121424181930612 0x185c329842f0786 0x1fb2017c6430c9a) (w 0x10b404987eb04c6 0x101c017821507a6 0x17c4558105046a 0x14fc15982b1041a))) (q (q (w 0x7340b5824b0c46 0x190a017c1c70056 0xe7a038c66f080e 0x190c07582770326) (w 0x38430b814d080e 0x194c038856f0b1e 0x77c10880ab0a6e 0x5ec45584d3117e)) (q (w 0x75416b812d057e 0x7340b5824b005e 0xac31181c70a7e 0x7ac218888e805f) (w 0x5ec45583770e6a 0xaf403bc24b0a7e 0x94c065800900d6 0x5ac125853f013a))))) (q (q (q (q (w 0x20e32881c7039a 0x128c0df832f0245 0x2ec03f80a3011e 0xbc203fc00702b6) (w 0x5e406881050326 0xb54041807e810f 0x190c0758087005e 0x2ac038856f0b1e)) (q (w 0x7340b5824b025a 0x7540158623038e 0xaf2017c1d3080e 0x75416b865105a6) (w 0x71c0e6816b0496 0x134c0ea82be80e3 0x5ac1258071005e 0x7a017c1c7039a))) (q (q (w 0x206421780430382 0x134c0ea821103d6 0x71c29f8237046a 0x101c324401f8496) (w 0x101c3224043894e 0xbc006804300e3 0x32c074400d83aa 0x10e29f822309e2)) (q (w 0x196c303808100e1 0x3402180c10c4a 0xac16a81d503a6 0x7c055824b005e) (w 0x1ac03b402f825a 0x59c04e80cb0012 0x14fc0ea88bf003e 0x10e125802f02f6)))) (q (q (q (w 0x1c623782c105cd 0x11741d486fb06f5 0x210c240807104a2 0x5c00e87130de2) (w 0xac05d8007073e 0x8440ea88bf02ce 0x7c02188ab03d6 0xbc0bd853f03a6)) (q (w 0x1dd400640178496 0xb5c02f821b05a6 0x14fc125801703aa 0x1c040b5400d8dc2) (w 0x1bcc0a240178316 0x1014006401f808e 0x18411b400d8586 0x7c40d9826a8057))) (q (q (w 0x1ce40d98016805f 0x140c11a82390f8a 0xac119401783e6 0x13f43c4402b89fe) (w 0x184409886008087 0x9341294047869a 0x1c6203832480c3 0x4200dc53f0035)) (q (w 0xb74194401182aa 0x9613f802480ef 0x33a00fc041003d 0xc00f407f8a12) (w 0x196c2538662803f 0x3f401d81248103 0x63c3ce403b8202 0x7dc10e408382e6)))))))) (q (q (q (q (q (q (q (w 0x21e0f782170426 0x2201dc03b023d 0x14fc1268061013a 0x226006800080c3) (w 0x734302400f801e 0xa1c01a8282811b 0x23e0b98232806b 0x13d204ac1770055)) (q (w 0xab40b484050fca 0x266202857d0376 0xb8a04dc8bb02ad 0x1fd204ec68705fe) (w 0x9340d840a18d2a 0x29603683908147 0x1f42053c00d0c51 0xb8402b40ad8a0a))) (q (q (w 0xdfc1c1808700be 0x20fc374827d06de 0x140c13a81f31136 0x3440cc806d001a) (w 0x1b413a839702f2 0x2b4077405782f2 0x101c2be80a50862 0xb74180822680bf)) (q (w 0x15c21840878006 0x17c00280ef015a 0x21c2374005814a 0x174282817e80af) (w 0x2fc0e781d700ae 0x14033805f02f2 0x724459802a80af 0x16002805702f2)))) (q (q (q (w 0x24c00b4057801e 0x140c3a48037012e 0x1ac1a3401783e6 0x44023405f8006) (w 0x34033c12f0402 0x69441c887e810f 0x10841a5841e814b 0x2c60d186f2815b)) (q (w 0x52059c1eb006d 0x7ac0d540bd8416 0x5ec01540bf915a 0x30e1a9833c8183) (w 0x3160e481cf02d5 0x31e09e81390bf9 0x18f2065c5030c79 0x7bc31e40cd83d6))) (q (q (w 0x34626b863c819f 0x10c2069c6950c79 0x132c31e40d5897a 0x366268863c81af) (w 0x18f206dc4bd06e5 0x7d431e40df83e6 0x39625e842e81c3 0x18f2073c57d0c79)) (q (w 0x1ddc31e40e98e7e 0x3ce3d9863c81e3 0x18f207ac3790c79 0x1e7431e40f98d1e) (w 0x40644d863c81fb 0x18f2082c7bd0c79 0x40c31e4037806e 0x1c625e80708207))))) (q (q (q (q (w 0x18f2083c3670c79 0x21431e41098342 0x6e00d863c810b 0x9a014c4bd0051) (w 0x20c31e4027897a 0x2ce059863c8107 0x18f2050c0a10c79 0x2fc31e4017802e)) (q (w 0x436202841e817f 0x432057c0af0c8d 0x53c05683f701fe 0xbcc0d280d481ff) (w 0x64302405580aa 0x39c03880da8033 0x19bc07583ba80e3 0x2e605c800881d7))) (q (q (w 0x2e404980570175 0xfa405640b98126 0x641a040ad880e 0x101c18a8087015a) (w 0x21e0968003001a 0x1814028801f0239 0x7e0068067025a 0xfe01f80490239)) (q (w 0x7e096841f003d 0xec0db805b02d5 0x181403e81cf0676 0xfc00f84050032) (w 0x212c1b7838300ce 0x340968087101a 0x93406e40198006 0x7e00380c500f2)))) (q (q (q (w 0x744016801301b9 0x2034001801f0df6 0x24c1b7838305be 0x4e05c8405000e) (w 0x10b408c810b0099 0x5ac06680b3043e 0x5740e880bf0396 0x7e065800d0df6)) (q (w 0xb6117842d006d 0x4c064807b003d 0xdbc1c083830676 0x1c035809301b6) (w 0x712009c0b9080a 0xc5c02586f3005a 0x32c05c806b0026 0x188a009c09301b6))) (q (q (w 0x17200fc64301d6 0x14740af801f0e5a 0x71405a8869045a 0xd8c05585970de6) (w 0x203400380190006 0xdbc1c082df1096 0x4c03880db0196 0x12c18b83090126)) (q (w 0x4c40480b9008a 0x101c40540078172 0x3a003c0b9000e 0x24c203801380e2) (w 0x18c058800e8033 0x7e1b782df05d6 0x22b2009c4050025 0x65c0ee80d9031e)))))) (q (q (q (q (q (w 0xcdc379817b0336 0x1bec2cb80cb001a 0x28c05f402d85be 0xb403586f303a2) (w 0xbac00f801304ae 0xdbc06d82df0702 0x7405d8019101a 0x7400480070126)) (q (w 0x1e0008093000e 0xa32009c6b70589 0x95401340198f26 0x943b0401d88be) (w 0x16641198237059e 0x4a4011856d0476 0x29c0d2868b00b2 0x191200fc50502f6))) (q (q (w 0x192425380af0206 0x7443244023895a 0x4dc30040238046 0x1d2012c0c70c16) (w 0x1cca013c1cd080a 0xb601382650a7e 0xb41d181cf0119 0x22b40004027804e)) (q (w 0x146402e804301ae 0x99429f81d10322 0xbf43dd8080805b 0xa0a01bc2bf063a) (w 0x1ac06b80a10026 0xe240d280a500da 0x147c28c838d006e 0x7440e68191010a)))) (q (q (q (w 0x59c29f802d0206 0x994013802302ca 0x2ec45c4013880a 0x4c12a853f01c2) (w 0x14fc047800100ae 0xe22009c00104aa 0x215441c816b066a 0x1cc08340238036)) (q (w 0x5a43ff831c804f 0x634015402d82ca 0x3a015c255106a 0x1adc007403784de) (w 0xfe039800e8077 0x202422186c905ed 0xc54001806b0a8a 0x2032001c77b080e))) (q (q (w 0x3cc078824f063e 0x1ac37980e48087 0x3a022c1a710c2 0x1260bc806d0d16) (w 0x252025c0bd09a5 0x7600e81ff04aa 0xae2005c00b0389 0x216428d404d80ca)) (q (w 0x3c000853f049e 0x436e80c080a3 0xec0a84059801e 0xcca02dc00f0302) (w 0x3c000803b02ea 0x16c02c80ee80c7 0x402b800f055a 0x5ac0cc87c880b3))))) (q (q (q (q (w 0x15c02c804d001e 0x3c028802b02d6 0x1014435838d0002 0x6401c80ee8057) (w 0x1ed415780630052 0x171a00cc00f0076 0xa63208883079e 0x6430983d110b9)) (q (w 0x3c3198029000a 0x18a412483270c76 0x18fc2038635001a 0x6601e80010056) (w 0x402014c2af020d 0x171c35984dd06c6 0x51a01cc3d101c6 0x41c320828b079e))) (q (q (w 0x92401c86130052 0x1400686290c66 0xac00c863f001e 0x3403a8635080e) (w 0x6630684050002 0xec11d81350c25 0x18d40268841046a 0xac29f840500ae)) (q (w 0x190400780010032 0xe629f80428053 0x15c02580911159 0x8201dc019049e) (w 0x5aa010c64d0396 0x7600c803b003a 0xa2017c02f0175 0x74017801900b2)))) (q (q (q (w 0x2200ec057014e 0x22cc0d288610736 0x39400c805701de 0x72c02e4029803a) (w 0x7401480e51072 0x5aa00ec001001e 0xe402b8015005e 0x400c801301be)) (q (w 0x1b0200ac01d001e 0xb401085dd0516 0x5ac01381050212 0x5c01c8057085a) (w 0x400c80130056 0x101400a801d001e 0x2242028075080e 0x3c018809a8027))) (q (q (w 0xae43c040158026 0x188402a81a5003e 0x3a00bc53f008a 0x1bcc0d880610dee) (w 0xa3c1d58191066e 0x4c0bd801701aa 0x20da00bc0370002 0xf400b4019909a)) (q (w 0x5600a8000802f 0x5c072886106be 0x660ce8018803b 0x7400c88610029) (w 0x3ba00ac01701ca 0x8ca00ac015002e 0x14fc0bd824d019a 0x1b5a00bc0150026))))))) (q (q (q (q (q (w 0x106a00cc013029a 0x3f4074800b016e 0x4c0bd8017000a 0x160078001002a) (w 0x1c07d815700bd 0x21e43fa80d1012e 0x5a400d80cf085a 0x54009853f02ce)) (q (w 0x540db80f8800f 0x22f407d400b8332 0x2c02f884f036e 0x20a00bc00702d6) (w 0x14bc068401d802a 0x34c37282c5012e 0xcd401a80090142 0x10b40d2838900da))) (q (q (w 0x59400380150a7e 0x1e00b801d00be 0x1c00fc02300dd 0x140078015002e) (w 0x5e00b800e800f 0x6c06782a700a5 0x2c000401b802a 0x1c00d816b001e)) (q (w 0x282005c00f000a 0x10b41c4806d0d6e 0x2c00e805f003e 0x540078005000e) (w 0x4c0548018800f 0x140e680168017 0x101c00780070016 0x1a42003c0e7000b)))) (q (q (q (w 0x14027400b800a 0x1425080c28027 0x56002835305f6 0x3fa00bc0050fc9) (w 0x20444074019800a 0x107200dc0050682 0x14210401d800a 0x8600280f4803f)) (q (w 0x1d3a011c00510e5 0x1403f4027800a 0x1600283228053 0x9c03b809d0801) (w 0x7e1a98033003e 0xbaa009c013008d 0x201a002c0050046 0x17c189801b0042))) (q (q (w 0x394003800f034a 0x6e007831310aa 0x3a010c2a9001d 0x3dc0074023834a) (w 0xae076800e804f 0x3a016c283001d 0xa24007402f855e 0xce0d1800e8063)) (q (w 0x3a01ac2ad001d 0x22440074037908e 0xee45e800e8073 0x3a01ec281001d) (w 0x2234007404383c2 0x11e034800e808b 0x3a025c099001d 0x20ec007404d814a))))) (q (q (q (q (w 0x3e15c800e809f 0x18d402b80290c7d 0xa600080170002 0xd60b580350075) (w 0x9201dc1c30029 0x8c2009c1d70026 0x221c0b58173031e 0x8c016802f0042)) (q (w 0xdc42b86ac804b 0x3ec0b5801d0116 0x641d08011110e 0x56400f401186a6) (w 0x74400881d7007e 0xb40de8025009a 0x20bc430800f0086 0x1c0728017008a))) (q (q (w 0xa4024800d0036 0x2008c0230002 0x74401a4019802e 0xc4027803b0042) (w 0x15c001803d001e 0x12001c0290002 0x402b80330386 0x72c01c8030800b)) (q (w 0x4001800503a2 0xe00882450032 0xc0138057009d 0x1600880050002) (w 0x12c016802102d5 0xbb42fb82e4801f 0x10400480270056 0x9b41648057002a)))) (q (w 0xc008800f013e 0x140e8800d0026 0x40148245000e 0x5c0008245008e) (w 0x2c00040038002 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h43 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1287 u81 81),Z2380,Z3903⟩,⟨(R u1 Z408 1),(R Z1494 u95 95),Z2745,(R u1 Z408 1)⟩,⟨(R Z670 u79 79),(R u98 Z1837 98),(R u127 Z3055 127),(R Z670 u79 79)⟩,⟨(R Z967 u81 81),(R u98 Z2151 98),Z3505,(R Z967 u81 81)⟩⟩,⟨⟨Z139,(R (R Z1363 u31 31) u59 59),(R Z2485 u128 128),(R (R Z4054 u43 43) u107 107)⟩,⟨Z486,Z1528,(R Z2804 u114 114),Z486⟩,⟨Z721,(R u34 Z1918 34),(R Z3123 u128 128),Z721⟩,⟨Z1058,Z2267,Z3618,Z1058⟩⟩,⟨⟨(R u65 Z231 65),Z1401,Z2636,(R (R Z4123 u43 43) u107 107)⟩,⟨Z588,Z1550,(R (R Z2933 u59 59) u61 61),Z588⟩,⟨(R u15 Z787 15),(R (R u103 Z2010 103) u119 119),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u15 Z787 15)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z2323 u125 125),Z3756,(R u88 (R u87 Z1156 87) 88)⟩⟩,⟨⟨(R u87 Z329 87),Z1438,Z2683,Z4161⟩,⟨(R u15 Z621 15),(R u98 Z1739 98),Z2971,(R u15 Z621 15)⟩,⟨(R u18 Z890 18),Z2063,Z3412,(R u18 Z890 18)⟩,⟨Z1247,Z2345,Z3833,Z1247⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),Z2435,Z3918⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R u65 Z434 65)⟩,⟨Z695,Z1852,Z3071,Z695⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z2160 98),Z3574,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨Z175,Z1369,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4068 u43 43) u107 107)⟩,⟨(R Z510 u66 66),Z1533,(R u63 (R u55 Z2817 55) 63),(R Z510 u66 66)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1069,(R Z2271 u107 107),Z3637,Z1069⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R Z2643 u119 119),Z4129⟩,⟨Z597,(R (R Z1627 u24 24) u31 31),Z2942,Z597⟩,⟨Z797,Z2031,Z3321,Z797⟩,⟨(R u88 (R u87 Z1211 87) 88),Z2329,Z3761,(R u88 (R u87 Z1211 87) 88)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z1443,Z2693,(R u103 (R u87 Z336 87) 103)⟩,⟨(R u15 Z632 15),(R u103 Z1791 103),Z2994,(R u15 Z632 15)⟩,⟨(R u82 Z910 82),(R (R Z2088 u33 33) u43 43),Z3456,(R u82 Z910 82)⟩,⟨Z1264,Z2359,Z3854,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1323 82),Z2462,Z3946⟩,⟨(R u65 Z446 65),Z1503,Z2782,(R u65 Z446 65)⟩,⟨Z703,(R u103 Z1881 103),(R Z3097 u64 64),Z703⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2236,Z3593,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1388 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4075⟩,⟨(R u15 Z518 15),Z1538,(R (R Z2885 u24 24) u64 64),(R u15 Z518 15)⟩,⟨(R u15 Z779 15),(R u98 Z1950 98),Z3222,(R u15 Z779 15)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z2302 u47 47) u61 61),Z3670,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨Z275,Z1427,Z2655,Z4137⟩,⟨Z610,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2958,Z610⟩,⟨Z818,(R u103 Z2043 103),Z3333,Z818⟩,⟨(R u88 (R u87 Z1215 87) 88),Z2333,Z3773,(R u88 (R u87 Z1215 87) 88)⟩⟩,⟨⟨Z357,(R (R Z1469 u31 31) u61 61),Z2700,Z357⟩,⟨Z652,(R u34 Z1811 34),Z3004,Z652⟩,⟨(R (R Z940 u17 17) u23 23),(R (R Z2114 u97 97) u107 107),Z3463,(R (R Z940 u17 17) u23 23)⟩,⟨Z1273,Z2367,Z3868,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1331 82),Z2474,Z3955⟩,⟨(R u65 Z452 65),Z1513,Z2789,(R u65 Z452 65)⟩,⟨Z711,(R Z1903 u97 97),(R Z3119 u128 128),Z711⟩,⟨(R u87 Z1051 87),Z2261,Z3614,(R u87 Z1051 87)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1393 u95 95),(R u55 Z2607 55),(R (R Z4119 u43 43) u107 107)⟩,⟨Z546,Z1546,(R u88 Z2904 88),Z546⟩,⟨(R u15 Z783 15),(R (R u103 Z2005 103) u119 119),(R (R Z3226 u125 125) u128 128),(R u15 Z783 15)⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2309,Z3733,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨Z300,Z1432,Z2679,Z4156⟩,⟨Z615,(R u34 Z1723 34),(R Z2963 u125 125),Z615⟩,⟨(R Z824 u79 79),Z2051,Z3341,(R Z824 u79 79)⟩,⟨(R u88 Z1222 88),Z2341,Z3823,(R u88 Z1222 88)⟩⟩,⟨⟨(R u88 Z398 88),Z1478,(R u55 Z2713 55),(R u88 Z398 88)⟩,⟨Z664,(R u98 Z1827 98),(R Z3017 u114 114),Z664⟩,⟨(R u87 Z960 87),(R u34 Z2131 34),Z3491,(R u87 Z960 87)⟩,⟨(R Z1282 u81 81),Z2371,Z3879,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1288,(R u127 Z2411 127),(R (R Z3907 u43 43) u107 107)⟩,⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R u1 Z417 1)⟩,⟨Z671,(R u98 Z1838 98),(R u127 Z3057 127),Z671⟩,⟨Z970,(R u98 Z2152 98),Z3512,Z970⟩⟩,⟨⟨Z141,(R (R Z1364 u31 31) u59 59),(R Z2486 u128 128),Z4056⟩,⟨Z491,Z1529,(R Z2805 u114 114),Z491⟩,⟨Z722,(R u98 Z1932 98),Z3177,Z722⟩,⟨(R u87 Z1063 87),Z2268,Z3619,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z232 65),Z1403,Z2640,Z4124⟩,⟨Z591,Z1551,(R (R Z2934 u59 59) u61 61),Z591⟩,⟨Z791,Z2011,Z3317,Z791⟩,⟨(R u88 (R u87 Z1158 87) 88),(R Z2325 u125 125),Z3758,(R u88 (R u87 Z1158 87) 88)⟩⟩,⟨⟨(R u103 Z330 103),Z1439,Z2690,Z4164⟩,⟨(R u15 Z622 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2977,(R u15 Z622 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2064,Z3417,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1248,Z2348,Z3835,Z1248⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3925⟩,⟨(R u65 Z437 65),Z1500,Z2753,(R u65 Z437 65)⟩,⟨Z700,Z1860,(R (R Z3093 u59 59) u64 64),Z700⟩,⟨(R u82 Z998 82),(R u98 Z2161 98),Z3575,(R u82 Z998 82)⟩⟩,⟨⟨Z185,Z1370,Z2525,Z4070⟩,⟨Z512,Z1534,(R u55 (R (R Z2829 u23 23) u39 39) 55),Z512⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1074 u81 81),(R Z2273 u107 107),Z3639,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1421,(R Z2645 u119 119),Z4132⟩,⟨Z598,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2947,Z598⟩,⟨Z814,(R u103 Z2039 103),Z3325,Z814⟩,⟨(R u88 (R u87 Z1212 87) 88),Z2330,Z3762,(R u88 (R u87 Z1212 87) 88)⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1445,(R Z2696 u114 114),(R u103 (R u87 Z342 87) 103)⟩,⟨(R u15 Z634 15),(R (R Z1796 u97 97) u107 107),Z2995,(R u15 Z634 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2096,Z3458,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1265,Z2361,Z3860,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1325 82),Z2463,(R (R Z3950 u43 43) u107 107)⟩,⟨(R u65 Z447 65),Z1504,Z2783,(R u65 Z447 65)⟩,⟨Z704,(R u103 Z1892 103),Z3100,Z704⟩,⟨Z1023,Z2240,Z3595,Z1023⟩⟩,⟨⟨(R u1 Z206 1),(R Z1389 u95 95),Z2594,(R (R Z4114 u43 43) u107 107)⟩,⟨(R u15 Z524 15),Z1539,Z2897,(R u15 Z524 15)⟩,⟨(R u15 Z780 15),Z1955,Z3223,(R u15 Z780 15)⟩,⟨(R u82 Z1107 82),Z2303,Z3697,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1428,Z2656,Z4140⟩,⟨Z612,(R u88 Z1643 88),(R Z2959 u125 125),Z612⟩,⟨Z819,(R u103 Z2045 103),Z3335,Z819⟩,⟨(R u88 (R u87 Z1216 87) 88),Z2335,Z3774,(R u88 (R u87 Z1216 87) 88)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z1470 u31 31) u61 61),(R u55 Z2701 55),(R Z379 u24 24)⟩,⟨Z653,(R u34 Z1812 34),Z3010,Z653⟩,⟨(R u87 Z948 87),(R (R Z2116 u97 97) u107 107),Z3465,(R u87 Z948 87)⟩,⟨Z1274,Z2368,Z3873,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1332 82),Z2476,Z3956⟩,⟨Z459,Z1515,Z2793,Z459⟩,⟨Z718,(R u34 Z1906 34),(R Z3120 u128 128),Z718⟩,⟨(R u87 Z1052 87),Z2262,Z3615,(R u87 Z1052 87)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,Z2624,(R (R Z4120 u43 43) u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),Z1547,(R (R Z2906 u119 119) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨(R u15 Z784 15),(R (R u103 Z2007 103) u119 119),(R (R Z3227 u125 125) u128 128),(R u15 Z784 15)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2311,Z3735,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R u15 Z302 15),Z1433,Z2680,Z4157⟩,⟨Z616,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2964 u125 125),Z616⟩,⟨(R Z825 u79 79),Z2052,Z3384,(R Z825 u79 79)⟩,⟨(R u88 Z1225 88),Z2342,Z3824,(R u88 Z1225 88)⟩⟩,⟨⟨(R u88 Z399 88),Z1479,(R u55 Z2716 55),(R u88 Z399 88)⟩,⟨(R Z666 u79 79),(R u98 Z1828 98),(R u127 Z3045 127),(R Z666 u79 79)⟩,⟨(R u87 Z961 87),(R u34 Z2137 34),Z3495,(R u87 Z961 87)⟩,⟨(R Z1283 u81 81),Z2374,Z3881,(R Z1283 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1296 18),(R u127 (R u103 Z2416 103) 127),Z3909⟩,⟨(R u1 Z420 1),(R (R Z1496 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R u1 Z420 1)⟩,⟨Z693,(R u98 Z1839 98),(R u127 Z3062 127),Z693⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),Z3524,(R u18 Z974 18)⟩⟩,⟨⟨Z160,(R (R Z1366 u31 31) u59 59),(R Z2487 u128 128),Z4059⟩,⟨Z497,Z1530,(R u63 (R u55 Z2808 55) 63),Z497⟩,⟨Z723,(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z723⟩,⟨(R u87 Z1064 87),Z2269,Z3620,(R u87 Z1064 87)⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R Z2641 u119 119),Z4127⟩,⟨Z592,Z1552,(R (R Z2935 u59 59) u61 61),Z592⟩,⟨Z793,Z2026,Z3318,Z793⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2326 u125 125),Z3759,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u87 Z332 87),Z1440,Z2691,(R u87 Z332 87)⟩,⟨Z628,(R u103 Z1778 103),(R Z2989 u50 50),Z628⟩,⟨(R u82 Z906 82),Z2070,Z3434,(R u82 Z906 82)⟩,⟨Z1251,Z2349,Z3837,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),(R (R Z2459 u47 47) u64 64),(R (R Z3929 u43 43) u107 107)⟩,⟨(R u65 Z440 65),Z1501,(R Z2776 u50 50),(R u65 Z440 65)⟩,⟨Z701,(R (R Z1875 u33 33) u39 39),(R (R Z3094 u59 59) u64 64),Z701⟩,⟨(R u82 Z1000 82),Z2223,Z3589,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1375,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4073⟩,⟨(R u15 Z513 15),Z1535,Z2859,(R u15 Z513 15)⟩,⟨Z777,(R u98 Z1944 98),Z3220,Z777⟩,⟨Z1076,(R (R Z2299 u47 47) u61 61),Z3641,Z1076⟩⟩,⟨⟨Z244,Z1423,(R Z2646 u119 119),Z4135⟩,⟨Z607,(R (R Z1629 u31 31) u64 64),Z2948,Z607⟩,⟨Z815,(R u103 Z2040 103),Z3327,Z815⟩,⟨(R u88 (R u87 Z1213 87) 88),Z2331,Z3763,(R u88 (R u87 Z1213 87) 88)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z1446,(R Z2697 u114 114),(R u103 (R u87 Z345 87) 103)⟩,⟨Z650,Z1799,Z2998,Z650⟩,⟨Z917,Z2109,Z3460,Z917⟩,⟨Z1267,Z2363,Z3861,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1328 82),Z2465,Z3951⟩,⟨(R u65 Z449 65),Z1508,Z2787,(R u65 Z449 65)⟩,⟨Z706,(R u103 Z1893 103),Z3113,Z706⟩,⟨Z1043,Z2242,Z3596,Z1043⟩⟩,⟨⟨(R u1 Z207 1),(R Z1390 u95 95),(R u55 Z2595 55),(R (R Z4115 u43 43) u107 107)⟩,⟨(R u15 Z529 15),Z1541,(R u88 Z2898 88),(R u15 Z529 15)⟩,⟨(R u15 Z781 15),(R u103 Z1999 103),(R (R Z3224 u125 125) u128 128),(R u15 Z781 15)⟩,⟨(R u82 Z1109 82),Z2304,Z3706,(R u82 Z1109 82)⟩⟩,⟨⟨Z288,Z1429,Z2665,Z4153⟩,⟨Z613,(R u88 Z1646 88),(R Z2960 u125 125),Z613⟩,⟨Z821,(R u103 Z2046 103),Z3337,Z821⟩,⟨(R u88 (R u87 Z1217 87) 88),Z2337,Z3813,(R u88 (R u87 Z1217 87) 88)⟩⟩,⟨⟨Z380,(R (R Z1471 u31 31) u61 61),(R u55 Z2703 55),Z380⟩,⟨Z654,(R u34 Z1813 34),(R Z3015 u114 114),Z654⟩,⟨(R u87 Z950 87),(R u34 Z2119 34),Z3467,(R u87 Z950 87)⟩,⟨Z1277,Z2369,Z3874,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1334 82),(R Z2482 u128 128),Z3960⟩,⟨(R Z483 u2 2),Z1516,Z2795,(R Z483 u2 2)⟩,⟨Z719,(R u34 Z1912 34),Z3121,Z719⟩,⟨(R u87 Z1053 87),Z2265,Z3616,(R u87 Z1053 87)⟩⟩,⟨⟨(R u65 Z226 65),Z1399,Z2634,(R (R Z4121 u43 43) u107 107)⟩,⟨(R (R Z564 u79 79) u107 107),Z1548,Z2912,(R (R Z564 u79 79) u107 107)⟩,⟨(R u15 Z785 15),(R (R u103 Z2008 103) u119 119),(R Z3229 u128 128),(R u15 Z785 15)⟩,⟨(R u82 Z1120 82),Z2315,Z3739,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z305 15),Z1436,Z2681,Z4158⟩,⟨Z617,(R u98 Z1735 98),Z2965,Z617⟩,⟨(R Z827 u79 79),Z2054,Z3385,(R Z827 u79 79)⟩,⟨(R u88 Z1234 88),Z2343,Z3829,(R u88 Z1234 88)⟩⟩,⟨⟨Z401,Z1481,Z2732,Z401⟩,⟨(R Z667 u79 79),(R u98 Z1829 98),(R u127 Z3049 127),(R Z667 u79 79)⟩,⟨(R u87 Z962 87),(R u98 Z2145 98),Z3496,(R u87 Z962 87)⟩,⟨(R Z1285 u81 81),Z2375,Z3895,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),(R u127 (R u103 Z2422 103) 127),Z3912⟩,⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R u1 Z426 1)⟩,⟨Z694,Z1850,(R Z3068 u107 107),Z694⟩,⟨(R Z995 u24 24),(R u98 Z2157 98),Z3572,(R Z995 u24 24)⟩⟩,⟨⟨Z172,(R (R Z1367 u31 31) u59 59),Z2488,Z4061⟩,⟨Z498,Z1532,(R u63 (R u55 Z2811 55) 63),Z498⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u87 Z1065 87),(R Z2270 u107 107),Z3632,(R u87 Z1065 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1406,(R Z2642 u119 119),Z4128⟩,⟨Z595,Z1606,(R (R Z2938 u59 59) u61 61),Z595⟩,⟨Z796,Z2029,Z3319,Z796⟩,⟨(R u88 (R u87 Z1210 87) 88),(R Z2328 u125 125),Z3760,(R u88 (R u87 Z1210 87) 88)⟩⟩,⟨⟨(R u103 Z333 103),Z1442,Z2692,(R u103 Z333 103)⟩,⟨(R u15 Z630 15),(R u103 Z1779 103),Z2992,(R u15 Z630 15)⟩,⟨(R u82 Z907 82),(R (R Z2086 u33 33) u43 43),Z3452,(R u82 Z907 82)⟩,⟨Z1262,Z2358,Z3848,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1322 82),(R (R Z2460 u47 47) u64 64),Z3931⟩,⟨(R u65 Z443 65),Z1502,Z2781,(R u65 Z443 65)⟩,⟨Z702,(R u103 Z1880 103),(R (R Z3096 u59 59) u64 64),Z702⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2235,Z3591,(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨Z194,Z1381,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4074⟩,⟨(R u15 Z517 15),Z1536,(R u55 Z2865 55),(R u15 Z517 15)⟩,⟨(R u15 Z778 15),(R u98 Z1948 98),Z3221,(R u15 Z778 15)⟩,⟨(R u18 Z1095 18),(R (R Z2300 u47 47) u61 61),Z3661,(R u18 Z1095 18)⟩⟩,⟨⟨Z262,Z1424,Z2647,Z4136⟩,⟨Z608,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2952,Z608⟩,⟨Z816,(R u103 Z2042 103),Z3328,Z816⟩,⟨(R u88 (R u87 Z1214 87) 88),Z2332,Z3764,(R u88 (R u87 Z1214 87) 88)⟩⟩,⟨⟨Z353,Z1447,(R Z2699 u114 114),Z353⟩,⟨Z651,(R u34 Z1810 34),Z3003,Z651⟩,⟨Z926,(R (R Z2112 u97 97) u107 107),Z3462,Z926⟩,⟨Z1268,Z2365,Z3866,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),Z2466,Z3952⟩,⟨(R u65 Z450 65),Z1510,Z2788,(R u65 Z450 65)⟩,⟨Z710,(R u103 Z1894 103),(R Z3118 u128 128),Z710⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z2247 u43 43),Z3613,(R (R Z1046 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1392 u95 95),(R u55 Z2601 55),(R (R Z4118 u43 43) u107 107)⟩,⟨Z541,Z1545,(R u88 Z2901 88),Z541⟩,⟨(R u15 Z782 15),(R u103 Z2002 103),(R (R Z3225 u125 125) u128 128),(R u15 Z782 15)⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2306,Z3730,(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨(R Z296 u66 66),Z1430,Z2678,Z4154⟩,⟨Z614,(R (R Z1655 u95 95) u128 128),(R Z2961 u125 125),Z614⟩,⟨Z822,(R u103 Z2047 103),Z3339,Z822⟩,⟨(R u88 (R u87 Z1218 87) 88),Z2339,Z3816,(R u88 (R u87 Z1218 87) 88)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z1473 u31 31) u61 61),(R u55 Z2704 55),(R u88 Z395 88)⟩,⟨Z663,(R u98 Z1826 98),(R Z3016 u114 114),Z663⟩,⟨Z952,(R u34 Z2126 34),Z3488,Z952⟩,⟨Z1280,Z2370,Z3875,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1337,(R Z2484 u128 128),(R (R Z4039 u43 43) u107 107)⟩,⟨(R Z484 u2 2),Z1527,(R Z2802 u114 114),(R Z484 u2 2)⟩,⟨Z720,(R u34 Z1917 34),(R Z3122 u128 128),Z720⟩,⟨Z1057,Z2266,Z3617,Z1057⟩⟩,⟨⟨(R u65 Z227 65),Z1400,Z2635,(R (R Z4122 u43 43) u107 107)⟩,⟨Z565,Z1549,Z2922,Z565⟩,⟨(R u15 Z786 15),(R (R u103 Z2009 103) u119 119),(R u127 Z3258 127),(R u15 Z786 15)⟩,⟨(R u82 Z1121 82),Z2317,Z3741,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1437,Z2682,Z4160⟩,⟨Z618,(R u98 Z1736 98),Z2966,Z618⟩,⟨(R Z828 u79 79),Z2055,Z3399,(R Z828 u79 79)⟩,⟨Z1235,Z2344,Z3830,Z1235⟩⟩,⟨⟨Z406,Z1490,Z2733,Z406⟩,⟨(R Z668 u79 79),(R u98 Z1836 98),(R u127 Z3051 127),(R Z668 u79 79)⟩,⟨Z963,(R u98 Z2148 98),Z3498,Z963⟩,⟨(R Z1286 u81 81),Z2377,Z3896,(R Z1286 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

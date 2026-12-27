import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2563737 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1687630) (lf 141838208024582) (lf 141838208024582)) (lf 12684992683) (lf 936862535504150670) (lf 134156727763122)) (node (node (lf 113809185431691) (lf 133056342933606) (lf 113809185431691) (lf 113809185431691)) (lf 1089971177462849682) (lf 16443416787) (lf 8657969249)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 6376087639) (lf 3522881)) (node (lf 30239724199943) (lf 127007486173319) (lf 1630362445917470762) (lf 3539315))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 132505178595529) (lf 139104664576213)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 14430126278) (lf 3383707)) (node (lf 120409073885339) (lf 68723570860061) (lf 15101198496) (lf 3244369)) (node (lf 1035927981128999046) (lf 1044949476249747592) (lf 13429788191944845393964) (lf 3383707))) (node (node (node (lf 1138699) (lf 117661569302606) (lf 1138699) (lf 1138699)) (lf 62125695672337) (lf 50033618231379) (lf 13872528070710125199416)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 66526963769369) (lf 3211559)) (node (lf 103914386137229) (lf 4094107697) (lf 1612345848116068390) (lf 3514795)) (node (lf 12416524425) (lf 129207314768011) (lf 1974447) (lf 133050571571216))) (node (node (node (lf 7453250302387237781643) (lf 138552827412566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878470707) (lf 120410953375891) (lf 139104664527037)) (node (lf 118207768879251) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3424567)) (node (lf 88521223381137) (lf 56630151028807) (lf 13282196222757367775272) (lf 3457387)) (node (lf 102815948431499) (lf 13758980237) (lf 13577380161131920359472) (lf 138548666662936)))) (node (node (node (node (lf 9799024774) (lf 1884262) (lf 9799024774) (lf 9799024774)) (lf 11879686285) (lf 62128917192783) (lf 68727597867123)) (node (node (lf 113811198697607) (lf 133056611369066) (lf 113811198697607) (lf 113811198697607)) (lf 4094074931) (lf 1761367) (lf 3187075)) (node (lf 828750302635278472) (lf 103366643826858) (lf 53332555800657) (lf 3227973)) (node (lf 10846928735012546469894) (lf 1646665) (lf 15906726059) (lf 3252619))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 96218744414351) (lf 132505178595473) (lf 136905641074869)) (node (lf 3422740499) (lf 31339772796967) (lf 118211594469526) (lf 3211543)) (node (lf 981870491076804746) (lf 8389107757) (lf 194620672491619) (lf 3359063)) (node (lf 7046766631) (lf 58829979639883) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 63228026216531) (lf 136905574121656)) (node (lf 117108525703317) (lf 3825655861) (lf 51133398278171) (lf 3359023)) (node (lf 846764701413228684) (lf 1441222253529727024) (lf 15504007335) (lf 3359079)) (node (lf 1400875) (lf 1679437) (lf 1892559) (lf 1245208))) (node (node (node (lf 112709673787531) (lf 131956025983066) (lf 112709673787531) (lf 112709673787531)) (lf 11289920813158069854226) (lf 981902380739747986) (lf 16980476092)) (node (lf 118209782145171) (lf 136901614297257) (lf 68725987057755) (lf 3211577)) (node (lf 88521156264080) (lf 47834057990151) (lf 136904835915945) (lf 3342701)) (node (lf 129205167022219) (lf 1695823) (lf 1990771) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 2031736) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 62128917192777) (lf 68727597867093)) (node (node (lf 82209907429036952849072140) (lf 136355548954736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852204085) (lf 48934106488855) (lf 3285391)) (node (lf 50031738707987) (lf 102816283967642) (lf 106390194929471084095537232) (lf 3342663)) (node (lf 96218610196615) (lf 5973352521) (lf 1941613) (lf 3506553))) (node (node (node (lf 110510650499207) (lf 119859250413626) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 132506252353737) (lf 1135041812513849524)) (node (lf 10403094675) (lf 1396146124410372118) (lf 66526963769431) (lf 3490077)) (node (lf 1286173) (lf 103916399599773) (lf 16242229475) (lf 3211609)) (node (lf 7046897705) (lf 12175328519691929477130) (lf 139104127393965) (lf 1179664))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (lf 797232803100295312) (lf 12470404365078758055954) (lf 2072701)) (node (lf 30238247673875) (lf 8120639543) (lf 12765570287955625000986) (lf 3506479)) (node (lf 18143888220177) (lf 630857) (lf 66528037642343) (lf 3506535)) (node (lf 32438747488267) (lf 5167996941) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 918828891648401546) (lf 126458870415456) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 1744981) (lf 25636634718)) (node (lf 963870386017198226) (lf 1116994424628740264) (lf 68725987057749) (lf 3473723)) (node (lf 1417385) (lf 12027736546106405347334) (lf 136904835670185) (lf 3441009)) (node (lf 3288703019) (lf 12322848423588720623686) (lf 1666395641519816786) (lf 128653330300956)))) (node (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (lf 26941189349391) (lf 123709085573325) (lf 13724936103172250435636)) (node (node (lf 114910844559497) (lf 138555109113976) (lf 114910844559497) (lf 114910844559497)) (lf 12148170901) (lf 12617996333166656897046) (lf 3449251)) (node (lf 102814874558611) (lf 4094124061) (lf 1843408) (lf 3359055)) (node (lf 127005875364007) (lf 15638012103) (lf 68726792478797) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 131953878499386) (lf 110511187435657) (lf 110511187435657)) (lf 3288719377) (lf 8855446076609906966728) (lf 66528306077753)) (node (lf 14161207443) (lf 100617327796375) (lf 66526963769429) (lf 3260709)) (node (lf 103914654638235) (lf 139100905906333) (lf 57731273482279) (lf 3375457)) (node (lf 15637749927) (lf 129206375243915) (lf 1135039063399170220) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 128657222615126) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 118211795902611) (lf 14020102025498824900700)) (node (lf 47832446984199) (lf 8120639541) (lf 14698561738) (lf 3309875)) (node (lf 2214797329) (lf 1745101) (lf 66527500754985) (lf 3342697)) (node (lf 10994520702001000833034) (lf 7315628109) (lf 62129454063665) (lf 128653061865496))) (node (node (node (lf 43433863536651) (lf 136354475212896) (lf 43433863536651) (lf 43433863536651)) (lf 133603213631667) (lf 6241853525) (lf 1056893)) (node (lf 48932092846089) (lf 1414163272303001642) (lf 68725987057693) (lf 3408193)) (node (lf 1368103) (lf 127008023060679) (lf 59930565173291) (lf 3539313)) (node (lf 3288702989) (lf 114912858300615) (lf 134706483585203) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 1753174) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 1089973376486105234) (lf 14295916693) (lf 1056881)) (node (lf 720660063086346376) (lf 103916399648923) (lf 6376087631) (lf 3547567)) (node (lf 56628540203047) (lf 127008023044231) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 114912858284177) (lf 139104664576181)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 14430126230) (lf 3244303)) (node (lf 120409073868947) (lf 4094074909) (lf 15101198496) (lf 3162451)) (node (lf 1384489) (lf 1663051) (lf 13429788193594314162220) (lf 3408255))) (node (node (node (lf 1812062219) (lf 119860592590926) (lf 1812062219) (lf 1812062219)) (lf 7583703081) (lf 63227757764691) (lf 13872528070710125068344)) (node (lf 86321931657363) (lf 101167352037526) (lf 103972048106303450790821912) (lf 3162411)) (node (lf 6936696433977169445004) (lf 4094107681) (lf 1612345298024710182) (lf 3162467)) (node (lf 15637881001) (lf 1053962173398221003) (lf 1925351) (lf 136349106503696))) (node (node (node (lf 15944059559947) (lf 123159932829786) (lf 15944059559947) (lf 15944059559947)) (lf 63225610002451) (lf 133605092909203) (lf 16980541676)) (node (lf 100615582834823) (lf 101717107974297) (lf 120410617757850) (lf 3473719)) (node (lf 123705863938201) (lf 56630687899719) (lf 13282196226605859799080) (lf 3539307)) (node (lf 129205167038635) (lf 15906513101) (lf 16175177937) (lf 1277980)))) (node (node (node (node (lf 1105927) (lf 1917034) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 53331750412305) (lf 66528306159701)) (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 52232775721043) (lf 3195139)) (node (lf 828750302635262088) (lf 103366643826842) (lf 53332555800609) (lf 3293509)) (node (lf 10847144907794660253702) (lf 5436416071) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452199) (lf 132506252353741) (lf 139104664330421)) (node (lf 5570224147) (lf 1396146674501828646) (lf 53332287348821) (lf 3277079)) (node (lf 981886983818403986) (lf 8389107741) (lf 194621209362531) (lf 3424599)) (node (lf 3825606697) (lf 58829174300683) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 50033618214931) (lf 16712106168)) (node (lf 954862087250813074) (lf 66524279136309) (lf 51133398212635) (lf 3408175)) (node (lf 846763051944411276) (lf 1441222253529727008) (lf 127008828350631) (lf 3408231)) (node (lf 32438747504683) (lf 5436448843) (lf 1892527) (lf 100065759117336))) (node (node (node (lf 95118293049483) (lf 133055537627226) (lf 95118293049483) (lf 95118293049483)) (lf 11289920815357093109778) (lf 1089988771796639890) (lf 139104597409980)) (node (lf 118209782145159) (lf 136901614297241) (lf 53332555816989) (lf 3359035)) (node (lf 123156108116120) (lf 56630151012359) (lf 136905372803273) (lf 3285391)) (node (lf 1053937981860438154) (lf 44535523139655) (lf 64329148555347) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 2064508) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486540) (lf 62128917192721) (lf 68727597867061)) (node (node (lf 82209907429036952849072136) (lf 138554572243056) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852236853) (lf 52232641470535) (lf 3293443)) (node (lf 50031738707979) (lf 1548349) (lf 106390194929471084095537184) (lf 3162443)) (node (lf 100616656707719) (lf 7047094345) (lf 68727060930667) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 123157785346106) (lf 92919001325703) (lf 92919001325703)) (lf 3288719405) (lf 123709085524113) (lf 1135043461982617780)) (node (lf 12013707411) (lf 101717107957927) (lf 53332287348761) (lf 3178789)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 16242262243) (lf 3391835)) (node (lf 11879653543) (lf 120410416455883) (lf 1135039063399416012) (lf 95667175669776))) (node (node (node (lf 13624254603) (lf 119861129461846) (lf 13624254603) (lf 13624254603)) (lf 1080961229026328744) (lf 12470512453668838203410) (lf 68727329366109)) (node (lf 30238247673863) (lf 66524279136297) (lf 12765570287955624935450) (lf 3522863)) (node (lf 2214830105) (lf 178126521466952) (lf 62129454243913) (lf 3539303)) (node (lf 58827831894059) (lf 6241787981) (lf 62129722695761) (lf 119856968712216))) (node (node (node (lf 918828892453707914) (lf 128657893703776) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816485367955) (lf 5973385299) (lf 8658067577)) (node (lf 963870386017198214) (lf 1116994424494424216) (lf 53332555767837) (lf 3522875)) (node (lf 1482921) (lf 12027736550504451858438) (lf 1080992019110232232) (lf 3457393)) (node (lf 4094009387) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 131951865233436)))) (node (node (node (node (lf 11208302727) (lf 102266795671606) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 132505178595533) (lf 139104933028083)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 12617996333166656798742) (lf 3482023)) (node (lf 120407060603027) (lf 8389107771) (lf 15101198496) (lf 3457359)) (node (lf 127005875298439) (lf 13490512009) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 110512261177481) (lf 133053390143546) (lf 110512261177481) (lf 110512261177481)) (lf 7583703087) (lf 8855378520966094717072) (lf 66528305946681)) (node (lf 12013756563) (lf 828762948696850582) (lf 53332287332377) (lf 3309861)) (node (lf 103914386186389) (lf 851282596235411612) (lf 57731273252903) (lf 3408225)) (node (lf 12416589993) (lf 129207314800843) (lf 1974507) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 133605361361107) (lf 14020102025498824900668)) (node (lf 10256632912558071889926) (lf 3825541145) (lf 120410617757850) (lf 3326259)) (node (lf 53328528744465) (lf 14228750536) (lf 66528037642313) (lf 3359083)) (node (lf 10994736874783114616842) (lf 6241755149) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (node (lf 43433863536647) (lf 138553498501216) (lf 43433863536647) (lf 43433863536647)) (lf 133602945163411) (lf 7852466261) (lf 8658034801)) (node (lf 84122774184073) (lf 1414163272303001626) (lf 6510338139) (lf 3440961)) (node (lf 30239724216359) (lf 118210990497927) (lf 59930564976683) (lf 3359091)) (node (lf 7315267629) (lf 14027448523) (lf 133605898215603) (lf 1425454))))) (node (node (node (node (node (lf 1204359) (lf 1785946) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 53331750412365) (lf 133605831098546)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 16443416725) (lf 1056865)) (node (lf 828750302635278484) (lf 103916399583387) (lf 6376054863) (lf 3178821)) (node (lf 56628003266567) (lf 963883583378350214) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 11208417415) (lf 128655075131446) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 132506252353743) (lf 139104933028053)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 118211594469526) (lf 3490065)) (node (lf 120409073868939) (lf 8389107765) (lf 1859683) (lf 3293523)) (node (lf 3288670247) (lf 58829174317131) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 2885804043) (lf 123159127523406) (lf 2885804043) (lf 2885804043)) (lf 7583703057) (lf 63228026200147) (lf 13872528070709319761976)) (node (lf 117108257235091) (lf 100617260679318) (lf 1794139) (lf 3244331)) (node (lf 720662262378037388) (lf 4094042145) (lf 15638257891) (lf 3309923)) (node (lf 15637749897) (lf 1053955576194228362) (lf 1925327) (lf 138548129792016))) (node (node (node (lf 24740957921293) (lf 126458467762266) (lf 24740957921293) (lf 24740957921293)) (lf 63225878437907) (lf 133605361344659) (lf 139104597409980)) (node (lf 118207768879239) (lf 136901614297269) (lf 53332555817045) (lf 3506487)) (node (lf 123705863938193) (lf 56629748359175) (lf 136905372803303) (lf 3178861)) (node (lf 102816082649227) (lf 14027432077) (lf 16175145169) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 1966192) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 62127843434513) (lf 66528306159669)) (node (node (lf 44532435656719) (lf 138554169589866) (lf 44532435656719) (lf 44532435656719)) (lf 4094107701) (lf 48934106587159) (lf 3227907)) (node (lf 1269787) (lf 103366643761306) (lf 53332555735073) (lf 3342661)) (node (lf 10847144912192706764806) (lf 5973286983) (lf 15772442795) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 113262180548666) (lf 22541666230281) (lf 22541666230281)) (lf 11745452175) (lf 123709085556881) (lf 1135043461982863540)) (node (lf 3422773267) (lf 1396146674501828630) (lf 66526426882133) (lf 3244315)) (node (lf 981886983818403978) (lf 103916399665309) (lf 194621209395299) (lf 3490135)) (node (lf 7046832169) (lf 12175256455500821782538) (lf 139104396091597) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 133054732320846) (lf 5033517067) (lf 5033517067)) (lf 132503030833297) (lf 63227757748243) (lf 136905574121656)) (node (lf 954862087519248530) (lf 3825655849) (lf 50033349713947) (lf 3440943)) (node (lf 846764701413179532) (lf 1441222253529661472) (lf 1044962122311188646) (lf 3424615)) (node (lf 58827026571307) (lf 6241755211) (lf 1695919) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 136354072559706) (lf 95118293082253) (lf 95118293082253)) (lf 102816619602099) (lf 1089990970819895442) (lf 139104597409980)) (node (lf 819738705199775878) (lf 136901614280857) (lf 68725718605909) (lf 3391803)) (node (lf 123156108116112) (lf 56630687883271) (lf 136905372803241) (lf 3375473)) (node (lf 1053944578930204810) (lf 44535523106831) (lf 64329148555315) (lf 123155772080156)))) (node (node (node (node (lf 4764917767) (lf 113261375242286) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 101553310987325458780586000) (lf 13724918087124272185396)) (node (node (lf 82209907429036952849055752) (lf 136355683172466) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12416622771) (lf 47834326425623) (lf 3326211)) (node (lf 10404224881745549475850) (lf 4094124085) (lf 106390194929471084095471648) (lf 3244363)) (node (lf 127005875314855) (lf 7047159881) (lf 62129722712141) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 126456320278586) (lf 110511187370119) (lf 110511187370119)) (lf 3288719401) (lf 132505178546321) (lf 2039929)) (node (lf 10403111059) (lf 101717107957911) (lf 66526426882121) (lf 3195173)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 1892455) (lf 3490139)) (node (lf 12416524455) (lf 129207314784459) (lf 1135039063399415980) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 123159664394326) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 120410953392339) (lf 68727329366077)) (node (lf 47832447000599) (lf 66524279136281) (lf 12765570287405265141786) (lf 3162419)) (node (lf 2214830097) (lf 1679561) (lf 62129454243881) (lf 3211625)) (node (lf 58827026554891) (lf 7315529805) (lf 62129722695729) (lf 123155503644696))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 133603213615283) (lf 6241820755) (lf 8658067569)) (node (lf 963870385950048390) (lf 1531963) (lf 68725987057741) (lf 3350935)) (node (lf 1482925) (lf 118211393167559) (lf 1925227) (lf 3482023)) (node (lf 7315234859) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 133051376877596)))) (node (node (node (node (lf 13355786375) (lf 113261912113206) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 114912858316945) (lf 136905641320661)) (node (lf 7674566190327676371080) (lf 12685090997) (lf 12617996332616565440534) (lf 3514795)) (node (lf 102814874558603) (lf 68723570860085) (lf 1843360) (lf 3490127)) (node (lf 819750800968704134) (lf 15638077641) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 136351925076026) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688721) (lf 8855446076609772716176) (lf 66527500640313)) (node (lf 14161240211) (lf 101167352135846) (lf 66526963769417) (lf 3326245)) (node (lf 103914386186381) (lf 1135011022429913260) (lf 1612345848116297798) (lf 3440993)) (node (lf 11879653513) (lf 120410416439435) (lf 1974503) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 63225475784723) (lf 120410819158163) (lf 14020102025498824769596)) (node (lf 10256777027746147745798) (lf 8120639529) (lf 14698561690) (lf 3359031)) (node (lf 6509830169) (lf 1630279) (lf 66528037642281) (lf 3391851)) (node (lf 10994736881380184383498) (lf 14027432139) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (node (lf 9961593089371192508422) (lf 128658296356966) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133603213598867) (lf 5973385237) (lf 8658034785)) (node (lf 101715631349911) (lf 1414163272302936090) (lf 6510338135) (lf 3473729)) (node (lf 56628003282983) (lf 127008023109831) (lf 58830516477995) (lf 3391859)) (node (lf 7315365933) (lf 14027448519) (lf 134156727894226) (lf 1490998))))) (node (node (node (node (node (lf 1204363) (lf 1835104) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 53331750412361) (lf 2007157)) (node (node (lf 113811198697611) (lf 131957099724906) (lf 113811198697611) (lf 113811198697611)) (lf 3825639475) (lf 134154714497172) (lf 3162371)) (node (lf 828746454143238280) (lf 102816351084699) (lf 1843297) (lf 3195205)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 15906726091) (lf 3342709))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 97318524510375) (lf 123709085573265) (lf 139104933028021)) (node (lf 1204243) (lf 1499191) (lf 14430027926) (lf 3522833)) (node (lf 837755303000948874) (lf 4094009373) (lf 63229100089443) (lf 3342675)) (node (lf 3825541159) (lf 58829979623499) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 63227623530515) (lf 16712106216)) (node (lf 99516339658901) (lf 1515577) (lf 51133398278219) (lf 3309867)) (node (lf 846764701413228692) (lf 3825606689) (lf 128108608413863) (lf 3342691)) (node (lf 8560118009301034123400) (lf 1053962173263995018) (lf 1925295) (lf 85772107743256))) (node (node (node (lf 86321394720907) (lf 128657491050586) (lf 86321394720907) (lf 86321394720907)) (lf 11289668611578937106450) (lf 1089990970954121427) (lf 16980541628)) (node (lf 118209782161559) (lf 101717107875993) (lf 53332555817037) (lf 3522871)) (node (lf 123705863905425) (lf 56630687948871) (lf 136904835915977) (lf 3244397)) (node (lf 129205167055019) (lf 1062963875027697804) (lf 1085497268139327664) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 1982578) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 62128917192781) (lf 68727329415221)) (node (node (lf 44533509529617) (lf 133057014022256) (lf 44533509529617) (lf 44533509529617)) (lf 3825639445) (lf 52232775721031) (lf 3260675)) (node (lf 50031738724379) (lf 846779546229620890) (lf 53332287299617) (lf 3162439)) (node (lf 100617059377319) (lf 7047028807) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 117660227125306) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 132505178579089) (lf 1117027414004367540)) (node (lf 5570453523) (lf 1396146674501730326) (lf 53332287348809) (lf 3277083)) (node (lf 981886983751221386) (lf 139100906021045) (lf 15705358563) (lf 3539287)) (node (lf 3825541129) (lf 12175328513094859710474) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 132503030800529) (lf 63228026183699) (lf 16712007864)) (node (lf 1237015) (lf 3825655833) (lf 12765570287955625001034) (lf 3457327)) (node (lf 1318945) (lf 1441222253261226016) (lf 1908841) (lf 3457383)) (node (lf 58827831877675) (lf 7315497035) (lf 1080992568866095278) (lf 113259898847256))) (node (node (node (lf 112710479126669) (lf 138553095848026) (lf 112710479126669) (lf 112710479126669)) (lf 100617462112403) (lf 1089990970954113170) (lf 1056863)) (node (lf 963853893275631750) (lf 136901614182553) (lf 68725718605853) (lf 3440955)) (node (lf 160532187676712) (lf 12027664488512367419398) (lf 132506789159081) (lf 3408241)) (node (lf 1417261) (lf 43435743043599) (lf 63228563054643) (lf 126454307012636)))) (node (node (node (node (lf 4765048839) (lf 131953073193006) (lf 4765048839) (lf 4765048839)) (lf 26941189349415) (lf 101553901283135817486237712) (lf 13724936101522781667380)) (node (node (lf 97316510998665) (lf 138554706460786) (lf 97316510998665) (lf 97316510998665)) (lf 12685058227) (lf 12617996333166656897094) (lf 3350935)) (node (lf 10404368996933625331722) (lf 4094124077) (lf 106390194929471083827036192) (lf 3342667)) (node (lf 100617059360903) (lf 14027399367) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 128655343566906) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 132506252353681) (lf 66528306077785)) (node (lf 12013723795) (lf 101717107859607) (lf 66526426882073) (lf 3227941)) (node (lf 88521223397525) (lf 139100905971869) (lf 57731273482311) (lf 3318163)) (node (lf 11342766217) (lf 120410282221707) (lf 1080994218401956012) (lf 113259361976336))) (node (node (node (lf 11476787339) (lf 126458199326806) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 133605092925651) (lf 68727329235005)) (node (lf 47832446984211) (lf 3825639449) (lf 120410684874907) (lf 3277107)) (node (lf 6509830173) (lf 1745097) (lf 66527500755017) (lf 3309929)) (node (lf 58827831861259) (lf 5436448781) (lf 62129722499121) (lf 126454038577176))) (node (node (node (lf 43433863553039) (lf 133055940280416) (lf 43433863553039) (lf 43433863553039)) (lf 102816619585683) (lf 7852433491) (lf 8658067553)) (node (lf 1253401) (lf 33539064487979) (lf 53332555702301) (lf 3375425)) (node (lf 12081004712) (lf 113812943986823) (lf 59930565173323) (lf 3506545)) (node (lf 4094042157) (lf 12322848423038629232654) (lf 1666395090623021106) (lf 136349911810076)))) (node (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 123709085573321) (lf 136905641320629)) (node (lf 7674638247921714299016) (lf 12416622741) (lf 118211661586583) (lf 3547567)) (node (lf 120407060603019) (lf 68723570860077) (lf 15101198496) (lf 3211601)) (node (lf 1035923583082487942) (lf 14027399305) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703085) (lf 1728595) (lf 13872528070710125199448)) (node (lf 14161436819) (lf 101167352135830) (lf 53332287234073) (lf 3162407)) (node (lf 103914654638221) (lf 1135011022027194524) (lf 1612345848116297766) (lf 3490145)) (node (lf 15637815465) (lf 129206509461643) (lf 1974479) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 32439284424723) (lf 133605361377491) (lf 14020102025498287898684)) (node (lf 100615582834835) (lf 8120639513) (lf 14698496154) (lf 3408183)) (node (lf 6509830161) (lf 47834058006599) (lf 13282160193960348811304) (lf 3441003)) (node (lf 102816082665643) (lf 15906480331) (lf 13577380161132188794928) (lf 136349643374616))) (node (node (node (lf 96216999387275) (lf 131956831289446) (lf 96216999387275) (lf 96216999387275)) (lf 837769598330101906) (lf 7852499029) (lf 1056889)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 6510338127) (lf 3506497)) (node (lf 56628540153895) (lf 118211393151111) (lf 1630362445917470794) (lf 3424627)) (node (lf 11879686315) (lf 13893198023) (lf 134156727894194) (lf 1523770))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eca44dc45f0941 0xfc23d9c2450476 0x178244ec40909fe 0x1e843a4489f8f66) (w 0x21c42a888789143 0x229626087d69147 0x1e8437b48a78aa2 0x21d426087da9153)) (q (w 0x1a7c38048ab9122 0x22b626087c88e03 0x229443848af9022 0x1e3c3c648a59106) (w 0xd3a459c6fb1163 0x1e8436448b5848a 0x1e343c7873c916f 0x154431f473d8a2e))) (q (q (w 0x22e600f80088f1b 0x22ee350879f0ce1 0x1ce245ec7a10f15 0x1e843cf48bf8f42) (w 0x230e33887391183 0x22843c548c58a2e 0x15443c6853d118f 0x1bae3d086ea9193)) (q (w 0x232e40684130f61 0x5bc38587370d75 0x1d3a467c353119b 0x234e2a188d18d36) (w 0x19c4460c8c10f15 0x22a436448d58f1a 0x22f645e86dc8d93 0xafa46bc3bb09b1)))) (q (q (q (w 0x1e843b648d9858e 0xd6a46ec79f11b7 0xd6a46fc41d0846 0x1ce428b48e187ce) (w 0x23963c4876691c7 0x239e0b785a10d6e 0xd4c2d088e50e11 0x1a963a086a48b43)) (q (w 0x1db2472c183043d 0x8ec1a748e9916e 0x23b63d4867091d7 0x227a477c0e5094d) (w 0x13ec402489f8aa2 0x74c11048f1900e 0x23d63fd87ff11e7 0x145c47bc63d0bc1))) (q (q (w 0x1bdc39c876d069e 0x23ee13e800891f3 0x1acc36ac7950da9 0xaaa47ec16f04d2) (w 0xc6c1a448ff85a2 0x240e15086329203 0x19cc309831d0cb5 0x241e00d803e920b)) (q (w 0x1d22484c397094d 0xa5413f474991b6 0x243637586f69217 0x1802487c7890e11) (w 0xcd418549118c36 0x245635087989227 0x1bfc48bc7410e7d 0x1c6a48dc5151233))))) (q (q (q (q (w 0x1a14403471b8eea 0x1c763a0871c923b 0x1a6437046d18da2 0x1e6c3ce86f8923f) (w 0x248e28088049243 0x249608d811f0011 0x249e08c811d0011 0x19c2494c79d0dd9)) (q (w 0xecc26f47a58f4a 0x24b634d86ce9257 0x4ae09680070255 0x200a096c41906b5) (w 0x1b72497c8010a0a 0x22cc32149318f42 0xabc49886f69267 0x1b9634e86e4926b))) (q (q (w 0x1ca2395c78f0e55 0x1a7c3bc47298f42 0x1dd43d349378bc2 0x88c367c6710d9e) (w 0x24ee34f86d29273 0x208440f84b11051 0x24f63948738903f 0x5da49fc79d0f35)) (q (w 0xb4443c49418372 0x1e5c35a49439042 0x1452374c16f0dd2 0x1b5a34ec69d0e7e) (w 0x1a4635c826b0d22 0x1af236bc70506a5 0x233234bc16f0d2e 0x137a147c353051e)))) (q (q (q (w 0x186c32546bd877a 0x251627e8806919b 0x192c327861f1281 0x251e48c834c9283) (w 0x128a4a4c1e50011 0xef4004494b88c2 0x253e30d85fe929b 0x1cca4a8c7a10e31)) (q (w 0x19fc40847338f3a 0x19ec340887892a7 0x255e224880492ab 0x200a4acc49b1005) (w 0xef426c49239246 0x2204224886492b7 0xc6c18c87f892bb 0xd34454879e92bf))) (q (q (w 0x258619588a98ce2 0xb824b1c5510a81 0x251440142e18dd2 0x2596293880a8dd3) (w 0x149c4394967901e 0x25ae14c80cc92d3 0x1ea24b6c4590945 0x19f444847a98e82)) (q (w 0xafa4aac95510ea 0x1dca4b7c0df04ee 0x13bc43149718d36 0x10f2431c7ed10f6) (w 0x1d6a21ec35706b2 0x8e41a749738f42 0xc3405d828092eb 0x1e3c3bf49778612)))))) (q (q (q (q (q (w 0x26a377c6ef0eff 0x1d6a4bcc05100ae 0x1e843bd475b91b6 0x9460dd82508f43) (w 0x224bdc37f0055 0x25fe042897d8102 0x1b7a4c0c7a10ed9 0xc224c1c77d0f3a)) (q (w 0x261618981c904aa 0xe823bdc9150ef5 0x1e2c32249158386 0xa5414e830a930f) (w 0x262e0ff81769313 0xc444c6c20103d5 0x1e54343498f8616 0x5bc00086b31323))) (q (q (w 0x26560e681d51327 0x1df24cbc6091021 0x74c11249998f3a 0x1df43ce874a9337) (w 0x2676168888a8efb 0x24cbc9971025 0x1dba343c6890d0e 0x18242fa4689927e)) (q (w 0x1bb43ce86ca933f 0xb3c16887de8ddb 0x243648682fc9343 0x206641e81d31031) (w 0xd6a4d1c5931019 0x2d400444218842 0x1a7e34f86f2934b 0x17d2379c1830a85)))) (q (q (q (w 0xb441a749a79306 0x104c11e85e09353 0x19124d6c66f1357 0x236c38c49af8aa2) (w 0x236e34d86fc8e33 0x26c640384ff1001 0x198a4d9c8f10776 0x236c3b949b58c0e)) (q (w 0x199a46dc34f0ee7 0x26e630389b78626 0x26d24ddc2d11021 0x26fe2f889bd8b22) (w 0x13724e0c6070ccd 0x1dd43b049c38246 0x18ba378c6f10ec3 0x1dd633486630546))) (q (q (w 0x160a4e2c26105f5 0x1bc417e49c783a6 0x1e743ae49c98b06 0xbf437885808ebb) (w 0x272e240846a8de3 0x19a24e6c5270b09 0x1a7c17c49cf8b22 0x23a6474822093a3)) (q (w 0x1c14391c7950e45 0x1c4e3ca871293a7 0x14624eac60910a1 0x19bc45a49d7884a) (w 0x205c11c87be916b 0x276610a823b102f 0x26ba40bc7b3102d 0x164c32f49af8cde))))) (q (q (q (q (w 0x277622f84e293b7 0x1d324efc5930bbd 0xa4200474d8f1e 0x15e42ee478f8042) (w 0xd6a4f0c21f0a7e 0x146425383dd072e 0x279612a82c493c7 0x18c24f3c17105e5)) (q (w 0x27a6323864f0542 0x12824f5c4b70c85 0x26fc2bf49ed87f2 0x153c3038646937f) (w 0xb1c2a7864e93df 0x1b343a789e093e3 0x1a8434c869b0eda 0xabc36e86e10dc6))) (q (q (w 0x60c33782d50aa2 0x192c0e185728d33 0x8f434c469b8c8e 0x48407281688d33) (w 0x1b363b085828d43 0x882096c41f0259 0x24dc36946dd925a 0x6d40cf46d38aa2)) (q (w 0xb143a7c2bf0dc3 0x27861fe84a0926f 0xd4c00089910e09 0x172c2e3852e8e0b) (w 0x95c12f89929323 0x27d6151863293e7 0xd6a4fbc9910bfd 0xe741ad49f98862)))) (q (q (q (w 0x27f60e986f093f7 0xc424ffc2790589 0x8e440a4a0184f2 0x205640b85bf0f6e) (w 0x144a01dc03b06b5 0x104c28b4947928e 0x1dde3a087769407 0x128a502c1b502ed)) (q (w 0xed426f4a0788be 0x191c0e1864a9413 0x1a46348816e8387 0x282e07480eb0011) (w 0x283605d8303024d 0xafa507c2790c09 0x23043214a1184de 0x284e30488c18ce2))) (q (q (w 0x1e8a461c8c30a25 0x19c42678a158e66 0x13ec33b84e9142f 0x136402e83c49433) (w 0xcac1a54a1b89ba 0x17e43174a1d8cf2 0x24cc1a54a1f8536 0x59421d49338cfe)) (q (w 0xd641ab85190a3a 0x288e24f84869443 0xfa512c5930afd 0x145a513c01d0736) (w 0x1c82514c49b127a 0x105620a8353121e 0x1c8622584410e09 0xc22487c42b13f1))))))) (q (q (q (q (q (q (w 0x19124fcc29b0546 0x1cf62a884c10e7a 0x1cfa515c4e909a5 0x9e42ff473f8eee) (w 0x154c20885da8eef 0x1b96372872c945b 0x176a517c3130619 0x19c0304a318812)) (q (w 0x28d60f48a009467 0x67a51bc4070a2d 0x1ea43964a398366 0x1e8c33847a98ce2) (w 0x28f627c88c29477 0x64c51fc2e70585 0x290e27488c29483 0x19c43cd879d0f45))) (q (q (w 0xd4a3cec6590f37 0x1e6432d470d8e1a 0x1e7c45f85108f47 0x176c3a4853c8f3f) (w 0x1cb63a0872c917f 0xbfc522c69f0f55 0x1c0c3734a478ce2 0x19c415687ab0dcf)) (q (w 0x128401384a29493 0x29360ae88c29497 0x293e52583870941 0x67a528c4090bbd) (w 0x294e15e82bf004a 0x146252ac2910c2d 0x29661ad8a5787c6 0x19c252dc4810d35)))) (q (q (q (w 0x154429e48dd91ba 0x297e0dd82c294bb 0x17fa530c0b9057d 0xd4a531c61f04e2) (w 0x1a2432c47098e12 0x186c3314a658bb6 0x12961ae84a494cf 0x15ca534c3b509b1)) (q (w 0x1c2c1a941b98372 0x16860fd85a08e17 0xd4a3cfc79f0ce1 0x1d0439a49d393a6) (w 0x291652286708e6b 0x121a535c54f0a79 0x291417d44878192 0x19c450a84d0948b))) (q (q (w 0x29b61b3889c942b 0x1282537c0b70011 0x1b841624a7186fa 0x29d6167834e94e7) (w 0x29de15f80250579 0x25aa483c1b7120d 0x19ec3c640b38166 0x25ae070896c8f1b)) (q (w 0x28aa4b6c0e31481 0x19ec4644a2b89f6 0x280e3408a029193 0x251a514c4fd1451) (w 0x13ec52149478d0a 0x258633c89609483 0x23e239ec67d0e79 0x1a4c00048f98cfe))))) (q (q (q (q (w 0x1a5634a80008d27 0x2345c68b0001 0x1a3c000468d8d1a 0x1a3e359816e8003) (w 0x5ba359c6b502dd 0x1ae40b746b58d6e 0x5be35d816e8d6f 0x19c21a9c70706a5)) (q (w 0x1e9c33846b98f56 0x1ac63a086b08ce3 0x1d0a353c7030d4d 0x1e5438746bb8f2a) (w 0x1afe3ca86be8e07 0x1a2a361c7950d85 0x1e5c359468b8f2e 0xd4e3cb83528d67))) (q (q (w 0x1ad2346c7890d19 0x1e2438446b58f12 0x63b580008e0f 0x1c9235bc76b0d6d) (w 0x1cdc34947098e6e 0x1c2e39b870a8d27 0x1a5236dc6f50db5 0x120450f46958dea)) (q (w 0x1c3e33c89008deb 0x2902392c67b113d 0x179432347378cee 0x1d061a086408bcb) (w 0x24fc3c585dd0cb6 0x19c451d88bb12e2 0x1dae00d819e8e87 0x233a3c4c3190695)))) (q (q (q (w 0x156446747958722 0x16c0f547978aae 0x1405c89368f4f 0x227e4c6830a8f57) (w 0x240600380bd131d 0x177a4c6c8bb0ded 0x1dcc2ef4a1f91ba 0x1b6634986d89483)) (q (w 0x1812521c6e70559 0x16da53cc5ff0902 0x29ee3318667041e 0x11a253ec3290d2d) (w 0x1a543a34a7f817e 0x2a0e0b2851e9503 0x29041a64a85885a 0x2a1e344865a9483))) (q (q (w 0x1912544c98d069d 0x1802545c34f1166 0x73c4674a8d887e 0x2a460cd8008951f) (w 0x280250fc593143d 0x136244fc279113e 0x1c041a54a9387ba 0x2486490865c952b)) (q (w 0x196254bc98d0695 0x24fc26785f10aee 0x2a662408666899f 0x129a54dc3350ccd) (w 0x181c2f84a9d819e 0x1d5e3858756953f 0x2a8635987550abd 0x22551c0e30011)))))) (q (q (q (q (q (w 0x16744674aa580ba 0x23742ed459f8b3e 0x2aa62c985da954f 0x1362555c62514f5) (w 0x128a556c43f0746 0x181c3254aaf887e 0x1782559c2c71563 0x1eaa55ac34f0ee6)) (q (w 0xf8c3ba47ab817e 0x285e1d48a16956f 0x1e7a1b9c01106e5 0x1a5c3b4479f8812) (w 0x93c12681769573 0x2af60ae834a9577 0x15742f081ab0c81 0x2b062c98658957f))) (q (q (w 0x11b2561c43f0941 0x2b1625384a10172 0xdce1f9837307e1 0xda424d800d07ed) (w 0x18fc52a864486d3 0x2b1e07384a694ab 0xfc2311c6230bfd 0x1a52564c3d3079a)) (q (w 0xfd41f88047001a 0x126c05584529597 0x2b2c3934acd892e 0x125c24d80ab08a6) (w 0x2b2e1ef83c48e4f 0x1142567c33702ed 0x11462f985f1015e 0xfd41f880470761)))) (q (q (q (w 0x2b4e1f0809c95a3 0x168256ac4610011 0x15442ed85e107b2 0x2b5e1ae84a68b43) (w 0x2b661ec83cd0afd 0x2b0256dc6970eb1 0xf0426f4ac18c12 0xf042704add824a)) (q (w 0xccc0f544e1824a 0x4841854adf8622 0xe0e1c184a695c3 0xc4418682970501) (w 0x2b961bd835a95c7 0xc32573c6f7069d 0x3840044ae9823a 0x2bb606180c095d7))) (q (q (w 0x2bbe26f80bd08d5 0x125a578c31b1151 0x18ec32e4af386ce 0x240605f890095eb) (w 0x167c16e82430691 0x197c32e86130c22 0x2be62ce85da95ef 0x2bee1ab83971589)) (q (w 0x2bf61ab83791589 0x95457fc43f0be9 0x2c0e1e284de9603 0x286c2358007017a) (w 0x2c1e13c82bc960b 0xd2a584c33302ed 0x76a585c8c11372 0x1b5a0edc6b50d8a))))) (q (q (q (q (w 0x129a586cad10e26 0x1a744764b0f86f6 0x10fc1d189be8d3b 0xa0a4dfc4dd09be) (w 0x2c4616282c3052a 0xe0a589c2c7069d 0x15ac4f44b1581d6 0x2bbc26c4b1786ae)) (q (w 0x2c66177817695df 0xb0a58dc31b0695 0x13722a3c4a70a8e 0xc6c1a64b1d8236) (w 0x6d415b819c963f 0x676253854d004a 0xade31382e50c91 0x16ac590c3330cd1))) (q (q (w 0x189c19786669647 0x19a4182858e964b 0x2c9e1da8a090b52 0x2c9c594c5c30a61) (w 0xd5c1ce89e8964f 0x1a3c36181d89657 0x1e943bf85f0965b 0xb12598c527165f)) (q (w 0xba43274b3384ee 0x42259bc569166b 0x2cee1778b39806e 0x18c259ec3dd0a31) (w 0x5da59fc57302e6 0xe8c2c74b418ae2 0xcdc19c81769687 0x2d161368176866f)))) (q (q (q (w 0x2d1e16182bf032a 0x1ea4579c44915e5 0x2d2e0e181769693 0x199a5a6c4650c09) (w 0xf7c26c4b4f841e 0x2d4e13c830a96a3 0x26a554c4091551 0x16bc3324b5580da)) (q (w 0xd6c2d68a6696af 0x17f453f85fe96b3 0x2d6e13c8a5294ff 0x2d7629686bb0d1d) (w 0x1a6a5afc3b315dd 0xd6a5b0c3570c4a 0x1c4c1d74b638902 0x3644c943af8dae))) (q (q (w 0x235e24088d68e27 0x2d7a555caab06b5 0xa8c1854b5f86b2 0x2c661768b1896cb) (w 0x2d9e30782590be5 0x126424b801506e1 0xd6c2d4877486e3 0xd5c1ba8ac496d3)) (q (w 0x2db637a866a96d7 0x1972062c0c50181 0x90c34b4b6f8c12 0x5fc29f4b71847e) (w 0xaa4320417f8ab2 0x2dd614388fc96e7 0x48c5bbc1250011 0x1c2c3c2861496f3)))))))) (q (q (q (q (q (q (q (w 0x2df6149847b16f7 0x128a5bfc1251469 0x17f25c0c46301d2 0x2df432c4b838c3a) (w 0x106c2104b7d8cbe 0x108613e83108837 0x1e125c2c2550bed 0xe4c29e47858e16)) (q (w 0x75e0eb8584970f 0x1dd25c4c4651639 0x193a5c5c3590b5a 0x2e3e2b48b8d85de) (w 0x1a5a5c8c1f30d2d 0xd642db4b9385b2 0x19142ec834e972b 0x245c45886f70a2e))) (q (q (w 0x176647687a51176 0x280c39fc73f0bc1 0x112424c4b978826 0x2e6e22484969733) (w 0x2e7613386db0e19 0xbf25cfc6270c95 0x2fc2354ba18d3e 0x5e4292853e9747)) (q (w 0x184c308859e974b 0x2ea64a18640974f 0x7725d5c37f094d 0xc325d6c68f0d86) (w 0x11f41474baf83ca 0x4cc0d581f907ae 0x13e44a34133826a 0xb7c41441358656)))) (q (q (q (w 0x13a448d8b1e83f3 0xf5e3b989de851f 0x5da23ec0ad11f9 0x251e198891b865a) (w 0x2ec616c83250695 0x2ece11982350d1d 0x243618d890d163d 0x2ed618a82d70695)) (q (w 0x2ede119823502dd 0x2ee618682970621 0x199a5ddc1210619 0x1e1452a4bbd852e) (w 0x2956213851e8f0b 0x289a5dfc27d0615 0x289e04e80a1037a 0x2a2e11d85511515))) (q (q (w 0x231e32288c70a81 0x2f060a480b10299 0x2f0e13a861f0bfd 0x2f1618680bb0611) (w 0x5140a3820d00e1 0x2d402a800880e3 0x2f262e687fa978f 0x290a5e5c5bf1019)) (q (w 0x17244044a43819e 0x2f3e2e489b0979b 0x204a5e8c3130699 0x1e044ef85f1136a) (w 0x26c25e9c66f0ef2 0xbf25eac6e91756 0x2f4c334869f0626 0xd6c22a89e097a7))))) (q (q (q (q (w 0x108c37489b111e2 0x23c25ebc9b1083a 0xc844fe4bd989b2 0x199c3bf8a9e8643) (w 0x160440983130ebe 0x16440e983210de2 0x47c1f387ff0fc6 0x24ac21f810d024a)) (q (w 0x1fec405896700d2 0xdd42e685c506b6 0x172440480810802 0x203c22a8bd71362) (w 0x1ba44788bd908be 0xdfc042840080d3 0x23c42308bd88643 0x1a400446f18dd2))) (q (q (w 0x26c437483210de2 0x16fc4d8406997ae 0x1bc6302880e8643 0x12824feca0b0dd1) (w 0x282e37489b106ea 0x2f6e3ae8999137d 0x1ff25eec54f0741 0x5e40c1897b13fa)) (q (w 0x2f6c3a58bdd0a7e 0x173440487fb12ce 0x203c04280310b92 0x118426b845f0012) (w 0x2f5c37483751416 0x202c4d888f1077a 0x1ba23a5c0691366 0x2d4251497b8942)))) (q (q (q (w 0x25ec1bf8a0b8012 0x1d2c1ad845509ba 0x1a41de83b30dd2 0x1f8a3a5c9b111e2) (w 0xffc4d84bdf8656 0x11842504be180d2 0x1d7c3a6853e97c7 0x1ff45ee8a250306)) (q (w 0x27f400c896706b6 0x1284253889b08aa 0x2f8c00485cd0ff6 0xecc1d18bd70dd2) (w 0x202c4d888f1077a 0xc8440680691366 0x20245f0874b1026 0xffc5ec4069979e))) (q (q (w 0x1a6a1ffc9b112f6 0x176a3a5c9e9167e 0x15442f8875f9302 0x226e3378811132e) (w 0x21e04380890011 0x1932044c77d0be1 0xd543a5477d8c0e 0x1ba422a845f0a6a)) (q (w 0x73434b497b91e2 0x1c442e687fb02fa 0x17c400b860f06de 0x25cc3d0853f0b02) (w 0x22fc2ed876d1142 0x26c41f489450cde 0x201c03487b10826 0x153c4f447118b26)))))) (q (q (q (q (q (w 0x25ec1ad83890e22 0x1ec4209889b08aa 0x204c2c9880700d2 0x259c190880d1016) (w 0x1ba4478845f101e 0x26c42e283ff087e 0x1c462e289b08643 0x1c5244dc29b0501)) (q (w 0xeb414586b58d6a 0x17dc0be85950b2e 0x87c2c085850be2 0x1db449d89730f42) (w 0x2f4c2c885df0ef2 0x43409287ff03a6 0xfa4337804109be 0x117c407843f098a))) (q (q (w 0xaba38ac23d0826 0x181c16385f11306 0x14fa45fc6470c9e 0x22fc2a789ad0e92) (w 0x1ff40c186991022 0x39407580cf0f92 0x1fec38a800917aa 0x26c42df85cd101a)) (q (w 0x202c03487b1100e 0x259c4078461087e 0x1c4437488f108be 0x17344d846998642) (w 0x16445e886688e2b 0x19bc209823d0bbe 0x2f6c37c876f1796 0x1f240ad87150ff6)))) (q (q (q (w 0xd6c004837511de 0x1a641d983bd09ae 0x117c22a880f12ce 0x201c4d886e908c2) (w 0x202c47880690f62 0x2f341ff83210e22 0x85c2c040699362 0x23443b085dd0a7e)) (q (w 0x23a2190c66f12e2 0x21ea1bac9df03a6 0xa5c19f43ff944a 0xc42374c2070d33) (w 0x24d41a747118572 0x17f414d827e8e2b 0x166c32d47498c0a 0x23c622f860491d3))) (q (q (w 0x117c2fe829b0c09 0x25160f98992926b 0x117c49a827f0c09 0x25ee0f28ae2926b) (w 0xf5e12283d7163d 0xbe238ac2cf0e29 0xafa376c2210dda 0x67c0b981b50506)) (q (w 0x1e3443c49819622 0x6140be89929307 0x26c629385f0935b 0x1772377c6ef0be9) (w 0x192c2a78607150e 0x1b0c34749b38c9e 0x2a1e4cc85f493fb 0xaaa59fc93b043d))))) (q (q (q (q (w 0x8ec53a4bcb84c2 0x1b26364821e94eb 0x17d25e6c399094d 0x247c3bf82ad1566) (w 0x26040108b109567 0x2f463048640979f 0xc2a5e9c239163d 0x60c4384adf95be)) (q (w 0x2f5e54c84dc97ab 0xbe25ecc179043d 0x19a25edc257063a 0x14740344bdd8b62) (w 0x27960bc89e497c3 0x219a5f1ca6b0c8d 0x149c4354be58a4e 0xd3c45989ae97cf))) (q (q (w 0x22ce33782df096e 0x18e03180651325 0x1dda032c5270be5 0xccc33249af8c36) (w 0x242c14a81770b56 0x17f405f864b0386 0x1ec25f4c61b0bfe 0xfd25f5c80100ee)) (q (w 0x10342f04bed86ce 0x2f565ea882097df 0x2fc640284e91025 0x176a5f9c4f90a25) (w 0x8ec2ee4bf58cea 0x204c50e87e297ef 0x2fee0ab87e297f3 0x1ae2518c6811461)))) (q (q (q (w 0x2ff618d89d193a2 0x7645ffc6930d8d 0x8bc2e581a09803 0x30160ef81769807) (w 0xb12603c5ff101d 0x240a604c19701c6 0xaa605c5ff14f2 0xccc4bb43818702)) (q (w 0x16dc2e081ea981b 0x303e1ac8669040a 0x1bd45a7cb4f0cc5 0x6ec0da822e9823) (w 0x18b6334862c9827 0x305620584131095 0x1fe627484eb0ff1 0x305e3fb84c10f8d))) (q (q (w 0x306643684c10fa5 0x1cf2016c02d00c5 0xfc2031c15b0826 0x118c251473d8752) (w 0x30760cb82c49837 0x1fe43f584f910dd 0x1fe64ea884c8fd7 0x182430687971109)) (q (w 0x307e304888893ab 0x30862dd85bd0a5d 0x208a611c61b0cc9 0xcbc1844c258a4e) (w 0x2a363038a8c984f 0x1482431c7eb10c5 0x292c0764c298806 0x1fc0044c2b8946))))))) (q (q (q (q (q (q (w 0x170c4054c2d8106 0x30c6041822e985f 0x203a619c2490322 0x10cc1ad4c3594ce) (w 0x8140bb442d885a 0xd5c0dc864e986f 0x1e5261cc64b0c62 0x7dc0d5828d07a6)) (q (w 0x177432d86590bb6 0x47c26f47958cea 0x145261ec3c11877 0x15442ee4c3f8812) (w 0x40a621c23b1883 0xcd45dd4c458072 0x311e381868e9777 0x202a624c5af0cd1))) (q (q (w 0x17043fd4c4b8b76 0x313e02e8126989b 0x286a628c90f0a31 0x8e43d84c538b7e) (w 0x10fc250880298ab 0x150c2f8835d06ce 0x23444cc89670306 0x28ec3fd88011012)) (q (w 0x17042df85bd0ce2 0x1a44038685101e 0x189417487fd18a2 0x70c32786070c36) (w 0x199a62bc56d0b76 0x189c3258627053a 0x315c62dc17718b3 0x31762fe880e98af)))) (q (q (q (w 0x202262fc3a91009 0xea42694c6192ce 0x319621a835a98c7 0x2002633c79b0cb9) (w 0x48426e4c698b8a 0x226044853c98d7 0xe1a636c5c70ff5 0x31be2368ac5000a)) (q (w 0x2a9e33a8593154d 0x74c2c04c719016 0x31d63d4849698e7 0x88a63bc3c10011) (w 0x1740974c798da2 0x31f6327881098f7 0x31fe2df85c90ae5 0x57434282cf1511))) (q (q (w 0x149c46986709903 0x12c425b87d491a7 0x1f7c25988789907 0x13043e84c839906) (w 0x2fc1414c8590aa 0x10ea643c29b0bf2 0x1464644c35706b2 0x321442f4c8b93d2)) (q (w 0x1db42ed4c859906 0x323e0748008991b 0x20023bdc77b0cb5 0xe645274c918b9a) (w 0x12cc3ec4c938942 0x12cc43b4c9590e6 0x2dc1414c978fba 0x5da64cc2c3057a))))) (q (q (q (q (w 0x128c4014c9b831e 0x200a64fc4b1193b 0x10dc5f54ca181ce 0xe643274ca3884a) (w 0x193c64243998942 0x329e26e8862994b 0x201a01ec39b0079 0x1ca654c7b102be)) (q (w 0x31c0854cab80a6 0x32be3108662995b 0x277a58fc679163d 0x19cc5b749df8cea) (w 0x276e33a89da96df 0x30725ccc5011731 0x140c5794c1d81d6 0x2ec63398bb095e7))) (q (q (w 0x310a61fc681187d 0x1a1455e4c438cf6 0x2aa63408aa8957b 0xf5a5a4c5031691) (w 0x55c09a43d78d06 0x235633d88d4826b 0x2992509c6731425 0x14141b44a658cea)) (q (w 0x1e7e340879e86d3 0xa3a55fc67b157d 0x182c4ea428f89f6 0x29363428a4c93ab) (w 0x26ca3a1c6730e85 0x1407949b38cea 0x1a0451640f181e2 0x14062808b9a81e7)))) (q (q (q (w 0x2b02516c4ff187d 0x19e44864ac18cf6 0x2e6e33c8bd2921b 0x29d24bdc00712f5) (w 0x13fc3cf4a758d06 0x285e2818a168f3f 0x2bc2147c685051d 0x19e45fe4af18cf2)) (q (w 0x2a2e3418a8a97a7 0x16821bac67506e9 0x8142db45a18cf6 0x102c03b83f497fb) (w 0x17fa27ec4fd06ce 0x2c4261fca790c66 0x140934cb1832e 0x7f446741278006))) (q (q (w 0x32d6293853e9967 0x150265bc595119d 0x140cf4cb986ce 0xd9c4424cbb8506) (w 0xe1c2534cbd90a2 0x330600f82c2997f 0x330e39d893f13b5 0x2262662c5c71015)) (q (w 0x622663c8850aa2 0x2b6c2b041898d82 0x1b062a485fe8ac3 0x33263dc840d1089) (w 0x2252665c26f0579 0x222a44ac8810aa2 0x199a666c87d0aa2 0x18244304ccf8676)))))) (q (q (q (q (q (w 0xea42c24cd190ba 0x3356303860299a7 0x201266bcc3f101d 0x12042514cd98242) (w 0x33760c782ba99b7 0xc2a66fc0b50615 0x39c15f47a78f4e 0x338e65087c899c3)) (q (w 0x2002605c2791815 0x6542974ce58b7e 0x339e13c8b07187e 0x18b62d7862d16ad) (w 0x2d5e5ad81b3160d 0x223a674c4810c61 0x2022675c8930c12 0x18244144ced8a4e))) (q (q (w 0xc3402e812899df 0x15443204cf1978a 0x33d605e860499e7 0x292a357c0010d5d) (w 0x330c5164cf788be 0x33e609084de9987 0x33ee051803702ed 0x36a67ec601101d)) (q (w 0xc32345c68b0d52 0x277a354cb450662 0xc42344c9db0d12 0x2ca42c746a98d52) (w 0x33fe13c83089653 0x2d41884d01901e 0x341601382c29a07 0x9e45838025057d)))) (q (q (q (w 0x64c5a282be9a0f 0x2dc43864d09804a 0x343604180089a17 0x17fa5e3c01f178d) (w 0x1bd43334d0f8542 0x344e28c88069a23 0x1f8a68ac5c91001 0x30746474d17924e)) (q (w 0x19a45ca862e991f 0x34661508b958cce 0x17ca68dc6250c95 0x846604c6198c2) (w 0x34761ce864e9983 0x18c268fc3770801 0x2c22690c27904da 0x1fc3d84b09865e))) (q (q (w 0x39c3e44d23845e 0x2e5410586689a4b 0x62635981889a4f 0xc2a694c4e31009) (w 0x138a695c00904ee 0x3a415f4d2d8746 0x34c61368b949a5f 0x1e6c5b74d3384f2)) (q (w 0x2a3432e46738ce6 0x154429f479b89a2 0x1ea45cc4a8d92ce 0xd9c40047a9900a) (w 0x1c9e1b3872696df 0xab269ac4b11185 0x1dec2f94d3784c2 0x34e6197830a8ef7))))) (q (q (q (q (w 0xfda5b2cb650eed 0x277269dc8ed0e3a 0xbfa4eec05b00be 0x1364086843f0dde) (w 0x77c5e242ff89be 0x192630d86488ddf 0x158a4e4c1d31391 0x19f434e47578eae)) (q (w 0x34fe33e88c49a7b 0x20026a0c10f0fc5 0x1b441f94d438a06 0x2cfc35c46d18442) (w 0x20a40c18882967f 0x351622f84dc9053 0x25126a3c6750ce1 0x2516111821f008a))) (q (q (w 0x236e11d88db1885 0xd326a4c1e319fd 0x97c1584d4b8476 0xbb417280ec9a9b) (w 0x1e1a076c0070006 0xa2c13486150db6 0x1b6e0dd825284d3 0x94a6a7c59318e5)) (q (w 0x6f6050809d037a 0x7aa544c2d11511 0x279a6a8c9910b1a 0x82c05049e782ea) (w 0x13c438542118422 0x2af616f8abc9aa7 0x29f26aac50b0cb9 0x103c57c4a7d864a)))) (q (q (q (w 0x355e5b8878695f3 0x5da6acc04503b9 0x1c32124c2470492 0x18526adc4f509e2) (w 0x88a6aec2911aae 0x28da6acc21f1ab2 0x13d46a94a37897a 0x357e07182c29aa7)) (q (w 0x17a464c4d618336 0x35962ad870c9ac7 0x6322b0c1b10ac1 0x63610f8221001e) (w 0x62a6b3c2730615 0x464004418b8026 0x35ae03381429ad3 0x6326b6c1190615))) (q (q (w 0x5da0c6c68f0d7e 0x167a6b7c2e305ce 0x1d842c04d7185ba 0x35d635e80089ae7) (w 0x22ec3cc8af51185 0xd2c51b86971ab6 0x1bdc45d87391762 0x2e8435c4af59176)) (q (w 0x35de1228bee9743 0x35e63028a7908d1 0x1e6e49f87330f35 0x14826bdc179045d) (w 0x103c6854d7d885a 0x360625c870c9aff 0x18626c1c12d0a31 0x1afc347461988ee))))))))) (q (q (q (q (q (q (q (q (w 0x2bfe3038afe8d7f 0x199a6c2c6251af9 0x19ec6794d878c36 0x150c1c785629b13) (w 0x5ec1554d8b8a7e 0x14b429f4d8d85a6 0x3646274865c9b1f 0x14a24e8c1d313a1)) (q (w 0x17da6c9c68f0d76 0x14a430cc5f30c32 0x1a3c34b86bb0f0e 0x36560e5821e8a53) (w 0x199a13fc0bf04fd 0x10dc5414d978c42 0x170c299854c9507 0x366e6a98bb69b33))) (q (q (w 0x130e1a987310985 0x23f44d68235043d 0x23f62178c648e63 0x2dd2632c1d305f1) (w 0x2dd617e82f9015a 0xec41b0840707e1 0x2821d8c7170e1a 0xa6c61c4d9d80da)) (q (w 0x149c2fb4d9f8c96 0x368e06f80089b43 0x185a311c2710c45 0x3696320864508f6) (w 0x168a55ccab90b45 0xe8c2004da7879e 0x1a34351807c9b53 0xbac2b3864e80fb)))) (q (q (q (w 0x28ec3ae85848d47 0x1d646c54dab8a4e 0xa7415e4dad8d2e 0x8ec5784daf852e) (w 0x27be4f7865a9b63 0x31025a6c27b1699 0x1d0633f85510e82 0x360a4e3c3a9138d)) (q (w 0x2d846c14db38c4a 0x36de0b3851c9b6b 0x36e6312858715dd 0x238a6d9cdb30ccd) (w 0x8e44d448e38816 0x36ee39b88049353 0xcfa574c1e515d1 0x36f618583110402))) (q (q (w 0x36fe18680510295 0x41a6e0c3670de5 0x15c43274dc3806e 0x12bc2038a289b8b) (w 0x10243df435f86be 0x21d23dbcc150f6e 0x13a46334a298cea 0x26840fc87ca982b)) (q (w 0x35606a87c883f3 0x29fa3e5c23b1151 0x13ac46149a18c36 0x2032633c8050fc6) (w 0x186c5a54dc78476 0x237646e85e09697 0x16b61ad85ad0cd1 0x1ef249cc1831271))))) (q (q (q (q (w 0x17d23dfc7bf0b4a 0x38c6d14dc99382 0x60c1b388d29b97 0x1e9e3d383089b9b) (w 0x2a5a6e7c3331891 0x162c5654dd185a2 0x2d041ad458b80be 0x294611d8a509597)) (q (w 0x3325a0cd090011 0x28b26e9c0b1090a 0x2ca39fc4090e7e 0xcac4494dd5890a) (w 0x24644754dd78fe6 0x1c2c5db4dd9945a 0x13dc279870c9bb7 0x1ff46e8881089e7))) (q (q (w 0x3746163864e89ef 0x2fb26eec61b101d 0x203a63cc18318f2 0xce46244ddf919a) (w 0x378e1c58acc9bc3 0x379642585bb1091 0x2e4e2798b930695 0x1efa6f3c2c70585)) (q (w 0x193a3dfc591138e 0x9346ce45658aca 0x1ccc1e584d29b3b 0x37a62738a3b0d3a) (w 0xe026f5c1e10619 0xbc07180850336 0x37b6036809c8703 0x4a26f7c06d0291)))) (q (q (q (w 0x375a6f8c003000a 0x34e26ebc34b11d6 0x356a6f9c177168a 0x140974df594fa) (w 0x1bc0a24df78006 0x37be19c8dee9bf3 0x37ee1ad856b0c9d 0x37f61f38bc118f5)) (q (w 0x4026ffc0c90289 0x6dc1614e01818e 0x206640c888a9c07 0x308a59cc2e71671) (w 0x3382702c5ab0672 0x412703c2e304e2 0xe4c5bd4e09818e 0x19fc11d8a8896f7))) (q (q (w 0x35b613b8d6c9c17 0x1f2a706c0670139 0x169c10947cb8d06 0x192a2d3c06d03c6) (w 0x37f40a44e0f9a42 0x38461308a449bfb 0x384e06c80d700f9 0x45634686ad0229)) (q (w 0x1eba346c5dd1019 0x203a356c15702be 0x2a4429747af84f2 0xaac0c188089523) (w 0xbb430f864a9c2b 0x32e60c18cb88c3f 0x191270bc9cf0b05 0x386634282d10962)))))) (q (q (q (q (q (w 0x212a70dca6b0c9d 0x213a70ec8490b26 0x23f240ec81d05a2 0x3240824e1f9bfe) (w 0x12bc20388c49c43 0x98422485f69c47 0x389e03d89929c4b 0x219a3b5c1b70ed5)) (q (w 0x512714c88d09d2 0x203a715c33d041a 0x19c0044e2d94f2 0x2fc4854e2f8136) (w 0x422485c5fd0bfe 0x1d42004e039c06 0x38ce22187049c63 0x126c24b80ab0d15))) (q (q (w 0x38d60c18cb48d17 0x38de0c18bcb0ffd 0x1ed271cc4b11181 0x222a27ec83509fa) (w 0x38ee43e888719e6 0xf9a47ac8f51015 0x224a04bc099012e 0x221a71ec6810cee)) (q (w 0x203271fc83903a6 0x39063ff881306ea 0x1f22721c4091019 0x13044274e4582ba) (w 0x102469f4e478f9e 0x39264088801101a 0x20f2725c4091189 0xb945cf4e4d8982)))) (q (q (q (w 0x1f842608898973f 0x394643188c29c9f 0x39343e64e538a0e 0x395627c87f69c9b) (w 0x395e3f384f910a1 0x396644984f90fe5 0x218268fc3c71a3d 0x226272dc7e10966)) (q (w 0x56c3e44e559caa 0x36bc64c415b8f62 0x217c668865c9cbb 0x268c4054e5f90c2) (w 0x283c2c6889e9347 0x1c3d580b50842 0x11fc3c2458d81de 0x398e00f89fe9cc3))) (q (q (w 0x31ac1858bd71745 0x235c4814ba38242 0x18ce46b863297af 0x52a2a5c54b0951) (w 0x284c44748d780d6 0x102472b4e659126 0x223272bc5130a2e 0x2602733c83f03a6)) (q (w 0x39a63d58b110052 0x129a732ce651121 0x22ec4c3437d86fa 0x286a735c551130f) (w 0x19a431785b10902 0xa6c1414e6d8cce 0x336e66d862e9cdf 0x1e7c45d86531919))))) (q (q (q (q (w 0x3236204855111aa 0x3982738c45f101d 0x23543c5840f0822 0x154445d8d3f1186) (w 0x284606f8a109cc3 0x26aa739cc391931 0xa40cf49ab8aa2 0x23762a888dc9ceb)) (q (w 0x32ee5298cbb1931 0x39de3da89d10f79 0x223c4438ceb00c9 0x307e2c98c1e9cf3) (w 0x151e07385470c9d 0x2e5a73dc9ad167d 0x149c4df4e7d847a 0x395c72c88c2937f))) (q (q (w 0x1e7272bc8bb0e72 0x13e45604e598b26 0x1f6c259885a9cff 0x3a0e4ed88689d03) (w 0x20b264acc9510b1 0x20ba27ec82f09fa 0x1fa2742c7cd0966 0x224a3e3c7c70966)) (q (w 0x224c66387c51cfa 0x16cc1f182109cfb 0x182446a42118b6a 0x2841cf803e9d0f) (w 0xa946e9403f8136 0xe7e2828bec854b 0x35da39ec5030e79 0x2dc66f4bed8d06)))) (q (q (q (w 0x2d961368b6499bf 0x2be2475c68311d5 0x13fc51b4af98cea 0x310633d8c40946f) (w 0x26aa2d3c24d0b4d 0x5d431649ab8cf6 0x151e17585468c5b 0x2e5a46dc68311b5)) (q (w 0x19dc60a4b978d02 0x35de3428dd8982b 0x2e8a6e6c5051b99 0x5cc6734ba3866a) (w 0x34ee2818d3a99cf 0x2bda6e9c6771185 0x19f451b4af78d06 0x364633b8d90946f))) (q (q (w 0x318a2d3c3310b4d 0x188453d45038a06 0x1cfe340873e98c7 0x26a2528c68314a1) (w 0x19fc54449a98cfe 0x287e33a8a1e9513 0xec227dc4fb1829 0x141439343b189fe)) (q (w 0x224473c887e89ff 0x11ac1ac8b028a0b 0x15445cb472789ba 0x20d441e87b5047a) (w 0x182c4674b039072 0x20b44a888e2972f 0x7aa27ec7b509fa 0x164c43948e383fe))))))) (q (q (q (q (q (q (w 0x1ccc4cc84ce982b 0x14de29b863e899f 0x166c221825b0f2d 0x31cc59785f30b32) (w 0x19c43b086090a4e 0x1f22221c7a50efe 0x2dbc4044599896e 0x261c5098cc696df)) (q (w 0x1fbc08788649bb3 0x3a262e587fa9cf3 0x20ca745c2770011 0x2252417c82f0962) (w 0x203a6ecc9871bb2 0x2354746c8130c12 0x1ab44034e8f9012 0x37666ec8e648d5b))) (q (q (w 0x20fc4198a3d0fc9 0x21ec25888609ccb 0x398673088849d23 0x24c32080f90c7d) (w 0x1de43b886a71162 0x3a4e2a8840d17de 0x3a5630485270ef5 0x5e44068a8d1011)) (q (w 0x2a761ae8a9c951b 0x1fb274bc17d119d 0x14e459f47ed982e 0x305e22b8a4e8a73) (w 0x390274cc45f09b1 0x27643d88801081a 0x39064068beb1016 0x203440888d51011)))) (q (q (q (w 0x3a761fe85189d37 0x1f243d88e931001 0x276440688111012 0x5443d84e9397d6) (w 0xb0a0a8c7c90fc6 0x12c443a4a8d951a 0x204274fc89110b6 0x173441645998b32)) (q (w 0x3a8e3068b969d43 0x258a752c60d0f2d 0x150a753c35d02f2 0x10fc1ae85f713ca) (w 0x34ba4f2c4a3094e 0x2792754c00904ee 0x15445e84eab8a4e 0x393c455878b0fba))) (q (q (w 0x376445d84c1114a 0x252e074894a97a3 0x2a2a1cfc409073d 0x6dc0cf4ead85be) (w 0x28c09f809e836f 0x3abe11d821e827f 0x3ac63ed8db10fc1 0x1f843eb8e870fb9)) (q (w 0x37666ec82df0fb6 0x1f5c3ee86090f19 0xb7c3c587db0fc2 0x3214743cbd11176) (w 0x8ac4fc4eb38a0e 0x27dc6058c3f160e 0x30fa115c2791322 0x9e451a852f16ca))))) (q (q (q (q (w 0x9e43a789fe96cb 0x3acc115858d0e9f 0x27645788b028b1b 0x20c2581c7fb1cfa) (w 0x39f673087371b62 0x395c2018a270801 0x39f408f816b1a7e 0x17a42838c851606)) (q (w 0x17402780550ff6 0x13c43098796944f 0x261c1198d3f07a6 0xb7c5788a4d1182) (w 0x224c43f88390fb6 0xef47244b038ff6 0x39f42838c8509be 0x17a42c687fb1606))) (q (q (w 0x289c7598507190a 0x3214759858d1606 0x119426e4a278a0e 0xb040b9819e9caf) (w 0x2d47248bd70c66 0x1804302852f1cae 0x289c004827b08ca 0x17a43fd8b031cfa)) (q (w 0x141c6428eb30b1a 0x289e18d8abc8c67 0x173441688510f9e 0x22ec37b87cf9c96) (w 0x141c64286330b1a 0x20e451387da8c67 0x1bdc3198a279126 0x1636722858d1176)))) (q (q (q (w 0x24da319c5071d0d 0x35c25ebc27701d2 0x1f2c5e88743051a 0x22ac45387dd0c12) (w 0x130425c84bd1c9e 0x35c628387fb0c66 0x22ac3ec85930f29 0x18ec26084b91c9e)) (q (w 0x18cc3b687990c7a 0x18ce28388bb17a2 0x18cc2e38e451ae1 0x4946dd88128f2b) (w 0x2e04456800916ca 0x1e562c687951c8a 0x18ec758831b1aa9 0x13047268e4f0f32))) (q (q (w 0x37643fd88bb17a2 0x18ce31985c70a0e 0x1374552caa509b1 0x39f45e8c45f1702) (w 0x163431985e91606 0x163672287950ff6 0x22ec37b87cf144d 0x16363ca858d1c8a)) (q (w 0x142c5788bb116e1 0x1e6457c8af70e1a 0xc6c45d89710dee 0x393c45588a71a8e) (w 0x163425c84bd1c9a 0x2cca2c6c5070f2a 0x233a319c96f0dc2 0x37c31946e18b2e)))))) (q (q (q (q (q (w 0x1e56747880c8c67 0x354c53e8bb71151 0x24da3e7c8c31ab6 0x229e07384a31602) (w 0x18f416e8cb30bb9 0x23e4475828d081e 0x12e411d88ab8f96 0x1db437b87fb097a)) (q (w 0x29f43864a279176 0x331c2ae859d0ce6 0x8ec2f085df112a 0x12e4513850b0a1e) (w 0x22ec3b687fb097a 0x223c4538e9e944f 0x28ec4cc8a2719d6 0x229e3ca858d0a0e))) (q (q (w 0x2be44408d0b1881 0x12e431b8609183e 0x164c3a14a27897a 0x215c42c85510e87) (w 0x22543a188889603 0x2dc46ad8ac08e87 0x3384163834f1c76 0x10fc3a185f504aa)) (q (w 0x289c58080e70946 0x1bdc25e84b11762 0x22ec3cc878b0eda 0x3aaa3a1ca3b1332) (w 0x3a44446889581ce 0x171c3a18885112e 0x1d3451d89990a0e 0x184c51347438f4a)))) (q (q (q (w 0x38ec146859e944f 0x396432c8abf0cba 0x1db425e84b9144e 0x204c45d87990f16) (w 0x1d0c2e3850f0a16 0x221c21f8b308e87 0x3a7c2e380e70946 0x1d0c43f8ceb111e)) (q (w 0x16342838795114e 0x1f8c08e8b648e87 0x39423cac1570012 0x2d94283811d024a) (w 0x1e5465084b10012 0x1d0c115874f0c66 0x1bdc45548a78b1a 0x12f425c88bb0eda))) (q (q (w 0x39c4ac48ab8476 0xc6c41d4959819e 0x289e31d86090696 0x2afe16280bf1621) (w 0x31042f08411174d 0x22ec3b6855111aa 0x2c0673582dd1026 0x2c0e3fd823b1012)) (q (w 0x2cc641a8c8d1d41 0x90c11f8bb1119d 0x1bdc27a84f10822 0x22ec4618d3f15e2) (w 0xd1c5804b319662 0x3982580c8091cd6 0x17a45818b011662 0x2c0640688a70e86))))) (q (q (q (q (w 0x143c581c8dd1011 0x1fec4558b318476 0x2dc458948ab9602 0x2be40bc870d0586) (w 0x2c4e5d8855112c6 0x21f418d84e913b5 0x31c2599c83510ca 0x2ccc2a88b130a1e)) (q (w 0x1bdc3b687990e9a 0x12f425c88bb0f4a 0x200c07384a706ba 0x102439e4b138962) (w 0x23b438e85cd10a2 0x171c589888d10de 0x117c253835d1156 0x12c440180e70946))) (q (q (w 0x163445387431602 0x7ec1e78e969157 0x184c32f85410e1e 0x1e643a686370c76) (w 0x22ec3d284fb0dee 0x12f425c87fb1432 0x13a441c831b10fe 0x197c2bb853c9627)) (q (w 0x13ec3cc874d0c6e 0x221c50c88bb0f4a 0xc6c2748b130b8e 0x224c43f883910d2) (w 0x10fc22f835d1156 0x200c07384a3094e 0x229c3a18b010962 0x137c6bc458d8b1a)))) (q (q (q (w 0x28d4188852f00be 0xc341998df28c6f 0x2ba46b680088e87 0x304c58348a7866a) (w 0xccc02a8177031e 0x79467f8311065e 0x9e431b48ab84f2 0x2c061738dc28c6f)) (q (w 0x1d0e3a181e11be5 0x1f2231bc0070c6d 0x2c4e4048a8b05be 0x2cce62185910cd5) (w 0x39144568b130ff5 0x203c3d48802915b 0x2c4e18987ca8f53 0xc2c0f481e11a61))) (q (q (w 0x26f46214c13861a 0x1bf445889710f1a 0x26f6189834d0df6 0x23543b686071665) (w 0x26f43fd8b339176 0x26f63fd823b1012 0x1632599c3131665 0x2c4c60949bd937a)) (q (w 0x1fec2c68ca10e9e 0x2c4e4de84b1115a 0xb9c7018b0102d9 0xaec45b8bd882db) (w 0x5dc1a682e70dee 0x34e418983330392 0x2413b8d2b0622 0x8ec2c68b131b46)))))))) (q (q (q (q (q (q (q (w 0x236a580c8ad0ff6 0x5b42c8819f1bce 0x11b437a84830cd6 0x200c49b84a30606) (w 0x494650874f1012 0x1fec2838007023a 0x245eb880282db 0x26f42588b0102da)) (q (w 0x34ca0b6c8ad0b1a 0xc2c69581e903c2 0x16343f18335061a 0x1f8a456c16d02ae) (w 0x345c45649bd823a 0x5b6406816d02ae 0x1f2a364c6c90699 0xb6465948ad9666))) (q (q (w 0x310c2078b0185ba 0x1bdc3b688f911d6 0x12f411d88bb0f96 0x6f2456c8ad0972) (w 0x22b44044b139bde 0xd6a456c58d0ff6 0x2c4c211841d1bfe 0x2c0a589c0670102)) (q (w 0x1f8c58988010812 0x8ec0ab8e451952 0x22b40a787fb0a0e 0x2b3c0a34b038b1a) (w 0x402567c0371bde 0x2b3a589c0c302c2 0x1f8c06f8b130186 0xb1c0048e451952)))) (q (q (q (w 0x15440a78507130e 0x55c40488dd0a1e 0x1634581823b115a 0x15dc2d04b038ff6) (w 0x135426885090bb6 0x2cce25e84b90aa2 0x2840de82070cd5 0x237462084030b22)) (q (w 0x27a0dec8bb0eda 0x24da5ecca39036e 0x6f2609c0bb016a 0x32a44048e9b0c0e) (w 0x53c3fd823b0a0e 0x154027858d115a 0x2cc43fd41bd9606 0x6f645681bd1663))) (q (q (w 0x134c2688477075d 0x1f8c08d8804875f 0x7440e983af0012 0x103c20887351742) (w 0x23b41a1850d0812 0x1ffc74d8e6b11ba 0x43459881bd1012 0x22b40ab87fb0476)) (q (w 0x200a0b6c16d1606 0x5b440641bd8932 0xebe15c8d2282db 0x214c3f484eb1459) (w 0x326c16144d39082 0x1bdc1d7834b058e 0x22a445d8231048a 0xc4c197833303ca))))) (q (q (q (q (w 0xebe0f2830d0622 0x1a5c45481fd1881 0xb6423f870d16e2 0x1db473588d505ba) (w 0x104440488ad9176 0x2c0e69f88c3081e 0xd3c1498d571b49 0x17a416386410696)) (q (w 0x258c0bc8b110586 0xd744048b318aa2 0x13044018d25094e 0x1bdc0038b030962) (w 0x1e943a688bb0f16 0x5b42c683af0ca2 0x1e2c3a68b30875f 0x2c0e45d87a50dee))) (q (q (w 0x230c20784111159 0x173426948ad9a7e 0x27fc5f3886689a7 0x29740bc8b330b8e) (w 0x129c21f835d12c6 0x130467184d30946 0x1cd43a688ad0962 0x23b43d287390eda)) (q (w 0x173442344d39176 0x21942758d3d0812 0x47409284d30fde 0x2c0a269c10d0ca2) (w 0x200c67184a706ba 0x202445684b10982 0x5b42c6865109a6 0x18021d7c3af000e)))) (q (q (q (w 0xb1c66e44d388ae 0xc4c199834b02ee 0x9dc6958da31a72 0x3aa2300c0090fa2) (w 0x34ac189834b058e 0x22b425884c10c02 0x2e4a300c8bb0dee 0x230c37b823f0822)) (q (w 0x2c0e45d88a91a7e 0x229442b82e719c1 0x1fbc0d18b030962 0xc4c19a833302ee) (w 0x2413b8d2b1a72 0x2afa300c5070c02 0x2e0464f84a71d4e 0x12c4401800901d2))) (q (q (w 0x20243d2874d115a 0x5b42c686011607 0x327c4564601875e 0x128c69a8856915b) (w 0x22b443287ef09d6 0x2f405a81230232 0x2c0c30083af0012 0x229c5fd43af875e)) (q (w 0x53c6b58bfa8c03 0x229e14182970532 0x13723d4c4b10f51 0x12643d488ad887e) (w 0x32a445382bf019e 0x2c0e40184b10a0e 0x14942888ad90b41 0x11dc3c285fd081e)))))) (q (q (q (q (q (w 0x256424c8363087e 0x181c2588551019e 0x388453f49598bd2 0x188c6f7817694ff) (w 0x5e40c7853f0a4a 0x194458189590586 0x53c5fd8ca91c8a 0x22ec3c5876d0e72)) (q (w 0x28ec3ae88ed0e5a 0x154428387a50e9a 0x12c446a8e6b058e 0x2b5c2a04b039006) (w 0x2cc672280e702f2 0x1734599c909070d 0x129c2f082310142 0xb0c1638e6b0a1e))) (q (q (w 0x1d3458180e71662 0x154445d87a50eda 0x19c03f8e450c02 0x141c0a78ca917f6) (w 0x34aa300c0091012 0x2b3c5894b03866a 0x200c2588e6b058e 0x2cc41614b938186)) (q (w 0x2afa5f3ce4501be 0x39ac5988c9f1702 0x1d345c98be7058e 0x141c65485510f4a) (w 0x53c72280df17f6 0x1c5fd8b031012 0xebc0b6858d0c02 0x2cc608e8bfa8c03)))) (q (q (q (w 0x194406789590f51 0x1e2c3b687391c8a 0x1d74476872d1176 0x200c25888d51476) (w 0xa0c14c81048f53 0x3914003814f057e 0xb0c5d28a7e8533 0xb1c30387a90532)) (q (w 0x200c2588e6b11aa 0x15445fd8e45029e 0x1ffa14cc7a50e9a 0x338412a8343148a) (w 0x15023d4ce45058e 0x17841ae82311af6 0x1ea4735850f094e 0x1db43a6829901ce))) (q (q (w 0x39142a888bb0f4a 0x2cc45fd811f1012 0xa66086805500b6 0x39aa287cd6917f5) (w 0x2f464f880911b2 0xa6400480bb016a 0xebc0b6858d0c02 0x261c18b879682db)) (q (w 0x1bdc16f8abd176a 0x5b440642999176 0x2abc268416d9022 0x16364768735075f) (w 0x1440a5c4850295 0xd9c42640518c5e 0x1ea64c689748c03 0x203c2588b4919c9))))) (q (q (q (q (w 0x235640488051006 0x32fa4acc16d0c6e 0x259a4bac46d06ae 0x1f2407389e50b76) (w 0x230c3a6877f0982 0x203c404816d0f4a 0x199c0b98050931b 0x1f8c19a8743061a)) (q (w 0x20144c684eb17e2 0x2af43e4405192b2 0x22ec3a786f701ce 0xc4418581e50626) (w 0x1464ac805104f2 0x17cc22783d51739 0x334419284cf0f3a 0x1dfc51d8e5f1d22))) (q (q (w 0x217445d87990f4a 0x1e7601b809e899f 0x215c42c8527099d 0x1a7425884b9097a) (w 0x256628388631186 0x256446184b110b9 0x2413b8adf10c6 0x279617a8507054e)) (q (w 0x2e7253fcbd70011 0x2cbc2fb838b0c1a 0x149c2248497014e 0x218444b88850012) (w 0x1cdc27284e71c52 0x23b439688c31a7e 0x1a72557c7a50efe 0x21642748527099e)))) (q (q (q (w 0x12f4748885710ba 0xa9c55784b10972 0x11246d044cf8a0e 0x279458184ce955f) (w 0x16ec0288a7f05ea 0x7dc1a544cf82da 0x139c44b89d5069e 0x1cdc4c388c10dee)) (q (w 0x133a4eac8bb1186 0x7aa267c16d0b82 0xc4410085c10b76 0x5b426782790616) (w 0x155c3e7405180a2 0x284c5d8863f05ba 0x1bdc3d288b10c12 0x14440244cf9176))) (q (q (w 0x126c300888080a3 0x16fc4c080cf1732 0x180657988008aaf 0x23b439680070aad) (w 0x5b402888030962 0x7f42658ba093cb 0x149c63985851572 0x38a444282d905ba)) (q (w 0x20fc733889713aa 0x139c39b8a3b0eba 0xa643ff49d59186 0x139c27280e70f92) (w 0x1c4c082999186 0x34944c04af39012 0x279457984c11663 0x128a4f2c051000e))))))) (q (q (q (q (q (q (w 0x16ec0b6497592ea 0x2e762e0816c9727 0x1cdc40949e593ca 0x21f411c88f2974b) (w 0xdb40088417106a 0xd4c38f872106d2 0x126c24c838b098e 0x1efc33443539006)) (q (w 0x23cc1898239102a 0x1e5c3c2441793a2 0x200418b83151c46 0x1cdc3d288b113a2) (w 0x12c446184e709ca 0x16fc12a87ff1016 0x14bc2f480071af2 0x1c12263c7fb1006))) (q (q (w 0x388c1d483690222 0x16fc12a8847148e 0x20d443e81d31af2 0x14bc0208007098e) (w 0x1394476872d0e3a 0x200c25888c309ce 0x132c70b44c78ff6 0x74c4e88a470626)) (q (w 0xb645db44cb9016 0x1c2c1898a971152 0x20b437a8a370cce 0xa642df89370946) (w 0x245c3fd816d107e 0x139c272873711da 0x954265471f9186 0x1c7c4098299126e)))) (q (q (q (w 0x28ec3ae87371186 0x1cf214cc0510ff6 0x16fc4168a170a12 0x1c7e476871d106e) (w 0x202c0e98bd31025 0x200450b880a8f0b 0x1e142df84cb0f7f 0x10fc12a835d0e3e)) (q (w 0x349464f8937094e 0x5b44f284c70982 0x1443fd8a3b0eba 0x132c14c88088997) (w 0x1440b689e5098e 0xa665c9816d0b82 0x200c2df8601101d 0x131e0b688ed0e5a))) (q (q (w 0xdc408983ab09a9 0xe2c36b87030d0e 0x29c5cc8501002a 0x24440895d10fa) (w 0x1cd43968803098e 0x145c14c87ff11da 0x1ce428984e709ca 0x128a053c0511176)) (q (w 0x2407481138f56 0x327a053c299014e 0x200c69284a71cd2 0x14405384b10982) (w 0x9ec3d5860480a3 0x1442978009014f 0x1460b685bb0532 0x14214cc2df13d5))))) (q (q (q (q (w 0x366a028c805173a 0x2bc45d88673097a 0x22ec37b831b099e 0x1f3c3848de286e3) (w 0x13c45d88235176e 0x12c446288c315e2 0x23b439688bb0dee 0x31cc1a08538898f)) (q (w 0x181c2c88e390c7e 0x12c418986670cd2 0x28ec3ae88bb0f16 0x8cc23e44cb83a6) (w 0x274417e82d905ba 0x74c2658a971152 0x131c43785bb10ce 0x17a441886b90d3e))) (q (q (w 0x21941538803189a 0x22ec37b8b0a85fb 0x18ec6a9865c88fb 0x2bc45d8834b176e) (w 0x22ec3cc86f70636 0x17c26f44cb897a 0x18065d78d2a8a73 0x215c42e84cf10c1)) (q (w 0x2bd43fc47858932 0x18fc1c987ce8ff3 0x8cc3c588c50ff2 0xd2c16c88a9046a) (w 0x125a3e7c8bb0dee 0xc4c3e78861197a 0x1cb41de805f061a 0x10fc480800911da)))) (q (q (q (w 0x2e743fd84dd09be 0x14e418647f980a2 0x1fe2418cd2b0a73 0x22323fcc16d0b76) (w 0x1f3c44288971b42 0xc34188831304aa 0x137c21f83bd00be 0x1fec3d2877f09ba)) (q (w 0x17043fc805114fe 0x1f3e0b685bb02da 0xc4c32e8d9b1151 0x3a444188cd11762) (w 0x1bdc25e84b10a0e 0x1423fcc8bb0f32 0x2bd442645398a72 0x17c18882550bea))) (q (q (w 0x137426f843f129a 0x393a440c7a50efe 0x221444b888d112a 0x8cc11a863b1102) (w 0x14e418988a90696 0x1dfc3fc8bd714fe 0x22ec3d286f70e9a 0x17043e780510ff6)) (q (w 0x14e60b685bb02da 0x149c34b83b11bc9 0x954404880f0bee 0x1041de805f0622) (w 0x11ac238871d098a 0x1e743ee43b1887e 0x2e5c2fa479d8f82 0x11541ad83890f3a)))))) (q (q (q (q (q (w 0x8c411982390762 0xc4418982551152 0x16402f8053061a 0xb7416f80090e86) (w 0x11f421f890105b2 0x1dfc26e84df1716 0x23b43d283d30806 0x1fec2e888c3118a)) (q (w 0x16ec0b680510a72 0x16ec42c43b182da 0x2ecc39184510a4e 0x1dfc1a5863b05b2) (w 0x22a445d87a50dee 0x20c442b885d0626 0x114625c84b1098a 0x17d43ba85e30f39))) (q (q (w 0x137421f84550e86 0xd2c11882390c76 0xc4418982551152 0x16402f8053061a) (w 0x1e9437b877f09be 0x1fec2288a7f1176 0x14e402883b10982 0xec60b685c102da)) (q (w 0x1cb43c280cf1301 0x114621f87fb11da 0x2af446086571025 0x22ec37b88c305be) (w 0x1f5c1b887dc8a73 0x39c29c87cd0fc2 0x1fec00384511302 0x36ac44644518762)))) (q (q (q (w 0x366a29cc4cf1cce 0x20d44428b1f1762 0x20ec26388968bc7 0x125c1c585e30a72) (w 0x1bdc46288c31006 0x2b5445d88ed0e5a 0x137c21f83a308a2 0xec43fd84c509ba)) (q (w 0x133c426445180a2 0x32f41c585e306ce 0x137c21f83bb092e 0x231437b872d09ba) (w 0x200c45d88ed1186 0x118463b43bb8ff6 0x11441dd84dd09be 0x20da1ddc0510762))) (q (q (w 0xc6c41a883b1362 0x20da228ca270cba 0xdc62f8852706e2 0x178a265c4cb1075) (w 0x289c22884cb06e2 0x22ec3cc86f7097a 0x22321b8c7a50efe 0x221444b8e67139a)) (q (w 0x1144456837088a3 0x28ec3ae84df0746 0xec43fd83bb0b76 0x29821ddc16d00a2) (w 0x17041dd4451817e 0x26fc3ec43bb82da 0x6f2265c7d70fba 0x26020dec0cf01ce))))) (q (q (q (q (w 0xa6c5de45398f56 0x132c0de85388c77 0x137423e843f05be 0x1dfc476872d00a2) (w 0x16ec51d875d0f4a 0x6f61d8816d0776 0x327a1ddc94b1661 0x12c440184c11a4a)) (q (w 0x13041dd88028997 0x1441d881bd0962 0xec64df880a837b 0x6f60b685c10379) (w 0x178a1ddcb650011 0x20b22f1c80306ce 0x178c4a68cbd098e 0x1bdc39684970716))) (q (q (w 0x22ec47688c3118a 0x1fec40184b1098a 0x119422f83bb173a 0x17a426e84df087e) (w 0x18da1ddc051037a 0x28042dd8adf13ba 0x8e473b44c784f2 0x2fac33382230626)) (q (w 0x5e45ec82550dea 0x13743fd82c3057e 0x11f416386b91276 0x137c02c8053077a) (w 0x1cb44018499019e 0x10fc263845f11da 0x16ec201800909ba 0x117c40184b1118a)))) (q (q (q (w 0x6f41dd84dd08ca 0x5b42e0816d00a2 0x15bc01d83a080a3 0x1fac26588c28077) (w 0x46472941bd823a 0x256442e43bb8012 0xeec258892710a6 0xbd402882a714fe)) (q (w 0x1fac4c6846e8777 0xeec003811d037a 0x133c43741bd80a2 0xeee4ea886510d6) (w 0x132c4018d250a71 0x1fec1dd84b10982 0x17040b685d1037a 0x28f43f841bd82da))) (q (q (w 0x257c5d081d31cce 0xeee62685071cca 0xeea263c10d023e 0x43426380090236) (w 0x257c5d043bb96f2 0x31341b8883f1cce 0x4346718c9f087e 0x2408f84b10982)) (q (w 0xeec25888031296 0x1440b681bd16f2 0x16fc4ba41bd9726 0x319a1ddcce306e3) (w 0x133e0288009023a 0x144267811918cd 0x5b41dd8802899f 0x178e26784c10962)))))))))) (q (q (q (q (q (w 0x178c05a80bd1939 0x2de426784b100a2 0x17042ab44cf80a2 0x1cb40b68803100a) (w 0x2bca2abc4cf11da 0x144097816d0b82 0x155e2ab8805099e 0x12c440184c10775)) (q (w 0x24da1ddc16d0aae 0x2ec05a85578b82 0xeee028816d0776 0x2421f895b1435) (w 0x178e476872d0932 0x33c31bc5c11301 0xeec0b68b8b0bc6 0x178e2678803037a))) (q (q (w 0x178c05e8b8b18a5 0x6f41dd816d00a2 0x338c16f847c8bc7 0x170424489810cbb) (w 0x170426780511826 0x6f60b681bd0bc6 0x252c2e08ce31301 0x6f425884c11006)) (q (w 0x16ec1dd84cf02da 0x9445ab41bd82da 0xd6c2b7803b0bce 0x13ac50b425187ce) (w 0x30643f68e470fb2 0x94420188c50982 0x155c0bb80e7093e 0x22ac19986610b7e)))) (q (q (q (w 0x47467f89f9187e 0x2402e804f00b6 0x29e421f80bd08d2 0x141c13c8a0f0eee) (w 0x14bc0de805102da 0x13f420b880a84a3 0x16fc1618bd917d6 0x11f416387fb0ba2)) (q (w 0x15412a8353019e 0x246bc8041009e 0x1cdc29785d11026 0x24ec395810d1bd2) (w 0x1c6c51d875d0d72 0x139446284030ce2 0x1fec3d282fd1186 0x38e217ec8030962))) (q (q (w 0x2f4301860711b2 0x14bc17e80bb016a 0x1440b685c11006 0x42a17ec251037a) (w 0x4e416187c9036e 0x199c16382df0276 0x24dc25186f508fa 0x20145d2812b0cba)) (q (w 0xbf402882510912 0x1bd44db8a448277 0x10fc2ab871f04aa 0x5b4253835d0996) (w 0x34942c684e91026 0x14408682fd0982 0x170409d8251100a 0x2ec67a413b82da))))) (q (q (q (w 0x4ec5bb805084a3 0x12c4263800885fb 0x1bd46088cce86a7 0x10fc24c80cf0aae) (w 0x2402e811f09b2 0x188c25887a50e56 0x5b4028813b06a6 0xbf4401852f037a)) (q (w 0xd4e02e84d885fb 0x94417e845f1549 0x1440de852f0276 0x140c40040519726) (w 0x23540b6413b9016 0x265c18d84fa837b 0x201440788130ffe 0x3914073837085fb))) (q (q (w 0x39c567810286e3 0xdc45eb82fd0186 0x39146548bfb037a 0x1440a7816d0a0e) (w 0x2fec08e850e837b 0x3914073863705fb 0xdc405d893686e3 0x6f472288d501ce)) (w 0xdec05102da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,128754529720290032476517113862),(29,596751179678757247349001887889),(30,896308694488260742),(31,435805674616520401644369838214),(40,5030607089436986091373690085949472),(49,299615645461932319828600889361),(50,13651113095330943262770),(52,1835103),(56,61661120465599488792330378),(62,2877773149089082458118),(67,113811198722191),(68,35063091988392191936053318),(75,8707786551777073176713),(83,8966153571994233585811),(89,116560246309013),(98,64383048328715367900954771),(106,83568722632727),(118,1121498024188764299),(120,117659959230615),(121,13577312604388663763017),(137,8486470648443270512787),(138,2139948428184489377798),(147,102265051635847),(149,119859250954395),(150,123709286916303),(153,386576056749472643801173466243810168381466),(154,4612122919274195320861),(157,12766200854575686836250),(159,62871116281940435107168392),(165,9039863966202940571788),(168,85772108693537),(173,83572548182049),(182,614090803521052000414520320094),(183,222104838832168),(191,13208413748962376736809),(196,16322417233370934451429382),(197,10847144907794660253719),(198,6125540256393235927987932551790632),(206,70126220951342272520593582),(219,1035923583015133318),(220,1080992019110232231),(222,337600321797937455472611891903273959694430),(225,16712106153),(235,13355924648406880313355),(237,32038452888361113923944458),(252,136351656902713),(264,76171182140358783877128334),(277,9298276039460415529135),(292,98967926202513),(296,133605830647955),(308,36272091640008663909163026),(319,950361788171845811),(327,37782510941179011878223904),(332,13872528070710125060121),(338,134700644655253),(347,1139547610493149365),(368,36269877760486248263516184),(382,842258351462817825),(383,66196141630987508627423274),(400,8620303888645783627377463232553007),(411,139100905865373),(425,120410617372811),(431,38689205287875036433350678),(436,103375480398456633684475911),(441,6775131975356348764950071230414920),(442,309519165923712734181814820878),(446,127008023109782),(448,8523328107792261324935),(449,127008022642823),(460,1121514518809747640),(463,100949475365906288218857486),(471,104580016172208746046119962),(472,916185046192962991382359597159),(491,37783101309046964621672465),(511,896344759033901351275193958474),(522,29017319088589939268976656),(525,132505379938511),(528,1094477525197996179),(534,123709286916241),(542,1080987070167130256),(545,174245343505410953197289634620480342679599),(552,116010826260627),(574,76469281002095402809753632),(579,1098995421160906905),(594,118211594076231),(609,36271058496239748084465688),(617,1099011914171326642),(624,1058466323049701515),(633,1837521980522823709),(635,9150404786067171934240),(637,563013731606028348),(639,56831271426894235342291427456484769871),(640,12618090910408166268998),(641,12765628834750780792858),(642,7505115550093248009750285254524978),(660,61479310120983581885907971940762877992),(667,930969599633468174883711811655),(668,599232500034115663481835536518),(675,1121523315238166681),(677,8523418197380820164758),(683,8892366572059559641222),(688,36271648864101102483046444),(690,136905372786872),(709,130305953980587),(716,136349643120727),(719,37783101318056363772248104),(720,61147003124512628533347499552801423432),(723,8892389092256384262289),(726,1139543211104600252),(748,316949224232501754411876810784),(754,136905574195409),(768,6936818045462168944774),(780,921139219441970303187357696050),(783,136905506594969),(785,1139544311555612853),(790,9335169527061702738093),(793,69520134534379144507187334),(797,16980025523),(804,1139547611231748280),(824,28455207006),(825,4612231017210527318076),(835,213856219643910),(836,37783101309053563100954672),(837,6936816843775835016753970621267974),(838,13577884572536791695408),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,1135011021960085660),(845,1121530463741853896),(846,4722803383716721328160),(847,3547451),(848,542282723869608295053621592199),(849,1121523314298642585),(850,3514641),(851,3547409),(852,6899906535768945041562),(854,123155772473377),(855,155582103371782),(856,3514653),(857,216057524879400),(858,181972664418344),(859,220455571390504),(860,28992077918),(861,3187043),(862,120410416038027),(863,162181455118376),(864,1099011915244781735),(865,3186987),(868,38687840053155602192711712),(870,1914089222441615402),(871,20335034462),(872,232756908816962640674497576974),(873,91580853747288713860874288),(874,3186995),(875,213310893555784),(876,168776242905094),(877,1080965627274182828),(878,1914056233065988110),(880,279807396055062016701030105128),(882,2810167),(883,3547447),(884,1135011021960126620),(885,3383611),(886,18136064235226508149735438),(887,846779546028318867),(888,124258908258418),(889,13208332681418425950255),(890,136355885244595),(896,3547457),(897,3187015),(898,3099395317538511470598),(899,218258695880776),(900,3318099),(901,222656742391880),(902,224306009833544),(903,1441220604195176496),(904,6899906535768877908119),(905,215418191484335433024773701642),(906,38687655585709916623675414),(908,3023183),(909,3481935),(910,3514703),(912,27506272503542194532073478),(913,3187027),(914,111227595520068409375907920),(915,599233709255209296722970951818),(916,3383639),(917,3449175),(918,3514711),(920,411080042828655501333227714343513188614154),(921,3416411),(922,3514715),(923,563003285842886688),(926,12322906976431257542726),(927,34155991763780352463994912),(928,931042135182645058132356423741),(929,9334894775043940892811),(932,8966135548799832473746),(933,76171514204273412018962632),(934,3449191),(935,73450729886136376067539078),(939,36271907132035531643879464),(941,3023211),(942,3416427),(943,13688060625574446301264),(944,3481963),(949,126455515504777),(953,3023169),(954,1139547061408858324),(955,1099011914909311159),(957,316950433269082905973854011442),(958,136904768422005),(959,3449203),(964,11806492700365767835677),(966,13872496542763753201752),(967,936862535503896711),(970,41875712506514934837964238668193079329),(971,36573880323514957748928556),(973,69290938346567771454956415572857290778),(975,508960090381549647),(976,3383667),(977,15200693646216236204092),(978,28186771550),(979,8633923006042299809964),(980,4722789852024097996817),(981,1035943925054292115),(983,102816619585650),(985,95667176218673),(987,1080977169931051089),(991,8634004038394227417170),(995,7895909108658951888924),(997,508958438966288416),(1034,95667175931953),(1035,131953073455153),(1036,9150639005139001606187),(1038,1117005969499996217),(1039,9150593984536427307062),(1044,9150620988537844391975),(1047,8265105217604838694970),(1048,8080520683831348641926),(1073,1135030266030686301),(1101,1103514961828012178),(1102,12322934001327489499206),(1103,73450877460088965743984778),(1104,3383655),(1105,9150621011627119288416),(1106,9150621011629736509529),(1107,4908803691883431086592124913459233),(1108,576512433376854048),(1109,9335146978823103701131),(1110,14698102867),(1111,136349643186265),(1112,3449209),(1113,299615645461923308780518637593),(1114,11806425166162566578193),(1115,3383599),(1116,83022926962826),(1117,27717009502),(1118,3088695),(1119,616564261504849560192244039702),(1120,4722911482202540408888),(1121,4722803383716721393696),(1122,4722803383716452892704),(1123,316949223900487379383126261798),(1124,36574286196931022469922886),(1125,131951059804241),(1126,139104933011640),(1127,3099395317540793450536),(1128,3481959),(1129,38689869460746878073749542),(1131,6936754980772325261451),(1133,36574175493948579256852512),(1134,38690090848697360352673840),(1135,116562259992721),(1136,8707818080274677825676),(1137,1053939631262097546),(1138,11142297321521979711530),(1139,37480722275684918531293224),(1140,114852675792886373519163437),(1141,1441214006924009504),(1142,28723642462),(1143,118210788794503),(1144,1094498968963571890),(1145,11142315338119512449038),(1146,11142887365099632590862),(1147,911162559004888571988586995760),(1148,1020099166546597750554042433568),(1149,1094477525801844870),(1150,132505379938449),(1151,1396182408629731366),(1152,1053958323832209555),(1153,1135043461982617785),(1154,14020088512500382261301),(1155,109962371203209),(1156,118211527385238),(1157,9003105606937009922230),(1158,4611951757196500664346),(1159,132506252378321),(1160,1139547611231568050),(1161,1139513522008596634),(1162,7674750867052342616200),(1163,3514721),(1164,2892097),(1165,851283145454321821),(1166,1835137),(1167,3449143),(1168,11843386224801097678908),(1169,14631485535),(1170,120407060603014),(1171,102814874558598),(1172,3416379),(1173,120410416455834),(1174,3481903),(1175,14362984543),(1176,3383607),(1177,4464634531777025081376),(1178,73450582456316567458594962),(1179,8486326530506415587462),(1180,38689426680315922522431502),(1181,3547439),(1182,2892119),(1183,3416445),(1184,1121529910227468455),(1185,1117015865104793657),(1186,6125438744705404038538038238920710),(1187,103916399558813),(1188,842269349062525062),(1189,120410953146515),(1191,1139547611231699122),(1192,3383631),(1193,2031745),(1194,136355549806721),(1195,119854485659731),(1197,120410617798795),(1199,138548934582331),(1200,563001633689305117),(1201,13208413754460270542886),(1202,128650578813027),(1203,133056611278947),(1204,8634085096041432768608),(1205,118211795427475),(1206,100616656593031),(1207,842274297670213779),(1208,3481969),(1209,3383659),(1210,599232500292500697545736077446),(1211,8929070911221921120426),(1212,6494024117452704669832),(1213,8929066404873044705419),(1214,932325396946477190),(1215,113809252556943),(1216,599232499111764944048062873734),(1217,931005871208085898440947269720),(1218,102808431255595),(1219,4722911475605470642232),(1220,102816753819802),(1221,98967926169768),(1223,8633918497494601515146),(1224,1859759),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,138555109056627),(1228,3416435),(1229,11142315338119445266446),(1230,1117021357562339383),(1231,13651153631026661179442),(1232,76473745663672971553325268),(1233,131957099831405),(1234,85222285721734),(1235,1400683263504826418),(1236,11806461172968749006865),(1237,111225640025575111036100625),(1238,31131758528153741401669642),(1239,9335174031210079281335),(1240,13651113095330943262802),(1241,75262421235841874316984368),(1242,16980476021),(1243,16980541501),(1244,16979501117),(1245,16643465271),(1246,102814740209692),(1248,16980082805),(1249,120410617634963),(1250,11585073225236054728730),(1251,109411771653779054783848495),(1252,32644945066126123295170586),(1253,1103514963975757970),(1255,16980082797),(1256,38689574254271261716135983),(1257,186372858675272),(1259,16175079631),(1260,131951059410991),(1261,14020088508102268911676),(1263,13577366650333239574576),(1264,118211594559695),(1265,1013428127887089814),(1267,136351858401432),(1268,1135044011537268948),(1270,968389382633021643),(1271,114857139918467957982568508),(1272,16710967353),(1273,17833685210871661313736710),(1274,1135043461982617789),(1275,134156727500975),(1276,134702725243050),(1277,128107333427404),(1278,164380478373928),(1279,1094477526070509718),(1280,1094477526070542490),(1281,106389641527148872540094481),(1282,101716906573991),(1283,133605361377430),(1284,129207314784410),(1285,968389379008577670),(1286,851278746333962378),(1287,1094498968359362743),(1288,828762948898070675),(1289,4612231017210527285304),(1290,4722789871818260496410),(1291,4722848418613416312911),(1292,563003285842837578),(1293,1053962723422486732),(1294,1441220603993653277),(1295,4612194984015461744688),(1296,1080987619922919581),(1297,9002979499001490104468),(1298,13356005721448725102666),(1300,1080987064529297504),(1301,12765709902292852490266),(1302,12987016787981905813536),(1303,102815746965565),(1304,13577312604388730871887),(1305,61057026490673648194666635),(1306,8966176068551893532811),(1307,12987052816778052313120),(1308,1035925232752582790),(1309,27918336094),(1310,38690238350587407785787421),(1311,824251651682672790),(1312,38689795678261536197312544),(1313,1950141655537868850),(1314,4722789854223926706202),(1315,4722789853673566847002),(1316,4722789852024635015190),(1317,14430126215),(1318,436900847076179993),(1319,1035946125889749192),(1320,13577312604388260962351),(1321,8486331036855090659496),(1322,123708950970513),(1323,15906644173),(1324,130307229122760),(1325,9187559539076058734792),(1326,13208413754460270772294),(1327,824256049930616982),(1329,1121529913046130869),(1330,37783212016548400826384464),(1331,139104933011692),(1332,129207314825421),(1333,1612416766616289350),(1334,100949475365906288218857546),(1335,98416425255046),(1336,127008023134415),(1337,69520060747405050101547142),(1338,11806425144171730042905),(1339,101167352135815),(1340,133605831123122),(1341,1139544862251368652),(1342,224858516987944),(1344,195164521971718),(1345,132506251927697),(1346,123708816728209),(1347,1878064824006098994),(1348,544987235649716256),(1349,36574175471422334782791712),(1350,7261701873630495424859495336165497),(1351,264944558653512676857186967592),(1352,8634098644228005576842),(1353,120410617815245),(1354,1950129011422593056),(1356,139102516830396),(1357,139104597008541),(1358,14428987415),(1359,1666466560019808338),(1360,33853797224871843798024232),(1361,824242854582960266),(1363,4612194984016132948048),(1364,111225787599529900205940815),(1365,9335174029561348849864),(1366,14697521227),(1367,111829881547431942942285874),(1368,16711614581),(1369,127248629510947468810272790),(1370,38689795660247137419395104),(1371,9335169527059756753101),(1372,37480832969660159670714408),(1373,132503232192657),(1374,1441218407722090521),(1375,8929174493463661822102),(1376,114852565094406983399596124),(1377,14430027859),(1378,1089990971021230278),(1379,118210789040281),(1380,12322848430735546228806),(1381,9187528003982458257580),(1382,6937420966373282454330931436748870),(1384,6775141880085588885621298107613254),(1385,62871706699349633019265160),(1387,14429634631),(1388,1630361895557636173),(1389,198465338834984),(1390,129207314636939),(1392,986391685037965469),(1393,8929066404872709161106),(1394,968390481809039495),(1395,1855553418979311648),(1396,846779546028187787),(1397,968358042658750598),(1398,63475173277808086433841299),(1399,1089991520709935306),(1400,563001634427633696),(1403,940931148534689195368192213052),(1404,13577366650333038387277),(1405,1089990971021205705),(1406,1089998118048161993),(1407,1666466566462398514),(1408,36574027811894756190429241),(1409,76471457997153916479946886),(1410,73148646149317541506957516),(1411,1094477526137757862),(1412,139100906021032),(1414,55497418992198156086805039802011418694),(1415,118210990096519),(1416,8929061901822569136274),(1417,55616380669045303061651592),(1418,127008022913159),(1419,1135044011537342665),(1420,136901614207129),(1421,11806492736649853075488),(1422,120410617389203),(1424,139104060137645),(1425,139103993028781),(1426,139104932552885),(1427,9335142501614171562171),(1428,1090000867967975594),(1429,1135044011537080521),(1430,17531343052985563827470346),(1431,4722888963654916227154),(1433,69521167669158457826787462),(1434,136904768413865),(1435,136904701305001),(1436,6752269527285920612497),(1437,9187239745015581425809),(1438,15101173963),(1439,4722789847626051567654),(1440,56524071293056340049674378),(1441,1062978719843696715),(1442,842273747646120104),(1443,8523238036351483216022),(1444,38689869442725882091987023),(1445,1139547611231322284),(1446,1094498968963309715),(1447,16980541613),(1448,130306826453197),(1449,1094478076094898330),(1450,53199119357155448965939336),(1452,9335174031211086119112),(1453,73450729886136926427529384),(1454,4206335084795594637352),(1455,1089991520709894349),(1456,1139547611030405333),(1457,134704336044232),(1459,13651153627726985224245),(1460,9335169527061300281544),(1461,1089990971021189321),(1462,9335169523761154588851),(1463,126457662332999),(1464,224857711607857),(1465,930969599633468175430514532391),(1466,6368958884011645846577117779017768),(1469,297140974715045566830726447156),(1470,63140926257734053179022696360545189960),(1471,8966176086144348250251),(1472,133605092679827),(1473,1121529913046376658),(1474,1666430276136091730),(1475,13208332681419164295238),(1476,133605360902291),(1477,1139547061408899277),(1478,136904768299161),(1479,136904701190297),(1480,1842005786189193256),(1482,626472622208523650349258932396),(1484,12618090910408166268950),(1485,11806479189566281744401),(1487,139104932520117),(1488,4722789854223926640666),(1489,9335142492817742848157),(1491,37783396502006285545832488),(1492,7626800096939074717809861051875424),(1493,118211392749703),(1494,32038674276311596202786826),(1496,1441220608355901472),(1497,213308745850927),(1498,11806492700365566509081),(1499,222104838873135),(1500,102816485294234),(1501,1139531114798727325),(1503,1094478076094660755),(1504,846764701413171340),(1505,1121529913046163637),(1506,103366643761299),(1507,10403111055),(1508,1695790),(1509,11437499272096421175334),(1510,128107534688406),(1511,599232499111764944048062873743),(1512,1094495120404177030),(1513,563001634427650090),(1514,8486511180284925698087),(1517,11585118260682304167978),(1518,139101979771053),(1519,10470006845),(1520,1310815),(1521,13208990287230585815110),(1522,8634058074443668545626),(1524,9335174031210683580598),(1525,113259361722383),(1526,1657386792259280913),(1527,111225898279992691517685777),(1528,138553095626845),(1529,871548477895258300936769241117),(1530,13577366650333306880080),(1531,13577380161132188991535),(1532,1441290429693100064),(1533,10469777441),(1534,1080994218401956011),(1535,164378196393990),(1536,17531121683048928624328710),(1537,55012618834602977764950150),(1538,842272098110234792),(1539,134155586650226),(1540,824256600088977543),(1541,76171477315281164759933111),(1542,76473487157030168680571050),(1543,9335106460720444039306),(1546,8634085101539662078048),(1547,8966153565948933161160),(1549,133605092409491),(1550,968374537145409671),(1551,73148645725928042867335277),(1552,1974499),(1553,1139547611231781052),(1554,8486321992267675230262),(1555,1139513522210095274),(1556,15100805201),(1557,968389380820631698),(1558,96217066512527),(1559,1892458),(1560,6494042137350181625991),(1561,788223404620783751),(1562,139104932954226),(1563,130304208887976),(1564,623997044361407791257462669479),(1565,120410080518283),(1566,129207314391179),(1567,9298276039463032750258),(1568,13577348635934797389872),(1569,13577348635934797389871),(1570,7416311777694326096017),(1571,179773641162792),(1572,139104395690157),(1573,1974378),(1574,1974318),(1575,914332989407846546),(1576,16175079636),(1578,9664077871),(1579,139104932995244),(1580,16980582581),(1581,139104932429992),(1582,134155586912370),(1583,119853948723275),(1584,111834567592453638510764082),(1585,9335147007963584700620),(1586,11585037196439035723823),(1588,1925198),(1589,120410617634973),(1590,1925166),(1591,599232500292500700848365093064),(1593,13355929156955920621615),(1594,4722789869618968805446),(1596,2089320948200596116642836349575182),(1597,981896331680506002),(1598,15570763896),(1599,128106997809320),(1600,436900844592824345),(1601,1117015863091470423),(1602,1117015867252736089),(1603,134704335896755),(1604,1080981022584717456),(1605,623997044361407792359725973648),(1607,7932924208295196156042),(1608,1433678),(1609,1049465171444646094),(1610,8634085150470546735193),(1611,8929233021562488823895),(1612,8929061902373466046630),(1617,1085491219280551951),(1618,8560298174177856389209),(1619,9298167934925336166493),(1620,15033565217),(1621,918845935957803149),(1622,6789217058629136621704),(1623,139104530301141),(1624,73146875099735434166681735),(1626,13208386729564038815782),(1627,279807396055062014500664606760),(1628,108202698242195238399959087),(1629,599232499111769452597506064552),(1632,101167351849095),(1633,309519165923789313519502458912),(1634,1433706),(1636,8265069165717538734161),(1637,828762948898177171),(1638,9150639029324163661929),(1641,13355924648408021327914),(1642,1094498968359288949),(1643,9298276030114096889970),(1644,102814874558554),(1645,9150688575523980214422),(1647,103366643605651),(1648,968375087236792473),(1650,1974350),(1651,623996742166819330510323900585),(1652,1135041812513841332),(1653,9298249016208954138736),(1654,126451555590243),(1655,9150404784419448447030),(1656,8043694750228364476572),(1657,113643749955257346237980728),(1659,133605361377415),(1660,120410080764061),(1661,515037464498629473723766415502),(1662,134154512908402),(1663,1094478076094898346),(1664,846779546565165170),(1665,842270998262898835),(1666,896317493198766215),(1667,1094477526137757831),(1668,6899911046515666509959),(1670,788210208870621322),(1671,1094498966681591986),(1672,1139547059328090291),(1673,1704032),(1674,1892430),(1676,5132063722038993922395282962063532),(1677,139104932765880),(1678,136903225057464),(1679,4746623651983399795855580090941575),(1680,9298262511619103187123),(1682,118209782145048),(1683,626472622208523650349258932401),(1684,115462278168666),(1686,120410617364555),(1687,968375087236792467),(1691,11437499272096421175318),(1692,1139513522210095258),(1693,4722776353871411855374),(1694,4464548966684787605536),(1695,4464548966684519170080),(1696,85768014356507),(1697,13825204315),(1698,133605361377434),(1699,233104854622302),(1700,8966176069101918019757),(1701,11806492730052850343968),(1702,11437247068317056942099),(1703,109412398870107956040917039),(1704,124806113878154),(1705,1824026575072108616),(1708,747805852612901954708832616486),(1709,1837537373954220104),(1710,36272091640024608841080881),(1711,828762947891437703),(1712,1040432681274515591),(1713,6863017558368784269427),(1714,15053088161831360036940),(1715,846779546430816403),(1716,842259452384067718),(1719,101717107900569),(1721,1914089222441812010),(1722,986402128183574662),(1723,34155733486838174024327200),(1724,8966135553199758000274),(1726,123709286514833),(1727,34155733450810477590773809),(1728,15053088153034193207368),(1729,15101231311),(1730,9335174032309523579025),(1731,139104933011644),(1732,13872496542763753201720),(1733,891425031574052344718489354278),(1734,11437526291494759424041),(1735,108211921663782136115421222),(1736,14020088509750865256508),(1737,3911169165217732329512),(1738,11142099159290017587238),(1739,139104530112700),(1740,1089998668676251814),(1742,72845455256526777952116878),(1743,623997044361407791257462661287),(1746,7627107077052457967525339045756980),(1747,13429788193594314154028),(1748,936862535235256395),(1749,38689869460746878073782314),(1750,7261399777570449922909246547361830),(1751,103916131229862),(1752,4612194976866287083552),(1753,1139547610023583932),(1754,9335174029561080586447),(1755,15100747921),(1756,626472924550668027300486537430),(1758,9298001285247925452954),(1759,6936818031167108448395),(1760,108202661326189092844003375),(1762,136902688047273),(1763,16106528815),(1764,13651730128612604133426),(1765,100615582834826),(1766,316947410622438421332469669935),(1767,139104395681965),(1768,16712007737),(1769,4612122919274464084000),(1770,134702188167317),(1771,792357796324418884868403224608),(1773,3099395317540793491503),(1774,139104933027954),(1775,139104932528242),(1776,139104395567261),(1781,846779545893945483),(1782,62870525914072482363588744),(1783,9334831712004035788945),(1784,119857237680263),(1786,4612122918723365871656),(1787,119859250946183),(1788,7563885732483294199953),(1789,1121528812595151032),(1790,4787188471190629277661340588286092),(1791,7859033637662647066764),(1792,55617266144289887205113992),(1794,9335174031210683146397),(1795,1094492919233421465),(1796,6789217058629136621718),(1797,4464621024276342235168),(1798,62870046285209169762017416),(1799,76171514069136283052466355),(1800,38689869402176441069002778),(1801,26297014516404308202872842),(1802,11438017184404234190895),(1804,13872496536165609562167),(1805,13208990254245236981830),(1806,8855491110951476633678),(1807,596750271213293410276974141580),(1810,111829881506892948957519927),(1811,195610243976937196917075599370),(1812,9298212975316300472413),(1813,623978908407807981102010941588),(1814,124259109585010),(1815,435803256654173686345998860422),(1816,936862535504150543),(1817,284752506234715910802440798214),(1818,108203104088588605979025455),(1819,93698613726899766747914287),(1822,138554572284001),(1823,8855491099955487432747),(1824,76171182126832593577050159),(1825,131947905556559),(1826,10201341985),(1829,38689795628729638756933664),(1834,9298275991627162722397),(1836,38690238436166247341867100),(1837,9298122867041077305433),(1838,8929075414271926919334),(1841,8965959893569615552647),(1843,9298212957725321977899),(1844,599232500034174211926862971030),(1845,38690090848697360352739384),(1846,5132063721132004315188146390597805),(1847,1103514962096447634),(1848,120410953375858),(1849,5111783787408652625982233968566452),(1850,1035937327380496551),(1852,8486484144393913065499),(1853,21269737253496275280920185842352406538),(1855,940872213253382008009491488797),(1856,8855401009271242760281),(1857,940906973449409311594649436220),(1858,7896044216647773003834),(1860,1892398),(1861,842273747645841542),(1862,138554706436213),(1864,9298167937122211668057),(1865,41210936217151951820363633195668070432),(1866,2596457950851484440261049218203698),(1868,133605361377482),(1870,15101190343),(1871,9150666047630171045977),(1873,36574323099411523991601192),(1874,299616854830509825973505589292),(1878,36574175471422334178689049),(1879,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563737,get4 s2563737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e431989130f29 0x33921b8cbfb1c8a 0xc5473d43bb86ce 0x27440888345062e) (w 0x35e40e98255148e 0x16ec402852f1016 0x105e02088090ffe 0x1cc21d7c4e9075d)) (q (w 0xc6c0e989d10b36 0x197c08886131896 0x204c18d83af09f6 0x22ec3cc85e917e2) (w 0x28ec39986b91276 0x14da1d7c8050082 0x143433183f10c0e 0x285c2c285910a16))) (q (q (w 0x200421f83a9138e 0x202c0e985bf0946 0x28ec3ae88bb0f16 0x16ec40286710e36) (w 0x105c07387ff075e 0x39140b682a70012 0x105e02883af9012 0x105c13d80df0aad)) (q (w 0x5b43fd8e4506e2 0xeba1b8c1bd00a2 0x4021d7c05105fa 0x2c453982c1036e) (w 0x1fec1d780bb016a 0x53c0de83711c8a 0xedc26f40b180a2 0x5dc0f086a88203)))) (q (q (q (w 0x39c49b826d1672 0x6dc2358c6a836f 0x32a400480671bfe 0x2fec0a78e450a0e) (w 0xd1c2f58642836f 0x340c282230a86 0xeec24d84970d16 0x24da0c2c0410962)) (q (w 0x24ec0c2880301ce 0x1ae43c5872b0e9a 0x229c40788bb0f4a 0x5b41538009036e) (w 0x391407b85071952 0x14405887fb1012 0x6de3198e44830b 0x204c31f84431895))) (q (q (w 0x1fec45d878b132e 0xec20dec4b10ffe 0x200a1b8c80f0b76 0x1d741b881bd1296) (w 0x203c3d28a3b0efe 0x20240b68185036e 0x31d20c2c0510162 0x117c40184b10776)) (q (w 0x61440484dd087e 0x2fec49280b102da 0x1704028c0510162 0x113471940b182da) (w 0x6de2e4892e830b 0xf5c40541bd962a 0x24346d9881286e3 0x53c2e2880b03a6))))) (q (q (q (q (w 0x2f840b287b10472 0x4e45f043af80d2 0x1ffc09387fb075e 0x4b43c743af821a) (w 0x18141628a7909ae 0x6f403485c50a5e 0x24bc2e683ae8763 0x9c0968400875f)) (q (w 0xec453c84d7003e 0x17142978279141e 0x6f41d7892f00d2 0x24fc4f783208763) (w 0x164c1a686f90dfa 0xc8611d866f0656 0x24bc1ddcdb500d1 0x20344b38320882f))) (q (q (w 0xc8640487e31016 0x105c4098be1029e 0x17143fd85bf0762 0xebc090892f0b9a) (w 0x295c33443af837a 0x1a4628835b0e96 0x49c18182c48763 0xdec28e83b10272)) (q (w 0x33dc25384550052 0x1a41d780eb0946 0x105e49183af837a 0x146424085e50d35) (w 0xdec6fb89ff08da 0x3ac25184a70052 0x140de83af082e 0x95463241bd80d2)))) (q (q (q (w 0x5e437b82c50dd6 0x74c33786c9069a 0x105e28c8068875f 0x6f426f83fb0a31) (w 0xf5a221c069125e 0x203428c87b10806 0x1fec19081650ffe 0x2f840a788131016)) (q (w 0x2cf426f432180d2 0x129c22a837b06b6 0x1a422180eb0946 0x110e49181bd837a) (w 0xdfc263cd431009 0x6f422180eb094e 0x58c45987c8837b 0x1f221bfc069029e))) (q (q (w 0x8ec1d788b301c6 0x2741048252875f 0x110e017896d0146 0xebc265c14f0a39) (w 0xc640de881100d2 0x1f8c1bf851c875f 0x16fc406823b075e 0x204449780691012)) (q (w 0x17142e4880b037a 0x1fec49788030ffe 0x2221bfc92f0b9a 0x360a044c48b091e) (w 0x24bc034827914f2 0x2284546437f86fe 0x1c9455a876d058e 0x38c0b385190806)))))) (q (q (q (q (q (w 0x19bc0a788b30f92 0x2034404855100d2 0x8ec0de881117c2 0x1fec49785bf101a) (w 0xdfe297837f1006 0xdfa1d7cc0b1a0d 0x171449785c90b9a 0x122e67b837f925e)) (q (w 0xdfc247c0eb1755 0xdec216843a899f 0x286c253851908aa 0x30742e744fd80d2) (w 0x137c09381391a22 0x2d441f183df0a3e 0x133c27e83590eea 0xdfc07581bd00d2))) (q (q (w 0x115457241278916 0x390227eca4b094e 0xd640348519085a 0x133c27e8cb10ff6) (w 0xdfc0758005024e 0x295c3ba41278916 0x54405981028917 0xf7421684df0242)) (q (w 0x1a41ac814f0a36 0x8bc1188ab48167 0x146426f8403060e 0x154405985cf13c6) (w 0xb1416182c7101a 0x129c0148023003a 0x204440484fd06b2 0x1a43378127099e)))) (q (q (q (w 0x761bf80eb037a 0x3142059c029094d 0xdfc07584fd06b2 0xdfc58a801d00d2) (w 0x117c53484fc803b 0x29a473484a6824f 0x3ac00e812709fa 0x295c594415186fe)) (q (w 0x2cc03482c5060e 0x54427e8a09076a 0xdfc075801d024e 0x742e1801d0b8e) (w 0x7426784c6803b 0x2ce2e284c6803b 0x360a093c5c9098d 0x24034895b08b6))) (q (q (w 0x14bc2e6801d014e 0x5460f28310814f 0x24bc2e280a7125d 0x241a98d44814f) (w 0x6f622f801d169a 0x241a9c3c109b1 0x6f4297801d1702 0x1052053c0a708be)) (q (w 0x188426941bd87aa 0x1a422b8d8286ff 0x128474e8068899f 0x29c49184c7099e) (w 0x154416f8ab4814f 0x187434d44cf8cde 0x143e22b84a289a7 0x2e426e4537825a))))) (q (q (q (q (w 0x248c00e8009016a 0x1eac05d84dc8aaf 0x15be491801d126e 0x1e2c24987a11361) (w 0x265c044878d1192 0x20442a8880f12ce 0x24bc2e6856e8113 0x124e00e80090aae)) (q (w 0x256c2abc9cb14f5 0x1c491892f16be 0x163609284de8adf 0xc84044c0891015) (w 0x2034404856f1006 0x248c1de85cd0b1a 0x17144978493014e 0x740044321925e))) (q (q (w 0x236a249c3211296 0x1734089456f829e 0x2419084c701d2 0x360a089c01d0926) (w 0x124e03484d908aa 0x124a2f1c9ed09b1 0x83c73645e5877a 0x11543ba85b702ea)) (q (w 0xd6455b45eb9436 0x180e03485190bd6 0x5dc08f833911ad 0xadc59a81690196) (w 0x47c0b440cb800e 0xe7455583b709be 0x146428e842d0196 0x1a4073860316c2)))) (q (q (q (w 0x29c19081130bca 0x122e24585ea856f 0xadc28c8b33094d 0xc8400e80690bca) (w 0x124c19042b78226 0x1362249c113077a 0x259c51245e5876e 0x164c2ed876d12e6)) (q (w 0x10fc4d846038cde 0x1db426c87a10c43 0x182430185db0746 0x202c2c9866f0aa2) (w 0x11545274603901e 0x2044595874b0c67 0x1a428c84030c06 0x180e409880d1012))) (q (q (w 0x124c05382b70642 0x124e2168168856f 0x14e407385190a3a 0x137c22a811f0b8e) (w 0x740348add09b2 0x44c15b83c1014e 0xc4c54c41138642 0x1c04073834d0946)) (q (w 0x1c9426787790f92 0x100c213812d0f66 0x19bc28e8519029e 0x131c2e6880d1012) (w 0x44c40880690642 0x182431084a0856f 0x1e84263880f07fa 0x146420185db0eda))))))) (q (q (q (q (q (q (w 0x164c2a880690cde 0x202440880a70642 0x202c40682b71026 0x278428c42b78226) (w 0x1a6c1dd874b0902 0xc842638b6b056e 0x1714053811300d2 0x176a053c113098e)) (q (w 0x44e337857f0eb6 0x19bc2c9875f1361 0xd641ef8aee856f 0x133e595843a8643) (w 0x24bc29cc5bf014d 0x18de1db858c8c43 0x14e42638633121d 0x29c20b84310c42))) (q (q (w 0x14e62e480a780d2 0x270a310c95f0ffd 0x197631b800908c2 0x29a2f2c5e51435) (w 0xd4c50d468b8b7a 0xde41ce854c86a7 0x18dc111843b02f2 0xdd43bc87ff1276)) (q (w 0x1ec45f5823d0bbe 0x17942c98455085a 0x170c3fd880b0a66 0x19bc4a585cb0012) (w 0x105c20180a700d2 0x203400e84c7125e 0x32a1bac8130d16 0x153c2c887750a8e)))) (q (q (q (w 0x100c33785e10bbe 0x115421687b1047a 0x170c4a580090bca 0x1a2c406801d082e) (w 0xdd403485cb0ff6 0x32e053892f098e 0x4942f58b370e85 0x24ec47987ff0c6e)) (q (w 0x2fac11e80cb0ef2 0x179422a842d0f62 0x7420b894b0012 0x170c405868b101a) (w 0xdd403485cb0ff6 0x1474053892f098e 0x131c4978bd100d2 0x1154096401d803a))) (q (q (w 0x7629c801c814f 0x10cc34d40cb8ffa 0x1dec3d888110c0e 0x53c18d83d71d2a) (w 0x32c13080690cde 0x20342c984030ffe 0xdd640588090a4e 0x286a0f3c1e70ff5)) (q (w 0x390474444339526 0x10b4487865106ea 0x1a4497843308aa 0x122c034437585ea) (w 0x122e4cc8dc88877 0x23cc37686cb0626 0x1ec40e98beb047a 0x271229cc0cb04c2))))) (q (q (q (q (w 0xec426f8313021a 0x34da2f5c35507ba 0x242468e80cf058e 0x1b9c34f85eb06b6) (w 0x202429385f70f02 0x10ec29c87fb0b96 0x98428e83751026 0x10fc40580cb101e)) (q (w 0x1154487880d085a 0x105c034892f0866 0x17d44c2865a86eb 0x24ec3d0893f0442) (w 0x277c3bc876d0ede 0x172c3fd8beb047a 0x100c33788110c12 0x20342c9842d0f62))) (q (q (w 0x1f8a29cc069121e 0x8f40498091005a 0x96413187fb17d6 0x1dc455985cb0d4e) (w 0x48406787c90ef2 0x2c1c180e50bb6 0xf7432e854f09be 0x53c29c84cf1916)) (q (w 0x19442c9851d0c06 0x100c065880f0cde 0x243c406843f1016 0x10cc22a842d0f62) (w 0x1ffc0348417125e 0x1a841c1402d86ea 0x24bc1ee865d09be 0x3472048c0690a3a)))) (q (q (q (w 0xd6c1bc839d033a 0x10b449785cb0122 0xcc083409180d2 0x5a40bb80e505de) (w 0x137c19a8333054a 0xf7432e83b10d36 0x1474216890f06aa 0x2c94034892f082e)) (q (w 0x1e0438088b48067 0x191c16386071362 0xcc1ad839d1a3a 0x10ec0a780911012) (w 0x1ffc01688130a3a 0x14cc405880f06ea 0x1ec4487880d087e 0x24bc2198455085a))) (q (q (w 0x2692016c069082e 0x128c019c4dd06a6 0x10ac48784551496 0xca048c92f00d2) (w 0x24bc52584a314d2 0xbfc0e48b288067 0x24e03483dd14ae 0x24220cec2d10195)) (q (w 0x267c1ad87811486 0xa9630482610126 0x170c11086d31011 0x7243fd8beb047a) (w 0xf7452b8b290b8e 0x1ec420180690cde 0x170c74987fa85ff 0xbfc27e80e50b8e)))))) (q (q (q (q (q (w 0xa943ff8add0012 0x19bc4088609033a 0x14740a780cb101e 0x118421f8091101a) (w 0xb40198455085a 0xa960348417125e 0xa9459585c30e95 0x24bc048803308aa)) (q (w 0xa96328802d082e 0x9042a8860d1b25 0x176c2fa85f7035a 0x1b7c4b889990bbe) (w 0x24240678d370dc6 0x1dd45b4819d0b22 0x15d4201866f1022 0x1a421687b1125e))) (q (q (w 0x90640780cb04c2 0x1a452b89b50125 0x34dc30389a68127 0x34740678647058e) (w 0x24c1ad8909073a 0x32c40782610482 0x115421f8091101a 0x105c15288130066)) (q (w 0x1c52049c92f005a 0x1fec404823d0306 0x3942e385c30f92 0x2c9c00484fd019e) (w 0x1ec404987ff15ba 0x20342308455085a 0x14740488033029e 0x105c01682a51026)))) (q (q (q (w 0x32c49780690cde 0x128c05a8c2a805b 0x137200ec01d09ba 0x149c08940339416) (w 0x178c20b40918b26 0x1a420b80a7005a 0xfec26c4093805a 0x2d62e4802c814f)) (q (w 0xada089c3bd0b19 0x154442e8091155a 0x109440684030112 0x204c0168069082e) (w 0x24c40588111d1a 0x22405a88088113 0x277a044c02d0b8a 0x28944b9876d048a))) (q (q (w 0x13641d1880f0a4e 0x1ec4212880d0806 0xb420b8813084e 0x2d4404880b00d2) (w 0x11744e5869a8123 0x109420f80b50122 0x24c0168417025a 0xb42e280690112)) (q (w 0x29ec24080a68113 0x105c212812d0832 0x171401680690112 0x2dcc032402d805a) (w 0x22843d088b10a7e 0x149c2ed876d0ee2 0x17242c988090aa2 0x105c2018425101a))))) (q (q (q (q (w 0x131c034866f1016 0x203c40886090196 0xb440980b3005a 0x24612287b08113) (w 0x49c34d848113c1 0x1a4491812d1656 0x22428c89d7098e 0x22601684c700d2)) (q (w 0x1282049c1831791 0x1e2c4508a5d06ba 0x29ec30384810c82 0x10640ce812d0cde) (w 0x203c40585270112 0x248c2e488090aa2 0x105c212880d1022 0x2ce01684c700d2))) (q (q (w 0x109405981270775 0x1a404484c7082e 0xb426385c5005a 0x7457584a2805b) (w 0x137426c805d19ee 0x10ca00ec02d08be 0x740db40898bc6 0x20340ce856e8167)) (q (w 0x16fc40685931792 0x1a428f80b31012 0x204c408880b125e 0x35440140b3803a) (w 0x4b422d80a6816b 0x24bc01680690166 0x10cc28c40a7803a 0x2ce016845f00d2)))) (q (q (q (w 0x117c05985e30a31 0x4b2059c069005a 0x105c212841918c6 0x1a405380b3125e) (w 0x22428c40a7805a 0x1a6a044c06908be 0x4b430e80b38b92 0x24bc20b8425083e)) (q (w 0xb403480a70112 0x742e2892e8113 0x95466a401d8112 0x67433782ad0c82) (w 0x1de43b886e71162 0x164c40885510bb6 0x204c404852f09a6 0x115c63180cf14e2))) (q (q (w 0x10640968537101a 0x105c2018425083e 0x131c034866f1016 0xb400e89230196) (w 0x7600e84c70b8a 0x60c1578a9d12c5 0x1a64c887fa805b 0x1ca044c18311fd)) (q (w 0x27405180738412 0x32e19589da814f 0x289206ac5931365 0x32c43041278a4e) (w 0x6763f4885910b6 0x21ba0dbc3970941 0x8f644688510a06 0x8f42688e8310cd)))))))) (q (q (q (q (q (q (q (w 0x8f600e893f0e66 0x129a120c01d09ed 0x2012011c023003e 0x5643e442a58f7e) (w 0x56e0ad8806856f 0x89217fc01d15e1 0xd4e00e81830d9e 0x28b21bac56d1669)) (q (w 0x53c29043838e76 0xeee303869a8763 0x21d21fdc2eb19c1 0x164c4e34417982a) (w 0x10ce1bd88ee8857 0x40a21dcbfb100d 0x2002263c0c301c2 0x3ac58744cf9c86))) (q (q (w 0x13f6267869c89ef 0x13f229bc23b0691 0x391440344fd803a 0x15be6a082fa8a73) (w 0x16363e481530fc5 0x204a2f1cbdf1025 0x9d460245eb8cf2 0x129213ac30d0616)) (q (w 0x1b40f544a5887e 0x3ac4ff460380ce 0x16c6b4465d8336 0x21ea337ccff16a6) (w 0x8ec39f4417882e 0x1a8648f8e148d17 0x1a9e43f8183104d 0x1b3e71e8a2910f5)))) (q (q (q (w 0x1b4e25e84b9119d 0x1b7e3f181550f61 0x2852375c01d1175 0x317c40546ed803a) (w 0x1c9630d81c28e3f 0x1cc65a9805b19fd 0xb1239dc3331a91 0x7424b473f991e)) (q (w 0x145e00e8516892f 0x1342289c01d0a25 0x7428a44d1803a 0x144600e85108a2b) (w 0x127224dc01d0935 0x7424c449d803a 0x135600e84d48933 0xfca3adc01d11f1))) (q (q (w 0x741fa43f3803a 0xfc600e83f087eb 0x25821fbc01d07ed 0x74461475f803a) (w 0x1dc600e8a028edf 0x29223bcc01d1425 0x74460477b803a 0x1ae600e86b88f03)) (q (w 0x28ea3c2c01d0f49 0x744764795803a 0x19c600e86708f3b 0xdca3d0c01d15a1) (w 0x745234373803a 0x1eae00e8acc8f4b 0x2c323dfc01d1591 0x7446247c1803a))))) (q (q (q (q (w 0x1f7600e8bd28f9f 0x2a9a09ac01d0269 0x7446947eb803a 0x1fe600e8b2e8fdb) (w 0x2932031c01d00c5 0x74640483b803a 0x1a7600e869c90b3 0x19ca368c01d0da1)) (q (w 0x745224673803a 0x21ae00e8a8890bb 0x34f2437c01d1a7d 0x746a34881803a) (w 0x229e00e89d0912b 0x36c2459c01d143d 0x7445448b5803a 0x1e6e00e879a9153))) (q (q (w 0x374a45dc01d1b55 0x7459f48c1803a 0x231600e89389187 0x2e82464c01d18f1) (w 0x7470548d3803a 0x1f2e00e87ca91ab 0x39aa46bc01d1c21 0x7472c48d9803a)) (q (w 0x23b600e8bf291b7 0x28f2477c01d130d 0x7402848f9803a 0x2c600e80b080a3) (w 0x5b23d4c01d0f51 0x74725416d803a 0x176600e85d8921b 0x11f246ec01d11b9)))) (q (q (q (w 0x1cb424d401d803a 0x2d605a87fc88fb 0x2d2a489c0291a09 0x5e46c54923853a) (w 0x24e60ef8212925f 0x1c324a6c0670289 0x1b4225dc4bb097e 0x34ba25fc3a903a6)) (q (w 0xf642ef426f84de 0x103c39c876d0a2a 0x192c2b58b6287b3 0x1b449c46d18c9e) (w 0x1c4411749398662 0x15ca388c1e5024a 0x4843544959979a 0xc00380ee92bb))) (q (q (w 0x6340d3821e92bf 0xb2418a8348843f 0x72c0e8869302de 0x88c110817b0302) (w 0x14424b0c7011276 0x19f4258879d122e 0x261e1f18b28930b 0x1bac380879915ed)) (q (w 0x263633c831b0d72 0x1e524d2c0811c19 0x74c3d249a7927e 0x5dc5a28c269363) (w 0x26fe13b8d02936b 0xb0c15f81971d15 0x1c6638c83f29387 0x1a6437481711805)))))) (q (q (q (q (q (w 0x273622486ec938f 0x20324e8c2e3057d 0x315c40849d58d06 0x278611187fa93bb) (w 0x20e24f1c0751b51 0x1cd428149e584c2 0x15162a2852e93d7 0x191a4f6c1650a39)) (q (w 0x31bc23349ef9926 0x280e2b68b8c88cf 0x31443128b4f18ad 0x17ac4a9891d13aa) (w 0x24763758ae68bd7 0x13424a9c8f31015 0x5d462b44d18892 0x2826224849c93ab))) (q (q (w 0x19c20acc1590f51 0x9142ef4a0b92e2 0x24744b888f69427 0x13bc3cd48f78ce2) (w 0x2856396849c8f37 0x122a50fc23b1239 0x200c40787950892 0x2a1c3ca448b8bd6)) (q (w 0x1ae2514c449144f 0xbc0514a3b952a 0x1b343384a3d8106 0x1bc21780a48d9b) (w 0x71c03789fa9487 0xb1c6bb41c78136 0x29163b0867093f7 0x164c33a86eb0f45)))) (q (q (q (w 0xa0605f82808f47 0x1a42523c4130a29 0xa243484a498152 0x29862048516949b) (w 0x29a60b38d850c95 0x1fa443084f90339 0x1fa64e085f2833b 0x1d02313c6270ccd)) (q (w 0x19923a0c6070b22 0x2a82430c32f13f2 0x58c28e49c1835a 0x29ce1548d8a93f3) (w 0xaa53fc71d0f39 0xea43664a87805e 0x2a2647e85e68d9b 0x203c22483a909a9))) (q (q (w 0x2a3640088051016 0xeb24d3c9a70cbd 0x12bc3864a938796 0x24f45cc4a958956) (w 0x1a7249ec4b30a2e 0x22a254bc67709f2 0x2a7618c8a998bd6 0x11f43ce4aa182aa)) (q (w 0xc6c4d3447d86ce 0x136462784dc934f 0x1e143a68e1a954b 0x1e52553c3670a4e) (w 0x29142c24aad8bd6 0x2ace168883c948b 0x247255bc86b1021 0x2adc3fe4ac98bd6))))) (q (q (q (q (w 0x24ec4ec8220956f 0x12742398452959b 0x11fc30a44538936 0x1e6418d89a70cb6) (w 0x1dcc528449b8dd6 0x1c6638c85de8c2b 0x13723b9c3dd15a5 0x352a480c1231202)) (q (w 0xd408346158c2a 0x2b460b08c44959f 0x147a569c3350cd1 0x4640a1451f82c6) (w 0x15cc1ab8e0e95ab 0x26646304adf8c9e 0x202a572c80f155a 0x203c4018809154e))) (q (q (w 0x2fbc3d84ae78bd6 0x2abc4204aeb901a 0x210c4268849108e 0x25a64b4887095df) (w 0x20044068aa91025 0x33a43254af19016 0x1f8c25988f895e7 0x1b3c3e488031026)) (q (w 0x9b45798c6b0a72 0x3a2c07180eb04f2 0x2b9c4004af5856a 0x16fc2de85bb15cf) (w 0x3ac13c8af515ef 0x1eb257ac2b51d16 0x161c33147ad8966 0x161e26e84df1396)))) (q (q (q (w 0xc0c3348db90ccd 0xc8433445878b0e 0x159c39383031556 0xc86299854d0b92) (w 0x1f2c3bf83130fd1 0x202440689670f0a 0x161c2f58321101e 0x95429c8af515ee)) (q (w 0xad415c827704f2 0x3a2c01380eb01c6 0x14ce11d89de8643 0x2b9a190c321100d) (w 0x1fa62e685878b96 0x1fec2e380eb04f2 0xc8615a8e8b0642 0x3a042a7823b0bc1))) (q (q (w 0x277e2f58517194a 0x2bd6325860715c9 0x16ec2e284cf13bd 0x1e744b8891715ea) (w 0x200a4efc5eb0ce2 0x201440787c9127a 0x277c2de85c9099e 0xc8407185390bd6)) (q (w 0x33c15a8e8b01d6 0x24f6403825504f2 0x21dc42a8aa710e5 0x396c3f58e2893bf) (w 0x8c411783010cd2 0x153c2ed85e10b22 0x1024516890d194a 0x1dfc48b8aef13be))))))) (q (q (q (q (q (q (w 0x19c43c2879d12e2 0x17342e5880d1012 0x24f43fd85c70b82 0xae412a85eb0a72) (w 0x3ac07182b51982 0xc8613c83211d16 0x1f8c27789a314c9 0x24f6402880d1026)) (q (w 0x32aa4efc3671411 0x80c0f543e187c2 0x1fa43fd4a09813e 0x268c4b885dd0476) (w 0x3ac40688130ce2 0x193c2a78e8b0bd6 0x4b23f4c2b504f2 0x36d42e74a6596c2))) (q (q (w 0x2bbe1998bdc954f 0x15a42b381771556 0x17345734b0b9b32 0x9e43f48b0b154e) (w 0x9c07582b904da 0xae674582b50642 0x1fea3f4c3dd130d 0xae615c85c71b8e)) (q (w 0x20344c3ca0b0bc1 0x153c28c84030572 0x17ac15a83210c9e 0x9e474580eb15ee) (w 0xe1c56142b9856a 0x259c2df85f715ce 0x202455689990b76 0x95432785650ad6)))) (q (q (q (w 0x203c15a82b90006 0x1943f8432184f2 0x52e0a58d2080cb 0x2fda2b2c5eb0f39) (w 0x15ae2f58875082e 0x15aa505ce8110e9 0x16426f456b9552 0x193a553c2b9024a)) (q (w 0x1c441038177037e 0x9b40928601154e 0x180615a82b90006 0x1c462f583131151) (w 0x11b2275c4eb0d39 0x172c6494aa78902 0x1804325864f154e 0xc07782b504f2))) (q (q (w 0x18063fd82770572 0x39c15a82790b0d 0x161e3fd85c70c02 0x266430389570be9) (w 0x203c4188aad0c96 0x10ec073811d1006 0x9e412a84cb0a72 0x180615a82b90006)) (q (w 0x16c40bb8b3715c9 0x181c136827904aa 0x2b922d8c2b50c96 0x9542d8835b0ace) (w 0x193c32586250c0e 0x2b2a2b3c2b504f2 0x19a42b38b230b52 0x9b432586250c9e))))) (q (q (q (q (w 0x52c3254567856a 0x8542b485ce8297 0xad432783210b0e 0x201c267893c8b53) (w 0x179443184fc8b63 0x13f6367880715e6 0x13f408e806b0295 0x9b413c85a902ee)) (q (w 0x180415a83210572 0xd643a5406b8ace 0x2b7c0b885710b72 0xc3402e8b290b86) (w 0x159c327806b03d2 0xc8415a82b904f2 0x52e11d889280d7 0x7a42708cf11651))) (q (q (w 0x8ec4d985911346 0x20343f188130656 0x192c67483210b0e 0xad413c826d0572) (w 0x121408e8dbe89c3 0xad43258d2109c2 0x295c5fe44e18572 0x1384334832103d2)) (q (w 0x1a3227ec2b900d6 0x17ac2a786eb0eda 0x159e534864f13b2 0x159c077839914b1) (w 0x13f41868125154e 0x199c33486250b22 0xae4001827704f2 0x1ac1908587056a)))) (q (q (q (w 0x1d0c674406b89c2 0x13742e78b370c96 0x2a9c325439995ba 0x153c30385b089c3) (w 0x1ac18183990c9e 0xae41908587042a 0xad4325827904da 0x2b7c0b8833e89fb)) (q (w 0xc8403584fd0b86 0x2ca227ec2b504da 0x173c1ad85678772 0x19842d4cb370ae2) (w 0x9e427e87430c4a 0x161c10a83210572 0x192c03583030602 0x203227ec2b50c9e))) (q (q (w 0x1a2c40345b18f96 0x201c5f8880d1002 0x173c3f484388b73 0x53c6548067014a) (w 0x15a40e281bf0b72 0x1aa432785710a9e 0x9b41cc84fd066a 0x85403583010606)) (q (w 0xad415c83210b0e 0xe6626581c584f2 0x20146a584ef1241 0x181c40687e31026) (w 0xe6451085eb0c96 0x33a426e8d210626 0x161c0e2826d0c96 0xc0c13c82b50642)))))) (q (q (q (q (q (w 0x16a432741c580d6 0x1d0c68d864b0cc2 0x1ac1808303038a 0xad413c8587042a) (w 0x201a035c3210572 0x4744a641c597e2 0xae60a7843b1952 0x21d2190c9d91151)) (q (w 0x32a21ccc7b71992 0xc8227ec14f0136 0x4946ba43218102 0x95457a45878006) (w 0x9e415a85c90b8a 0x15b4327406b80d6 0xb0c5a38d9e8adb 0x9e40bb82e906ea))) (q (q (w 0x221bac06b04da 0x9c44e845a999be 0x1806241846a8b73 0x6561748195160d) (w 0x1a2e38088eb1019 0x1582346c40d07e9 0x26240bb46cf8726 0x24a43ca4743836a)) (q (w 0x1ede08681448e97 0x20c62e488cd1975 0x27fa490c06b0585 0x398a014c029004e) (w 0x80466f493d8042 0x8043a14957937e 0x1e6c40947439402 0xd2c37c88050fc6)))) (q (q (q (w 0x354450746f98bd6 0x1c4df80b912ae 0xb143a18b528f37 0x1d3a3a1c279057e) (w 0x1d0c12889910a92 0x9e4002879b058a 0x255e634852e8f37 0x262613c82c50a92)) (q (w 0x2b2209ac4b30269 0x237c4c8c9d90b1a 0x135c2c785cf0802 0xebc17584a71af2) (w 0xc141998331041e 0x29e43a182c70f36 0x24f401487fb141e 0x17fc15081770336))) (q (q (w 0x9e416282bf036a 0x237c17589909367 0x135c3348401075e 0x29e41638d790242) (w 0x24f40148279141e 0x352461b85cf091e 0x66c0bb89b319fe 0xb140da87430f36)) (q (w 0x9e415f85ff0542 0x34543a741b58ff6 0x32444c48ce5036a 0x1f2409a8802836b) (w 0x276440987e3100e 0x135c20088df025a 0xa449e80eb1be2 0x14bc507827914f2))))) (q (q (q (q (w 0x2409286f8826b 0xb1c175858d026a 0x1fec2978a531816 0x20042e685c50b92) (w 0x4340b883130f36 0xccc13c83311b7a 0x1b040cf46f982ea 0x5cc1518daf13ee)) (q (w 0x1b063cd8008833f 0x1b0409289571af1 0x201a360c2790f36 0x163c2e78401025a) (w 0x127c330816d1156 0x255c50785ff135e 0x17402a833f06fe 0x339437c85eb023a))) (q (q (w 0x1b041828279033e 0x19863cd8009036a 0x2c1c174816d100d 0x27640ad86c902f2) (w 0x127c20088df025a 0x35e20adc5eb01de 0x5dc0ad80e70b0e 0x1fec2e78a0f14f2)) (q (w 0x17c51a81e50a5e 0x28040e4800900ae 0x1be4189879b0cc2 0x9e40cf8ce5036a) (w 0x126442f415b9a2a 0x321434589330e5e 0x163420082e9025a 0x181c09084d702ee)))) (q (q (q (w 0x17fc53c8d79087e 0x1724297889f141e 0x9e43fd88010b8a 0x24f401480030f36) (w 0xa746488d07058e 0x56c68380e301d6 0x33c67283130df2 0x1624334415b836a)) (q (w 0xba43d38d51187e 0x1cc413c817302e2 0x3544687419f99fe 0x35e2179c9e705e6) (w 0x172409a852f0242 0x3ac071879b04f2 0x35241028c231002 0x67c17982e502ee))) (q (q (w 0x341c0718c910ff6 0x2d4c3988cff0b52 0x9e467281b502b6 0x56e34586b8826b) (w 0x16320cfcaaf1015 0x2024407819f19b2 0x1e143bf868b1006 0x138a0dac5eb0d72)) (q (w 0x21a42fb83a3087e 0x21fc55785271176 0x24743bf823b110e 0x16fc12a85eb0f0a) (w 0x203c0e485c90b8a 0xbcc50f885a85e7 0x1632179c5bf0bd6 0x80c179814f0292))))))))) (q (q (q (q (q (q (q (q (w 0x16fc12a81b5061a 0xb1c17585c90b8a 0x36cc58241b5826a 0x161e1758ace85e7) (w 0x1e322c4c1751819 0x16242db45ff8962 0x12c4289466197fa 0x1be649082bc8d83)) (q (w 0x8e44438a890f79 0x115426e472f8476 0x64c17382ba8e9f 0xba437c485f81c6) (w 0x1cc42d4489f8326 0x117c2a5852e8b53 0x8ec71f454b91e2 0x24ce47587fa9243))) (q (q (w 0x17f24abc33515c1 0xd6463145fd8c36 0x23b633b88ec9313 0x2c6a4c8c2e31421) (w 0x1a0c6a549b38cf2 0x27463408a46937f 0x2c24f3c68114c1 0x256c2f240b18cfa)) (q (w 0xf6634083d88bcb 0x1420b3c16714a9 0xd5c26940518cfa 0x256e05f84a289a7) (w 0x16ca30ac6850c29 0x19d446d45b38cc2 0x19d633b88f88cc3 0x237233bc6831569)))) (q (q (q (w 0xd5c01d46838cf6 0x176634285d88077 0x72342c2310e5d 0x17ac190401d8cfe) (w 0xd362f5834c8643 0x2362058c6350161 0x18d4028467b8cf6 0x19fe05b895a80a3)) (q (w 0x243233cc679134d 0x10d401d46818d02 0x10d607185868077 0x5422c3c3a31139) (w 0x4dc0664151824a 0x15a45848666819b 0xb443fe41378c36 0x186e11989c08ad3))) (q (q (w 0x23a2397c1910011 0x1154628431f863e 0x20245b78962913b 0x23664018811101a) (w 0x1fea46dc6831011 0x2a5c3e3418f831e 0xf0a3e3c7cf1cb6 0x18ec0bb43c387ba)) (q (w 0x4ac027814c87bb 0x38ac0a3404f825e 0x1ffc14788128257 0x227c0bb428f900a) (w 0x118c13e860491bb 0x18160d98a5e84fb 0x4ba470c3a111c1 0x71434e405580aa))))) (q (q (q (q (w 0x52421d48e9900e 0x228c5d448f9829e 0x228e4aa887510f2 0x206a486c5691021) (w 0xb4444849559566 0x33cc408495b904e 0x1e1445889a79012 0x1ec416a806293ef)) (q (w 0x1ff440887c9101a 0x375a031c8071012 0x83c53342d58e02 0xb444d94a119b0e) (w 0x246048880c9443 0x154433b428f851e 0x203411d890d1022 0x291e4038809099e))) (q (q (w 0x51a060c0e10181 0xd9c24b404f809e 0xac4372849c892f 0x13de27b80088dcb) (w 0x117c52583c10065 0x33408440339d32 0x10d407182eb006a 0xfc41e687c0819b)) (q (w 0x145c2038d5a87e3 0x7c40ed44358a26 0x117e17d82f90092 0x144e3e482df1021) (w 0x15ba3e0c2c719c2 0x4ca2b7c7e30632 0x7ac67f41338722 0x33dc4014a598e62)))) (q (q (q (w 0xcd42c64a5f8962 0x170454285b694c3 0x171c29c858d0cd2 0x337c0814a6794c2) (w 0x27da534c3350186 0x71c30382c705de 0x28f44068667181e 0x172c0418c330322)) (q (w 0x171c53480090b82 0x17ac21d833515d2 0x299c6db80370492 0x23ba0c8c14f02e2) (w 0x13d42858b711aca 0x24fc37b89db0692 0x2ab437586130c22 0x20342f5880b0f46))) (q (q (w 0xbbc40885c10b8e 0x42c4fbc813058e 0x10ec0618807006e 0x5040854a3d829e) (w 0x27dc51e8c2d0136 0x201c01b81910626 0x5060a782490876 0x20c17e822d0619)) (q (w 0xd14459422d900e 0x1cba4fbc81313ee 0x27dc08581c70186 0x1734406843906ae) (w 0x100c1f280670b82 0x202c11680a30136 0x201c21d81410b8e 0x53c12480370322)))))) (q (q (q (q (q (w 0x132c29c41419b6e 0x6446db843a8323 0x6440b98140838f 0x240178cac8283) (w 0x8b60a78273052a 0x201440586cd1921 0xc2418581c90242 0x204c2f589a3045a)) (q (w 0x5044a38ae90b8e 0x8b62e08191038e 0x1bbc2e08d0d0421 0x5dc0ef806d0426) (w 0x53c574822d0492 0x71c0a089470b8e 0x8b60618ad48427 0x34e4493802f0215))) (q (q (w 0x199c063829b0542 0xbc5aa4295928e 0x2421cc0830543 0xa5412481770dde) (w 0x71c4a3821315d2 0x5060a781910282 0x2ab20e3c0911151 0x295436f4213927e)) (q (w 0x1bbe66287fa852b 0x15542a98cb71115 0x1cbe2f085df0aa2 0x19c24fbcc23101d) (w 0x299e4688a3d8bd6 0xfca534c3190fc5 0x149c52e4a798752 0x164c5fa4a8586ce)))) (q (q (q (w 0x42414f81029513 0x2aa65468802853f 0xf9a559c1d311a5 0x18bc53d4ab580b2) (w 0x71a561c35506ae 0x28a442641c78bd6 0x1f4a420c8411086 0x17ac429886d0532)) (q (w 0x21362068a128533 0xfa455687331551 0x284c6d988409427 0x2a9c25182550bd6) (w 0x2f145918b4f0c0e 0xc24035830d021a 0x21061998669040a 0x49417984f71555))) (q (q (w 0x2d3c57786251082 0xc345e285af1646 0xbce1998669040a 0x2bbc50d85c915c9) (w 0x1bd412a8b230c0e 0xccc33482050612 0x21fa27bcb4f05e6 0x223c4348887155e)) (q (w 0x8ec2ef484190b6 0x20542ef884090b7 0x17ac2e783e9084e 0x122c14c48158806) (w 0x20542e48c891b6e 0x1e144588aad1332 0xa662f5867112e2 0x181c14c85cb15c9))))) (q (q (q (q (w 0x81418482550b22 0xccc33485af1646 0x2d3c17985190c5e 0x1a2a14cc4f702ea) (w 0x1ae44088d2505be 0xe1c2e587fb0bd6 0x336c52584a107fa 0x146428e814f0532)) (q (w 0x5d417986f51586 0xc242d78b23169e 0xa661998669040a 0x219c4298a8510c9) (w 0x81433442f390da 0x816199829919fe 0x21e21fec2eb1ac1 0x55c3ef87c31b6e))) (q (q (w 0x2c5a0aac15302aa 0x3654347448b8bd2 0x13de16482cd1766 0x18be0e8807906a5) (w 0x15fa3e1c0d71a99 0x14fa1e5c3cb07aa 0x233240ac1b1034e 0x1c3a420cd871246)) (q (w 0x229c46186f70552 0x214e18d81d30dd6 0x20d2433c90b0c95 0x2092434c8370a4e) (w 0x12c43e7490b984a 0x284e0e988e49247 0x3702514c71d07ed 0xd4c3c2857d0e9a)))) (q (q (q (w 0x2aa61b38a7f07ee 0x1c12420ca111081 0x1114669804906d6 0xfdc1e5838b089e) (w 0x29e450b85270a06 0x19c43b0871b0752 0x357a1c5c79d0e6a 0x13a44c243f785d6)) (q (w 0x7f435a83ac888b 0xc9c3f74503879e 0x140c2c08527043e 0x8844618047034e) (w 0x19c43b086b91276 0xf4404a41a7851a 0x6bc54983ad0f76 0x1a544ca8717102a))) (q (q (w 0xc2412a85f7089a 0x69c0e4857d03aa 0x1e544cc867111a2 0x22a4189891d051a) (w 0x2e120d3c6df101e 0x7244ca8309089a 0x234429388bb102a 0x6be3ca89990ce2)) (q (w 0xc4c48e828d1012 0x69c401880f1152 0x131409088030dbe 0x87c0d7880e834f) (w 0x7240f581ef1006 0x22a41468313061a 0x24ec3fd82a7123a 0x1c20f5c5eb0d72))))))) (q (q (q (q (q (q (w 0x53c36f84dd0c02 0x137c1d183b303d6 0x2c2f582a7034e 0x1fec2e485650d4a) (w 0x31541f481350b9a 0x171440585cd0ff6 0x4d42ab84d880e3 0x3a7c43741a787d2)) (q (w 0x29ea0f5c89110ea 0x21c21d6c429083a 0x1bac3c587cf1306 0xb1c0cb893287a3) (w 0x38c01781070056 0x10ec0f583d1190a 0x181c4e5848518d6 0x109c2018085075a))) (q (q (w 0x4d42e486b90e02 0x2aac46f83e90bd6 0x108c2e28429083a 0xeb41fc81a6875b) (w 0x69e20e84290b8a 0x12c408382eb1ca9 0x1f1c0ce80e3005e 0x1e6426c8cf90906)) (q (w 0x245c28b869d0dd6 0x19321d6c5eb0f3a 0xbc1758107090a 0x49c64b43d181c6) (w 0xf4464a8a0b1cb6 0x49e44f85731006 0x216c14681f50e5d 0x23ac757823b0f96)))) (q (q (q (w 0xac0bc81970ff6 0x7ac64280e3005e 0x1ae449d8701024e 0x19c43b086eb0eda) (w 0x1e7448b851708e2 0xf443eb41278bd6 0x12c4259854f1106 0x215c43f88851512)) (q (w 0xe8c1fc812710fa 0x108c0428517075a 0x1bac3b6879d122e 0x100c214842711be) (w 0xfa42f581350b92 0x21d442d8bc8824f 0x40a0f5c5eb082e 0x38c01783ad8192))) (q (q (w 0x49c0a785390876 0x1bac3b681eb11be 0x100c21484270bd6 0x2032093c5c5034e) (w 0xe8c3b08abb144a 0x137c051867104da 0x202c4b38813131e 0x2024090802f0282)) (q (w 0x53c2f58bfb1c8a 0x21cc4b483fe834f 0x257412781eb90ea 0x28c33881c90ec2) (w 0x21cc438802f1176 0x137c1d1851b0a72 0x172404285eb0242 0x4d4407814f0b8a))))) (q (q (q (q (w 0xbc05343f987d2 0x69c1fc858d16be 0x17142e48085029e 0x1c409383e9026a) (w 0x1fec16382d4834f 0x17342df82c30d72 0xbc01889070032 0x238c50442d58bd6)) (q (w 0xffe3c782c287f3 0x107603881270a31 0xc3447186030141 0x95428287cb0626) (w 0x2142e687fb131e 0x17ac2e487951332 0x282226c3e9026a 0xdd4354806d11c6))) (q (q (w 0x113444f85cd131e 0x241c37c444d810a 0xcc41fc81b50062 0x1fec4c783750d52) (w 0x2141f4889f0b9a 0x241c00c82c2836b 0xc4c18683f90062 0x141447587cb058e)) (q (w 0x17343fd898f04aa 0x266435c8701010a 0xc62f585c90f2a 0x1fec1fc8a2f0f95) (w 0x5840da803086eb 0x16fc1f48135089a 0x1c409385c50242 0xcac3f74031834e)))) (q (q (q (w 0x307c62141b5910a 0x6bc445888d0bfe 0x1e2c3b681eb033a 0x19c43b086eb0f32) (w 0x32e27c80ca833b 0x22243fa8877112e 0x100401383fe835f 0xa340ce81b483d7)) (q (w 0x6d61638912833b 0x64053851902d5 0x113600182c301c6 0xfa409a829907b9) (w 0xd6c24281068533 0xa640b58ac314f6 0x6c52980a704da 0xc2268193004a))) (q (q (w 0xecc2e483e9026a 0x2142df85cd03d6 0x3754083816a87bb 0x6c3258299014e) (w 0x227c37c8a53004a 0xfa409a8ba307ba 0x17341d985c90b8a 0x21409382c703d6)) (q (w 0x96001800500e2 0x1f2c0d783030339 0x367c12a850506ea 0x5ac071802b057e) (w 0x107401882d5014e 0x1e644cc8025034e 0x16fc37587950ff6 0xe8c1d981b50b9a)))))) (q (q (q (q (q (w 0x2c2f582c703d6 0x17241f481350b8a 0x140388085024e 0x375c5e440258006) (w 0xc42df86b90e02 0xc01285eb034e 0x1a2c3fd402b800a 0x1ae4012843b0b9a)) (q (w 0x2ff456940258bd6 0x2d7c2e280251776 0x16fc1f481350056 0x1c400281270a32) (w 0x347a012c0050006 0xae0018355073a 0x32a2018c997134d 0x276448e80718996))) (q (q (w 0x29e5e482c70bd6 0x41e0f5801f07fd 0x200c404819f1009 0x17ac3ca8999024f) (w 0x4d440780250b92 0x95453b419d87d2 0x16fc2e280a7033a 0x67615b87b0814f)) (q (w 0x67e43c8a8b10e9 0x67a0d3c3e90269 0x67e43c87d505be 0x223c0fb847f1d49) (w 0x3ab455e891d0c86 0x1ae438082df0c8a 0x1dbc1e986eb0f16 0x6be2f588110f9e)))) (q (q (q (w 0x310c2ec84111601 0x1f7c3ed84e50f96 0x1dbc1e981af0fa6 0x1bac3b6819f0f9e) (w 0x321429c80250bd6 0x1f5c16f85d8833f 0x67c441887f10e2 0x10520cfc539190a)) (q (w 0x1e341b183d50c16 0x140411d86831886 0x1a0c0de8c42835f 0x1f6c25a84ad0476) (w 0x19ec40641b58fa2 0x6ba0dec4b705be 0x6f43e987db036a 0x200c40788091022))) (q (q (w 0x1db43c5819f0a0e 0x17ac2b286eb0e5a 0xfa43fd80a70116 0x67e2df8025034e) (w 0x94a0d3c0850885 0x67c2df80e30c0a 0x6bc0ff8cf0835f 0x22a41638313020e)) (q (w 0x1ae43808231069e 0x5840a785eb004a 0x67c05385bf034e 0xf846b78106835f) (w 0x834101830c836b 0x37c40d7809f036a 0x16fc01281a702c2 0x67c0538085005e))))) (q (q (q (q (w 0x204411d88da833f 0x67c20181a7901a 0x17342e487fb0b7e 0x237c2b983d0833f) (w 0x17141fc84290846 0xe04017889f010a 0x38c17580031386 0x4a40b08dec835f)) (q (w 0xccc312830d11be 0x5dc2df8d9f0c96 0x1be415f826d035e 0x38c01782eb1a0e) (w 0x9400180050702 0x67c44f80a7010a 0xf1c1ef86688253 0xccc31288df0802))) (q (q (w 0x17142df8d9f0c96 0x244c05380850006 0x1be46848d07004a 0x960cf889f14a6) (w 0x16fc053c5eb02b5 0x6443fd8025058e 0x962e685c90252 0x1e92094c2ff1025)) (q (w 0x31fc327415b9cce 0x67a0d7cd1d033f 0xbac1fb819306aa 0xf1c06684dc833f) (w 0x6bc083819f06b6 0xa6c4188c390c3a 0x16fc15f864b190e 0xfdc0cd81930b8a)))) (q (q (q (w 0xc00280e305d6 0x56a066c5cd004a 0x41e08687ff0636 0x20e441b823b01a9) (w 0x20fa06ac74b05f6 0x43408380d502b6 0xa6c015883109ba 0x193c3258c7f190e)) (q (w 0x17143fd80250bd6 0x294c12a8cc10b7e 0x21ea015c5c90b9a 0x3564198875116a) (w 0x8ec0a589b31071 0x17ac35c891d0e02 0xb1c05387fa820f 0x14e42df85cd0056))) (q (q (w 0x8ec094402b819a 0x38fc3ee8892814f 0x3cc3854129814e 0x164c278832902de) (w 0x1f2c1ec82d71076 0x20fc41b8e850476 0x4a441c88350f9a 0x41c37580d50eda)) (q (w 0xaf464c8255119a 0x5cc0d1819305d2 0x17242df85390056 0x1fec01285eb0b8a) (w 0x204a015c0cd0b9a 0x1465840cd9366 0x4a62e68816820f 0x18a448e82c71ce5)))))))) (q (q (q (q (q (q (q (w 0x147434d814f0c3a 0x107c2f5835b14ca 0x942e485190832 0x109c094414b891e) (w 0x4a62df814b0a32 0xae094848f0055 0x237a094c2e31c01 0x52e036809d075a)) (q (w 0x4a40a58b3902ed 0x32a4042802f0876 0xe82042c0e3029e 0x14e201ac377006a) (w 0x2d3c19d4085810a 0x2e43a1414b8cce 0x9e45078d79017a 0x64e73a84a682b7))) (q (q (w 0x267a0cfc4cb0875 0x175c33c41af84aa 0x21ba0dac2ff0d3a 0x18820dec23b11ee) (w 0x19620f5c3130e62 0x1c34308878108f2 0x1e6437b834914fa 0x1db42ee855b0dd6)) (q (w 0x24644f341ff8dd6 0x1fac406420391d6 0xf5c40642539026 0x100c28c839884f3) (w 0x243c2188c168533 0x6de0db8a4e8537 0x17b415bc7870935 0x2f6c2c087dd16e2)))) (q (q (q (w 0x1a7c44a87610b26 0xb5618d87a30d72 0x177215bcb71056d 0x1f7416a85ed16f6) (w 0x1d844b88bdb0b02 0x11fc35c869f112a 0x19e41e9831b0f46 0xe4c54742d58b26)) (q (w 0x177416683d305aa 0x22544b8870f1166 0x1e8c23f86b90e02 0xb562c986790636) (w 0xcee2768441142d 0x24721b1c4b111d9 0x25216dc23505b6 0x1f3c07c84bb07b6))) (q (q (w 0x2563ce86a50d3a 0x216c1ca81b10dc1 0x3e63388971130e 0x2a5c51d86b10265) (w 0x4ce27c879d0cea 0x27443b8847901f1 0x1ea411c841307b2 0x1d5a07cc6eb0e72)) (q (w 0xdd60d883950c7a 0x239a1bbc4c10bb1 0x102454b438187aa 0xeb617582be8743) (w 0xf460ef82050b11 0x28ea1eac15709d5 0x2dc453e87a30522 0x12e414988ce8523))))) (q (q (q (q (w 0x23bc32081f70722 0x1bdc3c288b10696 0x66405843d78dd6 0x12dc00e4199832e) (w 0xe8c26f43d985be 0x111c2fb43db944a 0x1d9c343870704ba 0x17542d18ab90eca)) (q (w 0x11c00881fb035a 0x32d411288c3071e 0x19c446886b91276 0x29141e787951332) (w 0x18243d1425d8a4e 0x275c14d851887bb 0xfde53f873c8537 0xffe27284e70dad))) (q (q (w 0x1f5220acbe9101d 0x85c17c44199c8a 0x203a20ec2611796 0x3464333443191e2) (w 0x204443788068883 0x111e33e85168887 0x1bc2226c9f305f1 0x11c621f85250bde)) (q (w 0x203c4a785450c91 0x126e488880e890b 0x15fc50b86530ff1 0x17ac1d486710ec2) (w 0x1c1c5c383f6895b 0x76460086c506d6 0x1e143a683a9148a 0x108440744b58bd6)))) (q (q (q (w 0x12de60d880e8843 0x2434272c0911591 0x13ae03f87fa89cf 0x261a276c5eb0a6d) (w 0x333444344f98bd6 0x984164845e8a03 0x1fc519445f8356 0xa0e2f482828a07)) (q (w 0x18c2138c271101d 0x23ec40745058bd2 0x146e2fd880e8a0f 0xd221a7c5eb069d) (w 0x17a423643498bd6 0x145e2f5851688db 0x18fa29bc5eb0c89 0x17ac32045458bd6))) (q (q (w 0x115e22b880e8aaf 0x11aa22dc45b101d 0x17a4237446b8bd2 0x1196232880e88df) (w 0x203a231c463101d 0x17ac2ef45738bf2 0x168e2f585da8afb 0x17722edc5eb0cbd)) (q (w 0x17ac32d45dd8bd6 0x14562f585148bbf 0x203a288c5eb0a21 0x9ec40745ed8c3a) (w 0xd2e2f5834a84f7 0x203a2f0c5eb0bc1 0x17a44e545ef9282 0x14c62f485308bf3)))))) (q (q (q (q (q (w 0x1dba2fdc5e913d1 0x283c40745ff8bd6 0x181651a880e8c03 0x203a30ec5eb0ef5) (w 0x17a43ba462993fe 0x18f64c4880e8c63 0x1baa31fc5e91589 0x17ac3c046418bd6)) (q (w 0x19162f586b88c87 0x1e92324c5eb0f09 0x32bc40746598bd6 0x197e2f48afc8cb7) (w 0x2caa338c5eb16f9 0x17a457d46798bd2 0x1a2e5ad880e8cfb 0x2daa352c5eb1691))) (q (q (w 0x17ac5da46a98bd2 0x1ad65c4880e8d63 0x260235cc935101d 0x17a458846c58bd2) (w 0x1b864d7880e8daf 0x1c52375c5eb0f9d 0x2f0c40747058bd6 0x1c562f4897a8e0f)) (q (w 0x1fb2397c5e9179d 0x2efc407474b8bd6 0x1d962f587f88eaf 0x203a3b3c94f101d) (w 0x17ac34e476f99ee 0x18b62f4862c8d3b 0x203a3b8c5e919d5 0x1ddc40747759a0e)))) (q (q (q (w 0x1dee583880e8eef 0x2e523c0cce7101d 0x17a469347858bd2 0x1d263a4880e8f1b) (w 0x203a3c7c5eb10b9 0x281c40747959a92 0x1e962f58d3a8f3b 0x203a3ddc5eb114d)) (q (w 0x188c40747cd9b0e 0x1f3e531880e8c47 0x36923e8cd79101d 0x17a46cf47d38bd6) (w 0x1f5e2f588c28fab 0x9023edce07101d 0x17ac46242418bd6 0x1fae2f588d28fbf))) (q (q (w 0x37321afc5eb06bd 0x17ac46347ed8bd6 0x1fe62f588d68feb 0x397240bc5e91975) (w 0x17ac47748318bd2 0x1ea62f587a89077 0x5b2269c4d3101d 0x2d34407416d8bd6)) (q (w 0xdfe1bf880e90af 0x2e2a364c5eb0d91 0x17a455f485d8bd2 0x21de2f4897490df) (w 0x203a1d7c3af101d 0x944407487b9156 0x197632e880e84a3 0x203a1a9c5eb06a5))))) (q (q (q (q (w 0x1cc440748899d32 0x19be337880e8e63 0x203a13ac275101d 0x1cec407488f9c0a) (w 0x1bb62f586ec8e77 0x2732152c5eb0549 0x17a46cc48938bd6 0x229e500880e912f)) (q (w 0x2c12393c5e90e4d 0x17a44bb48a98bd2 0x22ee2f589609157 0x203a233c5e908cd) (w 0x17f440748c39342 0x23165ac880e8bfb 0x226a0acc5eb02b1 0x17ac3c4489b8bd2))) (q (q (w 0x11f62f5847c8f13 0x291238cc5eb0e31 0x2d4c40748c78bd6 0x1b362f586cc919b) (w 0x1b02467c5e91519 0x17a42d946c18bd6 0x4d609a880e8b67 0x13820cac195101d)) (q (w 0x17ac3e344e18bd2 0x4de09b880e8f8f 0x203a3a1c743101d 0x17ac57545a98b52) (w 0x1fa62f487e891a7 0x2b8a2b3c5e90acd 0x152c40748d78bd2 0x236e2f48ae48a97)))) (q (q (q (w 0x289a3cdc79b101d 0x24f440748e78bd6 0x23be2f48aa691db 0x203a18fc5eb063d) (w 0x17a42c440298052 0x23c65c1880e8b13 0x203a47bca11101d 0xcc40748fb9696)) (q (w 0x241e52c880e8067 0x2902488c5eb1475 0x17ac42649138bd6 0x24662f589b0909b) (w 0x203a48ec5eb134d 0x17ac21a47258e4a 0x24ce52f880e886b 0x203a474c5eb11d1))) (q (q (w 0x17ac317427d84fa 0x7ae0f5880e8c5f 0xb6a49acd97101d 0x17ac55942db8bd6) (w 0x25062f58a1e927b 0x6d21c5c5eb0715 0x17ac55441b58bd6 0xb562f582d4929f)) (q (w 0x41a0dec5eb0379 0x17ac01841078bd2 0x2106420880e8063 0x203a4b0cb7f101d) (w 0x17ac07c450f8a1e 0x216e2f5885a81f3 0x39ba0ffc5eb03fd 0x17a414049678bd2))))))) (q (q (q (q (q (w 0x219e433880e8503 0xada429c5eb10a5 0x17ac09942b78bd6 0x2562f580948267) (w 0xcea0adc15b101d 0x17a41e8433b8bd6 0xf562f583d487a3 0xf5a148c5eb0521)) (q (w 0x8ac40743d78bd6 0x248e2f589228457 0x203a12ec5eb04b9 0x17ac1fb429b8536) (w 0x11062f4844087ef 0x203a2f4c61f101d 0x1ecc4f045b98b72 0x187e2938cd28bd7))) (q (q (w 0x1d5e3ab89490619 0x1ece27789eb0ac9 0x155a407ce7109b9 0xb3c48849698c12) (w 0x28f42938d7292eb 0x20dc3a5883492ef 0x201c465857c92f7 0x25946394981901a)) (q (w 0x5224c1c8091016 0x32d2097cbc1025e 0x1b3c2ee49878aa2 0x38d440d46cf8afa) (w 0x35fa4c4c837106a 0x1e0c30c49a18822 0x26be5cf8d62934f 0x24624d8c2610c39)))) (q (q (q (w 0x1ac45b849cb84c2 0x27463958648939b 0xcf205dc0bb19f9 0xa74178433d840e) (w 0x164c1d4871885e3 0xed61da8cf88e33 0x1d263a4825109b9 0x389a4f0c2d10c85)) (q (w 0x1f0c3178257046a 0x21c43dd83491336 0x250c439884517aa 0x200c4f084b1105e) (w 0x1b9c49d8701054e 0x1ec343482f8c8a 0x1f0c0aa834b09ee 0x20a441e899b0c5e))) (q (q (w 0x1fdc445884f1106 0x1b9c49d8701054e 0x314441741558c8a 0x1fec0f7880302aa) (w 0x30843a48e710b82 0x378432d85bf0b76 0x373c5a786070626 0x16f42d78669054e)) (q (w 0x434456415591ee 0x262413087f90bea 0xa9c2a785c10ff6 0x19243bf874d0c0e) (w 0xc4c5a785bd0b76 0x5546e785af0cd2 0xd343dd86848beb 0x8e454c465b84c2))))) (q (q (w 0x1ab43fd865b0f6a 0x179c47e890f0b82 0x16ec32287010bea 0x2d3c18982070c4a) (w 0x16bc3348de11b9e 0x147441945f582aa 0x2554488814f02ae 0x22443e46258fca)) (q (w 0x98417c87bb1032 0x1914373869f0c4a 0xa9c2e085bb0ff6 0x18b419c83330626) (w 0x2262de81550bea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(14,1139477232084254752),(17,14429577351),(18,963884132261617799),(20,896319142465953906),(21,136903090692231),(22,7261870225915882372859095769604143),(24,113648325319807451179917368),(25,129207314866290),(26,8560226112736668622983),(29,8892249488366194991249),(30,896308694488260742),(31,435805674616520401644369838214),(39,65893393982526506971332754),(40,8486326528304707739745),(42,981886983751221391),(49,74962256289213461229142160),(50,916146356987535491015058538524),(52,1859630),(53,1121499123834839191),(56,1179681),(57,918831641232777354),(62,2877773149089082458118),(66,1008920128266493985),(67,113811198722191),(68,1139543211574140983),(72,16107307057),(73,113806366138407),(74,1010188391459731742437887123473),(75,8707786551777073176713),(83,1134969232464142368),(88,1035928528602734689),(89,1121530463741665480),(90,117659959230487),(93,1098993768202395762),(96,64987511238522682488291475),(98,64383048328715367900954771),(101,14020088508102268952605),(102,1441290423183540256),(106,76171182081785596146475040),(118,1121498024188764299),(120,117659959230615),(121,13577312604388663763017),(124,34156102444222802341134353),(128,120410281820299),(131,6863013050369096867955),(137,120410416308363),(138,2139948428184489377798),(147,111834272426527470155358258),(148,55315034689386229911437448),(149,76169189635252962353954964),(150,123709286916303),(151,65893393982526506971267210),(153,37782510801550379187413018),(154,102816619053134),(155,9335174025712856686706),(157,12766200854575686836250),(159,62871116281940435107168392),(160,102816082436129),(165,1139544858627047580),(168,986391134678147211),(172,30789479899153),(173,8338910223695779127410),(179,123708950913169),(182,9150666050926625734753),(183,222104838832168),(191,13208413748962376736809),(194,34759827421229969580310534),(196,16322417233370934451429382),(197,10847144907794660253719),(198,6125540256393235927987932551790632),(199,100616656707630),(200,1245217),(201,8486470643495065673878),(202,9187518983037898793074),(204,824254950284402785),(206,10201727009),(207,1277985),(211,1117024664418910255),(215,13651396827605965365330),(218,4612194978517769216032),(219,1035946125889773774),(220,1080992019110232231),(222,4464621025927287398432),(225,16712106153),(226,138553499271261),(227,131951059501088),(235,13355924648406880313355),(237,32038452888361113923944458),(243,129205167022126),(245,9297983257652658847805),(252,136351656902713),(255,309521583996839002460630941736),(257,34155733468823775514845216),(258,1139534413333717165),(264,76171182140358783877128334),(265,381),(271,6125540257300004097690147737665578),(277,9298276008673821450354),(278,56826413324833400894414988),(286,69291121041790809157195973726378098714),(288,136351656149024),(292,98967926202513),(296,124255217016946),(297,1135039054674198608),(302,2515303550009019421672902249234470),(308,36272091640008663909163026),(311,968375087236817043),(312,100617462112370),(314,6936818041063652671602),(316,72540161344825322423713809),(317,100617327632498),(318,1017931725836279922),(319,950361788171845811),(320,950359589014364275),(321,837768498751094899),(327,623994323392626701139043811360),(328,123617277250579845555224608),(330,1013423726350532641),(332,131955220938833),(333,1085493969134739570),(335,815239503753166984),(336,435807185773817442327222927495),(338,1053962173397303378),(347,309521281802300122541280624689),(348,1008909130801438753),(362,309521281765379585857793982512),(365,25841274978329),(368,36269877760486248263516184),(376,1116996623853338792),(377,59487983428382150590640564383324520527),(382,842258351462817825),(383,68723436552224),(399,14020088509751536082989),(400,72543186773015433035767840),(411,139100905865373),(413,4612167953621134778447),(414,1135011022429913265),(420,175925887434800),(421,175925887434784),(422,175925887369248),(423,175925618933792),(425,463901001343385614),(431,3579060206902842753046),(433,106390084357094681826557981),(436,103375480398456633684475911),(440,70726772642424976425877521),(441,827042477460455760500823244872),(442,4132543599405718667321),(443,4464621025925676662809),(446,127008023109782),(447,1139528917520367730),(448,37480722275687667310362664),(449,15348200029416728420384),(453,34760565381073707878440974),(460,1080987069696835665),(463,100949475365906288218857486),(464,4612194978516896579613),(470,1121496924475826326),(471,76171477238698530349047922),(472,15101198369),(474,1058466322714157213),(477,1121528264047263861),(481,1053962173599563979),(485,1630361895557537869),(488,9335065914029274144883),(490,53332421509149),(491,2454429082889463320893856151830560),(492,1139477232016949273),(493,109415867042651294770487394),(494,4612231017211802509372),(496,111611974221965),(504,6774587279018832520536411041497158),(505,1504246261309063182),(506,1504246261309030414),(507,481935193277063238),(508,579418808948415062281202778248),(509,1121514516997619865),(510,1121523313090437255),(511,1747449987975569480),(522,9335174026812032729202),(523,9298240005718076661856),(524,123155503128600),(525,132505379938511),(526,6369444173129812637842476311650351),(528,842266599142613106),(533,896306371543924372040243961903),(534,123709286916241),(536,1017933926738837618),(537,118210990121095),(538,123323420671523352985853984),(540,435807790716356108556700885127),(541,15033663521),(542,1080987070167130256),(544,626472622134709627167687671923),(545,1117015858796429344),(546,4612231007314721300560),(547,12987052816778656350240),(550,6368825186185023938097789209231366),(552,116010826260627),(553,846853145309220564801958363154),(555,118211795902578),(557,120410819158130),(559,6368961373794408245402899765927982),(561,118211661160562),(562,120410684416114),(563,69521278363136448215449715),(565,963886882650996851),(566,981901281160478835),(567,981902380672106611),(568,97863179329587),(574,463919145969901590),(578,9335174026259458310258),(579,1098995421160906905),(581,1135044011469906035),(583,118211393020039),(585,8301989711200071680152),(587,12618036865563303231567),(588,1540279456911474710),(589,1139547609016713330),(590,1540278906820018198),(594,118207566995527),(598,37783175096033157212422223),(602,1193230080741448620356065272052773300587347978),(603,118207567519858),(605,1837521980254421017),(607,264946674421302480245042307086),(609,36271058496239748084465688),(611,7932820613957418115208),(613,1843233),(615,131955220553809),(616,12765664863547799822362),(617,1121528264047370354),(618,1558295504352788506),(624,9187460449436949430387),(626,131951059468320),(627,1117024661198209056),(629,79724190720046),(630,1441214007192518703),(633,1837521980522823709),(635,117276946601783268303298598),(636,62129386946608),(637,563013731606028348),(638,8264934056631018258465),(639,56831271426894235342291427456484769871),(640,9150666053128802877545),(641,61057211016662830317445259),(642,1135041810500321395),(643,842271545871089778),(647,118211795402866),(648,1585320401323098192),(649,16644243513),(650,1585320401323032608),(651,1585320401054597152),(653,124808731189362),(655,123709018054809),(660,61479310120983581885907971940762877992),(664,15436898419),(665,13577366650333239574575),(667,1693419987324829752),(668,15033630753),(674,1693419988130267224),(675,1121523315238166681),(677,70730241089731879131857010),(683,1693419988130267192),(688,36271648864101102483046444),(690,428),(691,8707921661414691922035),(692,12214804537),(693,500937519657846371587328445181204653269039),(694,136905372401833),(695,1414216051008692274),(697,134704335839346),(702,1657386792527724592),(707,12323339334091253866566),(708,9334894774494520754291),(709,130305953980587),(710,10470228001),(716,136349643120727),(719,37783101318056363772248104),(720,61147003124512628533347499552801423432),(721,1657386792527921232),(723,8892389092256384262289),(724,6936818045460558168178),(726,1139543211104600252),(728,131945422250016),(729,72544293987523164351414387),(732,824258247879999602),(748,4464621025927824343072),(749,1711436585126035516),(750,1657386792527921200),(751,1711436585663037500),(752,1657386792259289136),(753,16912711741),(754,128657559011467),(756,136901345615986),(757,11142617126028152455182),(758,136905641074802),(759,1121497473829101682),(764,1103499570611110003),(765,1135044010866016371),(766,1139547610090717298),(767,53332488683552),(768,1017928977057505394),(769,8633859946850014077069),(770,8670811988389457387634),(778,34156139337725794039750688),(780,921139219441970303187357696050),(781,33853797224871843798065199),(782,30790016974870),(783,109412029908202684592807978),(784,138550948626493),(785,1139534962821079154),(787,139104932561077),(788,842273746773524594),(790,9335169526508390031475),(791,3800385095994014294027),(792,1139547061006008435),(793,8486488680436583743688),(795,120410282090635),(797,16980025523),(798,1139542662825287794),(799,981902930495455347),(800,413),(801,66528238829624),(802,432),(804,420),(812,32438948806682),(814,8523364138790316728434),(815,1040451375120064627),(816,563013732679901276),(823,6936818045460960821362),(824,7707625170669437038695704552898632),(825,563016481593065532),(826,563003285641101341),(827,4169432579003828797472),(828,1135044009322422387),(829,544997684231733304),(830,981902930294153331),(831,14429872275),(832,508960090113040416),(833,544997684231667760),(835,213856219643910),(836,37783101309053563100954672),(837,69520134538887693346340978),(838,12322933991431280402446),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,1135011021960085660),(845,1121530463741853896),(846,53332488618016),(847,3547451),(848,15533194368767754649647),(849,1121523314298642585),(850,4243215057748501389391),(851,8855473083357954695207),(852,981902930159935603),(855,155582103371782),(856,1441184319908610073),(857,216057524879400),(858,120407060537458),(859,220455571390504),(860,68312389450507019835555954),(861,3187043),(862,120410416038027),(863,162181455118376),(864,12987052816778924843040),(865,3186987),(866,569508639874179046496250413171),(868,2213825487468602114080),(870,486447589735653418),(871,7464223873909382567510261274902572),(872,1121528812528042168),(873,36573585112554983955726376),(874,3186995),(875,6863013045421294633075),(876,168776242905094),(877,1080965627274182828),(878,1914056233065988110),(879,10470162465),(880,9335174021861613166706),(882,26297162157928486757777430),(883,3547447),(884,1135011021960126620),(885,53332220182560),(886,50583642456090),(887,868398),(888,124258908258418),(889,13208332681418425950255),(890,136355885244595),(892,1121499123901980838),(896,3547457),(897,3187015),(898,2029358041783033077782),(899,1121520564580032626),(900,3318099),(901,222656742391880),(902,224306009833544),(903,1441220604195176496),(904,12683968544),(905,215418191484335433024773701642),(906,6899902034917157068915),(908,309519165923762285324668370958),(909,3481935),(910,3514703),(911,128657490829387),(912,27506272503542194532073478),(913,3187027),(914,139104932405362),(915,579422134970316159343226077299),(916,3383639),(917,3449175),(918,3514711),(919,569508639874179046496250486899),(920,846779546564911218),(921,3416411),(922,3514715),(923,563003285842886688),(925,9335110950026084720754),(926,12322906976431257542726),(927,7932924208295196278922),(928,931042139757982528365619109949),(929,842273745968218226),(933,517972787932479526),(934,3449191),(935,120410953392282),(939,6936818041062712983666),(941,124523824041332732282142752),(942,3416427),(943,68722698223645),(944,3481963),(946,63779392733266),(947,1139547610090455154),(949,126455515504777),(951,120410952753266),(952,9298239943588489093232),(953,7564079388915934544008),(954,842274297670066290),(955,1099002566443196530),(956,563016481593032760),(957,842274297670320242),(958,136904768422005),(959,3449203),(960,623996741834566266351730892914),(962,626472622134709627167352127603),(964,1441184320109936669),(966,626472622134709627167352168563),(967,32989308665882),(970,8670816494190054449266),(971,36573880323514957748928556),(973,102816619323506),(974,120410952876146),(975,508960090381549647),(976,827043686533867342118183862342),(977,563013732679901244),(978,409871001766641678),(979,8633923006042299809964),(980,30789479956497),(981,846853145309220565352855535686),(982,5608458770086332391440),(983,102816619585650),(985,4612167953620597448730),(987,720662261975318555),(989,481918149437308975),(991,1504253408134668358),(992,1117010917370249273),(993,11437373171306787553299),(995,76170222544830296958304288),(997,62126433886240),(998,139104932561010),(999,1121520564311597170),(1000,8338910223695174844530),(1001,931043344219167655751412285492),(1002,623997044287575753677247668339),(1003,26391433527334),(1005,968374537346556018),(1006,68723436568618),(1007,463901001410535438),(1012,1058460825155879027),(1013,32989308600346),(1014,34760565381070958293868591),(1018,36573843430029008950460454),(1020,517946946456313882),(1031,120410952908914),(1034,1612345298024603689),(1035,569508639911113083534869594227),(1038,1117005969499996217),(1039,9150593984536427307062),(1044,9150620988537844391975),(1048,6973707030560253460595),(1053,66527433523256),(1056,16980582514),(1062,1657386792527716369),(1065,4612167936026800947247),(1067,1017933924591100018),(1068,53330005327897),(1069,1657386792527724591),(1070,1139547061341495411),(1071,824256599686324359),(1072,1139540460647653546),(1073,1135030266030686301),(1075,9187577551273732784242),(1076,8634112156672665083962),(1077,66524144861216),(1079,7785363769252576936051),(1083,569518312461471699435135221875),(1085,9334894775044410531954),(1088,544988887400448032),(1092,120410953302130),(1095,9335174026808475754610),(1097,517964540790104090),(1098,28455182449),(1099,1044962120431878259),(1101,1103481976277581939),(1102,1085491219953017043),(1103,1121499123834757255),(1104,3383655),(1105,931005871798895180185370263648),(1106,9150621011629736509529),(1107,842273747041992818),(1108,70730241085246973819846771),(1109,6936818044912748806259),(1111,136349643186265),(1112,3449209),(1113,563012083009585200),(1114,563012079788089376),(1115,3383599),(1116,83022926962826),(1117,130868396936808676827742222),(1118,3088695),(1119,616564261504849560192244039702),(1120,563003285909995552),(1121,76473745587107379573063794),(1122,9335174030109628235890),(1123,58830449360938),(1124,255041945181199821217651351566),(1125,131951059804241),(1126,846779546565034098),(1127,104580717454789895864901658),(1128,3481959),(1129,13577884581332616077360),(1130,544997681010171936),(1131,6899902032168378056819),(1132,108208011521560239842902054),(1133,1053968764427460658),(1134,9187320822455069933703),(1135,116562259992721),(1136,584377824062593485283825647752),(1137,1053939631262097546),(1138,11142297321521979711530),(1139,63779392602162),(1140,1135030266030063648),(1141,1441214006924009504),(1142,842273745229897842),(1143,1103501769634365555),(1144,1121520566325100658),(1145,11142315338119512449038),(1146,11142887365099632590862),(1147,139104932438130),(1148,1008909680959914017),(1149,1139547607003398258),(1150,132505379938449),(1151,1396182408629731366),(1152,1053962721878720659),(1153,1135043461982617785),(1154,14020088512500382261301),(1155,70729097265501268822294642),(1156,118211527385238),(1157,8634112154473641828406),(1158,16644489273),(1160,4026990624),(1161,4169450593402606714912),(1162,7674750867052342616200),(1163,3514721),(1164,481917599077490714),(1165,851283145454321821),(1166,13873068562588793446456),(1167,3449143),(1168,8855491099951259574315),(1169,544988887064903712),(1170,120407060603014),(1171,102814874558598),(1172,3416379),(1173,120410416455834),(1174,3481903),(1175,891425033308082321392344514600),(1176,3383607),(1177,8080281956762583310425),(1178,139102516641906),(1179,8486326530506415587462),(1180,71333523232276441975726225),(1181,3547439),(1182,481918149437284378),(1183,3416445),(1184,62126165450784),(1186,6125438744705404038538038238920710),(1187,103916399558813),(1188,842269349062525062),(1189,120410953146515),(1190,5903665253400882323595),(1191,32342566095827116572925966),(1192,3383631),(1193,11142887295272188502030),(1194,1116994974383554617),(1195,1139531114798792861),(1196,8855486620552029077654),(1197,1117024661197946937),(1198,8080516178031825715357),(1199,117657945956491),(1200,8670956105778502656114),(1201,13208413754460270542886),(1202,128650578813027),(1203,1103484175300837491),(1204,13872514559911175979064),(1205,118211795427475),(1206,100616656593031),(1207,842274297670213779),(1208,3481969),(1209,3383659),(1210,32989040082969),(1211,517973337956999210),(1212,6494024117452704669832),(1213,70730646787462470421659686),(1214,932325396946477190),(1215,113809252556943),(1216,13577884625315765780528),(1217,109416420787241579843117103),(1218,544988887400505424),(1219,108203325485551235583762470),(1220,7261682063565781206096727329161263),(1221,98967926169768),(1222,4612231016110881308731),(1223,8633918497494601515146),(1224,100617461899411),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,138555109056627),(1228,3416435),(1229,11142315338119445266446),(1230,1117021357562339383),(1231,13651153631026661179442),(1232,4169401056007138213937),(1233,131957099831405),(1234,62871780292669494613074056),(1235,990463861641951598581708652594),(1236,11806461172968749006865),(1237,111225640025575111036100625),(1238,31131758528153741401669642),(1239,76473745406944700699820147),(1240,517946396499173398),(1241,1441220604195176480),(1242,9334894775044209459368),(1243,16980541501),(1244,16979501117),(1245,16643465271),(1246,102814740209692),(1247,1441214007192444960),(1248,33853797224871843798065196),(1249,6899911046515867697290),(1250,11585073225236054728730),(1251,5111635216467800335646038409986182),(1252,32644945066126123295170586),(1253,4243233054552609906714),(1254,123624471480742204001222681),(1255,16980082797),(1256,343),(1257,186372858675272),(1258,139104932995253),(1259,16175079631),(1260,131951059410991),(1261,14020088508102268911676),(1262,139104395559032),(1263,103367400792108542871592982),(1265,936862535234707471),(1266,8855274888140710928435),(1267,12987016787981637378080),(1270,15100780689),(1271,9187577553474702426318),(1272,16710967353),(1273,17833685210871661313736710),(1274,1135043461982617789),(1275,1139547610761625714),(1276,15100780697),(1277,55916988558237004380626976),(1278,164380478373928),(1281,136905372278937),(1282,101716906573991),(1286,851278746333962378),(1289,91277847448039477437923375),(1290,1932092074401251350),(1292,563003285842837578),(1293,1053962723422486732),(1294,1441220603993653277),(1296,11806479223651947700256),(1297,9002979499001490104468),(1298,13356005721448725102666),(1300,1932087675817869326),(1301,12765709902292852490266),(1302,12987016787981905813536),(1304,13577312604388730871887),(1307,12987052816778052313120),(1308,1035925232752582790),(1310,424),(1311,824251651682672790),(1313,72845344589573134576918664),(1315,614090803521236687585284579360),(1316,34456525915544702910005271),(1317,14430126215),(1318,34456636623030742931537938),(1319,1035946125889749192),(1320,13577312604388260962351),(1321,8486331036855090659496),(1322,123708950970513),(1323,15906644173),(1325,9187559539076058734792),(1326,13208413754460270772294),(1328,1139514622124163105),(1331,359),(1332,10469482555),(1333,1612416766616289350),(1334,100949475365906288218857546),(1335,98416425255046),(1336,127008023134415),(1337,59822521210098784730594229708680224808),(1338,11806425144171730042905),(1340,12322906976431257542670),(1341,1139544862251368652),(1342,224858516987944),(1344,195164521971718),(1345,132506251927697),(1346,886401642377635721902182555727),(1347,59847953079089831810809991),(1349,36574175471422334782791712),(1352,8634098644228005576842),(1354,1837521980254511180),(1355,563003285104230429),(1356,4026925088),(1357,139104597008541),(1358,32438814507037),(1359,1666466560019808338),(1360,32438814482449),(1361,824242854582960266),(1362,986403779598581906),(1366,416),(1367,111829881547431942942285874),(1368,16711614581),(1370,8707800064222940987531),(1371,136351656050720),(1372,37480832969660159670714408),(1373,132503232192657),(1376,114852565094406983399596124),(1379,118210789040281),(1380,3758489632),(1382,15975961310911032279054),(1384,7416298266895443984529),(1387,14429634631),(1388,1630361895557636173),(1389,198465338834984),(1398,63475173277808086433841299),(1400,111230473644551600941629537),(1404,13577366650333038387277),(1407,1666466566462398514),(1409,76471457997153916479946886),(1412,139100906021032),(1417,55616380669045303061651592),(1420,136901614207129),(1422,120410617389203),(1424,139104060137645),(1430,17531343052985563827470346),(1434,136904768413865),(1435,136904701305001),(1436,6752269527285920612497),(1437,9187239745015581425809),(1438,15101173963),(1440,56524071293056340049674378),(1441,1062978719843696715),(1442,842273747646120104),(1448,130306826453197),(1450,53199119357155448965939336),(1454,4206335084795594637352),(1456,1139547611030405333),(1459,13651153627726985224245),(1462,9335169523761154588851),(1463,126457662332999),(1464,224857711607857),(1466,6368958884011645846577117779017768),(1479,136904701190297),(1480,1842005786189193256),(1484,12618090910408166268950),(1485,11806479189566281744401),(1487,139104932520117),(1491,37783396502006285545832488),(1494,32038674276311596202786826),(1496,1441220608355901472),(1497,213308745850927),(1499,222104838873135),(1500,102816485294234),(1501,1139531114798727325),(1506,103366643761299),(1507,10403111055),(1508,1695790),(1509,11437499272096421175334),(1514,8486511180284925698087),(1517,11585118260682304167978),(1521,13208990287230585815110),(1522,8634058074443668545626),(1525,113259361722383),(1526,1657386792259280913),(1528,138553095626845),(1532,1441290429693100064),(1535,164378196393990),(1539,134155586650226),(1540,824256600088977543),(1550,968374537145409671),(1552,1974499),(1556,15100805201),(1558,96217066512527),(1559,1892458),(1560,6494042137350181625991),(1561,788223404620783751),(1562,139104932954226),(1565,120410080518283),(1566,129207314391179),(1568,13577348635934797389872),(1571,179773641162792),(1572,139104395690157),(1574,1974318),(1575,914332989407846546),(1576,16175079636),(1579,139104932995244),(1580,16980582581),(1581,139104932429992),(1582,134155586912370),(1586,11585037196439035723823),(1588,1925198),(1589,120410617634973),(1590,1925166),(1593,13355929156955920621615),(1597,981896331680506002),(1598,15570763896),(1601,1117015863091470423),(1602,1117015867252736089),(1603,134704335896755),(1609,1049465171444646094),(1617,1085491219280551951),(1619,9298167934925336166493),(1620,15033565217),(1622,6789217058629136621704),(1626,13208386729564038815782),(1628,108202698242195238399959087),(1632,101167351849095),(1633,309519165923789313519502458912),(1637,828762948898177171),(1643,9298276030114096889970),(1648,968375087236792473),(1650,1974350),(1654,126451555590243),(1655,9150404784419448447030),(1660,120410080764061),(1661,515037464498629473723766415502),(1662,134154512908402),(1664,846779546565165170),(1668,6899911046515666509959),(1673,1704032),(1674,1892430),(1682,118209782145048),(1684,115462278168666),(1686,120410617364555),(1691,11437499272096421175318),(1692,1139513522210095258),(1703,109412398870107956040917039),(1705,1824026575072108616),(1708,747805852612901954708832616486),(1709,1837537373954220104),(1710,36272091640024608841080881),(1713,6863017558368784269427),(1715,846779546430816403),(1719,101717107900569),(1723,34155733486838174024327200),(1726,123709286514833),(1728,15053088153034193207368),(1729,15101231311),(1732,13872496542763753201720),(1733,891425031574052344718489354278),(1734,11437526291494759424041),(1735,108211921663782136115421222),(1736,14020088509750865256508),(1742,72845455256526777952116878),(1747,13429788193594314154028),(1750,7261399777570449922909246547361830),(1751,103916131229862),(1755,15100747921),(1760,108202661326189092844003375),(1762,136902688047273),(1765,100615582834826),(1767,139104395681965),(1768,16712007737),(1773,3099395317540793491503),(1774,139104933027954),(1775,139104932528242),(1776,139104395567261),(1781,846779545893945483),(1783,9334831712004035788945),(1786,4612122918723365871656),(1788,7563885732483294199953),(1789,1121528812595151032),(1790,4787188471190629277661340588286092),(1791,7859033637662647066764),(1796,6789217058629136621718),(1801,26297014516404308202872842),(1804,13872496536165609562167),(1806,8855491110951476633678),(1807,596750271213293410276974141580),(1810,111829881506892948957519927),(1814,124259109585010),(1815,435803256654173686345998860422),(1816,936862535504150543),(1818,108203104088588605979025455),(1819,93698613726899766747914287),(1848,120410953375858),(1852,8486484144393913065499),(1855,940872213253382008009491488797),(1860,1892398),(1861,842273747645841542),(1864,9298167937122211668057),(1873,36574323099411523991601192),(1879,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5566248339033d 0x186219cc7890fc5 0x1a5c3c1875914e6 0x17d616482cd0d6e) (w 0x2444312c3130cd1 0x7bc32885d10bea 0x1dfc3a681550b5e 0x8d46d6465b8c92)) (q (w 0x196c59088688d0b 0x196e2dd86350b5e 0x2c844aa83131221 0x2022356c5af0c5a) (w 0x55415386ad0cb6 0x1fbc18c87f88cb7 0x2f942fa46ad9cf2 0x2714168810f0b76))) (q (q (w 0x19442e883190f12 0x1a7c380815503de 0x19243bf874d0c8a 0x2246f0865b0d5a) (w 0x1ed629387f08e93 0x199430385bb00c9 0x1ed42fa40658b5e 0xc4c48885bb05a2)) (q (w 0x1dfc356874900ca 0x196c13086490e9a 0x5540f786510ba2 0x21b2032c0891bc2) (w 0x16f4032410f821e 0x43e08787f680cb 0x37742facc2110cd 0x43c16889108cb7)))) (q (q (q (w 0x55404482a70cb6 0x22617a80651bc2 0x16ec49e899d1221 0x2240aa85c10ff6) (w 0x377417a85f48113 0x22603282a70112 0xa9c6e789551221 0x196a044c08902aa)) (q (w 0xa9c04489f70666 0x16bc31280650b5e 0xab40c582aa80cb 0x93403680a48113) (w 0x556258867a821f 0x1fba0c5c10d0285 0x1e72126c87102ae 0xab635c8431016e))) (q (q (w 0xac42d7c6e70c89 0x17d63d687b88b83 0xd22312c2d10695 0x276a32dc6450e02) (w 0x164c4bb46658426 0x1ae60fa81dc8d5b 0x41a3a4c4030b45 0x268434e410781d6)) (q (w 0x28f411c86dc8f5b 0x1ed603a897f0f62 0x2b323dcc97d1951 0x232c16b80951722) (w 0x564322832105b6 0x57c11c80750b7e 0x1fec0048d250f62 0x25600f80b9010e))))) (q (q (q (q (w 0xa34111817d05c1 0x1ea454c81f3125a 0x3bc3da80f7147a 0x1d44048051012a) (w 0x1fec11c801f054e 0x1ec40af80b9010e 0xac2cc40518b92 0x257a043c0091b96)) (q (w 0x1f8c24c808713f2 0x8e43248aa10e56 0x2e421f80cf0ff6 0x2563d887ff1006) (w 0xfa409a811308dd 0x3bc2e6809481df 0x2566e581670172 0x192c27085ed08d1))) (q (q (w 0x5660408401077a 0x2d84326854f04a5 0x100c21488df0902 0x1cac24e835d02b2) (w 0x10fc2e2880b0c92 0x1b4421e41599006 0x9e4409417d86b2 0x5f4235841b1bbe)) (q (w 0x32a43d880b90806 0x232c6ef828e82fb 0x10042df83bd09c2 0x1cac24e835d02fa) (w 0x32a42e2880b0c92 0x2044175815900a2 0x10fc06788070162 0x3bc3ff80e31006)))) (q (q (q (w 0x14604a80b91b96 0x21c04ac9d10931 0x10fc067805112be 0x252028c8030172) (w 0x21e40188110962 0x17240284095900e 0xb1c325851280a3 0x109c0ce80911592)) (q (w 0x360c24089d70a32 0xdda077c05101ce 0x203405988110a26 0x39c29c88071a4a) (w 0x14407783570902 0x8ec5e440b38b7e 0xad43b34159901a 0x1fec45a88131bbe))) (q (q (w 0x17240b6852f0b9a 0x1ffc2df880d091e 0x17c02e846d114e 0x14e440383bd077e) (w 0x2405980e701de 0x17e02880b9091e 0x202c56482d701f1 0x201c69287b10b8a)) (q (w 0x203407380ef0a72 0x17343fd85bf02b2 0x237c20040ef80a2 0x17c07780818102) (w 0x123c24f80090166 0x20e2028c0b900a2 0x1740a2405f9282 0x28542b2405380a6)))))) (q (q (q (q (q (w 0x2ce0b0894c80bb 0x276428c84030d05 0x16fc6db87fb101a 0x3c440888090b9a) (w 0x53c27340ef80a2 0x3be2e480ee81f3 0x147424080fd0c95 0x3c40778519025a)) (q (w 0x3a4444c40ef80a2 0x5f60778ca882b3 0x9e641484b117a9 0x1cb43738499055e) (w 0x1a6c16385650c8a 0x108c24184810216 0x42a147c43f11be 0xc8624182b58db6))) (q (q (w 0x3c400c814f0569 0xd21bbc0b901ea 0xd60638177037e 0x824190835b06ee) (w 0x27405183b300e6 0x1ff40be828f0802 0x3c440180cf029e 0x7c01380190006)) (q (w 0x16fc07780b901ea 0x1442e485cd0ff6 0x82401a835a82fb 0x27405183b300e6) (w 0xc24188df0802 0xd600f8019004e 0x27405182090569 0x172414787fc80e7)))) (q (q (q (w 0x1cc2e687fb0b7e 0x3c440180cf006a 0x2e407a801f0032 0x1442df85cd01de) (w 0x1a64106809e806b 0x1ce188830d0dd2 0x1cc40884b101a9 0x181c04388a280e7)) (q (w 0xfe43fd807314f6 0x1cb424c86410f16 0x1ce401843f0aca 0x12144c786210b61) (w 0x1cc32585f90ae6 0xc20084d70766 0x17343fd85bf0b8a 0x1a6c04a40738b92))) (q (q (w 0x1cc46f84230902 0x33c01a80fd02c2 0x9c00c80f1087e 0x3bc05c80f5003e) (w 0x5f402885c90b7e 0x21042bc88be8033 0x13e43b6854f1302 0x204c32080870fae)) (q (w 0x1ec420989d91166 0x20240c1880d100e 0x1fec00c87fd1016 0x3bc2e685c90b7e) (w 0x14421f80cf0b8a 0x10f407c851c8033 0x171434d83c70802 0xc1ac83570b92))))) (q (q (q (q (w 0x14407a801f004e 0x2e400c84690902 0x9e4158401f8b7e 0x1cb43738499103e) (w 0x38b42b2864504aa 0x171434d87fb0a5e 0xd5c40185cd0b92 0x120400f81670b7e)) (q (w 0x3c400c846908de 0x14405c843f019e 0x7e05c88b88033 0x60c013c54f117d) (w 0x276440484f90a4e 0x202c3fe8063101a 0x237c3fd800901ca 0x7c20085cd0806))) (q (q (w 0x2e421f80cf0b92 0x16fc2e28e7100a2 0x7e00c849f08aa 0x149c0c180271021) (w 0x276440489ab09f2 0x1ec4403880d1196 0x19043b687fd1016 0x2042e687fb0b92)) (q (w 0x10fc06785bf003e 0x39c422a849f00a2 0x204a00fc5c50032 0x15fc30389a314f6) (w 0x25943ae85bf0eca 0x17244058809155a 0x39c400f83a30766 0x662e28019087e)))) (q (q (q (w 0x7e5f886611025 0x9e40885691239 0x19043c5852f0ece 0x7e405880d003e) (w 0xd612a80930561 0x1b9c40380cf003e 0x643fe88090c8a 0x301a00fc0510b8a)) (q (w 0x181c3fe80cf006a 0x1914373852f003e 0x7e2e280511012 0x153c163864d1021) (w 0x60c71a82af130e 0x7c47785cd0ff6 0x202c05c80cf101a 0x19243a686450dce))) (q (q (w 0x6402887fd1012 0x28f200cc5bf0b8a 0x172400c401f925a 0x53c029843a8033) (w 0x27643418810806b 0x172434d8809101a 0x109c09684250902 0x1fec28c8403083e)) (q (w 0x250200cc0190b9a 0x296a029c80d121a 0x18e05c846906ae 0x23d2039c22f0ff5) (w 0x2063fd8beb13b2 0x3572043c2471271 0x19944888a9908fe 0x2441a640938f46))))))) (q (q (q (q (q (q (w 0x27e0a08ca8812b 0x5d41728d090df1 0x29c400c837c8173 0x3be0f98bac81ab) (w 0x2372078c5490c51 0xcb46b340b98172 0x3e648d827481eb 0x244207ec42d0a31)) (q (w 0x6ec0e0809b033a 0x1dd40bb82c705ce 0xcb4198892711da 0x34041898139027a) (w 0x4e61238c30825b 0x4f629e84a50bed 0x2d020b3c4050a29 0x6720bec1e903c6))) (q (q (w 0x312104c58d13da 0xd143d640c588b2 0x8ec11a8ab8841b 0x54c3c441fb83f6) (w 0x1ec03c868682a7 0x9e62c58630848f 0x111a147c3330619 0x248c40842b58962)) (q (w 0xd5e25985168643 0x14241ff838d07ed 0xdf66658d6286ef 0x58c26381c10209) (w 0x6ac5ba41c18186 0x1c0434f834d0696 0xece3ac855e8357 0x221c00fc01f11e5)))) (q (q (q (w 0x38425143bf8ff6 0x100c11880a4878f 0xffe293888687f3 0x1c00281191605) (w 0x107e23180c08837 0x1f2a096c12d114d 0x321c138814b0c42 0xc40685c9126e)) (q (w 0x67c02883e9026a 0x16fc2e687fb023e 0x204c11c82fe80a3 0x2a920a5c7b10ffe) (w 0x1af40288007023e 0x1b12028c3e9026a 0x1442e480070006 0xef426c80190226))) (q (q (w 0x288444540518b9a 0x44e4468825106e 0x201c3f18a971025 0xdb4006845284e3) (w 0x200c34789f30e46 0x97c0fb872d046e 0xd4c3eb82ad0512 0x272c32c893d0aca)) (q (w 0x1ffc40681d30306 0x13143fe880b1012 0x1042e285bf0a5e 0x4342e687fb00a2) (w 0x1462e486bd024a 0x258a11bc27d0559 0x1dc110427d95ae 0x299c65a42898472))))) (q (q (q (q (w 0x1dd42d482be855b 0xb7434743bd8f5e 0x2ec454c8ac90652 0x75a212c6410dee) (w 0x12417d41d78756 0xd0c17c404985f2 0x191448f869f1a6e 0x25da17dc2610c92)) (q (w 0x142c44943ab84ba 0xcac0998a98884f 0xd9c51485648267 0x111e4f28826887b) (w 0x130a229c0e70a25 0x153c63e4459872a 0x2b2427c875b058e 0xe542b044698c82))) (q (q (w 0xd341a789e7051a 0x11a2237c6f70e72 0xf3434e4481899e 0x159438e840507e6) (w 0x15f40fe846e879b 0xbc14f44858bc2 0x2f542e0448f81ca 0x12962888806893f)) (q (w 0x7e439801f1065 0x37205dc4630175 0x26a06ec0010d56 0x2452231c0a307ca) (w 0x1b41ad817706f6 0x8c04e437b80de 0x32a226bc14f005e 0x53c26b84d98a42)))) (q (q (q (w 0x1426290853889af 0x142226bc14f09ae 0x3241bd4509829e 0xbc24781090206) (w 0x142407285231952 0x10ea1bdc14f09ae 0xdee0a7837b0a42 0x64226bc9ed0b19)) (q (w 0x2032284c071005e 0xc2409740318062 0x1fa42c7876f0a36 0x19a440988b31016) (w 0x1dcc52584030006 0x262c11883e307ca 0x4240dd8177040e 0x10cc1ad8463091e))) (q (q (w 0x32447e880d0046 0x14e428480e50206 0x53c654837b0876 0xc4c1ee40238996) (w 0x30f408f880b0292 0x32a421d814f00ce 0x118408d84da81cb 0xdee61d8008825f)) (q (w 0x4be21d8023025e 0xf8e21d84611639 0x9240d988970b9d 0x26c47e839d072e) (w 0xd6c0bb8039013a 0x203c06380c91bde 0x47c1e08059076e 0x24033803500a2)))))) (q (q (q (q (q (w 0x8c0a783e31026 0x4bc654843b0a72 0x524063833c8367 0x26c1cec0670166) (w 0xedc6ff835b0072 0x14e40a7806700b2 0xede3288ca90876 0x3040a382970255)) (q (w 0xedc00480c308c2 0x10ec29c8023029e 0x4bc0d989250ca2 0x30626580230876) (w 0x24ec1fa83f90445 0x4ae2b286450e3a 0x414081803705e1 0x1fe41a189b0825f))) (q (q (w 0xd741fb8c2e8367 0xe1c40288010806 0xbc606083970046 0x6ca1dbc4570941) (w 0x53c25380cf0f6e 0x23f41f1c0c9076e 0x19c29c8ac70ffa 0x1ca1f2cca90876)) (q (w 0x16c32d84ed0462 0x13c0a2831300aa 0x27ca1fac6410dee 0x1fec0d483170302) (w 0x8c412484f90692 0x170c0d341a98082 0x1fc53c87fb1016 0x3ec0d4809b00ea)))) (q (q (q (w 0x53c40683f5018e 0x19c40287ff0a72 0x190437b8ca90876 0x5e430e85650e3a) (w 0x33c40882d1055e 0x100c32286e70ffa 0x3b465641a99002 0x68204cc2490132)) (q (w 0x135411783a9185e 0x3ec0a2810d00b6 0x1fc04c809b006e 0x19c4008539029e) (w 0x116202dcca90876 0x13e4252859d08f6 0x71452884fb0476 0x16c3fd8807101a))) (q (q (w 0x18d442088130636 0x1ce43b687350352 0x100c24486410aca 0x2b1c07b8801100a) (w 0x8c00483e50a72 0x18fc21f84a70ffe 0x30417884cb0942 0x8c004806707c6)) (q (w 0x1ff43ff8ca90876 0x132c29c82f1158e 0x16c07084a680b7 0x16e265853905e2) (w 0x19b42438019025d 0x26342c886071026 0x142c25e85a31b12 0x190441d876d0f16))))) (q (q (q (q (w 0x20440b6890d0aa2 0x14e40648ca9029e 0x66404880d0876 0x204c18d83bb09f5) (w 0x2014011801916c2 0x108c46f880701aa 0x30465487ff0852 0x66265805b0806)) (q (w 0xec202dc14f09b1 0x2c4403407f8032 0x3b633f89368133 0x2034076802d0ff9) (w 0x30c08282c70b7e 0x8c0a787b901c2 0x1d3432286e70876 0x1fec40488110c92))) (q (q (w 0x60c5e584b6805b 0x3b408287fd058e 0x8c0a780e10186 0x2643fe40ed8ff6) (w 0x28440582311426 0x3b400480670b8a 0x1b9c2e687fb005a 0x8c0a786451276)) (q (w 0x1ffc21d801900b6 0x64403f88091022 0x16e61687fa805b 0x17ca076c5bb1019) (w 0x1ff4130817f1d46 0x29741ae8361158e 0x1d3429385950b2e 0x149c1d4857f0c92)))) (q (q (q (w 0x68603f8806825f 0x1fec0d08409034d 0x202c01688010b8e 0x1d744088805025e) (w 0x20044048aad1332 0x30401681910ffe 0x74c626412f901a 0x20142dd880b0c3e)) (q (w 0x20044048aad0eba 0xb406087ff025e 0x68607084b6825f 0x1540bb8def0739) (w 0x29404e829f0376 0x129c1c3839b0212 0x19c0608019029e 0xb40c881a10012))) (q (q (w 0x32a4097819f0046 0x1d43ef87fa8353 0x29404e82310492 0x8be03380c701f6) (w 0x201421f81c50dd9 0xdc01c8337149e 0x5340868055013a 0x39c3fe822f028a)) (q (w 0x202400480670352 0x64011814f1952 0x4bc0d080c1033e 0x53c291802d0322) (w 0x324c327402d8032 0x1ff44d882c709c2 0x8c43b80cf01ce 0x128c5688466825f)))))))) (q (q (q (q (q (q (q (w 0x4bc07080c312d6 0x4be29c8ca90876 0x128c1ad80bd1bf1 0x2f607080c312d6) (w 0x129c477835d17c5 0xcdc19e41a98946 0x3ec325804f0546 0x19243a681a901fe)) (q (w 0x28440580370a4e 0x1ee403385c5134a 0x4bc35480bd0012 0x2024654843b0046) (w 0x53c29087ff0a72 0x4be0608019005a 0x82c064809706b5 0xe740bb814d18f6))) (q (q (w 0x28401b8039067a 0x243dc8067134a 0x32a421d8539029e 0xcf402a80a0812f) (w 0x6a6033804f0166 0x53c073822f0ff9 0x27402a839c853f 0xe1c1cd82f1814a)) (q (w 0x19c0d4829f094e 0x17a40d08009012e 0x304011812f1082 0x14e44048ca90876) (w 0xb40a780190a42 0x25e03382f0805b 0x3840a78ad10179 0xf426340bd8186)))) (q (q (q (w 0x2f465481c1094e 0x67c0708023029e 0x2f612487fa807b 0x53425180c908d9) (w 0x1fe40d98313019e 0x3ec251412f829e 0x32419b846d012e 0x4bc08680b30292)) (q (w 0x53c5c785470ffa 0x19c3ff80190182 0x10ec011803d0012 0x2ce016807f1952) (w 0x34dc088801301b9 0x984168812f11fe 0x1ffc07b84890ffa 0xf400480670082))) (q (q (w 0x1b9c654843b0046 0x1fc06088050c8a 0xa7419b81a88027 0x11b40648105009e) (w 0x53c0738b390946 0x32a421d80190182 0x8c01e807f0012 0x2cc009881081bb)) (q (w 0x288c1db401381ba 0x272412587fa8167 0xd6c1f385910422 0xa8c14e81050166) (w 0x202c19b81770752 0x170c01b8039040e 0x154189809d0142 0x51401a804f021a))))) (q (q (q (q (w 0x20143ff8019029e 0xb406a88010182 0x8c01e800900ce 0x4c03f8ca90876) (w 0x7c20484be8027 0x170c127880b077e 0x92403a83370ff6 0x29404e80970462)) (q (w 0x1ffc00c814f01f6 0x35440080c1100a 0xf40048067005a 0x4c0638ca90046) (w 0x42200fc07f0876 0xd601b80a50376 0xcf41078ab50141 0xd6c01a833702ee))) (q (q (w 0x53c00f84a706f2 0x24033802d0032 0x31c6548023007a 0x1fc21d80130192) (w 0xd6c1058dfc803f 0x28401b803902ee 0x7c47c8055013a 0x19c00980c70192)) (q (w 0x1fc21d8ca90012 0x640608023029e 0x203a009c191007a 0x66009843b0242) (w 0x53c08e80670291 0x30c20f401f8026 0x8c00485070232 0xb621d85390026)))) (q (q (q (w 0xb408e81e90621 0xaaa01ec0130876 0x1f7c32286e7068e 0x1fec03a88090306) (w 0x19c28180610b86 0x2862027cca90876 0x170c250849f087e 0x1fec4848397019e)) (q (w 0x1641ad85c7013a 0x95402783a30772 0x204c0bb8037007a 0x7c19a8331065a) (w 0x644028539029e 0x1ff40f48ca900ce 0x10ec016811d0c0a 0x32415c401f8026))) (q (q (w 0x4c29c801f007b 0x202200fc43b005a 0xd6c3ef88e106f2 0x2941f38231037e) (w 0x1fec09687fd029e 0xae406480750a06 0xcc41968177006e 0x19c08e806111f2)) (q (w 0x14e4009843b005a 0x8ec38c404f9952 0x20342da804f0806 0x1fec00f880b100a) (w 0xcc440080750a06 0x1ee447c83351026 0x64003802300c2 0x32a40168067023a)))))) (q (q (q (q (q (w 0x292003c43b0026 0xdc00388fd049e 0xcc419680c902ee 0x14e40a788f90572) (w 0xb40338013023a 0x50a003cca90876 0x204a027c0c7065a 0xc4c19a81c50d12)) (q (w 0x93c201880d11f2 0xdc4bc809d0462 0x640f0805702ee 0x19c027801f1016) (w 0x10ec016811d1952 0x1560a780130a72 0x6ec46f80c90215 0xdc04e809b0786))) (q (q (w 0x5dc198814880c3 0x154003805900c2 0x474033801f009e 0x4c0a78019005a) (w 0x1e654843b0a72 0x8b4004811d1bd5 0x8c0a7806d0662 0x32a421d85390026)) (q (w 0x7e18680128033 0x177a016c24f1485 0x202c2b385910426 0x204202ac60907ba) (w 0x203400380550386 0x5dc29c8037005a 0x53c21d8ca90032 0x1560738b38805b)))) (q (q (q (w 0x204c1ac85050059 0xf4282402d800e 0xf621d83350a72 0xde401a822f1011) (w 0x3241ad87fd072e 0xcd401680550572 0x640bb801f0626 0x10ec08e804f1952)) (q (w 0xd60a780130a72 0x201432f84e91145 0x18d430480e50ce6 0x1932030c80d000e) (w 0x18440882ef0ae2 0xd401d86410f16 0xf415c80c906b6 0xcd44098055005a))) (q (q (w 0x1c654801f0626 0x10ec08e804f02ee 0x640a780130a72 0xcd44598812800f) (w 0x93c201880d11f2 0x25e4405809d0462 0xdc00381e900ae 0x53c08e804f02ee)) (q (w 0x32a421d85390026 0xdc08140078032 0x384061804f02ee 0x53c00380090232) (w 0x10ec29c80130046 0x312003c0191952 0xdc1ad817704e6 0x46407080c315a2))))) (q (q (q (q (w 0x19c0378009098e 0x10ec6548019000e 0x4c011814f0a72 0x6444fc8294800f) (w 0x132c0034013829e 0x14340fb85da800f 0x1c2c2d185dd02de 0x663088af9174e)) (q (w 0x10444c286530b45 0xb4c16585450032 0x20ec49f876d0f16 0x662588aad0c82) (w 0x13dc0e582a905f1 0xd0c45d82470d1e 0x24ec1a382cd0592 0x3c008874a803f))) (q (q (w 0x460ef87fa801f 0x1ec2011c52514d5 0xc6c4ba402d909a 0xac412a8470806b) (w 0x87a01bc1831b82 0xc5c1a6403b862e 0x3e41988274807b 0x15622d88f0809f)) (q (w 0x202440086a51009 0x274c3d540579006 0x1c6c3df84f1080e 0x28f42ff86eb0e56) (w 0xd0422f40618c92 0x25e1768e0880ff 0x203204dc11901e9 0x276408890d0bb2)))) (q (q (q (w 0x286423868110fd 0x552052c4110dd5 0x1092059c811121a 0x112425640c19766) (w 0x259440288131016 0x1fc4d940c59006 0x24a432086f705fe 0xc6c049407f955a)) (q (w 0x3762a880188193 0x204c0e2831b0cc9 0x396267827081c3 0x9ec06f811b15d9) (w 0x22207ac00908ca 0x8cc0d540898d7e 0x3ee540852c81f3 0x88a081c2550555))) (q (q (w 0x54a082c2251242 0x3e417f410b85be 0x35440140f98c8a 0x11bc2f040d58962) (w 0x13d428a41118812 0x12ec21a4119880a 0x46416b86970237 0x1b470f8d9c823b)) (q (w 0x1db4088406d82c2 0xc5412180888223 0xf40884089862e 0xc8c5b8403d8dee) (w 0x224312412f89e6 0x50e2f280088113 0x59a0a2ce710d6a 0x5bc34b870b09e6))))))) (q (q (q (q (q (q (w 0x41c05841498646 0x21bc0bc827c820f 0x12e42d0414d8946 0x10243408a2d146e) (w 0x59e13289ac82a7 0xdba083c1070ff5 0x235404441a1988e 0x208c130886b05a2)) (q (w 0x247c32086f710fe 0x166c2c040898c92 0x369c46341a9839e 0x1e1c30c82f70b02) (w 0xc5418b86970ed2 0xab20d5c6490efe 0x2b240d581ad034a 0xe020d2c5271222))) (q (q (w 0x31042f081b383fa 0x154416c82dd0682 0x6fe2c887488377 0x7061e585950b45) (w 0x181c33181bf0a31 0x1bf445889711b12 0x6fe2a8834b0df6 0x70e33487410ccd)) (q (w 0x2c20e7c1651af9 0xf7c53d41df81d6 0x70e18981c283c3 0x7de34b87870fa5) (w 0x2a62041c0830ff5 0xf4c2d041fd8652 0x90c1a7420b86a2 0xb94137420f859a)))) (q (q (q (w 0x3a607484b68423 0x50a080c11f0201 0x84e73880330ede 0x2a6210fc7dd1109) (w 0x8b6320876d090a 0x1a6c117c43f153d 0x2d443314249949e 0x17dc303843f14f6)) (q (w 0x17b4325424b8be6 0x103c105869c849f 0x29625e80a48417 0x37600380dd1005) (w 0x96e12d831d0f75 0x1bb2132c6ad0755 0x13a407983a70e42 0x19043b685931456))) (q (q (w 0x2652079c5650e6a 0x98c12c826506da 0x2624158897b0aaa 0x20dc40d88350306) (w 0x996324874d123e 0x82e320876d0415 0x1bca137c00d00f9 0x260c293818304ba)) (q (w 0x1d74324874d1012 0xfc212ec1d3155a 0x12ac2048a2d06ce 0x133c1904271895e) (w 0x133c0e2869c84e7 0x9f623083c684eb 0xe7c257800f0309 0x181c21f89ef1006))))) (q (q (q (q (w 0x75c56c85f30bee 0x9843408a2d12ca 0x1ffc4008809101a 0x1dfc2b289170e3a) (w 0x616556875d0c92 0x1c7c1bb870306e5 0xa562b2871d100a 0x3ec06c803700b9)) (q (w 0xd9c6e0862f0f86 0x191437385750306 0x313a14ec6490e9a 0x203c444814504fa) (w 0x248c45789331006 0x231a0a2c8110d02 0xfac1b387450a56 0x12c436080611aa6))) (q (q (w 0x159448b8a371246 0x18639b8060853f 0x17f2151c4cf0885 0x231a13fc76704fe) (w 0x1dfc2fb843f1a5a 0x33c09e42b98c92 0x1b9c4b282611a6e 0x19243bf874d0c8a)) (q (w 0xbb62c88b4285af 0x1fea040c5cb0101 0x7943fd4197832e 0x8a611487fa83cb) (w 0x1fea177c2150b9d 0x8543454227844e 0xbde10a86c485e3 0x1cba18ec7150ff5)))) (q (q (q (w 0x30cc3fd4321842a 0xcde60487fa865b 0x294a19ecc1d0ff5 0x85440b434d842a) (w 0xd6610a8a3886a3 0x263a1b0c2150ed5 0x854301436f842a 0xde639f87fa86e7)) (q (w 0x1fea1c0c9c30ff5 0x8543d34387938e 0xe6e10a8900872f 0x1fea1cec21511c5) (w 0x5043fd415182a2 0xe7e10a89068283 0x64a1d3c4390ff5 0xf443fd4193842a))) (q (q (w 0x8ae11587fa8763 0x17aa1dbc87b0ff5 0x6643fd4215842a 0xee64a487fa8333) (w 0x1fea1ddc7570ff5 0x27c3fd4087810e 0x13e02787fa813f 0x200a09cc1390ff5)) (q (w 0x37440943bf800e 0x23c046822281bb 0x23e14e8c68811b 0x6a418f89970a55) (w 0x30bc2c9890502de 0x15743cc8d530e8a 0x6432087610ab6 0x14d4400879f112a)))))) (q (q (q (q (q (w 0x20442588813101a 0xa4c0b74019877e 0x1894105870b047e 0x12f41a7820f0aae) (w 0x1bdc3c583bf0972 0x154432081550cf6 0xa9c4868651101a 0x15d440388111012)) (q (w 0x13fc23a849682ab 0x245c4f38511077e 0x1e2c3c889510e52 0x552105c5510a6e) (w 0x37448841558b76 0x3b43ff88130636 0x2044404890d02aa 0x7da06ec2a7100e))) (q (q (w 0x1e2c121823f062a 0xb44320886b1222 0x7de3e1801e82ab 0xa4e19482330cb5) (w 0x139418c89ed0fc5 0x24342dd829d9222 0xc7e3ff80dd054e 0x2d41e1c9f9033d)) (q (w 0xa9c32286e7055e 0x31b418f80070306 0x3741538809121a 0x192c57f8c9281bb) (w 0x17a447d431f8c9e 0x43426f43c7911e 0xf4618987cc8797 0x25e04b8b3b02ed)))) (q (q (q (w 0xac43e180d91289 0x11407743d38306 0x3be41a87df11ca 0x98418b83d30a51) (w 0x83c4a0828d01de 0x190437b823b0f96 0x1dfc32286e71276 0xb1c6ef43d38c92)) (q (w 0x6cc2ee43df9282 0x19446e8854f09f2 0xa3411d86410eda 0x1bdc3e5820f1282) (w 0x36434341b38c82 0xb1c18f88030f86 0x2f2c15884f70c5e 0x20e4353884b088e))) (q (q (w 0x24ec15381b310fe 0x19243bf86450dce 0x31b42ba85c51082 0x38dc40441b381ba) (w 0x7740548bfe87c7 0xabc022800d03e6 0x1f7c4728bcb0556 0x5ec29441dd8306)) (q (w 0x98418b8bcb062a 0x8ec27681dd106a 0xbe40e5852887cb 0x8ec0ee84ec87cf) (w 0x29441768a6c83bb 0xac2176c833105a 0x9843e181cb0e26 0x77416682c905da))))) (q (q (q (q (w 0x1f7c47280450392 0x8ec29885750306 0xb3416483e685db 0x20d413083e50686) (w 0x37431a857505da 0x2f2a176c3bf0ca2 0x20e4353884b03ee 0x1db437b82a705da)) (q (w 0x1a7c373893b0c82 0x1dfc2b2871d0c8a 0x6cc1df8c6d0c92 0x370440041f78b8a) (w 0xbb61df86490e9a 0x9340ae83c70831 0x105429282ed10e2 0x17140fb80dd054e))) (q (q (w 0x1f220aecc6d0366 0x6ce18c87e313f2 0xb1c40185c5063d 0x18d42ba894107a6) (w 0x374324877f0ca2 0x31b43ff8261101a 0x83c16480ee83ef 0x20e402f823b0f96)) (q (w 0x191449d86410dee 0xac4006868681df 0x1a3c0c187df0f86 0x12417c81cb0a52) (w 0xf941a182cd0592 0x3613083bf0476 0x21040ae84cb03ed 0x153c3be40dd81ba)))) (q (q (q (w 0xd7421f854111ce 0xac406784a70946 0x19243a686450dce 0x15d403f881282bb) (w 0x203203fc7ff01ba 0x3bc06e80a7814e 0x200a03fc57500fe 0xf4c0c180ef82ba)) (q (w 0x250445a82c7110a 0x20020aec2610c6a 0x60c2e287c3003e 0xefc40487ff07c6) (w 0x191434f86e700fe 0x124343401f98da 0x13dc15887c301b2 0x72e13a880680ff))) (q (q (w 0x31b40fbc0a70ffd 0x36dc3e440dd81ba 0x204c18d8035012a 0x202404787fe806b) (w 0x31b406e83bf003e 0x23e05482ae803f 0x7a06ec24f1bf5 0x18cc1ad401f8b76)) (q (w 0x19462b424d8916 0x364357811685db 0x18743c7804901ae 0x121a08bc6450d3e) (w 0x27217cc5ed08b6 0xc7e40888070962 0x27440343e39006 0x1a7c20e870e813b))))))))) (q (q (q (q (q (q (q (q (w 0xf9e18d87010dce 0x60606c81810561 0x1e8200fc5c3003d 0xe3638b870d071a) (w 0x2034401855105ad 0x20243ff890d063e 0xb5e00f82a71022 0x7c40381851015)) (q (w 0x45a0c2cbc905ae 0x203418d82d5068e 0x17cc71286090c1e 0x984324877f0a4e) (w 0x92c40942d5877e 0x4c4712880505aa 0x1ffc21d852704c2 0x6141df880b1012))) (q (q (w 0x61600f86490efe 0x222c424815310f9 0x1db439c8873110e 0x7c40541538c82) (w 0x21fa16bcced05ab 0xb5c12543eb87fe 0x98400f86490efe 0xc6c04a424b8ffe)) (q (w 0x1bdc01a40959026 0x92c3ff81850c82 0x200c354869a806b 0x92e2f98aaf0c0e) (w 0xfcc2eb87110cd9 0x113c30384b5008a 0x1c742fb85f308ee 0x187c324877f0aca)))) (q (q (q (w 0x15fc2ca85970b22 0xb5e556875d0752 0x20142b7816514a9 0x20121f8c2a709ce) (w 0xb5429383f10496 0x1dfc322869f1012 0x98401a81850c92 0x243414e424b8ffe)) (q (w 0x984093429d854e 0xa744f786490efe 0x17dc2f9843f0c0e 0x1dfc130880b19da) (w 0xd43ff824b0c92 0x61201ac01f030a 0x269a01ac0350996 0x6164ca86b704c6))) (q (q (w 0x41475781f3001e 0x15442aa89bf0592 0x20dc41c805f0306 0xa9c41a88691312) (w 0x191449d86410dee 0x7c324877f0e9a 0xb1c077405f806a 0x21f41f283d30306)) (q (w 0x1b9c32086f7110e 0xd402f877f04c2 0x7c322893b0c92 0x221c46a888b0c6a) (w 0x2f2a077c01f006a 0x1eec0c18a130682 0x273c367424b84c2 0x21fc044823b1282))))) (q (q (q (q (w 0xc4c18a83170496 0x17c13080ef0f76 0x24ec320876d054e 0x194401a86450dce) (w 0x17dc145876480bf 0x35c7578495132a 0x60c379855501b2 0x262441b883904ca)) (q (w 0x24ec153883510d2 0x19243bf874d0c8a 0x772044c035003e 0x221c43e800d05a2) (w 0x1b9c49d86410dee 0x19243bf86450d3e 0x2243288035003e 0x2022006c05f077e))) (q (q (w 0xefc044800d0496 0x1914373893b00be 0x1004416400d806a 0xe8c1f7840300ea) (w 0x2894299810506ba 0x20e441f81830de6 0x1db441a8869106e 0x1d34322893b0c82)) (q (w 0x7c556875d0c92 0x44a02fc00d006a 0x1bdc153888702ba 0x3401a801f0c82) (w 0x92c10f408980be 0xefa077c26103a6 0xf9c18d818300fe 0x3bc446887d0112)))) (q (q (q (w 0xd4006805f04c2 0x191449d86e70d3e 0xd6744800d803e 0x3202fc3951ab5) (w 0xf4400407f8b92 0x14d411d807f100e 0xd402986350c82 0x20343ff82a7001a)) (q (w 0x1f2c53a81b2801b 0x1ffc40686410dee 0x1b3a006c035001a 0x11aa01ec5930652) (w 0x13740a384830186 0x35c0bd899280ff 0xbec7578315062e 0x74c4e587bb0086))) (q (q (w 0x60449d880b12a6 0x7c32286e704c2 0x1ffc406823b077e 0x189a006c00d006a) (w 0xa9c3b3827f052e 0x164461a4035801a 0x2302044c3d10c2a 0xb343cc8df50ce2)) (q (w 0x1f2c3208411081e 0x235411d88b31282 0x103c0ff40c38b26 0x10342bd83f281df) (w 0x1de144884d00ee 0x2024408855102a9 0x203400686510ffe 0x44e23f8796820b)))))) (q (q (q (q (q (w 0xefc40380b31011 0x203408282a70167 0x2ce059880c820b 0x133c10681450529) (w 0x12e418a8ac91002 0x243440880a501aa 0xc7c405809d0482 0x14d43ff801f100e)) (q (w 0x203400682a7020a 0x3567448104813b 0x31cc23f85d31309 0x1aec3c1852b0c2e) (w 0xc5418b868f0d6e 0x12c4276855d0c86 0x201c408890d1c32 0x1e2c37b83bf054e))) (q (q (w 0x354556875d0c82 0x41429a86510ffe 0x7c04e880b001a 0x3a24297409d901a) (w 0x27400f80d5806a 0x20340448800820b 0xaa43eb4089900e 0x319412b81fb0692)) (q (w 0x16441e789f70626 0x1bdc34f875d18e6 0x19043228aad118e 0x1494082880b03a6) (w 0x7c328809d006a 0x33201ac7ff001a 0x1ffc32086f71376 0x2ca066c035013b)))) (q (q (q (w 0x1724059c0cd054e 0x41400c8806820b 0x33401a87ff0166 0x61c1b285408033) (w 0x11342cf85d510fa 0xadc06484f103b6 0x191434f81b5047e 0xc6c17f86490e9a)) (q (w 0x1bdc4d982cd0592 0xd440940b38c82 0x21f41548d8e819b 0x32402485d50e8e) (w 0x1a7c05982b716e2 0xbfc324874d0c8a 0x1bdc4d982c90636 0x34066880d0c82))) (q (q (w 0x6431a801f0ffe 0x17241c68e1c8093 0x13a427a85d70dd6 0xadc5b880c909e2) (w 0x1c7417f8635036a 0x2444164880d0aca 0x3400c80490636 0x201c00f87ff019a)) (q (w 0x223450988848093 0x24ec406823b116a 0x12401a87ff0c8a 0x214c61740b3803e) (w 0x1243ff823b019a 0x45a024c80d0166 0x22cc1a382b704ae 0x164c332850d09d2))))) (q (q (q (q (w 0x20341df831b02ae 0x18d4403880b1026 0x343ff80350032 0x29a200cc049003e) (w 0x1ffc2738241039e 0xa9c00f800d0c7a 0xd600f80d50032 0x3244054049813a)) (q (w 0x3404ec813101a 0x18d400f80350ffe 0xa9c02940358092 0x344204049806a) (w 0xd43ff80a70092 0x286a006c0190996 0x3200cc85d113a 0x16f412e4035989a))) (q (q (w 0x3440587ff0ca2 0x28a024c035003e 0xe41a9816100ea 0x16b447e8809115e) (w 0x12449a85bd003a 0x1ec43f183130462 0x26a43c489111592 0x74c40882a7121a)) (q (w 0x202c32086f70ffe 0x12600f800d006a 0x20041d183cb0e3d 0xc4c2df8583127a) (w 0x181c33186670b22 0x1241df84b10c86 0x2044153890d100e 0x2ab43ae87ff03a6)))) (q (q (q (w 0x7c00680351016 0x1ec454187e28093 0x12426589a90f12 0x243440886410dee) (w 0xd400682a70ffe 0x29e258801c8093 0x97c15482471335 0x24ec54c87bb1766)) (q (w 0x158a059c2c90c8a 0x8cc47240c995b6 0x1944ee40cd839a 0x124176800c80cb) (w 0xc9411a8a488093 0xd2c56482ab055e 0x191437386410dee 0x416024881281ab))) (q (q (w 0x2ce40580b31001 0x26cc05985bf0019 0x190437b81050636 0x2ce01a87ff003e) (w 0x10c157824704dd 0x24f41a3825f1766 0x1f745ed818306a6 0x2024045831b10a6)) (q (w 0x1a7c3738ca91026 0x1ffc01a81d30c8a 0x2cc00f80491016 0x7c26580b2803f) (w 0x20ec0d687d6803f 0x1eaa01ac2d302f6 0x2edc4e08709071e 0x29f41d940438466))))))) (q (q (q (q (q (q (w 0x7c2de800c8093 0x1f8a00fc7fd001b 0x21404c40b393f2 0x38c0b081088133) (w 0x201c0b688cb005e 0x144c20187e30a3e 0x25043418a9d058e 0x20443ff88090476)) (q (w 0x41600f8bc9101a 0x53c408851d0131 0x2662df801f020a 0x250449d83150075) (w 0xee11d86450f96 0x260a04cc5c90131 0x1d7418987ff139e 0x2f242e28aad0f96))) (q (q (w 0x4165e481f7101a 0x203445a83df1025 0x2f2404c81050ffe 0xf6146803c820b) (w 0x2413d84650935 0xea084c02b00a2 0x1ffc406880b03a6 0x171400681050a6a)) (q (w 0x1ab440641059792 0x17143ff880b03a6 0x230a08bc8131792 0x377a084c10916c2) (w 0x14407a414585d6 0x26bc08b40f58a72 0x7c29c82eb1012 0x202c0e987d702f2)))) (q (q (q (w 0x171404c81050ffe 0x17245e4880d0476 0x14bc08480e0822f 0x3d4405880d000e) (w 0x45c2e4802b0876 0x17140828099003e 0x16fc08280130ffe 0x26618d80f88027)) (q (w 0x1024070c23b08d1 0x31b440688071002 0x41c40140f58026 0x4c40882731d12) (w 0x130c4e6870c81f3 0x259456c82490712 0x18d4405880d1012 0x11e432086f70912))) (q (q (w 0x11a43ae89991d12 0x102455686810d3a 0x3e440680131002 0x3d400f88070ffe) (w 0x41e0bc8d62820b 0x20245b782eb0e96 0x12cc5cf8e890f92 0x200408288030d02)) (q (w 0x201c07c880b101a 0x3e600f80f50026 0x1a04129829100bd 0x203412188130812) (w 0x268c18d8cc31226 0x202c3ff80f91026 0x203440388010812 0x1024070801301ea))))) (q (q (q (q (w 0x4c400880d100e 0xd7439e880480bf 0x22bc6928ac70f3a 0x1594340871d0982) (w 0x200c070c8110812 0x17c00f88111246 0x200420480f51016 0x3e640688070026)) (q (w 0x3e431a88410139 0x17e02f80f50ffe 0x8ec4a089f109f1 0x5e44a586d6813b) (w 0x202c54282ad1006 0x20442a8880118da 0x28f4468880d1012 0x166207ac013003e))) (q (q (w 0x53440180571b6e 0x28f4468805f01ea 0x15445f687b1003e 0x19043b688011022) (w 0x3d640680131012 0xc407cc1c31221 0x2a144018d2505be 0x20044088c6d1016)) (q (w 0x19043c5876d101a 0x7c51e88d11012 0x200207ac0f50026 0x8bc53d41058026) (w 0xd5428c8679036e 0x149c324877f0492 0x17c0098c6d1016 0x202a084c80901ea)))) (q (q (q (w 0xb1c19c41178e96 0xd9c29e854f0c9e 0x27b44058527020a 0x19143808a3d11a2) (w 0xb1c083410598da 0x13945b7874b173e 0x1914380880b012a 0x200c3ff81050026)) (q (w 0x3d400f8c6d0212 0xaf200fc80900be 0x134c07e4095832e 0x1f8c08587c881eb) (w 0x1c043ff89ed1b6e 0x25c45f687b10c8a 0x20044068a3d0aa2 0x3f6009805f1022))) (q (q (w 0x204c3ff83710f61 0x4c07a88410532 0x3f400f805f18da 0x1ec200fc809101a) (w 0x14ec34640fd9b6e 0x2fac3d888d3042a 0x1f2c18c87e313da 0x2024400880d0476)) (q (w 0x25c4496871b0ffe 0x7c009805f147a 0x30ba02fce89003f 0x1ffc29a803b03a6) (w 0x203400f805f001a 0x31b40f68072803f 0x16c05e8199074e 0xbc09480050006)))))) (q (q (q (q (q (w 0x53c00687fd01c6 0x32a4267816d034e 0x1ff440385390876 0x2044009801f001a) (w 0xec265801e8077 0xb6418a865a8077 0x13e42cb855d031a 0x3a2411d8a5103a6)) (q (w 0x202c51e8971125a 0x3440384cf0b86 0x4c40087ff1022 0xea02dc03b0a6a) (w 0x135c00f405f8b86 0x20202dc05b1b6e 0x16c02f8a3d125a 0xee40680130076))) (q (q (w 0xdf42a789670c99 0x149c0bc853d057a 0xbac636880b0e96 0x234440083670a72) (w 0x4c1df8809147a 0x3400f87fd0076 0x38c0cb82c280b7 0x340a287fc80bf)) (q (w 0xc6c55887a28103 0xbac3ff80811026 0x1ff4636880b0a72 0xec02d801f001a) (w 0xf0408f84e280b7 0x277c02e8805087e 0x1ff417b8009019e 0x20041b3843b001a)))) (q (q (q (w 0x20242b2872d0026 0x4a41a84081877e 0x53c071802f12da 0x1fa05ec00d0ffa) (w 0x20140bc811f1062 0x33c40589df0e96 0x53c17b80090102 0x14e4175843b000e)) (q (w 0x20041b3800d0ffa 0x20242b2872d0026 0xd84589407f877e 0x2f403f837d01be) (w 0x1ff429c82eb0876 0xd6427e407f801a 0x1fc00f408186c2 0x4aa03fc05b0076))) (q (q (w 0x5e41b0808100ea 0xefc4048367029e 0x2f653688068103 0x1e3c08684cd1a51) (w 0x10fc6ef88130636 0xaf4067825500ba 0xd9c29c82eb0586 0x2942082c3a3077e)) (q (w 0x201c405858f0b22 0x150c0e481d30a4a 0x20041b387ff1d5e 0x1bc2083c3bf0026) (w 0x17421f864f0046 0x23441b382c1019e 0x5e40824023947a 0x1fc05e83a3020e))))) (q (q (q (q (w 0x24b438d88d100b6 0x1ffc4048a3d12e2 0x7c3fe83bf1002 0x1474009803b001a) (w 0x7a02dc01f029e 0x3a2402d405d80e2 0x16a03fc05d101a 0x2f6406805d0b86)) (q (w 0x954033818b1231 0xaf41be80c70012 0x3abc0bc88311ac6 0xff405e880b03a6) (w 0x10ec02e805b029e 0x1ff429c82eb0ffe 0x28f4496807f001a 0x19e01d801f101a))) (q (q (w 0x1d8c34f831b18c9 0x514409852518e6 0x202c00687fd0a72 0x15aa063c2550ffe) (w 0x201421589730eda 0xd6c2a681010a9e 0x31c351824f070a 0xb0c15e80df0012)) (q (w 0x4c40087ff000e 0x164c1fe807f05d6 0x51440980bd1016 0x203402d843b00ce) (w 0x343fe853900ba 0xdea063c01f0076 0x149440283a310ae 0x1d746a7842b0b06)))) (q (q (q (w 0x31c0bc8eaf0d96 0x2f440581d30b26 0x4c40087ff07fa 0x19c0a2881300fe) (w 0x174406805b0876 0xec00687fd0a72 0x7c0a7851d003e 0x5dc1908b54803f)) (q (w 0xa0c00f8abb10be 0xbc0718129000a 0x2c4626800d0ffa 0x27e4403800d0ffa) (w 0x200a01dc811003e 0x100c47e89230a1e 0x8451f405b803e 0x16c08780a302ee))) (q (q (w 0x38c0948abb0076 0x27e440380b1005e 0x343fe8811003e 0xbc2de801e805f) (w 0xee541801e805f 0x8cc18a84050225 0x110c2ff86431076 0x201c4088ac91222)) (q (w 0x201c457805b989a 0x1ffc00f88090076 0xbc28980131002 0x2022017c01f0b7a) (w 0x20043ff801f00b6 0x201c45785130026 0x16f4017816102ca 0x313400f402f803e)))))))) (q (q (q (q (q (w 0xb7418b86d28077 0xf3454c844305b2 0x102c11c88110f52 0x1ec45f58801100e) (w 0x1ea202dc7ff0026 0xec02d89f90a26 0x3602017c02f0f62 0x13cc44085ff080a)) (q (w 0x1a5c6db8807146e 0xb7411c82330f62 0x244454c891705b2 0x1ffc18c88110aca) (w 0x244428980131002 0x1ffc01787e30632 0x12c3f5402f8076 0x1e4110843d068a))) (q (q (w 0x36c355800103a2 0x1cb449d84970156 0x342b2864508fa 0x2c4258800b077e) (w 0x343fe8811100e 0xefc00988010ffe 0x3dc404803b005e 0x1632000c02f0786)) (q (w 0x429c819d1506 0x7c2de802f003e 0x15b40c982c28003 0xa1c55c402f85d6) (w 0x16140d583a50f76 0x260c0e981a5102a 0x16ec0f7880b12ca 0x7c2e8865118ae)))) (q (q (q (w 0x202440087ff0c6a 0x28f44688aad0eba 0x3494017404b8026 0x8cc08e402f8f92) (w 0x210202dc2ff1366 0x1bdc02d88130096 0x159432082db122e 0xbc00988010ffe)) (q (w 0x400687fd0076 0x1ec2017c807003e 0x204c5cd8519086e 0x7c320804b0dee) (w 0xec017829b0ffe 0x59a017c001003e 0x1eec3a5805b83ae 0x16ec405896504b6))) (q (q (w 0x204c18d82ff0466 0x1d743ff801f0096 0x45b7803b155a 0x200c40480131002) (w 0x23dc62b404b805e 0x19e000801f00bb 0x85c25583750a81 0x26403089b30232)) (q (w 0x12c033881305fe 0x7c2e8800d0076 0x2dbc40488010ffe 0x190439c86f71006) (w 0x4c0178a3d11a2 0x1ac45ae854280cf 0x8cc11a81d3042e 0x36dc17f80990f92))))) (q (q (q (w 0x12c02e814b1026 0x234403388070076 0x2dbc3208a3d0dee 0x1ffc404802f1006) (w 0x400f8013001a 0x12e08c811a805f 0xbe00f85bd005d 0x315a02ec5bb003d)) (q (w 0x16c3dd40679bc2 0x25943a5825b0352 0x204c18d805d1016 0x1ffc00f843b00ce) (w 0x1d745b788091002 0xbc1df8013155a 0x53c28e803b0002 0xee00f85bd005e))) (q (q (w 0x2aec00d8021027d 0x1f3c01188f90012 0xbac1df810110ae 0x1bc00687fd0a72) (w 0x1c400f842f033e 0x9a200dc0131002 0x6c4028d910676 0x1eec0868255015a)) (q (w 0x174405852f127a 0x201c320831b0f32 0x204c2de8809189a 0x3741278355118a) (w 0x200429c87ff05d6 0xefc3fe803b0a3a 0x431a802f029e 0x600f8013001a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(3,1761313),(7,517972787932028935),(8,102815948431406),(12,5132063720829772887313235498877043),(14,1139477232084254752),(18,963884132261617799),(19,13873068562593222656113),(20,896319142465953906),(21,136903090692231),(22,1657403835293728847),(24,113648325319812956455591992),(25,129207314866290),(26,4464508412844644319273),(27,7261870192064704909931283600498710),(30,7464236255425580095622086169927728),(31,435805674616520401644369838214),(33,3813582616319374351706124861669393568429908015),(36,37783064406563713448386600),(37,123323420671523352381489177),(39,6899838974626769027118),(40,14698537099),(41,1117024661197414432),(42,1121520566727778418),(43,8486484176286730051672),(47,828762947018874926),(48,309519467786268800557179781152),(49,75264487744113822135902359),(50,139104395132983),(52,1859630),(53,1121499123834839191),(54,72844163912380725442257038),(57,792727004046802990),(59,911224825362320089969479507985),(62,2877773149089082458118),(64,4665508856455487203140786830303265),(65,79724190687278),(66,1008920128266493985),(67,8707705471039519727662),(68,626472924366119504719546540064),(70,11142198237931459846161),(71,11437233557519047376915),(72,16107307057),(73,37783359595007339110301728),(74,828762948696596526),(75,75261978671634284522160273),(77,102816485187731),(78,1121458434991317024),(79,123157852045345),(80,72544035606949261717733408),(82,544997683828957216),(83,9334597490184097824800),(88,1035928528602734689),(89,15100747804),(90,117659959230487),(92,1121499123834781831),(93,1098996516981465202),(96,14315236417675976892448),(97,309519468376650184804752810016),(98,76170960693850508305948751),(100,36271907132028932963270696),(101,14020088508102268952605),(102,11142315362309238022189),(106,2535583468316906537168282895826976),(110,1121528812058116210),(112,5030569951235069592640803738083360),(114,76171182081796595289694240),(116,118209782112370),(118,1925232),(119,2535600816102105202746825281765416),(120,8523418181985845297266),(121,20771479611374824978884572582181421062),(122,9187559539076863500402),(124,931042140052608011589478973472),(125,4206335084793312657414),(126,15100747792),(129,1396214294534086694),(136,8356649896469834682729152039452704),(138,2139948428184489377798),(139,1053905541636079654),(140,12987070831176561827872),(141,1010265462141119302712112185369),(142,7139717694814575302245931530059801),(147,111834272426527470155358258),(150,842273747042017394),(151,34155733491337925696561181),(153,563003281882980378),(154,102816619053134),(155,9335174025712856686706),(156,6383339152709354840110),(157,12766200854575686836250),(158,7505377983404543734616880419979314),(160,102814068359201),(161,1053962723421995142),(164,58487999416265658161285799028348682269),(168,986391134677852206),(169,5030631863655118206320157563633696),(172,9298276029016866521177),(173,8338910223695779127410),(182,9150666050926625734753),(183,222104838832168),(190,71031291813405979613388946),(191,13208413748962376736809),(194,33798608172834084827045338062267115496124772057094),(196,16322417233370934451429382),(199,100616656707630),(200,1245217),(202,9187518983037898793074),(203,100616522227758),(206,10201727009),(207,1277985),(208,212949263467218823329530314758),(211,1117024664418910255),(215,13651396827605965365330),(219,1035946125889773774),(220,1080992019110232231),(221,911161350079068966706804662329),(222,4464621025927287398432),(223,626465666420376771214514257952),(224,111234531356220838533414989),(226,138553499271261),(227,131951059501088),(229,9298240000220116664352),(231,123709286490257),(238,53175408126124311449108911534423597103),(239,8486470648441726771297),(240,9335151511563413569739),(242,102815813951534),(243,129205167022126),(245,9297983257652658847805),(252,136351656902713),(253,4575283464424284102703),(254,68722698330144),(257,34155733468823775514845216),(258,1139534413333717165),(260,15100739617),(261,20106885910747251165523153251834912824),(263,1441214006856851488),(264,1121514516997644435),(265,120410952843378),(266,11142482000992471924750),(275,97318256042030),(276,94019452526638),(277,9298276008673820950574),(278,297139765346468063436345835552),(283,8338914727844826472562),(286,69291121041790809157195973726378098714),(288,136351656149024),(294,5111783787106052186673450977951859),(295,136903493353586),(296,124255217016946),(312,479173070185680136428511368532915827367968),(314,76171182081803195714904096),(316,76473708630562239562473587),(318,120410952900755),(320,950359589014364275),(327,1139513521673158810),(329,68723235217453),(333,1085493969134739570),(335,20771641887984023668058399041883815968),(336,435807185773817442327222927495),(337,74962256262181962155491360),(338,1053962173397303378),(346,12987052816778589241376),(348,66194370739048437453832234),(363,2821200816280423372432259080343206145124843552),(365,25841274978329),(368,36269877760486248263516184),(374,139104932995127),(375,1080992568866095151),(376,69520134538887692943245359),(377,59487983428382150590640564383324520527),(380,9187464954134276546674),(382,842258351462817825),(398,6899902023371278147630),(406,765704855117422638),(411,824256598612434990),(414,968374537145081902),(421,175925887434784),(422,8486331036855090610223),(423,175925618933792),(425,463901001343385614),(427,12986944724889504055321),(428,1035925232282550319),(431,3579060206902842753046),(432,126455045496879),(433,106390084357094681826557981),(436,103375480398456633684475911),(439,8633918497493259206703),(441,8633846428353745231919),(443,117269752542751101043810383),(444,7932924208294592069678),(447,1139528917520367730),(448,6899911046514189877294),(449,15348200029416728420384),(451,5111635216467800313120342752149550),(453,34760565381073707878440974),(459,8633923006042299793455),(460,1080987069696835665),(461,1053962721878499375),(462,1053939631060500527),(463,70729097265501268687601711),(464,4612194978516896579613),(469,307043890308155370335036063782),(470,1121496924475826326),(471,76171477238698530349047922),(472,9335065914029139451950),(474,1058466322714157213),(475,9334894775041994407982),(476,842267148361449518),(477,6936818029516498550830),(478,846779546632380530),(479,704545),(483,9335174026807401980018),(486,436892599731879950),(490,53332421509149),(491,2454429082889463320893856151830560),(492,1139477232016949273),(493,109415867042651294770487394),(494,4612231017211802509372),(495,9335173960283994841120),(496,111611974221965),(497,9150666047630171619360),(501,8855491124144945102947),(509,1121514516997619865),(523,9298240005718076661856),(525,1139513522344140947),(528,842266599142613106),(531,34760196392147388622708762),(534,123709286916241),(536,1017933926738837618),(541,15033663521),(542,463918595677175822),(544,626472622134709627167687671923),(546,4612231007314721300560),(552,116010826260627),(553,1117010917370028089),(555,118211795902578),(562,120410684416114),(563,69521278363136448215449715),(564,508960089575915552),(576,8855364959032740020256),(585,8301989711200071680152),(587,12618036865563303231567),(588,1540279456911474710),(589,1139547609016713330),(590,1540278906820018198),(613,1843233),(615,131955220553809),(616,12765664863547799822362),(618,1558295504352788506),(626,131951059468320),(627,1117024661198209056),(629,79724190720046),(640,9150666053128802877545),(643,842271545871089778),(647,118211795402866),(649,16644243513),(665,13577366650333239574575),(667,1693419987324829752),(668,15033630753),(677,70730241089731879131857010),(683,1693419988130267192),(690,428),(692,12214804537),(697,134704335839346),(707,12323339334091253866566),(708,9334894774494520754291),(709,130305953980587),(716,136349643120727),(721,1657386792527921232),(723,8892389092256384262289),(727,311),(729,72544293987523164351414387),(732,824258247879999602),(749,1711436585126035516),(753,16912711741),(756,136901345615986),(759,1121497473829101682),(762,8264825971336050040848),(765,1135044010866016371),(767,53332488683552),(768,1017928977057505394),(781,33853797224871843798065199),(782,30790016974870),(783,109412029908202684592807978),(785,1139534962821079154),(786,1441218405239021600),(788,842273746773524594),(790,9335169526508390031475),(792,1139547061006008435),(795,120410282090635),(797,16980025523),(800,413),(801,66528238829624),(802,432),(804,420),(813,4026990640),(814,8523364138790316728434),(818,563012083009683516),(823,6936818045460960821362),(824,7707625170669437038695704552898632),(826,563003285641101341),(827,4169432579003828797472),(830,981902930294153331),(832,508960090113040416),(833,544997684231667760),(834,59485386977857125768472550465236992038),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(846,53332488618016),(848,15533194368767754649647),(854,4612203994514123972650),(857,216057524879400),(860,10994750418568285085706),(865,3186987),(868,2213825487468602114080),(870,486447589735653418),(874,3186995),(876,168776242905094),(878,1914056233065988110),(879,10470162465),(880,9335174021861613166706),(882,26297162157928486757777430),(883,3547447),(885,53332220182560),(887,868398),(888,124258908258418),(889,13208332681418425950255),(890,136355885244595),(892,1121499123901980838),(896,3547457),(898,2029358041783033077782),(899,1121520564580032626),(901,222656742391880),(909,3481935),(910,3514703),(911,128657490829387),(914,139104932405362),(915,579422134970316159343226077299),(917,3449175),(918,3514711),(920,846779546564911218),(921,3416411),(922,3514715),(923,563003285842886688),(925,9335110950026084720754),(929,842273745968218226),(933,517972787932479526),(934,3449191),(935,120410953392282),(942,3416427),(943,68722698223645),(944,3481963),(946,63779392733266),(947,1139547610090455154),(951,120410952753266),(952,9298239943588489093232),(954,842274297670066290),(955,1099002566443196530),(956,563016481593032760),(957,842274297670320242),(959,3449203),(960,623996741834566266351730892914),(962,626472622134709627167352127603),(966,626472622134709627167352168563),(970,8670816494190054449266),(973,102816619323506),(978,409871001766641678),(983,102816619585650),(985,4612167953620597448730),(988,8265073670418691309601),(992,1117010917370249273),(995,76170222544830296958304288),(997,62126433886240),(998,139104932561010),(999,1121520564311597170),(1000,8338910223695174844530),(1002,623997044287575753677247668339),(1003,26391433527334),(1005,968374537346556018),(1007,463901001410535438),(1014,34760565381070958293868591),(1018,36573843430029008950460454),(1031,120410952908914),(1034,1612345298024603689),(1038,1117005969499996217),(1053,66527433523256),(1056,16980582514),(1067,1017933924591100018),(1068,53330005327897),(1069,1657386792527724591),(1070,1139547061341495411),(1072,1139540460647653546),(1073,1135030266030686301),(1077,66524144861216),(1083,569518312461471699435135221875),(1101,1103481976277581939),(1103,1121499123834757255),(1104,3383655),(1105,931005871798895180185370263648),(1106,9150621011629736509529),(1107,842273747041992818),(1108,70730241085246973819846771),(1109,6936818044912748806259),(1111,136349643186265),(1112,3449209),(1113,563012083009585200),(1115,3383599),(1118,3088695),(1123,58830449360938),(1124,255041945181199821217651351566),(1126,846779546565034098),(1127,104580717454789895864901658),(1128,3481959),(1130,544997681010171936),(1131,6899902032168378056819),(1132,108208011521560239842902054),(1133,1053968764427460658),(1138,11142297321521979711530),(1140,1135030266030063648),(1141,1441214006924009504),(1142,842273745229897842),(1148,1008909680959914017),(1149,1139547607003398258),(1150,132505379938449),(1151,1396182408629731366),(1153,1135043461982617785),(1157,8634112154473641828406),(1158,16644489273),(1160,4026990624),(1161,4169450593402606714912),(1163,3514721),(1166,13873068562588793446456),(1167,3449143),(1169,544988887064903712),(1171,102814874558598),(1173,120410416455834),(1174,3481903),(1175,891425033308082321392344514600),(1176,3383607),(1178,139102516641906),(1181,3547439),(1183,3416445),(1184,62126165450784),(1187,103916399558813),(1191,32342566095827116572925966),(1195,1139531114798792861),(1196,8855486620552029077654),(1197,1117024661197946937),(1198,8080516178031825715357),(1200,8670956105778502656114),(1202,128650578813027),(1204,13872514559911175979064),(1206,100616656593031),(1207,842274297670213779),(1208,3481969),(1210,32989040082969),(1211,517973337956999210),(1212,6494024117452704669832),(1218,544988887400505424),(1219,108203325485551235583762470),(1224,100617461899411),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,138555109056627),(1228,3416435),(1230,1117021357562339383),(1231,13651153631026661179442),(1233,131957099831405),(1242,9334894775044209459368),(1243,16980541501),(1244,16979501117),(1246,102814740209692),(1258,139104932995253),(1262,139104395559032),(1265,936862535234707471),(1267,12987016787981637378080),(1270,15100780689),(1274,1135043461982617789),(1275,1139547610761625714),(1277,55916988558237004380626976),(1278,164380478373928),(1281,136905372278937),(1282,101716906573991),(1286,851278746333962378),(1292,563003285842837578),(1293,1053962723422486732),(1294,1441220603993653277),(1298,13356005721448725102666),(1302,12987016787981905813536),(1304,13577312604388730871887),(1307,12987052816778052313120),(1310,424),(1315,614090803521236687585284579360),(1318,34456636623030742931537938),(1320,13577312604388260962351),(1323,15906644173),(1325,9187559539076058734792),(1326,13208413754460270772294),(1328,1139514622124163105),(1335,98416425255046),(1338,11806425144171730042905),(1340,12322906976431257542670),(1341,1139544862251368652),(1342,224858516987944),(1346,886401642377635721902182555727),(1347,59847953079089831810809991),(1349,36574175471422334782791712),(1352,8634098644228005576842),(1354,1837521980254511180),(1356,4026925088),(1357,139104597008541),(1361,824242854582960266),(1366,416),(1371,136351656050720),(1372,37480832969660159670714408),(1373,132503232192657),(1376,114852565094406983399596124),(1380,3758489632),(1400,111230473644551600941629537),(1412,139100906021032),(1420,136901614207129),(1430,17531343052985563827470346),(1434,136904768413865),(1435,136904701305001),(1438,15101173963),(1442,842273747646120104),(1448,130306826453197),(1459,13651153627726985224245),(1462,9335169523761154588851),(1463,126457662332999),(1484,12618090910408166268950),(1487,139104932520117),(1496,1441220608355901472),(1499,222104838873135),(1500,102816485294234),(1501,1139531114798727325),(1506,103366643761299),(1507,10403111055),(1508,1695790),(1525,113259361722383),(1528,138553095626845),(1532,1441290429693100064),(1539,134155586650226),(1552,1974499),(1556,15100805201),(1568,13577348635934797389872),(1574,1974318),(1576,16175079636),(1579,139104932995244),(1580,16980582581),(1581,139104932429992),(1582,134155586912370),(1589,120410617634973),(1590,1925166),(1601,1117015863091470423),(1602,1117015867252736089),(1617,1085491219280551951),(1619,9298167934925336166493),(1620,15033565217),(1622,6789217058629136621704),(1626,13208386729564038815782),(1628,108202698242195238399959087),(1632,101167351849095),(1637,828762948898177171),(1643,9298276030114096889970),(1648,968375087236792473),(1650,1974350),(1655,9150404784419448447030),(1660,120410080764061),(1661,515037464498629473723766415502),(1662,134154512908402),(1664,846779546565165170),(1673,1704032),(1674,1892430),(1692,1139513522210095258),(1705,1824026575072108616),(1708,747805852612901954708832616486),(1719,101717107900569),(1723,34155733486838174024327200),(1733,891425031574052344718489354278),(1734,11437526291494759424041),(1750,7261399777570449922909246547361830),(1751,103916131229862),(1755,15100747921),(1760,108202661326189092844003375),(1762,136902688047273),(1765,100615582834826),(1767,139104395681965),(1768,16712007737),(1773,3099395317540793491503),(1774,139104933027954),(1786,4612122918723365871656),(1801,26297014516404308202872842),(1804,13872496536165609562167),(1814,124259109585010),(1815,435803256654173686345998860422),(1816,936862535504150543),(1818,108203104088588605979025455),(1848,120410953375858),(1855,940872213253382008009491488797),(1860,1892398),(1861,842273747645841542),(1879,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2142006c2d903f5 0x4e42287e70cea 0x199a00dc2f50001 0x18ec3c2401f9136) (w 0x86000833512ae 0x231c1e783231571 0x5fc4bb8625064e 0x22443f9888707d6)) (q (w 0x190437b882710fe 0x19b2011ca3d11a2 0x137449586f50b66 0x4090833512ae) (w 0x25dc2c88630805f 0x16e0978a2c8077 0x211c4358625146e 0xec41188830fde))) (q (q (w 0x190439c86f70e9e 0x20240e4803a80bb 0xc1433387850c56 0x724010802300ba) (w 0x1892010c0010ca2 0x208443c88a31372 0xf8a011c78b0dee 0x54c32080230042)) (q (w 0x162c5b640218ca2 0xcd467c895709ba 0x21aa01dc0010242 0x2f24010405b80b6) (w 0x86000801118da 0x8421d802f0075 0xb640c4402198da 0x2a6448886250486)))) (q (q (q (w 0x165c43088ab0626 0x432086f70b22 0x90c40e83d6805f 0xbc2d18c411462) (w 0x261c52e81c1002e 0x2344320876d0aa2 0x5e2938a3d0ec2 0x1fbc423805b0c49)) (q (w 0x204405280171046 0x2eec32087390dee 0x12e40a440178002 0x5fc51b801d064e) (w 0x1fcc4ad83eb0c4a 0x209c425887f1122 0x1ce437b8023002e 0x54c51e88d10c82))) (q (q (w 0x45dd843b0ca2 0x5e63680211792 0x8644186ad1131 0x2234280899d12d1) (w 0x19043c588251116 0xbe35688128047 0xbc44283a1108d 0x84448403b901a)) (q (w 0x208c1078df480b7 0x204c3568ac107ba 0x19043cc86f7014a 0xfac3b8876480bb) (w 0x48426e843f00ba 0x8c02d803b0fc6 0x105c4bb403b8002 0x2a14406405d90e2))))) (q (q (q (q (w 0xec1df88011012 0x2f24011805b00ba 0xee51e88d10392 0x19e1ee86251055) (w 0xc4c18681210bc5 0xec32086f700ce 0x202201dc0010046 0xec1df8801150a)) (q (w 0x20440118a3d11a2 0x31b400b8bc9101a 0xc4414084dc802f 0x202201dc0011772) (w 0x149c442402f805e 0xbe017880c80df 0x17443940719016 0x1fe136800080bb))) (q (q (w 0x204cc32f0001 0x7a400040a383c6 0x2b60f38000814b 0x205ec5070001) (w 0x48c00040c7824a 0x37e090800081b7 0x2080c3070001 0xc2400041058606)) (q (w 0x4261868000820f 0x2085c30f0001 0xcd4000410f8616 0x47e18880008227) (w 0x99a090c01b04d5 0x6c0ec41238036 0x4a63d78000824b 0x2008c0110001)))) (q (q (q (w 0x9dc000412b83ca 0x4fe1808000825f 0x20a2c3330001 0xc1400041478662) (w 0x52e4b780008293 0x20a6c6010001 0xbc400041558c52 0x576210800082af)) (q (w 0x20b0c6e10001 0x1c1c0004165978a 0x60618e800082cf 0x20c3cc6b0001) (w 0x2d1400041899776 0x6363bb80008317 0x20c9c01b1659 0x1dec00041999a02))) (q (q (w 0x6a63c08000834b 0x20d5c01b1ab1 0x1e5400041b39a72 0x7065848000836b) (w 0x4520e1c5a70001 0x249c00041158036 0x74e4a3800083a3 0x20ebc3af0001)) (q (w 0x26f400041d98c6e 0x78e17e800083b7 0x20f2c65d0001 0x19bc00041e78e62) (w 0x7b61b7800083d3 0x20fbc8a70001 0x22ac00041fb8702 0x8364ae800083ff)))))) (q (q (q (q (q (w 0x210fc3970001 0xe6c000422f919a 0x91e2d980008487 0x209ac1350001) (w 0x255c000415182a2 0x6560ca80008493 0x2125c89f0001 0x1ac00042538df2)) (q (w 0x4de09b800080d7 0x212bc7430001 0x6c348425b91ae 0x97e476800084bb) (w 0x2014c0290001 0x50400042618b12 0x81610280008283 0x2132c39f0001))) (q (q (w 0x2a6c000426794c2 0x9ae4b0800084d3 0x2136cdcf0001 0x94000415b82b6) (w 0x9be1d88000804b 0x2139cbb90001 0x8ac00042778e76 0x9ee1db80008457)) (q (w 0x213fc7750001 0x6c35c42818772 0xa1e1dd80008507 0x2144c3b50001) (w 0x27c0004087810e 0x3c60788000813f 0x2145ce8b0001 0x26c00040b98172)))) (q (q (q (w 0x13e02780008137 0x2096c12d0001 0xa3c000417d82fa 0xa464da8000851f) (w 0x214ac79b0001 0xef400042978836 0xa6600d8a4c8003 0x35214ec01b05ad)) (q (w 0x52426f401b8036 0x231c2c883a30cd2 0x724404852712ee 0x724377802f0dde) (w 0x7c40f98a98805f 0x7c619681c681ab 0x31640ff81770626 0xec06380db0012))) (q (q (w 0x7fe0c482610876 0x22343f883a11091 0x37c072880684c3 0x7fc5e4803b0553) (w 0xf6a156c017005e 0x202440980df0a4e 0xab4406880b0876 0x1d8400b802f03fe)) (q (w 0x1bc200bcc6d147a 0xbe14080bd08ca 0x2f62188101101d 0x31b4297801707c6) (w 0x1d9c09f866683ff 0x154c6fa42ad9bba 0x202c5788093145a 0x203440088091026))))) (q (q (q (q (w 0x201c320876d0e72 0x59c0bb81a30c6a 0x7fc2978011055a 0x7fe00b8c6d1792) (w 0x84e29782370425 0x31b4109884107c5 0x12c41054213802e 0x202440884cf121a)) (q (w 0x1f32105c80d1002 0x1a040094237820a 0x42418986248027 0xaa432086f71022) (w 0x24c40542a98ffa 0x424189880d1026 0x37c07242ad8c6a 0x84c1548807055a))) (q (q (w 0x5c63681ff1792 0x22940504017813e 0x62c2fb82e70a4e 0x3ac21f82c304aa) (w 0x4439384dd067a 0x5b40cb80050256 0xaea050c6490efe 0x321415140e58882)) (q (w 0x52419e80e501c6 0x19440a980a10202 0x3960b681970022 0x10fc0a981af1115) (w 0x1c9c26e80a1067a 0x1dfc0b680050256 0x39fc01040a18c92 0x1f8c009826102b2)))) (q (q (q (w 0x28408080df067a 0x2034320879901ca 0x1baa050c16d0392 0x3962048337190a) (w 0x28409a8129017a 0x201c406852f02da 0x28600b8c6d1792 0xa2c00480db023d)) (q (w 0x4060f8816c817b 0x5620a2c1450521 0x1f8c00982610196 0xc4c06f8101028a) (w 0x2034083811f067a 0x32e0b686410f32 0x77c16182c71221 0x204408487270626))) (q (q (w 0x6be3c680728203 0xd3a041c08309c9 0x20e04180730462 0x5620f8c6410dee) (w 0x1f8c00980eb0ebe 0x1cc0d782c30462 0x4140f882c71982 0x32c03f810101be)) (q (w 0x5b40018005032e 0x5b2009c807101a 0x320a065c80d01ca 0x2442a8497066e) (w 0x159439680cb10e2 0x5340a88431087e 0x4c09a812910ae 0x5c29780a11792))))))) (q (q (q (q (q (q (w 0x63c129401398da 0xfc2fa40a185d2 0x200c1f085ff0826 0x8a42718ca70f8e) (w 0x114402e816b044e 0x26c4c882111996 0x215c0bb82e50366 0x2e4140828b01b6)) (q (w 0x14bc0e480110256 0x4c0508c6d101a 0xac05e403f802e 0xe643e3402b80a2) (w 0xcf419b81450272 0x28400480b9032e 0x41c08f815101b6 0xfc01580a1041a))) (q (q (w 0x94a015c0170026 0x2444163805d8faa 0x62c084828f0626 0xb1c041409b8142) (w 0x31c14581fb032e 0xfc32086f70136 0x5c009802b00d6 0x97c039402b900e)) (q (w 0x20e0048207032e 0x6643e78151067e 0xac094816110ae 0x4c050803f041a) (w 0x4e00b8c6d0a5e 0x204c18983dd0455 0x37c4068249021e 0x2002015c8110876)))) (q (q (q (w 0xac0948a851792 0x2344405880d1022 0x4c40483bf147a 0xa02015cc6d002e) (w 0xbac106814b00be 0x14e421d802b0142 0x4e62680170026 0x242c4158cef0be1)) (q (w 0xae04c8176802f 0x2004404861f1009 0x1d840e4803f9016 0x209a04dcc6d147a) (w 0x422033c0670c4a 0xc4c12040bd8626 0x155c303866a8197 0x1644320878b0baa))) (q (q (w 0x1ff2072c86b05a2 0x7c08340eb90d6 0x15442d1401f82ca 0x1ff440484cf01ca) (w 0x2034320876d0196 0x4c13a8bc91022 0x396403809f1792 0x29e402280d50249)) (q (w 0x1c743b0861f0d86 0x159451e884106ee 0x202c40286eb0d3a 0x31b44008809099e) (w 0x35600980e51792 0x9d2072c27113cd 0x27c00980d51792 0x4f206acc4d100e))))) (q (q (q (q (w 0x15440ef833d04aa 0x21b443282f30a4e 0x1dfc51e88d11086 0x4060b6880d0c92) (w 0xcf2092c1df094d 0x2a1414e880304aa 0x2024408880112ca 0x234432881530202)) (q (w 0x9d4406816d147a 0x200454288108203 0x4041df880b1012 0x313451e88d1101a) (w 0x2f2463680d50026 0x9ec4fa4101900e 0xcf4074800903ce 0x4a40ad818d1c5a))) (q (q (w 0x4c636852f0202 0x2e4140410181aa 0x164404340b98022 0xf542bf80910fc6) (w 0x259438f846902ee 0x1d844048801099e 0x31b451e86ef100a 0x9d40508b9f101a)) (q (w 0x3540808bc90026 0x21e04f8807189a 0xc4c431823d0705 0x7dc0cc812d021a) (w 0x534074843f0172 0x31b4297876702b6 0x4d41f481290026 0x4040438c4d101a)))) (q (q (q (w 0x13a009c80701aa 0x14e421d833703a2 0x28404381290026 0xc2009c0d50202) (w 0x118426e40318ad2 0x18c2027c03b0502 0x82043c8a914ae 0x313440680230c4a)) (q (w 0x43c1898087002e 0x2fc22e86f70efe 0x13743208649087e 0x13c0e480ad0502) (w 0x5e01d80131792 0x1ba010c27909bd 0x43c12a82b9133e 0x8c02d80670626))) (q (q (w 0x19243bf86410dee 0x10fc22a8021189a 0x72405684dd0e4e 0x2f2400b800504b6) (w 0x4ac01740058302 0x1bd46268a7a802f 0x1872010c4dd03b2 0x14740b181f9016a)) (q (w 0x95440783870ffa 0x47c0ae80090042 0xa1c636852f002e 0x139a010c013000a) (w 0x24626802109d6 0x31b4297801702ba 0x2cf41e24005800a 0x4c001801789be)))))) (q (q (q (q (q (w 0xe5e48c6d000a 0x313433181e109bd 0x8609f8784800b 0xfa011c1c900e1) (w 0x2032017ca3d0ec2 0x2024408856901f2 0xee320878b0eda 0x4fc027c9f5180d)) (q (w 0x20144d186cc80b7 0x19e40588131002 0x724001803b1792 0x422001cc4d015a) (w 0x91a001c0030196 0xee038866914ae 0x5240e48013189a 0x2042037c0ad0006))) (q (q (w 0x32c00f40318062 0x19043c5803100de 0x9c4064031989a 0x19043c586670c0e) (w 0x20442b48bf880df 0x524322870100de 0x286a037c00301be 0x199c334857316a2)) (q (w 0x21e06380df141a 0x20444068569037d 0x21c08383131012 0x1f8c1958910810f) (w 0x21c40885691026 0x2f2463680df00de 0x313400980030062 0x13e027810680df)))) (q (q (q (w 0x10fc62e8607004d 0x2004402871f09aa 0x14bc0188c4d101a 0x19043c585650e6a) (w 0x31b4001810d00de 0x50436f40039792 0x132c009402781be 0x2002001c0030063)) (q (w 0x1d9a037c809018a 0x2f2400b4087846e 0x27e0c0801318da 0x31b40e481490075) (w 0x2201dc013013e 0x2640bb81c7065a 0x36c137801f0626 0xec009809f018e))) (q (q (w 0x8fc0268192803f 0x28743af8a250592 0x204c3f18965041e 0x1ff44058071101a) (w 0x1d74380801f1012 0x37c6368aad0c8a 0x6da00fcc4d013e 0x26a01dc67d08ce)) (q (w 0x49a026cbc9003e 0x95405b80bf0946 0x2664026825b023e 0x13600f8c6d155a) (w 0x19f40db8a5b0075 0x26e037803b8a32 0x2f2401d88cf1005 0x2ab439980030026))))) (q (q (q (q (w 0x134086801f18da 0x21c002401f989a 0xee0348c6d1bba 0x22ca026cdc502ed) (w 0x202c40688130122 0x313428c8403085a 0xec034805518da 0xee0098003003e)) (q (w 0xc4c034c1c90211 0x2034409809300ce 0x313431a88411016 0x7c636803b1792) (w 0x27b401640678006 0x1ecc32087e30eda 0x201440688130b26 0x434420880b1002))) (q (q (w 0x2f24636803b00ce 0x4c001801f189a 0x8a001c0130996 0x33843e4401f98da) (w 0xc4c48882c705be 0xacc3ea40238216 0xee0c5811e805b 0x5e09580170025)) (q (w 0xb843e283dd0f79 0x5a033c0f71b6e 0x1200bcc6d1792 0x1f62002c4dd0dea) (w 0x91403387e107ba 0xb7416f82d9047e 0x1426589111532 0x2044084811f0626)))) (q (q (q (w 0xa9c009801703ee 0x16001880d18da 0x5e03f80210251 0x63c1bc802f02b5) (w 0x14bc00b81b302ee 0x146368bc90006 0x5e09580110392 0x38b402d4021803e)) (q (w 0xc0108129045e 0x5e00b8c6d0a5e 0xfa010c1970011 0x2a6416c823f0326) (w 0xc4c51e87611222 0x33040208a6e805f 0x8c4039802f0586 0xc44888a99058e))) (q (q (w 0xc4c0c581a3031e 0x4c1028109023e 0x7dc4088005101a 0x31b45e48003002e) (w 0x17c0738876805f 0x10616382df0f92 0x4bc02080bd1221 0x7dc40880070046)) (q (w 0x5c0fb802f00de 0xc6368bc9000a 0xa545cf8070800b 0x72400880b902ee) (w 0x5e00180a118da 0x8e3a789590bf5 0x1c9c02c802d00e5 0x814103802309be)))))))) (q (q (q (q (q (q (q (w 0x47c097806b0316 0x8e0fb80a10212 0x8c04d82050075 0x14050801703ee) (w 0x31b45e480030026 0x295c2db4005989a 0x5240088c6d0cd2 0x7c008c013000a)) (q (w 0x75c1288008803f 0x14bc0018011003e 0x3134002812b18da 0xb1c04a80088023) (w 0x4408383130696 0x36c00186450e02 0x1e1200fc005018e 0x7a011c07f020a))) (q (q (w 0x814011851d029e 0xc63680050026 0x233c3e08802805b 0x1c042b287350696) (w 0xb45e480310c8a 0x43401181070626 0x8146368011000a 0x2472011c0130006)) (q (w 0x19043c581a5058e 0xb40c78176805b 0x4a460386230c0e 0x14bc00982050046) (w 0x8e6368003101a 0x7e0028027003d 0x1c041a587c100dd 0xc4c08340278c8a)))) (q (q (q (w 0x7c5e48011004e 0x132c0018c6d0046 0x265c46d401f8026 0x31b400f8255004f) (w 0x38b4027401f8046 0xc011801f0252 0x460088c6d0a5e 0x7e102802b020d)) (q (w 0x5c008cc4d0021 0x7e050801e802f 0xcfc5e3820700e5 0x31c0108daf058a) (w 0x1404d80df01b6 0x4c0088017003e 0x41c5e48c6d0006 0x20c0cc401f802e))) (q (q (w 0x3d40b4851c8043 0x840a8815b07f6 0x1d9c0968251067e 0x14bc00f819902ce) (w 0x44009800518da 0x139200fc0170006 0x31c265828b0272 0xacc1638005002e)) (q (w 0x2840c5820500ba 0xc00980110252 0x2f24102809b003e 0x31b400f81290316) (w 0xc00880a10026 0x4ea001ce89189a 0x204c40287e309de 0x463508648800b))))) (q (q (q (q (w 0x6aa009c2550215 0x239200bc1f313fa 0xc4c40487fd00d2 0x28f449687cb0476) (w 0x27f4141401f8006 0x7c406402183ea 0x8e7188800803f 0xae12c82c90555)) (q (w 0x24b440680691d5d 0x60c21d8113147a 0xb63fe84cb1012 0x14343d88db7100d) (w 0x8442d85db011a 0xd0c16680450f92 0xac7578223059e 0x204c0c181dd0476))) (q (q (w 0x20343fe85751012 0x1db437b8aad127e 0x247c51e892d0c82 0x278a017c0030c92) (w 0x88c1ae8b6f0806 0x1d2c299823b144a 0x202c40989650306 0x24b4016802f1012)) (q (w 0x190451e875d0eda 0x1ff41df8003155a 0x16ec00fc01f101a 0x2a64006834a805b) (w 0x16441e786690626 0x1bdc3288977118e 0x724009400d8c82 0x3415583130027)))) (q (q (q (w 0x15a412089650306 0x20243fe88111016 0xc0168649123e 0x18d403287fc805f) (w 0xaaa017c01f005e 0x264a018c2590596 0x231c007859b008e 0x339201dc35312ee)) (q (w 0x98c01d899506d6 0x5fc37985f30062 0x202c40989650306 0x234440489971022) (w 0x19243bf891f147a 0xb43fe803b8006 0x322020c02f003e 0x1f7c1a981ad039a))) (q (q (w 0x328c12688e8808f 0x15fc2c885e7085e 0x2aec1f783ed1006 0x16fc5f5880116de) (w 0x153c1c78b67008e 0x204c4b28e350de6 0x1d843bf88091016 0xb451e864911a2)) (q (w 0x18d401785d10006 0xb63fe801f0082 0x12444ca87790755 0x5fc2b482af01ae) (w 0x247c51e88d10062 0x60c3a5836d0c92 0x202c3f68ce4805f 0xefc3fe88090b76)))))) (q (q (q (q (q (w 0xb600f8003005a 0x23ac16680171d5d 0x60c00bc23b0f96 0xb41428809101a) (w 0x28f449686410dee 0xc63fe85750006 0x17da020c1c904e5 0x265413182b10156)) (q (w 0x8ec75787df001e 0x25940c18e350aaa 0xa14404880d1016 0x247c51e88d1125a) (w 0xc43fe86490efe 0x1f5a018c02d0006 0x1b7451e404f8306 0x106020804e80b3))) (q (q (w 0x2b2202dc5bb0061 0x38d42a7805f9ba2 0x202451e88d11016 0xc402d803b0006) (w 0x8d41198dac80cb 0xec31a806512ca 0xc42e8802d050a 0x60c02d8a3d11a2)) (q (w 0x243201dc0031012 0x42c12a82ab13aa 0x192448f804f0392 0x2652032c0990306) (w 0xabc1d58263002a 0x2774486874b11fe 0x1944ea82351016 0x20240c1803b0ca2)))) (q (q (q (w 0xc4016828502ea 0xc02d8649123e 0x10440440318ffa 0xee01687fd0006) (w 0x60c066802f0d09 0x2344404880b12ca 0xec2dd8a3d125a 0xefc01682850006)) (q (w 0x7c2e880310ffa 0xb601b849c803f 0x247c015801701d9 0x28f432486f7125a) (w 0x392017c5750c82 0xba018c71d122e 0x1ff400188090306 0x17cc1318994805f))) (q (q (w 0xd4c023860902fe 0xe3c324877f16ce 0x234471a81830e96 0x541574037947a) (w 0x247c02380370ad2 0xe3c324877f16ce 0x234471a81830e96 0x17c55b4037947a)) (q (w 0x20041f785850432 0x1d842e880370b7e 0x38d42a7881312ca 0x202c3a58a3d11a2) (w 0x8a01bc8090306 0x1f7c1d183ef0806 0x203411d8a250a66 0x60c3a5835d006e))))) (q (q (q (q (w 0x202440589651026 0x28f43b086410eda 0x1d2a011c003005e 0x6c40c240378756) (w 0x3c10c886b1592 0x19243a68e350efe 0x60c0158037039a 0x1a4a01dc6450dce)) (q (w 0x23fc1578263002a 0x8ec5db804705a2 0x24ec015803b0446 0xdc0ea86450dce) (w 0x19243a68e35071e 0x202c4b281830e96 0xc01186511012 0x201a00ac7fd005e))) (q (q (w 0x1ec40e68db70222 0x235403b87c90442 0x1bdc0018a750476 0x190400a85350eda) (w 0x159438e86451276 0x5468a880d1016 0xae2de80148047 0x120440340238046)) (q (w 0x29d411d87c91b6e 0x2fac40686410dee 0x172401580230006 0x542e187fd002a) (w 0x8e26782b4802b 0x6e2015ca7d0235 0xba459a82530ae2 0x1a0c04e8810805f)))) (q (q (q (w 0x203411d85c31012 0x5da01dc4cf0006 0x6ec4088b9f005e 0x19044a087cb0eda) (w 0x15d40018651040a 0x170c404880d002a 0x852020c03b100e 0x94c4f6817917d6)) (q (w 0x58c61440478006 0x11c40885130d06 0x25043f1893b058e 0x104409875f0c8a) (w 0x203411d803b100e 0xc00a85c31012 0x1f2c3b6803c8077 0x8b201ec6411282))) (q (q (w 0x200440384cf037a 0x14d4001880d0476 0x11e1028c5a8083 0x2cdc023803d1025) (w 0xec4058635007b 0x14d4001880d0476 0x3f2023c041002a 0x1c743b6851300ee)) (q (w 0x159432089411276 0x200402080470c8a 0xc406803b1016 0xee001803b05de) (w 0x46408e802b1221 0xd2a015c565122e 0x8cc11a811d14fa 0x10637b87390096))))))) (q (q (q (q (q (q (w 0x1acc1298755125d 0xca419282c7102a 0x1d3431a8a991592 0x182c6ed40478c92) (w 0x86c01b405b8c1a 0x16f401d40378432 0x1961368c5680bf 0x137440284c90715)) (q (w 0x10fc4058801021a 0x2874163834c80cf 0x37c00487e30496 0x1a612184dd018e) (w 0x141c589ed0389 0x10fc0338069100a 0x202c46d876504aa 0x191438085650e6a))) (q (q (w 0x204c02382390f62 0x17c404896500ca 0xec2e885bb1002 0x2442002c0150006) (w 0x94c4bb82c70caa 0x1d546c58179042e 0x1d3431a860f0d66 0x11c11a82330c92)) (q (w 0x864034803e80cf 0x1d940028255087e 0x204c023806711b6 0x2ab4380875d00ca) (w 0x16ec40589650c8a 0xc00a803b0ba2 0xea002c05f1012 0x10fc50d403f8b76)))) (q (q (q (w 0x11e40489650eca 0x16e51b83cd00b5 0x643e483d91005 0x1ec402d88071b6e) (w 0x159448b88110472 0xec42e80471002 0xc02f8005007e 0x644db8a988033)) (q (w 0x17c42e80470c0e 0x6601d803f000a 0xd7440181251a25 0x29e43d2843d0806) (w 0x5400c88050e3e 0x1c7440580051022 0x2024400803f0aca 0x87465a401980be))) (q (q (w 0x95446d800d0c72 0x2b24189862d043e 0x204c00c80371532 0x202c00288110076) (w 0xfc324874d12ca 0x3602f88090006 0x2bc09186d50181 0x18245d880270eca)) (q (w 0x2594380800d0ca2 0x14408803f0c8a 0xa9c001805f1012 0x36c0f64005802a) (w 0xc02880090516 0x87c03f8784801b 0x17140024019840a 0xde2e48004804f))))) (q (q (q (q (w 0x154c0e6800f0341 0x14fc2a18eaf0446 0x114c161400f8476 0x1224007817904a6) (w 0x201a007c815058e 0x192c0b689970032 0x201422485f10c0e 0x3c4018025001a)) (q (w 0x1f2c163828d0626 0x25941f4880d1282 0x1dfc3a686451276 0x202c01b88090c92) (w 0x540028003004e 0x94a002c0050b7e 0x51c085400d85d6 0x44c334400f8146))) (q (q (w 0x10ec2e189a31026 0x19043b68a510b22 0x201c4008003000a 0x109c02b4015901a) (w 0x1c08680df100a 0x44c02e4019877e 0x202c0be8109023e 0x340a581790e96)) (q (w 0x9600f880905d6 0x69a00ac5c90029 0x133c5b78019004a 0x14e421d8807077e) (w 0x9600a8003000a 0x1f428580d71731 0x114402800b09a2 0x13c08680df03c6)))) (q (q (q (w 0x10ec3fe801f0fbe 0x1cb411d880702be 0xc40685650e6a 0x544048005077e) (w 0x38ba013c02507d2 0x52c1b083590f72 0x32a40a782eb001a 0x5b404285390876)) (q (w 0x540128027010a 0x5640380050006 0x52012c60704d1 0x5e408b40278b7a) (w 0x61a01bc00d0b76 0x12c402b8497087e 0x6400f80371022 0x201c003880116de))) (q (q (w 0x1cb400a85390876 0xefc01388090aca 0x147400a85bf000a 0xb2002c005029e) (w 0x14420401586ce 0x7e45782028033 0x14e400c85c3148d 0x5a2013c5bb0006)) (q (w 0x164421686690226 0x100c0db885b08ae 0x1bf44b885190a3a 0x170c003800511d6) (w 0xc00c81f9004e 0x2a2c408402d81da 0x7e42cc880d1012 0x99c49a81ce806f)))))) (q (q (q (q (q (w 0xee002819f033a 0x200c01d85bb006d 0xc01385c3005a 0xb1c13f40278032) (w 0x7e00f8806805b 0x144c0018005026a 0x124a01bc539101a 0x181c28e851904d2)) (q (w 0x202440885510aae 0xc47586fb1162 0xdfc40685130076 0x16ec2e180370252) (w 0xfe00c8027000a 0x166440885131515 0xfc40688091006 0x16ec2e180370076))) (q (q (w 0x9e0018019004e 0xde3e482cf0ff9 0x1c1415789310081 0x8cc11a802a8077) (w 0x1a5201fc0031026 0x245c111804b00f2 0xd3c37b86ff116e 0xec06880d3007e)) (q (w 0x1ff440488130306 0xc3e48801100e 0x9c2e18539006e 0x2b24119801a8077) (w 0x202440981830037 0xc01380050ffa 0xec10480370b86 0xee0e4812c806f)))) (q (q (q (w 0x4d4259820301d9 0x71201fc003000a 0x16ec4068d770066 0x4d4001803f1006) (w 0xfe40387c9000a 0x8ec09681c90d91 0x5e4189880d067e 0x42dd817302e2)) (q (w 0xfc1638157034a 0x170c00180050a72 0x3ea013c027006e 0x2504001403f80f2) (w 0x55a023c5bb101a 0x11c1638513005e 0xdc2dd85c30006 0x9e0138209000a))) (q (q (w 0x16f4044801f1019 0x200429c80050006 0x7e3e487fd059e 0x204c320804110b1) (w 0xb3c2d782ae805f 0x8cc14c40378f92 0xb6c4ba88590022 0x20240c1803701a2)) (q (w 0xc002802f003e 0xb3c40388010a72 0xaba00fc7c90ffa 0x440c1829901a2) (w 0x203411985bd1012 0x250456489750dce 0xc002864505b6 0x8243fe87c9059e))))) (q (q (q (q (w 0x22bc00e4011803e 0x4a400c87c11022 0x4429c8807000a 0x9b41ec89dc803b) (w 0x744018357099e 0x159440387c9122e 0x7f4015401d8a72 0xb6c00e88130082)) (q (w 0xc32087c9100e 0x14e40088005026a 0x14bc09b8646803b 0x7e00281611bba) (w 0xae16383130001 0xbe00285bd0535 0x4a400f87c11281 0x1c002802f101a))) (q (q (w 0xc4c48940378006 0x2428c81e70806 0x8ec14a82ef03ca 0x202c01b88130b26) (w 0x1c002802f101a 0x7401380110006 0x8ec29a803c805f 0x202c001880d05de)) (q (w 0x38b462840378c6a 0x4a410480371842 0x9c008801d000a 0x126406780f0803b) (w 0x33f40c6843f0a5e 0x190c2b286070e5a 0x7440885130b32 0x44094802f1006)))) (q (q (q (w 0x196a008c005004e 0xb3c4a0401d8092 0xc3e487fd101a 0x1400883e9026a) (w 0x460c880110b7e 0x27da00ac0150005 0x1c9447d81c10b56 0x9e00880050bd2)) (q (w 0x1d42017c0050065 0x354c4fd40318062 0x14b42a787450c9e 0xd7c0188dc11972) (w 0x201c40988091002 0xc00284c50aea 0x170c013802f1006 0x232401f8dc08067))) (q (q (w 0x2004267823b0062 0x202406b80d9100e 0x13142ba80050066 0xbc40185c30006) (w 0xc62e287fd101a 0xeb413582951545 0xce00280110252 0xc601985bb0061)) (q (w 0xbc401820b100d 0xc42e184c5000a 0x1bdc1648016805f 0x17140174033925a) (w 0x1bdc1a5402f8b76 0x236473884a8806f 0x6d418980371142 0xb8c0aa817702f2))))))))) (q (q (q (q (q (q (w 0x9fc071896d058e 0x16ec2e280090052 0xc4017826b052a 0xbe00880050b86) (w 0x28f44a081830065 0x1ff4404880d0c82 0xc62ba80030b86 0xfec2e180630935)) (q (w 0x140948011075a 0x35bc13f80b08067 0x44002889110ea 0x9fc1638676806f) (w 0x133c11d816d0aa2 0xdc40388091022 0xbc13b80330b86 0x14018813507d2))) (q (q (w 0x4d41f481cb0006 0xbe01780050062 0xc60c1829911fd 0x2ada017c5bb005d) (w 0x36dc3d88239004e 0x9e001802f0022 0x93c019cc511019 0xb1c48682c9002e)) (q (w 0x28f400d86f7125a 0x60c01388130c82 0xc3fe85c31012 0x5e0178575000a) (w 0x8ec54c802b1591 0x5c2dd880d004f 0xf1a00bc0050006 0xaba015c011000a)))) (q (q (q (w 0x19a2017c537117a 0x11403e40378b4a 0xd9c49d822311ca 0x1fd43c980d901ae) (w 0x60c2a88e19005e 0x2024486823b0962 0xdc40685c3100e 0xc089802b1022)) (q (w 0x1ff4654808b033e 0x132015c017077e 0x3c1ad8039195a 0x4414480df05f2) (w 0x161c271402f800a 0x1b94371843f0e36 0x2c6401740378562 0x4401b8255001e))) (q (q (w 0x37c00188090306 0x6aa007c5c316de 0x370436387531276 0x25c07d869303de) (w 0x1ec00780cf01ae 0x133c11d88c900f2 0xefc0a78575101a 0x1ff42e188090306)) (q (w 0x1400b819f0006 0x17a40bb400f8022 0x200400781c31406 0x140cf80110b8a) (w 0x3e40380171952 0x370403d80d701f5 0xbe0028003002a 0xb241a180210bb5))))) (q (q (q (q (w 0x384c1574021859a 0x1f7c022802f0042 0x60c1df823b1d5e 0x1d3449680ed0006) (w 0x28f449f891f0e56 0x3c0e28aad0c92 0x1ff4654808b0aea 0x202400b802b1026)) (q (w 0xa4c12e400f8b86 0x184c47f82af0152 0x20ec321891f0ab2 0x204448684b10c92) (w 0x201c4048183001e 0x1ff401588130b86 0x5c1df80050006 0x866e58010801f))) (q (q (w 0x55415f85b91409 0x4b405280a30042 0xae00880050252 0x67c01584cb001d) (w 0x9f40a1400f802e 0x14008876f1ce2 0xae08987cc802f 0x1400185c90111)) (q (w 0xde0618812805f 0x14001880d005e 0x3c40588070ffa 0x141ef402f8b7a) (w 0x203401b880d0006 0x202c40380050006 0x1844004037801e 0x200c2df8a9516de)))) (q (q (q (w 0x204c4038005002e 0x286200bc7fd05da 0x19c4385857708e6 0x2fc447487370722) (w 0x1d646c58017100a 0x3740b786970792 0xb1c16682c9019a 0x6c49f874d125a)) (q (w 0x204c5568649147a 0x60c01b85d105da 0x201c405802f1012 0x1400186350ffa) (w 0xc40014017801e 0x23fa00dc91f000a 0x20240c1801b011e 0x8cc11a891f0b7a))) (q (q (w 0x14c07582410c92 0x5c3fe890d1022 0x152c0aa40178006 0x14094801101ce) (w 0xd2c0f580088037 0x14bc0cd81d10176 0x95c28782c71206 0x39c6708cd702aa)) (q (w 0x1409480110fb6 0x1410085ee8013 0x43409981da805f 0x4409802f03ee) (w 0xbac006801f1b96 0x3c0948011075a 0xb40584001800a 0x1f8a006c5bd014e)))))) (q (q (q (q (q (w 0x204c1b1829f0076 0x19042678739001a 0x131400d88031246 0x202c002813507d2) (w 0x9b40bb401b9022 0x338407082e7101a 0x4d409480110fb6 0x34011401f800a)) (q (w 0x190439c801f1006 0x2044002813507d2 0x12c40048802801b 0x204432087370dee) (w 0x6c0068813100a 0x5c40380011016 0xac0cf4001801e 0x133a004c001000a))) (q (q (w 0x16f440685330b92 0x204c320876d100e 0xc007880b0012 0xd0c081810a801b) (w 0x14340e486650626 0x19043b685331d5e 0x1b467d40178006 0x2aec400894f00ea)) (q (w 0x5c40685bf11fa 0x20240b380550306 0x4406f800d0a5e 0x202c002819f029e) (w 0x247c40988071952 0x2451e892d0c92 0xc00083bf0ffa 0x2c079401b801e)))) (q (q (q (w 0x3abc08681e303aa 0x192448f880b002e 0x41df8a3d125a 0x2e0018183001e) (w 0x12341b480790229 0xea400a894f0896 0x202c40082a50276 0x2ab4399819f0262)) (q (w 0x19243a6872b123e 0xc1df8a3d0e36 0x2fc40008805001e 0x20342df88070012) (w 0x201400688090016 0x201c00488130036 0xdcc0c440098ffa 0x3c001811311f2))) (q (q (w 0x40cf80df1952 0x67c01286428017 0x204440384b1121a 0x3600083bf0012) (w 0x8ec299855d01dd 0x12c441d880d1346 0x19043b683bf100e 0x4c01a40159016)) (q (w 0x26141c980491b1a 0x10c32d83130cae 0x1400184c501be 0x1924395891f1076) (w 0x12c432186130c22 0x75406c86d88027 0xd415780a90242 0x14001817b1b1a))))) (q (q (q (q (w 0x7200bc649123e 0x201422283930c36 0x174441d819f0026 0x190c3098017002a) (w 0x201c258800d1026 0x1ff40048811121a 0xefc007880b0006 0x2a412e40138002)) (q (w 0x60c06688ff055e 0x24b430980170026 0x192451e8643123e 0x2434258800d1026) (w 0x1ff40048811100e 0x440583bf000a 0x2a1a004c00f0006 0x2a44010825f0052))) (q (q (w 0x2c0f381e90fa2 0x3c0088113052e 0x240948ca9000e 0x1e0028001033e) (w 0x69407f89790041 0x1640bc823102aa 0x440028003044a 0x2e51e892d0392)) (q (w 0x140ca82e70351 0xe74150400d8022 0xc0f3826503d2 0x4e002812d0022) (w 0xb9c00680810349 0xdcc09a801112da 0x3c0018009025a 0x46548005033e)))) (q (q (q (w 0x74c0094007800e 0x4b4003800b00ea 0x53c0cf8ca90012 0x600780050002) (w 0x1ec411c8019156d 0x400880031b6e 0x2a6419580b2800f 0x204c6db87b10472)) (q (w 0x40088003000e 0xa003c0010996 0x132c001c005004e 0x400385bd101a) (w 0x38b400180328013 0x14bc26580050252 0x3c00080070012 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h79 h95 h96 h108 h110 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2563737 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3969 u15 15) u79 79),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1107 82),(R Z2006 u111 111),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z330,Z4155,Z330,Z330⟩,(R Z1285 u81 81),(R u98 Z2151 98),(R u63 Z3272 63)⟩,⟨Z612,Z1478,(R u63 Z2394 63),Z3619⟩,⟨Z934,Z1791,(R (R Z2722 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),Z2043,Z2997⟩,⟨Z403,(R u82 Z1329 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3341⟩,⟨Z654,Z1510,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3691⟩,⟨(R Z967 u81 81),(R Z1850 u108 108),(R Z2778 u50 50),Z3881⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,Z1198,Z2065,(R Z3093 u59 59)⟩,⟨Z455,(R Z1391 u123 123),Z2242,Z3500⟩,⟨Z714,(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u82 Z1010 82),Z1898,(R u127 (R u119 Z2841 119) 127),Z3915⟩⟩,⟨⟨⟨Z244,Z4123,Z244,Z244⟩,Z1248,Z2103,Z3221⟩,⟨Z542,Z1418,(R (R Z2327 u110 110) u125 125),Z3575⟩,⟨Z814,Z1752,(R Z2671 u50 50),Z3806⟩,⟨Z1057,(R u98 Z1938 98),(R Z2884 u55 55),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3975 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1114 82),Z2019,Z2966⟩,⟨⟨Z345,Z4159,Z345,Z345⟩,(R u18 Z1293 18),Z2170,Z3318⟩,⟨(R Z616 u108 108),(R (R Z1495 u95 95) u125 125),Z2446,Z3635⟩,⟨(R Z938 u17 17),Z1799,(R u119 Z2730 119),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1167,Z2047,Z3007⟩,⟨(R u1 Z420 1),Z1343,(R (R Z2222 u111 111) u123 123),Z3424⟩,⟨(R Z666 u79 79),(R u32 Z1515 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3716⟩,⟨(R u18 Z974 18),Z1866,Z2787,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨Z498,(R u32 Z1395 32),Z2283,Z3536⟩,⟨(R Z721 u110 110),(R u32 (R Z1628 u31 31) 32),(R u119 Z2633 119),Z3784⟩,⟨Z1023,Z1905,(R u127 (R u119 Z2849 119) 127),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z277,Z4129,Z277,Z277⟩,(R Z1259 u17 17),(R Z2112 u97 97),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z554,Z1429,Z2332,Z3582⟩,⟨(R (R Z824 u79 79) u96 96),Z1764,Z2682,Z3817⟩,⟨Z1069,Z1958,Z2912,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3979 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2028,Z2977⟩,⟨⟨Z377,Z4163,Z377,Z377⟩,(R u18 Z1303 18),Z2179,Z3324⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),Z2456,Z3651⟩,⟨Z949,(R u34 Z1810 34),Z2753,Z3863⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,Z1182,Z2054,(R Z3016 u114 114)⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),Z2229,Z3456⟩,⟨Z671,Z1534,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3726⟩,⟨(R u18 Z985 18),(R Z1877 u33 33),Z2799,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4113,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1229 u96 96),(R Z2086 u33 33),Z3177⟩,⟨Z515,(R u32 Z1401 32),(R Z2299 u61 61),Z3542⟩,⟨Z788,(R u34 Z1719 34),Z2652,Z3791⟩,⟨Z1037,(R u34 Z1912 34),Z2859,Z3929⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4135,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z561 u79 79),(R Z1442 u96 96),Z2341,Z3594⟩,⟨(R u82 Z906 82),(R Z1769 u33 33),Z2693,Z3828⟩,⟨(R u18 Z1077 18),(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1132,Z2039,(R Z2991 u50 50)⟩,⟨⟨Z398,Z4167,Z398,Z398⟩,(R u82 Z1322 82),(R Z2193 u59 59),Z3333⟩,⟨Z650,(R u32 Z1503 32),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3680⟩,⟨Z961,(R u98 Z1828 98),Z2761,Z3873⟩⟩,⟨⟨⟨Z185,Z4061,Z185,Z185⟩,(R u32 Z1190 32),Z2058,Z3086⟩,⟨(R u65 Z447 65),Z1381,Z2235,Z3493⟩,⟨Z700,Z1546,Z2598,Z3758⟩,⟨(R u82 Z1000 82),Z1888,(R Z2805 u114 114),Z3909⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,Z2094,(R Z3198 u61 61)⟩,⟨Z532,(R u32 Z1407 32),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3560⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),Z2656,Z3800⟩,⟨(R Z1044 u17 17),(R u34 Z1922 34),Z2878,Z3935⟩⟩,⟨⟨⟨Z316,Z4139,Z316,Z316⟩,Z1274,(R u34 Z2128 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z585,(R (R Z1469 u31 31) u61 61),Z2345,Z3615⟩,⟨Z917,Z1780,Z2707,Z3832⟩,⟨(R u18 Z1088 18),Z1985,Z2948,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3970 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2011,(R Z2962 u123 123)⟩,⟨⟨Z332,Z4156,Z332,Z332⟩,(R Z1286 u81 81),(R u98 Z2152 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R Z613 u108 108),Z1479,(R u63 Z2396 63),Z3620⟩,⟨Z935,Z1792,(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),Z2044,Z2998⟩,⟨Z404,(R u82 Z1332 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3385⟩,⟨Z663,(R u32 Z1512 32),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3697⟩,⟨Z970,Z1852,(R Z2779 u50 50),Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4104,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1200 32),Z2067,(R Z3094 u59 59)⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),Z2247,Z3517⟩,⟨Z718,(R u32 Z1618 32),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u82 Z1011 82),(R Z1899 u97 97),(R u127 (R u119 Z2843 119) 127),Z3916⟩⟩,⟨⟨⟨Z249,Z4124,Z249,Z249⟩,Z1251,Z2106,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z546,Z1423,(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨Z816,Z1754,(R Z2673 u50 50),Z3809⟩,⟨Z1058,(R u98 Z1943 98),(R u119 Z2888 119),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3976 u15 15) u79 79),Z88,Z88⟩,(R u82 Z1115 82),Z2020,Z2968⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,(R u18 Z1297 18),Z2171,Z3319⟩,⟨(R Z617 u108 108),(R (R Z1496 u95 95) u125 125),Z2448,Z3639⟩,⟨(R Z940 u17 17),(R u34 Z1800 34),Z2736,Z3858⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u119 Z1168 119),Z2051,Z3010⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2224,Z3427⟩,⟨(R Z667 u79 79),(R u32 Z1516 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3719⟩,⟨(R u18 Z981 18),Z1868,Z2788,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,Z2077,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1398,Z2285,Z3538⟩,⟨(R Z722 u110 110),(R u32 (R Z1629 u31 31) 32),Z2636,Z3786⟩,⟨Z1025,(R u34 Z1906 34),(R u127 (R u119 Z2850 119) 127),Z3923⟩⟩,⟨⟨⟨Z281,Z4130,Z281,Z281⟩,(R Z1260 u17 17),(R Z2114 u97 97),(R (R Z3228 u110 110) u125 125)⟩,⟨Z558,Z1430,Z2333,Z3589⟩,⟨(R (R Z826 u79 79) u96 96),Z1765,Z2690,Z3823⟩,⟨(R Z1072 u81 81),Z1959,Z2920,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3980 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1126,Z2031,Z2978⟩,⟨⟨Z378,Z4164,Z378,Z378⟩,(R u18 Z1306 18),Z2181,Z3325⟩,⟨Z638,Z1500,Z2458,Z3661⟩,⟨Z951,(R u34 Z1811 34),Z2755,Z3864⟩⟩,⟨⟨⟨Z175,Z4056,Z175,Z175⟩,(R u32 Z1184 32),Z2055,(R Z3017 u114 114)⟩,⟨(R u65 Z440 65),Z1369,Z2230,Z3488⟩,⟨Z694,Z1535,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3735⟩,⟨(R u82 Z997 82),Z1880,(R Z2800 u114 114),Z3900⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4114,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1230 u96 96),(R Z2089 u33 33),Z3194⟩,⟨Z520,Z1403,(R Z2300 u61 61),Z3543⟩,⟨(R u32 Z789 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2653,Z3792⟩,⟨Z1038,(R u34 Z1916 34),Z2871,Z3930⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4136,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1267,(R u34 Z2119 34),(R u63 Z3265 63)⟩,⟨(R Z563 u79 79),(R Z1446 u96 96),Z2342,Z3596⟩,⟨(R u82 Z907 82),(R Z1770 u33 33),(R Z2696 u114 114),Z3829⟩,⟨(R u18 Z1081 18),(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,Z2040,Z2992⟩,⟨Z400,(R u82 Z1323 82),(R Z2195 u59 59),Z3335⟩,⟨Z651,(R u32 Z1504 32),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3684⟩,⟨Z963,(R u98 Z1829 98),Z2762,Z3874⟩⟩,⟨⟨⟨Z186,Z4062,Z186,Z186⟩,(R u32 Z1191 32),Z2060,Z3087⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),Z2236,Z3495⟩,⟨Z703,(R Z1547 u96 96),Z2604,Z3759⟩,⟨(R u82 Z1007 82),Z1892,(R u127 (R u119 Z2834 119) 127),Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2096,(R Z3199 u61 61)⟩,⟨(R Z533 u15 15),(R u32 Z1411 32),(R (R Z2324 u110 110) u111 111),Z3561⟩,⟨Z795,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2664,Z3801⟩,⟨(R Z1046 u17 17),(R u34 Z1923 34),(R Z2880 u55 55),Z3936⟩⟩,⟨⟨⟨Z319,Z4140,Z319,Z319⟩,Z1277,(R u34 Z2131 34),(R u63 Z3269 63)⟩,⟨Z593,(R (R Z1470 u31 31) u61 61),(R u63 Z2385 63),Z3616⟩,⟨Z922,Z1781,Z2710,Z3833⟩,⟨(R u18 Z1089 18),(R u119 Z1987 119),Z2958,(R (R Z3963 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3971 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2013,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z333,Z4157,Z333,Z333⟩,Z1288,(R u98 Z2163 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R Z614 u108 108),Z1481,(R u63 Z2399 63),Z3632⟩,⟨Z936,(R Z1794 u97 97),(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),Z2045,Z3003⟩,⟨Z405,(R u82 Z1334 82),(R (R Z2220 u108 108) u123 123),Z3397⟩,⟨Z664,(R u32 Z1513 32),Z2488,Z3704⟩,⟨(R u18 Z971 18),Z1855,Z2781,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4105,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1202 32),Z2070,(R Z3096 u59 59)⟩,⟨Z489,(R (R Z1393 u95 95) u123 123),Z2276,Z3521⟩,⟨(R Z719 u110 110),(R u32 Z1620 32),(R u119 Z2621 119),Z3773⟩,⟨(R u82 Z1012 82),(R Z1901 u97 97),(R u127 (R u119 Z2846 119) 127),Z3917⟩⟩,⟨⟨⟨Z261,Z4127,Z261,Z261⟩,Z1254,Z2109,(R (R Z3225 u125 125) u128 128)⟩,⟨Z547,Z1424,Z2330,Z3578⟩,⟨Z818,Z1756,Z2678,Z3810⟩,⟨Z1063,(R u98 Z1944 98),(R u119 Z2891 119),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3977 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2021,Z2969⟩,⟨⟨Z362,Z4161,Z362,Z362⟩,(R u18 Z1299 18),Z2174,Z3321⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2450,Z3641⟩,⟨(R Z941 u17 17),(R u34 Z1801 34),(R u119 Z2739 119),Z3860⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,(R u119 Z1171 119),Z2052,(R Z3013 u114 114)⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2226,Z3445⟩,⟨(R Z668 u79 79),Z1532,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3722⟩,⟨(R u18 Z983 18),(R Z1874 u33 33),Z2793,Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4111,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1224,Z2080,(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z510 u66 66),(R u32 Z1399 32),Z2294,Z3539⟩,⟨(R Z723 u110 110),(R u32 (R Z1630 u31 31) 32),(R Z2644 u123 123),Z3787⟩,⟨Z1027,(R u34 Z1910 34),(R u127 (R u119 Z2852 119) 127),Z3924⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,Z1262,(R Z2115 u97 97),(R (R Z3229 u110 110) u128 128)⟩,⟨(R Z559 u79 79),Z1436,Z2335,Z3591⟩,⟨(R (R Z827 u79 79) u96 96),Z1766,Z2691,Z3826⟩,⟨(R Z1074 u81 81),Z1965,Z2921,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z2033,(R Z2989 u50 50)⟩,⟨⟨Z379,Z4165,Z379,Z379⟩,(R u82 Z1316 82),Z2185,Z3327⟩,⟨(R Z639 u15 15),(R u32 Z1501 32),Z2459,Z3665⟩,⟨Z952,(R u34 Z1813 34),Z2756,Z3866⟩⟩,⟨⟨⟨Z176,Z4059,Z176,Z176⟩,(R u32 Z1187 32),Z2056,Z3071⟩,⟨(R u65 Z443 65),Z1370,Z2231,Z3489⟩,⟨Z695,Z1536,Z2594,Z3739⟩,⟨(R u82 Z998 82),Z1886,(R Z2801 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4115,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2091,Z3195⟩,⟨Z522,Z1404,(R Z2302 u61 61),Z3553⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),Z2654,Z3794⟩,⟨Z1039,(R u34 Z1917 34),Z2872,Z3931⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,Z1268,(R u34 Z2122 34),(R u63 Z3266 63)⟩,⟨(R Z564 u79 79),Z1447,Z2343,Z3613⟩,⟨(R u82 Z910 82),Z1777,Z2700,Z3830⟩,⟨(R u18 Z1083 18),(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,Z2041,Z2994⟩,⟨Z401,(R u82 Z1325 82),(R Z2196 u59 59),Z3337⟩,⟨Z652,Z1507,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3686⟩,⟨(R Z964 u81 81),(R u98 Z1837 98),Z2767,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4063,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1192,Z2063,Z3091⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),Z2240,Z3496⟩,⟨Z705,(R Z1548 u96 96),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R u82 Z1008 82),Z1893,(R u127 (R u119 Z2837 119) 127),Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1245,Z2097,(R Z3200 u61 61)⟩,⟨(R Z534 u15 15),(R u32 Z1412 32),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3572⟩,⟨(R u32 Z796 32),Z1746,Z2665,Z3803⟩,⟨(R Z1048 u17 17),(R u98 Z1932 98),(R Z2881 u55 55),Z3937⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4153,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1280,(R u34 Z2132 34),(R u63 Z3270 63)⟩,⟨Z597,(R (R Z1471 u31 31) u61 61),(R u63 Z2388 63),Z3617⟩,⟨Z924,Z1789,Z2719,Z3835⟩,⟨(R u18 Z1094 18),(R u119 Z1990 119),(R (R Z2959 u123 123) u125 125),(R (R Z3964 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3972 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2016,Z2965⟩,⟨⟨Z342,Z4158,Z342,Z342⟩,(R u18 Z1290 18),(R (R Z2166 u108 108) u110 110),Z3317⟩,⟨(R Z615 u108 108),Z1490,Z2435,Z3633⟩,⟨Z937,(R Z1795 u97 97),(R u119 Z2729 119),Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1156,Z2046,Z3004⟩,⟨Z406,Z1341,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3399⟩,⟨(R Z665 u79 79),(R u32 Z1514 32),Z2499,Z3706⟩,⟨(R u18 Z972 18),Z1860,Z2783,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,Z2074,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z497,Z1394,Z2281,Z3524⟩,⟨(R Z720 u110 110),(R u32 Z1623 32),Z2630,Z3774⟩,⟨Z1021,(R Z1903 u97 97),(R u127 (R u119 Z2847 119) 127),Z3918⟩⟩,⟨⟨⟨Z275,Z4128,Z275,Z275⟩,(R Z1256 u17 17),(R Z2111 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z548,Z1428,Z2331,Z3579⟩,⟨Z821,Z1763,Z2681,Z3813⟩,⟨Z1064,(R Z1955 u110 110),(R Z2911 u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3978 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2025,Z2972⟩,⟨⟨Z373,Z4162,Z373,Z373⟩,(R u18 Z1302 18),Z2175,Z3323⟩,⟨Z628,(R Z1498 u125 125),Z2453,Z3642⟩,⟨Z948,(R u34 Z1802 34),(R Z2751 u125 125),Z3861⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,(R Z1176 u95 95),Z2053,(R Z3015 u114 114)⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2228,Z3446⟩,⟨(R Z670 u79 79),Z1533,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3724⟩,⟨(R u18 Z984 18),(R Z1875 u33 33),Z2794,Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1227,Z2083,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z512,(R u32 Z1400 32),(R Z2297 u61 61),Z3540⟩,⟨Z777,(R u32 (R Z1631 u31 31) 32),Z2647,Z3789⟩,⟨Z1032,(R u34 Z1911 34),(R u119 Z2855 119),Z3928⟩⟩,⟨⟨⟨Z288,Z4132,Z288,Z288⟩,Z1264,(R Z2116 u97 97),(R u63 Z3235 63)⟩,⟨(R Z560 u79 79),Z1440,Z2339,Z3593⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1768 u33 33),Z2692,Z3827⟩,⟨Z1076,Z1971,Z2932,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1130,Z2034,(R Z2990 u50 50)⟩,⟨⟨Z391,Z4166,Z391,Z391⟩,(R u82 Z1319 82),(R Z2191 u59 59),Z3328⟩,⟨(R Z640 u15 15),(R u32 Z1502 32),Z2460,Z3670⟩,⟨Z960,(R u98 Z1826 98),Z2757,Z3868⟩⟩,⟨⟨⟨Z184,Z4060,Z184,Z184⟩,Z1189,Z2057,Z3085⟩,⟨(R u65 Z446 65),Z1375,Z2233,Z3491⟩,⟨Z698,Z1545,Z2597,Z3756⟩,⟨(R u82 Z999 82),Z1887,(R Z2802 u114 114),Z3906⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,Z2093,Z3196⟩,⟨Z528,(R u32 Z1406 32),Z2320,Z3559⟩,⟨(R u32 Z793 32),(R u98 Z1736 98),Z2655,Z3799⟩,⟨Z1043,(R u34 Z1918 34),Z2875,Z3934⟩⟩,⟨⟨⟨Z310,Z4138,Z310,Z310⟩,Z1273,(R u34 Z2125 34),(R u63 Z3267 63)⟩,⟨Z565,Z1452,Z2344,Z3614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,Z2706,Z3831⟩,⟨(R u18 Z1087 18),(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),Z2042,Z2995⟩,⟨Z402,(R u82 Z1328 82),Z2211,Z3339⟩,⟨Z653,Z1509,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3690⟩,⟨(R Z966 u81 81),(R u98 Z1838 98),Z2768,Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4064,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1197 32),Z2064,(R Z3092 u59 59)⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),Z2241,Z3498⟩,⟨Z711,(R Z1552 u96 96),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨(R u82 Z1009 82),Z1894,(R u127 (R u119 Z2840 119) 127),Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1247,Z2102,(R Z3201 u61 61)⟩,⟨Z541,(R u32 Z1413 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3574⟩,⟨(R u32 Z797 32),Z1751,(R Z2670 u50 50),Z3805⟩,⟨Z1051,(R u98 Z1937 98),(R Z2883 u55 55),Z3938⟩⟩,⟨⟨⟨Z329,Z4154,Z329,Z329⟩,(R Z1282 u81 81),(R u34 Z2134 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),(R u63 Z2390 63),Z3618⟩,⟨Z926,Z1790,(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u82 Z1103 82),(R u119 Z1996 119),(R (R Z2960 u123 123) u125 125),(R (R Z3965 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

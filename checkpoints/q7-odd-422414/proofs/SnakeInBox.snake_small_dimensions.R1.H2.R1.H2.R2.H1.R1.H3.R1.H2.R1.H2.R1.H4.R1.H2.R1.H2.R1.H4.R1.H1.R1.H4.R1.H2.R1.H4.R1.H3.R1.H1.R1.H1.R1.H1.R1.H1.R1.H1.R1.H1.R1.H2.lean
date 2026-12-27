import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1713281 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953518256) (lf 136905574121688) (lf 155655)) (node (lf 10403111059) (lf 5839151123) (lf 3539291) (lf 10403111059)) (node (lf 160532187676712) (lf 1135030266232471708) (lf 136349643374616) (lf 160532187676712)) (node (lf 97318524493969) (lf 68727060930605) (lf 138554169589866) (lf 97318524493969))) (node (node (lf 92919001391241) (lf 7047028807) (lf 3162371) (lf 92919001391241)) (node (lf 5838659591) (lf 12618104419557713788950) (lf 3391851) (lf 5838659591)) (node (lf 12416524455) (lf 194621209395299) (lf 1523770) (lf 12416524455)) (node (lf 8855301943827363070096) (lf 132507057856721) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 86321394720907) (lf 113263389532298) (lf 3178789) (lf 86321394720907)) (node (lf 3959660571) (lf 136904298930391) (lf 3391869) (lf 3959660571)) (node (lf 129204361715851) (lf 1908841) (lf 136351925076026) (lf 129204361715851)) (node (lf 66524816023593) (lf 134156727763122) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 927837190347636870) (lf 114912858300559) (lf 3375425) (lf 927837190347636870)) (node (lf 990878240020267148) (lf 190221686226970) (lf 105562780467216) (lf 990878240020267148)) (node (lf 1360112928808026126) (lf 1117020816129196200) (lf 128657222615126) (lf 1360112928808026126)) (node (lf 1414162721943142426) (lf 1117027414004367540) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 1204363) (lf 1745101) (lf 2072701) (lf 1204363)) (node (lf 14161240211) (lf 1744981) (lf 3514795) (lf 14161240211)) (node (lf 12081004712) (lf 1761487) (lf 113260167282716) (lf 12081004712)) (node (lf 132503030849681) (lf 139104127639725) (lf 138555109113976) (lf 132503030849681))) (node (node (lf 1138699) (lf 15638012103) (lf 3285391) (lf 1138699)) (node (lf 117657945956486) (lf 14430134423) (lf 3375473) (lf 117657945956486)) (node (lf 15637881001) (lf 16242262243) (lf 1835104) (lf 15637881001)) (node (lf 1378164161628233746) (lf 132506990739664) (lf 1378164161628233746) (lf 1378164161628233746))) (node (node (lf 918828892453707914) (lf 15906480331) (lf 3211559) (lf 918828892453707914)) (node (lf 221195) (lf 136903762043033) (lf 3359103) (lf 221195)) (node (lf 4094009387) (lf 13282160193960348811304) (lf 123158187999296) (lf 4094009387)) (node (lf 136901614280857) (lf 68727329415253) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 114908697059465) (lf 62127843434513) (lf 3211591) (lf 114908697059465)) (node (lf 1812127759) (lf 8389369941) (lf 126453501706256) (lf 1812127759)) (node (lf 96768768655502) (lf 1630362445917274154) (lf 138552827412566) (lf 96768768655502)) (node (lf 12550750362) (lf 8121147495) (lf 12550750362) (lf 12550750362)))) (node (node (node (lf 10134560903) (lf 56630687948871) (lf 1711436585662906428) (lf 10134560903)) (node (lf 117108257235091) (lf 14832836821) (lf 3342691) (lf 117108257235091)) (node (lf 127005338427527) (lf 15101305049) (lf 131951865233436) (lf 127005338427527)) (node (lf 106114751733905) (lf 1080994218401956012) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13624254603) (lf 15638143177) (lf 3482023) (lf 13624254603)) (node (lf 119309428007061) (lf 66526426882121) (lf 3424627) (lf 119309428007061)) (node (lf 58827831861259) (lf 13208400238713586106406) (lf 1982578) (lf 58827831861259)) (node (lf 133052988022930) (lf 1990771) (lf 133052988022930) (lf 133052988022930))) (node (node (lf 43433863553039) (lf 15906611405) (lf 3506479) (lf 43433863553039)) (node (lf 102814874558611) (lf 136904298930377) (lf 3473791) (lf 102814874558611)) (node (lf 15906218155) (lf 132506789404841) (lf 133053792796736) (lf 15906218155)) (node (lf 136901614182553) (lf 136905641320661) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 792713258540826760) (lf 132505178579089) (lf 3490127) (lf 792713258540826760)) (node (lf 532509) (lf 123709890928797) (lf 138548129792016) (lf 532509)) (node (lf 62126769446959) (lf 129758144512170) (lf 128658296356966) (lf 62126769446959)) (node (lf 68723570860077) (lf 7986798679) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 11208417415) (lf 127008023044231) (lf 16980541676) (lf 11208417415)) (node (lf 954862087519248530) (lf 9003002018649834406036) (lf 3178857) (lf 954862087519248530)) (node (lf 3825606697) (lf 1859683) (lf 1425454) (lf 3825606697)) (node (lf 7084346957107568115856) (lf 1657386792527921232) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 11476885643) (lf 5302231115) (lf 3244301) (lf 11476885643)) (node (lf 972878684850667656) (lf 66526963769369) (lf 3449251) (lf 972878684850667656)) (node (lf 129204361732267) (lf 127558852821190) (lf 123157785346106) (lf 129204361732267)) (node (lf 12416622741) (lf 13651122102529593851954) (lf 12416622741) (lf 12416622741))) (node (node (lf 96216999387275) (lf 1504246261309063238) (lf 3391803) (lf 96216999387275)) (node (lf 102265051635850) (lf 9150593986187708924056) (lf 85771570872336) (lf 102265051635850)) (node (lf 1433647) (lf 136905372803241) (lf 123159127523406) (lf 1433647)) (node (lf 1531963) (lf 139104933028053) (lf 1531963) (lf 1531963))) (node (node (lf 3422773267) (lf 8855378520966094717072) (lf 3391835) (lf 3422773267)) (node (lf 794649) (lf 139103053717661) (lf 105563317338136) (lf 794649)) (node (lf 106114751783085) (lf 68727060930667) (lf 138553901154406) (lf 106114751783085)) (node (lf 1441187618913452080) (lf 13872496543863466164280) (lf 1441187618913452080) (lf 1441187618913452080))))) (node (node (node (node (lf 141838208024582) (lf 178126521466952) (lf 136905574121656) (lf 141838208024582)) (node (lf 12013723795) (lf 133605092909203) (lf 3318163) (lf 12013723795)) (node (lf 1417385) (lf 1135030266232406172) (lf 1277980) (lf 1417385)) (node (lf 132503030849705) (lf 139104396091627) (lf 136355548954736) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 7047159881) (lf 3187075) (lf 110511187435657)) (node (lf 118207768879251) (lf 12618104419557713690646) (lf 3457387) (lf 118207768879251)) (node (lf 15637749927) (lf 133606435250403) (lf 1572928) (lf 15637749927)) (node (lf 1466419) (lf 132507057856689) (lf 1466419) (lf 1466419))) (node (node (lf 95118293082253) (lf 100344827939109294114947084) (lf 3195173) (lf 95118293082253)) (node (lf 3959644179) (lf 123709622509721) (lf 3416479) (lf 3959644179)) (node (lf 129205167022219) (lf 66528037642343) (lf 138550948364346) (lf 129205167022219)) (node (lf 66524816023577) (lf 133605831098546) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1187857) (lf 1712209) (lf 3522881) (lf 1187857)) (node (lf 120956816408724) (lf 190221015138330) (lf 113259361976336) (lf 120956816408724)) (node (lf 97318524510351) (lf 1117024664621220008) (lf 131955757547606) (lf 97318524510351)) (node (lf 102816351084699) (lf 1135041812513849524) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 9799024774) (lf 14228750536) (lf 68727329366077) (lf 9799024774)) (node (lf 14161436819) (lf 6241853525) (lf 3162467) (lf 14161436819)) (node (lf 1368103) (lf 1843297) (lf 117658213859356) (lf 1368103)) (node (lf 106114751766673) (lf 139104396091597) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 9597722763) (lf 14564335817) (lf 3293443) (lf 9597722763)) (node (lf 117657878806662) (lf 972895731106496662) (lf 3457393) (lf 117657878806662)) (node (lf 15637749897) (lf 1892455) (lf 1884262) (lf 15637749897)) (node (lf 133603213615283) (lf 132506990739632) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1171471) (lf 14832771277) (lf 3326251) (lf 1171471)) (node (lf 483355) (lf 136904298930389) (lf 3383707) (lf 483355)) (node (lf 4094042157) (lf 13282196222757367775272) (lf 126456722931776) (lf 4094042157)) (node (lf 106115288604825) (lf 68727597867093) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 114908697043081) (lf 132506252353743) (lf 3490125) (lf 114908697043081)) (node (lf 157231907782670) (lf 8389369933) (lf 128652524994576) (lf 157231907782670)) (node (lf 96218677297294) (lf 1630361895557480490) (lf 128657893703776) (lf 96218677297294)) (node (lf 35738222026781) (lf 8121147479) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 10134610055) (lf 47834057990151) (lf 1711436585126035516) (lf 10134610055)) (node (lf 99516339658901) (lf 16443449557) (lf 3359079) (lf 99516339658901)) (node (lf 95668787273862) (lf 15101305041) (lf 133051376877596) (lf 95668787273862)) (node (lf 132504104607913) (lf 1135037413930401964) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 10403045515) (lf 15638012041) (lf 3514795) (lf 10403045515)) (node (lf 828746454143238280) (lf 66526426882073) (lf 3252619) (lf 828746454143238280)) (node (lf 10994520702001000833034) (lf 128108608643271) (lf 2031736) (lf 10994520702001000833034)) (node (lf 4094074931) (lf 64329148424243) (lf 4094074931) (lf 4094074931))) (node (node (lf 5301723147) (lf 15906480269) (lf 3522863) (lf 5301723147)) (node (lf 102814874558603) (lf 123709622395033) (lf 3506559) (lf 102814874558603)) (node (lf 11879686285) (lf 136904835915977) (lf 136352327729216) (lf 11879686285)) (node (lf 864792845361676440) (lf 136905641320629) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 936828446616682632) (lf 132506252353737) (lf 3424599) (lf 936828446616682632)) (node (lf 794653) (lf 139103322218701) (lf 85772107743256) (lf 794653)) (node (lf 62125695688721) (lf 129758144315562) (lf 131956831289446) (lf 62125695688721)) (node (lf 68723570860061) (lf 2039929) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 13356032135) (lf 963883583378350214) (lf 16980541660) (lf 13356032135)) (node (lf 1237015) (lf 1761367) (lf 3260777) (lf 1237015)) (node (lf 7046832169) (lf 63229100089443) (lf 105564793733166) (lf 7046832169)) (node (lf 8855301943827497320616) (lf 1657386792527921200) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 13624369291) (lf 7181295691) (lf 3408159) (lf 13624369291)) (node (lf 972878684850651272) (lf 136903762043093) (lf 3187075) (lf 972878684850651272)) (node (lf 129205167038635) (lf 127558852821158) (lf 126456320278586) (lf 129205167038635)) (node (lf 16443187381) (lf 134706483716275) (lf 16443187381) (lf 16443187381))) (node (node (lf 96216999387271) (lf 1504246261309063182) (lf 3506491) (lf 96216999387271)) (node (lf 102264984453258) (lf 5570650139) (lf 95667175669776) (lf 102264984453258)) (node (lf 26941189316623) (lf 132506789159081) (lf 133054732320846) (lf 26941189316623)) (node (lf 33539064422427) (lf 139104933028021) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 10134659219) (lf 1728595) (lf 3440987) (lf 10134659219)) (node (lf 532497) (lf 139103053652125) (lf 113259898847256) (lf 532497)) (node (lf 97318524526737) (lf 62129722712141) (lf 131957099724906) (lf 97318524526737)) (node (lf 12953518256) (lf 13872496543863466033208) (lf 12953518256) (lf 12953518256))))) (node (node (node (node (lf 1138823) (lf 1679561) (lf 136905573990584) (lf 1138823)) (node (lf 14161207443) (lf 117661972979858) (lf 3375457) (lf 14161207443)) (node (lf 1482921) (lf 1843415) (lf 102265050841116) (lf 1482921)) (node (lf 106114751783057) (lf 132507057873069) (lf 138554572243056) (lf 106114751783057))) (node (node (lf 110512261243017) (lf 14027399367) (lf 3195139) (lf 110512261243017)) (node (lf 83573018345606) (lf 12618104419007622332438) (lf 3506539) (lf 83573018345606)) (node (lf 12416589993) (lf 15705358563) (lf 1687630) (lf 12416589993)) (node (lf 63225878454323) (lf 132507057660081) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 112710479126669) (lf 14027432139) (lf 3260709) (lf 112710479126669)) (node (lf 221203) (lf 136903762043081) (lf 3473789) (lf 221203)) (node (lf 1053937981860438154) (lf 66528037642313) (lf 113262583201856) (lf 1053937981860438154)) (node (lf 106115288703129) (lf 2007157) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 97316511015053) (lf 53331750412361) (lf 3178821) (lf 97316511015053)) (node (lf 120956816408716) (lf 1810525) (lf 117657408552976) (lf 120956816408716)) (node (lf 96768768688294) (lf 59930565173291) (lf 133055269191766) (lf 96768768688294)) (node (lf 12550815914) (lf 1135043461982617780) (lf 12550815914) (lf 12550815914)))) (node (node (node (lf 4764852231) (lf 1630279) (lf 1711436585663037532) (lf 4764852231)) (node (lf 86321931657363) (lf 14564368595) (lf 3260771) (lf 86321931657363)) (node (lf 1324114368224616454) (lf 6510288977) (lf 126454307012636) (lf 1324114368224616454)) (node (lf 132504104607917) (lf 139104396091565) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 10403029131) (lf 15638077641) (lf 3326211) (lf 10403029131)) (node (lf 101715094462613) (lf 1777753) (lf 3482023) (lf 101715094462613)) (node (lf 1400875) (lf 57731273482311) (lf 1917034) (lf 1400875)) (node (lf 133603213598867) (lf 132506990543024) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 3154255887) (lf 15906513101) (lf 3359023) (lf 3154255887)) (node (lf 3959644179) (lf 123709622493337) (lf 3408255) (lf 3959644179)) (node (lf 11879686315) (lf 136905372803303) (lf 128655746220096) (lf 11879686315)) (node (lf 136902151184553) (lf 68727597867061) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 114910844559501) (lf 132506252353741) (lf 3359055) (lf 114910844559501)) (node (lf 237593) (lf 8389369885) (lf 131951059927056) (lf 237593)) (node (lf 1450033) (lf 130307900334251) (lf 131956428636256) (lf 1450033)) (node (lf 68723839311931) (lf 7986896999) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 11208351879) (lf 12027736550504451858438) (lf 139104664527069) (lf 11208351879)) (node (lf 117108525703317) (lf 16443482325) (lf 3424615) (lf 117108525703317)) (node (lf 126455112851590) (lf 15101272273) (lf 136349911810076) (lf 126455112851590)) (node (lf 132503030800529) (lf 1135039063399170220) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11476787339) (lf 8560262142083443769480) (lf 3547567) (lf 11476787339)) (node (lf 972861642219094152) (lf 66526963769429) (lf 3375481) (lf 972861642219094152)) (node (lf 102816082665643) (lf 128108608643239) (lf 2064508) (lf 102816082665643)) (node (lf 12416622771) (lf 13651122103080490647634) (lf 12416622771) (lf 12416622771))) (node (node (lf 5301723143) (lf 8707854109071898132620) (lf 3162419) (lf 5301723143)) (node (lf 85772310036618) (lf 136904298930329) (lf 3539327) (lf 85772310036618)) (node (lf 15906250925) (lf 136904835915945) (lf 138551351017536) (lf 15906250925)) (node (lf 1116998273120764072) (lf 139104664576213) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 936845489248256136) (lf 123709085524113) (lf 3490135) (lf 936845489248256136)) (node (lf 204817) (lf 123709890863261) (lf 95667712540696) (lf 204817)) (node (lf 62126769446953) (lf 129207784521898) (lf 133056342933606) (lf 62126769446953)) (node (lf 68723839311917) (lf 66528306077785) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 7305658333200028598407) (lf 1035941177416278150) (lf 16980476124) (lf 7305658333200028598407)) (node (lf 5838675991) (lf 47834326425623) (lf 3342697) (lf 5838675991)) (node (lf 7046897705) (lf 194620672491619) (lf 131953073193006) (lf 7046897705)) (node (lf 8855301943827497320592) (lf 1657386792527724592) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 13624500363) (lf 5302214667) (lf 3490079) (lf 13624500363)) (node (lf 1269787) (lf 119311441764505) (lf 3219847) (lf 1269787)) (node (lf 102816082649227) (lf 127558852591782) (lf 128655343566906) (lf 102816082649227)) (node (lf 1515577) (lf 134156727894226) (lf 1515577) (lf 1515577))) (node (node (lf 113811198713999) (lf 1504246261309030414) (lf 3522875) (lf 113811198713999)) (node (lf 121506572230797) (lf 190221686292554) (lf 1179664) (lf 121506572230797)) (node (lf 1360113478899417102) (lf 136904835670185) (lf 138552290541646) (lf 1360113478899417102)) (node (lf 1414163272303001626) (lf 136905641074869) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 10403094675) (lf 5839167571) (lf 3473755) (lf 10403094675)) (node (lf 794641) (lf 1135030266232471756) (lf 123155503644696) (lf 794641)) (node (lf 132503030849709) (lf 68726792478797) (lf 133056611369066) (lf 132503030849709)) (node (lf 1581240) (lf 136905641238713) (lf 1581240) (lf 1581240))))) (node (node (node (node (lf 1204359) (lf 1745097) (lf 136904768684216) (lf 1204359)) (node (lf 12013756563) (lf 133055269986450) (lf 3490145) (lf 12013756563)) (node (lf 1482925) (lf 1843407) (lf 105563585773596) (lf 1482925)) (node (lf 132504104607919) (lf 139104127639757) (lf 136355683172466) (lf 132504104607919))) (node (node (lf 900812294115631238) (lf 14564270279) (lf 3227907) (lf 900812294115631238)) (node (lf 117657945956498) (lf 14564384979) (lf 3285391) (lf 117657945956498)) (node (lf 15637815465) (lf 16242229475) (lf 1753174) (lf 15637815465)) (node (lf 1378133375302656018) (lf 132506789224625) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 918828891648401546) (lf 14832738507) (lf 3326245) (lf 918828891648401546)) (node (lf 3959644171) (lf 119311441666201) (lf 3539325) (lf 3959644171)) (node (lf 1053944578930204810) (lf 66528037642281) (lf 117660629778496) (lf 1053944578930204810)) (node (lf 136902151184565) (lf 68727597867123) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 114908697059469) (lf 62128917192783) (lf 3342661) (lf 114908697059469)) (node (lf 120956816359564) (lf 8389402717) (lf 123154966773776) (lf 120956816359564)) (node (lf 96768768688270) (lf 1630362445917470794) (lf 136353804124246) (lf 96768768688270)) (node (lf 12550815898) (lf 8121147507) (lf 12550815898) (lf 12550815898)))) (node (node (node (lf 9597689991) (lf 47834058006599) (lf 1711436585663037500) (lf 9597689991)) (node (lf 99516071190675) (lf 14832804051) (lf 3309923) (lf 99516071190675)) (node (lf 127005338443943) (lf 1585320401323098192) (lf 128653330300956) (lf 127005338443943)) (node (lf 132503030833297) (lf 139104127393965) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 11476770955) (lf 14027399305) (lf 3350935) (lf 11476770955)) (node (lf 119307280490633) (lf 66526426882133) (lf 3391859) (lf 119307280490633)) (node (lf 58827831894059) (lf 13208400238713586335814) (lf 1966192) (lf 58827831894059)) (node (lf 102266662445202) (lf 132506722107568) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 5301739535) (lf 14027432077) (lf 3408175) (lf 5301739535)) (node (lf 3959644171) (lf 136903762026649) (lf 3441023) (lf 3959644171)) (node (lf 11611234445) (lf 132506789404873) (lf 131954281152576) (lf 11611234445)) (node (lf 136902151184537) (lf 139104933028083) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 114910844559497) (lf 123709085556881) (lf 3457359) (lf 114910844559497)) (node (lf 237585) (lf 139103322218709) (lf 136349106503696) (lf 237585)) (node (lf 35737416622097) (lf 129758144512202) (lf 136354475212896) (lf 35737416622097)) (node (lf 68723570860085) (lf 7986896983) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13355835527) (lf 127008023060679) (lf 139104597410012) (lf 13355835527)) (node (lf 954862087250813074) (lf 16443416725) (lf 3457383) (lf 954862087250813074)) (node (lf 3288670247) (lf 123709823844560) (lf 138548935098396) (lf 3288670247)) (node (lf 132504104607889) (lf 1974385) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 13624270987) (lf 1663051) (lf 3383707) (lf 13624270987)) (node (lf 972878684850667668) (lf 66526963769417) (lf 3424633) (lf 972878684850667668)) (node (lf 96218878664843) (lf 128108608413863) (lf 113262180548666) (lf 96218878664843)) (node (lf 16443154611) (lf 13651122103080490516530) (lf 16443154611) (lf 16443154611))) (node (node (lf 5301985295) (lf 43435743043599) (lf 3277107) (lf 5301985295)) (node (lf 102265051635858) (lf 136903761928345) (lf 83572547584016) (lf 102265051635858)) (node (lf 15906218125) (lf 136905372803273) (lf 117661569302606) (lf 15906218125)) (node (lf 1116994424494424216) (lf 139104664576181) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 936845489248239752) (lf 132506252353681) (lf 3359067) (lf 936845489248239752)) (node (lf 532505) (lf 139103322218653) (lf 1245208) (lf 532505)) (node (lf 62126769446929) (lf 1941613) (lf 136354877866086) (lf 62126769446929)) (node (lf 68723839311901) (lf 13872496543863466164312) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 84122371432583) (lf 1646665) (lf 3129462) (lf 84122371432583)) (node (lf 5838659603) (lf 12618104419557713788998) (lf 3359083) (lf 5838659603)) (node (lf 11879653543) (lf 194621209362531) (lf 136351119769646) (lf 11879653543)) (node (lf 8855301943827497287824) (lf 1657386792259289136) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 9887652997286160605194) (lf 7181262859) (lf 3522847) (lf 9887652997286160605194)) (node (lf 237595) (lf 123709622509769) (lf 3375485) (lf 237595)) (node (lf 129205167055019) (lf 127008761233574) (lf 131953878499386) (lf 129205167055019)) (node (lf 66524816023605) (lf 134156727894194) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 927820697673220230) (lf 1504245711217672206) (lf 3350935) (lf 927820697673220230)) (node (lf 121506572181645) (lf 190221686292506) (lf 102264245534736) (lf 121506572181645)) (node (lf 1360113478899384334) (lf 1080992019110232232) (lf 126458199326806) (lf 1360113478899384334)) (node (lf 1414163272302936090) (lf 139104664330421) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 12013707411) (lf 7718232147) (lf 3490139) (lf 12013707411)) (node (lf 794689) (lf 1008927826794610844) (lf 131951596797976) (lf 794689)) (node (lf 106114751783081) (lf 68727060930637) (lf 136355146301546) (lf 106114751783081)) (node (lf 1581232) (lf 136905641107641) (lf 1581232) (lf 1581232))))))
set_option maxRecDepth 65536 in
private def p1713281 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ce0b981770a35 0x5cc26d817109c1 0x136e133825882e7 0x159a28dc22b0415) (w 0xfa4197458b87e2 0x15b415c84fe865f 0x10d4231458d8b06 0x163e1a1853288c7)) (q (w 0xce225bc4b9096d 0xb1c10545918646 0x1136265844c858f 0x164e21b84c9083d) (w 0x13222cac4cb0909 0x10c424b45978996 0x165e2cb84b4892f 0x12a22ccc12306c5))) (q (q (w 0x1676264859b8996 0x5aa2cfc435087d 0x113425445a1827e 0x168e05e81e8889b) (w 0x1352269c4d3083d 0x10fe21f841f086a 0x16961f483eb0abd 0x162e2d2858b0aed)) (q (w 0x169629383eb0a65 0x169e29983e90a55 0x2a2d4c12f02b9 0x12ec22a41ad835a) (w 0x6a608081a90882 0xcde114833706c1 0xf9222ac1ed03f1 0x166c24945ab8376)))) (q (q (q (w 0x59c01b83728927 0x166e09c817d070a 0x4022d6c1b5035d 0xf02214c429088a) (w 0x7140844445879e 0x121e24484868b5f 0x11c2237c4ad08dd 0x34c00544718912)) (q (w 0x132c23b45b181a2 0x116e219845a88ef 0x11fa22cc4c308b1 0x11dc25f445b88b6) (w 0x80c21784668b67 0x133c20f45b5888e 0xbcc177820a899f 0x16e60aa81fe8b6f))) (q (q (w 0x72c2d745bb883a 0xaf615e82c68b5f 0x35e06c800901ad 0x2aa06cc1a303b9) (w 0x12e423942c78102 0x15a41f5858888e7 0x114e21a84528b13 0x16922dec17903fd)) (q (w 0x130c26045bf85aa 0x10ce219843c8b83 0x16fa21ec3070a49 0x10bc22345bf8586) (w 0xf3c202442f8202 0x110e2218100888f 0x170e0f3803903c9 0x7ea2e2c13f06e5))))) (q (q (q (q (w 0xc8c1b845c7830e 0x11b6265846c8b93 0x130c23c45cb890a 0x15e41a685848b9b) (w 0x17460c681fe8b9f 0x145a2e9c27f0ae9 0x154228bc1ed03d6 0xfb42b245d584fe)) (q (w 0x10c425543ed87e2 0x12ae12683948863 0x75a265c4cb093d 0x6c22ebc103020e) (w 0x17660f281e9010e 0x12c2226c44d0735 0xd403844b18972 0x9341c9402f805e))) (q (q (w 0x7522edc3af0756 0x79a2eec103020e 0x53408445df836a 0x178e25d84208bc3) (w 0xa257c4c3095d 0xda2210c4230842 0xeda211c437093e 0x5340a34437878e)) (q (w 0x113e261844e893f 0x127e0b5849f02d1 0x147a2f2c19303f5 0x117228fc541025e) (w 0xec1ba4435886a 0xdc1ba40398072 0x11340ae445d806a 0x179e14983e0889b)))) (q (q (q (w 0x59a251c4ad0945 0x1282256c15102aa 0xe941c845e98986 0x113e22784a0874b) (w 0x5c428e816f09d9 0xde4209416f82b2 0x14761bc839c8943 0x68224ac4b90929)) (q (w 0x49c1b044b9820e 0x82a1b0c3a9075a 0xdcc2a645eb85a2 0x101c0dd83e28bdb) (w 0x40c0ce45ef8802 0x6d40e9419d833e 0x1014094835e833f 0x49c20345f18802))) (q (q (w 0x17d625183688be7 0x11922dcc5b90955 0x119610180030bc6 0x178e0dd81250211) (w 0x7fc0fe812503ad 0x17de139820a83af 0x4022fcc2750415 0x89c10d45b58b6a)) (q (w 0xc041048302844f 0xc0e14a83bc8603 0x17ee01980150015 0xd761ae82c50801) (w 0x17f620081290809 0xfea2ffc4c30875 0xf9c1e3841f0b2e 0x18062e684cc8b2f)))))) (q (q (q (q (q (w 0x1192301c41f05ba 0xcf2302c239047a 0xe4a303c22d044a 0x64c1d5460984a2) (w 0x96c2e5830e8c17 0xde41b345cb84ce 0x11e62ff84788c1b 0x9f6140827d08c9)) (q (w 0xb3616982cd0415 0x17da2f5c2cb0bd5 0x2fc17045f784da 0x55430445ff8476) (w 0x792304c3af0752 0x3bc279460f836e 0x48c089461189ae 0xf02309c339067e))) (q (q (w 0xe6230ac1bb036a 0x133420f461784ce 0x130426184cc8c33 0x80a260c40d083e) (w 0x12fc207420388ce 0x130e0a8837488cf 0x13262648595061d 0x135223ac48908e9)) (q (w 0x167420f44cd886a 0x16761a1832e8b2b 0xd5419d8121080d 0xcec00d821a8c37) (w 0xcfa30fc3390c3b 0x10022ccc3390b32 0x32c0f04621869a 0x188e06582e083c3)))) (q (q (q (w 0xef41e181b707c9 0x1326264841e8c4b 0x107a23fc48908fd 0xf412044cd899a) (w 0x77201ec37106de 0x180416f41dd899a 0x4a40fd44cd883e 0x189e10882588c03)) (q (w 0x2a314c34107ed 0x10ac001462b8106 0x10b621680028857 0xa212c4250005) (w 0x11040804003884e 0x90e23582428203 0x107a213c4d5083d 0x1224121441f89a2))) (q (q (w 0x110625d848a8487 0x110a212c4bd0849 0x12cc0014443897a 0x11ae253848c8007) (w 0x10aa244c4a70935 0x117c225442b8906 0x10b622f842c8897 0xe9219bc123066d)) (q (w 0x3a412f43a5849a 0x11cc23782e3054a 0x1864267841f0b9a 0x117e11d862681d3) (w 0x1182241c2510759 0x16541ce448b8b26 0x76e0ed8368891b 0x126e0c681930211))))) (q (q (q (q (w 0xe4a181c28f0605 0xe4e1d483af02aa 0x1862253c3d10c41 0xbb42ff44b38b9a) (w 0x12f604582848977 0x1822268c27b0781 0xde424644d5869a 0x17fe16584a6891b)) (q (w 0x18260e381cd0211 0x106a1d9c3b30821 0x178e0fe81ff0bc6 0x16d2310c20f0c09) (w 0xe622dac38106fe 0xd3430f462786f2 0x2fc17682de8c5b 0x18c60d181e68c5f))) (q (q (w 0x25a319c16d03fd 0x18d607380e500fa 0x852301c23b0c05 0x99c2644215801a) (w 0xd2608e83488993 0xbe617c82fb0415 0xd1c1cf811907f1 0xfe613d82de8233)) (q (w 0xea231bc19703fd 0xeaa1d4c229044a 0x96231cc3ad045a 0xeba10ac25b042a) (w 0xc8c1b74197832e 0x18f61eb83be8c77 0xd261fb834907f5 0x96a1fdc42f0939)))) (q (q (q (w 0x6dc0d7442f846e 0xcfc114833a893b 0x18fe02984648453 0xc8c31d82470079) (w 0x34e06981e88c83 0x70422a41438286 0x6c089445582ea 0x7040ba81f88c87)) (q (w 0x10441e683cb0b6a 0xd3c1c941758826 0x1ec04c41c1840a 0xce203dc0b90176) (w 0x6c21c9c33b0c86 0xaec10541b18116 0xb3c10542bb858a 0x73c10042cf85ae))) (q (q (w 0xa44125851a85af 0xf361c4841c8797 0x101a28dc1d10211 0xf6c20d4643839e) (w 0x81c11685ee8c8b 0x133c25883b48c8f 0x192e1a083388c93 0xf8a326c3db0211)) (q (w 0x189a327c35f020a 0x6ac1e0462784ce 0xf3c20c465187a6 0x19561c684188ca7) (w 0x12f61de84bd077d 0x106232bc3d90415 0x81c17f46598712 0x197604185ac8cb7))))))) (q (q (q (q (q (q (w 0x182a2d5c5ab03f9 0x11e4075460b86a2 0x101a23cc0cb05c2 0x6ba32fc35503a2) (w 0x8241c846618506 0x199613f82a08cc7 0x79a333c27f053d 0x116c0ef4669835a)) (q (w 0x105e1c3841688b7 0x77a335c3d70835 0xe34304466d886a 0x19c60e684068cdf) (w 0x422339c1550831 0xb7a33ac1910316 0xc8c2cc46778182 0x19ee0b485188cf3))) (q (q (w 0x14ca33ec3c10a61 0xc8c1ba41c38386 0xd141a385b48cff 0xd1e0d58108868b) (w 0x1a0606280c90855 0x1a0e17a82f10415 0xef2325c3190c95 0x5a2146c293051a)) (q (w 0x5f40b3405b80b6 0x12b41d542938212 0x1a161228240895b 0xdd41b882490481) (w 0x6440e582008493 0x1a2607c84f68d0f 0x7fa0e2c1c503f9 0x1f4073468b8316)))) (q (q (q (w 0x55420e407d81ca 0x6ac1e983be8d1b 0xfd61fa840c8d1f 0x792348c10f02c9) (w 0xd82349c1e9010e 0xfbc332436184a2 0x17bc32785f08ccb 0x1a561bb839c8c9f)) (q (w 0x12761e1849d0779 0xbfa227c44f06d1 0xbfe20d841904a2 0xeda34bc12f0a59) (w 0x5c19f43b7895e 0xe3c20e44af802a 0x1a661c38418871f 0xf3c34c82bb0979))) (q (q (w 0x1964084428d851a 0x10142fe81b50d33 0xa361e783bf051a 0x138a226c1710899) (w 0x148a026c057009a 0x9a41cf469b82e2 0x1410d86128d3b 0x1a4c005469f8482)) (q (w 0x59c0b280150066 0x1a8e09a86a183d2 0x17ee0b385fb02c9 0x107420c829507c1) (w 0x1a9e114821a8d4b 0x151a354c323067d 0x592355c54b0422 0x792356c1250242))))) (q (q (q (q (w 0x17dc1d746af836a 0x1ac611d8258875f 0x1782359c23b04b5 0x93c02446b5824a) (w 0xe4235bc07100ea 0x4fc12446b984a2 0x13461e284d08d77 0x106a100c1cd0401)) (q (w 0xa1235cc4190d72 0x4440b446bd860a 0x9bc2fc46bf895e 0x1b060a881088bf3) (w 0xe6a351c1550d45 0x8c05a439b8686 0x81c2fb81c08d87 0x1b161c1841c8383))) (q (q (w 0xb821a6c34d0755 0xacc27b46c78476 0x8b41b146c98a66 0x81c10482788d97) (w 0x1b3e11d85808d9b 0x592368c4a90731 0x11a01ac169006a 0x39c20e802d04a6)) (q (w 0x9dc02646d381c6 0x48c0b446d584d6 0x73c0fe46d7824e 0x7a409e862a8db3) (w 0x172429846db83ce 0x4600880268b93 0x149236ec0930175 0x72436e46df80ae)))) (q (q (q (w 0x5541d242cf859e 0x199e1f78666874b 0x29e05380070151 0x7ea054c1510721) (w 0xc8c30e46e18bae 0x5440a3461d8b22 0xcc201ac165006a 0x8442bc41478422)) (q (w 0x8a41b146e38aba 0xc0c25e42298676 0xd2e1fd834a8dcb 0xfee2b883430afd) (w 0x17b2353c6a7067d 0xb8a2f6c2370476 0x8ec1b546e78476 0x1bae12980488dd3))) (q (q (w 0x1072376c03303d1 0xdec232438d871a 0x14c41e3853286f7 0x1b2636485268ddf) (w 0x1ae4352866307c1 0x8b411584068cc7 0xb7c26884108d4b 0x164c23f84bf09a3)) (q (w 0xac41fb46f189a6 0x10121a2c5b5068a 0x113c2d446f383a6 0xe8c201444f825e) (w 0x179432681fb0832 0x100a0fdc1fb031a 0x8ec2ac43a3879e 0x179633781fa8807)))))) (q (q (q (q (q (w 0x1952326c60903f5 0x6340fd83ab07fa 0x14820fdc5e50c9a 0xb402343ab8d2e) (w 0x149a2f2c0e701c6 0x1492326c4f7013a 0x139a32ac52d0d66 0x97a273c0f501f2)) (q (w 0x18f2337c21100ae 0x94c1ca463d8356 0x19c61aa86708d2f 0x9e1178069004d) (w 0x96c108823b0ae1 0x5cc2a746f584ba 0x4940cd416f82de 0x6160c281fe82e7))) (q (q (w 0x97237bc1c90a35 0x9a424646f98422 0x116e22d82e08df7 0x42237ec2e501c9) (w 0xc3a37fc17b0302 0x5040b343f587ea 0x1c0625786a68283 0x1012063c0c70841)) (q (w 0x19b4213470385aa 0x5de0bb869c8cdb 0x13462e085cd09a1 0xf022e0c1b50b8d) (w 0x17e418b43f987f2 0x1a7616a83d90b8f 0x31a382c3cf0835 0xadc18740c38186)))) (q (q (q (w 0xade0e381fc818f 0x36417380cb09a1 0x8ec31140d98196 0x5340aa837285cf) (w 0x1c1e0dd841889a3 0xbe22b2c3e70ac9 0x111c1d187050462 0x18642f4836a8e13)) (q (w 0x82a1b5c3ed0636 0xfbc2c3435b86b6 0x4f4069458787d6 0x4f60a881e881a7) (w 0x12c085815b0cf5 0xfbc298415b82da 0x1c2e1f8852a8bd3 0x4d4386c17b02cd))) (q (q (w 0x70e0e184f6826b 0xf6e1ed81c90809 0x422387c3cf0979 0xe7a388c3cf0bfa) (w 0x170c0a245958b2a 0xcc06a471383ca 0x87610e82aa8e2b 0x119238bc1a303b9)) (q (w 0x6ac3894465818a 0x1400380d48e33 0x79c0a181ac81ab 0x1400380da8287) (w 0x1c6e00980aa835b 0x3821acc359080d 0xbec1c7471d812a 0x147e28f857e8e3f))))) (q (q (q (q (w 0x159a2bfc0ff0a51 0x31a2b2c5870aca 0x7441ac40c784ca 0x7241e9840484cb) (w 0x159e385852686b3 0xfb42af83ef0ae9 0xcc60ad833087db 0xef41df808b0b59)) (q (w 0x157e10286788117 0x141a2bac57f0a45 0x4bc0f0458781e6 0x32411f82e283c3) (w 0x19e62d9840c847f 0x1c2e20c83d70935 0x2d2079c0f30a05 0x3f426e47218032))) (q (q (w 0x1c96192849c8e47 0x7f20d7c1af0781 0x1c8a393c5750b5e 0x15d40ff87270316) (w 0x3f427145758a52 0x1c8e39185288e4f 0x7f2394c4d103fd 0xf5c35c472b8396)) (q (w 0x3e427c472d820e 0x1fc04b472f81fe 0x19fc0a8863a80ff 0x6460c882008c77) (w 0x19fe07e80f909ad 0x1cc628a83eb0a15 0x158e2b183eb0b05 0x1ae22c1c24b05f9)))) (q (q (q (w 0xd442ed46738ce6 0x13020c9c1030326 0x55c375435186f2 0x9e00780268983) (w 0x5ba2edc1570d2d 0xfac1a2416f82b2 0x8ae1158646868b 0x139627283eb09dd)) (q (w 0x184407680f509b1 0x191e13486f88c23 0x4320e0c1c10415 0x110c0d484490002) (w 0x5840a581b3022e 0x4bc2d481e103be 0x43602c81408003 0x151208bc0ff0b0d))) (q (q (w 0x1b9c2a2412f81fe 0x4c40ef41418a9a 0x5860db841a8263 0x9020d4c6ab0a89) (w 0xc0c17e41b384c2 0x11640f680d8836f 0x7860b3851881b3 0x122130c12d0845)) (q (w 0x1284297442382a6 0x17f40cf83be8887 0x5dc297419f880a 0x14f20bbc52509ba) (w 0xc8c24e444986f2 0x2e40dc809888b3 0x13c26e4099816a 0x3c426c45878a4a)))))))) (q (q (q (q (q (q (q (w 0x32c16f45a981f6 0x19fc27384fc8d2f 0x4be097855889cf 0x128227ec0ff0a99) (w 0x100c0f686230b66 0x100e2a4856d0ad6 0x110e23b84bf0885 0x13e628380ed09f1)) (q (w 0x116a279c0f709e5 0x30611d80c103e6 0x11dc11d81db0d8d 0x1c5c37841db8996) (w 0x81410382fc83e7 0xc8c12881b688b7 0xc142bf41b78c82 0x92c241456b8a46))) (q (q (w 0x135425385828907 0x3f431b84dc894f 0x3f62b583050a52 0x8721b0c24b06c1) (w 0x10142d680070106 0x87614782950782 0xb9e296844305cd 0xb94221c0ff0805)) (q (w 0x15b607e83050a46 0x14722c1c6030a59 0xde40ed84a90c66 0x14bc29682e704ce) (w 0xb9418285250a52 0x148a173c56d01fa 0x32c0f9456d83da 0x16d4205811883e7)))) (q (q (q (w 0x13240638617056a 0x152c2a4834304ce 0x7b40f785450a9e 0x121c25484b503e6) (w 0x31e2d384d30b26 0x154c2d380d90c31 0xc140db80c70ade 0x31e17380fd05ca)) (q (w 0x134409286150211 0x9ec11b81ff03fa 0x173417282df05c2 0x3e427d40d98c32) (w 0x32c06c41198ab2 0x6dc2d382e7018e 0xd2a063c2e7060a 0xc3c313811b0446))) (q (q (w 0x99c24284a90a3a 0x15342a4837903b6 0x7bc0f885450a9e 0x3fc2a740d983da) (w 0x189c106864a81ff 0x132c21886b106ce 0x99c25f84c508da 0x46e11d84a106f2)) (q (w 0x100c09784fd01fe 0xcac18281b701b2 0x31c1f980fd05ca 0xde433c86c681b3) (w 0x4be06581de81ff 0x91c21a8373025a 0x104417e84c704a2 0xc1422183c5052a))))) (q (q (q (q (w 0x31c2f882e501fa 0x3f4182845b01b2 0xef206cc56d0a46 0x14ba0edc4010666) (w 0x7be29680cb01fe 0x4240f8c68b09cd 0x19c420281c7039e 0x424345872683e7)) (q (w 0x1a2c39142238ab2 0xc140f983d30212 0x7ce06380d90ce2 0xef41df81c70cc1) (w 0x64439342b5880a 0x8020c8c5590446 0x642100c1cd0be6 0x6462f883c503de))) (q (q (w 0x64410087290211 0x87410583d3048e 0x7cc182845b0be2 0x36407e81d905ca) (w 0x13ca063c535018e 0x1cbc29440d981e2 0x132407c84fe81fb 0x6462ba82d881f3)) (q (w 0x31c148831108b6 0x7ce11d860c83df 0xb2410ec6890a51 0x31e063831103de) (w 0x7be2a280fb09c5 0x2d208bc1170a51 0x18e2051c08d0146 0x81432d42238706)))) (q (q (q (w 0xaa432e844485cf 0x76e0ed82aa8553 0x14a21a5c49b0905 0x7fa1e9c30501e6) (w 0xf02201c56b030e 0x44c041860b082a 0xaac19e8019014a 0xc142ba834f042e)) (q (w 0x20c1d482aa8033 0xef424e83c3082a 0x6617c8019064a 0xcac06580570001) (w 0x10d430c85a70a5a 0x1a5c24085cd08a6 0x146400c827b0a4a 0x31c1d882e50806))) (q (q (w 0x60ec83d30ad6 0x4396857503ad 0x6063856b060a 0x661c1870b0445) (w 0x75c0b686950e0d 0xc342c681ff03fa 0x12a408c852901f2 0x22c0fe40838b26)) (q (w 0x169c3208323082a 0x76417285750106 0x31c17c8019060a 0x15ac1e980010033) (w 0xa3c15482aa8003 0x9441a983330416 0x42432c8653064a 0x10042fe82b5038e)))))) (q (q (q (q (q (w 0x15ac00083cf088e 0x16da000c0c703b2 0x31c0008529057e 0x33c06684248107) (w 0x854363800d08d2 0x1214236847709b6 0x8ec13385cb061e 0x14b4292852f0656)) (q (w 0xc4408b400d8b4e 0xaf407e408b8002 0x4188808b05f6 0xb9c0c8408b818e) (w 0x20c18580010522 0x33e0798082819b 0x20c185819709cd 0x8c417d82bd0796))) (q (q (w 0x33c063808b05f2 0x3e408c40f38002 0x87c079830b001a 0x33c17d82f9057a) (w 0x415682e50536 0x332006c083018e 0x36045800d0032 0xb1406382f9019d)) (q (w 0x13e2000c001001a 0xc14180400d81b2 0x148c07885028033 0x22e00085208107) (w 0x31e28480ed09f5 0x702066c62f0a11 0xb62067c2f105ea 0x36622d829109aa)))) (q (q (q (w 0x16a069c0d30cd1 0x16c4069405b8222 0x104021814481a7 0xbf412580d881e7) (w 0x36625382910592 0xc1422d836105f9 0x42207cc3250606 0xc942e081930b7a)) (q (w 0xa3c14a83030782 0x61c182848305fa 0x44e1a3871281fb 0x15d4089818d0dc1) (w 0x22c07c8193019e 0x3e600c856b01fa 0xbf2067c0cf01b1 0x148434783050696))) (q (q (w 0x3e406783250606 0x33e2b580190002 0x12a425f83f50c4d 0xde425284cb090e) (w 0x44419f40d984ce 0xa409940f98432 0x1244141844b0016 0x524181862501f2)) (q (w 0x18341b48319063e 0x8ec1bc811b01b2 0x150c29f85410a72 0xec417285370a7a) (w 0x1802014c1590656 0x44419e836302fe 0xc1401480d30432 0x4942eb81128053))))) (q (q (q (q (w 0x14842ba81ff03fa 0x4182845b0052 0x662b580cf0032 0x1b640fe81f10c11) (w 0x15ac00c83050053 0x169c2c185248033 0xc0c312827b05ca 0x7a206cc019064a)) (q (w 0x103405e84bf04c2 0x3e61bc823b01fe 0x3e429740fd878a 0x3e62f883c50a5a) (w 0x14b41de80fd0a5d 0x116c29a80f9054e 0x148418283250a4a 0x33c00c80d90002))) (q (q (w 0x6ac0eb400185ca 0x33e026815c8033 0x7f405e81bb07f1 0x6417281e703ae) (w 0x15d42d386190b9a 0x40db808b0ad6 0x15c0ae4001860a 0x19442fe86f281b3)) (q (w 0x15aa07cc28f052a 0x618280010052 0x15fa014c305022d 0x148c000802905ee) (w 0x3f602b825c8053 0x7fc0eb81870e31 0x75a07fc1fd0bae 0x22c01480ff0e5a)))) (q (q (q (w 0x3fe18285750002 0x75c31e836d0e0d 0x3fc00c81e503fa 0x15d4000808b0052) (w 0xa4407c4019860a 0x15d418283cf05fe 0x400c808b060a 0x76c06a80a48053)) (q (w 0xb9c17f85f1051e 0x1b040f48693060a 0x111c2fe81c7039e 0x7ec20c82510576) (w 0x641e7808b0052 0x15d40cf40298002 0xaec2008353064a 0x1abc08440a5879e))) (q (q (w 0x294146838906da 0xbec17b870906ba 0x7fa052c2f9079e 0x2940e386990ce6) (w 0x1c241ae840106ae 0xbec32982f90576 0x22c00c83cf0052 0x12cc25d40018002)) (q (w 0xa600a81148033 0xb8a045c4750545 0x3c11a40a58b9a 0xe8401e400f802e) (w 0x9fc06640d584da 0x1582066c5570aba 0x3e612d823b0dea 0x1b8c108862f0a19))))))) (q (q (q (q (q (q (w 0x3fe13f829b019a 0xca2089c3050a4d 0x16c0b286a70272 0x374039411782f6) (w 0x46e21980ea8233 0x5d2099c24d06e5 0x109c2c98463097e 0x176c073414583da)) (q (w 0x5d616683168293 0x13320bfc2450365 0x16c40a1418784fe 0x12c02b867a8287) (w 0x64e12382408323 0x17620cbc17d0959 0x70c291419f8d5e 0x6ce13f86488357))) (q (q (w 0x6de1b782450079 0x70630f82250671 0x276159809d0541 0x8a438086d70675) (w 0x76609c870c8387 0x101418884170bd5 0x3ac14e825e83b7 0xbdc2dd41f188e2)) (q (w 0x85e1db8618842b 0x8fc232421984fe 0x173417582e905c6 0x18643018213041e) (w 0x3a613f823b01d2 0xb8c07582570549 0x1b7406e85de8447 0x8a602282cd02ea)))) (q (q (q (w 0x1da118c5f5083d 0x66a11ac04504e2 0x119a11fc105020e 0x592123c3790b26) (w 0x134a014c1670052 0x8ec118416588e2 0x92e19181c08463 0x5020bbc1770a45)) (q (w 0x9fc37341418baa 0x95e29885250a5a 0x117a130c59d0a95 0x1ad40fe426782ca) (w 0x22c269427183fe 0x188c282408b8422 0x2ec2ee81728507 0x59c08f85a082e7))) (q (q (w 0x183c2ec428d827e 0xc9c35d428f8836 0x60402e80590d22 0x1c5202ec28d027e) (w 0xdc0bf4087810e 0xa46183857482ff 0x6da067c16f019d 0xbcc1c742958956)) (q (w 0x4ce12281328537 0x22e04585d30541 0x15a42e7845f0b01 0x16140b885548547) (w 0xe601c81e8854f 0x1532000c3090001 0xe64153817106f2 0x41c2ec42a7873e))))) (q (q (q (q (w 0xaae1ad83ae8553 0x2a605482a90721 0x16a428380ef09c1 0x600086e48567) (w 0x10da04ec3eb0139 0xbb406042b587ce 0xaee1d8836a8183 0x3520c3c3ef030d)) (q (w 0xfc413340d584d6 0x3a61f780e884cf 0x82c20d82510ca5 0x1bf2128c3cf06a6) (w 0x9ae17182dd017a 0xaf61f881650c8d 0xa3215fc0f903dd 0xdca162c6bb08ba))) (q (q (w 0x166c0be83ad0d0a 0xf20bec3850272 0x38c006403d872a 0xe601c82488593) (w 0x36c06b802d01cd 0x35e351841c805b 0xa2124c0cb0dcd 0x36a014c1090272)) (q (w 0x4dc0b540338066 0x2402f40db893e 0x32c336405f800e 0x14140fb85428273) (w 0xb407141f78a2e 0xdbc3608374805b 0xb9e012807a85b3 0x6a41cd84930b39)))) (q (q (q (w 0x6a62a9854b0a9e 0x38c0f3829700fd 0x5d417882aa80ff 0x8d60108277046a) (w 0xaae16886a5062d 0x72c16682e70b6d 0xbcc17782f7020a 0x140c07784dc8397)) (q (w 0x8b432b86ca85cf 0x180c21e42ed8206 0x194c2f4868d05ca 0xbc6296827f02aa) (w 0xbe60aa86530a61 0xdc2178c11305e2 0xbc42db8353064e 0x1a340aa8653029a))) (q (q (w 0xed418c839285e3 0x9fc33b847b0962 0x1374028864685f7 0x11f4237852b0a5e) (w 0x149417d827f0cee 0x10041e28503060e 0xbdc17281030a32 0x194c2f482f10d1a)) (q (w 0x5e40c581fb02aa 0x122c0fc405185f2 0xbc40b68407037a 0x7ac0aa86530bd2) (w 0x1a3417b85030a46 0x534154405180a2 0x14429081550ca6 0x2d2028c3050a4e)))))) (q (q (q (q (q (w 0x154a0a6c0b90372 0x1734329861907d6 0x17b40c382e10aa2 0x1cc430c418b8a8e) (w 0x1b1c28985cd0ca6 0x3c4285850f030e 0x7a428241eb8316 0x7ac05e80bf0196)) (q (w 0x13040a7843d06e6 0xc1c01581930092 0xbcc17b82e5060a 0x177c2f081e88057) (w 0x2f405f80cb0a0a 0x21c0f24193824a 0xf04289408783d2 0xb7c20a827b04fe))) (q (q (w 0x10ec28785cd06e6 0x11e407582370476 0x5ec03041eb85ca 0x26408480070012) (w 0x8dc14141f9829a 0x1784084808709a2 0x14140b181ea810f 0xb1c1c181e702e6)) (q (w 0x21c1ed8707036a 0x10ec2e686c70a1e 0x26c056801301d6 0xb94285850903f2) (w 0x21e0c981250096 0x26c2d2843f01d5 0xc4418283db029a 0x5540c540ad8096)))) (q (q (q (w 0x178407885450212 0x4940c98087015a 0xc14183802b00ee 0xc4c17782f705ca) (w 0x2ac04c402b8622 0x1d421180050012 0xbdc182802b00e6 0xc4418982f305de)) (q (w 0x12400280aa8057 0x23c38d810700e6 0xac05d80b900f6 0xbcc17782f7060a) (w 0xaca015c3110626 0x16da015c02b05ee 0xac17b82b30046 0x16bc34584dc8057))) (q (q (w 0x72c084404983fa 0xb9a03dc02b038a 0xac17b807b0d16 0x7fc02881d68057) (w 0x61427a407b820e 0x27430880c700ae 0x11ec2cf847301d6 0x149c17282df0902)) (q (w 0xc1417b802b0c9a 0x9fc2984087860e 0x14cc1828527010e 0x7fc0fe8193038e) (w 0x3b4280408f85ee 0xf0413d80870a2a 0xbdc0158193011e 0x71c0dd81b503fe))))) (q (q (q (q (w 0x8040eb408783fa 0xac03d80870212 0xbdc015800d0622 0x1ee2f485268057) (w 0x502043c2310a59 0x7c2047c5e90966 0xac429940998866 0xa2c050809f0c0a)) (q (w 0x782056c29f054a 0x5d2063c04b00ae 0x53615981418bf2 0x7f20b9c1ff0105) (w 0x140a0b9c173024a 0x20a0c5c4f701da 0x16ec084417382e6 0x5cc041802b038a))) (q (q (w 0x7f429141738316 0x62e084841b0376 0x64e2dd83cd011d 0x148c0ff867509b9) (w 0x3d40c9818b020a 0xac18380cb01ee 0x62e27b83050a4e 0x106c1e781d70a45)) (q (w 0xac0c5866b01ee 0x16ba0c5c52109ee 0x5cc0c581fd042a 0x2d401081088327) (w 0x240408157008e 0x25401680e301ce 0xb61f085e70412 0x39c36980450281)))) (q (q (q (w 0x72e0b9818b0056 0x6a40ebc0fb09b9 0xdb4356851902de 0xc6410583910c0e) (w 0xc5c1e1824d0bf2 0x23405885ad0d7a 0x4a409083af0396 0xc141838103024a)) (q (w 0xddc0c981730316 0xac20d83d5083a 0x162c0b280f88163 0x64c05881d48353) (w 0x5cc0c5841d005a 0x1142058c02b0836 0x26c085815f0236 0x8bc0d480b9067a))) (q (q (w 0x1340b78263045a 0x50428c8317044a 0x2f42fd82cd0416 0x54421e80e500fa) (w 0x1c7c1e6815502ae 0x62c1828307071a 0xf5420e819302e6 0xcf208dc02b0836)) (q (w 0x33c085851f0c52 0x133c22984b702be 0x6b410d85a5084e 0x94c18b80e5055a) (w 0xe440b78205049a 0x1340ac83c5060a 0x17dc0ba4157860e 0x10740c981570716))))))))) (q (q (q (q (q (q (q (q (w 0xac0c5841b07aa 0x6b4072415782e6 0xe44169821b04a6 0x49c0c18317067a) (w 0x14640878035074a 0x62c182830702ae 0x1164015841d02e6 0x62c369808d0d7a)) (q (w 0xac20d83d502e6 0x23435e8724806b 0x42401a83d50da6 0x106c01680b10236) (w 0xac0b9818b083a 0x6b402380e4806b 0x9405c80ab000a 0xd41c382cd0416))) (q (q (w 0x424369808d07aa 0x106c01680b10236 0xac0b9818b083a 0x1f40194005860a) (w 0x934129807301ca 0x42400280210282 0xb41ea80b10236 0x62c015841d0836)) (q (w 0x3ec2a5400582e6 0xb602782bd004b 0x148a01ac0fb0a45 0xf7c0e540b183ae) (w 0xac08380930836 0xaaa08dc1730316 0x1074126820b0a36 0xf640c582d5062e)))) (q (q (q (w 0x46c002802b0836 0x31c0e080f882af 0xca4269847105da 0xf340288151087a) (w 0x9342f48157071a 0xc1c20e841b0e0a 0xc5c13183050a4e 0xac08d800505aa)) (q (w 0x1a740bb40058316 0xfb41a0841f0862 0x9942fe81fd080e 0xc1418381d10cbe) (w 0x78c03f40518056 0xac369407f8bfa 0x79c06880970b8e 0x1c4402885d900fe))) (q (q (w 0x191408485fd07b2 0x3203fc02b000a 0x1914388810900a2 0x7f2028c07f0056) (w 0xffc20d407f839a 0x94419240d18056 0xf3c38783a303b6 0x11d4045411b860a)) (q (w 0xfb426985270c9a 0x22a0abc3550117 0xab416a82cb0236 0xca2045c0d1060a) (w 0x22c30f85eb070e 0x46c0ab82d1060e 0xab416a80d10596 0x10f4015841d060a))))) (q (q (q (q (w 0x1914084807f00a2 0x1bb400540518056 0x1a44093833d002e 0xa34193805f021e) (w 0x17609f805d058a 0x1fe002802b051d 0x22e291817101b1 0x109c229843d0a5e)) (q (w 0x17428c83050aca 0x1fc09680050212 0x144202ec30700a2 0x3662a780d181e2) (w 0x17603f827100b9 0x153c07b814109fd 0x146422980cf0116 0x4b409f81fd084e))) (q (q (w 0x106c0f281bb07be 0x17420e8161070e 0x1594002802b060e 0x17621e830500a2) (w 0x9fc10880ad05c5 0x15842be8571030e 0x11d430c85cd0462 0x2f430f856509a6)) (q (w 0x81409681e706c6 0xe44307810502c2 0x107420d866306ee 0x17401580050652) (w 0xc1c1828051087a 0x2f412b852680bb 0x1734002830703ce 0xc1402885650c32)))) (q (q (q (w 0x158410c857c80ff 0x8642ad408b8462 0x4b42ec40ad8aae 0x68c0b080ad0116) (w 0xddc002830700fe 0xac20d83c5083a 0x1b1418280510aca 0x3202ec02b00ba)) (q (w 0xac2f1400d829a 0x14bc2c7844c80ff 0x6c0a1408b80ae 0xd0429585910676) (w 0x15c045852f089a 0x1464006836d087a 0xe0c1c3812d027e 0x106c1ea807f0a46))) (q (q (w 0x14402e841d06ee 0xe2006c02b000a 0xc1c00681e50776 0x174015841b000a) (w 0x134c04c80a4801b 0x6e02b823b0c32 0xe629685a50a4e 0x146435081810161)) (q (w 0x2f4182843d0072 0x106c1eb810903d2 0x17403f800d0056 0x21a02ec00500a2) (w 0x17409685250b4a 0xc1c015841d06ee 0x361828051001a 0x3401580d70009)))))) (q (q (q (q (q (w 0x1c1401c851880a3 0x10f414d83050152 0x4f405e83cd071a 0x14006802b083a) (w 0x1cc0ce400580a2 0xc6c29d400d82a6 0xf141a8402b8a7a 0x14600f87208073)) (q (w 0xda415d83790af1 0x103c22a834480bb 0x21e08284b880ff 0x22e119812b06c5) (w 0x192204cc2eb0405 0x181424783c9063a 0x29611e823b0856 0x1234359816d018d))) (q (q (w 0x2b615b82708153 0x88a067c0df0175 0x17e206bc281013e 0x32c075410f87a2) (w 0xc6424b832e8237 0xfa42048625083e 0xf9c1e382468257 0x4fe0b286b0827b)) (q (w 0x14a20a0c6a90a61 0x142ba4143800a 0x7600e800a829b 0x50e0a686890285) (w 0x191a08dc0570235 0x28c2d2414d809e 0x133425f83b28147 0x20abc59303ba)))) (q (q (q (w 0x98c18b82e50072 0x8c418c812d0152 0x128c237837903e6 0x8442ce4001883e) (w 0xc8c2af803c8073 0x140c06085208153 0x30629685350756 0xc42fc803b0e39)) (q (w 0x39a018c26f0482 0xc4c020803b812a 0x70402b80f882b3 0x12a423882a70682) (w 0xc142c984d301b2 0x10f4194800504c6 0x1ee182807b060e 0x8438183dd0211))) (q (q (w 0x59c09b802f0dee 0xb5c0ac807b0a32 0x1c0a09bc5f904ee 0x1ea0b0c1c907ba) (w 0x1bfc28c82770cea 0x584189806d0076 0x1ec02c851880db 0x1b416b8159026e)) (q (w 0x136202cc2770bf2 0xa8c02784eb0032 0x1b540848519032e 0xc1406680f90096) (w 0x18642e6839704c6 0x1418384d308e2 0x59c0a780e68033 0x9c38d80b4819b))))) (q (q (q (q (w 0x334084402780be 0x146402682be80bf 0x254013805f019b 0xfb426984710032) (w 0xc1429883290c5a 0x584103831304c6 0xc5418386cd04ca 0x11c4066401985ae)) (q (w 0x159c01384d300be 0x642ff8083012a 0x5841898263060a 0xc5418386cd04ca) (w 0xc1c0f7401985ae 0x1be401284e880bf 0x159c02f84d308e2 0x14641a6804d0a4e))) (q (q (w 0x64084817d070a 0x584131830505ae 0xc5418386cd04ca 0x54c07382b28033) (w 0x9c14983130332 0x17843218401052e 0x1b341328019074e 0xc54182830702c2)) (q (w 0xc5432180b08033 0x9e0e780b0804b 0xcc24e833501b5 0x444257816a8067) (w 0xcc0f280d30776 0x20c03e80e50d7a 0x6842f083e309a2 0xc4c002819d010e)))) (q (q (q (w 0x93c122812706be 0x1b64183822d04f2 0x9400c85f70e06 0xb5c0584019804e) (w 0x14408a40198032 0x5a402580f8804b 0x3e2013c3050052 0xc14025817f05b2)) (q (w 0x3fc12c402984c6 0x6dc16c8149046e 0x10f41898263000a 0x1462019c30704ee) (w 0x3e402b806d004e 0x98c0e880250066 0x5841938531087a 0x9d432785f1052e))) (q (q (w 0x134c23f8471062a 0x141f6801904ee 0xd7a012c3050a4e 0x9420380bb0042) (w 0x1432785f1052e 0x6413a8277062a 0x17a40d98530804b 0xff40e08319004f)) (q (w 0x149c0128307078a 0x1a6c2ca4033860a 0x1361a0851901b2 0x4e41cc84490a85) (w 0x12a429181f701a2 0x1460b3812d0b26 0x1bc034804d03b2 0x4240f380b501c6))))))) (q (q (q (q (q (q (w 0xa1c0d88089010a 0xcc20082990682 0x9dc1898263000a 0xc54012865f0032) (w 0x149c2f481cf0392 0x1afc0054033860a 0x164036807b0a32 0x24404a81cf0652)) (q (w 0x9dc012820b0066 0x17e00c827504de 0x1a1434f81550219 0x9d418282d9036e) (w 0x1b6183810904de 0x1b419a81170099 0xa5c200805f0212 0x17a41058033012a))) (q (q (w 0xc1c0e481cf0a4e 0x9bc13a8263060a 0x9432f801904ee 0x9c2934033862a) (w 0x1b4406c40278632 0xddc29385e90b26 0x9c16c81b70062 0xc4c1318305060e)) (q (w 0xf14012865f04ee 0x1bc16b84070682 0x141f182970176 0x6401983150e06) (w 0x3842f48050804f 0x204293861303ce 0xca402c862b0016 0x1ac16b821b004e)))) (q (q (q (w 0x2ec0378069003e 0xc1c1f18297016e 0xc4c1318005060a 0x9400c827504ee) (w 0xcc20383410e06 0xf742fc401f862a 0x640198703003e 0x640878702803f)) (q (w 0xec2fc4025803e 0x73c08480830086 0x7c1ac802503a2 0x6618a83130032) (w 0x42400c868b03a5 0x17e41e883150bfa 0x11c0048096803f 0x9631a824f0bca))) (q (q (w 0x17f41e880830626 0x6418a81090402 0x640e94027803e 0xce01380318206) (w 0x1b340a986350c21 0x9c01985d103fe 0xc1c00f80190626 0x7fc0a98634803f)) (q (w 0x17bc09481d2804f 0x7c0028019062a 0xee2f286108067 0xc40e985fd052e) (w 0xc5418980330412 0x9c40cf40338032 0x9c09980c0808f 0x146421e86cd04f2))))) (q (q (q (q (w 0x141838179031a 0x11c05681ff0626 0xcc00c80050456 0xcc1008109003e) (w 0x1a2c0844027862a 0xce01383150402 0x11c407e40318062 0x16c023c51909a6)) (q (w 0xc9c19e820d0436 0x1362f48305060e 0x134c238819101f1 0x17a4026803d0c36) (w 0x4a409081250a4e 0x10f4019803103a6 0x8ac013827704de 0x141828307003e))) (q (q (w 0x7e00c831504c6 0x9e2bd80e90b09 0x19c03580890039 0x38c19a83330082) (w 0x20c1df83c101ce 0x224164401d8626 0x742fc8299050e 0x71c18982770be2)) (q (w 0xc1405381b9036a 0x6ec200822d0032 0x184200ec315003e 0xc1c13c824f01ce) (w 0x8b400c81b90626 0xc5400f81bb0802 0x9b401d4031803a 0x41c0dc801d0062)))) (q (q (q (w 0x7600c8313003e 0x148c00fc0f709ed 0x6600e801903fa 0x1f400ec6bd035d) (w 0x20c189820b049e 0xc600c800507ca 0x8142f2808d0039 0xc4c04180250062)) (q (w 0x76002801907ca 0x1792012c03509c1 0xc60dc80e7049e 0x4016824b0a99) (w 0x1554270855307d6 0x6418a8005060e 0x2da016c3050a4e 0x1b74049822f0022))) (q (q (w 0x3dc26b4011820a 0xc4016801101f6 0x17dc365843d0a5e 0xc54189801d020a) (w 0x153a008c0830032 0x13a200ec43d005a 0x13ac24a83230072 0x13c42728001099e)) (q (w 0x7407d84ef09da 0x12f4365843d0632 0x41c08183e50bee 0x149c00c83150022) (w 0x1fa008c005060a 0x12d425f81a505d2 0x164c10b818708c2 0x137c1e381ed0196)))))) (q (q (q (q (q (w 0x13bc27084ed09e2 0xc1429380fb04fe 0x159401280050032 0x17dc00c83050a62) (w 0xc8c29540118022 0x13742c38655029a 0xc1c26984710a5e 0x10f42d2852704c6)) (q (w 0x442d584bd0bee 0x7618280050032 0x14d413f86ef0c91 0x7429885270632) (w 0x1400c83050b4a 0x962c38654803b 0x17dc2dc801d036e 0x642d284d308e2))) (q (q (w 0xc141318011000a 0x35430e4011860e 0x35c302401d8646 0x83c10985210196) (w 0x149c027825d04b6 0x10cc2678473060a 0x1494269847f08e2 0xc1c008828904c6)) (q (w 0x137400c83050b4a 0x3a400085308023 0xc142d28527062a 0x59437c402d8032) (w 0x974310825a8063 0x17dc269828908e2 0xce131809f0142 0x181410b807901d5)))) (q (q (q (w 0xa2429886ef0866 0x9f42fb801d09a6 0x98c01885350a56 0x83c2d2803304e6) (w 0x8e411e85270426 0x1694269847104b6 0x96c16d82a504c6 0x11cc219847101d6)) (q (w 0x13c01984cf09a6 0x149c00c85a509ba 0xc1c0028263060a 0xce0b2825c803b) (w 0x14183863b0151 0x41c09d85d8806b 0xc6431883b88073 0xc1c2988039052a))) (q (q (w 0xc142d28011000a 0xabc30240118032 0xa8400880350aee 0x3ac05e82db018a) (w 0x134c23984b10866 0x740188237099e 0xcc109820f041a 0x642d284dd009e)) (q (w 0x46182852704c6 0x13c008816504b5 0xc1400c85a509ba 0xd4298401184c6) (w 0x83c14e8237014a 0x11c412e825b041a 0x284295853509a6 0xc400e8011013e))))) (q (q (q (q (w 0x642d284dd009e 0x1413183050a4e 0x134c23880248023 0x169413183070022) (w 0xc1c2928019060a 0x10ac34080d68023 0x4b41188321091e 0x760298055018e)) (q (w 0x8dc0db84c30529 0xc14183825b0352 0x10f400c8263000a 0x15ea012c01104ee) (w 0xe7414a857304ce 0xc1c00e816d02f6 0x11cc2c984a904c6 0x146423f8433099e))) (q (q (w 0x134c238802500ae 0x140088277087a 0x15e40008572803b 0xc54131800504ce) (w 0x60088277087a 0x72018c3fb0af5 0xc400ec1b706ee 0xc1c1a081c10002)) (q (w 0x4413b8019060a 0xc1c00e40338762 0x1254198401d8762 0x15c426785950422) (w 0x400e81a90af6 0x10f400c8263060a 0x76019801104ee 0x48c10681c3008d)))) (q (q (q (w 0x740e083630b32 0x641318305060e 0x4413b843d04ea 0x6418285a4803b) (w 0xb64063842e8067 0x41c081815102aa 0x1418381b7052a 0x4413b843d04c6)) (q (w 0x23c0f68580806b 0x4b4065824903be 0x4d42de81670056 0x15c13f85190dfe) (w 0x1b2c0e080250052 0xc1418381070206 0x109c21a847f0032 0x14c42698471006a))) (q (q (w 0x9dc21e8033003a 0x15c2014c0050022 0x172015c031028e 0x56c2ca40398476) (w 0x9401c80310056 0x125400c8263060a 0x9c20f84a3099e 0xcc2698471006a)) (q (w 0x4413b843d0a62 0x70c079402b800a 0x49c038802f0d6e 0x22c19b821b002e) (w 0xac0e0859906c6 0x641828307025a 0xd4008827504ee 0xbe01984d308e2)))))))) (q (q (q (q (q (q (w 0x83409380c704b9 0xc1c0e0859906c6 0x9d400c8263060a 0xc60088277087a) (w 0xe742ca836507f5 0x9401580c702da 0x9c014802f0062 0x134c2548471006a)) (q (w 0x1400e85310b26 0x9dc21e801904c6 0xc1429380330022 0x9fc1e38648803b) (w 0x15dc2bc8531004b 0x60436581c10002 0x15c0968519018e 0xc1c13386b30dd2))) (q (q (w 0x10f400c8263060a 0x44c00e801104ee 0xcc002841f0946 0xcc0b280350a5a) (w 0x32411e82e28003 0x9e06280d6803b 0xe7405f814b007d 0xdfc17084130486)) (q (w 0xc101843905d6 0x181412d8053085a 0x14c41918573004e 0x11cc219847108fe) (w 0x134c01284a9097e 0xc641f58593099e 0xe109820f0422 0x1814216809905b9)))) (q (q (q (w 0x10cc23f8027003a 0x9fc26784d308e6 0x15dc19185310aca 0x84410782130006) (w 0x7b40c285528007 0x442a080cb03be 0x9842a7401d8032 0x14fc2ce853a8053)) (q (w 0x7b40c280288057 0x418c801104ee 0x14c4191802b025e 0x125421a801d004a) (w 0x171418c84cf084e 0x7642558373025a 0x97402580fd0a32 0xa240018259046e))) (q (q (w 0x9dc21e80010bf2 0x98c00c801100c6 0x1592001c305000a 0x14d200ec58b0646) (w 0x11c40018025800a 0xc1400c801d09a6 0xe18285270002 0xc21e802d0a59)) (q (w 0x9c1be863e803b 0x83c109836704b6 0x10cc238847f0946 0x107c09f823b08e6) (w 0x158c2bd84cf09a6 0xa2418c8113003a 0x9dc21e80010bf2 0xc1413180190022))))) (q (q (q (q (w 0x14c1bd401d8006 0x84c359802706ce 0x11c423f84a3041e 0x107c09f84730866) (w 0x160436784cf09a6 0x742c485690b0a 0x17e414483190006 0x4413b843d0002)) (q (w 0x1418282630032 0xe1dd85308003 0x14c2002c12b0a61 0x6f40fe401186b2) (w 0xc7200cc2ad0b2e 0x110421080c30262 0x4041c08348803b 0x7b4207801d0932))) (q (q (w 0xd240fa813c803b 0x11ac2448429063a 0xcb400e81a708ae 0xa7411082b50c92) (w 0x10d426784b1097e 0x12d41fb811d084e 0x6fc1f383c70b26 0x27c05082ad0b2e)) (q (w 0x9e3338526803b 0x148c013801d0cc9 0x11d416185270032 0x6615683e709a6) (w 0x6f400c81fd0355 0x6615683f30b2e 0xfbc26984750cc9 0xb0416a85270c9a)))) (q (q (q (w 0x9415680190a66 0x3bc02484f68033 0x5d200ec50301da 0x3c429140258002) (w 0xc5a00ec503003a 0x19d2013c2cd019e 0xa140024029838a 0x1629981430a6a)) (q (w 0xae04a80df0b8d 0x1a0c04a80af0b8d 0x494013402d8046 0x840398075008a) (w 0x12a41cd852a805f 0x164c299833d06ee 0x16fc16a822704aa 0x2ac05c8311059a))) (q (q (w 0x14bc0308009006e 0x6540938181023e 0x40b6812500ca 0x1482004c021060a) (w 0x2d410f86db028a 0x37434180a30a66 0x1840e8802b05ca 0x14bc16680250016)) (q (w 0x8d40228041004e 0x14d4148800900ee 0x1a1c29180210286 0x742ba8001005e) (w 0xb3401580b48013 0xd0c0024025808a 0xb5429585330422 0x14bc19e80950032)))))) (q (q (q (q (q (w 0x65409380b30172 0x1c0128077024a 0x240098017002a 0x149400e8021005e) (w 0xc1429380010522 0x1cac05840058aea 0x10bc2684005800a 0x134c134852d08e2)) (q (w 0x16940b6852f0df6 0x42436c81ff0ba2 0x13740588587038a 0x15d418282910a4a) (w 0x1e00281430a6a 0x834295827f0281 0x8dc12f866f04d6 0x10c182852709a2))) (q (q (w 0x11fc2388007003a 0x114c0af810b09a6 0x14942ba86df084e 0x6a004c16d0522) (w 0x2429683ab0b46 0x109c229815d025a 0x14940b683050a4e 0x262ba82910dbe)) (q (w 0xc29085c300c1 0xe4c200844f001e 0xd4c1bc823b001a 0x1724341852d0046) (w 0x16942b383ef062e 0x55400485e10b7e 0x14d41cb823f0336 0x149c00085250286)))) (q (q (q (w 0xa40b68005060a 0x146436f801d000e 0x42001c5750522 0x149c2df85a507de) (w 0x1abc08d85208013 0x8c36186dd0136 0x1c00083170d06 0x134c219801d0126)) (q (w 0x14942ba83050012 0x114073400d8522 0x34007c311059a 0x109c229815d025a) (w 0x63c08480930012 0x146436f80030a5e 0x15d41828291003a 0xe0b68007000a))) (q (q (w 0x24c003800f0ae9 0x58c08c400d803a 0x51429085df0d5e 0x8c16786dd0a66) (w 0xb9434182f5043e 0x14bc004800d062e 0xc0bd81890212 0x50c29a80290a46)) (q (w 0x15d41828001003a 0x19f2001c007000a 0x2140f680cb02ae 0x8a4009800b0a42) (w 0x1d40da81bb0082 0x8c36186dd00ee 0x148c18b82e50d06 0x24c0ff8009001a))))) (q (q (q (w 0x400e81430a6a 0xc0038575060a 0xb434180e68013 0x42402180770046) (w 0x1400380030012 0x600e85750002 0x7fc001c0f70a45 0xa002c00109ee)) (q (w 0x427b80050cea 0x16000801e8007 0x13dc00180f509b9 0xc1436440038002) (w 0x40a185350b2e 0x7f40e38533037a 0x1e00180050a46 0x1c29482b90b2d))) (q (q (w 0x7f40de81c70a66 0x50c29a80050a46 0x16001800109ee 0x272003c0010439) (w 0x169413d84d308ea 0x14cc182867d0a4e 0x7f40da81bb038e 0x1400380f70a46)) (w 0x84f70006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1713281 : (runProg 5 (evenMask 217) (s1713281,get4 s1713281 0) p1713281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h31 h55 h61 h64 h79 h91 h94 h95 h109 h119 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s1713281 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z3118 u123 123) u128 128),(R u1 Z9 1)⟩,⟨(R u65 Z443 65),(R u45 Z2077 45),Z3741,(R u65 Z443 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2378 u109 109),Z3938,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1214,Z2768,Z4161,Z1214⟩⟩,⟨⟨Z184,(R u34 Z1802 34),Z3317,Z184⟩,⟨(R u15 Z530 15),(R Z2193 u47 47),Z3803,(R u15 Z530 15)⟩,⟨(R u82 Z998 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4034 u27 27) u91 91),(R u82 Z998 82)⟩,⟨Z1234,Z2897,Z1234,Z1234⟩⟩,⟨⟨Z275,(R (R Z1900 u97 97) u109 109),Z3488,Z275⟩,⟨(R u45 Z628 45),Z2255,Z3874,(R u45 Z628 45)⟩,⟨Z1065,Z2647,Z4063,Z1065⟩,⟨Z1412,(R (R Z2961 u123 123) u125 125),Z1412,Z1412⟩⟩,⟨⟨(R Z352 u79 79),Z1988,Z3614,(R Z352 u79 79)⟩,⟨(R Z719 u80 80),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3903,(R Z719 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2697 u114 114),Z4119,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z3015 u114 114),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1739 98),Z3177,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z2117,Z3763,(R u65 Z450 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u127 (R u111 Z2425 111) 127),Z3949,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1218,Z2788,Z4167,Z1218⟩⟩,⟨⟨Z194,(R u98 Z1828 98),Z3324,Z194⟩,⟨(R (R Z563 u79 79) u91 91),(R u111 Z2209 111),Z3826,(R (R Z563 u79 79) u91 91)⟩,⟨(R u82 Z1011 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4041 u27 27) u91 91),(R u82 Z1011 82)⟩,⟨(R (R Z1259 u17 17) u27 27),(R (R Z2906 u119 119) u128 128),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1937 98),Z3500,(R Z298 u66 66)⟩,⟨(R u45 (R u15 Z633 15) 45),Z2259,Z3880,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u18 Z1081 18),(R Z2670 u50 50),Z4070,(R u18 Z1081 18)⟩,⟨Z1436,Z2971,Z1436,Z1436⟩⟩,⟨⟨Z386,Z2021,Z3644,Z386⟩,⟨(R u15 Z735 15),(R u45 Z2335 45),Z3912,(R u15 Z735 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2724 u55 55) u61 61),Z4123,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 Z3023 63),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1763,(R (R Z3200 u61 61) u64 64),(R u65 Z116 65)⟩,⟨Z489,(R u98 Z2154 98),Z3774,Z489⟩,⟨Z962,(R u111 Z2462 111),Z3957,Z962⟩,⟨Z1225,(R Z2802 u114 114),Z1225,Z1225⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1839 98),Z3335,(R u65 Z227 65)⟩,⟨Z607,Z2231,Z3837,Z607⟩,⟨Z1043,(R Z2619 u55 55),(R (R Z4047 u27 27) u91 91),Z1043⟩,⟨(R (R Z1285 u81 81) u91 91),Z2912,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩⟩,⟨⟨Z310,(R u98 Z1948 98),Z3542,Z310⟩,⟨Z650,Z2266,Z3884,Z650⟩,⟨(R u82 Z1109 82),Z2680,Z4076,(R u82 Z1109 82)⟩,⟨Z1440,Z2994,Z1440,Z1440⟩⟩,⟨⟨(R Z400 u80 80),Z2053,Z3686,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z780 15) 16),Z2368,Z3917,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1191,(R (R Z2748 u119 119) u125 125),Z4153,Z1191⟩,⟨Z1509,(R u63 Z3035 63),Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1792,(R (R (R Z3225 u94 94) u125 125) u128 128),(R u65 Z128 65)⟩,⟨(R Z510 u66 66),Z2166,Z3793,(R Z510 u66 66)⟩,⟨(R u18 Z981 18),Z2488,(R (R Z4017 u27 27) u91 91),(R u18 Z981 18)⟩,⟨Z1229,(R (R Z2880 u55 55) u64 64),Z1229,Z1229⟩⟩,⟨⟨(R u65 Z237 65),(R u45 Z1854 45),Z3375,(R u65 Z237 65)⟩,⟨(R Z616 u80 80),Z2242,Z3861,(R Z616 u80 80)⟩,⟨Z1053,(R (R Z2641 u119 119) u123 123),Z4056,Z1053⟩,⟨(R u82 Z1328 82),(R Z2938 u61 61),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z329,(R (R Z1979 u47 47) u55 55),Z3591,Z329⟩,⟨(R (R Z668 u79 79) u109 109),Z2275,Z3896,(R (R Z668 u79 79) u109 109)⟩,⟨Z1129,Z2691,Z4105,Z1129⟩,⟨Z1447,Z3003,Z1447,Z1447⟩⟩,⟨⟨(R u1 Z423 1),Z2060,Z3735,(R u1 Z423 1)⟩,⟨(R u16 (R u15 Z784 15) 16),Z2374,Z3925,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1210,Z2755,Z4157,Z1210⟩,⟨(R (R Z1628 u31 31) u64 64),(R Z3093 u64 64),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3119 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z446 65),Z2106,Z3756,(R u65 Z446 65)⟩,⟨(R u82 Z906 82),(R Z2379 u109 109),(R (R Z3944 u27 27) u91 91),(R u82 Z906 82)⟩,⟨Z1215,Z2781,Z4163,Z1215⟩⟩,⟨⟨Z185,(R u34 Z1813 34),Z3318,Z185⟩,⟨Z542,(R Z2195 u47 47),Z3806,Z542⟩,⟨(R u82 Z1000 82),Z2525,(R (R Z4035 u27 27) u91 91),(R u82 Z1000 82)⟩,⟨Z1235,Z2898,Z1235,Z1235⟩⟩,⟨⟨Z287,Z1929,Z3489,Z287⟩,⟨(R u15 Z630 15),Z2256,Z3875,(R u15 Z630 15)⟩,⟨Z1069,Z2652,Z4064,Z1069⟩,⟨Z1413,(R (R Z2964 u123 123) u125 125),Z1413,Z1413⟩⟩,⟨⟨Z353,Z2011,Z3619,Z353⟩,⟨(R (R Z720 u80 80) u94 94),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3906,(R (R Z720 u80 80) u94 94)⟩,⟨Z1158,(R Z2699 u114 114),Z4120,Z1158⟩,⟨Z1490,(R Z3016 u114 114),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3195,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),(R u34 Z2128 34),Z3765,(R u65 Z452 65)⟩,⟨Z917,Z2435,Z3950,Z917⟩,⟨Z1222,Z2793,Z1222,Z1222⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1836 98),Z3325,(R u65 Z221 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R Z2220 u123 123),Z3829,(R (R Z564 u79 79) u91 91)⟩,⟨(R u82 Z1012 82),Z2594,(R (R Z4044 u27 27) u91 91),(R u82 Z1012 82)⟩,⟨Z1268,(R (R Z2907 u119 119) u128 128),Z1268,Z1268⟩⟩,⟨⟨Z300,(R u98 Z1942 98),Z3525,Z300⟩,⟨(R u45 (R u15 Z634 15) 45),Z2261,Z3881,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u18 Z1087 18),(R Z2671 u50 50),Z4073,(R u18 Z1087 18)⟩,⟨Z1437,Z2977,Z1437,Z1437⟩⟩,⟨⟨Z392,Z2045,Z3677,Z392⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u45 Z2337 45),Z3913,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),Z4136,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1503,(R u63 Z3024 63),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1764,(R (R Z3201 u61 61) u64 64),(R u65 Z125 65)⟩,⟨Z497,(R u98 Z2157 98),Z3784,Z497⟩,⟨(R (R Z964 u81 81) u91 91),(R u111 Z2463 111),Z3958,(R (R Z964 u81 81) u91 91)⟩,⟨Z1226,(R Z2804 u114 114),Z1226,Z1226⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1841 98),Z3337,(R u65 Z231 65)⟩,⟨(R Z612 u80 80),Z2233,Z3854,(R Z612 u80 80)⟩,⟨(R Z1044 u17 17),Z2623,(R (R Z4048 u27 27) u91 91),(R Z1044 u17 17)⟩,⟨(R u18 Z1293 18),Z2922,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1950 98),Z3543,(R u15 Z315 15)⟩,⟨Z652,Z2267,Z3885,Z652⟩,⟨(R u82 Z1114 82),Z2681,Z4077,(R u82 Z1114 82)⟩,⟨(R Z1441 u91 91),Z2995,(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨(R Z401 u80 80),Z2054,Z3719,(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2369,Z3918,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1192,(R (R Z2750 u119 119) u125 125),Z4154,Z1192⟩,⟨Z1510,Z3071,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1794 u97 97),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u65 Z130 65)⟩,⟨Z512,Z2170,Z3797,Z512⟩,⟨(R u18 Z983 18),Z2499,Z4019,(R u18 Z983 18)⟩,⟨Z1230,(R (R Z2881 u55 55) u64 64),Z1230,Z1230⟩⟩,⟨⟨(R u65 Z238 65),(R u45 Z1866 45),Z3462,(R u65 Z238 65)⟩,⟨(R Z617 u80 80),Z2252,Z3866,(R Z617 u80 80)⟩,⟨Z1058,(R (R Z2642 u119 119) u123 123),Z4059,Z1058⟩,⟨(R u82 Z1329 82),Z2947,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z332,(R (R Z1982 u47 47) u55 55),Z3595,Z332⟩,⟨(R (R Z670 u79 79) u109 109),(R u45 Z2294 45),Z3900,(R (R Z670 u79 79) u109 109)⟩,⟨Z1135,Z2692,Z4111,Z1135⟩,⟨Z1455,Z3004,Z1455,Z1455⟩⟩,⟨⟨(R u65 Z434 65),Z2064,Z3737,(R u65 Z434 65)⟩,⟨(R u16 (R u15 Z785 15) 16),Z2375,Z3928,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1211,Z2756,Z4158,Z1211⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z3094 u64 64),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1735 98),(R (R Z3120 u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z447 65),(R (R Z2112 u97 97) u109 109),Z3758,(R u65 Z447 65)⟩,⟨(R u82 Z907 82),(R u127 (R u111 Z2414 111) 127),Z3945,(R u82 Z907 82)⟩,⟨Z1216,Z2783,Z4164,Z1216⟩⟩,⟨⟨Z187,(R u98 Z1826 98),Z3319,Z187⟩,⟨(R (R Z559 u79 79) u91 91),(R Z2196 u47 47),Z3808,(R (R Z559 u79 79) u91 91)⟩,⟨(R u82 Z1007 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4038 u27 27) u91 91),(R u82 Z1007 82)⟩,⟨Z1242,Z2901,Z1242,Z1242⟩⟩,⟨⟨Z288,(R u98 Z1932 98),Z3493,Z288⟩,⟨(R u45 (R u15 Z631 15) 45),Z2257,Z3877,(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z1072 u81 81),Z2664,Z4067,(R Z1072 u81 81)⟩,⟨Z1432,Z2965,Z1432,Z1432⟩⟩,⟨⟨Z382,Z2016,Z3632,Z382⟩,⟨(R (R Z721 u80 80) u94 94),Z2329,Z3907,(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2707,Z4121,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z3017 u114 114),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1746,(R (R Z3198 u61 61) u64 64),(R u1 Z101 1)⟩,⟨Z486,(R u98 Z2145 98),Z3771,Z486⟩,⟨(R (R Z941 u17 17) u27 27),(R u16 Z2453 16),Z3955,(R (R Z941 u17 17) u27 27)⟩,⟨Z1223,Z2794,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1837 98),Z3327,(R u65 Z225 65)⟩,⟨Z594,Z2223,Z3830,Z594⟩,⟨Z1023,Z2597,(R (R Z4045 u27 27) u91 91),Z1023⟩,⟨Z1280,(R (R Z2909 u119 119) u128 128),Z1280,Z1280⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1943 98),Z3536,(R u15 Z308 15)⟩,⟨(R u45 Z637 45),Z2262,Z3882,(R u45 Z637 45)⟩,⟨(R u82 Z1103 82),Z2678,Z4074,(R u82 Z1103 82)⟩,⟨Z1438,Z2978,Z1438,Z1438⟩⟩,⟨⟨Z395,Z2051,Z3680,Z395⟩,⟨(R u16 (R u15 Z778 15) 16),(R u45 Z2339 45),Z3914,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1182,Z2733,Z4137,Z1182⟩,⟨Z1504,(R u63 Z3029 63),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1770 u33 33),Z3220,(R u65 Z126 65)⟩,⟨Z498,(R u98 Z2160 98),Z3787,Z498⟩,⟨(R (R Z967 u81 81) u91 91),(R u111 Z2466 111),Z3959,(R (R Z967 u81 81) u91 91)⟩,⟨Z1227,(R Z2805 u114 114),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z232 65),Z1850,Z3339,(R u65 Z232 65)⟩,⟨(R Z613 u80 80),Z2235,Z3858,(R Z613 u80 80)⟩,⟨Z1051,Z2624,(R (R Z4049 u27 27) u91 91),Z1051⟩,⟨(R u82 Z1316 82),(R Z2933 u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u15 Z318 15),Z1955,Z3553,(R u15 Z318 15)⟩,⟨(R (R Z666 u79 79) u109 109),Z2268,Z3886,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1115 82),Z2682,Z4078,(R u82 Z1115 82)⟩,⟨(R Z1442 u91 91),Z2997,(R Z1442 u91 91),(R Z1442 u91 91)⟩⟩,⟨⟨(R Z404 u80 80),Z2055,Z3722,(R Z404 u80 80)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2370,Z3922,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1200,(R (R Z2752 u119 119) u125 125),Z4155,Z1200⟩,⟨Z1515,Z3085,Z1515,Z1515⟩⟩⟩,⟨⟨⟨Z139,(R Z1795 u97 97),(R (R (R Z3227 u94 94) u125 125) u128 128),Z139⟩,⟨(R u15 Z519 15),Z2185,Z3800,(R u15 Z519 15)⟩,⟨(R u18 Z985 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4030,(R u18 Z985 18)⟩,⟨Z1232,(R (R Z2883 u55 55) u64 64),Z1232,Z1232⟩⟩,⟨⟨(R u65 Z239 65),(R u45 Z1867 45),Z3465,(R u65 Z239 65)⟩,⟨Z618,Z2253,Z3868,Z618⟩,⟨Z1063,(R (R Z2645 u119 119) u123 123),Z4060,Z1063⟩,⟨Z1394,(R (R Z2959 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨Z336,(R (R Z1983 u47 47) u55 55),Z3596,Z336⟩,⟨Z706,(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R Z3901 u27 27) u91 91),Z706⟩,⟨(R (R Z1153 u31 31) u55 55),Z2693,Z4113,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3007,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z437 65),(R u45 Z2065 45),Z3738,(R u65 Z437 65)⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z2376 u109 109),Z3931,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1212,Z2761,Z4159,Z1212⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z3112,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1736 98),(R (R Z3122 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R (R Z2116 u97 97) u109 109),Z3762,(R u65 Z449 65)⟩,⟨(R u82 Z910 82),(R u127 (R u111 Z2416 111) 127),Z3946,(R u82 Z910 82)⟩,⟨Z1217,Z2787,Z4165,Z1217⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1827 98),Z3321,(R Z190 u66 66)⟩,⟨(R (R Z561 u79 79) u91 91),(R u111 Z2197 111),Z3823,(R (R Z561 u79 79) u91 91)⟩,⟨(R u82 Z1009 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4039 u27 27) u91 91),(R u82 Z1009 82)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2904,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1936 98),Z3496,(R Z296 u66 66)⟩,⟨(R u15 Z632 15),Z2258,Z3879,(R u15 Z632 15)⟩,⟨(R Z1074 u81 81),Z2665,Z4068,(R Z1074 u81 81)⟩,⟨Z1433,Z2966,Z1433,Z1433⟩⟩,⟨⟨Z383,Z2019,Z3641,Z383⟩,⟨(R (R Z723 u80 80) u94 94),(R u45 Z2332 45),Z3909,(R (R Z723 u80 80) u94 94)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2721 u55 55) u61 61),Z4122,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z3019 63),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1751,(R (R Z3199 u61 61) u64 64),(R u65 Z115 65)⟩,⟨Z488,(R u98 Z2148 98),Z3773,Z488⟩,⟨Z950,(R (R Z2456 u47 47) u64 64),Z3956,Z950⟩,⟨Z1224,Z2799,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1838 98),Z3328,(R u65 Z226 65)⟩,⟨Z606,Z2226,Z3835,Z606⟩,⟨Z1038,(R Z2615 u55 55),(R (R Z4046 u27 27) u91 91),Z1038⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R Z2910 u119 119) u128 128),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1944 98),Z3538,(R u15 Z309 15)⟩,⟨(R u45 Z638 45),Z2265,Z3883,(R u45 Z638 45)⟩,⟨(R u82 Z1108 82),Z2679,Z4075,(R u82 Z1108 82)⟩,⟨Z1439,Z2992,Z1439,Z1439⟩⟩,⟨⟨Z398,Z2052,Z3684,Z398⟩,⟨(R u16 (R u15 Z779 15) 16),Z2367,Z3916,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1190,(R (R Z2747 u119 119) u125 125),Z4139,Z1190⟩,⟨Z1507,(R u63 Z3030 63),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1780,(R (R Z3224 u125 125) u128 128),(R u65 Z127 65)⟩,⟨(R Z509 u66 66),(R u98 Z2163 98),Z3789,(R Z509 u66 66)⟩,⟨(R u18 Z971 18),(R (R Z2487 u80 80) u128 128),Z3960,(R u18 Z971 18)⟩,⟨Z1228,Z2859,Z1228,Z1228⟩⟩,⟨⟨(R u65 Z233 65),Z1852,Z3341,(R u65 Z233 65)⟩,⟨(R Z614 u80 80),Z2240,Z3860,(R Z614 u80 80)⟩,⟨Z1052,Z2630,Z4053,Z1052⟩,⟨(R u82 Z1323 82),(R Z2935 u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u15 Z320 15),Z1971,Z3559,(R u15 Z320 15)⟩,⟨(R (R Z667 u79 79) u109 109),Z2269,Z3895,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1121 82),Z2690,Z4103,(R u82 Z1121 82)⟩,⟨(R Z1444 u91 91),Z2998,(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨(R Z405 u80 80),Z2057,Z3733,(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z783 15) 16),Z2371,(R (R Z3923 u27 27) u91 91),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1202,Z2753,Z4156,Z1202⟩,⟨Z1516,(R Z3092 u64 64),Z1516,Z1516⟩⟩⟩,⟨⟨⟨Z172,Z1799,(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64),Z172⟩,⟨(R u15 Z525 15),(R Z2191 u47 47),Z3801,(R u15 Z525 15)⟩,⟨(R u82 Z997 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4032,(R u82 Z997 82)⟩,⟨Z1233,(R (R Z2884 u55 55) u64 64),Z1233,Z1233⟩⟩,⟨⟨(R Z268 u2 2),(R u45 Z1872 45),Z3467,(R Z268 u2 2)⟩,⟨(R u45 (R u15 Z622 15) 45),Z2254,Z3873,(R u45 (R u15 Z622 15) 45)⟩,⟨Z1064,(R (R Z2646 u119 119) u123 123),Z4061,Z1064⟩,⟨Z1407,(R (R Z2960 u123 123) u125 125),Z1407,Z1407⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1984 u47 47) u55 55),Z3613,(R Z348 u79 79)⟩,⟨Z715,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3902,Z715⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2696 u114 114),Z4118,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3010,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z440 65),(R u45 Z2076 45),Z3739,(R u65 Z440 65)⟩,⟨(R u16 (R u15 Z787 15) 16),(R Z2377 u109 109),Z3936,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1213,Z2767,Z4160,Z1213⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z3113,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1713281 ok1713281)

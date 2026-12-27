import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1314553 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15705071722) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686289) (lf 53332555767837) (lf 8658034801)) (node (lf 10035389090457605750792) (lf 12684992669) (lf 1908965) (lf 3473751)) (node (lf 14832345237) (lf 120410282221707) (lf 1941613) (lf 3441023)) (node (lf 1044931881915957384) (lf 7852499029) (lf 134156727763122) (lf 14631026778))) (node (node (node (lf 10134560903) (lf 15033172054) (lf 10134560903) (lf 10134560903)) (lf 16308920467) (lf 139103053652125) (lf 3424537)) (node (lf 954862087250813074) (lf 696397) (lf 1071984270166999206) (lf 3539297)) (node (lf 1843359) (lf 14832771277) (lf 132507057627309) (lf 15369109520)) (node (lf 6862972516324592599178) (lf 53332287348821) (lf 134706483601589) (lf 14631067738))) (node (node (node (lf 2885804043) (lf 138553095848026) (lf 2885804043) (lf 2885804043)) (lf 11946737814) (lf 123160269373598) (lf 3391803)) (node (lf 14563877015) (lf 56630687948871) (lf 132506789404873) (lf 3244397)) (node (lf 1859747) (lf 53331750412305) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 15906218125) (lf 136903761928345) (lf 13872528070710125199416) (lf 119858445107246))) (node (node (node (lf 42333143965709) (lf 131956831289446) (lf 42333143965709) (lf 42333143965709)) (lf 103366643761306) (lf 15101272273) (lf 3162443)) (node (lf 102815008776339) (lf 14564335817) (lf 1630362445917274154) (lf 3309941)) (node (lf 127004935774343) (lf 63227757764691) (lf 1085498367650955440) (lf 123155772080156)) (node (lf 1071953480082866342) (lf 122610245066955) (lf 14020088509751603462204) (lf 126456320278586)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 16174686377) (lf 68725718556701) (lf 3187075)) (node (lf 5570224147) (lf 139100905906333) (lf 57731273482311) (lf 3391835)) (node (lf 10671546511) (lf 1053954476615417994) (lf 68727060930637) (lf 83572547584016)) (node (lf 58827831861259) (lf 14295916693) (lf 66528306159701) (lf 15436333158))) (node (node (node (lf 13355835527) (lf 15704342614) (lf 13355835527) (lf 13355835527)) (lf 4094107701) (lf 9298154428528259072156) (lf 3326245)) (node (lf 47830433718279) (lf 1745091) (lf 1908841) (lf 3408231)) (node (lf 1843357) (lf 8707854109071898132620) (lf 9298240007367613317292) (lf 133050571571216)) (node (lf 3020251149) (lf 53332287348761) (lf 9298276040563618513076) (lf 15435874339))) (node (node (node (lf 10403029131) (lf 128657893703776) (lf 10403029131) (lf 10403029131)) (lf 1531963) (lf 12986944728738600517712) (lf 3522875)) (node (lf 32437539397651) (lf 127007083520135) (lf 136905372803273) (lf 3441009)) (node (lf 1417385) (lf 53331750363153) (lf 132507192107241) (lf 131951596797976)) (node (lf 11142049619144025096206) (lf 51133398278219) (lf 136905574121688) (lf 126455514972206))) (node (node (node (lf 918828891648401546) (lf 131957099724906) (lf 918828891648401546) (lf 918828891648401546)) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 120409073901723) (lf 14564270217) (lf 131407546245291) (lf 3449251)) (node (lf 8486285992611741450374) (lf 50033618214931) (lf 64329148424243) (lf 131951865233436)) (node (lf 1450033) (lf 999920078253867162) (lf 139104127525053) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 1876046) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 139103322218715) (lf 3482023)) (node (lf 12013723795) (lf 581699) (lf 1612345848116068390) (lf 3539291)) (node (lf 999886538786652302) (lf 5167996941) (lf 139104396091627) (lf 95667175669776)) (node (lf 129204361732267) (lf 16443482325) (lf 68727597867093) (lf 16644292728))) (node (node (node (lf 13745036271623) (lf 16912449622) (lf 13745036271623) (lf 13745036271623)) (lf 16443154611) (lf 6510338135) (lf 3359023)) (node (lf 10671546515) (lf 1745101) (lf 66527500755017) (lf 3539303)) (node (lf 1843345) (lf 12322848423588720590862) (lf 16040943847) (lf 10604445720)) (node (lf 7315234829) (lf 66526426865689) (lf 2039929) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (lf 1414162721943142426) (lf 12987084341976316444752) (lf 3195205)) (node (lf 50031738724379) (lf 5973352521) (lf 8855486620552901755048) (lf 3539313)) (node (lf 1876141) (lf 132505178579089) (lf 132507192074417) (lf 10604478492)) (node (lf 1360112928808026126) (lf 12765570287955625001034) (lf 136905574121688) (lf 136351119769646))) (node (node (node (lf 43433863553039) (lf 133057014022256) (lf 43433863553039) (lf 43433863553039)) (lf 12685107373) (lf 8634112179769926238370) (lf 3490127)) (node (lf 8043492070650799079562) (lf 50033081294923) (lf 131407411962059) (lf 3219847)) (node (lf 3825606697) (lf 133605361361107) (lf 1666395641519685682) (lf 1294371)) (node (lf 62125695639569) (lf 1810525) (lf 139104060407996) (lf 704579)))) (node (node (node (node (lf 1543626759) (lf 16241279054) (lf 1543626759) (lf 1543626759)) (lf 12148170899) (lf 139103053766813) (lf 3293453)) (node (lf 14161436819) (lf 1630403) (lf 131407277777063) (lf 3440993)) (node (lf 10671562897) (lf 7315496973) (lf 139104127639725) (lf 9664315408)) (node (lf 102816082649227) (lf 12617996333166656897046) (lf 136905641320661) (lf 12483584058))) (node (node (node (lf 110512261243017) (lf 128657491050586) (lf 110512261243017) (lf 110512261243017)) (lf 11946737814) (lf 6376054863) (lf 3506479)) (node (lf 10330573028832560988180) (lf 1630279) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 811043) (lf 62127843434573) (lf 1974385) (lf 13087473688)) (node (lf 12685025453) (lf 136904298930389) (lf 70926621024345) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 16242221170) (lf 13624500363) (lf 13624500363)) (lf 102816351084699) (lf 15101321433) (lf 3342661)) (node (lf 120407060603027) (lf 14027399367) (lf 59930565173323) (lf 3473779)) (node (lf 10846892702916925472774) (lf 1008921229187940496) (lf 132506789224625) (lf 13087506460)) (node (lf 131403519221927) (lf 122610379350219) (lf 14020102025498824900700) (lf 12482953274))) (node (node (node (lf 711647915559436422) (lf 138554706460786) (lf 711647915559436422) (lf 711647915559436422)) (lf 139100906021037) (lf 860261) (lf 3342675)) (node (lf 1286173) (lf 58829174300683) (lf 1071986469458690218) (lf 3506557)) (node (lf 11342766217) (lf 1744981) (lf 134706483585203) (lf 1294403)) (node (lf 132503030849705) (lf 53332555816989) (lf 1949918) (lf 15033983072))))) (node (node (node (node (node (lf 1138823) (lf 16107724912) (lf 1138823) (lf 1138823)) (lf 16174686381) (lf 68725987057741) (lf 8658034785)) (node (lf 14026940559) (lf 16980091053) (lf 1941733) (lf 3490135)) (node (lf 8117414155484147122316) (lf 129206375243915) (lf 68727060930667) (lf 3473791)) (node (lf 1400875) (lf 14564368595) (lf 133605831098546) (lf 15033679968))) (node (node (node (lf 13355786375) (lf 827478) (lf 13355786375) (lf 13355786375)) (lf 133603213598867) (lf 8265136760400524181660) (lf 3522845)) (node (lf 954862087519248530) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3162467)) (node (lf 1286297) (lf 15906513101) (lf 139104127393965) (lf 126453501706256)) (node (lf 8633859947400709554314) (lf 66526426882133) (lf 139104933028053) (lf 15033172003))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 66524279119897) (lf 1843297) (lf 3440955)) (node (lf 14563877013) (lf 47834057990151) (lf 132506789404841) (lf 3285391)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 13577380161132188991536) (lf 15369175064)) (node (lf 8707709976289488486540) (lf 1008925627771322520) (lf 13872528070710125068344) (lf 123156980039726))) (node (node (node (lf 9887797121271134789642) (lf 133056342933606) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102816283967642) (lf 1013431976714764496) (lf 3244363)) (node (lf 120407194820755) (lf 15638077641) (lf 1630361895557480490) (lf 3252619)) (node (lf 11745419399) (lf 47834460741651) (lf 1085497268139327664) (lf 15369207836)) (node (lf 1071953480082866318) (lf 122610245001371) (lf 139104664527069) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 704590) (lf 1204363) (lf 1204363)) (lf 132503030800529) (lf 68725718491165) (lf 3293443)) (node (lf 82814444134824463330082835) (lf 9298010295745849426076) (lf 56631493189671) (lf 3440987)) (node (lf 14966579351) (lf 1679437) (lf 68727060930605) (lf 85771570872336)) (node (lf 90067113590792198824411146) (lf 14832836821) (lf 66528306159669) (lf 15704768618))) (node (node (node (lf 11208417415) (lf 16107044950) (lf 11208417415) (lf 11208417415)) (lf 7852204085) (lf 9298167940976408625308) (lf 3260711)) (node (lf 10268893331) (lf 1679561) (lf 66528037642343) (lf 3424615)) (node (lf 1253521) (lf 44535523139655) (lf 16175194347) (lf 136349106503696)) (node (lf 7315234859) (lf 66526426882121) (lf 9150688575524852891828) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 131956428636256) (lf 11476770955) (lf 11476770955)) (lf 1414163272303001642) (lf 12987084341976450695256) (lf 3350935)) (node (lf 50029725442067) (lf 109964519030918) (lf 136905372803241) (lf 3457393)) (node (lf 1482921) (lf 62127843385361) (lf 132507192107217) (lf 133051108442136)) (node (lf 1360113478899417126) (lf 51133398278171) (lf 16712106216) (lf 128654538260526))) (node (node (node (lf 918828892453707914) (lf 133056611369066) (lf 918828892453707914) (lf 918828892453707914)) (lf 68723570810909) (lf 106994141352965631956762658) (lf 3408207)) (node (lf 120409073868947) (lf 15638012041) (lf 130307900334283) (lf 3473785)) (node (lf 3825541159) (lf 63227757748243) (lf 63228563054643) (lf 133051376877596)) (node (lf 62125695688749) (lf 999920078253801626) (lf 139104597410012) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 15435874382) (lf 1597587) (lf 1597587)) (lf 63225878454323) (lf 123709890977949) (lf 3514795)) (node (lf 14161207443) (lf 614467) (lf 1612345298024710182) (lf 3318163)) (node (lf 10671595673) (lf 6241787981) (lf 132507057873101) (lf 102264245534736)) (node (lf 102815948431499) (lf 16443416725) (lf 68727597867061) (lf 16912728188))) (node (node (node (lf 22541666230281) (lf 123159932829786) (lf 22541666230281) (lf 22541666230281)) (lf 16443220149) (lf 6510338127) (lf 3408175)) (node (lf 10671546503) (lf 1876173) (lf 66527500754985) (lf 3211625)) (node (lf 1008893188419813520) (lf 12322848423038629232654) (lf 16040943791) (lf 10939990040)) (node (lf 11879686315) (lf 66526963769417) (lf 70926621122665) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 15436914790) (lf 13624270987) (lf 13624270987)) (lf 103916399648939) (lf 123710025212121) (lf 3227973)) (node (lf 50031738707987) (lf 7047159881) (lf 9150634525732254580904) (lf 3359091)) (node (lf 1876149) (lf 132506252353737) (lf 132507057856721) (lf 10940022812)) (node (lf 97318524510375) (lf 12765570287955625000986) (lf 2072701) (lf 138550143057966))) (node (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 12685107357) (lf 8929260084949279064226) (lf 3539279)) (node (lf 8043618172539944263826) (lf 58829174317131) (lf 131407411962027) (lf 3375485)) (node (lf 7046832169) (lf 133605361344659) (lf 1666395090623021106) (lf 1335454)) (node (lf 11879702701) (lf 53332555817045) (lf 1139544861982818492) (lf 1597526)))) (node (node (node (node (lf 2617368583) (lf 16643981390) (lf 2617368583) (lf 2617368583)) (lf 16308936883) (lf 139103322218709) (lf 3490065)) (node (lf 7748434236364146507923) (lf 1663171) (lf 128108608413863) (lf 3473761)) (node (lf 1302681) (lf 14027432139) (lf 130307900154029) (lf 9664380944)) (node (lf 129205167055019) (lf 12617996333166656798742) (lf 136905641320629) (lf 1597603))) (node (node (node (lf 900812294652502150) (lf 131956025983066) (lf 900812294652502150) (lf 900812294652502150)) (lf 1458342) (lf 15101321435) (lf 3522863)) (node (lf 10330573028832560988168) (lf 47834058006599) (lf 108807751456828358694338600) (lf 3441003)) (node (lf 1368227) (lf 53331750412361) (lf 70926084186161) (lf 10201186328)) (node (lf 15906250925) (lf 136903762026649) (lf 70926621024313) (lf 13087653934))) (node (node (node (lf 7453250302387237781643) (lf 16644874360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 846779546229620890) (lf 15101321425) (lf 3211591)) (node (lf 102814874558603) (lf 14564270279) (lf 59930564976683) (lf 3506547)) (node (lf 11745435815) (lf 1080978823225868432) (lf 1085498367919587536) (lf 10469621788)) (node (lf 96218744414351) (lf 122610379350171) (lf 14020102025498824900668) (lf 119859250413626))) (node (node (node (lf 783713206178758790) (lf 138555109113976) (lf 783713206178758790) (lf 783713206178758790)) (lf 139100906021021) (lf 893029) (lf 3359063)) (node (lf 10478164998020038606868) (lf 99739700883462732043010058) (lf 1071986469458493610) (lf 3359103)) (node (lf 15637749927) (lf 6241820755) (lf 133605898215603) (lf 1597598)) (node (lf 11879702673) (lf 51133398294557) (lf 8658067577) (lf 1876163))))) (node (node (node (node (node (lf 1204359) (lf 16241942642) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 53332555702301) (lf 8657969249)) (node (lf 7674638247921714299016) (lf 16980091037) (lf 2007269) (lf 3539287)) (node (lf 10671579287) (lf 129207314768011) (lf 62129722712109) (lf 3506559)) (node (lf 32438747504683) (lf 14832804051) (lf 2007157) (lf 1294437))) (node (node (node (lf 10134610055) (lf 1876054) (lf 10134610055) (lf 10134610055)) (lf 8929061900174174208146) (lf 9298167940976811344028) (lf 3178789)) (node (lf 1237015) (lf 1646787) (lf 1071984270166769830) (lf 3309923)) (node (lf 1286289) (lf 15906611405) (lf 8855504637150434525356) (lf 128652524994576)) (node (lf 8633913990596238000266) (lf 53332287348809) (lf 139104933028021) (lf 15033720928))) (node (node (node (lf 2885902347) (lf 15369764960) (lf 2885902347) (lf 2885902347)) (lf 66524279021593) (lf 53332555800657) (lf 3473723)) (node (lf 972861642219094152) (lf 56630687883271) (lf 136904835915977) (lf 3375473)) (node (lf 1384611) (lf 62127843418129) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 1433647) (lf 1117012018828214424) (lf 13872528070709319761976) (lf 11677769774))) (node (node (node (lf 95117487743115) (lf 136354877866086) (lf 95117487743115) (lf 95117487743115)) (lf 1548349) (lf 1859683) (lf 3293515)) (node (lf 102815008776331) (lf 14027399305) (lf 131407546245347) (lf 3375481)) (node (lf 15503581351) (lf 63228026200147) (lf 1990771) (lf 126454307012636)) (node (lf 1071953480082833550) (lf 999920078253867210) (lf 139104664527037) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 14630469710) (lf 1335435) (lf 1335435)) (lf 16174686353) (lf 123709890978005) (lf 3326211)) (node (lf 10134659219) (lf 1548465) (lf 1612345848116297798) (lf 3473755)) (node (lf 14966579343) (lf 6241755211) (lf 110016824868412175078228012) (lf 10604380176)) (node (lf 102816082665643) (lf 16443449557) (lf 68727329415253) (lf 16107421808))) (node (node (node (lf 13355901063) (lf 16241279062) (lf 13355901063) (lf 13355901063)) (lf 12685058227) (lf 1826911) (lf 3309863)) (node (lf 10671562903) (lf 1745097) (lf 62129454243913) (lf 3457383)) (node (lf 15100747921) (lf 12322848423588720623686) (lf 16175194343) (lf 138548129792016)) (node (lf 4094042157) (lf 66526426882073) (lf 9298262528114529304756) (lf 15704809578))) (node (node (node (lf 13624254603) (lf 133055940280416) (lf 13624254603) (lf 13624254603)) (lf 1414163272303001626) (lf 12987084341976450695248) (lf 3547567)) (node (lf 32437539397643) (lf 1646665) (lf 132506789159081) (lf 3482023)) (node (lf 1876137) (lf 62128917192721) (lf 132507192107185) (lf 136349643374616)) (node (lf 1360113478899417102) (lf 51133398212635) (lf 16712106200) (lf 131953073193006))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 68723570745373) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 120409073868939) (lf 8560262142083443769480) (lf 130307900334251) (lf 3506553)) (node (lf 2751782921) (lf 63228026183699) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 62125695688721) (lf 990912328639266970) (lf 139104597409980) (lf 639043)))) (node (node (node (node (lf 873787397950750854) (lf 15704342606) (lf 873787397950750854) (lf 873787397950750854)) (lf 63225878437907) (lf 139103053766869) (lf 3547567)) (node (lf 12013756563) (lf 680003) (lf 131407277777123) (lf 3375457)) (node (lf 1302685) (lf 7315529805) (lf 132507057873069) (lf 9664225296)) (node (lf 129205167038635) (lf 48934106587207) (lf 112434676543674628493180980) (lf 11677319203))) (node (node (node (lf 40133852274697) (lf 15369715802) (lf 40133852274697) (lf 40133852274697)) (lf 1098981675319574676) (lf 6376087639) (lf 3440943)) (node (lf 711652314142883974) (lf 1876181) (lf 66528037642313) (lf 3309929)) (node (lf 319523) (lf 1712209) (lf 16040911023) (lf 95667712540696)) (node (lf 12684992683) (lf 66526963769369) (lf 70926621122649) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 103916399648923) (lf 15101321437) (lf 3260741)) (node (lf 87421711769739) (lf 7047028745) (lf 9150666052578913616040) (lf 3391859)) (node (lf 1026919682631073954) (lf 132505178546321) (lf 132507057856689) (lf 95667980976156)) (node (lf 97318524510351) (lf 12765570287955624935450) (lf 70926889492541) (lf 13087752250))) (node (node (node (lf 96217938911371) (lf 138554572243056) (lf 96217938911371) (lf 96217938911371)) (lf 16980091067) (lf 8929278099347788546210) (lf 3162451)) (node (lf 8043618172539944263818) (lf 58829979639883) (lf 129207851638955) (lf 3391869)) (node (lf 7046897705) (lf 981901281160872082) (lf 134706483716307) (lf 11678236718)) (node (lf 132503030849709) (lf 53332555817037) (lf 25636634718) (lf 14631329882)))) (node (node (node (node (lf 4764852231) (lf 16912449614) (lf 4764852231) (lf 4764852231)) (lf 12550824083) (lf 139103322218701) (lf 3522833)) (node (lf 15944596496403) (lf 1728707) (lf 131407143526567) (lf 3490145)) (node (lf 1302673) (lf 14832738507) (lf 139104396091597) (lf 119856431841296)) (node (lf 129204361715851) (lf 12617996332616565440534) (lf 139104664576213) (lf 1335374))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 1458326) (lf 15101321375) (lf 3326265)) (node (lf 10268893333) (lf 56630151028807) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 1400995) (lf 62127843434569) (lf 70926084153425) (lf 10201251864)) (node (lf 12684992653) (lf 136904298930377) (lf 66527500640313) (lf 11677581358))) (node (node (node (lf 15944059559947) (lf 16913309820) (lf 15944059559947) (lf 15944059559947)) (lf 103366643826858) (lf 15101305049) (lf 3342663)) (node (lf 120407060603019) (lf 15638012103) (lf 1630362445917470794) (lf 3539315)) (node (lf 11342766215) (lf 1728595) (lf 1085498367919587504) (lf 10469687324)) (node (lf 131403384971431) (lf 121510733439131) (lf 14020102025498824769596) (lf 123157785346106))) (node (node (lf 1187857) (lf 12685058205) (lf 958565) (lf 3408215)) (node (lf 10478164998020038606860) (lf 99740291233316286277107722) (lf 1062978719843958954) (lf 3383707)) (node (lf 15637815465) (lf 7852433491) (lf 134156727894226) (lf 1294414)) (node (lf 16174686383) (lf 68725718605853) (lf 8658067569) (lf 15435874371))))) (node (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 11879653521) (lf 68725987057693) (lf 3162371)) (node (lf 1812127763) (lf 139100905971869) (lf 1892455) (lf 3359067)) (node (lf 14966579355) (lf 981896882577490058) (lf 68726792478765) (lf 3539327)) (node (lf 58827831894059) (lf 16443416787) (lf 68727597867123) (lf 1876126))) (node (node (node (lf 11208351879) (lf 15435874390) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 9298167940976811278492) (lf 3309861)) (node (lf 47830433718291) (lf 1679555) (lf 1071983720075411622) (lf 3359079)) (node (lf 15100780689) (lf 15906480269) (lf 9298226494919463764140) (lf 131951059927056)) (node (lf 3288703019) (lf 66526963769431) (lf 139104664330421) (lf 1876131))) (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 1405154423310975000) (lf 106390194929471084095537232) (lf 3506491)) (node (lf 1269787) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3408241)) (node (lf 1482915) (lf 62128917192777) (lf 13577380161131920359472) (lf 128653061865496)) (node (lf 26941189316623) (lf 1794139) (lf 136905641238745) (lf 15369355310))) (node (node (node (lf 95118293049483) (lf 138553901154406) (lf 95118293049483) (lf 95118293049483)) (lf 33539064438813) (lf 63229100089443) (lf 3342667)) (node (lf 120407194820747) (lf 15638143177) (lf 131407546245323) (lf 3424633)) (node (lf 15503515783) (lf 63228026216531) (lf 64329148555347) (lf 128653330300956)) (node (lf 1071952929991475342) (lf 8191345281055680184474) (lf 139104664395965) (lf 133053390143546)))) (node (node (node (node (lf 1597579) (lf 15033172046) (lf 1597579) (lf 1597579)) (lf 8855234388183685070992) (lf 123709890977997) (lf 3350935)) (node (lf 10403111059) (lf 1540272) (lf 1612345848116297766) (lf 3490139)) (node (lf 122606218043535) (lf 7315497035) (lf 110016824881924623227781164) (lf 10939924496)) (node (lf 96218878664843) (lf 14564368533) (lf 64329148440629) (lf 16241639538))) (node (node (node (lf 13356032135) (lf 16643981398) (lf 13356032135) (lf 13356032135)) (lf 12148170901) (lf 6510338139) (lf 3309867)) (node (lf 10268893319) (lf 1876169) (lf 62129454243881) (lf 3506535)) (node (lf 1843353) (lf 12322848423588720623630) (lf 16175194287) (lf 85772107743256)) (node (lf 7315267629) (lf 66526963769429) (lf 9298276040562678857908) (lf 16107462768))) (node (node (node (lf 10403045515) (lf 136354475212896) (lf 10403045515) (lf 10403045515)) (lf 1414163272302936090) (lf 12987084341976450662480) (lf 3178821)) (node (lf 50029725442059) (lf 5973286983) (lf 136904835670185) (lf 3506545)) (node (lf 1482925) (lf 132506252353741) (lf 132507192074449) (lf 138548666662936)) (node (lf 1360113478899384334) (lf 52232909905995) (lf 16712007896) (lf 133052584837166))) (node (node (node (lf 25839664226315) (lf 138554169589866) (lf 25839664226315) (lf 25839664226315)) (lf 12685107381) (lf 133606435250403) (lf 3457359)) (node (lf 6862900449933387776138) (lf 1663051) (lf 130307900137643) (lf 3187075)) (node (lf 7046766631) (lf 102158438020455122562727954) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 62125695672337) (lf 999919527894007962) (lf 139104597278908) (lf 1597518)))) (node (node (node (node (lf 1006706695) (lf 16107044942) (lf 1006706695) (lf 1006706695)) (lf 12550840499) (lf 139103053766861) (lf 3383707)) (node (lf 14161240211) (lf 811075) (lf 128108608643239) (lf 3408225)) (node (lf 15100797085) (lf 7315628109) (lf 139104127639757) (lf 13087408144)) (node (lf 129204227498123) (lf 12617996333166656897094) (lf 139104933028083) (lf 11678277678))) (node (node (node (lf 110512261177481) (lf 126458467762266) (lf 110512261177481) (lf 110512261177481)) (lf 12013854871) (lf 6376087631) (lf 3457327)) (node (lf 1253401) (lf 1026937276964864194) (lf 66528037642281) (lf 3359083)) (node (lf 352291) (lf 53331750412365) (lf 1080995317913796782) (lf 102264782405656)) (node (lf 15906218155) (lf 66526426767385) (lf 66528306077753) (lf 102266258800686))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 103916399583387) (lf 123710025179345) (lf 3293509)) (node (lf 120407194837147) (lf 99135754527527676485877768) (lf 1925227) (lf 3424627)) (node (lf 1368103) (lf 132506252353681) (lf 132507057660081) (lf 102265050841116)) (node (lf 131403519221931) (lf 12765570287405265141786) (lf 68727329366109) (lf 12482887738))) (node (node (node (lf 6420178585566483398790) (lf 136355683172466) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 139100906021045) (lf 827491) (lf 3277139)) (node (lf 8043618172539877081226) (lf 50033081278475) (lf 1071986469458690250) (lf 3416479)) (node (lf 11879653543) (lf 1089987672217763986) (lf 134706483716275) (lf 12483543098)) (node (lf 11879702697) (lf 68725987057755) (lf 1958111) (lf 15033172035)))) (node (node (node (node (lf 2617434119) (lf 14630469718) (lf 2617434119) (lf 2617434119)) (lf 16308986035) (lf 139103053717661) (lf 3391763)) (node (lf 46731190542357) (lf 1859779) (lf 1071984270166999238) (lf 3514795)) (node (lf 15100797073) (lf 15906480331) (lf 139104396091565) (lf 123154966773776)) (node (lf 129205167022219) (lf 1777753) (lf 139104664576181) (lf 1335382))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 1360022) (lf 14967070879) (lf 3359035)) (node (lf 10268893321) (lf 56630687899719) (lf 136905372803303) (lf 3178861)) (node (lf 1466531) (lf 62128917192783) (lf 70926084153393) (lf 119856968712216)) (node (lf 15906349229) (lf 136904298930329) (lf 13872528070710125199448) (lf 11677646894))) (node (node (node (lf 24740957921293) (lf 128658296356966) (lf 24740957921293) (lf 24740957921293)) (lf 103366643826842) (lf 15101305041) (lf 3424585)) (node (lf 120409073885339) (lf 13490512009) (lf 1630362445917470762) (lf 3277173)) (node (lf 15503532199) (lf 50033618231379) (lf 1085498367919390896) (lf 119857237147676)) (node (lf 792729753094504590) (lf 121510733373595) (lf 14020102025498287898684) (lf 15369453626))) (node (node (lf 10035389090457605750796) (lf 16980091061) (lf 1876195) (lf 3424599)) (node (lf 14832345243) (lf 129207314784459) (lf 1071985919098699946) (lf 3408255)) (node (lf 15637749897) (lf 6241853525) (lf 134156727894194) (lf 1294422)) (node (lf 132503030849681) (lf 68725987057749) (lf 8658067553) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f638f81ed0f85 0xcb243fc47b0a19 0x1232440c33f0866 0x123a441c291052e) (w 0xada442c1350272 0x1bf4353488785c2 0x1aac37486349113 0x211c255884e9117)) (q (w 0x223e37486e6911b 0x224637386e90d91 0x18c2449c46f093d 0x1ba434c46318dfa) (w 0x16fa44bc6e7112b 0x1bec2fa48998956 0x1bf4372489b8c2e 0x227e37e8694913b))) (q (q (w 0x1a54450c6fd0df5 0x229622788a38bea 0x1234453c8890dc9 0x18fa454c4ab1132) (w 0xd34391463f8dfa 0x184435648ab90c2 0x1b92457c493115b 0x22c62fa88a19142)) (q (w 0x221a459c17b09a9 0x1bf436248b58636 0x1b0245cc6fb116f 0xa8c28686530dc6) (w 0x186e34f861a9177 0x8f245ec19b03cd 0x58c11f48bf843e 0x18c436248c1815e)))) (q (q (q (w 0x231610f825c9187 0x231e41d83f90ed1 0xe5a464c7050be9 0xa7c27b48cb8572) (w 0xd3422748cd8536 0x23460c381cc919f 0x52469c7750eee 0x1a9a46ac13f0446)) (q (w 0x6dc2f648d7916e 0x14442ad48d9836a 0x1bd437b869691b7 0x1fcc3cf801491bb) (w 0x185e30b86f28fe7 0x19ba46fc69f0d39 0xcc438188e18d9a 0x1a7c33848e38bea))) (q (q (w 0x1e02472c6390ce3 0x37400a48e7886a 0x1bf434340d981b2 0x191a475c69511d3) (w 0x1bdc32046138c26 0x184e309868e91db 0x1e863fa87a10029 0x523fac8e90de5)) (q (w 0x52477c7b51012 0x523d2c7a50ff2 0x19623ccc7d50f32 0x183e31482a30c1e) (w 0xada314c7010be9 0x18da478c41d0836 0x10e441046378c22 0x2c07948f38866))))) (q (q (q (q (w 0x4c07740f381ea 0x10e43bf40f5801e 0x1e9c00a48f58efa 0x38c07380148f4f) (w 0xa6c14e83e491ef 0x120c24285ea91f3 0x23f6374867e91f7 0x1b4247fc6fd0cf5)) (q (w 0x18ea368c5470c2a 0x23f433649018c2a 0x24160c781e29207 0x1a52483c417056d) (w 0x1bdc37a490991fe 0x24360bd81549217 0x1f4c487c1f302a9 0x1f4a488c85d0f6a))) (q (q (w 0x552488c91103ee 0xa8a3cfc8250f3e 0x12142f648258c9e 0x1ed40aa49138906) (w 0x13c0f347b590ba 0x245e2cb85cc922b 0x972487c1f7121d 0x2466138828f0366)) (q (w 0x173c242859b1219 0x15fa486c13b0b9a 0x15412e491b890a 0x66c0f0491d84be) (w 0x39403a8110923f 0x248e0fe828e9243 0x13e2492c5970afd 0x1bf4334492788de)))) (q (q (q (w 0x1a22495c6951253 0x17ec3c946898dee 0x219c25f8874925b 0x1f4c0fe8874925f) (w 0x17fc2fd884e9263 0x1e0c30187909267 0x1804302884e926b 0x24e628e855e926f)) (q (w 0x24ee3c783670f01 0x8ea49ec8ad0d01 0x8ea49fc13b027e 0x5944878941845a) (w 0x239c3bf490f927e 0x59429a84a491cf 0x250e0b281e6927f 0x251614c829f094d))) (q (q (w 0x9824a3c4ab0921 0x24562fb8199122a 0x25263cb87bb0029 0x1e763f7879d0029) (w 0x252e3c784670f15 0x21924a6c4671091 0x15f24a7c8470c06 0x156a4a8c47f090a)) (q (w 0x4ec0b449538a42 0x157417184d282d3 0x7dc0f249558abe 0x1a7c382495782b6) (w 0x212c301887292b3 0x85c12e495b926e 0x12142e5495d84de 0x87411e495f8902)))))) (q (q (q (q (q (w 0xb9c2b049618156 0x1844365496385c2 0x1efc1d387d08c23 0x21441fe883292cb) (w 0x6fc27d49678ec2 0xc8c2944969836a 0x1bf435b496b8906 0x25be461854292db)) (q (w 0x190c4b8c6e90dad 0x22dc35b46438ade 0x25ce37e86d28d6f 0x1b4a35bc6b709bd) (w 0x1b942e246178c2e 0x25d624185268da7 0x18944bbc6ef0c0d 0x1e424bcc1430002))) (q (q (w 0x1bdc36a497b8b0e 0x1b5437b86a892fb 0x1b562b984930d53 0x24bdc97b0f25) (w 0x52303c6090c0e 0xa3a304c0b30162 0x242c363497f8366 0x260e0b181e69303)) (q (w 0x6924c2c0e30f49 0x1bdc31949878366 0xa3a320c6411313 0x2636104898b8516) (w 0x1f424c7c1490296 0x19224c8c7e9030e 0x11fc23946158c2a 0x18fc37944738282)))) (q (q (q (w 0x157c17183588c93 0x14c27f49938aba 0x10c4405499580a2 0x22dc3344997901e) (w 0x26662c285ea916f 0x266e2c282650bdd 0x12ac4cec34d0a8d 0x268628885ea933f)) (q (w 0xf94483c415120d 0x23ce47989969347 0x17ba4cbc38d0b55 0x14044cc49a58462) (w 0x1b3435e49998ada 0x78a4d3c6450d7b 0x93a4d4c1b50372 0x26ae27089a7934e))) (q (q (w 0x17ba4d6c6f70d71 0xe1c1bb49af84ea 0x26ce28085f09363 0x1b5e36b86e90d75) (w 0x92a4dac56d09ba 0x13042ad49b78c2a 0x230e46181cc9373 0x98235cc9890d71)) (q (w 0x14042ad498984ea 0x26f61c885f09377 0x26fe14d829d07dd 0x193c33ac6ef0ce9) (w 0x198637786609383 0x177a4e1c5871039 0x23fc36249c58a06 0x2726108823c938f))))) (q (q (q (q (w 0x1aaa4e5c5030a89 0x222c24949cd8dd2 0x25bc0e7488b83a2 0x273e20782b692df) (w 0x134a44ec89d0cd1 0x27462ad855f02fa 0x123a4e9c3bd056d 0x10344e748a7914e)) (q (w 0x27561d685c2939f 0x173a4ccc99909b9 0x5f42e749d78952 0x276e0ce81e693b3) (w 0x5231dc6d10c75 0x151a368c7390e66 0x1b142a246c98d92 0x44bb864e8e67))) (q (q (w 0xd401887398546 0x2e405d809f013a 0x14d429984708063 0x2e60a28014806b) (w 0x90205dc353056d 0x55c11d4145843e 0x277610f826292ef 0x50a4efc27104c1)) (q (w 0xe342f5460f8c1e 0x1ef421c87be93c3 0x1efc21a87c093c7 0x11c623f847093cb) (w 0xde0a68037056d 0x279e3de84330f85 0x109a4f4c2db0595 0x1b3a212c4250562)))) (q (q (q (w 0xe442be44278d3e 0x27b60cf89dc93d7 0x1f4a4f7c4110bdd 0x14c449349f18bde) (w 0xfbc18e83e8924f 0x27d610f858293e7 0x170a4fbc2190479 0x161c2e1c5f51142)) (q (w 0x27e6451844a9143 0xf444fdc6890dfd 0xbdc39c49fd8bea 0x6fc2f549ff85e2) (w 0xf9402b83089403 0x15e42d54a0387d2 0x49c1ad4a058462 0x49e15882ad08c6))) (q (q (w 0x1572293c3250a4d 0x24ac2234a078412 0x282e25f85609413 0xe6c506c909089d) (w 0xda41af8738941f 0x123425781589423 0x1c0c2fa44af8926 0x285635686cd1427)) (q (w 0x2ea4e9c3b913a5 0xfdc1ea40bb869e 0xf4c475844a942f 0x109e213869c9433) (w 0x16ba50dc21f0afd 0x5542e78a1d8a32 0x15f42c1823102be 0xab416e83750942))))))) (q (q (q (q (q (q (w 0x17dc27c82cb13d2 0x145426a4a1f88de 0x16842cc81551443 0x5542e68a209447) (w 0x15f42bf83830436 0x28860bd82b71446 0x552512c7bb06e9 0x15f42c18231143a)) (q (w 0x288415684c5144a 0x1e5c24f84a702f6 0x11bc2fb87bb0f8e 0x13e41828303143e) (w 0x1eec3e3879709fe 0xc0e005846f0bee 0x2876227892b0659 0x1f4a50fc5110fa5))) (q (q (w 0x287c3e64a2187ee 0x289630085fb143f 0x225633f88950895 0x289e30285ff143d) (w 0x57c514c4c30941 0x16740aa85291457 0xc0c2be81970b42 0xac43e3879708de)) (q (w 0xcfc3e643038bee 0x2a45084a2d889e 0xe6c1cb83f50676 0x1a54340844b089e) (w 0x1a9c35686fd0d9a 0x1ee42e584a9091a 0xb0421687c50f2a 0x1cd41f687c1145f)))) (q (q (q (w 0x274c1dd838b0f86 0x15f423285cd073e 0xf415887c70b32 0x1eec3de87bf0f92) (w 0x12c42464a318606 0x1a4c352846d13fe 0x2a405380010c16 0x46c39a4a338582)) (q (w 0x1a7c3578a33146b 0xd042278a1d0d3a 0x1e543dc811d0e22 0xb0401e842d0f8a) (w 0x1444510844a9467 0xcfc37e87cd0d2a 0x28cc1cd8a0f0cf6 0x10b426b83c70882))) (q (q (w 0x110c3df87bd0582 0x28861f889f8941f 0x259450787c107da 0x283e3e8842d06f2) (w 0x1f0c519c43d0ee9 0x283e2b28a0f146f 0x123251cc17702d1 0x283a51dc6a508da)) (q (w 0x283e18187c91462 0x28bc3e088f70ee9 0x274c1dd87c30e6a 0x1e5c2cc85cd073e) (w 0xf415887bb0f8e 0x27fa47bc3030f92 0xe6c1ea801f0962 0x19ec3438493091a))))) (q (q (q (q (w 0xda434f86fd0d5e 0x112c50c869d0d2a 0x3543e0875507f2 0x1ee44b28775087e) (w 0x31c21687c50f2a 0x1f443df87bd0582 0x1a1e09780b481ab 0x11941bc80d5146d)) (q (w 0x1f242fb805509fe 0x11943de88f70606 0x1efc507805509fe 0x289c3e140d58bee) (w 0x1f442cc85cd13a6 0x1f1c06a8303944a 0x1d5206ac2b10f76 0xff413288f78206))) (q (q (w 0x1bf437985d90bb6 0x1f4c51285f50df6 0x16741c983910fa2 0x1f042be85850b32) (w 0xc14026805709d6 0x136216850101aa 0x3562fa89590d05 0x27e24acc6ff0be9)) (q (w 0x6dc0d04a0f880e 0x17dc2c184ff11aa 0x1eec3e3830291ab 0xe6a513c2b10607) (w 0x1cd434f83ad0d06 0x26c05280ab1192 0x1eec00a8221085a 0x23c11e409b8f2e)))) (q (q (q (w 0x1efc3de82c10136 0x16042cc83930fa2 0x11bc3e48a270442 0x1eec026801511aa) (w 0x88400a409b8f2e 0x13ac2c1879711ab 0x136026809b0f76 0xfe43e9827b0ea9)) (q (w 0xfdc4f8809b87ee 0xd0408e871093e3 0x28bc17b8a1d1463 0xf1c22082c1085a) (w 0x28be3de87c30f7e 0x1f0451ec43f0ee9 0x15f42328a2f147f 0xe7c4e983bb0e6a))) (q (q (w 0x1eec3e385990b9a 0x2562517c7c90562 0x1764520c6f50dee 0x29160ae823e9487) (w 0x27c2523c3f713f1 0x1bdc37f49f187e2 0x25a40aa46ff8dea 0x16040ae825d0b42)) (q (w 0x27d410f814509da 0x196632c82a2828b 0x1bd437b86970895 0x1f4c1fb85d91493) (w 0x8fa525c5850b3a 0x287a526c49302ae 0x112c22783f7067e 0x1a9c50fc6fd0d2a)))))) (q (q (q (q (q (w 0x292c2be8465149a 0x1e5c3e084410c12 0xc21685010f76 0x110c3de87bf0582) (w 0x293e015823a8c13 0x8fc28a815d02a9 0xe6c3e680a514a3 0x1ba4372867f1132)) (q (w 0x17d437d87010dfa 0x1f1c3cb85850b42 0x259451e860894a7 0x295637985da8c13) (w 0x2942558a510f99 0x19fc355839b091a 0x1c04232821b0dd2 0x294c2fa857d0b02))) (q (q (w 0x23da33fc7c70f2e 0x25a40e085db04d2 0xe4c1c881550fa6 0x1e5c2c285a10b3a) (w 0x1f3247bc5010f8e 0x12340aa84ab0a2a 0x15f42c084650436 0x1ba437986ab11ee)) (q (w 0x17d437d87010dfa 0x29140a287b701ee 0x19fc1d68735015e 0x1400187c70f2e) (w 0x18243e1843b087a 0x1f443de87bf0582 0x1342fb842d145e 0x1eec18340f78f92)))) (q (q (q (w 0x294c3e841458562 0x2594304c57d0b32 0x1efc3e187bd0582 0x15f42cc81450876) (w 0x10b43e480f709d6 0x28a207bc04d0006 0x5160aa852902c2 0x288c24f802f0941)) (q (w 0x16842ce81450292 0x586158846f0afa 0x1340b08a2701ed 0x1363e387970bee) (w 0x12ac07bca150919 0x154c2e441618f9a 0x19fe1dc85cc89d7 0x23de37d889f088d))) (q (q (w 0x15f450ac4e50bf1 0x289e02685991447 0x235e2a088d70919 0x1a0a514c4ab067e) (w 0x1bfc2ef4a2f8d3e 0x292c51146ff8bea 0x29464b28501086e 0x14ac231811f06b5)) (q (w 0x20c02d8014823f 0xd6c11080f30382 0x160c4fa81270a52 0x14ac274811f08c6) (w 0x16741c682b109ca 0x1f1c3cb85f90722 0x1f0c511804d0f76 0x1f043de8a2714a2))))) (q (q (q (q (w 0x4b41ad4083809a 0xe442fc852b08c6 0x185438340f38562 0x4b62fa8251024f) (w 0x9a412686490bbd 0x25400a80ed0f6e 0x3643aa80c70422 0x1f4c2c087970f76)) (q (w 0xf941f884150722 0x134280808307de 0x36627385f88107 0x1502041c083009a) (w 0x1f3425588991122 0x15dc30446498f92 0x1f243de82c10106 0x20c50a85828107))) (q (q (w 0x1efc4f28a23009a 0xb043de4083809a 0x28562cc85cc8c13 0x1cd2513c39f12ca) (w 0x16643e883ad01e6 0x289c3e18a23073e 0x20e02687bf0106 0x932079c33508c5)) (q (w 0xe445114a2784d2 0x20e041804d07ca 0x19263e6833f0c91 0x20e02680d90105) (w 0x3661cd86cd0d01 0x29462a08427088d 0xa3a529c2590341 0x57c2504a578412)))) (q (q (q (w 0x14c402685f894b3 0x274c3e1404d8106 0x1f1c3e685cd0c0a 0x19fc3e140838f76) (w 0xc0c026467f8bfe 0xe7c2e7404d8562 0x150422383038952 0x113252dc7bd067e)) (q (w 0xb411f4a5d867e 0x12ac2e787d094bf 0x111c2a0839f0952 0x296a530c7bd067e) (w 0x1bd437b86970d8e 0x15f42c285af0bb2 0x296e3e387d30bfa 0x172c1cf84a914a1))) (q (q (w 0x25945284a638b9a 0xcfc53187d10956 0x86c52d85770f7a 0x1f243e685fd0a02) (w 0x1f4c1fb842f0a26 0x1eec02682b70a2e 0x1b1c5304a5b8f8e 0x176437a86f70d2e)) (q (w 0xfdc52d85810b0a 0x1f342fe8501085e 0x145c3e985130f92 0x1f1c3dd804d056e) (w 0x1d5408b87748d8f 0x1bf437985d907fa 0x17f42c285f50df6 0x1f3451184370fa6)))))))) (q (q (q (q (q (q (q (w 0x144c36387c30f7a 0x1f1c3dd82b70a2e 0x2262511c501009a 0xac0b448b19162) (w 0x1ab252dc23b047a 0x294249839f01b2 0x8ec11e8157121a 0x1f0c5198a2281b3)) (q (w 0x15452946ad8d8e 0x1232363c58309fe 0x17d42548701139a 0x1f342fe85770b96) (w 0x235a2bbc4650f92 0x15dc06c48d78952 0x1b1c2328a290fa2 0x1efc3e187bd0582))) (q (q (w 0xfb421685f70876 0x1e5c35687c107ca 0x146c192831f0a02 0x145c3e987cd0bfa) (w 0x13415b85130f92 0x296206cc7c70f76 0x5542d786ad898e 0x14c42be85830462)) (q (w 0x145c28d80d908de 0x1f1c3cb804d056e 0x15e4531404d8f76 0xe7c22340d98c0a) (w 0x1bdc11d890d0d2e 0x15fc2c285d90dea 0x13943de833f01b2 0x1f34302804d0a02)))) (q (q (q (w 0x146c3e983f70bf2 0x173206cc42f0a2e 0xadc1c186c7870e 0x1eec3e380d90deb) (w 0x271c1cb40d9809a 0x181419f82c10a82 0x1b3434d844e938f 0x288e2a086cb8d96)) (q (w 0x25944e3c9c70f79 0x3643e884ab0f7e 0x1341ae85010f9a 0x3663e1842f0f92) (w 0xb041cb8a1f0cf5 0x14ac2fc4a1f8f7a 0xe5a06cc0d914a7 0x283619f8431141a))) (q (q (w 0x1a942e7846d11ad 0xe8415186570d26 0x28341cf88d7874a 0x1ee43de833f0582) (w 0x135c2b287c50f2a 0x1f24026835d0a02 0x1f4c2ff830b0f9a 0xdc415b85130a2e)) (q (w 0x1f043df87c70f76 0x29663e1804d01b2 0x1f444b284ab138d 0x144c3e68a59138f) (w 0xdc43df82b70862 0x1f1c3e180d90f82 0x1341ae85010f76 0x17f42fa40d98f92))))) (q (q (q (q (w 0xe5c341869f0e0a 0xc8c3e98463073e 0x1efc1ae8517064a 0x274c363468393c6) (w 0x182434146c7856e 0x3643e686c70f7e 0x1f243e387bb009a 0xe1427584628c13)) (q (w 0x144c15b89d3070e 0x1343dd87c70c12 0x4843ba44eb81b2 0x118c09783c48c13) (w 0x1a0e19183250562 0x193a363c8b90be9 0x193e15186a30dde 0x13ae275868301b1))) (q (q (w 0xe14231813106b5 0x1f1c27582b70706 0x294c06c804d0f76 0x13ae2bc823c81b3) (w 0x28341cf88d712c9 0xc2c3de833f0582 0x15943e287950f72 0x1341ae850109ae)) (q (w 0x1efc3e686050f92 0xe1c2e689c68d07 0x1efc34182b70706 0xd7428087bb0f8e) (w 0x36421687c9009a 0x1a0e06c8a370f9a 0x1bd2382c3830b99 0x1f1c3dd86830a26)))) (q (q (q (w 0x259450f46f5809a 0x364216835d0dea 0xadc3df83710f82 0x1f1c3dd86830a26) (w 0xe5a37ac7c9009a 0x4bc39a48b981aa 0x1f4445c88d7875a 0x1f0c3de82c10b9a)) (q (w 0x364216835d0dea 0xadc3df83870706 0x1f1c3dd86830a26 0x1f4206cc7c9009a) (w 0xe1c06c8a250b9a 0x1a0c28982b70706 0x36602687bb0f8e 0x17e2341c0930479))) (q (q (w 0x131c2e746f58a62 0xadc28d8154938f 0x271c2e683870b36 0x2c0d084fe941b) (w 0xadc1ba831f0a36 0x287c04988be943f 0x287e298846f06ea 0x283650f83831419)) (q (w 0x166c50fc21b0afd 0x146c3568155144b 0x1f1c3cb8371056e 0x14c4237804d0f76) (w 0x283406c451b81b2 0x1f1c3dd804d0a36 0x194c151451b8f2e 0x283610d81548ca7)))))) (q (q (q (q (q (w 0x127c250802f0595 0x127c45984a694b3 0x13540bd8a5e9167 0x22cc3dd8a590596) (w 0x36423785310a36 0x12fc2e4451b8f8e 0x29642618a0c94c3 0xe1c2bf853108de)) (q (w 0x146c28a8513056e 0x1343dd87c70f2e 0x1722026c0d908de 0xbc52f40d9870e) (w 0x298e2cb85ea8a37 0x29960c182ef09f5 0x1bec37e86950899 0x23c45314a678bea))) (q (q (w 0x17f430287d30f86 0x160a534c7bb0f8e 0x103c1f24a6b89e6 0x6c2494a6d85fe) (w 0x1a94316846d095e 0xe8415186570d26 0x19bc2238331074a 0x1ba436686950d56)) (q (w 0x1bec38087030dfa 0x10c43e287950f72 0x28ea257c33f0582 0x284430584ad0d26) (w 0xbdc1b480190002 0x220419883970736 0x1bf435786690cf6 0x111c34e86950d3e)))) (q (q (q (w 0xbde19f82c10862 0x173c256c17b09a1 0x18b61d48a348c17 0x12bc2fa466f85ee) (w 0xc2c26b85650f7a 0x1f2402687cd14d2 0x1b361fb87bf0862 0x12bc3df84310be9)) (q (w 0xbfc1f283f10f7a 0x135c2b286cd0f82 0x1f1c3dd82b70616 0x1343e68a690f7e) (w 0x16142ee44af8f92 0x1602381c5cd0d9b 0x1f0a51ac59b0436 0x12be2578a3b8c12))) (q (q (w 0x1f043e182f70f79 0xfc4483841d073e 0x1f4c2cb8a630b9a 0x1e543dc84af14df) (w 0x1f2426b85650f8a 0x1f1c3dd82b70616 0x1343e68a690f7e 0x11041fb866e895f)) (q (w 0x1f143ca87b90f86 0xf1c3df87cd0f92 0x1194246466f8f7a 0x1594519866e94e3) (w 0x1eec15b830b09ae 0x1343e68a690f8e 0x24242234a73895e 0x15dc4bb49098736))))) (q (q (q (q (w 0x1c0437486ab0926 0x1ef423282c10bea 0x29cc3e082ff09ee 0x1efc3e387bb056e) (w 0x1f2402687cd14d2 0x29bc25785f7085a 0x1e543dc8a690f7e 0x13426b85650f8a)) (q (w 0x1eec15b830b0f92 0xa8a257c7cd0f8e 0x1a4c15e85778cae 0x50c2328627091a) (w 0x16442c981710afa 0x22642e285470b0a 0x1a7c37686af0d9e 0x2944223850b0d3a))) (q (q (w 0xaf619f84ab0c02 0x12342c284650af9 0x1ba437286ab1132 0x180437d87010dfa) (w 0x8c42d746ab8956 0x3da367c57d0b06 0x10d43de86ed8582 0x1f343e884ab0c02)) (q (w 0x174c36784650f92 0x1bee3df87c7095e 0x1ef44f189650579 0xf941f8840f0f86) (w 0x1ee437d87c105fe 0xc2c3e487c50f2a 0x1f343e387bb056e 0x1b2237dc4af0fa2)))) (q (q (q (w 0x1b9c28686e9035e 0x1bbc2df86490d7e 0x11b42be86a30b0a 0x1f143ca87b908ca) (w 0x12ac30084d70aca 0x14363e6833f0f92 0x1a5422383f10bd5 0x22a435385850dfa)) (q (w 0x1f242558601091a 0x19263e6833f085e 0x1922351c2ff1345 0x25943de82c10a1a) (w 0x1f4418587c9009a 0x1f4c35187bf0f82 0x17d2286c7c70f76 0x1f44355c6010d56))) (q (q (w 0xb043df87d111ae 0x279428687c30f7a 0x1bec3e986a30f7e 0x1f1c3dd82b70f92) (w 0x22ea286c7cd095e 0x225c2df41af835e 0x1a9423680f68d47 0xe8c15186570d26)) (q (w 0x1ef416086ab0756 0x15943e287950f72 0x12ac300830b09ae 0x10b43e487cd0fa2) (w 0xadc257850d0f7e 0x12f207bc7c70f76 0x5be246849302de 0x3da257c8f70be9))))))) (q (q (q (q (q (q (w 0x132c0aa44bd94a6 0xc8411689690ab6 0x298c2c085ed063a 0x1732286c52b0b2e) (w 0x29411f46578b36 0x1244355c39b02ae 0x1a7c37e86af0cf6 0x12a4216869d0d2a)) (q (w 0x1b2610687108d7f 0x157c35f84470682 0x1bbe160842d0ab6 0x119434f86af1499) (w 0x111c27b80a50d3a 0x1bbc19a831b1212 0xfdc2ff842d0a56 0xadc28687d30f86))) (q (q (w 0x1e5c3e3804d0f76 0x110431687bf0582 0x1f243e187bd0f7e 0x143607b84bd078e) (w 0x166c316c4590b99 0x157c265820302aa 0x1e5c286834f0ab6 0x1f1c3dd82b7009a)) (q (w 0x143625e80f70a56 0x7c1b4835f13fd 0x124c19683970962 0x1abc334867b091a) (w 0x1a7434a869f0dfa 0xb0430184471212 0x1a7614285f08cf7 0xfe43e986af8eaa)))) (q (q (q (w 0x1efc4b2867b07ee 0x1ef427b87c308ca 0xcd418d80bb0642 0x10b428687d113a2) (w 0x1f143ca87b9097a 0x1eec15b87c9009a 0x3de07b852b0f8e 0x14362958a3d0bf1)) (q (w 0x12f233dc9c10545 0x3de07b87c1147a 0xbc437e86691101 0xfdc22382f70d2a) (w 0xe7c1c58a630fa6 0x20c2e682c1067e 0x1ee429587bd0f9a 0x135c2b287c50f2a))) (q (q (w 0x166415887c9009a 0x12f634f868e8107 0xf1c4f280830bf1 0x1732041c7c30f7e) (w 0x1f1c041868f93a6 0x3dc2cc82b10f76 0x17341c583e48107 0x3b41f744f189e2)) (q (w 0x49e09385f48d3f 0x20c3e084f10bf1 0x20e07b85990afa 0xcfc1788a091101) (w 0xe7c3de866f0582 0x1f242b287cd0b9a 0x110c3df842d0b32 0x1afc2e544f187ee))))) (q (q (q (q (w 0x10b43778335088e 0x19be3de82c10bee 0x1f24337839f0b99 0x13426b84f107ee) (w 0x1efc04180f70b32 0x1ef425486ec89e3 0x13c43e189d30b92 0x119415887bb0f8e)) (q (w 0x10b407b85990afa 0x13c63e487bf0106 0x298c337c38b0b99 0x13427886bf8fa6) (w 0x19fa278c0f70b32 0x19fe2cc86bf0b32 0x20c33f84f1147d 0xbda041c0f7009a))) (q (q (w 0x1f3217bc3f70a12 0x1ef452582f714a6 0x1e543dc87bf12ca 0x20c26b85650f8a) (w 0x3dc2ce87d30f92 0x13c629589d085ef 0x19fe440889d1131 0x14ac4e883351439)) (q (w 0x2594160867f0f9a 0xf9417787bd0f7e 0x1343e382f70f82 0x16143e480830fa2) (w 0x1dd217bc0f70722 0xbdc3e185f9023e 0x3dc1c8838d0562 0x1424528411f93c6)))) (q (q (q (w 0x1efc160816085ef 0x15f423287d10f92 0x47c04187bd0a56 0xc1a08fc9e30bf2) (w 0x58627c84f700b2 0xbda093c1270499 0xaf625582bd067e 0xaf451485d71151)) (q (w 0x106c2f542bd8582 0x1f4c3e182f78b3a 0x1f0235fc5fb0c06 0x1f4c2f58649082a) (w 0x1e543dc87cd057a 0x15f423286bf0f8a 0x1f4a324c7c90582 0x1bb61f883f70bd6))) (q (q (w 0x1234227889f0d4d 0x1a9e3e4855d0952 0x1a9c10582051419 0x19244e8833506b2) (w 0xb0451987c312ca 0xac43e387970f7a 0x10b43e886bf0f92 0x11942c087bf0bee)) (q (w 0x1f4435f811f0afa 0x192602680f70106 0x19fc23282ef09ed 0x287215ec2c1057a) (w 0x17dc21684f705de 0x82c10281548cff 0xd6433f84650d4e 0xaf43e689d1066a)))))) (q (q (q (q (q (w 0x1e543dc87bd0582 0x1f243e387c50f2e 0x1f0c4b285f7085a 0x16842ce87d31466) (w 0x47c3df86490b0a 0x3dc15887d10d7e 0x299a041c083009a 0x27ec1e940f787e2)) (q (w 0x23c42f5411f8bea 0x1926160832c857b 0x68233fc2c11101 0x17e2353c253036a) (w 0x1eec18386bf8876 0x2962377c2b100b2 0x55237dc4630b8e 0x2964380c4c712fe))) (q (q (w 0xadc18e85f10d9e 0x8c43dd87c70dde 0x13dc02c86a70afa 0x249c23785830a62) (w 0x225e3cb804d0106 0x29644b284a90b7d 0x1b9444ec7d10f76 0x1ef444086690dfa)) (q (w 0x22cc15c87cd05de 0xcd422746698f8e 0x1ba40d986990abe 0x227426186e702aa) (w 0x1f1c4f38a5912ca 0x19a43cb82310f76 0x15f42c287c30b32 0x11bc27b89270b06)))) (q (q (q (w 0x225c0418531009a 0x1f1c3cb87008cd3 0xbc46a46e78462 0x1b3c373849f0942) (w 0x164353857d0be2 0xc743cb89270b06 0x1f1c3dd8669056e 0x14c4026846f09ee)) (q (w 0x12fc2ad46698106 0x1f4c36785fd0f9a 0xadc18e831b0be2 0x1a9c3dd87c70dde) (w 0x1a9e3cb858300b2 0x17fc3e885970fa5 0x19a435387c30c06 0x14c4493857d09ee))) (q (q (w 0x20e026808308de 0x19a604980990479 0x8f2353c2750be1 0x93c3db46e7949e) (w 0x11ce14f84728ddf 0x892238c14108e1 0xa741ba4225827e 0x16ae24285aa86eb)) (q (w 0x11d22d6c4850b59 0xa6416544758282 0x68609e81a08597 0x68a0d2c13d0349) (w 0xa6c18341a3827a 0xdde14e8376860f 0x16ba2d4c4850b51 0x120c29245af890a))))) (q (q (q (q (w 0xc2614d83088a4b 0x134237ec29b1169 0x120426a44d18902 0x14a6241852889ab) (w 0x26c2269c48109a5 0x12144cb4701853a 0x225e09e89868f2f 0x27a201ac1410069)) (q (w 0x1214502489f8532 0x226630088989153 0x165225cc4790971 0xa44163459588fa) (w 0xb1e14982fc8523 0x12ea17dc29305f5 0x4d40ac42fd88f2 0x56623d850e826b))) (q (q (w 0x62a1b7c29506dd 0x4e42354137826e 0x11a609c84688317 0x276a235c13908d9) (w 0x2bc522446d80ea 0x143e2178a168977 0x27fa459c605119d 0x10bc52348b58526)) (q (w 0x233e14a8a109177 0x294246ac4311211 0x10bc50c48d78c0a 0x516003814491ef) (w 0x22a000c60d0001 0x18940a1408b8c3e 0x50e31381428c1b 0xa8a30fc6510545)))) (q (q (q (w 0x197c16b42a38caa 0x17d638385f485af 0x1882045c6f70115 0x1ba416b46218dd2) (w 0x1876326861c85af 0x187a311c64d0c45 0x1b8c329461f8de2 0x189e361862a8c4b)) (q (w 0x1862151c6c30545 0x1a4c33246198d26 0x15de34985768c57 0x231ec64b0c79) (w 0x4ec00a40018c96 0x51e0a380148277 0x520a0c1410029 0x4fc00a413d827a))) (q (q (w 0x192e3b98014827f 0x52326c7ab0029 0x1ebc00a46518f62 0x19563a980148ca7) (w 0x5232fc7b30029 0x1c3c00a46658f5a 0x1e0038154802b 0x552006c00d02a9)) (q (w 0x1e6c0aa40118022 0x62e14b818a82ab 0x11aa234c29708d1 0x11dc0c5446b852e) (w 0x11a623b84688317 0x1e9a235c47708d5 0xa7c23846938ff6 0x11d623f84748d87))))))))) (q (q (q (q (q (q (q (q (w 0x22a201ac47f0069 0xa7c0a046e3870e 0x5563fd81548283 0x192a236c53308d9) (w 0x1ffc326464b8ef6 0x194640286508c9b 0x1952329c8030ca5 0x201c32f46558eb2)) (q (w 0x199640086648cbf 0x22ea00ac7170029 0x120c0a246e98bfe 0x1bc649e848c828b) (w 0x192237bc1690481 0x1a24335464985ea 0x1c3e0688a268e0f 0x1c5e1ba80990afd))) (q (q (w 0x1d4e0068007027d 0x183a3acc3250abd 0x12cc30742d185a2 0x1540d144b38962) (w 0x1dce12f825d029e 0x1e6e12f81b50345 0x1e9e005809704c6 0xfaa3d5c6c70a89)) (q (w 0x240c19947ad8602 0x1ec601f88ce8f5f 0x160a3d9c38513d5 0x17e23ffc57f070e) (w 0x34c09b48018a5a 0x15840dd8974826f 0x4dc30348058ab6 0xc5c2bb88250c5e)))) (q (q (q (w 0x10416182bb0356 0x137427183d107ae 0x1af425e832f065a 0x1f1450988c911c2) (w 0x4de17a87950f72 0x3442ef87f507a9 0x1ce2317c26907fa 0xdd23fac2c30576)) (q (w 0x59c11f48a98126 0x26042ed48bb8166 0x232e1ae88ca9213 0x3400880071291) (w 0x25de1ae8580927b 0x140c37f497f8422 0x884058823c9303 0x1eae28187aa930f))) (q (q (w 0x27724cbc1770475 0xf4a3cdc21f0f36 0x15a62ee870f0ad2 0x268e05980b11291) (w 0x14a24d8c3870bdd 0x274627f89c1836e 0x15024f1c1e9051d 0x4ea4f2c5eb0a02)) (q (w 0x15dc35a49e7804e 0x27a64be856c8d6b 0xe5c26e86bd0d01 0xd9c17a82c108ce) (w 0x27ee29586be93d7 0x142e28585090c1d 0x27fe07380e31291 0x1502471c2c111c5))))) (q (q (q (q (w 0x140c2a04a058d8e 0x28362d185ea9413 0x15a61fe80d10ad1 0x16aa508c2330be1) (w 0x285e2f585f10466 0xcbc1618041119d 0xbd409b84e31102 0x26b419f87950f8a)) (q (w 0x4de464867112b2 0x1abe1f883f90d5d 0x9341cb80d30fe9 0x1ffc2be821106ba) (w 0x137415b818908ca 0x14743db826509c2 0x1bb44f885ef0a02 0x1eec1f883f50702))) (q (q (w 0x1e543dc87c50f8e 0x562069c2f50b0a 0x56627184dd0356 0x15f431284650d82) (w 0xd741af833b066e 0x237c06983d1088e 0x185447e8689135a 0x17d431489591192)) (q (w 0x1f4c3dc87c505ea 0x24f2069c5850a72 0x1bb613f81898f8e 0x26e1f8809b0be1) (w 0xf5c02280870001 0x27f23fac2f509c2 0xcac223493d85ea 0x1a2446f839707a2)))) (q (q (q (w 0x18a44ac88c911fa 0xa4600e829093fb 0x286619f832f1102 0x1edc13281a7049d) (w 0x162c4f885ef0286 0xfc43ca87c50b0a 0x69c1e4856c834f 0x286417a83cd08d2)) (q (w 0x187c2bb865b0d4a 0x151425584b7096a 0xfd43dc87c50a82 0x17d430a833f07e6) (w 0x2324338862912e2 0x12ba0d3c89b0d8a 0x5d425c43cd867e 0x159c2e184af8b7e))) (q (q (w 0x564314888f08ce 0x187c31286b30d82 0x26b417a893d06ca 0x8342af415992b2) (w 0x157a2b3c52b0973 0x27c619a83410d92 0xa4250ec36713f9 0x1374197832d08ce)) (q (w 0x1f3428887cb05ea 0x19c43578501034e 0x1f444ac88c9135a 0xfd4222861f0cb6) (w 0xe9c1d987b90f8a 0x19720d3c7d1075e 0xdb401f801d0002 0xf54440832f1432)))))) (q (q (q (q (q (w 0xada00ec33f07a2 0xf42148c41f0842 0xd741b6c4f705de 0xebe041846f0a62) (w 0x56438885670f95 0xcd419d83370682 0x1f1446488df088e 0x27821d9c5390f72)) (q (w 0x8140c4441f8716 0xcdc0ac45678416 0x17620acc4470676 0x48c39a465b8a06) (w 0x113c1fc83b50eaa 0x25941e6465d889a 0x69e0d387d28d5f 0xcfc46488df0cb9))) (q (q (w 0x4643ba465d8fa2 0x46622683410e22 0xece3e985110765 0x16fc2ec84a91375) (w 0x18a444783b30b0e 0x111c19a89591216 0xece29588c911be 0x8a40ba85070285)) (q (w 0x15dc2df85d90bba 0x5641b285871142 0xcdc1d987cb127a 0x242c4b284470676) (w 0x18a44ac88df111e 0x1e543dc87c51192 0x56632e87cd0fa2 0x69e0ac83f7034d)))) (q (q (q (w 0x140428887f50f95 0x113a1b2c7950f72 0x1964296836513e2 0xb0416182bb0f92) (w 0x1efc1b38399072e 0x28bc25e88df135a 0x1ee43e288c912b2 0xfdc3e983f307ea)) (q (w 0x69c32e87cd02b2 0x69e155816082b3 0xd962af82e30ab9 0xeba1d9c5311125) (w 0x1eec298846f034e 0x14743e941a7878e 0xde41be82b70bb2 0xdf628087c70f76))) (q (q (w 0xcca1d7c46f0d9d 0x22d430383d5007e 0x11ac1cd8493003e 0xcdc2bb88250d4a) (w 0x1a2433888df088e 0x256446488fd139a 0x27f41af83690c52 0x19763e485078582)) (q (w 0x13415682cd075e 0x1f143e384d70a22 0x5643e787950f72 0x27f41ae86af0f9a) (w 0xcca3fac9650f7e 0x224e161839b0032 0x11419d8337119e 0x237c1ea84e1088e))))) (q (q (q (q (w 0x23f434489ad0ce2 0xbd431489591192 0x1f1428087f50f96 0x25943df89fd0f2a) (w 0x141c23787c88feb 0x20c15582cd02c2 0x1f143dd84d70a56 0x1f3c1e387950f72)) (q (w 0x62a283c9fd06ba 0x26ee19984e30582 0x224c303803f008a 0xcdc2bb88250d4a) (w 0x237c1ea84470676 0x23f434489ad0ce2 0xbd431489591192 0xd7c3fa85070f96))) (q (q (w 0x1f143df89fd06d2 0x25940ac87950f72 0x12e2283c6af0f9a 0xcd41a087110a5a) (w 0x1abe1d987ca8973 0x14c43fac46f09ed 0x1714115859493c3 0xf2444045958b7e)) (q (w 0x4dc35749f1872e 0x1a943e787c90316 0xb043dc87c50aee 0xa8c36f85950952) (w 0x19c44f882b90576 0x18a446488fd111e 0xfdc1fa87b90f8a 0x34c44e413787e6)))) (q (q (q (w 0x62c3528577059a 0x1f2c17a84dd08ca 0x1ee43e285010a22 0xfdc3e983f307ea) (w 0x1f343e4852d0f9e 0x141c4b287bf026e 0x18a444787d102b2 0xfc434e8959135a)) (q (w 0xfdc3e983f90eaa 0x13843e540d38a0e 0x1bba1f9c5010a22 0xfcc2f8809b04ca) (w 0xccc19d88cf0082 0xf241e58893065a 0x23f44d68671072e 0x18a44ac88c90c2a))) (q (q (w 0x1f3406982c10bea 0x1e543e287bf026e 0x1f4c1fa83f10fa2 0x25940ac850707ee) (w 0x86c2cf857e8083 0x147451e8a028137 0x4d2069c7bb0a22 0xcc4248816d002e)) (q (w 0xa8c19d84b105ae 0x27343dc87c50c4e 0x1d5408a8774802f 0x1f0406987d3080e) (w 0x23f41cb835d07e2 0xcb2069c2c10c52 0x280a09ac313061a 0xd6209bc5f70a56))))))) (q (q (q (q (q (q (w 0x4dc2ad855d0ace 0x12a450b82ad0562 0x17ac2c282330b7e 0x4de3e887bb0be2) (w 0xcd41a086c90ac5 0x10c00c800082b3 0x56416bc331065a 0x25941cd83970112)) (q (w 0x1ee43ca87bf0582 0x16fc25484b10cb2 0x159409b87d30b0e 0x4d400b867706de) (w 0xd741bd808901a6 0x223c33883970736 0xb0431488c911fa 0x110c3e887b90f8a))) (q (q (w 0x1efc1f880410f82 0x9fc2f7401792ca 0x16fc0c4858501a7 0x8342b084a90986) (w 0x147c388852d07e2 0xcd4314888f0f92 0xebc46583b2826b 0xaac15684c1100a)) (q (w 0x2241b741378a5a 0xcac0acc3970736 0x4dc02687cb09ba 0x1f243e387cf0316) (w 0x228209bc3350a02 0x19d409b8587095e 0x15dc41286b30d4a 0x4d43e983ff0c3e)))) (q (q (q (w 0x1f1419d83370682 0x1efc02087d10f72 0x23f400b853912ca 0x25644d68629111e) (w 0x4d621f88008083 0x2241b782d70cf1 0xeca044c3970736 0x113a09bc04d0982)) (q (w 0x232446f89650082 0x4dc26e87ca8083 0x62c0ac82b90656 0x15dc41286a50cea) (w 0x1f243dc87c50676 0xc2209bc7cf0a02 0xaec044418b863e 0x12e43e4436f8676))) (q (q (w 0x259446488df089e 0x56200bc041002e 0xdc404140418cf6 0xebe3e387bb056e) (w 0x1f341e4c33f1149 0x13da00bc965002e 0xb1a1e5c51305fe 0xfce198832d0086)) (q (w 0x6ba1fac52b11b5 0x6be2a08547062e 0xeba00bc01713f1 0x29242ee431785fe) (w 0x12c62c3865a895f 0x14a200bc965002d 0x13fc02681b70556 0x12e6298846f0fea))))) (q (q (q (q (w 0x1282283c5850afd 0x8ea2b3c4a705ba 0x9fc2f6462782be 0x1fd418e81608cb7) (w 0x1444353467588de 0x67c06d82608cf3 0xfac04b83768cf7 0x103c17f8a6d0d5f)) (q (w 0xf92364c43b0562 0x2c1ba46df86ee 0x5c51d46ef860e 0x22761608396802f) (w 0x1e9a465c35d072d 0x4a421447a78132 0x13dc0ca85288853 0x65413048db89fe))) (q (q (w 0x1502513c2711433 0x2012284c3390a12 0x2016155852d0982 0xfaa50bc51d142d) (w 0xddc00580970612 0x87c11d4a299406 0x141e23285069467 0x1d5251ec4070899)) (q (w 0xea420387350226 0x232446f844f089a 0x1f0c28687cd067e 0x1bd2089c7d30eea) (w 0x270251fc775087e 0x270627b84ff064a 0x281a089c1130f7d 0x6d415b81890992)))) (q (q (q (w 0x13e42d185a505fe 0x14ac4d085f109ee 0x29163e387bb0a22 0xc341f986611049) (w 0xcfc33f83a50582 0x113c3df830d86fe 0x29143e6833f089a 0x284c46488e111be)) (q (w 0x1f1451f87c908e6 0x5c26b87c10f72 0x1f3426483f48cc3 0x237c2268335067e) (w 0x19841f889071192 0x5c3e387bb0226 0xbf2089c7c10f86 0xffc20182fd8d6a))) (q (q (w 0x1134227817305a6 0x184446f85410a8a 0x140c330ca131192 0x121c09a87cd067e) (w 0x5c2d887b90f8a 0x137209ac7d30f96 0xd74177856d0bae 0x1d5406b83e907d6)) (q (w 0x113206bc43f080e 0x237c06b85d79462 0x25644648971135a 0x4d43e484670c52) (w 0x1f4c3e587750f82 0x4d646e85de81af 0x19fe2038269089a 0x1f3a35ac2c10f7d)))))) (q (q (q (q (q (w 0x35e08987c301ae 0x2662412c51d0bd5 0xfa41f5835d05de 0x24c38085cc9333) (w 0xbbc197806d0222 0x10fc1cf83e907d6 0x22ec4ff4a3f8f82 0x238446f844f147e)) (q (w 0x5c3e08a131192 0x55c35a84929177 0x28fe10880b30482 0x28fc126899b0add) (w 0x31c07489ff0f6e 0x25c447689ad1332 0x119c3148959139a 0x1f3c51888bb0f92))) (q (q (w 0x35c3e087cb087e 0x35e08987750f86 0x1dd446488df0bad 0x35e3e180d707e2) (w 0x173a089c4c9056d 0xe8422345d7897e 0xb6c52c48bb87fe 0xeec15b499b893e)) (q (w 0xc8444343c18782 0x13242e748878716 0x28c6289855a93ff 0x173251fc4c50b9d) (w 0x1abc1f24a458b5a 0xe944eb81ae8d5f 0x1f14226844f06fe 0xf220d7c5d30f72)))) (q (q (q (w 0x275c2a0437f873e 0x291a524c501148f 0xbf2523c89b0d8a 0xcfc523417382e6) (w 0x140c00b85d70f9a 0x5c3e985d70f9a 0x14b425f899a85fb 0x11d417e8017148f)) (q (w 0x198217ec7cb0f76 0x1f4c2d887b90f8a 0x140c19f8017090e 0x1f4c3e582fd0f9a) (w 0x198635a848c85fb 0x119c00b85cf0952 0xbf43e48629139a 0xbf63e587cf0f86))) (q (q (w 0x113a35ac9d70919 0x171c4f24a4b873e 0x16942e549e58952 0x146413c85f0949b) (w 0x169413b85ee949f 0x29a6298847294a3 0x199a06bc60901ad 0xc6c3574a6d8002)) (q (w 0x18a44b8856c94df 0x226c34a811894e7 0xfdc50e83a90e6a 0x1f0c3e987cf01ae) (w 0x8cc2d641198f7e 0x146414485f094eb 0xcfc26b81ae94ef 0x1a5436285d70f9a))))) (q (q (q (q (w 0x4643e180171136 0x132c2e741af8f7e 0x29e452487cc94f3 0x29e43e6833f0d3a) (w 0x29dc2e685a50312 0x1f0c1f883f90eaa 0x226c3628119002e 0x12a41fa469d81ae)) (q (w 0xcd419f84910f9a 0x196445a82d7003e 0xe941d0808705e2 0x28741e983d1073a) (w 0x1ee43e283670582 0x12f451786710f2a 0x35c31489cd1192 0x16940c4401f8f9e))) (q (q (w 0x1a7400f87be85af 0x1f0c08c81af0f92 0x52c2d6401f8c12 0x16942e6411989a2) (w 0x1a762e78016835f 0x62217ec01f05f9 0x17c4143c2870512 0x22d61f883f90eaa)) (q (w 0xf341b382cf0039 0x150428088b5127a 0x131c3e6833f1102 0x1e543dc8487097e) (w 0xbf43e182f5002e 0x19c444d86c50952 0x7c3e588c9097a 0x198200ec7cf01ae)))) (q (q (q (w 0x273400e87c908ce 0x7c3e587cf0c52 0x76304869d0952 0xe7c3e78a1d0f7d) (w 0x7e06b83f7003a 0xfe43aa82870bdd 0x29dc3aa42fd87e2 0x17ca330c3f107f2)) (q (w 0xfe42808755050e 0xcfc1e6854107e2 0x131c44d87cd0d8a 0x35c25485c7097e) (w 0x7c3e9801d073e 0x14b45164287802e 0xa1c00e839f1336 0x226c34a87bb08ea))) (q (q (w 0xb444f48b58dea 0x57c252823f145b 0x1efc50e86610312 0x741cf87cf01ae) (w 0xa1c52688b50bee 0x7e00b801f0fa6 0x1eec00f84751335 0x22d42fb8287003a)) (q (w 0xd9c44e401f8f86 0x232451787bf050f 0x35c1cf801f0f92 0x193a00fc01d0f9e) (w 0x15cc2b884690b1a 0x29415d823d0422 0x25c41438399072e 0x1f144648629145e)))))))) (q (q (q (q (q (q (q (w 0x274c185839f0f72 0x1efc1b387bb0f8e 0x1f3c00e8017003e 0x2ec518446981ae) (w 0x11a626b84688b1b 0x29ca327c0d5050d 0x16142e3899b08ca 0x1f4c28b88f10bd6)) (q (w 0x274c1de853108d2 0x1f241b387bb0f8e 0xe7c00f87bf0c9e 0x5c3e780d7003a) (w 0x33c1fd873888d3 0xaec3ba81170eaa 0xe641cb83d7014e 0x19c451784bd1126))) (q (q (w 0x1f2c17a893d1192 0x1efc39a836708d2 0x7c4e983bf0616 0x1f3c06b801d073e) (w 0x1ee43e287c70f76 0x266a00ec0170f2a 0x7e3dd846f0a62 0xd042af82050e21)) (q (w 0xc5c25c40d7866a 0xdcc2c14117898a 0x13433a8a62862f 0xfee3dd8531098a) (w 0x134234c90714c5 0x201225cc7c70f76 0x14dc2fc464f85c2 0x19d62e680168cc3)))) (q (q (q (w 0x298c19f850111ad 0xb9c25f89070f9a 0xe7c3e387bb0952 0x1b2c4f248058b96) (w 0xe7c25f87cd067e 0x87c12f46cb8b96 0xcec19b87b0913b 0x111c449850f0666)) (q (w 0x28bc25e82c105ea 0x1f243e586950ce2 0x12fc041889b1192 0x5c3ca87c505ce) (w 0xd741e687cd003a 0x1f0c1fb87bf13fa 0xb3432e47b1873e 0x1f1426b8083003e))) (q (q (w 0x742b287950f72 0xe7c3e189fd06ba 0xfc35289ba8cbb 0xcdc4678577008a) (w 0x111c449850f0676 0x19c451784bd135a 0x226c46489590d2a 0x1ec432e87cb05ea)) (q (w 0xfdc3df89fd06be 0x15943ca87b90f8a 0x1161cf87c3003a 0x18ac3e6833f07e5) (w 0x11ac27b86a50a56 0x2384456848d08ca 0x1f2416083970d02 0xd7418582ff13c2))))) (q (q (q (q (w 0x135c041804d075e 0x2822026c7c10aca 0x232c2be462b867e 0x1f2423882c10f63) (w 0x18ac3e684bf116b 0x226c46486c5145e 0xb9c2e3804d0f96 0x1f0c00b87bb0952)) (q (w 0x1efc00e8045073e 0x28bc1ff8088809b 0xb0446483cd0ce2 0x1e543dc88cb867e) (w 0x1141cf87c30aca 0x74026801f0f92 0x14343e648cf8f7e 0x143602287c1119e))) (q (q (w 0x1514201836f02e5 0x18ac46583cd1176 0x1b1434a833f0a06 0x232451786711136) (w 0xcac1be839682e7 0x140409b84dd07fe 0x292c19a83370ab6 0x14b4327899b08ca)) (q (w 0xe7c2b287bb0f92 0x4de3e587d30f7e 0x1f0a195c8bb0111 0xffc020436f93f2) (w 0xcac19d833706de 0x5cc3e681370582 0x1bcc3388a2f135a 0x226c46489590d2a)))) (q (q (q (w 0x1efc026850d0f96 0x1ee43e287d3008a 0x742b285b10f2a 0x1161cf87c3002e) (w 0x1a0423288ad0919 0xb0404c83970afe 0x1f241ae838306ea 0x12a417383fb0106)) (q (w 0x1363df8597073e 0x19743388a2f13e1 0xb041cf87c31192 0xf1c026801f0f92) (w 0x1efc00e8017008a 0xfc44d087cc803f 0x165c026865d003e 0x1efc00e8045002e))) (q (q (w 0xb9c2e5401f878e 0x165c00f87c10972 0x7e00e8045002e 0x131c3e682fd0799) (w 0x165c1cf87c3097e 0x172c00e8045002e 0x7402280170b2e 0x232451787bf116a)) (q (w 0x5c2cb839f0f76 0x13600f801d008a 0x1142cb88050f85 0x1343e08017003a) (w 0x1341f886ca809b 0x7402285970f86 0xd7445c404d802e 0x1f2423882c10afa)))))) (q (q (q (q (q (w 0x165c00f87bf009a 0x743dd839f008a 0x14040d3401f802e 0xcfc31585410f96) (w 0x23243e686c5097a 0x5c25484bf1136 0x1163e183f7003a 0xdb2026c01f0ce9)) (q (w 0x14ac041835d0aea 0xe8417885768107 0xd741cb83d1074a 0x135c235857d0d4a) (w 0x1ce209bc4650aca 0xcec19b803f0036 0x143c199835f06d2 0xfdc17a893d0c92))) (q (q (w 0xb0446484bd0ce2 0xfe26480828037 0x140401f8a5d0f99 0x1f2c09b85850bb2) (w 0xb0424684910036 0x1bcc51784bd139a 0x232431487c90d2a 0x1f1425480451136)) (q (w 0x5c00e87950f72 0x1a7200dc7c307ee 0x1efc00d803f803e 0x29c41e5401b8fa6) (w 0x14ac3e483af0582 0x11625484bf0992 0xfcc16081170f91 0x22ec1d286250cc6)))) (q (q (q (w 0x1f3419f83cd0a12 0x1ee43e284d7008a 0x1f043e987c3002e 0x1b1434a801d0036) (w 0x273446486711136 0x11625487bf0c52 0xcb406b8551051d 0x62428084d904ca)) (q (w 0x16142cd85d90bba 0x1f24160848d009a 0x18ac3e684bf0996 0x5c25480450f96) (w 0x1b143e987c3003a 0x2324338889b0de6 0xfc3df8629139a 0x1f2418688ca807f))) (q (q (w 0x14e431587cb022e 0x15943ca87b90f8a 0x226c36287d30f86 0xfc3df88c90ce2) (w 0x7400d87c1002e 0x46c3ba40458952 0x1ee404483a90e6a 0x1f4c1ff85650f2a)) (q (w 0x12fc3e482c10f86 0x19c4517803f0f7e 0x1f3400e801b1192 0x102026c017008a) (w 0xb04026833b088a 0x1143e684bf0f92 0x28bc2b287b90f8a 0x1f4c20183ff1192))))) (q (q (q (q (w 0x5c01f87bf0f86 0x7c2e7801d0036 0x29b4163401b802e 0x10c00c82a106c6) (w 0x22041988089072e 0x235434a892911fe 0x17b200cc33f088e 0x245c00d403f8a3e)) (q (w 0x5e00b801d003e 0x5a00dc7170af9 0x9c414740178c12 0x7e10f8a5a803b) (w 0x1342021c2690ad1 0x144c15b404582fa 0x20e0db81a0809b 0x35e26584bf02d1))) (q (q (w 0x17b208bc5a3056d 0x283415b41378a32 0x84411d4173920e 0xa862138544834f) (w 0x1bb2163c5870bb9 0xab421142f18506 0xc3617885ee85fb 0x1b82111c22304c5)) (q (w 0xe9c227432b8aee 0xd7e351844e866f 0x6221b1ca2f0db5 0xac450b436d949a) (w 0xdf6158852486df 0x22cc1d0c4270a8d 0xd9c1cc43af869a 0xffe1b3839687f7)))) (q (q (q (w 0x1ef2201c613049d 0x171c1864017802e 0x16942f7430d8996 0x147c104818905e2) (w 0xc36186855b0ac2 0xadc17883250bd9 0x1eec17384cb0b8e 0x172a222c38b0f8e)) (q (w 0xc34222855b0bc6 0x18143e686030fa2 0x45a186c5ff0fa6 0xbc42f885ef0a3a) (w 0x1f1c3dd84c90996 0x6242d285d0822f 0x156c2b0851f0412 0x17b410182d6888f))) (q (q (w 0xa3a16bc2f10abe 0xbc416b846b8aaa 0xc3416bc4470996 0x18143e686030fa2) (w 0xa3a186c5ff0fa6 0x281c178444785e2 0xe342e544718be2 0x45c238851d056e)) (q (w 0x1f1c3dd82e1110e 0x18143e686030fa2 0x11c618685ff0fa6 0xc842f68391056d) (w 0x154c265811705e2 0x12e63e387bb05c6 0xbc40c485a50bd9 0xbc62ae8a070406))))))) (q (q (q (w 0x174426cc5e5051d 0x11c425c82f10aae 0x1f3430187d1061a 0x1f0c2ff87d30c0a) (w 0x132c2a88446861b 0x80c104836c888f 0xdb426c85ca86db 0xf54475844888e3)) (q (w 0x1d543db80d107f2 0x221c2f8828504ea 0x1f4c3e387bb073e 0x158c2e783350bfe) (w 0xbd4223836d08e2 0x1f4c186852b0f96 0x18142ff87d10f9a 0x1ef43e087c30c06))) (w 0x9b3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,95666102321198),(12,95791385763420435890039799059623503179494699724980258),(13,1099011914909565140),(14,12550799533),(15,1094501165839007912),(24,3122240455364105195389349438561857214248787978),(26,131406874820783),(27,7822338328240803946633),(31,1139544862318100653),(32,3813582614325309221811945441273082303073534018),(33,63145348290971402350547985950191345693),(34,1080992019110232241),(38,72846525446943617089863874),(65,1067455377946534026),(68,31243321877580584061201579937868077580969868541986),(69,126033542186047456325828627),(77,139104530219189),(92,873791246241448070),(93,8892357587952331268290),(105,139104597278901),(106,23019389022),(107,9187564044322335940742),(108,1121523865061335251),(121,1013431976714764369),(122,878304192523108507),(123,995365892903387216),(137,75264524651118265860980930),(139,76473745654669620723171374),(140,623995835435588178280642674888),(143,4722789871818260496410),(147,4722789854223926706202),(150,4722789853673566847002),(154,13023977845517972111420),(155,1139544861915447469),(157,873790146729820294),(158,873792345753075846),(159,873796743799586950),(160,124804368777350),(161,14905419600110310195234),(162,5111756551216299013700069774164103),(163,873797843311214726),(170,107214464712872),(172,6937420966373282454330931436748870),(176,71939794188743398680789186),(180,1035923583082487942),(183,7302553858654636807934968194465862),(185,626472924218563573681246240962),(196,810743601982406702),(197,130307833028746),(208,837765199746654346),(209,1053937981860438154),(210,1053944578930204810),(211,1359923),(215,139104932790453),(273,1094477525197996179),(274,1089973376486105234),(323,846785747288966696202599587919),(328,9335079443521531822237),(336,13023977838920902246448),(337,14794739153262386675778),(350,76473561164708137047490754),(355,114852675792889122835365948),(357,13423403142),(360,16617155289764583561958767352223170594),(363,626472924403076048765616242734),(376,626472924403076059762343133230),(379,1139544312227045589),(381,12175256455500821782538),(382,8265136760399987286172),(385,16710967385),(387,119860459298954),(388,128656552321162),(390,1071979868294488110),(395,1094498968963268755),(405,13761721485134651785282),(411,106390195037559124554080336),(431,316949224343213745701196070992),(433,3039575),(434,1085498367919333552),(438,76473745654669068081676334),(439,9335169527061703000269),(442,119860996235410),(443,133055135768722),(446,1080994218402029740),(447,8006463450871166124111),(464,13023977838920633810992),(471,316946806048821131826755403793),(473,1094503917638443206),(480,9187505488733100589209),(484,4722875442960160981071),(485,8892402629447102718157),(486,38689795628729639025442895),(505,6775141880085588885621298107613254),(506,1139543212648366288),(509,103367400751576146292432918),(511,103367400751576146292432966),(513,1562782060006162458),(527,139104060383445),(530,1135030266232520860),(531,3023201),(532,9298172444576438714572),(546,626472924403053533516862439470),(547,76473745654672920130469934),(564,626472924476854024459007885506),(565,132507057856700),(566,1058442130840871051),(568,76473745654671820551733294),(569,16242229475),(570,133056612294850),(598,8855486620552901755047),(599,316950433269001833483577524284),(600,940873120095347694268727517276),(601,20106703344301110340738612848971055138),(604,76473745654669619984973870),(605,11342651527),(606,3514715),(616,1080992019110232232),(617,1117020816129196200),(618,1117024664621220008),(620,8265123225406815322158),(629,134706483585174),(632,614091105974102072920221810888),(643,133602609111139),(645,20771479616325677961960456857401491490),(653,1630343),(658,1080994218401956012),(659,9298226494919463903404),(660,1135039063399170220),(691,1071983720075436198),(699,14942313105852063088706),(710,4888650044971704631736229116354754),(714,7627107077052457967525339046019156),(724,1135043461982863540),(725,1117027414004367540),(726,1135041812513849524),(727,1135043461982617780),(737,4722911482202540408888),(747,136905372786904),(762,28992077918),(771,14351864145614343323654),(772,15100919854),(773,75264487744119319828168871),(774,14315123789751604543522),(775,2028448957264014187371642338213922),(776,3481969),(778,3547451),(779,3121523),(780,3318029),(781,3514641),(782,3547409),(783,14499591248083033849922),(784,3449113),(785,3547421),(786,14647165200672710262850),(787,15503605929),(788,28186771550),(790,136905574064351),(791,316950432973840415854866948125),(792,3383599),(795,3481903),(797,11179303431549678649392),(798,3350841),(799,3383611),(800,2580783),(801,1418697662014439474),(805,86871217619078),(806,1035908187906162790),(807,9298244509318174679241),(808,1089951383434608754),(809,1080944184179867760),(810,702641815480746012),(811,136905506881717),(812,15052993570294320398402),(813,139104597409973),(815,1116972981198831736),(816,1080992568866226350),(818,1053922586415644778),(820,1728659),(823,136905574031573),(824,3514703),(828,1139543212648267963),(829,1058449279075721355),(831,316950432973853928303419154461),(833,14161428627),(835,1013396787711590534),(836,3416411),(839,9187577552375861838018),(841,125903880405126),(847,8191340772507713495179),(851,139104060407995),(852,3039591),(853,12617996333166656798759),(854,1121527164602957993),(855,8929224051753676865738),(858,13208990271837423026246),(859,1661887643309064234),(860,2973999),(862,3481963),(863,15973753051),(865,15705358563),(867,24764219486),(868,1090000317541212365),(870,14020628948305098539068),(871,76171477315282266889027794),(872,684627416971264024),(873,15200693644016407478328),(874,34760417784597621097512998),(875,3039595),(879,73148203431966120884125842),(881,136355885244595),(883,1458311),(884,68725987041368),(887,981901281160954059),(888,1544791853705740358),(890,15772475614),(891,8486304010308852826246),(893,338961949888411104937987037659506610340034),(894,1026940026280878283),(895,4722929492203003412540),(896,134706416476306),(897,114857140314786375599358012),(898,136905573966035),(899,2842959),(903,11585118278274758623261),(921,15200693639618629337136),(924,2028448957264014187361744988487686),(937,68915929865480813025755282),(940,8892402621749313249456),(953,8633923006042501169326),(971,1117027414004408500),(972,837749804301860922),(973,8966171564951662182538),(974,80273610948686),(975,98967590600790),(976,981864992377716826),(978,1008886590141939808),(979,1053958323832209555),(981,38690238422652149052342320),(982,8191345281055344246923),(983,12654889816365401161742),(984,846824740312332085432238661702),(985,133605831188693),(986,1135006073687965820),(1017,80273610948694),(1018,8966189606292300816586),(1023,133605831123122),(1024,16175128798),(1042,1139544862318362829),(1086,8264925050529462878257),(1087,13429788191944845393964),(1089,196819561537603),(1090,196819561537571),(1091,1026942225639678146),(1092,3383655),(1093,31133455732192963578871822),(1094,9150621011627119288416),(1095,3449209),(1096,3088753),(1097,846851935645522180025751257095),(1098,12655042948649678766168),(1099,1053944579265749130),(1100,13872496542763753201752),(1101,27717009502),(1102,133603280773274),(1103,14564253830),(1104,38690238458685344117882936),(1105,23690477662),(1106,576514084926324816),(1107,1697914241036337190),(1108,119860996235415),(1109,8855473062466563088465),(1110,3481959),(1111,1914086473058533414),(1112,38690090862213657397018712),(1113,12987016787982040104977),(1115,3023183),(1118,8781708627814261244046),(1119,16308986006),(1120,11745304711),(1121,1661854653933240334),(1122,133603280773290),(1123,8855419025868775497821),(1124,28723642462),(1126,130857723322563),(1128,11142315338119512449038),(1129,91280762353413126405619726),(1132,139104596893867),(1133,623994324130717185556325417147),(1134,3121505),(1135,3514721),(1136,3481935),(1137,38689426680333516856221710),(1138,2744623),(1139,14631026783),(1140,3383643),(1142,3416379),(1143,1134987379708313724),(1144,9335079445721964413122),(1145,1835103),(1146,1294431),(1147,38689205310399632647012378),(1148,122060556427459),(1149,16980418780),(1150,3449175),(1151,3383639),(1152,3547439),(1153,2810191),(1154,8781442908839042203787),(1155,9335079443522806939842),(1156,13614273655877214765116),(1157,3416445),(1158,1121529912374952103),(1159,1040456870933176495),(1160,1135006074023149614),(1161,16980418748),(1162,8228094636420488282251),(1163,139104933011672),(1164,12550815917),(1165,133606032556210),(1166,103366643826827),(1167,8781708627814328426662),(1168,8191196638075298168971),(1169,16174776495),(1170,1139547611231699122),(1171,1094504467595583658),(1172,3383631),(1173,2892111),(1174,138549069357177),(1175,9298280537558256320614),(1176,1135004421198839854),(1177,136354475286653),(1178,136354475524225),(1179,136354475286641),(1180,9335137999663073435824),(1181,1089990967195000915),(1182,38689574254288856049926223),(1183,127558852591791),(1184,12685058214),(1185,1071983716652630158),(1186,130857387450534),(1187,13208413754460270542886),(1188,783706608773414958),(1189,1089999763288154211),(1190,8634085096041432768608),(1191,1117019166458519654),(1192,16309330130),(1193,8892402627796627202221),(1194,614091106047893552814687125672),(1195,130853629141134),(1196,27918336094),(1197,136355549806721),(1198,12550840490),(1199,2040037),(1200,12550611091),(1201,1085498366644265136),(1202,1116988371609788462),(1203,9298167939323382202461),(1204,1071985917487980717),(1205,1135039063399211180),(1206,3383659),(1207,316946806196426584322304425998),(1208,3449203),(1209,3383667),(1210,1135037413930401964),(1211,134156727500883),(1212,2028404384168011861222355525255174),(1213,1135043456143368307),(1214,3416435),(1215,134156726722611),(1216,38690238422652149052440636),(1217,1071952929991278727),(1218,67707926288481080732336224),(1219,16308756627),(1220,139100771664026),(1221,9297996781648163995804),(1222,76171218804133664291889308),(1223,1135039609732145308),(1224,9150422825756194070571),(1225,72846562344933164576014480),(1226,1071985919098216587),(1227,11946827945),(1228,61484137663793644405439341881795108962),(1229,8781695141208057913538),(1230,111225898279992692725645329),(1231,911162559004888579686309167121),(1232,1139544862318485724),(1233,783713756471443502),(1234,1139531664621740211),(1235,1634839654044090394),(1236,1071960626908471438),(1237,32644945066126123295129626),(1238,3416427),(1239,139104597278907),(1240,1139531666299707580),(1241,139102986403949),(1242,35063092006408789468790858),(1243,1950091627960090666),(1244,8892402629997193986249),(1246,1139545411738575036),(1247,122060489121946),(1248,76171182144862937690120394),(1249,1134973634403524686),(1250,114852675792884724251983932),(1251,136904701575337),(1252,1228851),(1253,111225898334040836727767088),(1254,3449191),(1255,8412728729038447247554),(1256,623994324130726197704858894538),(1257,9187505493132019597506),(1258,113643749955257344492765209),(1259,16711876713),(1260,136903694622889),(1261,8781708621216587301003),(1262,133603213525146),(1263,102815948423322),(1264,1094504467595583690),(1265,1540145),(1267,873790146729861258),(1268,1878064824006230098),(1269,2332744531810993868252225357930575),(1270,1094503914617913483),(1271,1139544861244612796),(1273,999919527894032538),(1274,133605831098555),(1275,12147933331),(1276,576514084926357592),(1277,132506923573467),(1279,136905372664009),(1280,1139544860908822701),(1281,70730351792736862400512194),(1282,4722875449008146071632),(1283,1085498367919587497),(1285,9187564047074940551344),(1287,4722929486155689426973),(1288,1139545411738632373),(1289,28455207006),(1290,136905506881749),(1292,1058449279075852442),(1293,134156727894203),(1295,134156727894197),(1296,995365892903387224),(1297,316946806196426611263493832784),(1298,136905506963637),(1299,129205167038618),(1300,599233709365916789913710854338),(1301,1085498367583994025),(1302,14564253847),(1303,3514711),(1305,16308986022),(1306,136905506832565),(1307,122607224225838),(1308,1035925232752582790),(1309,11677728814),(1310,106390195055573523063504925),(1311,136904701575369),(1312,25569525854),(1313,4722929496601989464156),(1314,9298280542512233480372),(1315,9187564043226314383554),(1318,139104932921525),(1319,1139539913106481325),(1320,1139547609687875765),(1321,16175161566),(1322,15200693646216236204092),(1323,16174776489),(1324,8781695141208057774274),(1325,126455783997608),(1326,106390195001530327535157327),(1327,13356023943),(1328,1121530463808970968),(1329,1139547611231781084),(1330,1071986469457453099),(1331,576514084926357584),(1332,133056947904739),(1333,8966194109340494217387),(1335,73148203431966120884183245),(1337,4722888963654916227154),(1338,1135041812513849533),(1340,136905372663977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314553,get4 s1314553 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314553 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f226ec5170bd5 0x182426c450993d2 0x185412744d9802e 0x143e2d185ca8a1b) (w 0xdb61b684710ac5 0x11141b64117822e 0x1f3430187d1022e 0x45e2ff87d30c0a)) (q (w 0x144415b83831405 0x89411e44458a3a 0x107c5318a6e8aa7 0xb84443844502e6) (w 0x1f443e687d3022e 0x1eec30186050bfe 0x28ec26c80170f8e 0xb5c223836c822f))) (q (q (w 0x1f443e687d302e7 0xb5e30186050bfe 0x17ec3e689ff0fa1 0x103c3e982b70bfa) (w 0x1f0c2318411081a 0x5c3e387bb05ae 0x28ea16bc11709b2 0xdb600b87d30bfe)) (q (w 0xdb408b84b90b9d 0x5c30287cd05ae 0x28ea08bc6090f86 0x5c08b87d10c06) (w 0x5c22c830c822f 0xbc216bc1170bee 0x181451b42f188e2 0xbc2186c117002e)))) (q (q (q (w 0x1f341b681730972 0xb5c08b85f7061a 0x1f443018a3682e7 0x5e00b811702e6) (w 0x16b208bc1350895 0x5ce2e58135871a 0xb5e1a682a11165 0x12ba178c2330b95)) (q (w 0x9b4307430d880e 0x45e281811686db 0x10362c985910a15 0x151a207c0d107a5) (w 0x4ea222c6110952 0x4f2223c02b0126 0x12dc285447180aa 0xd4449c44b9896a))) (q (q (w 0x155e07483ee89b3 0x23da2b4c0df04c1 0xe0c2be45d187f2 0x119424f4613871a) (w 0x192623786128c57 0x79a32ec38306e9 0x274a33ac1e5112e 0x22a22c6c3b90b1a)) (q (w 0x1ebc143467d8706 0xcac2ca469d8582 0x1fd423789d08657 0x98404a825c8b2b) (w 0x1a962e787908d47 0x73a365c90707d1 0x4642e646e182ae 0x1aa42b641198b9e))))) (q (q (q (q (w 0x5240fa89548d53 0x1bb648081cc83eb 0x18ec0e747178306 0x272c0c388c28c77) (w 0xc6e18d83588eab 0x1e5615b838b07d1 0x1e523d7c091027d 0x14bc0f1479593e6)) (q (w 0x1ee60b2823e8f6f 0x1eee09e813b03cd 0x92a3e2c0e71309 0x20c27b47f58c82) (w 0x1ae4270408389fe 0x5a40a5855289c3 0x109c22846b9847e 0xc9421144519396))) (q (q (w 0x150a402c5ef0bda 0x173425485851212 0x257c42d48818b9e 0x22a648081ca912f) (w 0x25e245ac2310bd9 0x7214bc29708ee 0x1c40e744778406 0x22ee29580829173)) (q (w 0x742461c5e714e9 0xa425347f58fea 0x1c5c3504029804e 0x232e2cb85ca8e2f) (w 0x1fca467c0b30f5d 0xfaa3f9c0b30162 0xe1634f8377070a 0x92c46ac157034d)))) (q (q (q (w 0x235e48086150396 0x233e11f88cf0475 0x23ae15b83710d95 0xab420a89b10d95) (w 0x5dc4c546cb937e 0x2cc0b4814b0292 0x17c2484c23d0476 0x258c02649398a46)) (q (w 0x261628185da809b 0x239c4d8c12111e5 0x17402f897891cf 0x32c04e80fa80bf) (w 0x25e6233856e8197 0x26ee27c831f09fd 0x1df44e8c0710e19 0x27a6160833093cb))) (q (q (w 0x288a4f8c3430a8d 0x13e24fec605067e 0x17d2504c52b0a2a 0x14cc4ed49b7936e) (w 0x34003865093b7 0x7cc0034a0d90b2 0x7cc3a94a1783ee 0x6d40d24a1d83ee)) (q (w 0x3400387989447 0x4ec0f04a318fbe 0x5540068007027a 0x78402789e6946f) (w 0xd9c47b49e783c6 0x28c60088a309477 0x28da524c0e504c1 0x343254a378022)))))) (q (q (q (q (q (w 0x1e1c0088787000e 0x17b41c885aa9497 0x25d2537c5f114db 0x29c62ae85610646) (w 0x293a53bc5670595 0x29b613c851914da 0x19d24dec9bd0b55 0x7d20c8c1e70322)) (q (w 0x16a20fac51f0a5e 0xd3440b45a9937a 0xfe43b749bd8682 0x3843d24a7b87ee) (w 0x1cba53ec7dd01ca 0x158253fc76d076a 0x14d42fc4a818176 0x2a1629689629507))) (q (q (w 0x2a1e3ee83f90ead 0xcb2544c5110ab9 0x27cc1844a8b85ea 0xd042274a8d87de) (w 0x2a460748260951f 0x982549c5310949 0x13cc3614a958326 0x1d7c2038840952f)) (q (w 0x270c40c4a9994f6 0x2a6e2c3886a9387 0x2a7639685870e51 0x2a7e295852d0d85) (w 0xfea550c5970bd9 0xc942924895912a 0x2a960fb81549547 0x25da45ec5331179)))) (q (q (q (w 0x2a644b349778b0a 0x2a9e281878a92cf 0x2a8e2f68aa30bdd 0x792554c4fb0f15) (w 0x17dc555c0250056 0x2abe0db8a4a955b 0x8fc11d8aad0f5d 0x23c44838422955b)) (q (w 0x2ac61c882910642 0x172c2e682e70959 0xe34156860a9567 0xb42305cab30b5a) (w 0x6b40b882290626 0x150c2ed85d90a82 0x3741f541718bfa 0xac41ac40dd860a))) (q (q (w 0x8a615c862a835b 0xb460f280510349 0x292a2ecc4ab0a85 0x15a2102c2050416) (w 0x9d4147420b84f6 0x144450889a08ad3 0x26e629689b88c57 0x17c2508c3210845)) (q (w 0x1572558c5ed1562 0x2ac255ac4bf0a5a 0xd9c3bf4ab78506 0x299c2e789349573) (w 0x17c41f8878311e6 0xb8c17083350a3e 0x3ba1a9c28306a6 0xd4c55b40ef80ae))))) (q (q (q (q (w 0xd4e28f87870ef6 0x2ade2d282770bd9 0x110c1e3866f0845 0x23c43c14abb81f2) (w 0xa443c087511576 0x1dec2e584c9120e 0x294419285a50f0e 0x8242b14ab7956e)) (q (w 0x29e444385cb0bc6 0x221e26587870ef6 0x1e0255dc0bb08c5 0x1e243be8a2913d6) (w 0xe7c4b18a850bee 0x1e1c15b878b0f1e 0x15a2542c77f0ef6 0x2adc5258abd8412))) (q (q (w 0x2afe28885ec956f 0x2b0653c81af1495 0x248a069c5c701a5 0x147432d4ac384fe) (w 0x292c069838b056e 0x1dec26584c90b8e 0x292a069cac10f0e 0x13260698a4d110e)) (q (w 0x158c280851d1509 0x92a32dc8f507ea 0x73431988ed034e 0x5dc2f889e504ca) (w 0x196c0f4854d040a 0x1e2c2978775030e 0x165c2d1877707ea 0x8242b041a78b96)))) (q (q (q (w 0x143c15b41a7834e 0x1dec104855d0a3a 0x8160d382e10f0e 0x1abc3c082f50d39) (w 0xd444f2878f0efe 0x1e2453186fd056e 0x1dd43be88f50f16 0x14ac296854b083e)) (q (w 0xb8410285f70a5e 0x1e1c3bd8a4b034e 0x34c560839f156e 0x34e0698a4d0992) (w 0xada0d3c2f507a9 0x1aa4246420586aa 0x17f42818a0486ab 0x107e0c384de87eb))) (q (q (w 0x292a264c3f70f01 0x40c3a8450f82be 0x14a431781c1037e 0x192a317c7930a02) (w 0x146c325465b8442 0xdd228dc0590442 0xbfc354c2cb000a 0xdcc32542ff856e)) (q (w 0xbfc15582c902c2 0x16428d85830ffe 0x14c43c3877b09de 0xc14325416188de) (w 0x143a28dc6ef06e6 0x160c36782310a32 0xb242b3851b0afa 0x26ec27c8787055a))))))) (q (q (q (q (q (q (w 0x1bbe237853102c2 0x135237ec0050595 0x51452c81491412 0x16842ce86fd0c96) (w 0x13e418283710afa 0x5844dd86ef056e 0x11bc3bd87870a62 0xc1c00182ca8dfb)) (q (w 0x5844dd86ef0dfa 0x1b3a0b0c46f0a62 0x11bc15b86a90a2e 0x6dc10d81448d53) (w 0xac429884ff13c2 0xcaa377c46f0ffe 0x1b942a0833d0672 0xe5c34088ff0c22))) (q (q (w 0xe240628731075a 0x1e342be860106ba 0x1bbc2e985110b3a 0xb435483790c92) (w 0x296416584a90046 0x1dec3c084370efe 0x15943c287790f0e 0x1df415c846f0a62)) (q (w 0x5844f085010f22 0x16842ce81448673 0x51615883710afa 0x198c1d183ab0c49) (w 0x24a447f83f3072e 0x1c341a185410d8a 0x18040be835d010a 0x145c3c684d50d9e)))) (q (q (q (w 0xc2c1e583270646 0xa40118145056e 0x23d452c82cb0952 0x1de43c3877b0efe) (w 0x1df415c84d70f0a 0x27840db85010f22 0x11bc298816109fe 0x212011c339078e)) (q (w 0x7440e589e503d2 0xd0c2b0878c828b 0x21438689d10662 0x1e4c2fd8a128397) (w 0x292c10d857f0b3e 0x18dc33881cb02ee 0x12c3ba81450c72 0x1df415c8995033a))) (q (q (w 0x60c4f081b70f22 0xb7416c816109fe 0x159c0ab88f505be 0xb6623785310046) (w 0x1b3c04a85e307d9 0xb761b9857d0b06 0x27840db859f0a1d 0xb7e237853109fe)) (q (w 0x1b3c04c84470479 0x192c16e801b05be 0xab4164856705b2 0x1dec0b089e10046) (w 0x8e23785310f0e 0x13fc0db89c71495 0xb6c164851b13c2 0x166423785310556))))) (q (q (q (q (w 0x2aba0b0c0230b36 0x29644dd89e1098e 0x1dec0b082b705fe 0x166423785310f0e) (w 0x196a0b0c0230b36 0xb2a16cc4a1005e 0x14c416c849b14be 0x196a16cc46f0b06)) (q (w 0x5842c182d90592 0x11bc50f416188de 0xf84158830685b3 0x64437a808305fe) (w 0x87c237857d0a62 0x296426382d91496 0x192c1648029005e 0x5842be857f0132))) (q (q (w 0x11bc29887870ef6 0x236449340298046 0x86c3568a4b0a32 0x11bc29885970afe) (w 0x172426282ca805f 0x2c001857d0cba 0x65c29884ff060a 0x58623780230052)) (q (w 0x166415b82db147d 0x292c0cb89bb02c2 0x1e1c3bd821b0d5a 0x11bc29880230052) (w 0x72c472814482c3 0x25ac3ba817702f2 0x6dc0ce804b1496 0x5160ab877d0306)))) (q (q (q (w 0x14c427f89bb0a35 0x1ffc2c180290006 0x23ca0bcc46f02c2 0x514155842d0df6) (w 0x1dec2ca89c112d6 0x1644f089950572 0x65c52584c70942 0x166c017802902f2)) (q (w 0x11bc01181610afe 0x258c4e3402f8a62 0x5dc0178513056e 0x278452584c70942) (w 0x166c0bc8059032e 0xa40b0857f0ffe 0x14c43c3877b0046 0x130415b402388de))) (q (q (w 0xaac2ca40298a26 0x166c2cf802909aa 0x292c10d857f0ffe 0x1dec02c819713c2) (w 0x14c4253817b0f0e 0xbe01183b308de 0x8c253844709d5 0x1dec017846f0a62)) (q (w 0x5860b3864a828b 0x5142bf40998132 0x14c4253802f0132 0x58204cc02308de) (w 0x160a0a2c4a70442 0x14c401781450132 0x157a017c02308de 0x26c525409986a6)))))) (q (q (q (q (q (w 0xecc253817b0a32 0x11bc01784f90046 0x7b44b741618a62 0x2654042870d13ca) (w 0x55c1d984a9028a 0x13e42808023094e 0x1dd4298846f005e 0xbac2d7857f02ca)) (q (w 0x5ec26a82ad05c6 0x17f401183b3094e 0x6ec0a787930f1a 0x5844dd85290382) (w 0x14c4237802f09f2 0x51402b862e82f3 0x239c3c0821f0eee 0x1ffc2be83710712))) (q (q (w 0x131415b85990f66 0x1dec3c685fd02f2 0x13e401183b30f0e 0xbc27f82ef1376) (w 0x5843c9846f0a62 0x292c10d87fe828b 0x1dec0a28a090052 0xecc253817b0f0e)) (q (w 0x11bc01784f90046 0xe9c35240238a62 0x180c43d4029873e 0x8ea017c93310a2) (w 0x22bc50941458276 0x25943e1416188ce 0x1fa41d6873682f3 0x65e1b3840e8323)))) (q (q (q (w 0x1dfa0e0c52f0bf1 0xeb43a041cb875a 0xea442742c9874e 0x1cf2165c2c90e9a) (w 0x20bc16cc821076a 0x15643db42db8596 0xd6a16ec2e309a2 0x4ea16fc2ad0562)) (q (w 0x202a17fc0e301ce 0x8ea185c73b0752 0x14d44a143238462 0xcf60ec85f88673) (w 0xa3a1adc6170bb5 0x2d21c4c5f903b2 0xb043be43a382c6 0xf2e1d4877e8757))) (q (q (w 0xf8642483a90e8d 0x7cc1f9c283051d 0x14602881e08937 0x8fc11d80910449) (w 0xcf619e823a89d7 0x1dfa287c5330bf1 0xd3451e451b874e 0x4ac091870d0ea2)) (q (w 0x14602881e48a63 0x1e2a193c32700d1 0x234c0e6832f14ca 0x1c343be89e50682) (w 0x150622188f30eea 0x156610482031495 0x1321abc35713c9 0x173c53885cb071a))))) (q (q (q (q (w 0xfec1b18572809b 0x173c16d459586ce 0xf0c2e445a1873e 0xabc24282b50902) (w 0x9840cc87ae8c5f 0x26cc2a2464984be 0x226c1e686c507e2 0xa7c23a465b867e)) (q (w 0xd614f803488eb 0x230a223c29d088d 0x120c29346638722 0x12b624084ac8a4f) (w 0x272a164c2c905b1 0x443a942d98bfa 0xb1e2fd82c68d4b 0xfea354c5fd1389))) (q (q (w 0x5440fa43fb886a 0x1ab62958a8883eb 0x5a143c437050d 0x10cc4fe46ef91e6) (w 0x4e609c82968df7 0x29b214bc60514b9 0x23e450146fd829e 0x1b3e4a886ce8e9b)) (q (w 0x1b2a2c6c52b0b19 0x257c55946cb856a 0x1ede30088b08ea7 0x224a443c5fb1141) (w 0x18141e648938872 0x142e23d850a879b 0x12e216bc60505ad 0x17fc18644b988f2)))) (q (q (q (w 0x103623d840c861b 0x1142259c4790965 0x180c1af44518bfa 0x228647c8a2886bf) (w 0x14c23cac9bf0f29 0x17f444045318c0a 0x196e219865a9103 0x13dc27c8059060d)) (q (w 0x1a960aa86a4915f 0xa5a1ffc43507fd 0x180425842978866 0xf3621983cc8963) (w 0x19fa219c4371279 0x10e434e467f8bfe 0x22c621c89ea8d3b 0x1d52298c11b0a61))) (q (q (w 0x181432d47558bfa 0x230e0db85248cb7 0xb041a080710661 0x9bc2d748d98862) (w 0x1f7c51848e784ea 0x1ffc2d7857e8fbf 0x249e51181de8b5f 0x28ea499c3f107d1)) (q (w 0x123a49ec3f901a2 0x9fc147494388ce 0x20741a0872c92cb 0x1c2c1a0875a92d7) (w 0x2656155897492df 0x27da4e0c2c10921 0x140b449c58162 0x120c2ae49cb844a)))))))) (q (q (q (q (q (q (q (w 0xb0443349e18902 0x9411f49eb903a 0x280e22d85f893fb 0x1dfa269c99509a5) (w 0x5943a94995850e 0x282606080b4940b 0x279a50fca05047d 0x159c26a49e780aa)) (q (w 0x1ebc11d44a18942 0x14411f84d5804a 0x159e29a894503ca 0x1e0c511c1310e19) (w 0x28c619f83431453 0x4251dc0250169 0x12ac43d4a3d938a 0xd0c4074a3f90ce))) (q (q (w 0xfe438e4a5d8e3e 0x23ac48387ac94bf 0x162432c47ad801e 0x13dc02c81a091d7) (w 0x4843774a6589f2 0x2a1623a849e94db 0x172a544c17709d5 0x15442fc4aaf897e)) (q (w 0x58c09d4ab38b96 0x48438f4ab7919e 0x2b1610c823a9583 0x2b1e2e582310479) (w 0x12a425585cb0f21 0x2b2e13482c69593 0x14a219ec21b0679 0x1eea4ddc4f91376)))) (q (q (q (w 0x285c00687bb8022 0x2b360f981f702aa 0x285c00680110c99 0x197a567c1f703e6) (w 0x216c003800d0022 0x29de53b84a695a3 0x2b4e41685871061 0x26256ac2f509c5)) (q (w 0xbac01d40998a3e 0x2b5e21d83ea85d7 0x2b66138826f146d 0x173c2e5838d14e9) (w 0x8242b484cb051e 0x257c10b821f0d4a 0x1e9c05a4a7588ee 0x1e9e54f852b13ea))) (q (q (w 0x15844b18a030785 0xe3406085ad0f4e 0x9bc2b485cf0b96 0x23c12f47a7851e) (w 0x1dce137877295b7 0x1bde002808f0ded 0x2b7628884110d4d 0x16762af859d1421)) (q (w 0x158a508c52b1405 0x57c3614adf88c2 0x2b8610f8a330b5e 0x2b8e28f85a9007d) (w 0x142a572c131041d 0x27c43de4ae78696 0x7c0bb8a328f7b 0x21642c3885c95d3))))) (q (q (q (q (w 0x161c5064aeb90b6 0x34008865f11de 0x502576caeb000e 0x11fc003800d0022) (w 0x2bbe10b86a48283 0x55400680110275 0x2bce0f9801c95e3 0x15c257ac3870b59)) (q (w 0x161c4384af78c2e 0x74c1474af990ea 0x2bf6137895d15f7 0xa3a57fc97b0f1d) (w 0x15c0784b0183ee 0x236a581c6a304c2 0x236e14f829b054e 0x72582c2071495))) (q (q (w 0x7fc0f14b078376 0x48c39841e38a5e 0x2c2610b8a1c83ff 0x29a627d8a6909f9) (w 0x2c2e100820715dd 0x8f4586c08f04c5 0xac11e4b0f843a 0x8f2588c21f1466)) (q (w 0xac0ae8b1395de 0x109e21382d8962b 0x173258bcaef0475 0x1cc258cc4d105ce) (w 0x231437e41cb8396 0xdd20cac271032a 0xdf42d543dd87ba 0x2c0a37ecaa314de)))) (q (q (q (w 0x3c3254b0387be 0x168c3374b1b8012 0x2c760be85688cdf 0x1492291c52315de) (w 0x9c4fe4b1f89fe 0xb8c17085ce804f 0x2c861df80b493fb 0x8f4563821f0269)) (q (w 0x2c8e1df85cb016a 0x16b610f82170b59 0x29ba592c1b900a1 0x1e0a593c6fd0376) (w 0x7b43864b298a62 0x134e2698a709657 0x8ea596c43b0f01 0x229c44c4b2f82ca))) (q (q (w 0x24ce1ae8932914f 0x2bba598c253051d 0x2cce11e823f02be 0x8fa53bc15f14ed) (w 0x5f40bb85cf1412 0x2cd612f828f15de 0x1e0421584f507d9 0x1ba415581a30b06)) (q (w 0x1e0c1e1800b0126 0xe7c3c98459016a 0x29ac0d1442b8182 0x2c05a46e9888e) (w 0x10ac2fc86e914d7 0x172c1c680c1026a 0x57413a82730b9e 0x95c11e817b02b6)))))) (q (q (q (q (q (w 0x10ae138826f1496 0x226c27183cf0ad9 0xb1c379896d12e6 0xb1a1e7c5fb07fa) (w 0xd741f8856d0c2e 0xf3c3c0869f07d6 0x2b843c7894b12f6 0x1e4c0cf80590f16)) (q (w 0x57c3c487910306 0x25ec1d687b6879f 0x23d43bf87310f1a 0x1ba4055852b0f1e) (w 0x17dc1e7864b0346 0x57c3c4815b02ba 0xf3e3c8823d1496 0x101c1fe8b2d0f05))) (q (q (w 0x17ec52082c68c2f 0x12ac2c288a68d3f 0x2ac3c685810396 0x27b405c855d088e) (w 0x2b8414f846509da 0x185c34f878f0b5e 0x1e441e785f9085a 0x9cc3a882650856)) (q (w 0x5740ab82750f26 0x57c3c4817b02ee 0x9c41378a4b047a 0x25dc2ee425784ae) (w 0x12f437983cf87a6 0x1df21e9c8c91136 0x9941e9842b886e 0x1e4c139875107fa)))) (q (q (q (w 0x12ac24746e984ea 0x10ac34f48a79296 0x9942fd86e90f1e 0x3b43c083fd018e) (w 0x57411e808f0c96 0x98c138826f1496 0x1e4c139875104ae 0x17f4257442b84ea)) (q (w 0x16143c688f30f06 0x172c3d3839f1646 0xff421587910b9e 0x23c32580ed0f02) (w 0x99411e825704c6 0x9d43c982730ea2 0x5ec0bb815b02ba 0x95e138826f1496))) (q (q (w 0x10ae22588dd058d 0x2aa212bc2570475 0x178417782f50a02 0x25cc25e86f307a2) (w 0x18b2257c5710db6 0x1a7c3c884af0b0a 0x1dfc3be878106ce 0x17e421686170876)) (q (w 0x1e4c139875104ca 0x1e3c12982750422 0xfea257c257043e 0x2942fe878101aa) (w 0xddc11f878d13e6 0xee40bd84cb0efe 0x17342e5868f073e 0x1e4c3c3858512f6))))) (q (q (q (q (w 0x1df206acb1b0f1e 0x1404534878b05ea 0x1bcc1e885e105de 0x15c436d8973097a) (w 0x9941fe8ab90f1e 0x5cc2e743d18f1e 0x1e4436dc4cb0bc3 0x1e4c2fe85fb0f1a)) (q (w 0x177449985708dd3 0x18a43c086f312e2 0x1e3c13283d11136 0x17dc3c980d50bee) (w 0x1d4425786e911ea 0x9c41378a4b04e6 0x94c10e82750422 0x35612b821f04aa))) (q (q (w 0x27e4379839f0e05 0x271a1e8c5ff1136 0x1e420b9c4c702e6 0x1e3c3c9869f07a2) (w 0x1e4c203821f04ca 0x1e0c139875104ea 0x35612b80d511e6 0x1e2a044c2c10111)) (q (w 0xd6c2b742578046 0x9de13b825e86b7 0x1d0c00680110da1 0x17ba1e8c743000e) (w 0x1c33244af9402 0x1b4642a8011001a 0x4f2374c15b047d 0x1e72381c011000e)))) (q (q (q (w 0x2044008800d000e 0x61c27088d08e87 0x17b42aa85ca89c3 0x1b5c2b747a7851e) (w 0x51236bc467083e 0x34003820302aa 0x12142d286a50022 0xa3c1018a570f4e)) (q (w 0x215600381448f4f 0x55446ec011001a 0x4442a496d8d4a 0x16c444b800d0d4a) (w 0x9fc141885582aa 0xa0c06949778f4e 0x61c4d540d38f4e 0x203c17a88329357))) (q (q (w 0x27f41e185ce93e7 0x172c2f285a30ac6 0x8243d380d30236 0x2b7a069c9770996) (w 0x34c2e585cf0bca 0x1e9c4bb82090996 0x1e9e13a825c81a7 0x1e924bbc2750bd9)) (q (w 0x28060068011000e 0x1d42554c6031149 0x3400a4ab981a2 0x28064228a00802b) (w 0x3400880070c99 0x445064adf90a6 0x734472832e941b 0x22a645485f495c3))))))) (q (q (q (q (q (q (w 0x1e0a58dc5fd1425 0x2cb611e8b238216 0x12042e44b378462 0xaa436745c9890a) (w 0x68a367c29f053a 0x1eaa59cc03509e6 0xf5259dc5fd0686 0xc1427f44038806)) (q (w 0x2cfe1b882b6967b 0x1a0e11086830b05 0x1d725a0c3f70899 0xefc2e64b43880e) (w 0x143628685f4968b 0xdd62c187ff06e9 0x101c5a3c34114cd 0x1a241e74b498eba))) (q (q (w 0x267c38d43cf9216 0x17f41a68b40933f 0xd342038a669683 0x23ce2fe88f31042) (w 0x248a366c3f10d99 0xfe42074b4b845a 0x2d3e2cb85ee969b 0x176a5a8c501083d)) (q (w 0x150a283c41f0a0e 0x61c4db4b538a06 0x2d5648385ee936f 0x14445abc52b0abd) (w 0x2a4c23a84a296b3 0x6cc0dd84fa9527 0x1584290811296b7 0xd4410241138abe)))) (q (q (q (w 0xd46370823e840b 0x1eba370c1870495 0x1ee411d80511556 0x8c43054aab82ca) (w 0x1445564b5d8ea6 0x232c1738044955b 0x169458c4045922e 0x1c41974b19949a)) (q (w 0x25644d684e296bf 0x275c2a34b6188ce 0x226c32d86c5073e 0x88418b465b867e) (w 0x275e0ad84ea862f 0x13aa5b1c5a509d5 0x15725b2c1cf02ae 0x7f452d404d809a))) (q (q (w 0x161c3b7455d897e 0xc9c0814b678ed6 0x240b18aac864f 0xe9c1a0881a96d3) (w 0x9825b5c44b089a 0x2bdc1634b6d836e 0x213457bc58706ce 0x5a5b7c211043e)) (q (w 0x1b40ab81c703ca 0x132c2b041c783d2 0x2dce1bb83ec96e3 0x1d7a026c4cb0099) (w 0x101c3afc751087e 0x6e455a4a7b94f6 0xe9c3954ab5837e 0xcda5b5cb6b0896))))) (q (q (q (q (w 0xcda5bac76d12de 0x2dd4203887b12d6 0x824026433796d6 0x1c6419f8726809b) (w 0x6cc4ef49bd937a 0x2dd65778b6b803a 0x1e345bbc34d14cd 0x1e4c2ff82170ab2)) (q (w 0x974057847096f3 0xa3c5bc823d04be 0x35453d877b0e1a 0x46c09581230f26) (w 0xe9c4394b7992c2 0x2dee226844b069a 0x2de608d8b790f05 0x17321c8c3910b59))) (q (q (w 0x17f44254b7d8cc6 0x27e41a0830a96ff 0xb9c1e14b8194ce 0x17342e5838b1707) (w 0x55400687028717 0x4400680f08e07 0x5861608160970b 0x2e1e12e891d0345)) (q (w 0x13e2506c8591419 0x2e262fb81410e06 0x2db250cc2791431 0x13bc0d14b6d84f2) (w 0x1b8c5b683ed00b2 0x37c2f7825f0be2 0x37e105841904f6 0x1b0c2be829d167d)))) (q (q (q (w 0x62a105c4cd0986 0x23ea0c5c05909de 0x9ee15982b50846 0x1e3c3c481610f15) (w 0x9840cf86fc82c3 0xcfc1d082968987 0x132626487928743 0x98a01cc0390189)) (q (w 0x1962062c703170a 0x1132202c4050802 0x24a446c44ef87e2 0x2db61088126967f) (w 0x19060e786410499 0x20525c2c15f09d5 0x16fa5c5c81716b2 0x173a23ec47d08f2))) (q (q (w 0x8ec37380c101ae 0xe542244b8d847a 0x19c446f8b4d0662 0xfe431986390d12) (w 0x2d641b2831a872b 0x2d362fb851109f6 0xa6614f8299093d 0x296a24fc2791529)) (q (w 0x140784a9595de 0x2bbc13b4b8f8006 0x1a940624b91801a 0x3b4075879c818b) (w 0x1c00880149727 0x2e5611886a4802b 0x2e5e1b2831b0abd 0xa2614484211271)))))) (q (q (q (q (q (w 0x245c5ccc17b09d5 0x4fc0a24b9b8b9e 0x26464c8886c828b 0x4f226cc5f709b1) (w 0x2e7612e891d0dce 0x61c4db88d503a1 0x29da5cfc5f51202 0x173253bc5f708de)) (q (w 0x10fc4064ba18b5a 0x2364432480d8efa 0x2e9645a8a6e9747 0x2225d3c1571151) (w 0x124a044c92911fe 0x140c40b44938582 0x4432a4ba9902a 0x22925d5c00d000e))) (q (q (w 0x194a19dc3a50676 0xe9600680070022 0x23fc044837b072d 0x12ac00c85470d8a) (w 0x6616083a7067e 0x17dc27c81b514c9 0x3c14d88ba8113 0xc742f8437b853e)) (q (w 0x22ee2fb808909ee 0x1b5616084670da9 0x22ee2fb88bb115d 0x172a5d6c4cf056d) (w 0xd8439c4baf8b36 0x2241ec85f08e73 0x22ec5d8c5f709ee 0x2ece21185f09177)))) (q (q (q (w 0x1e225dac1b30e05 0x26225dbc77d13d2 0xfc41ed844b0e2e 0x1bf410486a487b7) (w 0x2b8a38bc2751226 0x146c5544bb98506 0x1c343c883411777 0x1c6c5a48830977b)) (q (w 0x21a4069886c9693 0x441ba4bbf90de 0x23643894bc18d4a 0x9fc0a04bc38fc2) (w 0x151c3934bc58506 0xa0c13f8ad0978f 0x53c13f8aa29793 0x80c3528b869797))) (q (q (w 0x2cac3c64bcd8412 0x2f3e48081cf1657 0x2f4630285ff10e9 0x2f4e3f2818710d1) (w 0x1d525eacb491015 0x203c38f8a5d00e2 0x61c46b85f497af 0x5c5cf877697b3)) (q (w 0x34c3c58935173f 0x994095811b13ca 0x234a5edc017051e 0x24d45eeca130c6e) (w 0x34c3c58bdb03d2 0x5c095811b13ca 0x9945cf878a97b7 0x46c09589e5173f))))) (q (q (q (q (w 0x18143c64bdf802e 0x46c5ed8bdf17c3 0x52c0a7820e97bf 0x2f765ee878a97c7) (w 0x27945ef828f03d2 0x2f7e00b812b0236 0x2f7a277c4ef0be1 0x2f6e08d8bdb17c2)) (q (w 0x46c4f28b9f051d 0x1e4a5cfc0170256 0x46c5cf8bdf8bfe 0x2ef43be4b9f97b6) (w 0x5c4f28bdc977b 0x2e7c0f4811b17be 0x8fa5cfcbdb0256 0x61c3fa4bdb82ee))) (q (q (w 0x2f764f887e48feb 0x80c5e68217170d 0x2de413a85691226 0x127c59a4bcd973e) (w 0x244c05787af01da 0x258413a8b9d0236 0x127c10f8b26893f 0x15a413a8961173a)) (q (w 0x2c9c302865a893f 0x3c3f789f50ca6 0x110424f829f053a 0x15a40f48961015e) (w 0x1e3224fc2750236 0x1a9c1f8877d052e 0x2bbc31c81bb11be 0x8fc0ab8177039e)))) (q (q (q (w 0x2f8c4f2849f047a 0x244c0f4812b0236 0x2e7c00b82750ad2 0x127e5cf8b79179a) (w 0x127c59ac11b0f05 0x2e762418088893f 0x2244dd84830e05 0xfb25cfc5f70282)) (q (w 0x26841b780550aea 0x6d448383590342 0x2d64147836509ea 0x34c1bd85f7169a) (w 0x13d628888bb08fe 0x17dc28a8b9712d1 0x268620382968aeb 0xe9c16b83db1365))) (q (q (w 0x1e343c8870d0efe 0x27842ba896c87b7 0x2e7435245758bee 0x8b42ba81b90282) (w 0x2e345de87828aeb 0x127c08d812b0aea 0x1e4c2ff8a128aeb 0x25b25a6c1cf0c6e)) (q (w 0x9fc5e28bb10906 0x2cac5a64b8d8506 0x4ac4f2894102ae 0x14c25a6c0170236) (w 0x1e4c3c6832f1256 0x24ae09589bd0efa 0x2d345cf896905de 0x4ac4f285750bee))))))))) (q (q (q (q (q (q (q (q (w 0x46c2208b8d002e 0x15d608d8783093e 0x11325a6c11b0881 0xcd431c88df126a) (w 0x60c4dc81570392 0x8c427d84730476 0xf644838b370b3e 0x17b423f814107e2)) (q (w 0x34c28888bb0be2 0xdec0f480170bee 0x2d1a0e4c28f0406 0x1c343af86170bfe) (w 0xf1c095877d0f26 0x279409181c90f06 0x127c08d85750256 0x24aa0e4cb4d002e))) (q (q (w 0x17c459a812b13ca 0x6ec5ad82ef07b2 0x4ac5a681c9041e 0x5c08d8575051e) (w 0x296a0e4c49f0bee 0x120c52c84f904a6 0x5040aa82af0902 0x17dc137827112da)) (q (w 0x1b9c48e864a86f7 0x2bbc4898b7887b3 0x289c1f18b5a8aeb 0xa3c22083d90aea) (w 0x7244b0811b06f6 0x238a0e4c49f0bee 0x21444238a5d0bfa 0xdee407884b1042)))) (q (q (q (w 0xc1614d83050171 0x1dfc3c883a7075d 0xf8e595878d0e1a 0x2e6c0c0895b0952) (w 0x52c11f80c1017e 0x73c4728bb6817f 0x57c4f28b2b0efe 0xa2c4de80bf02ae)) (q (w 0x13d43c1814b0292 0x2d34091828b0256 0x52424f811b002e 0x1e4205fc1c90296) (w 0x1e343bf87890032 0x135c3be87710ef2 0x232c00cc95b0f06 0x5dc275856514ee))) (q (q (w 0x2fc0f4820902fa 0x2d341e381230516 0x12ec0a4814b093e 0x6205fc1c90236) (w 0x29dc22085cf078e 0x8fc27580c10aca 0x7a4104817d02ee 0x52c24f80bf051e)) (q (w 0x660e4811b0976 0xf6a05fc27516f1 0x5e416b43db93ca 0x11041ed87110f9a) (w 0x3b426143db92b6 0x2e9428083db0f4a 0x3042e78b790882 0x5dc1ec8a33047e))))) (q (q (q (q (w 0xa3c0f4820902fa 0x46c00c8961017e 0x52c0a484bb0256 0x119c20f40198392) (w 0x25b20e4c765017f 0x1c321ecc28304fe 0x8fa1edc78d16ee 0x80c147449f8182)) (q (w 0x130e1c585ee8977 0x1c3d044f58b4a 0x22922bac011001a 0x232c2754617869a) (w 0x27e2325c15f098e 0x834099475f8752 0x215c1d248bb851e 0x5ec10584ea874b))) (q (q (w 0x157c2b08b590bca 0x53413f82750bee 0xed440d420b8412 0x28842f8473b8e76) (w 0x1a6c30885450a02 0x6439883b5089e 0x13d43c848e58886 0x8041038a4b11ca)) (q (w 0x1e3409981e91462 0x110c00c88bb051e 0x1e3419f8aa891cb 0x2aa2495c7910efa) (w 0x4cc26c820b066a 0x9fc220892b0ab2 0x1e1c3be88e507b2 0x643988791076a)))) (q (q (q (w 0x1e32105c443038a 0x82c0698b9b06fe 0x239406a827f07b2 0x82e0e287870efa) (w 0x264a1bfc8350ae9 0xa24092851f0406 0x3fc2f842898bee 0x25b40dd8b6b07b3)) (q (w 0x1366142828f1226 0x13be0dd89bd09dd 0xa2614284430512 0xd0439583b50e11) (w 0x15d6225844d0e76 0x1a5448089290a81 0x13640dd82890d42 0x4943c385f712da))) (q (q (w 0xa26142828f03d2 0x168420c89b305ad 0x1e34144817d0882 0x7a422180190ab2) (w 0xa14092870d051e 0x18c30c81428513 0x11c0d4816d0622 0x734040807f065e)) (q (w 0x240430e8929039e 0xed422786a10d2a 0x89c5f180d30f22 0x279438683410512) (w 0x3e4147812503d2 0x64398820b050a 0x1e143b88443038a 0x16742f840478efa)))))) (q (q (q (q (q (w 0x147c01f820315c6 0xd4201fc2830bee 0x18e147810b03d2 0xfc0b6c9bd089d) (w 0xa3a01fc44305b6 0x45401f80d309de 0xfe21f8283023a 0x112c1f888fb12d9)) (q (w 0xfc1e8879f0752 0x110c0e280191146 0x17bc16d8a20807f 0x8f45f1823101a6) (w 0x9fc147810b023a 0x110c0e28019007e 0x2bbc38187a6807f 0x2f6a0d4c2751226))) (q (q (w 0x2e02105c28f0216 0x20343ad871907f2 0xd0452f896e8513 0xa244518575089e) (w 0x6408e8115087e 0x2292144c443038a 0xa240698311937a 0x2e6c16d4289823a)) (q (w 0x82c13a8289073e 0x71400c803f0296 0x1c8400a403f8886 0xfe01f8046802b) (w 0x11e3a783b510f5 0x20c2144c44305b5 0x29ec3c943519686 0x1366203876c8833)))) (q (q (q (w 0x13be3ad84071039 0x113c22583f712d5 0x80c5ca855c8b3b 0x18662e685cf12be) (w 0x289410d846f14b5 0x1df41d48a8e88df 0x643bf87310e1a 0x4944518443038a)) (q (w 0x21d420387688e13 0x1e3453d82968e43 0x22ec45187930efa 0x110c0e280190e12) (w 0x150428082d68e13 0x17dc0e2870d0f1a 0xfdc02345419202 0xea4418473b8aea))) (q (q (w 0x8341d2475b8e9e 0x136443d48e58402 0x167639d859c89b3 0xc2239dc2db0621) (w 0x23c29483ed14ca 0xe2c15883830016 0x13141e18441016a 0x17342e58497155e)) (q (w 0x250411e8a5b0dce 0x17dc0a7822d0466 0x1cbc4d087488613 0x20ac1a8829687db) (w 0x125e3ad83ed0752 0x1e4c3988a7b0ebd 0x110c0e280190efe 0xc244b687090502))))) (q (q (q (q (w 0x110c0e2801912be 0x106422543098e12 0x110c0e280190512 0x1c2413e84199146) (w 0x292c14084188ebf 0xc2638483090ebe 0x1cc220cc2db13f1 0x259c4fc475f8796)) (q (w 0xed421588589147 0x1d8c44b8a1b080e 0x1ed41e88141090a 0x9bc139827112da) (w 0x110c0e280190612 0x2dc2184c70904ca 0x113c0b683350412 0x2cac2a0416d8bee))) (q (q (w 0x1a54494877b009a 0x5242fb816d0d42 0x4943848273029a 0x71400c875f0612) (w 0xd04554416d8886 0x494386877d0f22 0x71400c816d0512 0x28cc2f0416d8886)) (q (w 0xa260a5817702fa 0x52c0b680d50515 0x5b638483090292 0xa7c14e89f50bc1) (w 0x52c2fb804d0996 0x21b2184c14d0292 0x5b21e8c87308a2 0x110c4514451822a)))) (q (q (q (w 0x157c08e83588a83 0x8b4158828b0372 0x2abc17389090786 0x161428085cd0b96) (w 0x1c2613285dd0bbe 0x5b421f84510a81 0xa3c52087088a83 0x15041cf875b0c32)) (q (w 0x259c0e280190bee 0x5b421f844308a2 0x1c26085823c8c33 0x257c30c847715de) (w 0x71400c841902da 0x10fc221845112ce 0x26f45e3461982da 0x18c08e81e900e2))) (q (q (w 0x242c2ee8265051e 0x1a6c34b89010c22 0x12a424b85850d42 0x1684185875b0b9a) (w 0x71400c8541073e 0x10fc221845112ce 0x2cca031c16d0c32 0x125e085810716d6)) (q (w 0x11444b380630831 0x71400c816d087e 0x87c30540638886 0x42c24b823f047a) (w 0xc260a6814b0612 0x524105828b0832 0x11444b380630296 0x10fc22181c50032))))))) (q (q (q (q (q (q (w 0x2504275406382da 0x1cac5d1882e82db 0x114608a828a8833 0x125e40e8ba90bbd) (w 0x20c44178ad30bb9 0xfe01f80628a83 0x18e10082031379 0x1a9230cc6f50f15)) (q (w 0x1a94492475f912e 0x2d3c257827f178a 0x133c1e144af8b2e 0x216646589170c26) (w 0x88c4fa84f30f35 0x2d40058669011e 0x87c58885f9047a 0xf0c5e286128447))) (q (q (w 0x245c1c582e7169e 0xcaa3cdc5971196 0xd1c189888f0702 0x27e431484ab0f6e) (w 0x53c5dc43819552 0x14ac2888a649147 0x249640088a308e6 0x22ea495cb0b14b5)) (q (w 0x1c0c3b9862b01fe 0x228c577825d04be 0x22ee13a891301a6 0x25860a58b8508e5) (w 0x160c0ae83730169 0x160a1b9c23b047a 0xa3a4c9c23b093a 0x12642e749a18376)))) (q (q (q (w 0x26e624e86c29367 0x1782520c03f1001 0x2b1c2f04a5f897e 0x20641a0872894ef) (w 0x20660c388a88e53 0x112c227833f09dd 0x2d9c44c876494f7 0x1fac0c3886e951f)) (q (w 0x2d1e0a58b849687 0x257c5a6c4771529 0x1dce10b877296cf 0x17e43b984990bc1) (w 0xb9c5224b718dea 0x85c2f084d1055a 0x2a7444c4a4594b6 0x2dde39588ab0e4e))) (q (q (w 0x2bbc57687b710a5 0x2de610b83a515a2 0x45a5c2c14b0db5 0x21e4435876b080e) (w 0x12ee14184ba822f 0x2692369c89b0da5 0x2af445d486b84fe 0x232c263879a9177)) (q (w 0x245c33e857c934b 0xa0c09b4b8d8b2e 0x2e562cb8752826f 0xa3a5cbc4ab0da5) (w 0x2e7611d8a5b02ee 0x173c2e6849916c5 0x4da24cc39f0bf2 0x146614185190b52))))) (q (q (q (q (w 0x16a63a183c90749 0x5a452d80050449 0x17342d284eb02f6 0x2a1c3ed4b638b9e) (w 0x24ae103892a8fb7 0x8f411f817715dd 0x2a1e13a89130ad2 0x101c38681250ea1)) (q (w 0x1e4c45289f90682 0x1bd43c44b9f8efa 0x2e7e1e58b9e9747 0x2ea652d821b1495) (w 0x71459589e511a5 0x2ec61e4877c91a7 0x12645cf80d30f1a 0x2dc01f8443134a))) (q (q (w 0x2ae41264bb9973e 0x1a8423486150f02 0xcfc37d844f0a02 0x1df43bb877b0f0e) (w 0x8ec13282850422 0x2b241cf82e7051e 0x232c48b8045172a 0x1e24069878d0b2e)) (q (w 0x2d8c1cf8bb088d3 0x34c3c68bb908d2 0x2aa2234cb9f038a 0xcfc2348791076a) (w 0x17e4296878d0efa 0xdcc3c046fb807e 0x14344db8ab90422 0x61c1478265050a)))) (q (q (q (w 0x2a7c5d4878b0412 0x1ddc0e284bb14a6 0x1de41c043738bf2 0x15941da85d30f0a) (w 0x2dc5cf83730f1a 0x1e4437d8789007e 0x21ac52d450d88d2 0x158a564c4bb1496)) (q (w 0x52c1048b999732 0x252c20f85011592 0x1ddc0e289250f16 0x99c46b4ac98f12) (w 0x50c3a8818503d6 0x1c341228577024a 0xd1c36985890b16 0x1e3425587b71166))) (q (q (w 0xcd41f883131592 0x1de401f8aa913f2 0xed45cf87850ee2 0x26b444d86950bea) (w 0x1ddc286878f12b2 0x11a43c886fb0f12 0x8f40478470830b 0x2c4406a825f04ba)) (q (w 0x2d9a0f5c77b043e 0x196c5934267970a 0x1bd43b983b58efa 0x9d42b481e9007e) (w 0x2e7c0f588bb0f1a 0x71422180b7030a 0x1c340dd8b0488d3 0xfc41a686a714a2)))))) (q (q (q (q (q (w 0x1e342b489f9114a 0x11c622181eb1176 0x12ac1d7892b0e19 0x7a43c384710f22) (w 0x7ac45d878d0ad2 0x110c05b8185173e 0xf2c2348789038a 0xf2e0c38ba6830b)) (q (w 0x141a234c1bb041d 0x26dc37989ad0422 0x29da238c89b12b2 0x141e25f85cf0182) (w 0xa3a055c0ab13ed 0x27c2286cbe30466 0x262a32dc1ed0d8e 0x13aa37dc14902fa))) (q (q (w 0x13aa45dc95f0c16 0x1762495ca5b1396 0x1cb439287270a06 0x1c4c4db87249317) (w 0x1f844db885e8e4b 0x21a457c89789397 0x140c54d497990e2 0x217c2c3898493ef)) (q (w 0x2946430886710c6 0x1e320ffc18503fd 0x101c13488011302 0x8c3c581ff0ea2) (w 0x26063bb8793007e 0x226c37986a90c31 0x1e4c13485070f1a 0x141c34f87908a0f)))) (q (q (q (w 0x7fc3a8840704d2 0x1cc401f89810f1e 0x141e3bb8793030a 0xa410884cb14b5) (w 0x7143bf89f9136e 0xfc529878b0eee 0x1e4428d89f88053 0x1a5429840298052)) (q (w 0x9a4014878d1136 0x1cc40ff8751080e 0x141c3bb8793030a 0x7fe0c287308053) (w 0x127e48b8b95093d 0x6c14e8907095d 0x131424a83bb0afa 0x245c2cb849f098e))) (q (q (w 0x7b41d743bb9196 0x127e2338998892b 0xeee06983bb0bf1 0x1e3419f84991149) (w 0x7fc3c383bb01a6 0xa63be803f0052 0x1e343be833f1775 0xa43c885f90a5a)) (q (w 0x23643bf4029807e 0x4ac386877d0f12 0x7fc01488c90ce2 0x264c00684468053) (w 0x225c2fc89190ee6 0x57c10f823d0dea 0x1c844fc41ff9466 0x226c34a8a7b0933))))) (q (q (q (q (w 0x141e2818a42895f 0x17e43b9849d0b5d 0x127637a821f1466 0x226c34a833717a9) (w 0x14c63b18baa866f 0x22945bb834d0e41 0x186644d86e513f2 0x20ac3ae88f31061)) (q (w 0x110c30c83a70e36 0xe9c18647218b62 0x218c3b288270b0e 0x2cfc34a48f390ce) (w 0x264e45582d89303 0x2d32521c39f1149 0x2a5253bc2751226 0x354400828f0412))) (q (q (w 0x11dc3c3803f038a 0x1d4420383db0052 0x61439887930246 0x20041048a7687b7) (w 0x1bd41da4a778ad2 0x15a45f181e904ea 0x4ac1ed8a770f1a 0xa40c2873103d6)) (q (w 0x1a9a0f5c1c5007e 0x1e341a6846901ee 0x30454340f78e1a 0x12ac1f143b58b9e) (w 0x5240be83b50f22 0x1e340f5878901ee 0x4ac1ed856914ee 0x7140c280290e62)))) (q (q (q (w 0x1c43fa4029807e 0x19c446c84ee81ef 0x272c3928bd51702 0xa3c13282111192) (w 0x86c2d8875f0406 0xfc52981151212 0xcdc0148a41038a 0x26320c2c029022a)) (q (w 0x86c0c281eb8292 0x71452081151212 0x101c4b741858052 0xed64fc88a512d6) (w 0xa3c118803f1565 0x24244c7892b045a 0xf6e01481c5022a 0x15d4023840714fd))) (q (q (w 0x11e44d8695076a 0x614014811507b6 0x45401441859482 0x1d241d4882a876b) (w 0x1c2c1a6876887b7 0xf861f0882887c7 0x15d63ec8bc30fad 0x1c2e1da8185095d)) (q (w 0x2d2434a83a907d9 0x1f621f6c75b1136 0xc2a392c7370752 0xed40c2870b07da) (w 0x229450783e2830b 0x1cb430b88748617 0xea43ae43b58616 0x14342e543e38e5e)))))))) (q (q (q (q (q (q (q (w 0x125443a43ed8bc2 0x125643a8a3f0e5a 0x616014811d0309 0x1c2e0a28167119d) (w 0x616014811b0309 0x158a39dc4430e75 0xf0c15589fd12ea 0x8ec57484cb121a)) (q (w 0x1ffc0568b6708ee 0x1dcc54f88bf0b5e 0x87c2fc880114a6 0x272e4008266931b) (w 0x290639580711035 0xbaa023c115008d 0x10b400c417f82fe 0xbae2968a2a8033))) (q (q (w 0x2b3a216c20711c9 0x10e44f448e590a6 0x28ae21b8a8a93d3 0x228a53bc5f716d1) (w 0x53c28c48a381a6 0x29ee0488ada8a33 0x2aaa0b9c14b02e5 0x132c2ae4a7f8a6a)) (q (w 0x176630085d88abb 0x2ab2545c42f1681 0x34c5c24a958bee 0x25564f089549537) (w 0x1bda555c14f15c5 0x18141d746f7812a 0x44e0a88112875f 0x2252218c43116f5)))) (q (q (q (w 0x2c0c130442f885e 0x182e4af860a912b 0x132556c95f16b9 0x10e40b0404d81a6) (w 0xe5621c839482c3 0x69a195c47d0655 0x18141d041a7886e 0x10de0a58b9a8743)) (q (w 0x165221cc14b0c95 0x17f43d54435886a 0x192e0978b348b2b 0x11a026c14d0099) (w 0x6144c689cb023a 0x46c22181c5007e 0x106440d40478052 0x1eae02983848833))) (q (q (w 0x13e412e84830d49 0xab40d644f992ba 0x27b64f68536835b 0x16641e182a5028a) (w 0x16c448681ff0ea6 0x97c1388a331622 0x16ba0ffc5f9043e 0x17e40ff849d152e)) (q (w 0x41412f826304de 0x87c08d823d130e 0x5cc5b88b1683ff 0xc141c28144893b) (w 0x259c5334305937e 0x14dc22189bd060a 0x5ec11f80b30162 0xfb45b5849d148a))))) (q (q (q (q (w 0x47408a862f0bf2 0x61402381ff0236 0x714221803f0052 0xa408a811d066e) (w 0x204c4e18898860b 0x25e4430449d902e 0xd341e8462f90e6 0xd345bb43d18e56)) (q (w 0x151c255885e92f3 0x18bc1e8897905b2 0x1a644b98611111e 0x112c24a86950d36) (w 0x2ab414782db03d2 0x8f411f821104aa 0xfc0ff811b023a 0x6140748967020a))) (q (q (w 0x11c2218029022a 0x1cea16cc305038a 0x47416c823f16e2 0x7fc18281050236) (w 0xfc0148185008e 0xcda16cc1c50886 0x1bd411e823f155a 0x454182810505b2)) (q (w 0x61402381ff023a 0x714221803f0052 0x616006870a808f 0x1c5c53784e90bf1) (w 0x262412f81b3042e 0xb660238275007e 0x6ec0d1871704b9 0xc1613a877314de)))) (q (q (q (w 0x3941828195150d 0xa40e282d9020a 0x2eca16cc0470ad2 0x67c02c88c307de) (w 0xf0c15282ab119e 0x172c2e787010b46 0x1c0c10e817702fa 0x244c4c4825f16d6)) (q (w 0x15a408d811504ea 0x29a429b43d181a6 0x108c153831d0e16 0x6ec0d985f10cde) (w 0x3a407280e1150e 0x17e45f183d1020a 0x7142b482d901a6 0x11c13a803f0886))) (q (q (w 0xb66014811d022a 0x2c9a0dbc1b70e05 0x3442e8449597c6 0x14c449e87de8ba3) (w 0xdfe1bf879f141a 0x19be2f6823114b5 0x7263b581c90ecd 0x20dc41e80bf1071)) (q (w 0x26b405fc1c907f2 0x14044fc87db12b2 0x2004221837f0cde 0x17ba0e4c1c5092a) (w 0x19ba38bc5ab1442 0x15342fc473b838a 0x72436587170e76 0x125425d88010412)))))) (q (q (q (q (q (w 0x47408a803f038a 0x110c014811b05b6 0x153616c8047051e 0x24941078be31511) (w 0x714147854d0a32 0x47416c8047007e 0x140405f454d8052 0x1f6c4d683351732)) (q (w 0xb6c4fc8959114a 0x2fe23a82eb0886 0x1f5a2bac9290ae9 0x15d434a844f0682) (w 0x127c41345758e26 0x1ae405283991052 0x13ac334872902ba 0xfa41ae847505d6))) (q (q (w 0xfc447e8971135a 0x27e43148959114a 0xc4414681c5017e 0x46c16d854d04fe) (w 0xa408a811d0886 0xbae01f804705b2 0x1c24fc4670c99 0x23ec4cc8011001a)) (q (w 0x25641f88971135a 0x1b4440089f90c52 0xc44175837f141a 0x47408a82d9007e) (w 0x110c014811b05b6 0x11c2a6828304fe 0x714492831085d7 0xb641758047007e)))) (q (q (q (w 0xa408d82db023a 0x47418842eb8886 0x110c08d82db0a9b 0x38c2a946cb8052) (w 0x4540a58209017e 0xa417581050236 0xb6402386cb124a 0xa3a05fc1c5007e)) (q (w 0x4541bf827f0392 0x110c08d82db023a 0x71401f89250052 0x11c36584bb05b2) (w 0x23ec00341c9817e 0x8e44fc816907e2 0x169c4504225844a 0x27e41f885ef06de))) (q (q (w 0x38c400822504fe 0x110c08d82db0392 0x249401482eb020a 0x12ec16c81c5007e) (w 0x2fe05f80470d96 0x38e0698b470cc1 0x6160aa8a3d0309 0x2fc01480d30a99)) (q (w 0x20641f041c9808e 0xa3c0f481c90e4a 0x24ac0ab81850506 0x46c4af844309d6) (w 0x11c16c80bf01c6 0x38e0e2803f0052 0x9fc0c2cbe3051d 0x2d8c4de8a428393))))) (q (q (q (q (w 0x4740e480e30dea 0xb64014803f038a 0x2fe02380bf01a6 0x9041ba84f31371) (w 0x97c08280e901c2 0x38e13a821f118a 0x1c6419d82c10081 0xc4c38d87150e46)) (q (w 0x232451789f9114a 0x158c2f2857e8083 0xa345c589b70422 0x17c2112c53904ca) (w 0x89440a848916a2 0xa8c254867702b2 0x202c40987ed0656 0x11f402083410692))) (q (q (w 0xfc41fc84010832 0x1b943388a2f135a 0x27e419a831312de 0x229444d88c912b2) (w 0x2a7c2ba85650ba6 0x38c08e81151002 0x11c05f803f0bf2 0x110c014811b05b6)) (q (w 0x294c18840418d96 0x47422182db0082 0x106014803f0236 0x216453184e50d85) (w 0x26942cb879b0716 0x110c08d804102b3 0x11c05f85f90052 0x6cc0d14041807e)))) (q (q (q (w 0x8962818848817f 0x10242df84b90bb5 0x1a7c121888f1216 0x9a4443862912b2) (w 0x27c440742398b0e 0x16fc37582418c22 0x203a151c84f111a 0x71443e871f1676)) (q (w 0x1c7c15186f51092 0x21442c381c510fa 0xb2c426811d109e 0x484020811b1042) (w 0xa8e09080411096 0x164c2c8824515cd 0x16fc2e285430a8e 0x9a4281847085b3))) (q (q (w 0xbac37a884885d7 0x184444782d9111a 0x7fc3ee8b1b0c52 0x714425887d0546) (w 0x47438f81150ec2 0x1e8c3a0884f0fee 0x2144410811b0596 0x27ca151c0410242)) (q (w 0x238419982ef070a 0x1c4160839b0d02 0x2c43d28821101e 0x1c7c05281050166) (w 0x4845298849023a 0x20cc4f9869c8163 0x14241cb432b901e 0x2a3400587aa8677))))))) (q (q (q (q (q (w 0x3a4088833b06ba 0x203c03882c10656 0x213442484671042 0x47438f8a530162) (w 0x2c60208121108e 0x12cc10881ab0495 0x16fc2ed898f14b6 0x90c30a840b0812)) (q (w 0x17d434f86e50de6 0x1f74134889b110e 0x1d840e288470162 0x46c3a087f7022a) (w 0x214442685870f46 0x213c40080410242 0x484410811b0596 0x2422058c2a30082))) (q (q (w 0x26dc074c2111002 0x263442487dd04d2 0x214415180b114a6 0x48408a8761038a) (w 0x41413040b18082 0x12540dd84e9150e 0x72413a8a6f0ad2 0x284a0d5c5f9023a)) (q (w 0x1c440742418482 0x2124195c8d10547 0x2404120888d0dea 0x21f40d587dd0bea) (w 0x47438f81c51096 0x28020d5c0410242 0x9d45558773157a 0xcd425485628677)))) (q (q (q (w 0x23444f4848d03d2 0x203c1a0c0710582 0x208423384df0a02 0x27342fa8901030e) (w 0x23844ac89ad0c52 0x213452988491426 0xd2440088468693 0x6ac529833b0fba)) (q (w 0x2c408e871f038a 0xcaa0d5c0410242 0x27a2195ca130c6e 0x1c42a3833b916e) (w 0x2974423888d0693 0xcac42486f5101e 0xcae38f81c510fa 0x18dc47e86ab03a1))) (q (q (w 0x1c41608a130c52 0x21244078847030e 0xcac4258a531002 0x6ac2fc80e30fba) (w 0x1c7c41082cb0162 0x104090811d0236 0x38e02087830163 0x176c205840906d9)) (q (w 0x1d4428184b10486 0x1de43c587310f26 0x5d43c684b50ee2 0x11f44bd85c30b7e) (w 0x6ae44d86e50de6 0x25ec3c687b71745 0x6ae3c8878f0356 0x6aa195c3ad0e61))))) (q (w 0x5820d5c7910396 0x84411d877d02ae 0x25c43c4894b0ade 0x25ec52988010c52) (w 0x4bc3bf878f0356 0x58605880e30252 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(11,11677712430),(12,123160269013145),(13,1099011914909565140),(14,12550799533),(15,1094501165839007912),(17,133606435250334),(19,1171591),(20,711639116379045935),(23,138555109933185),(24,3122240455364105195389349438561857214248787978),(26,16040878255),(27,7822338328240803946633),(28,7969898756286629200020),(31,1004373092158128175),(32,70375254507567),(33,63145348290971402350547985950191345693),(34,9335174031211019157681),(35,1134977481351872559),(38,9187564047072457228457),(40,1071953480082833547),(47,16616688715103144019930474951534026758),(49,97318389686353),(65,71939757254709658328088714),(68,71335294344913888814252206),(69,126033542186047456325828627),(76,9335137999660925690014),(77,139104530219189),(85,12147957907),(88,9150584947096978964527),(92,873791246241448070),(93,8892357587952331268290),(95,1053939631262097546),(98,564566551271195428713596698780),(101,85837127803408787347546131),(105,16980582641),(106,12685107358),(107,9187564044322335940742),(108,1121523865061335251),(110,8670969634721742692491),(111,9335169514413695025309),(113,9150593988930849980463),(116,623994625771655573882849689651),(119,7490215850328657715346),(121,1013431976714764369),(122,878304192523108507),(123,264943046905883796468719206417),(137,616566986126356214876518875309),(139,343044839749648588112817456581251049390140),(140,623997044361407791259610415304),(143,4722789871818260496410),(147,4722789854223926706202),(150,4722789853673566847002),(154,1135041812513890484),(155,139104597401773),(156,29922832695026112912244742),(157,873790146729820294),(158,873792345753075846),(159,873796743799586950),(160,124806650757288),(161,14905419600110310195234),(162,106662426919046),(163,873797843311214726),(170,107214464712872),(172,9335174031210951999640),(176,76171477310775362149138479),(180,1035923583082487942),(182,133053592060070),(183,7302553858654636807934968194465862),(184,34714767393885933500583382057903757640672481845282),(185,1135044011537260713),(188,1117015864567865390),(191,128103306305670),(194,1080967276810059920),(196,810743601982406702),(197,15906463915),(200,9150422813659485626426),(202,1139547060938694829),(203,856689267271199337875698573341),(208,837765199746654346),(209,1053937981860438154),(210,1053944578930204810),(211,12765628834750780792858),(212,1139513522142937256),(214,123159598211216),(215,139104932790453),(219,1067478468093370536),(224,16175055023),(227,1071908391649337359),(228,1139542659268198544),(229,86871620132953),(241,1085463728873414798),(245,9298244482926472667292),(250,9335169526511208620205),(255,623995230898819331026979242143),(258,8892357580805304238225),(261,122608164348063),(273,8966117521756133769368),(274,8634085101539662078048),(276,1071984270165958727),(284,1427417853996326543444152058703159640096743449),(288,554635827395510619090870206481),(299,133606166216810),(307,76171514204273961774571694),(315,1139513522210095258),(317,1139536614840287388),(323,103367400792108542938767439),(324,1135044007845830825),(328,9335079443521531822237),(331,1585329197751697487),(332,130857454854339),(336,13023977838920902246448),(337,1008859096243380239),(350,76473561164708137047490754),(355,14020088512500852293692),(356,123155503849561),(357,1117015863091470423),(360,589330187723269991831885406374),(363,34156139337734042256015377),(364,34349391988638091717850636670805590691855718359057),(365,136354475475033),(366,70428415436174596618125454),(367,131955691233424),(373,4928942484120514279424217441493021),(376,136904768463029),(379,1139544312227045589),(381,12175256455500821782538),(382,8265136760399987286172),(383,8080547694432385982598),(385,16710967385),(386,626472622208496602912233209994),(387,119860459298954),(388,9298280532064926507167),(389,594258372277186325196034523224),(390,37783211944483109133058077),(392,8855085744102180634712),(395,133605831172243),(397,1008921229120831632),(401,16443154598),(403,4807475826508591366795195292188810),(405,711652312129151063),(411,76171476923422913241817182),(412,127005338452110),(413,13614161044993393418254),(414,1094496767389868207),(416,32704823770828254429652385815063218008570221420561),(420,21269940102366527826526793113729884177),(424,1134992874514653270),(425,1139543210903052446),(426,35063091988392191936053318),(427,8892344068353730928655),(429,316950433269082905973854011442),(431,36574286156395327020269648),(433,3039575),(434,1085498367919333552),(439,9335169527061703000269),(441,344406135512991925844944292017798350880815),(442,1094498968896159890),(443,133055135768722),(445,623994323835519695693846134798),(446,1080994218402029740),(448,174245177351909006016041879820547788570690),(450,599230082477696399194557923467),(452,122058408583335),(453,1121530462668038296),(456,1135041811104358579),(458,6145810297780349992262391614906382),(464,4169432588352093806640),(465,6457112613807734317202),(466,1080962878159519856),(469,86868331520071),(471,34155991763781452579602449),(473,1094503917638443206),(474,623994321105041276018616942680),(477,9335174031210213785753),(480,9187505488733100589209),(484,4722875442960160981071),(485,50477375817330478824161327),(486,508960090381549647),(487,69290938346567771454956415572857290778),(488,5132066197011713964567574982418586),(489,4929066279031579845472555744329754),(492,1139540460714565787),(493,1080947480969617497),(494,995412080042664082),(497,702645111263797276),(502,76171514204273412152869008),(505,16979984557),(506,4612194984016132948048),(509,12618090910408166268950),(511,12618090910408166268998),(513,232760536037143348928926007322),(514,123314123386407213708361757),(518,2535600817311215543840439949131810),(519,104575551798932480008347677),(527,13355929156955920621615),(530,1135030266232520860),(531,13023964328121953026096),(532,9298172444576438714572),(533,2596457950851484390714305753579580),(534,98967925956720),(535,316947410253454002462005059606),(536,871584749912737490003192111121),(537,4722848418613416312911),(538,34760233285634986286137366),(539,1139547609419432105),(540,1139547610426065065),(546,15680781871742624333872),(547,116009685147786),(552,9298010295745849426079),(564,8855504605810728960144),(565,132507057856700),(566,1058442130840871051),(567,9187573052621572128936),(569,16242229475),(570,16242262243),(571,16174768301),(574,1693423836756484184),(585,13208332681419566997542),(587,940910601039015798629649203260),(588,623994321104969209628485992536),(589,16979976365),(590,931007080798546810400097894478),(591,69518621698681124309262435),(592,74962256325246109491724454),(598,1080992019110232231),(599,76171181775508935715569752),(605,16980517037),(606,3514715),(609,9335174031759700885656),(612,1135026963468787805),(616,1080992019110232232),(617,41875712501565594377366083961204605096),(618,873789597309591690),(620,9298275991627162722397),(622,1139544861915709645),(624,32644945066125572801159182),(629,133053390684326),(631,1134992874514653262),(632,614091105974102072920221810888),(634,9335174020762168631448),(636,589330491430518471178541416616),(643,38690238436166247341867100),(644,1544798451580813394),(645,2535581007851665260734022372622370),(646,1103513862249234576),(647,15772401839),(652,1139547061408850093),(653,86869539561561),(657,76473302896780304889372851),(658,1080994218401956012),(659,1135037413930541228),(660,1135039063399170220),(664,810742502202245148),(672,940910601334199732606021058620),(678,8855153298096591192152),(683,8191340772507713495199),(684,132503232192670),(686,1121528814004224177),(691,127005405601958),(692,16980074672),(699,14942313105852063088706),(710,616566986015765833424005963970),(714,4612194984015461744688),(718,7140032177224197095782119742619739),(720,127558382452825),(724,594265626865301826733179912280),(725,1117027414004367540),(726,1135041810500378803),(727,9298276039463032750258),(737,4722911482202540408888),(740,16711983320),(744,38689205305894383349358621),(747,136905372786904),(748,13577348635934797389872),(752,1135044011537268916),(762,28992077918),(771,14351864145614343323654),(772,15100919854),(773,76171514204273412018700455),(774,14315123789751604543522),(775,2028448957264014187371642338213922),(776,3481969),(777,133605831155925),(778,3547451),(779,4722875442960160981009),(780,343045836833112708384693508018173960241240),(781,3514641),(782,3547409),(783,14499591248083033849922),(784,3449113),(785,3547421),(786,14647165200672710262850),(787,15503605929),(788,28186771550),(789,1139543212648267957),(790,136905574064351),(791,7505115550093248009750285254524978),(792,3383599),(795,3481903),(797,316946806048744545341571121166),(798,3350841),(799,3383611),(800,148570638214975554762364370958),(801,1418697662014439474),(804,58639839069350577686372486),(805,1253472),(806,1035908187906162790),(807,9298244509318174679241),(808,1089951383434608754),(809,1080944184179867760),(810,702641815480746012),(811,136905506881717),(812,15052993570294320398402),(813,38689795660254835544285201),(814,119861331779730),(815,1116972981198831736),(816,1080992568866226350),(817,134706416558269),(818,1053922586415644778),(820,1728659),(823,76473265989759366744883368),(824,3514703),(826,71939720181062681064751242),(828,1139543212648267963),(829,1058449279075721355),(830,119861331779735),(831,37782916796577929243353117),(833,16309305491),(835,1013396787711590534),(836,3416411),(839,9187577552375861838018),(841,125903880405126),(846,284757342233196325944452268046),(847,4612231017210527318076),(849,103366643761299),(850,1026919683100868776),(851,139104060407995),(852,14020088508102268911676),(854,1139543212648366256),(855,8929224051753676865738),(858,13208990271837423026246),(859,1661887643309064234),(860,73148498426724169733521542),(862,3481963),(863,15973753051),(865,15705358563),(867,24764219486),(868,1090000317541212365),(870,14020628999432590827580),(871,138555110088899),(872,1053941280395296874),(873,4722911475605470642232),(874,284758551601733291994249576486),(875,287236849716500806075570077743),(877,9298280542513910939817),(879,73148203431966120884125842),(880,11585037196439035723823),(881,136355885244595),(883,1458311),(884,11745435798),(886,1950085030084952078),(887,15033810990),(888,1544791853705740358),(890,15772475614),(891,1035923583082389651),(893,9298208454129453703324),(894,626472622208523650349258932396),(895,4722929492203003412540),(896,134706416476306),(897,1026919682631098536),(898,136905573966035),(899,2842959),(900,14966735007),(901,1040438177221984394),(903,11585118278274758623261),(912,41875590804629671548355630483353903198),(921,15200693639618629337136),(924,156546505898354161178027518096747805097990),(929,98967590600782),(934,8634076146574324023500),(937,1121530463741853863),(938,309519165923712734181814820878),(940,8892402621749313249456),(941,1134990677303369817),(943,810746350761476216),(953,128655411290286),(970,68916963058810219499421850),(971,1117027414004408500),(972,837749804301860922),(974,80273610948686),(975,98967590600790),(976,981864992377716826),(978,1008886590141939808),(979,139100771729578),(981,599230082477628827057668612235),(982,626471110534659224960098320523),(983,873796744135131270),(984,846824740312332085432238661702),(985,133605831188693),(986,1135006073687965820),(987,4464634545523806421080),(988,15503581334),(989,39549157744366023161490262293113553030),(990,911176461910068565500219473937),(994,8265127720761850642528),(1017,87421308977238),(1018,32340979549720044529565710),(1023,133605831123122),(1024,16175128798),(1026,76473561110659443088392348),(1030,14966014030),(1036,38689574254270711222100006),(1042,1139544862318362829),(1066,136901278662824),(1068,76473745663672971955609752),(1077,139102986346675),(1086,8264925050529462878257),(1087,13429788191944845393964),(1088,75263601827462591728287792),(1089,196819561537603),(1090,196819561537571),(1092,3383655),(1093,31133455732192963578871822),(1094,9150621011627119288416),(1095,3449209),(1096,3088753),(1097,103375480398456633684475911),(1098,66800641758581733673123996),(1099,1876088),(1100,13872496542763753201752),(1101,27717009502),(1102,133603280773274),(1103,14564253830),(1104,73148646162831639393763532),(1105,139104463233197),(1106,576514084926324816),(1107,886438216774206823658074988582),(1108,4722789847626051567654),(1109,8855473062466563088465),(1110,3481959),(1111,8781713157805590659276),(1112,284758853980834210783664201807),(1113,12987016787982040104977),(1114,1139540460714762419),(1115,3023183),(1116,11142189231282564939793),(1117,76171514204273412018749620),(1118,1058448728514674830),(1119,16308986006),(1120,11745304711),(1122,133603280773290),(1123,8855419025868775497821),(1124,28723642462),(1125,139104933011688),(1126,130857723322563),(1127,106663769268362),(1128,11142315338119512449038),(1129,91282754655816285049151535),(1130,417831),(1131,15975150616248928559146),(1132,100949106403997718168330257),(1133,9298240007917838819515),(1134,8412589094907258699944),(1135,3514721),(1136,3481935),(1137,38689426680333516856221710),(1138,1035926882221416550),(1139,1117027411990913211),(1140,3383643),(1141,1010195646379969729036085166146),(1142,3416379),(1143,1134987379708313724),(1144,9335079445721964413122),(1145,5111766452618225627871569941086268),(1146,1294431),(1147,38689205310399632647012378),(1148,122060556427459),(1149,16980418780),(1150,3449175),(1151,3383639),(1152,3547439),(1153,2810191),(1154,8781442908839042203787),(1155,9335079443522806939842),(1156,76170812975762943304261788),(1157,3416445),(1158,1121529912374952103),(1159,1040456870933176495),(1160,1135006074023149614),(1161,16980418748),(1162,8228094636420488282251),(1163,139104933011672),(1164,12550815917),(1165,133606032556210),(1166,103366643826827),(1167,8781708627814328426662),(1168,8191196638075298168971),(1169,16174776495),(1170,626472622208528154500923867310),(1171,579413066993516285054074077322),(1172,3383631),(1173,8929260061856380600488),(1174,138549069357177),(1175,9298280537558256320614),(1176,1135004421198839854),(1177,999919524135018579),(1178,136354475524225),(1179,136354475286641),(1180,1139531665762648237),(1181,1089990967195000915),(1183,127558852591791),(1184,12685058214),(1185,13208386729564038815782),(1186,130857387450534),(1187,13208413754460270542886),(1188,783706608773414958),(1189,1089999763288154211),(1190,8634085096041432768608),(1191,1117019166458519654),(1192,16309330130),(1193,8892402627796627202221),(1194,74962293218737005958398120),(1195,130853629141134),(1196,27918336094),(1197,136355549806721),(1198,12550840490),(1199,2040037),(1200,133056142196905),(1201,1085498366644265136),(1202,16980025520),(1203,1135030266030686301),(1204,1071985917487980717),(1205,1134986279256858705),(1206,125356406571176),(1208,3449203),(1209,3383667),(1210,1135037413930401964),(1211,139104597409979),(1212,511826555561595491127575596423879850655825),(1213,1135043456143368307),(1214,3416435),(1215,134156726722611),(1216,106691504047167206748184593),(1217,1071952929991278727),(1218,114852675792886373922201660),(1219,16308756627),(1220,139100771664026),(1221,61149599567608196705190767746540240912),(1222,623995230935712819174398345375),(1223,1135039609732145308),(1224,9150639005139001606187),(1225,61149356153906950567452909233089814576),(1226,103368987266148674759753807),(1227,11946827945),(1229,8781695141208057913538),(1230,111225898279992692725645329),(1231,7464283299565219754229119975079984),(1232,15906341037),(1233,783713756471443502),(1235,1634839654044090394),(1236,1071960626908471438),(1237,32644945066126123295170586),(1238,3416427),(1239,139104597278907),(1240,1302623),(1241,1121527714358689959),(1242,35063092006408789468790858),(1243,38689574254271261716135983),(1245,76171182144862937689718954),(1246,131951059804241),(1247,122060489121946),(1248,13208337187767973437478),(1250,12148007059),(1251,136904701575337),(1252,1228851),(1253,76171514204273961237700782),(1254,3449191),(1255,8412728729038447247554),(1256,711647911263723535),(1257,9187505493132019597506),(1258,113643749955257344492765209),(1259,1089973376486072489),(1260,136903694622889),(1261,1058442130840731787),(1262,133603213525146),(1263,102815948423322),(1264,132507124932784),(1265,1540145),(1266,86871082655759),(1267,71938244396500787288752267),(1268,12322888959833724805134),(1269,1135033558256771143),(1270,601711403460451289314933031051),(1271,1139544861244612796),(1272,111225898279992691517685777),(1273,1008926170479853643),(1274,133605831098555),(1275,73148645725928042867335277),(1276,576514084926357592),(1277,132506923573467),(1278,16711819465),(1279,136905372664009),(1280,1008905284121591904),(1281,15973753041),(1282,1121530463741403303),(1283,1085498367919587497),(1284,977367990692626566),(1285,9187564047074940551344),(1286,1089970077414260850),(1287,4722929486155689426973),(1288,132506923573457),(1289,28455207006),(1290,136905506881749),(1291,1026919682966675591),(1292,1139539910891774106),(1293,134156727894203),(1294,68915929865480813361356946),(1295,1121530463741403286),(1297,15100788752),(1298,136905506963637),(1299,129205167038618),(1300,10603986960),(1301,12322906976431257542726),(1302,14564253847),(1303,3514711),(1304,86869002559567),(1305,16308986022),(1306,136905506832565),(1307,71939498793112749145948328),(1308,1035925232752582790),(1309,711652314142883983),(1310,1026915284316053651),(1311,9298276032309361516649),(1312,1116971880478531599),(1314,623997044361407791257663946920),(1315,9187564043226314383554),(1316,846779545692659851),(1317,98967590600862),(1318,139104932921525),(1319,1139539913106481325),(1320,63143441566239147381290725659529494588),(1321,16175161566),(1322,15200693646216236204092),(1323,16174776489),(1324,8781695141208057774274),(1325,126455783997608),(1326,1008885488952279121),(1327,9298280542513911357620),(1328,1121530463808970968),(1329,1139547611231781084),(1330,71939794188743396533059756),(1331,576514084926357584),(1332,1090000867967975594),(1333,711652314142826630),(1334,11678244910),(1335,9335169527061367193780),(1336,76171219038350535755694252),(1337,4722888963654916227154),(1338,136905372426419),(1339,122607359090823),(1340,136905372663977),(1341,103366643605651),(1342,8264857502583775559738),(1343,127006613569711),(1344,596759038582136557562832109744),(1345,15503966383),(1346,8929296117045168758982),(1347,139100771680406),(1349,12987070839973862924305),(1351,7626810005901326202649757012918300),(1352,986391685037899935),(1353,1089998668676251814),(1354,1004409381344108710),(1356,1135026963334570077),(1357,136905439977641),(1358,9298248963432396005392),(1359,16175194339),(1360,1139547611231781052),(1361,9335151511563211866284),(1362,878300895263449260),(1363,1053929182612824173),(1364,544988887534731344),(1365,9335169527061702738093),(1366,76171514204273412018692263),(1367,136905574195431),(1368,76473265980763713637466300),(1370,1121528813870096557),(1371,873794545648812170),(1372,711654509138894875),(1373,596756016009306079611686912194),(1375,1139544862318485692),(1376,87420838871056),(1377,139104395632815),(1378,12148064403),(1379,136904768397462),(1381,114852565094406981989916701),(1382,8781677098768713244814),(1384,1116991675178483832),(1385,1135040155125456982),(1386,13355924648408021327914),(1387,1013430877135913114),(1388,71939498833651193173369000),(1390,9335137998014946959547),(1391,1035926881885814886),(1392,232756908816962640674497576974),(1394,8855450562615200546984),(1396,1094501165839032494),(1397,1135043461781430389),(1398,76171477310752275358351477),(1399,1026923531391565992),(1400,8412526040113757872262),(1401,12550791341),(1402,1135041812513841332),(1403,309521584070553929409848901682),(1404,9298249016208954138736),(1405,103365838463143),(1406,102816485335207),(1407,1135043461780848757),(1408,12617900201),(1411,15906332845),(1412,68915929897006010752950418),(1413,1026923531391606929),(1414,842270998262898835),(1415,12550750355),(1416,16308985991),(1417,1026923530921771158),(1418,1026923530921762951),(1420,9335174029561080225960),(1421,233104854622302),(1422,139103858811049),(1423,594283158688024219005331275946),(1424,75263934283211826116313222),(1425,123160268824672),(1426,8781501455634198216843),(1427,626472622208523650349258932401),(1428,106393736979085251406864478),(1429,1080950781651591215),(1430,123160269045856),(1431,15503605935),(1432,102816351125675),(1433,1040456870798917782),(1435,1103505068974841952),(1436,1076485117055426698),(1437,37783101309054662545375249),(1438,8781708649257690808459),(1441,9298212957725321977899),(1442,136905574064281),(1443,133056410632361),(1445,132503299317935),(1447,1139547611231649980),(1449,111225898334040836727963696),(1450,76473561128674390548431036),(1451,1085497268340654256),(1452,1139543212648169648),(1453,1071985917487882413),(1455,100948774286038799349047313),(1456,38689869460746878073782314),(1458,91282828442804668072321038),(1459,9187564042673940971688),(1461,12550774938),(1462,6604510890821396422682),(1463,37222177135793844764249433385017729084),(1465,73148129640482377456369810),(1466,1026923531391533210),(1468,343045836833112708385837363800924930949208),(1470,1121529362955043005),(1471,1080987064529297504),(1473,1049461873043996824),(1475,8633923006042299809964),(1476,71335294353921087464898728),(1478,9335174031210079535255),(1479,981871590655615111),(1480,76472970648190606449524875),(1481,986391133134307406),(1482,9335174031211019157671),(1483,38690090848697360352739384),(1486,126456455119022),(1488,9298280528218313679027),(1490,9335169527061367193779),(1494,75264229480686291741327529),(1495,136905507012789),(1498,1026919682966642856),(1499,100953792151715866491879438),(1503,1053910490579599466),(1504,73450656274819708553101480),(1508,1139547057851531384),(1509,1139544862251368629),(1511,130875075122086897862885390),(1512,138554572284001),(1513,8855491099955487432747),(1515,4543616315732389673539115950669871),(1516,38689574254271261716119599),(1518,7464521001582445145525462170468369),(1519,138549069357153),(1521,1080963428250927248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314553 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df20d5c0410f05 0x1c343c68b2b1676 0xdfe1d5878886db 0xdfa1b6c36d1002) (w 0xdb61b6878b0046 0x61c13489c90495 0x1e4c3c588bf0eee 0x2cac25582d88757)) (q (w 0x8c52987890f1a 0xdb41cd80a50756 0x28bc30a86c50dca 0x1dc446485f51136) (w 0xeb438687930ef2 0x1dfc3a887910e62 0xeae1d6874e86db 0x4a40b080b106d9))) (q (q (w 0x38e071812f0262 0x138a0b0c3050ad1 0x1ddc0c3812d0ad6 0x31c177805702c2) (w 0xd7420883e907ca 0x7141fd83990f02 0x232451780410f06 0x1e3c3c58a130d7a)) (q (w 0x16144f7878080af 0x8442b9856f06ce 0x9d426f81830f4e 0x1df45188544825b) (w 0x1e244008b2b0f1a 0x29bc280812d1296 0x4c40e282750ee6 0x1df2096c78b0f1e)))) (q (q (q (w 0x5863868b2b0682 0xffc53982bf11d5 0x433382fb06ce 0x5840e6807100de) (w 0x2d8420f8501061e 0x1e143bc87711296 0x1dfc39883ad0e1a 0x24044648a2f0ce2)) (q (w 0x284c35e88ad0bea 0x1be3c581870f1e 0x1e2415fc80111a5 0x4c4096877700de) (w 0x17d4480889b0d8a 0x18a44b88a130d7a 0x15c05480a70f16 0x1cc40718791075a))) (q (q (w 0x1dfc0208783025e 0x14042ec40578162 0x724595878d14de 0x1b1c13a8791038a) (w 0x4c437a878914a6 0x1df2037c0410f06 0x1e24255812d93e2 0x226c52586c5168e)) (q (w 0x24940e48b2b0f1a 0x71402b851900de 0x1e0c098870d01c6 0x15e05887910082) (w 0x97c02a89190345 0x71413a821f118a 0x17ac208801a80df 0x1edc280858505ee))))) (q (q (q (q (w 0xdcc595878d0bb2 0x1b141d686c30f12 0x1cc402b806f1136 0x1043c18131025e) (w 0x2c4071877f0f22 0x1bc2fa8901057e 0x1043c181310f16 0x1be07180b100ae)) (q (w 0x28c4071c33b13e1 0x1e343be89e50956 0x8c52987891656 0x4c4386805700de) (w 0x1043bf87830f22 0xb7c23140238162 0x10444f787970b56 0x212437a884680af))) (q (q (w 0x12a4363854280df 0x212c1f6850310fa 0x21240e288511396 0x200442540b18082) (w 0x235c108887d1212 0x9a40c385f5136e 0x4743b080b10fba 0x7144288023022a)) (q (w 0x1043c180411092 0x21f425483488163 0xfb44078a5d108e 0x71452986f51096) (w 0x1e0a15fc0410e3e 0x2c415f82f7823a 0x2c602088210046 0x384072870b0a6d)))) (q (q (q (w 0x34c2fc87f907a2 0x1f741e584ea857f 0x7244248783057e 0x2c4069884b10fa) (w 0xafe02081c50046 0xe7c3128361072d 0x12a443f85cf0d82 0x151416a81b10632)) (q (w 0x1b14040807f13e2 0x19b4494861d11fa 0x1c416089e90ce6 0x135c037880f14ba) (w 0x71438f887d057e 0x213441088430fee 0x2c4069884b0ba6 0x10417b80410046))) (q (q (w 0x88c4c681fe80df 0x8f448c890d0182 0x212a058c21f1466 0x71417589b701d2) (w 0x1f74428876104d2 0xa8c1bd40e98082 0x6c638f8a530dea 0x21243c1811501d1)) (q (w 0x8c03780b10362 0x10417b8041038a 0xeec0ac85f88163 0x8c4af806f0162) (w 0x1c34595812c80df 0x3a61f880f28163 0x284c30880b10f19 0x71413383ed0952)))))) (q (q (q (q (q (w 0x1bc09080230262 0x235c28081608163 0x1e2c4a58187083e 0x1a3c28688ba81e7) (w 0x1e0407986c914a6 0x185437982690086 0x238445686bd097a 0x1ddc3c487510c6e)) (q (w 0x226c3bd87930f1e 0x2c450988c90bea 0x4c4094895f038a 0x2c603781210046) (w 0x2cac3c684a916a5 0x20043c981c507da 0x1bd450986110f16 0x1bc09080230262))) (q (q (w 0x1bc090877f0162 0x279451888e28163 0x484098878d0efa 0x34c090877f0f12) (w 0x3ce058806f0046 0x238437684db065d 0x284c2fa86c50a8a 0x1e2c3be889b1462)) (q (w 0x15a40f489e50f1a 0x34c03781210262 0x2c401180f30dea 0x1e2c40c8776825b) (w 0x4b427581571656 0x72409080f30dea 0x1bc098802301a6 0x296a058c1c50162)))) (q (q (q (w 0x28941088b2b03d6 0x61c134824b11ae 0x1e4c3a8878b0eee 0x71436185f50c2a) (w 0x28c447089e881e7 0x1e243c6877d1636 0x294c4f2877f0f26 0x88c098812901e6)) (q (w 0x1bc09781210162 0x2caa079c1c50046 0x61c13488d71002 0x1e4c3a8878b0eee) (w 0x4a407986f50bea 0x48405882230262 0x3ce0e2806f025e 0x1e2c3bb8b2b17b1))) (q (q (w 0x56614e857c825b 0x4b428b84e513a6 0x11742f58b4f04ca 0x34c2fc89170b2e) (w 0x714058822301e6 0x8c097813112be 0x29a2011c06f0242 0x3443b7406f860e)) (q (w 0x3ce30885d88163 0x4b613e828115a1 0xa240aa875f11b9 0x6e44af85b104de) (w 0x52c0be85e082c3 0x7ae28185d88363 0x1d520ffc34313d1 0xd0c07142678686))))) (q (q (q (q (w 0xb2444686d281c7 0x20a41d687468513 0xafe0fb80168547 0x15044f488f310c9) (w 0x1a5c494890b092e 0xb564de844d0d2a 0x21444108b6f1065 0x1eac4b382d5109e)) (q (w 0x42405a812b00f2 0x9540ef806d004e 0x8fc10e827304a6 0x1bbc0ad84eb0476) (w 0xafc14782650296 0x28ec0ef42d58046 0x8ec11f82530122 0x484145801702b6))) (q (q (w 0x52c16a812f0252 0x8c15f828f0292 0xb5630486ee857f 0xafc175c5f90a6a) (w 0x224444c42bf8046 0x18443de42fb8bb2 0xeb425588990dd6 0x4bc37a87350f92)) (q (w 0x1f443df87110b0e 0x81c3e787cd0dde 0x8c0f481f71222 0x1e2182c2bf0296) (w 0xa2c0138125022a 0x7940f080510336 0x52c377815b0a66 0x247a187c28f0292)))) (q (q (q (w 0x1dd418cc15b0a66 0xc3c09481210516 0xafc0a4814b0046 0x8ea15fc305051e) (w 0xc3e12e830583a6 0x1cac218834d084d 0x20bc43d887310da 0xe8c11e433b909e)) (q (w 0xc1618286a30476 0xd06281858705f5 0x21344258849108e 0x2de4182434990a2) (w 0x7a4390834886c3 0x1b944bc878c86db 0xdb408a889b114a 0x7ec0f482db0692))) (q (q (w 0x211c36281ea8693 0x226c428884b1092 0x7a41a481230e42 0x8c377828f03f6) (w 0xb5c09182ca8693 0x1cac19d850309b2 0x20bc43d887310da 0x7a40fd8349109e)) (q (w 0xb2e01186ef051e 0xb5e0b285350941 0x1bbc15f84750596 0x66c27c42cb8046) (w 0xe9c3ee433b8a66 0x48c16443498fb2 0xcde4de8337114a 0x8c377850f0595))))))) (q (q (q (q (q (q (w 0x1bac0f480f28597 0x140c1d68899051e 0x1efc3e487350b0e 0x1f343e887cb0fa6) (w 0x1adc2ec40f38f9e 0x1d3c1b6c4670a06 0x209a1b9c7450e96 0xeb4418882d06da)) (q (w 0xeb43a4436d86e6 0x7ac47243739056 0xdb40c1895d1222 0xd84151837303d2) (w 0x226c362802303e6 0x209c1d6874483d7 0xafc0f5828e86c3 0xb2c097812101e6))) (q (q (w 0x2bbc18241eb8046 0x7ac42d828f15e6 0x4bc15f802301e6 0xd02079c2cb0242) (w 0x1f9c3f287e1075a 0x1f8c39b87d90fd6 0x1764281879283d7 0x219c1348a50860b)) (q (w 0xc144fb886e8683 0x2a3c1a085d90f6e 0x140c1d58830860b 0xc1415183610bb2) (w 0x1b1437286f30f1a 0x1e444f181eb1136 0x484097812901e6 0x27c424e40f38596)))) (q (q (q (w 0x226c54e86c50dca 0x1e343c484ab0f6e 0x1d2c565874e83d7 0x9a42a042cb8e5e) (w 0xb2c1d688310eba 0x151c19a846307e2 0x12ac44d86c50de6 0x7ac1b08373073e)) (q (w 0x143c00b41eb8eee 0x5a079c0f30046 0x3cc37a847505ae 0x2802079c2bf0046) (w 0xb2e13782710e42 0x1d043b082390fb9 0x1e8c428884d1096 0xb2c39083058fee))) (q (q (w 0x186442742cb85b6 0x46c08e82db0596 0x45c42642cb822a 0x212a08bc7b712f6) (w 0x294416d81170932 0x170208bc89b0de6 0x140c20487b702e2 0x2124446869f0b0e)) (q (w 0x2144426884b0ec2 0x1c8442187f70f46 0x1bcc52881170256 0x45e44d86c50dca) (w 0xb6c0b8c5a91401 0x45c091827d0502 0x1bfa08bc2cb04ca 0x4b443d884f09b2))))) (q (q (q (q (w 0x21ec439886d0a06 0x26ea08bc265022e 0xb2e29982710336 0xc1616d83370609) (w 0x1e8c42682390e81 0x2a3c3c98a0f0fee 0x1ddc3c6889b0dca 0xc1616d8305023a)) (q (w 0x4ac08d83370f05 0xcdc5004305860a 0x49413e8281066f 0xa5c40d4305860a) (w 0x226c34a887309b2 0xb2c182884f025a 0x1bbc5418473022e 0x45e07982bf0046))) (q (q (w 0x20c2096caff0f6d 0xa8c1958ad3130a 0x1e3444d86f3025a 0x99444d86f314a2) (w 0xb2c0c442978f22 0x1d12165c26f04e2 0x1ff443388630472 0x1b94547812d0f52)) (q (w 0xedc285412d9136 0x17040f882430762 0x20c438d873d0bb6 0xcac442888315a6) (w 0x273409683610956 0x226c31486e50de6 0x1e440f5878d0eee 0x99423982970596)))) (q (q (q (w 0x7ae0b28566825b 0x484098812d002e 0xa3408b8129025e 0x3ce01182bf01e6) (w 0x5a08bc4d312a9 0x3cc096c0230382 0xeb4134872e81e7 0x9a43ec41918322)) (q (w 0x88a0c8c1910eba 0x7c6377812f0242 0xd42d78afd1465 0xd62fc821f03e2) (w 0x7dc488830b1401 0x7c600b81f303f6 0x7ec0f981f7066d 0x8c0798017067a))) (q (q (w 0x21cc30b872a8447 0x7ec16d8223109e 0x292a111c023002e 0x7dc1118121067a) (w 0x8c079801703e6 0x1e7c1d381f08447 0x5c0f981f71402 0x8c0798017067a)) (q (w 0x1e44111812f0246 0x1d920f8c2230236 0x229450788ab024a 0x12ac1448a3f0447) (w 0x1caa11cc2db0da6 0x27e445984d9024a 0xfd407486a88487 0xa3a074c39f0322)))))) (q (q (q (q (q (w 0x283c3c1419183e2 0x7c4257876083e3 0xa5e1c0885083e3 0xc4c15fc34b0aed) (w 0xfd40f7c1ef0286 0x212416c82450d52 0x4741da871f0e82 0x11f437986c503e2)) (q (w 0x1c320f8c89b0dca 0x1e0c44d86951166 0x16440f88125022a 0x220c442822b052e) (w 0x99425582390f6e 0x1b9423e8629139a 0x1e320f8c2db1136 0x283c11cc769022a))) (q (q (w 0x211a14bc8751096 0x213a111c8670446 0xa5c11181f10486 0x226c34a856505b6) (w 0xfd40f782d883e3 0x11f43c5870d0d52 0x1bcc37286c5048a 0x220c2c887311136)) (q (w 0x18a44e684ab110a 0x7be5cb87b70456 0x12ac0f780e90545 0x1e243c687930f22) (w 0x7c409481210262 0x5c287889b0de6 0x9940798023006a 0xed43c140358322)))) (q (q (q (w 0x4bc08d8b2881d3 0x20c2079c89b0d2a 0x3a40798851074e 0x4bc091811b0256) (w 0x212c1d383b481d3 0x48c09580e91056 0x136435440e9825e 0x213c43d887310da)) (q (w 0x4bc44d86f301d2 0x64413280350246 0x2a0c01180170a1e 0xd60968023002e) (w 0x3a62c3846706b5 0x3ce3c688a70f11 0xafa0c8c1310e59 0x103a0a1c143068a))) (q (q (w 0x18fc474824d12fe 0x7c6090878c83df 0xa3a111c14b13ad 0x99a121c28103e6) (w 0x2f5c424426783da 0x294c42442978fba 0x8e0118016857f 0x9d459381d712b9)) (q (w 0xcec0fb83188597 0x15a216cc2750a32 0x11cc16c85f90596 0x8ea165c0350046) (w 0x17e410f88c503ba 0x9d401189230596 0x22344a142cb806a 0x212c42688471092))))) (q (q (q (q (w 0xc164cb8a5a85b3 0xa3c44681e90481 0x2804425871f04fe 0x47408d82db0622) (w 0x88c01a849b0242 0x92a120c0230596 0x77c30a82650306 0x1d42fa828f0422)) (q (w 0x2adc0fb815b0476 0x15343ee87f91402 0xb2c090811b05b6 0x1b0c04d89870936) (w 0xd412080230a1e 0xb4616881e08483 0x16240a1c5050285 0x1edc2ec82450a8e))) (q (q (w 0x1d04144871f111a 0x210c3fb87a31092 0xc444268847109e 0xa2616d8a130c22) (w 0x7a414483111095 0x89c0998285051e 0x126c11182db02e2 0xb2c0118241006a)) (q (w 0x9fc0fd828e8513 0x88c16d81710512 0xb2c01180350936 0xd1c31e840482e3) (w 0x220c247816b048e 0x2e5c452844b0b16 0x119c23e88990956 0xe945688adf1402)))) (q (q (q (w 0x237c2988a0d0da2 0x18a44e6888f1192 0xa261a5860e848f 0x151c2c4816b0285) (w 0x22343db8b970bb2 0x213c4238a130c22 0x212c3d187f71086 0x213442482d90e3e)) (q (w 0x9fc14781e90622 0x18a44e68247044e 0x8c01a849b0446 0xe9c50041438596) (w 0x209a0b5c79f15a2 0xe9c41583a7133e 0xa3c0f487830f22 0x48c0a1816b04fe))) (q (q (w 0x9040b880b70256 0x126c1118a130c22 0x2de1658023006a 0x50e517893b0731) (w 0x29411f815701e5 0x141414440f38286 0x20b4414871b0b12 0x2214441824501e6)) (q (w 0x8ac3c4878d0956 0x65c39f40f3862a 0x1cf439787370e96 0x14042f983f101e6) (w 0xa342ec854713de 0x12ac09884bd03d2 0x4bc094878d0f12 0x9fc52540f38b0a)))))))) (q (q (q (q (q (q (q (w 0x22640798b968287 0x11ec31489cd111e 0x50c14781e90bb2 0x18443c6849b0446) (w 0x72c46487891426 0xd405b812f0f22 0x143c16582410046 0xe9c42540b78046)) (q (w 0x1ec2079c8731056 0x1df43db82c10b0a 0x1b0c0a1c7910f12 0x20820b8c8c9145e) (w 0x208c41788270702 0x15942e981710fe2 0xd243f441718f1a 0x1dfc5188bb6832f))) (q (q (w 0x92c0c181df00da 0x17d43be86710c2a 0x84413281971192 0x7dc0ad823b051e) (w 0x5c4079849b02d6 0x50a079c6c30136 0x1e343bf88c9145e 0x90405b850f0d86)) (q (w 0xcac3c841438046 0x3cc09781430efe 0xb2c01a80b70a1e 0xd609682410046) (w 0x8e01a8a830045 0x2d4009808f0c91 0x3ce577830e816f 0x262a096c21d1611)))) (q (q (q (w 0x217a0a1c4ab133a 0x50e0a188671326 0x5c613082791721 0x5c60b881931721) (w 0x98412f821d0279 0x6760ce8b3c827b 0x66e0cd821d04c5 0x78a0e5c3930205)) (q (w 0x56c0f041e380e6 0x7e629781f90457 0x4f402c800b0709 0x1ae202cc9bf1522) (w 0x25c2c1413d8cd2 0xdac39c4097812a 0xaac28b82bc8483 0x2b34482800c848f))) (q (q (w 0xaf618083e48513 0xb2e24084830ab5 0x1d3216cc9b111e9 0x80c38142bd857a) (w 0xc2e55c87808603 0x1d32133c07104cd 0x194a188c2b106e2 0x22ba070c0e101ca)) (q (w 0x17ec43a43138a22 0x69c42043198c02 0x2102195c86f103a 0x17ec01140b18162) (w 0x17ec2fe8872866f 0xcf638381a68677 0x1e043be84330f15 0xd1601780228683))))) (q (q (q (q (w 0xb6417a8ab90805 0x3441348402868f 0x8a1a4c2f505b2 0x2db41e9402385b2) (w 0x61c1a4434b85b2 0xd1e0c383468693 0xd121adc59b14c1 0x2d7c396434585b2)) (q (w 0xdae16c881d12d6 0x13c21b6c3210eb1 0xd2a190c321064a 0x7821a5c26901a2) (w 0x2a9c3c64373943a 0xb64020880e86f7 0x6ae16c81aa8703 0x206a18cc31910f5))) (q (q (w 0x212a19bc2d9066e 0xaac17e4225844a 0x1df419f878c85fb 0xe4e0c38250870b) (w 0xe8e40786031035 0xeae3c886010f19 0x61c4c886031091 0x5e16c8249002e)) (q (w 0xc21d8c2030ac5 0xec2018c5bb0b72 0x3440f743b18a3e 0xcec18c41ef85b2) (w 0x173c2658b668633 0x203c2ff881c8677 0x2f445bf8850876b 0x47e16c811e876f)))) (q (q (q (w 0x13c2180c2090601 0xeee48985111562 0x23121e5c1f70d49 0xe5a02ac89d00aa) (w 0xb64227439785b2 0xf4e16c844a87a3 0x11321eac2d907a9 0xb6422443e185b2)) (q (w 0xe6e16c839a87db 0xe621cec2d90739 0xb641eb439985b2 0xcbe16c832e87af) (w 0xcb2198c2d90661 0xb64199432d85b2 0xfe616c89f88667 0x170a200c2d91135))) (q (q (w 0xb642fa440585b2 0x102e16c86288813 0x232220cc2d912b1 0xb64509442785b2) (w 0x10e16c80428863 0xc32219c2d90cfd 0xb64452430d85b2 0x103e16c840e8893)) (q (w 0x29ca1fac2d907e9 0xb641af444b85b2 0x113616c8a6686bf 0x2b82227c2d90f6d) (w 0xb641d7447185b2 0x49e16c8126875f 0x2cea201c2d90805 0xb64554447b85b2)))))) (q (q (q (q (q (w 0x122616c8b1a88fb 0x165224ac2d9136d 0xb641e7449785b2 0x126616c88a8879f) (w 0x16720e3c2d9038d 0xb6401f449d85b2 0x10616c8040807f 0xa2023c2d9008d)) (q (w 0xb64283402985b2 0x12be16c865a8943 0x10aa258c2d90da5 0xb6401a442b85b2) (w 0xb6616c83c8806b 0x260a1e4c6e91625 0x2c9448a44b3804a 0x34c43c44b98bee))) (q (q (w 0x12f630285ff10e2 0x2d9a269c1210f1d 0xa7c0ac44d99536 0x165c28e82b702b3) (w 0x1b0a26dc8fb14c6 0xe6a26fc513155e 0x86c35244f1945e 0x157c2ad84cb0406)) (q (w 0x2ec4e98a9f09be 0x5644a885810afa 0x13ce378839689bf 0x1634289855d0abd) (w 0x274c05d8a9f0d86 0x5642bd8aaf08fe 0x1afc00d44f989be 0xccc3be450589f2)))) (q (q (q (w 0xdfc1cb868111c2 0x6f419482ef0efe 0x484352828f13ca 0x132c2a485510262) (w 0x257c2e580bb13a6 0x141429786090436 0xd7427c857f148e 0xca61cf815909be)) (q (w 0x502265c21b0ebd 0x29c42cd899b0412 0xca42e383bd09b6 0x2ec4e989530a5a) (w 0x171c242852d0532 0x4843bd44df8652 0x22fc34180b489f3 0xa3c290828b1622))) (q (q (w 0x166c36185590ac6 0x2ec4e981290242 0x136c1df84df09f2 0xca42e38485077a) (w 0xc042308560877f 0x163414f829b09fe 0x166c2e383bf0a56 0x1a92180c329090a)) (q (w 0x22bc2c1859b0a2a 0xa7c14e82a702b2 0x195c5c443298a56 0xadc289855f0406) (w 0x118c21d832913fe 0x29e42e4852b1422 0x44e10181128653 0xefe00d859b1781))))) (q (q (q (q (w 0xefc361835b0281 0x2ec55d843b0226 0x157c0df828e8227 0x166c0aa8a030406) (w 0x17240898a7902b2 0x44e180832914f2 0x44c2fb84f91575 0x2852089c3010b92)) (q (w 0xcf2089c1130772 0x1d445158ab907fa 0x1df41bf87810eee 0xb520aac7930f16) (w 0x1b41ab815703ca 0x238445689e90922 0x134a180c2c1066a 0x34420141138226))) (q (q (w 0x23c44e989fe8653 0x1074208801b08fe 0xcf62cb81590836 0x195c53c85c912d9) (w 0xdb4214435789a6 0x17342cc83570406 0x1afc2698113067a 0x2d9c09080f4867b)) (q (w 0x172420989cf137e 0xd1c3bb40f594f2 0x11dc3be87810f16 0x4a4090828f04ca) (w 0xb5407a83bf0406 0x2a7c296852f0f66 0x27fc19e85f70a56 0x44c1f885c914f2)))) (q (q (q (w 0x3d6089845d09a6 0x273a089c4810bc1 0x11742e489ff09f2 0x153c06c874c867b) (w 0x172455d84630562 0x36621d88f90a56 0x172c09a82311739 0xd1e0698563051a)) (q (w 0x2d9c52d822d1255 0xd1c2a8828f06af 0x1abc450831f069e 0x2a6c19e80d90772) (w 0x1594295852d0a5e 0x36635f843b01ea 0x26b412585d5083d 0x61c468863311da))) (q (q (w 0x2df4231433d88ce 0x1e241628000868f 0xe7c16785d70cb2 0x8f40528399073a) (w 0x174030809f0422 0x3f406580fb049a 0x1a2c311861511fa 0xff4134840f0d22)) (q (w 0x1dc43bb83671572 0x1e4c3bc87310f0a 0x34c3c0870d0ea2 0x4c409781290242) (w 0x1dfa04fc0d901ea 0x29ea04fc09f0242 0x2c5405a801104de 0x257c577823d0476))))))) (q (q (q (q (q (q (w 0x27c008c4771536 0x4bc09080f50aca 0x32e2fe878c813f 0x36617a818708e1) (w 0x7a40f68a7f05a9 0x3ee19185cc81eb 0x128a07ec27502c1 0x58626389c7113e)) (q (w 0x2aba0f6c475094d 0xc535424d8646 0xb3e2968a0a858b 0x279a191c90b0831) (w 0x1004399434f8016 0x8bc06180a086b7 0x97c0258103071e 0xee606d800b04c2))) (q (q (w 0x21da01dc2e90075 0x29a2174c603097a 0x87458643bf912a 0x103e25980b48807) (w 0xcba209c707065d 0x240c1434429916e 0x57c0b0428793d2 0x11862c389d482c3)) (q (w 0x211a08fc367023d 0x17dc15c82c1094a 0x1206458884688e3 0xe62251c3350659) (w 0xd8c1ce44a591fa 0x12ce18e830686c7 0x3600680070f75 0xa6625f852d0531)))) (q (q (q (w 0xe5a26dc4111141 0x14443a644df8a12 0x1acc0b744f98a3a 0xbcc36c861f115a) (w 0x11e42dc82d30526 0xd5426f89b50ada 0xcca0b7c4670582 0x3940b8429385de)) (q (w 0xd560ad8a9485a7 0xffa27fc4010d89 0x16dc2de844b0452 0x28bc30885470952) (w 0x17dc1b384270862 0xd2e1fe834a8453 0x173a1ffc43d0ef9 0x2b340f2444b88b2))) (q (q (w 0x7dc1aa45058bee 0x141e334865c86ab 0x274a284c2791271 0x114e2e6845309ba) (w 0x9e44d084550be1 0x2c04079828e89bb 0x54c13780f395e6 0x144e00c83c28a17)) (q (w 0x140c2fe840114a9 0x14661a683e08a2b 0x1304540451d8e36 0xf7220dc8f10836) (w 0x25e12f8583012e 0xf5a1eec92d0f21 0x1e2c3c7836705ea 0x1132260c77d0f02))))) (q (q (q (q (w 0xbb2290c5ff080e 0xbb622f88f108ba 0x13c616084f1084d 0x26bc1f486e304bd) (w 0xfa212fc41104ea 0x212a077c3e501de 0x9b4306453183e2 0x2bcc589426b84d6)) (q (w 0x1a8a299c15b10ae 0x14cc11f454195f6 0x9bc48c83a48a67 0xc622a1c23b02b6) (w 0x14d401ac03504ea 0x85c11b83730bee 0x100c42b88030a86 0x28740ef43198a66))) (q (q (w 0x97442b8803009e 0x285c0ef437384c2 0x8dc1b987af004a 0x100c18c825d042e) (w 0x97629988571006 0x200c13789570019 0x3612e818d10ae 0x75454a8a7f0069)) (q (w 0x974401800d03b6 0x6640ed84d4801b 0x8ea01ac5331006 0x200c42b81e5025a) (w 0x194a01ac25d006a 0x3401a81630a82 0x8ea006c25d0332 0x340ee81d71662)))) (q (q (q (w 0xe7c35a400d84ba 0x119c20584f1139a 0x8cc1d240358582 0x8ec0ad8a050a82) (w 0x14cc40187af0ca6 0x77a096c00d15e6 0x2bbc50e8b0104a6 0xac012823b042e)) (q (w 0x200c579812d000a 0x2812002c53310ae 0x96c0b8860b0466 0x14cc42b823702b6) (w 0xc07089dd001a 0x140cc80750672 0x10d415e883a825b 0x172c1cf87010cc6))) (q (q (w 0x6e41d2817d0b9e 0x21a42fb846704c2 0x79c0ef8211042e 0x2184096823b117a) (w 0x20ac4ee833910e2 0x14cc05280e100ea 0x6640058003001a 0x1022002c78d000a)) (q (w 0x4b60e780e19202 0x149a0c6c2250bb1 0x109a0dcc1bf0bd2 0xb9c26841db8bfa) (w 0xdc170808484bb 0x10a42a24037856e 0x2fc00e81a28633 0x67c52440bf84c2)))))) (q (q (q (q (q (w 0xa8615083e08347 0x5fe0bf82dd0109 0xa3a16ecb450169 0xdce2e7817d01aa) (w 0x2c2c03b804f04c1 0x7457982710366 0x9410b83730d4a 0x9410e8a0912be)) (q (w 0xab41738ba0804b 0x85c10f85e109a2 0x1d603a802480ef 0x144a1b9c1090049) (w 0x34c40143e19642 0x135600c80b48853 0x85c282821d0d0e 0xdcc10e8693046e))) (q (q (w 0x14d424f86648a4f 0x10a4404449f8a1e 0x1e9402085ff0c0a 0x87409f89490d0e) (w 0x94c0eb828e8853 0x77c57983ca83af 0x85c21485f903ae 0xdcc10e8693046e)) (q (w 0x1044a441d78a4e 0x4843fc43cb8f4a 0x87409f80410853 0x10a2293c1d71346) (w 0x4fc0eb85270c0a 0xa6426c4429843a 0x87409f84291006 0xd8c2b94429843e)))) (q (q (q (w 0xb042ab87a106ce 0x17e429a849f0c9a 0xa6c14e80a50422 0x19443ce87f3027e) (w 0x10a40eb821f043a 0xf0c4ec8bb4853b 0x17dc21e81e703ca 0x75c0568429053a)) (q (w 0x1a4c15282a906e6 0x8dc10b821d027e 0x8dc10b8504815b 0x4fe4af80ad004e) (w 0x6ac3c686050f05 0x34c0f2c2d503af 0xa76585856883cf 0x15a423483d90265))) (q (q (w 0xd8e13c80d316d6 0x178214ec007053a 0x2cc10f82e703ce 0x79e10b80ad027e) (w 0x173c2d684cf0539 0x257c05981e70b9a 0x2b405782ad027e 0x137400341e7842e)) (q (w 0x17342e785ad099e 0xaac15681e713a6 0x257c0568009042e 0x15a40be844a83cf) (w 0x257c10b84dd0d4a 0x12bc2fe8792853b 0xb54386878d06e7 0x12a400883ff0262))))) (q (q (q (q (w 0x85c10f829d0bc2 0x4fc05680af0166 0xf660238782853b 0x443c64429876e) (w 0x1e0c1d484f10c0a 0x87c05780a50e62 0x2cc3c4877f0166 0x211a1d4c0ad053a)) (q (w 0x2cc220443d929a 0x2032225c0ad053a 0xea61d4844b078e 0x2864483829101e1) (w 0x10d4419444b949e 0x1e0a21ac84d1042 0x1bbc22583b7007e 0x131c23a8141097e))) (q (q (w 0xa741d484a71526 0x17dc4af813f03ce 0x8dc10b821d043e 0x2b401680b30012) (w 0x2bd43828376807f 0x79e1db8040827f 0x23f41fc89330731 0x2cc40ef429d8816)) (q (w 0x440f24399943a 0xe6405980af043e 0x2b4004802712be 0xea610e8217046e) (w 0x2ed42f8817d05d9 0x17e44c480bf09d2 0x6ec2738524817f 0xbb62f883e5063e)))) (q (q (q (w 0x1e4c1fd8a2f03b5 0x1e3c3bf87810f1a 0xb7c1a341db873e 0x76e09881db0232) (w 0x133c0ed89cf07d1 0x178409f8255098e 0x742b4828f0ebe 0x2cc00880a50b62)) (q (w 0x85c004895f015e 0x2b401f83a9043a 0x11ec3be413f843e 0x1e343c9870d0f16) (w 0x440d880770dea 0x87c05680af0166 0x4fc4af8b0b03d2 0x1c0417641db807e))) (q (q (w 0x17e40ed89ef0822 0xea4008803f043a 0x2b4057821f0166 0x1a008c13f01fa) (w 0x3c405f81b116d6 0x4fc07e81290022 0x85c10e821f0732 0x9c0598009046e)) (q (w 0xfc056802d0042 0x1422003c3a912be 0xf0405a4011883a 0xe440e585ac8043) (w 0x2b64c481e6807f 0x2dd2057c3db1095 0x1982059c00701ca 0x85c10e81090732))))))))) (q (q (q (q (q (q (q (q (w 0x58453a800f046e 0x11d400380030166 0x9d410540bf843e 0x257c05980bf0612) (w 0x1c443e80e28167 0x203c42588210e3e 0x4840568847076e 0x47453681730952)) (q (w 0x289c4c4875f0bc2 0x16c4059819f08da 0x29d411b8217043e 0x2d2056c00701ca) (w 0x2b40038003043a 0x4bc1cc86ee8167 0x8dc10b821d004a 0x257c0568007001e))) (q (q (w 0x5f403b40258166 0x178403a833903be 0x29d411b8217043e 0x28203ac0070332) (w 0xa442fc81030032 0x173c4e384cf0a6e 0x10841dc40b392be 0x2a8c2d180b30042)) (q (w 0x5c413081490096 0x3c001867b01b6 0x67c534404b92be 0x20142e38a930a6e) (w 0xac420b831d064a 0x145c54985368167 0x2cc2f785f10b8e 0xaac15883e10bf2)))) (q (q (q (w 0x3c0018021145a 0x173c4af85228043 0x2cc58385248167 0x71410b804b0042) (w 0x29d4056895f004a 0x87c10e8237000e 0x145c5d686a48167 0x3c2f880b3149e)) (q (w 0x842e685a30b9e 0x940e282170096 0x1c53a80ad12be 0x3e10f821d046e) (w 0x173a059c19f077d 0xe843c140bf963a 0x181402040e38f1a 0x38c40b880f027f))) (q (q (w 0x2fc35281c303d2 0x173c25482610092 0x842e685e307e2 0x12c007823712be) (w 0x85c53a8025038a 0x87c00380ad043a 0x96458e8170801f 0x12c01085cf001e)) (q (w 0x8dc10b821d043e 0x2b40e2895f000e 0xfe2007ca75004a 0xedc3c185cd073e) (w 0x29d405683f10722 0xe3c0504021801e 0xfc08185cd0186 0xa3a01fc217043a))))) (q (q (q (q (w 0x3c10b85e102fa 0x278c0714049843e 0x12c1db83808097 0x12a413080ed12ce) (w 0xfa025c5e10326 0x1a9402580db00ce 0x85c10f80210092 0x257c0568a75000e)) (q (w 0x2b4343800f004a 0x35410e80070006 0x297c0b44007815a 0x1b6c0018007047e) (w 0xd62007c21f042e 0xacc2e482cb08ae 0xf22010c5f7055e 0x6640f1802108ee))) (q (q (w 0x182a007c007001e 0xf22010c4b902ca 0x85c10f80210226 0x1c11f4021800e) (w 0xfe5998aac804b 0x1c10f802512be 0x1e4c06584088093 0x2c2c16a89e5179e)) (q (w 0x1240a88157003a 0x1c11f800f0042 0x1b6c01f823e801f 0x1c10b821f0d4a) (w 0x840c989de8043 0x3e00780e512be 0x2134419811f1041 0x1260838b6a807f)))) (q (q (q (w 0xedc0b380470f49 0x2914007823f0dde 0x87410f800708ee 0x1bba007caf30292) (w 0x3c0178af307b2 0x2c2c1b18a6e801f 0x85c10f801d0376 0x6413881510292)) (q (w 0x41c007404b95e6 0x124025400f96d6 0xbec3e4400f801e 0x2a4c0d587d10f9a) (w 0xaa43d7802d0b42 0x256c00c85850b56 0x1efc0bc842e8093 0x6ac3e187cf0f82))) (q (q (w 0x19ec02489af07e2 0x1bf44ad80df0a02 0x2940038133174a 0x7a40bb817d1616) (w 0x295c00c828f150e 0x244c3528b010416 0x3c10b821f04ea 0x280410587828093)) (q (w 0xbc0078217008e 0x5ac1af404b8092 0xb5c1a688530956 0x216c5758845002a) (w 0x7ec0fb800d08fe 0x87c02586ef01e6 0xa3c024800f042e 0x280402081888097)))))) (q (q (q (q (q (w 0xa3c0258a5703fa 0x124017800f042e 0x20cc4b38af68097 0x1e0c428843f1042) (w 0x11e023884f109a 0x124017821f0422 0x19e16a827304ca 0x7f40fc89e115b1)) (q (w 0x19e12985f700ce 0x214c368850301d1 0x5043af82d71376 0x17dc35287b5141a) (w 0x7dc11540a18422 0x87c2fb800d0142 0x11c377400d842e 0x94c1398067001a))) (q (q (w 0x87c108804b04ca 0x36024802f001e 0x342d888970041 0x25b2006c00f0092) (w 0x236a007c50b02b6 0x67c53d81470532 0x5a44ae826f0ee6 0x225c00785f712da)) (q (w 0x3545ce40478b62 0x1b9c085804702be 0x225c48c800f047a 0x126006823b0b62) (w 0x194c3d2813f1291 0x9d4069891d14f6 0x8f4373800f0092 0x16c411d88971232)))) (q (q (q (w 0x180c0204049801a 0x1e944a4865f0097 0x8f4024891d14f6 0x352033c00d0dce) (w 0x246400780670216 0x19e006823d0476 0x45c36884a110ad 0x23c587819b03a6)) (q (w 0x286c42e8aed0bee 0x5340a9848508fe 0x215c54580148143 0x3b40fe81fb106a) (w 0x4ec0cc8263069e 0xb1c37c88df0142 0x9941398763080e 0x1b9c11e823b0bee))) (q (q (w 0x11fc50d8a0d0ff6 0x21740a6891902a6 0x2cbc242848312ee 0x216c30180410f8e) (w 0x54187828e802b 0x211430180410f8e 0x124006806710b6 0x17dc0fe89e0801b)) (q (w 0x1a5428e882a802b 0x7ec1fc8401074e 0xfc430189651246 0x126c4b640498be2) (w 0x1264898b010092 0x78454a88cd0349 0x17dc0fb815b00a2 0x541e6885680a3))))) (q (q (q (q (w 0x9fc4b688fb07e2 0x25b4408816b0506 0x124141827f00a2 0x56454a4049801a) (w 0x25b40fb815b0446 0x120c14185e504fe 0x180c4de82a080cf 0x25940fd81e90a02)) (q (w 0x3402480671246 0x1e3411d886b07e2 0x19c491823f0216 0x1762050c00d0092) (w 0xa9c58f40ad89fe 0x2fe2fb829f0536 0x23411a85e3064d 0x2ac11e8133011e))) (q (q (w 0x2360a28219138a 0x7a430189bd06b5 0x25b4491896503f6 0x19c24185011602) (w 0x1102055c049001a 0x17bc2cf8473033a 0x30e11e810b0bee 0x8d408080bd0265)) (q (w 0x8f408580c30bc6 0x30e4de844c817b 0x2f605e886b07e2 0x8c411e810b0f19) (w 0x23405580bd1796 0x58c0b281d3017e 0x259449181fb0142 0x2c04241860312da)))) (q (q (q (w 0x126c006804900ce 0x23608587908093 0x1cac28c84010d29 0x248c0fd895b10e6) (w 0x1245808ad112ca 0x19c02840a18936 0x23411e40ab9792 0x2b4405083f110d6)) (q (w 0x3424d80ab1602 0x10fc3c840498092 0x4543c8408d907e 0x16140f788768143) (w 0x1744186869506ce 0x46c41782db093a 0xbc04683f70f22 0x1fa4050876d04d2))) (q (q (w 0x236024887b001a 0x234050c11d0f21 0xfe41d3879e811b 0x2a52055c7b507ee) (w 0x7dc0ad82230d9e 0x1daa055c0ab017b 0x2fe108821b0e1e 0x1d443c78269079d)) (q (w 0x1a5c1b38615017e 0xe9c1e988f70d42 0x46c3c98ab90efe 0x124046802f0246) (w 0xbc16483f8817f 0x2ac05f8049011a 0xb54024802f011a 0x4543c940bf801a))))))) (q (q (q (q (q (q (w 0xf1c05f83f712ce 0x4e205fc2d50092 0x15b404380a902ea 0x11842df826d11ee) (w 0x161c215836707f6 0x223c34a897311fe 0x21e1fb83d30d32 0x11940ab84930fc1)) (q (w 0x86c1ba823b165e 0x1cdc01e80870fce 0x2adc3ec87d70eae 0x1ddc08a8a3d0236) (w 0x2f41e986951112 0x2ac1138153078e 0xfdc3ea802f011a 0xb5402480bf0fd6))) (q (q (w 0x3405f8197001a 0xa3c08689a8807b 0xfe2043c1f30bee 0x124046802f0a36) (w 0x90c4b340ab810e 0xf41e380490156 0x157c1c2403d85aa 0x7cc22685f7066a)) (q (w 0x101c2ff81bf010e 0x1d4424d80870f26 0x7cc1478243010e 0x2ac04387828157) (w 0x2ae21f8782810f 0x2cb205fc10b0881 0x340288a01045a 0x86c59640cb810e)))) (q (q (q (w 0x36e59b85ec81ab 0x2ab44dd818d109d 0x2c8c11f823d03a6 0x36c42884890c22) (w 0x212c2fb884708e6 0x1ee206ac1e901aa 0x248c14780d51646 0x21c0288a010196)) (q (w 0x11d416b40cb801a 0x2cbc07d89db0436 0x7a405640d582ca 0x287c147884f126e) (w 0x8c411688471096 0x2c8c11e87b91696 0x32c28083551402 0x18ba056c0870ff2))) (q (q (w 0x102c30889710286 0x7ec0e989bb0862 0x124046895b03d2 0x86c50f828f08e6) (w 0x8445a58231045a 0x17dc11f823d0f72 0x151a065c0ad010e 0x18443c684ab137a)) (q (w 0x2344ad87890862 0x7ec0fe81e9015a 0x37e0608b8281b7 0x28d432b8baf06e2) (w 0x1684222848881c7 0x3a61db875b015e 0xd4308854710d1 0x1e3c218835109de))))) (q (q (q (q (w 0x48c25489bd089a 0x74c07485cf1376 0x11cc224839f01f6 0x21c2fb89bd01c6) (w 0xedc0fd81e9015a 0x29408580db03fa 0x48c07440358196 0xedc22684491532)) (q (w 0x38c1a6870c81c7 0x42c05681e90f1a 0xd406581fb03fa 0x169406084c2806b) (w 0xd43c440e3835e 0x42c14680db01c6 0x13c440640358196 0xbc3bf83a701b7))) (q (q (w 0x2b40e2808d007a 0x42c01a89650f12 0x1dfa01ec0cb014a 0x2fc1e38bdf01b6) (w 0x1e2401e85cd073e 0x32c08580a5015a 0xd4147823312ca 0xac41928b72806b)) (q (w 0x11d422084fb0a52 0x12416b81d500a6 0x51c07d80d5009e 0x2b404388c10182) (w 0x2b14065810b0296 0x17dc4a28a7f03fa 0xd4597821b02ca 0x2a741d78af8807b)))) (q (q (q (w 0x23416d89bd06be 0x1c4a027c4a9015a 0x184412887d717ba 0xf44350869b0c2a) (w 0x1a408189bd018e 0x13141cf83c30562 0xedc02785cd0716 0x129c25484ed0bda)) (q (w 0xb433a8183127e 0x2d4162840f004e 0x243c0568087001a 0x7f40f48ac502a6) (w 0x86c11782310422 0x42c01e8133165e 0x251453f81fb0196 0xb601a81650bee))) (q (q (w 0xd6016808710a9 0x25b400a82d910ad 0xbc05e816b0e86 0x2b4043800d0092) (w 0x48c05a4015805a 0x29dc11f810f0026 0x1441aa80670516 0x2c040fb815b12ae)) (q (w 0x21c0168015006a 0x173a00ac00d0bee 0x5ec15582b10a26 0x244026823b0a52) (w 0x642fb80b50026 0x258c294402d802a 0x17842cc83c30556 0x8fc0bd85cf0b96)))))) (q (q (q (q (q (w 0x5400c85f7005a 0xb62d8889712da 0x8fc0bd8a070851 0xd600a82d50bee) (w 0xa61db80291645 0xd405a8013009a 0x6416a85f7005a 0x4542d8889712da)) (q (w 0xa3c00a800d0516 0xa6014823e8027 0x4c004815d009a 0x17dc147828b022a) (w 0x25b400a800d05aa 0xa2004c5b1112e 0xa340bb82090416 0x25b400a82d50012))) (q (q (w 0x2122004c5b1112e 0x1142754013892a 0xb621c802982ee 0xb5411f810b03ad) (w 0xd600480d3002a 0x4cc035807b006d 0x16c444b810b058a 0xaac152828f050a)) (q (w 0x6400684370786 0x235c36e4037802a 0x15bc0c384950a76 0x213442486d7087a) (w 0xb543ee884b108e 0x190a01ec00d002a 0x2f4c434824b08ce 0x181425e87e510c2)))) (q (q (q (w 0x8f4108803d0082 0x34c00a82d5006e 0x3414782650872 0x168c2f289610112) (w 0x5743a98b950b0a 0x10e4016828f006a 0x544b6800901a6 0x262d88897001a)) (q (w 0x8fc06881570c81 0x45408580710ec2 0x203c08e871f10fa 0x1f7405588330f06) (w 0x3400a82d51096 0xc742d18422805b 0x21445ad81370be2 0x1c406c82691092))) (q (q (w 0x20cc4078a5d0ec2 0x9942fb843f022a 0x80438f81bb03d2 0xb54132828f0f06) (w 0x5400687dd0012 0x84459640359096 0x2122016c035005a 0x1c44b481570fea)) (q (w 0x203c18d871f047e 0xb542fb811d0216 0x99400687dd002a 0x157c52d82110f06) (w 0xa3c0df8ab506ca 0x542fb802d0406 0x1e4a016c0090292 0xb402085ff0976))))) (q (q (q (q (w 0xd6004801505aa 0x1c40ab8395039d 0x18c40b823f03d2 0x1c9c3b4882b1076) (w 0x45421f810b051e 0x1f943c68283023a 0xb54020813f076e 0xfb201bc00d002a)) (q (w 0x25ac39688671302 0x1d6c4188967103a 0x10fc08e8115156a 0x80c25d8035051e) (w 0xb402085ff006e 0x5400c82d50012 0x3441a5803e8013 0x1f7442888330ec2))) (q (q (w 0xb5401789670082 0xd62016c00d002a 0xd942af85f106da 0x47408a802d0a3e) (w 0xd610185f7087e 0xde3c189350081 0xd414182810059 0x4c3ee4035887e)) (q (w 0x3dc42440138082 0xa1a01ec7dd0e3e 0xba4417883f1482 0x253c1d1803d08fa) (w 0xcd40d6801b0026 0x281c2b086c30bca 0x5ec0af82110d5a 0x42c11f823d02ae)))) (q (q (q (w 0x9ec4b68209023a 0x17dc1328451022a 0xb6c21f800d05aa 0x2400a80350032) (w 0x28040258ad08027 0xb5401a80130416 0x11c2009c009002a 0xcc40e784a902ae)) (q (w 0x1c7c52e807113e2 0x184408e880f10fa 0x109c21889010ce2 0x104410884b0812) (w 0x5416a801312b6 0x2401b80138012 0xda00dc01505aa 0x10201ac2d501a6))) (q (q (w 0x54024c2d517be 0xd243b0404b8f06 0x20cc4248851101e 0xdaa026c9670fba) (w 0x994470828f041a 0xbd419583290d1a 0x21bc5a180b10ede 0x17fc1da87eb1082)) (q (w 0x4544b3804d0082 0x3400a82d50096 0x20bc1b386d48097 0xe8c4a7883f10da) (w 0x136020860305d2 0x208440784811099 0x296402688331092 0xbf428085550552)))))))) (q (q (q (q (q (w 0x21ac2f6880508ea 0x55c10882310436 0x45411f823d05b6 0x259406980350216) (w 0xb542fb804b04fe 0xd600d80150032 0x8c411e810b006d 0xb5413f80d3157e)) (q (w 0x11ba025c0150036 0x12c024404d8296 0x2992024c015006a 0x172c239835708d6) (w 0x52c2fb804d155e 0x1243c1404d829e 0x13411887088093 0x12c0248115005a))) (q (q (w 0x6c00a800d006a 0x10fc0d582d4806b 0x1f72024c015006a 0x12e4c880170c06) (w 0x1361d180d30769 0xdc3c180d317bd 0xb5401a843f0092 0x9fc27a4035802a)) (q (w 0x5400c895b076e 0x2aba024c0350036 0x2ec1e1404f8b36 0x175c167838d12c6) (w 0x14629689e1155e 0x8f4579815b15dd 0x145440a4053847e 0x9942878817103a)))) (q (q (q (w 0x1d7c0f9849b051e 0x287c0ad85850462 0x8c2d8823f047a 0x77c084877c80cf) (w 0x161428a4069846e 0x2054034823b140a 0x207413281b50a1e 0x8c0f9849b051e)) (q (w 0xe22034c81700ce 0x28143a1806b8466 0x1ee034802302b6 0x172c1738a8309a1) (w 0x7dc50e80fb0462 0x8ec04887ef12be 0x4543be40878046 0x129420540898516))) (q (q (w 0x202c1cf857d06ba 0x1b0c04489170b2e 0xa3c4a0816d0a1e 0x1a403d808703d6) (w 0x19e03380a50046 0x1a651b815b05a1 0x100436285470f19 0x55c0c3849880f7)) (q (w 0x226090877c810f 0xb5402080ab901e 0x1804568406780ce 0x80414740ad874a) (w 0x181405540b18506 0x484590406780ce 0x19e03388168157 0x1d0c05ec5a51795))))) (q (q (q (q (w 0xb9c25640bf8936 0x86c32b8baf0476 0xac55a8af08197 0x1e2a06ac23d14b6) (w 0xe4c3c540db89c2 0x2ae41ea86910c2a 0x203c026804081c7 0x70403382d50112)) (q (w 0x1154315406780ce 0x4940c240e9806a 0xe0416a40f384fa 0xffc00a804901ef) (w 0xc12033c0670203 0x85c00687730dea 0x2c0405f410392ca 0x143c40786050046))) (q (q (w 0x19c13a800d000a 0x181440b40bf81ee 0x1da05fc0bf101e 0xa3c5ce8ae90362) (w 0x2fc1db80f680ef 0x3e007823a81ef 0x257c07b8af30042 0x19c00680bf068a)) (q (w 0x14c003800e817f 0x8ea003c95f15e6 0x22405f400f804a 0x203c026829c804b) (w 0x19f40558b931016 0x17dc54f89f50d06 0x8411e80a5162a 0x24341cf895f01a6)))) (q (q (q (w 0x19c0128477001e 0x17e422c800c80a7 0x11dc007890d00a6 0x1dca029c067004a) (w 0x11c1378a531246 0x8f40298a9b15e2 0x3c23b8021162a 0x94033895f01a6)) (q (w 0x8c0268024808f 0x1bdc078404d808e 0x3140598aef04ee 0x19e42888a571226) (w 0x14e23b827515ba 0x22640e8047066d 0x134090812900a6 0x136012880100ce))) (q (q (w 0x295c4898aef170d 0x11dc026808904ea 0x222026c02500ce 0x19c02681fd0ad2) (w 0xffc006404d804a 0x2e72026c067009a 0x2a7c2bf87ff11ce 0x4042fc88010382)) (w 0x94023804d043e 0x25c2f8402580ce 0x87c3ff82790a3e 0x8f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(2,131953946124400),(3,16711639215),(4,136904231870644),(6,15034212539),(7,16711639206),(8,1139534414541709485),(9,123160269062303),(10,15034212527),(11,74962034901235487602073643),(12,123160269013145),(13,15034212532),(14,12550799533),(15,1094501165839007912),(16,9298280534813705658540),(17,16644817024),(18,78),(19,1171591),(20,626472924366146515326624735401),(22,9298276029017471271068),(23,138555109933185),(24,25577717216070220029365154163137664180975942377482),(26,16175071455),(27,136354475524143),(28,7969898756286629200020),(29,977373488317800582),(30,38884462597017226742409589121752621094),(31,73148277209885180902998042),(32,8590729263),(33,7708172398800220013494626989596701),(34,9335174031211019157681),(35,9335147008512803430573),(36,15034212481),(37,74962034901242087692312619),(39,1121529914053157045),(40,9187564043224166563992),(42,133603280773259),(43,42041866003515192960183720697058984080),(44,599230082477633348800110346374),(47,16616688715103144019930474951534026758),(49,97318389686353),(52,589330189272841532768808984748),(53,1103503966644592807),(55,73148720008353628869181578),(58,9298280512273180385431),(59,76171514195260712387305646),(61,8855148794497433468976),(65,71939757254709658328088714),(67,6161789040199125565487),(69,126033542186047456325828627),(70,9150593989483760124001),(76,9335137999660925690014),(77,139104530219189),(79,16712081633),(80,16644186232),(85,9187491977930661314694),(86,9150666023438097121409),(87,1080987066072694873),(88,16979959953),(89,4908927502814793152104575720980619),(91,56826413392387944993710214),(92,873791246241448070),(93,8892357587952331268290),(94,1139547611030438069),(97,1080943083996848220),(101,1121529913986039989),(105,16980582641),(106,5050916747323946886894893256736935),(107,9187564044322335940742),(108,264946674421302480245042307086),(109,579403694940262765237694226446),(110,8670969634721742692491),(111,1049461873043996823),(112,2482304),(113,4746475083458406635118877275996207),(116,1139543212648292533),(119,549711876443407409131537268882),(121,131953543463069),(122,1040438174134181905),(125,136903694655654),(126,136901882765489),(129,1139533863577886894),(140,623997044361407791259610415304),(147,576493741612089370),(150,576487143736918030),(154,1135041812513890484),(157,873790146729820294),(158,73148498539320759098196102),(159,7584096303),(160,124806650757288),(162,106662426919046),(170,5111746645579884750817077603524688),(172,16376553667),(182,133053592060070),(183,175604977469897564060945623318035337723983),(191,317181384845330884921201120547695771091078),(197,15906463915),(200,138553565610000),(202,1139547060938694829),(208,837765199746654346),(209,1058449279075737739),(210,1053944578930204810),(211,12765628834750780792858),(212,1139513522142937256),(215,139104932790453),(219,1067478468093370536),(220,130307833176253),(224,16175055023),(227,130845172359183),(228,1139542659268198544),(242,131956429144222),(246,8929296117045101379750),(248,16107970672),(250,9335169526511208620205),(255,100949475365900790123339790),(258,8892357580805304238225),(273,133053390643369),(274,8855491120847081283680),(276,314457961861777690287822895137180241829936),(284,16107044892),(288,19109680895795185690677187267669344262),(289,11745468573),(291,76473561160204537420161218),(294,1121528813870031014),(299,133606166216810),(302,1080992019110371496),(303,76473708689117831885185178),(307,37783101309046414865981457),(309,117270416639030957860732957),(315,1139513522210095258),(324,71939498793112198920126603),(329,1504313881274138638),(331,4746638500612454566952378854408239),(337,1053925883809448025),(350,8634076146574324023435),(351,1085490670397636704),(354,86871620378763),(361,9335079424827686379659),(362,1425454),(365,136354475475033),(366,75264635295515424098238598),(367,131955691233424),(372,133049564938337),(373,15503966254),(376,136904768463029),(379,15033573472),(382,1008927827197239452),(383,8080547694432385982598),(384,578520071586739030338052082249090099503183),(385,16710967385),(386,126455784022190),(387,119860459298954),(389,981871590654828571),(391,846779546229678255),(392,8966171584196203208917),(393,76473450493254742402875596),(395,133605831172243),(396,316946806196318514975489785870),(400,614091105937186065674684440776),(401,3121280),(404,27808651491857247890653213),(406,1504246261309063238),(407,1504246261309063182),(408,1504246261309030414),(409,1504245711217672206),(413,9187564042675887235246),(414,21436337017990776510984055863848067086),(416,8634058098084846207058),(418,138555109933278),(421,8965694149300729634845),(425,1139543210903052446),(426,122608567050409),(429,576522881958805552),(432,1035911485299933273),(439,9335169527061703000269),(441,76168156315812868024295441),(442,1094498968896159890),(443,133055135768722),(445,1080992564033593453),(446,1080994218402029740),(447,126454441107527),(453,1121530462668038296),(459,1540279456911474758),(461,1540279456911376406),(462,1540278906820018198),(466,1080962878159519856),(469,136355549266049),(472,1139543212446843053),(473,1094503917638443206),(475,138554573062273),(477,626472622171607642005485142204),(485,8264925051630652539008),(490,1558296054712582170),(491,1558295504352788506),(493,1080947480969617497),(494,138555109392513),(497,702645111263797276),(502,1585320401323098192),(505,16979984557),(506,563012083009781840),(512,3383424),(513,102815746941075),(514,576527280542253112),(516,3539072),(517,3440768),(518,2535600817311215543840439949131810),(521,1562793056464879630),(524,3408000),(525,5132046388762417860328070592348336),(527,13355929156955920621615),(530,1135030266232520860),(531,3506304),(534,98967925956720),(536,3473536),(537,4612172460518827057181),(538,599230686903244293968270606358),(540,1139547610426065065),(542,8634112177563386011744),(547,116009685147786),(548,70375254458448),(550,70375254491216),(551,544999334170386520),(553,626472924513743009007202459842),(564,8855504605810728960144),(569,16242229475),(570,16242262243),(571,16174768301),(580,28455182449),(587,563012083009585200),(589,16979976365),(593,1504317179809054790),(600,576527279736946744),(601,121510666264714),(605,16980517037),(608,104581012674759269211103258),(612,1135026963468787805),(613,1094473127285817464),(616,1080992019110232232),(617,16242188402),(618,67708073929989314959261830),(621,626470808524578762636744360140),(623,35063091961362347096424518),(624,32644945066125572801159182),(629,133053390684326),(632,4722830402015615115286),(633,31435871780660690543067206),(636,76473450488743995547279570),(642,8412719699296251068558),(643,14631510227),(646,1103513862249234576),(647,15772401839),(656,68725986951197),(664,16107044960),(684,132503232192670),(686,1121528814004224177),(692,16980074672),(726,1135041810500378803),(747,136905372786904),(771,14351864145614343323654),(773,76171514204273412018700455),(776,3481969),(777,133605831155925),(778,3547451),(781,3514641),(784,3449113),(787,15503605929),(789,1139543212648267957),(790,136905574064351),(792,3383599),(795,3481903),(797,316946806048744545341571121166),(805,1253472),(807,9298244509318174679241),(809,1080944184179867760),(810,702641815480746012),(812,15052993570294320398402),(818,1053922586415644778),(820,1728659),(823,76473265989759366744883368),(824,3514703),(829,1058449279075721355),(833,16309305491),(836,3416411),(839,9187577552375861838018),(846,284757342233196325944452268046),(849,103366643761299),(851,139104060407995),(855,8929224051753676865738),(860,73148498426724169733521542),(862,3481963),(865,15705358563),(870,14020628999432590827580),(879,73148203431966120884125842),(880,11585037196439035723823),(881,136355885244595),(887,15033810990),(890,15772475614),(893,9298208454129453703324),(896,134706416476306),(897,1026919682631098536),(903,11585118278274758623261),(934,8634076146574324023500),(937,1121530463741853863),(941,1134990677303369817),(953,128655411290286),(970,68916963058810219499421850),(972,837749804301860922),(978,1008886590141939808),(979,139100771729578),(982,626471110534659224960098320523),(994,8265127720761850642528),(1018,32340979549720044529565710),(1024,16175128798),(1042,1139544862318362829),(1066,136901278662824),(1068,76473745663672971955609752),(1077,139102986346675),(1086,8264925050529462878257),(1088,75263601827462591728287792),(1093,31133455732192963578871822),(1097,103375480398456633684475911),(1099,1876088),(1104,73148646162831639393763532),(1105,139104463233197),(1110,3481959),(1114,1139540460714762419),(1116,11142189231282564939793),(1117,76171514204273412018749620),(1119,16308986006),(1122,133603280773290),(1123,8855419025868775497821),(1125,139104933011688),(1127,106663769268362),(1128,11142315338119512449038),(1130,417831),(1132,100949106403997718168330257),(1135,3514721),(1136,3481935),(1142,3416379),(1143,1134987379708313724),(1144,9335079445721964413122),(1148,122060556427459),(1149,16980418780),(1150,3449175),(1152,3547439),(1155,9335079443522806939842),(1157,3416445),(1161,16980418748),(1163,139104933011672),(1164,12550815917),(1165,133606032556210),(1168,8191196638075298168971),(1169,16174776495),(1171,579413066993516285054074077322),(1173,8929260061856380600488),(1175,9298280537558256320614),(1176,1135004421198839854),(1184,12685058214),(1185,13208386729564038815782),(1186,130857387450534),(1187,13208413754460270542886),(1189,1089999763288154211),(1197,136355549806721),(1198,12550840490),(1202,16980025520),(1203,1135030266030686301),(1205,1134986279256858705),(1210,1135037413930401964),(1214,3416435),(1220,139100771664026),(1223,1135039609732145308),(1226,103368987266148674759753807),(1235,1634839654044090394),(1237,32644945066126123295170586),(1238,3416427),(1239,139104597278907),(1241,1121527714358689959),(1246,131951059804241),(1248,13208337187767973437478),(1254,3449191),(1256,711647911263723535),(1266,86871082655759),(1268,12322888959833724805134),(1269,1135033558256771143),(1270,601711403460451289314933031051),(1272,111225898279992691517685777),(1273,1008926170479853643),(1274,133605831098555),(1277,132506923573467),(1278,16711819465),(1280,1008905284121591904),(1282,1121530463741403303),(1291,1026919682966675591),(1295,1121530463741403286),(1297,15100788752),(1300,10603986960),(1302,14564253847),(1303,3514711),(1304,86869002559567),(1308,1035925232752582790),(1312,1116971880478531599),(1317,98967590600862),(1318,139104932921525),(1321,16175161566),(1323,16174776489),(1325,126455783997608),(1326,1008885488952279121),(1329,1139547611231781084),(1332,1090000867967975594),(1341,103366643605651),(1342,8264857502583775559738),(1345,15503966383),(1346,8929296117045168758982),(1347,139100771680406),(1359,16175194339),(1360,1139547611231781052),(1362,878300895263449260),(1365,9335169527061702738093),(1366,76171514204273412018692263),(1367,136905574195431),(1373,596756016009306079611686912194),(1376,87420838871056),(1377,139104395632815),(1379,136904768397462),(1384,1116991675178483832),(1386,13355924648408021327914),(1387,1013430877135913114),(1394,8855450562615200546984),(1399,1026923531391565992),(1401,12550791341),(1406,102816485335207),(1416,16308985991),(1418,1026923530921762951),(1420,9335174029561080225960),(1429,1080950781651591215),(1431,15503605935),(1435,1103505068974841952),(1436,1076485117055426698),(1450,76473561128674390548431036),(1451,1085497268340654256),(1452,1139543212648169648),(1458,91282828442804668072321038),(1475,8633923006042299809964),(1478,9335174031210079535255),(1479,981871590655615111),(1482,9335174031211019157671),(1498,1026919682966642856),(1503,1053910490579599466),(1521,1080963428250927248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314553 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13620181b514f5 0x14e12b84970f25 0x27d2033c1411235 0x100c049804d1672) (w 0x2282026c8bf0016 0x2261b7874d070e 0x24e15685a316a9 0x2b5c1f5843f09a9)) (q (w 0x2fe0908850812f 0x1c0a062c483036d 0xd743a6406780ce 0x3de20b836e81e3) (w 0x91a049c2b50125 0x10ec12f41018566 0x42e2eb833a820f 0x106a086c2ab0641))) (q (q (w 0x39402c410f8a5a 0x44e14a824080b3 0x15a059c67b0165 0x11e401840578876) (w 0x24e15480928063 0x432080c2a70201 0x14ac189410d8566 0x16621f8058822f)) (q (w 0x2ca08fc43b09b5 0x10445c740b38346 0x4de21d8aba8247 0x104416080f109bd) (w 0x1f743ec87e108ce 0x1e22078c7e70fc6 0x14e4090877f02de 0x4e62808801004a)))) (q (q (q (w 0x4e4410816f108d 0xd742f583790a02 0x14e43a680891142 0x94011880101ee) (w 0x55c038888a8273 0x158c102816d0e3e 0x88c26682d50096 0x2804483828d0582)) (q (w 0x20843fc8847087a 0x105420885e9108a 0x200401180250272 0x21320a0c27f1146) (w 0x5060a0814389a6 0xc5417c80a90225 0x107c271839b13d2 0x26b447e86710e82))) (q (q (w 0x18cc31a86390236 0x1c7c03881cd0f06 0x7a410682d50096 0xa3c16684df1246) (w 0x211c21e89070582 0x210c3d188210ff2 0x244c0a181390822 0x200407b80f10282)) (q (w 0x1e2a054c0250046 0x2a605488490242 0xa8c1b0816f0efd 0xd7440085390152) (w 0x8c301878f025e 0x2242f5850106f2 0x3dc3a6811f0242 0x2a620880250b62))))) (q (q (q (q (w 0xb041808681072d 0x16cc2da877f0f12 0x118c146854b0152 0x2241c185ef0bd6) (w 0xd744008023023e 0x16c407b84110e9a 0x2244d78121004a 0x13ca054c5b10822)) (q (w 0x14040b785b30b6a 0x228421e85eb06f2 0xb0429c88490112 0xbc07b8821108e) (w 0x128a044c603109a 0x57404b856305de 0x8ec11e80c7099a 0xa0c146824f1402))) (q (q (w 0x185401285f104ca 0x25e34088e10d0a 0x1794078ca571401 0x31c127411f8a3e) (w 0x1a1404b86150f5a 0x2940ae813b073a 0xa0c500823b047a 0x15e408f85f104ca)) (q (w 0xb041ae87f9108a 0x7040128801108e 0xb6c0528038812f 0x28bc1cb839d073e) (w 0x92c0518a010c8e 0x9941428283056e 0x15fc2f788250422 0xc5c0e0804b012e)))) (q (q (q (w 0x211404483710136 0xb041ae87dd0ff2 0x943018821108e 0x8c0178a530d86) (w 0x3443b0402f9002 0x99414285011356 0x26bc2f785eb0fba 0x74424583328073)) (q (w 0x1e0c08e871f00e2 0x18dc47086bd15aa 0x1d84068824f0c8a 0x99414287dd0096) (w 0xe408f85f10d4e 0x21243e1809b13e6 0x17e452981c1153e 0x211c1a28023004a))) (q (q (w 0xe641980351002 0x5c06889a715a9 0x28043ee87610446 0x99413f8275050a) (w 0xc12044c849004a 0xa3c43580979246 0x10f40448a571402 0xdbc451884d022e)) (q (w 0x8c419803908e6 0xe601a8801068a 0x13e43718097051d 0x22640085f10bde) (w 0x9d407b802f0e99 0x25e024895b0112 0xaf43e2815d119d 0xc5c01780ef07d2)))))) (q (q (q (q (q (w 0x23e440086c3012e 0xa0c500828504ea 0x256c301808904fe 0x1244ad8a530092) (w 0x17bc0208b36805f 0x6c00a827f05aa 0xbe01780898046 0x10fc00a80370ddd)) (q (w 0xb2017c02f068a 0xd400d801501e6 0x180c01c402d868a 0xbc016808912b6) (w 0xbe01a81c0805b 0x18540e888d50dc1 0x236441740399202 0xa3c13280390ce6))) (q (q (w 0x21b4400801710ca 0x290401187e914a6 0x94395802f0fa2 0x22d2044c035109e) (w 0x119c20f83050a02 0x18cc04d89ad10ee 0x80c10481cd15a2 0x290404481e9051a)) (q (w 0x1fa400b87d110ca 0x294c361886d0046 0xd44008345005e 0x1b0c02340178142) (w 0x11e13a8aab032a 0x13dc07f83df05f9 0x14ac31585110776 0x7c3b9827708e6)))) (q (q (q (w 0x295c0238ad115de 0x2004017801704ea 0x201c42d8035068a 0x8c04687d0802f) (w 0x5c439895b027e 0x4745144017909e 0x6c0e4808980fa 0x8c00a82d50082)) (q (w 0x10fc01b408d92b6 0xb54079808d084a 0x256c011801b002a 0x19ba01bc017005a) (w 0x119c4d6841f0a02 0x26c0e6884d0c66 0x294c361804b1092 0x52c40088470492))) (q (q (w 0x1c7c03881e904fe 0x941a28965041a 0x5c301802f05aa 0x23601b80350046) (w 0x11cc27b83df022d 0x7c2958511021a 0x1f7410b877304ee 0xd14016814b011a)) (q (w 0x8c301802f1002 0x7e01b8017006a 0xd1413a804701e1 0xd401186031002) (w 0x23600f8017006e 0x180c00f84bb1401 0xd41a280170046 0x27cc194401f806e))))) (q (q (q (q (w 0xc424740979066 0x119c066874105e6 0x2134127864b065e 0x18844e68671014a) (w 0x18e411e857f11da 0x74410886330c6a 0x1c7c0ab8071007a 0xcd417282050302)) (q (w 0x105448384cd0ac6 0x6e42f38761012e 0x295c1048265050a 0x1b0c0258849003e) (w 0xb540468a530fba 0x21143d187f9005e 0x200430188470fee 0xdc01a8023068a))) (q (q (w 0x9400b802d07e2 0x7e09083dc802f 0x5c21d80230822 0x10ec00f8022805b) (w 0x2344498401f802e 0x167c033402f83d2 0x13e457787010f4e 0x23ec400804714ae)) (q (w 0x1a9c4d782750876 0x5c08380eb005a 0x1b8c3a64031803e 0x3140ca80110f4e) (w 0x5c21d8023015a 0x7c01686a7135e 0x62c36f40118062 0x26bc2d3895d0b3e)))) (q (q (q (w 0x2c4402b40378d4e 0xc401b80110172 0x9d408380ed01d6 0x5c21d801f11f2) (w 0x27ec00b4011805a 0x1d3418b836e8063 0x99401c403781de 0x292c1cb8a570d0a)) (q (w 0xec41bf8071030e 0xf1416a839f05ce 0x70409b80bb0efe 0xdc04d831106ba) (w 0xc4361878b0152 0x1e443bb83ab1002 0x4a4098870d0022 0x23ec47c812f0242))) (q (q (w 0x10ec011802d003e 0x141c008c017004a 0x26ac03482d4803f 0xa34280854b01a2) (w 0x17ac3bb826504fe 0xe1c1a989af0bde 0xbd400f8abb08c6 0x1e1c0128a530f16)) (q (w 0x1d4400887810ef6 0x48401183dd0252 0x15ac56a401f802e 0x1a244d6825107ae) (w 0xcbc339866b0c2a 0xb617a8071030e 0x14bc0fa896500d1 0xe7c4ca403183fa))))))) (q (q (q (q (q (q (w 0xcd435d846311fa 0x1e3c4a5802d15aa 0x2b52016c18709ae 0x1af40e883330916) (w 0x944322863711c2 0x61c01685830422 0x34401882d500e2 0xf743c380170492)) (q (w 0x1e0417a87890046 0x135c36180250022 0x2b0c5c3402d9002 0x11c52b8aef1496) (w 0x135c016877704ea 0x200401183dd0f0e 0xb4529878a805b 0x1d442218a29003e))) (q (q (w 0x7e00b81210252 0xb6074855916b1 0x2574108870f0eed 0x7340ab81830476) (w 0x10244808615039e 0x7f42ac82d500e2 0x177a018c02503d2 0xff414782650646)) (q (w 0x1e4c0188b570a02 0x443c0802d07ba 0x4a43a884431452 0xb600b812108b6) (w 0x177c303824504d5 0x12a428080cf0962 0x157c0d3889306d2 0x238451783410ac2)))) (q (q (q (w 0xff401886891216 0x1e4c20c8431084e 0x1e143bc877107ba 0x4a43a884431452) (w 0x1dfc1d6845b0bee 0xbd409787310f22 0x443c0802d0f16 0xc601280170242)) (q (w 0xb543bb80d11355 0x295c1aa856904ca 0x2642af8a4b0a02 0xbd42fb877b12ca) (w 0x13843bb4037804a 0xb543b9850100e2 0xa340fe85590be2 0xbd4018803703d2))) (q (q (w 0x7c22d802d0f16 0x28a40088781004a 0x48409487510886 0x36c3bb401f802e) (w 0x14443c5877305ea 0xb543c080250a02 0x17b41188304805b 0xf740088801005a)) (q (w 0x7a400f84550046 0xb540388559051a 0x110c514802503fa 0xdd2016c0170242) (w 0x1ddc07186830422 0x292c14180471556 0x158c29784cd05aa 0x23c41f881290abe))))) (q (q (q (q (w 0xbd408786c312ca 0x1e0422f8b590f16 0xf7401680250022 0x1dec00f84550046) (w 0xc600b81210f0e 0x17a428f8a571495 0xf7401689650062 0x48400f84550046)) (q (w 0x2cac1ad401f802e 0xfcc525835505aa 0x25943c6877b0a02 0x1e241088626805b) (w 0x344525844f024e 0x1ddc13282830b0a 0xb435385f10bd6 0x443c0813112ca))) (q (q (w 0x1e3451881290ea2 0x1dfc1d68455004a 0x1e4400f83ab0046 0x5c090812f0e62) (w 0x17c4280835a805b 0x28c401681e9051a 0x8c22a80250f1a 0x5c090801f0756)) (q (w 0x14c114878e805b 0x12d42068789080a 0x15144f884b70956 0x1dfc3bc87710f22) (w 0xc63c984310c22 0xde3bd80f50f19 0xdfc0ff81c7128d 0x22b401880370f12)))) (q (q (q (w 0xeb4016843111c2 0x8c51885f70efe 0x1cc400f83ab0f1a 0x943c887811452) (w 0x48409780110886 0x104c1ea4011802e 0x20ec0ff8836802f 0x3a00fc81f0e3a)) (q (w 0x1140e7892b02ae 0x126c14782d503d2 0x5240a780110506 0xb605f87928047) (w 0x17f430289010046 0x2e340c888508063 0x55c007823f09d6 0x14f4246849108ca))) (q (q (w 0x19cc35889e903fe 0x17f430283c70062 0x53c01282c1090e 0x181401640318022) (w 0x104452e40378bfa 0x24ac4f4801f0d4e 0x11a431c80450ce2 0xa0c24d8023051e)) (q (w 0x52401880370162 0x18140088025029e 0x28c4012401f890e 0x2dc10740238242) (w 0x9d45438b1502ee 0x16c444b800f0ad2 0x2c6452540318022 0x4201cc4870022)))))) (q (q (q (q (q (w 0xe6a014c14b0052 0x13ac0528917073e 0x73a023c011047e 0x56c24882d50a7e) (w 0xe40a5804702ae 0x240447e89cd0062 0x8c4f486730cda 0xb0409781210262)) (q (w 0x7641074023804a 0x3c2b485f902ee 0x2c6450040398022 0xb5443e81ce8097) (w 0xe4023815702b6 0x19cc336890111fa 0x941608a5d13d2 0x121c025814b0092))) (q (q (w 0x8c17b80110c0a 0x7e00f80370c0a 0x28c2011c15b05a9 0x1e22023ca5d0242) (w 0x440188a4b0872 0x211c01c84388097 0x4409080131402 0x14e21c80108027)) (q (w 0x4e30280130095 0x14a02bc8550021 0x4bc02488470072 0x4e02b86050026) (w 0x81c423856900a5 0x181402b80130262 0x1bd41be85f28027 0x4ac024838b0786)))) (q (q (q (w 0x1bd201cc0110262 0x119423a843508a6 0x84410d84a716aa 0x2cbc0528a2d128a) (w 0x72450f8a050a6a 0x2c64262839f0072 0x169452681af04fe 0x16c444b80130296)) (q (w 0xa2009c6050022 0x4c01b402980a6 0x48c51c4013803e 0x48400786a71312) (w 0xde00888471256 0xe609084110981 0x29a401c8a7d0f05 0x19c4023832f05de))) (q (q (w 0x73c31986390d12 0x26240ab8167018e 0x94124800f0d4e 0xdda01cc6050022) (w 0xbfc04983ef0cd2 0x2124177813313e6 0x297437a832f0c96 0x4401280490ff2)) (q (w 0x15c2033c1670c0a 0x17c32c82130b1e 0x602e80610002 0x32404e82150115) (w 0x1740898001014e 0xb0c15d803300c2 0x1e3c198808100fe 0x1de451487710f0a))))) (q (q (q (q (w 0x4843bb8731008e 0x186c3388067025e 0x73c319863912fa 0xdc01c84eb02ae) (w 0x11a40f481b31542 0xa0c24d828f05aa 0x181407c80250162 0x4c0a4814f003e)) (q (w 0x17f4302802d0022 0x430288208003 0xb545508b648027 0x440a7849b0376) (w 0x43bf401f83d2 0x14da000c0130242 0x17e408081a503be 0x18b43478003004e))) (q (q (w 0x2442cb815905ba 0x225c11d823f09d6 0x15c02981210b62 0x44147828312ca) (w 0x1c456089d08027 0x9424d80b105aa 0x4c4f280228067 0x8e01481210262)) (q (w 0x2c64597845d10d5 0x279452582d5035e 0x4409081310046 0x1b0c42c82228047) (w 0x15a01bc01100a6 0x1f0c2878037017a 0x46c08e871f00e2 0xcc01180490f06)))) (q (q (q (w 0x18140088025005a 0x2ac08140398bfa 0x6a453d830f035e 0x5dc5438aef162a) (w 0xb42b482750066 0x17f40008039001e 0x442d888970c0a 0x4c401880228003)) (q (w 0x212c019812f0242 0x10b403887268047 0x142b482d50206 0x2f41d2402d804a) (w 0x46c24d850f006e 0x94038878d05aa 0x8c221802d0022 0x1c9c08e878c805b))) (q (q (w 0x8c2218049005a 0x184c06f823e8047 0x56c36189171196 0x143c02b80530446) (w 0x298a016c0110936 0x14dc42c84e50716 0x4427585970bf2 0x2364393403180a6)) (q (w 0x1e34340811d11c2 0x29441582c10736 0x1ba019c39f004a 0x2541f482ab0342) (w 0x1ae409e83c30016 0x17e429b8033047a 0x168c2f285e70b9e 0x1d4c5ca815d02f6)))))))) (q (q (q (q (q (q (q (w 0xb416a884b0062 0xa3c02988610092 0xce00880570052 0x4019811b0f19) (w 0x24c1f886ae8067 0x3641ed883b07da 0x1e341778bbf0236 0x237c495832f0dea)) (q (w 0x7a431c8aa10ce2 0xa3c00f89bd08d2 0xcc0a482830162 0x16c4012802d05aa) (w 0x1f9401185d30022 0x7e02480011096 0x1e3400b811d1379 0x20ec46380d105ea))) (q (q (w 0xb9c37a8b55177e 0x29340d7827f1632 0x12400f814b0b4a 0x16c444b80251096) (w 0x174c40180f90022 0x7c400087e50046 0x429840178002 0xfb408d80ae803f)) (q (w 0x18c35383f10f1a 0x110c08181a90376 0x73c31c88df003e 0x55c16a81e902ee) (w 0x5c00780050ad2 0x1600080110046 0x400281f1076d 0x48409487508003)))) (q (q (q (w 0x4543c140058002 0x430280050ec2 0x2a82000c0010472 0x2c4275828f08d2) (w 0x53c0a482830936 0xc2002c011001e 0x13ac02b89170182 0x440078005047e)) (q (w 0x28b429a81ec802f 0x52c0d78b190436 0x7e008823f0476 0x943bf84f10f11) (w 0x8e1cf81210002 0x1d443c9834b0f01 0x1d4c110857901de 0x29411e823f155a))) (q (q (w 0x422e84590046 0x8e09481210022 0x46426880cb0df5 0x442e782df05c6) (w 0x1e4c19185dc8063 0x28a2019c12104ca 0xa3c0f982d506e6 0x32c37d80570066)) (q (w 0x9409084430002 0x173c25485cd0b0a 0xc423183f10022 0xc601181310252) (w 0x55c45689c10f11 0x445d80fb0862 0x442e784a9004a 0x55428280828067))))) (q (q (q (q (w 0x2d41838027008e 0x8ec11f8221058a 0x1244246815708ca 0x941608431115a) (w 0x4bc22185b1112e 0x4a409881210022 0xaac3c4843b0bee 0x32c01886fb09a2)) (q (w 0x4a409080010066 0x4401185cf0952 0x4843bb81210efe 0x1bd2011c1210f1a) (w 0x1ec25485cf08b2 0xc609080110002 0x2204133845905d5 0x3d4018837b0f16))) (q (q (w 0x1d443c9877b04d2 0x8c09481210022 0x1ddc01281f10686 0x4842218a290242) (w 0xc60908a228047 0x14342d6891900ad 0x57c2e585cf071a 0xce008800f02ca)) (q (w 0x18c436289f103e1 0xc40ab8001039e 0xb544f280330952 0x44011800f02ca) (w 0xc601281210262 0x74147826f00ad 0x740f48030803b 0x44011800f02be)))) (q (q (q (w 0x4400380768063 0x17e2019c0310046 0x8f422c80ab009a 0x84305817b0b9e) (w 0x9c4137801d162a 0x3c0188033051a 0x442d888970046 0x1dfc34e87808047)) (q (w 0x1e5427e82ef0096 0x1e3c22381a1011e 0x16c444b82c50156 0xe7c2f2847302ba) (w 0x4c409789e5077a 0x14dc5ca82d50242 0x5ec2e784590bf2 0xa0c02b815b0ea6))) (q (q (w 0x15a40098965051e 0xc601280110046 0x2543ca830b024d 0x8f435c813d0422) (w 0xef422c87770062 0x5ec0ad85cf02ba 0x4840098057172a 0x25942b482650506)) (q (w 0x42d88897051e 0x4e00880230252 0x2c6402b849b1255 0xc600880450052) (w 0x262451c81230be1 0x15c5da849b0376 0x1d4c0bb81210b4a 0x4c018800f04ea)))))) (q (q (q (q (q (w 0x8c09485b1112e 0x26cc2fc40138022 0x11a42f8845508ba 0x9d40bb81650262) (w 0x4c0118011001e 0x4c44f2812c8067 0xb540f480010242 0x14572403782ae)) (q (w 0x8c0198029006e 0x7c31686f4800b 0x126c0b280570b4a 0x440198029000a) (w 0x15a002c0130046 0x25942b4828300a6 0x8c0098005051e 0x1c7c43e88b8800b))) (q (q (w 0x8e31b80890027 0x1040ab884b0862 0x2400082d5002e 0x940088965000a) (w 0x25942b48009005a 0x15a016c0050022 0x59400a850f003e 0xc401480050936)) (q (w 0xbdc0e4401f805a 0x400f82d50082 0x21c4244029800a 0xa400486f5002e) (w 0x7c16a80410fba 0x1400080110062 0xfa00bc02d03d2 0x9d446280010082)))) (q (q (q (w 0x6ec35383f1018e 0x2ed44c480ed00ae 0x342fc81d90206 0x5dc2d88897000a) (w 0x5c0168011001e 0x17e40ec82d30eea 0x16c444b8005001a 0x44016800f02ee)) (q (w 0x40b383cb002e 0x7640818bb50d46 0x225c002800d0bf2 0x4400781770b62) (w 0x7e00b8275005a 0x29a405983df0965 0x6ec353801f0a6e 0x2ed402b8989118a))) (q (q (w 0x5dc2fc81d90206 0x5c0078275001a 0x442d88897005a 0x8c2444017800a) (w 0x2144425802502ae 0x1400b86ef0082 0x233c3c1401f8002 0x1bbc02087f9003e)) (q (w 0x143a00fc0050002 0x8e00f8005002a 0x8c407d825d0b95 0x2a0c00b88bb0446) (w 0x8ec00f8005002a 0xa3a014c011001e 0x8c50b802d924e 0x3c2d88897004e))))) (q (q (q (q (w 0x5454180290196 0x8e008801f000a 0x9e008800f0059 0x1952016c1f31549) (w 0x4242198079024a 0xcfc281802d004e 0x23bc3cc86530cca 0x8c28781450f4a)) (q (w 0x8fc04880290196 0x44012823b001e 0x1400a8a83002e 0x140c2194023803e) (w 0x19943cc8655067e 0x1a0c3d288ef0ca6 0x32c02b824315e6 0x56c00b8011004a))) (q (q (w 0x2a0c361802302c6 0x9e00f8005002a 0x9c305806b0ea5 0x7c00280151506) (w 0x143c00880170046 0x7e002801f002a 0x144b380010185 0x1a240214023802e)) (q (w 0x100420c86f311da 0x1f7442688330ec2 0x14000802310a2 0x1d82011c115002e) (w 0x21443ee88330696 0x8c08a89670186 0x8e00b80050002 0x11243ad852107c5)))) (q (q (q (w 0x5c00089bd0236 0x173436683e6804f 0x13c41ce839f06ba 0x1b41778111014a) (w 0x1bcc47e89e9065a 0x10c4200840b11c2 0x1d8441082690582 0x21443ee884714ba)) (q (w 0x400880271096 0x39c0128017000a 0x454011843f003e 0x8c00287828047) (w 0xfd41818448804f 0x132422640298022 0x1e2a016c0170002 0xa41f8875101ba))) (q (q (w 0x1e4c016844d0a42 0x7c00b80010f1a 0x9e01389bd0046 0x6406582c50d71) (w 0x8c013801b002a 0x2c00180050022 0x140f2400b803e 0x56c57e80568033)) (q (w 0x2c007801915e6 0xa3400e40198022 0x66403a815b04b6 0x4400780171242) (w 0x7c0728005001a 0x182c4f685f88037 0x64072801b0a1a 0x2c007800d0ea6))))))) (q (q (q (q (q (q (w 0x7c00b80050022 0x1bbc0208a288017 0x474002807d0002 0x7ec00e40198016) (w 0x44007801902b6 0xb841e140198016 0x5fc2e7803b010a 0x15c2cc81dd00ca)) (q (w 0x56c11988bb0512 0x142d888970ea6 0x1cc00c8003002e 0x7ec095828f003e) (w 0xa2a00dc00b0022 0x6c4a081df031e 0x7ec039828f024a 0x64005801f002e))) (q (q (w 0x1bbc02080888033 0x14000800b0032 0x2600486f48017 0x2c0f48be3052e) (w 0x2244258011001e 0x5c377804110a2 0x2200cc0050002 0x21f414b828f1282)) (q (w 0x212c42880890032 0x1400086ef0082 0x44007800b002e 0x2400a8a828013) (w 0x4d2004c00b000a 0x173c15c850d0766 0x19c425483310b96 0x4c03886390c76)))) (q (q (q (w 0x21f438f8a5d052e 0x212c01281570022 0x594377804110a2 0x400b800b0012) (w 0x1bbc02082f7000a 0x14005800902ca 0x1c418c40138002 0x16438f8a5d13e6)) (q (w 0x212c0018025023a 0x1bd44248851044a 0x5943778041001a 0x7a40028001002e) (w 0x57c00e80fd00aa 0x7c008800b0012 0x1bbc02087830026 0x14005800902ca))) (q (q (w 0xc142b140018002 0xaac4fe864f12ea 0xe008800101a6 0xf0a002c0070021) (w 0x3042e58003071a 0x8f4002810b01ae 0x11dc58a8a530042 0x34c2d88897001e)) (q (w 0x1600080350022 0x1c43c9811d0e59 0x40288a5a800f 0x2efa004c0110236) (w 0x2410887f514a6 0x14e42d88115131e 0xa3c13281c5006a 0x1c00287eb1012))))) (q (q (q (q (w 0x94008800101a6 0x2e52980008013 0x406980090f25 0xc1e140098022) (w 0xe3406080d50292 0x35c2e585cf05e2 0x16c444b823d0056 0xe008828f0002)) (q (w 0xf2006c5ff0081 0x94001821105ee 0x341478265038a 0x2c00281570012) (w 0x294a001c001006a 0x2a12004c001006a 0x14b42eb804f145a 0x4411e83050aba))) (q (q (w 0x4101820900ae 0x211c21e848e8017 0x2b1c4268aaf0952 0x2c11b84cb0462) (w 0x73c31a89cd0012 0x7142d8871f00e2 0x8340f48157004a 0x4101820900ae)) (q (w 0x24ba007c0110006 0x2b1c17484a91286 0x21bc00582370996 0x27340e285390b62) (w 0x3400381cf0c6a 0x34c101820900ae 0x55c0f480110002 0x3c52980250082)))) (q (q (q (w 0xe00080350006 0x18e433888d91061 0x83401788670e5a 0x13ac147824d000e) (w 0x1fac012853902da 0x4069800d10de 0x824265400b8022 0x400885b10406)) (q (w 0x20c44f58330801f 0x47408d896b00a2 0x1b8432288e10f26 0x3c1478265000e) (w 0x1fac004886f0016 0x4069800d1012 0x8ec1088025000a 0xa4a003c0110006))) (q (q (w 0x6f4423805b0582 0xa2c4108051036a 0x233c08a81050212 0x1914470864b0f06) (w 0x3c14782650dc2 0x8fc11d82110436 0x1c400287dd0ff2 0x406980890e3e)) (q (w 0x9400380030022 0x234419e80e08013 0xa3c12681e9108e 0x240b684eb109a) (w 0x143ee823b0422 0x2144044871f00e2 0xc008800101a6 0x1c15f8025000e)))))) (q (w 0xb52001c001006a 0x401a80030382 0xc04f80108007 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h80 h91 h92 h96 h103 h107 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have good : Claims4 f s1314553 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4094,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 Z1222 96),Z2342,(R u63 Z3269 63)⟩,⟨(R Z378 u16 16),(R u96 Z1540 96),(R u98 (R u82 Z2583 82) 98),Z3721⟩,⟨(R u80 Z710 80),Z1887,Z2753,Z3883⟩,⟨(R Z1021 u92 92),(R u34 Z2134 34),(R (R Z2961 u123 123) u125 125),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4115 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1277 91),Z2375,Z3434⟩,⟨(R Z509 u66 66),(R u34 Z1723 34),(R Z2642 u123 123),Z3764⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1942 98),Z2795,Z3911⟩,⟨Z1070,Z2224,Z3001,Z3998⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2430 u103 103) u107 107),Z3591⟩,⟨(R u80 Z598 80),Z1763,Z2679,Z3813⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,(R Z2880 u55 55),Z3931⟩,⟨(R u82 Z1121 82),Z2269,(R Z3093 u59 59),Z4024⟩⟩,⟨⟨⟨Z262,Z4154,Z262,Z262⟩,(R (R Z1497 u95 95) u125 125),(R u80 Z2479 80),Z3661⟩,⟨Z656,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z953,Z2067,(R Z2910 u128 128),Z3952⟩,⟨(R Z1177 u95 95),Z2313,(R Z3202 u61 61),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1226 96),Z2348,Z3318⟩,⟨(R u1 Z421 1),Z1546,Z2597,Z3735⟩,⟨(R u80 Z755 80),(R Z1901 u103 103),Z2767,Z3895⟩,⟨Z1043,(R u98 Z2152 98),Z2968,(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4119 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1299 18),Z2380,Z3496⟩,⟨Z521,(R u98 Z1732 98),Z2647,Z3786⟩,⟨(R u96 (R u80 Z819 80) 96),Z1955,Z2805,Z3915⟩,⟨(R u18 Z1082 18),Z2230,Z3013,Z4005⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4136,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1447,(R Z2457 u16 16),Z3596⟩,⟨Z624,Z1782,Z2690,Z3828⟩,⟨(R u82 Z906 82),Z2029,Z2886,Z3936⟩,⟨(R Z1150 u31 31),Z2281,(R (R Z3118 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4158,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1510,Z2511,Z3680⟩,⟨Z660,(R u98 Z1840 98),Z2730,Z3861⟩,⟨Z966,Z2077,Z2922,Z3957⟩,⟨Z1182,(R Z2325 u125 125),Z3223,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4107 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,Z2358,Z3335⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨(R Z776 u95 95),(R u34 Z1912 34),Z2781,Z3900⟩,⟨Z1053,(R u98 Z2160 98),Z2977,(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z146,(R Z4123 u107 107),Z146,Z146⟩,(R u82 Z1323 82),(R u63 Z2388 63),Z3536⟩,⟨(R u91 Z550 91),(R u98 Z1739 98),Z2655,Z3792⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z1983 u55 55),(R u127 Z2843 127),(R Z3919 u15 15)⟩,⟨(R u18 Z1095 18),Z2239,Z3071,Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1473 u31 31) u61 61),(R Z2461 u16 16),Z3633⟩,⟨Z628,(R u34 Z1810 34),Z2696,Z3832⟩,⟨(R u82 Z912 82),Z2053,Z2892,(R Z3940 u15 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2297 u61 61),(R (R Z3123 u92 92) u128 128),Z4032⟩⟩,⟨⟨⟨Z310,Z4162,Z310,Z310⟩,(R u96 Z1528 96),Z2537,Z3686⟩,⟨Z666,Z1854,Z2738,Z3868⟩,⟨(R u18 Z981 18),Z2096,(R (R Z2935 u59 59) u61 61),(R Z3961 u15 15)⟩,⟨Z1201,Z2329,(R (R Z3227 u125 125) u128 128),(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4111 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1264 91),Z2365,Z3378⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1689 65) 98),Z2627,Z3760⟩,⟨(R u80 Z808 80),(R u34 Z1924 34),Z2788,(R Z3906 u103 103)⟩,⟨Z1063,(R Z2193 u59 59),Z2994,Z3986⟩⟩,⟨⟨⟨Z187,Z4128,Z187,Z187⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),(R u63 Z2399 63),Z3542⟩,⟨(R Z588 u16 16),Z1746,Z2670,Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),Z2014,Z2859,Z3927⟩,⟨(R u82 Z1113 82),Z2261,Z3088,Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4148,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1490,(R u80 Z2468 80),Z3641⟩,⟨Z651,(R u98 Z1826 98),Z2706,Z3839⟩,⟨(R Z938 u27 27),(R Z2059 u103 103),Z2904,Z3948⟩,⟨Z1162,Z2304,(R Z3198 u61 61),(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R Z348 u103 103),Z4166,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1535,(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨Z671,Z1868,(R Z2748 u125 125),Z3878⟩,⟨(R u82 Z999 82),Z2117,Z2948,(R Z3967 u15 15)⟩,⟨Z1215,Z2333,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1223 96),Z2343,(R u63 Z3270 63)⟩,⟨(R u80 Z388 80),(R u96 Z1541 96),(R u98 (R u82 Z2586 82) 98),Z3722⟩,⟨Z722,Z1888,Z2755,Z3884⟩,⟨Z1023,(R u98 Z2145 98),(R (R Z2964 u123 123) u125 125),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4116 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1280,Z2377,Z3458⟩,⟨(R Z510 u66 66),(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3765⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1943 98),Z2799,Z3912⟩,⟨Z1072,Z2226,Z3003,Z3999⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1410,Z2435,Z3593⟩,⟨(R u80 Z604 80),Z1764,Z2680,Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,(R Z2881 u55 55),Z3933⟩,⟨Z1126,(R Z2271 u107 107),(R Z3094 u59 59),Z4025⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4155,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1499 u95 95) u125 125),(R Z2482 u128 128),Z3665⟩,⟨Z657,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨(R u91 Z960 91),Z2068,(R Z2911 u128 128),Z3954⟩,⟨(R Z1179 u95 95),Z2317,Z3220,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4103 u103 103) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1227,Z2349,Z3325⟩,⟨Z429,Z1551,Z2610,Z3737⟩,⟨(R u80 Z757 80),Z1905,Z2768,Z3896⟩,⟨Z1044,(R u98 Z2154 98),Z2969,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4120 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1303 18),Z2381,Z3503⟩,⟨(R u91 Z541 91),(R u98 Z1735 98),Z2652,Z3787⟩,⟨(R u96 (R u80 Z820 80) 96),Z1959,(R u127 Z2834 127),Z3916⟩,⟨(R u18 Z1083 18),Z2231,Z3015,Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4137,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1469 u31 31) u61 61),(R Z2458 u16 16),Z3613⟩,⟨Z625,(R (R Z1794 u103 103) u107 107),Z2691,Z3829⟩,⟨(R u82 Z907 82),Z2030,Z2888,Z3937⟩,⟨(R (R Z1151 u31 31) u55 55),Z2283,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4159,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1519,Z2512,Z3682⟩,⟨Z663,(R u98 Z1841 98),Z2732,Z3862⟩,⟨(R u18 Z972 18),Z2080,Z2932,Z3958⟩,⟨Z1186,(R Z2326 u125 125),(R (R Z3224 u125 125) u128 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4108 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1242,Z2359,Z3337⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3756⟩,⟨(R u80 Z804 80),(R u34 Z1916 34),Z2782,Z3902⟩,⟨Z1057,(R u98 Z2163 98),Z2978,(R Z3980 u15 15)⟩⟩,⟨⟨⟨Z158,Z4124,Z158,Z158⟩,(R u82 Z1332 82),(R u63 Z2390 63),Z3538⟩,⟨(R u91 Z555 91),(R u98 Z1740 98),Z2656,Z3794⟩,⟨(R u80 Z825 80),(R Z1984 u55 55),(R u127 Z2847 127),Z3921⟩,⟨(R u82 Z1103 82),Z2240,Z3082,Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4142,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1478,Z2462,Z3635⟩,⟨Z637,(R u34 Z1813 34),Z2697,Z3833⟩,⟨(R u82 Z914 82),Z2054,Z2897,Z3942⟩,⟨Z1156,(R Z2299 u61 61),Z3177,Z4033⟩⟩,⟨⟨⟨Z329,Z4163,Z329,Z329⟩,(R u96 Z1529 96),Z2538,Z3688⟩,⟨Z667,Z1855,Z2739,Z3873⟩,⟨(R u18 Z983 18),Z2109,(R (R Z2938 u59 59) u61 61),(R Z3962 u15 15)⟩,⟨(R u96 Z1210 96),Z2330,(R Z3229 u128 128),(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4112 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1265 91),Z2367,Z3397⟩,⟨Z455,(R u98 (R u65 Z1692 65) 98),Z2630,Z3761⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1932 98),Z2789,(R Z3907 u107 107)⟩,⟨Z1064,(R Z2195 u59 59),Z2995,Z3992⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4129,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u127 Z2411 127),Z3543⟩,⟨(R Z590 u16 16),Z1751,Z2671,Z3805⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,Z2874,(R Z3928 u103 103)⟩,⟨(R u82 Z1115 82),Z2265,Z3089,Z4021⟩⟩,⟨⟨⟨Z244,Z4150,Z244,Z244⟩,(R Z1494 u95 95),(R u80 Z2470 80),Z3644⟩,⟨Z652,(R u98 Z1827 98),Z2710,Z3840⟩,⟨(R u91 Z948 91),(R Z2060 u103 103),(R Z2906 u128 128),(R Z3949 u103 103)⟩,⟨Z1167,Z2306,(R Z3199 u61 61),Z4055⟩⟩,⟨⟨⟨(R Z352 u103 103),Z4167,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1536,(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨(R Z694 u16 16),Z1874,(R Z2750 u125 125),Z3880⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z2958,(R Z3968 u15 15)⟩,⟨(R u96 Z1216 96),Z2336,(R u63 Z3265 63),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2344,(R u63 Z3272 63)⟩,⟨Z402,(R u96 Z1542 96),(R u98 (R u82 Z2587 82) 98),Z3724⟩,⟨(R u80 Z751 80),Z1898,Z2757,Z3885⟩,⟨Z1025,(R u98 Z2148 98),Z2965,(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4117 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1286,Z2378,Z3488⟩,⟨Z512,(R u98 Z1730 98),(R Z2645 u123 123),Z3773⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1948 98),Z2802,Z3913⟩,⟨Z1074,Z2228,Z3004,Z4000⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4134,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1414,Z2446,Z3594⟩,⟨(R Z615 u92 92),Z1766,Z2681,Z3826⟩,⟨(R u82 Z901 82),Z2027,(R Z2883 u55 55),Z3934⟩,⟨Z1129,(R Z2273 u107 107),(R Z3096 u59 59),Z4026⟩⟩,⟨⟨⟨Z276,Z4156,Z276,Z276⟩,Z1500,Z2488,Z3668⟩,⟨Z658,(R u98 Z1838 98),Z2727,Z3858⟩,⟨(R u91 Z961 91),Z2070,Z2912,Z3955⟩,⟨(R Z1180 u95 95),(R Z2323 u125 125),Z3221,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4104 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1228 96),Z2356,Z3327⟩,⟨(R u65 Z434 65),(R u96 (R u80 Z1646 80) 96),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨(R u80 Z759 80),(R u34 Z1910 34),Z2778,(R Z3897 u15 15)⟩,⟨Z1051,(R u98 Z2157 98),Z2971,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4121 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1319 82),Z2382,Z3505⟩,⟨(R u91 Z544 91),(R u98 Z1736 98),Z2653,Z3789⟩,⟨(R u80 Z821 80),(R Z1979 u55 55),(R u127 Z2837 127),Z3917⟩,⟨(R u18 Z1087 18),Z2233,Z3016,Z4008⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4138,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1470 u31 31) u61 61),(R Z2459 u16 16),Z3620⟩,⟨Z626,Z1799,Z2692,Z3830⟩,⟨(R u82 Z909 82),Z2031,Z2889,Z3938⟩,⟨(R (R Z1153 u31 31) u55 55),Z2285,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,Z1520,Z2513,Z3683⟩,⟨Z664,Z1850,Z2733,Z3863⟩,⟨(R u18 Z973 18),Z2083,(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨Z1192,(R Z2327 u125 125),(R (R Z3225 u125 125) u128 128),(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4109 u103 103),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1254,Z2361,Z3339⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),Z2621,Z3758⟩,⟨(R u96 (R u80 Z806 80) 96),(R u34 Z1917 34),Z2783,Z3904⟩,⟨Z1058,Z2172,Z2990,Z3981⟩⟩,⟨⟨⟨Z159,Z4126,Z159,Z159⟩,(R Z1337 u92 92),(R u63 Z2394 63),Z3539⟩,⟨(R Z560 u107 107),(R u98 Z1742 98),Z2664,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,(R u127 Z2850 127),Z3922⟩,⟨(R u82 Z1107 82),Z2242,Z3083,Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1479,(R u80 Z2465 80),Z3637⟩,⟨Z646,(R u34 Z1815 34),Z2699,Z3835⟩,⟨(R u82 (R Z916 u66 66) 82),Z2056,Z2898,Z3943⟩,⟨Z1158,(R Z2300 u61 61),Z3192,Z4052⟩⟩,⟨⟨⟨Z340,Z4164,Z340,Z340⟩,(R u96 Z1530 96),Z2539,Z3697⟩,⟨Z668,Z1866,Z2745,Z3874⟩,⟨(R u18 Z985 18),(R Z2112 u107 107),Z2946,(R Z3963 u15 15)⟩,⟨Z1212,Z2331,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4113 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1273 91),Z2369,Z3399⟩,⟨Z460,(R u98 (R u65 Z1694 65) 98),Z2633,Z3762⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1936 98),Z2793,Z3908⟩,⟨Z1065,(R Z2196 u59 59),Z2997,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u127 Z2418 127),Z3587⟩,⟨(R u80 Z592 80),Z1752,Z2673,Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),Z2017,Z2876,(R Z3929 u107 107)⟩,⟨(R u82 Z1119 82),Z2266,Z3091,(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z249,Z4152,Z249,Z249⟩,(R (R Z1495 u95 95) u125 125),(R u80 Z2474 80),Z3651⟩,⟨Z653,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨(R u91 Z951 91),Z2064,(R Z2907 u128 128),(R Z3950 u107 107)⟩,⟨Z1168,Z2309,(R Z3200 u61 61),Z4056⟩⟩,⟨⟨Z353,(R u96 Z1538 96),(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨(R Z695 u16 16),Z1877,(R Z2751 u125 125),Z3881⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),(R (R Z2959 u123 123) u125 125),(R (R Z3969 u15 15) u103 103)⟩,⟨(R u96 Z1217 96),Z2339,(R u63 Z3266 63),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1225 96),Z2345,Z3317⟩,⟨(R u1 Z417 1),Z1545,Z2594,Z3733⟩,⟨(R u80 Z754 80),(R Z1900 u103 103),Z2762,Z3886⟩,⟨Z1038,(R u98 Z2151 98),Z2966,(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4118 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,Z2379,Z3495⟩,⟨Z516,(R u98 Z1731 98),(R Z2646 u123 123),Z3784⟩,⟨(R u80 Z818 80),(R u98 Z1950 98),Z2804,Z3914⟩,⟨(R u18 Z1077 18),Z2229,Z3010,Z4004⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1415 u27 27) u32 32),Z2456,Z3595⟩,⟨Z618,Z1770,Z2682,Z3827⟩,⟨(R u82 Z903 82),Z2028,(R Z2884 u55 55),Z3935⟩,⟨Z1135,Z2276,Z3111,Z4027⟩⟩,⟨⟨⟨Z281,Z4157,Z281,Z281⟩,Z1508,Z2499,Z3670⟩,⟨Z659,(R u98 Z1839 98),Z2729,Z3860⟩,⟨(R u91 Z963 91),Z2076,Z2920,Z3956⟩,⟨(R Z1181 u95 95),Z2324,Z3222,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4105 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1231,Z2357,Z3328⟩,⟨(R u65 Z443 65),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z768,(R u34 Z1911 34),Z2779,Z3899⟩,⟨Z1052,(R u98 Z2158 98),Z2975,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4122 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1322 82),(R u63 Z2385 63),Z3524⟩,⟨(R u91 Z546 91),(R u98 Z1737 98),Z2654,Z3791⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z1982 u55 55),(R u127 Z2841 127),Z3918⟩,⟨(R u18 Z1089 18),Z2235,Z3017,Z4010⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4139,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1471 u31 31) u61 61),(R Z2460 u16 16),Z3632⟩,⟨Z627,(R u34 Z1801 34),Z2693,Z3831⟩,⟨(R u82 Z910 82),Z2051,Z2891,Z3939⟩,⟨(R (R Z1154 u31 31) u55 55),Z2287,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨Z303,Z4161,Z303,Z303⟩,(R u96 Z1527 96),Z2525,Z3684⟩,⟨Z665,Z1852,Z2736,Z3866⟩,⟨(R u18 Z974 18),Z2089,(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨Z1198,(R Z2328 u125 125),(R (R Z3226 u125 125) u128 128),(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4110 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1262 91),Z2363,Z3341⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),Z2624,Z3759⟩,⟨(R u80 Z807 80),(R u34 Z1922 34),Z2787,Z3905⟩,⟨Z1059,(R Z2191 u59 59),Z2992,Z3982⟩⟩,⟨⟨⟨Z186,Z4127,Z186,Z186⟩,(R u91 Z1381 91),(R u63 Z2396 63),Z3540⟩,⟨Z565,(R u98 (R Z1745 u66 66) 98),Z2665,Z3801⟩,⟨(R u18 (R u1 Z836 1) 18),Z2013,(R Z2855 u103 103),Z3924⟩,⟨(R u82 Z1109 82),Z2243,Z3086,Z4018⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1481,Z2466,Z3639⟩,⟨Z648,Z1824,Z2700,Z3837⟩,⟨Z917,Z2057,Z2901,Z3945⟩,⟨Z1159,(R Z2302 u61 61),Z3194,(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z347,Z4165,Z347,Z347⟩,Z1533,(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨Z670,Z1867,(R Z2747 u125 125),Z3875⟩,⟨(R u82 Z997 82),(R Z2114 u107 107),Z2947,(R Z3965 u15 15)⟩,⟨(R u96 Z1213 96),Z2332,(R u127 Z3260 127),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4114 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z1274 91),Z2374,Z3403⟩,⟨Z472,(R u98 (R u65 Z1695 65) 98),(R Z2641 u123 123),Z3763⟩,⟨(R u80 Z812 80),(R u98 Z1937 98),Z2794,Z3909⟩,⟨Z1069,Z2223,Z2998,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u127 Z2424 127),Z3589⟩,⟨(R u80 Z596 80),Z1754,Z2678,Z3810⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,Z2877,Z3930⟩,⟨(R u82 Z1120 82),Z2268,(R Z3092 u59 59),(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z261,Z4153,Z261,Z261⟩,(R (R Z1496 u95 95) u125 125),(R u80 Z2476 80),Z3654⟩,⟨Z654,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨(R u91 Z952 91),Z2065,(R Z2909 u128 128),Z3951⟩,⟨(R Z1176 u95 95),Z2311,(R Z3201 u61 61),Z4058⟩⟩,⟨⟨(R Z377 u16 16),(R u96 Z1539 96),(R u98 (R u82 Z2577 82) 98),Z3719⟩,⟨(R u80 Z701 80),Z1886,(R Z2752 u125 125),Z3882⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),(R (R Z2960 u123 123) u125 125),(R (R Z3970 u15 15) u107 107)⟩,⟨Z1218,Z2341,(R u63 Z3267 63),Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

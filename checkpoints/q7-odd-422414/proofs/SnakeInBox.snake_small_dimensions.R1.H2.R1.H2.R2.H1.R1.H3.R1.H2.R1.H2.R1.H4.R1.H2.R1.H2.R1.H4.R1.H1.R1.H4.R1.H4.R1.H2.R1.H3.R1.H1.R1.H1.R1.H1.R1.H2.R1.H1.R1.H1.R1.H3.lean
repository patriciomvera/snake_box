import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1966436 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136352327729216) (lf 286727) (lf 286727)) (lf 1908905) (lf 14832771277) (lf 66527500640313)) (node (node (lf 95118293049483) (lf 136354877866086) (lf 95118293049483) (lf 95118293049483)) (lf 1080969475363537064) (lf 118761350283414) (lf 3342667)) (node (lf 100615582834823) (lf 66524279136297) (lf 1892455) (lf 131951596797976)) (node (lf 17044175241230) (lf 1663171) (lf 132507057873101) (lf 16107044899))) (node (node (node (lf 4764852231) (lf 16241279043) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 53331750412361) (lf 68726792364093)) (node (lf 43432789794823) (lf 100617462112403) (lf 51133398278219) (lf 3244397)) (node (lf 101715631349897) (lf 106115288703129) (lf 66528037642343) (lf 10469810204)) (node (lf 1859747) (lf 1026937276964864194) (lf 7584153680) (lf 11677769774))) (node (node (node (lf 84122371432583) (lf 786522) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 12470404363979179180050) (lf 3260675)) (node (lf 1204243) (lf 7852204085) (lf 53332555702301) (lf 102264245534736)) (node (lf 50031738740763) (lf 32989308665882) (lf 132506789159081) (lf 737310)) (node (lf 1876149) (lf 14027399367) (lf 134156727894194) (lf 15369420854))) (node (node (node (lf 5033385995) (lf 16912449632) (lf 5033385995) (lf 5033385995)) (lf 11745468561) (lf 14832836821) (lf 3326251)) (node (lf 14161436819) (lf 30790016876566) (lf 106993846205060452603936802) (lf 10200793112)) (node (lf 121506840682651) (lf 68723839311917) (lf 129207851638955) (lf 12885426211)) (node (lf 127005338427527) (lf 99740291179273090748661770) (lf 136905641320629) (lf 128655343566906)))) (node (node (node (node (lf 1204359) (lf 737347) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 15906480269) (lf 66527433523256)) (node (node (lf 112711552966797) (lf 136355146301546) (lf 112711552966797) (lf 112711552966797)) (lf 1080969475229286544) (lf 66526963769417) (lf 3162451)) (node (lf 12282159239) (lf 35737953443865) (lf 57181517660230) (lf 10469228572)) (node (lf 106113677861009) (lf 827465) (lf 130307900154029) (lf 16643981347))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 62127843434513) (lf 68726725247036)) (node (lf 96216999387275) (lf 102816619585683) (lf 50583642456138) (lf 3309941)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 66528037642313) (lf 133051376877596)) (node (lf 827433) (lf 12027628456416746422278) (lf 1990771) (lf 131953073193006))) (node (node (node (lf 92919001391241) (lf 15704342618) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 1089987672217763986) (lf 3293449)) (node (lf 5570224147) (lf 16443154611) (lf 139103053652125) (lf 9664315408)) (node (lf 85232590957988797898440714) (lf 12550815914) (lf 9150634525732254580904) (lf 15435874334)) (node (lf 56628003282983) (lf 14564335817) (lf 2007157) (lf 133053121708086))) (node (node (node (lf 11476770955) (lf 15705350250) (lf 11476770955) (lf 11476770955)) (lf 16174669993) (lf 14832803989) (lf 3277117)) (node (lf 117110136316053) (lf 101717107859607) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 121506840682645) (lf 1581121) (lf 129207784521898) (lf 1335374)) (node (lf 8486285992611741450374) (lf 128656485138570) (lf 139104933028053) (lf 138550948364346)))) (node (node (node (node (lf 1335435) (lf 1876035) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 44535523106831) (lf 136904835801273)) (node (node (lf 17043571204107) (lf 138554572243056) (lf 17043571204107) (lf 17043571204107)) (lf 32439284424723) (lf 16711885013) (lf 3342681)) (node (lf 396347555212083208) (lf 101717107974297) (lf 128108608643271) (lf 100066027552796)) (node (lf 105563922038928) (lf 1679555) (lf 9298240007368016167084) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 827470) (lf 10134610055) (lf 10134610055)) (lf 8633859947400709554314) (lf 101553901283135817486237712) (lf 16980541660)) (node (lf 95667176464518) (lf 6863008549520194945170) (lf 1810525) (lf 3219847)) (node (lf 17044376608787) (lf 9150449853405433594024) (lf 136905372803303) (lf 1335326)) (node (lf 1384611) (lf 15503777927) (lf 63779392733234) (lf 102266795671606))) (node (node (node (lf 900812294115631238) (lf 16912449626) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154460686) (lf 7852433491) (lf 3244315)) (node (lf 10134659219) (lf 1098979476296319124) (lf 138553297830044) (lf 15369109520)) (node (lf 102265051635858) (lf 35738222026805) (lf 59930564976683) (lf 16643981342)) (node (lf 100617059377319) (lf 15638012041) (lf 68727329415253) (lf 12482797626))) (node (node (node (lf 13624270987) (lf 16242221170) (lf 13624270987) (lf 13624270987)) (lf 12953428113) (lf 14564352151) (lf 3227973)) (node (lf 17044108140563) (lf 101167352037526) (lf 827491) (lf 13087473688)) (node (lf 990879889489084556) (lf 532536) (lf 68726792478797) (lf 1335392)) (node (lf 7046766631) (lf 7315529805) (lf 9298276040563618513076) (lf 12885639232)))) (node (node (node (node (lf 873787397950750854) (lf 15704342595) (lf 873787397950750854) (lf 873787397950750854)) (lf 90068884532266470469812234) (lf 43985767284750) (lf 136904768684216)) (node (lf 25840603750411) (lf 92484965266054652776169490) (lf 16711884953) (lf 3342691)) (node (lf 101715631349911) (lf 136902151184567) (lf 127558852821158) (lf 13087506460)) (node (lf 811043) (lf 1876169) (lf 1974385) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 16107044942) (lf 13356032135) (lf 13356032135)) (lf 3020251149) (lf 131955422724240) (lf 3187075)) (node (lf 88520417992841) (lf 3825639475) (lf 53332555816989) (lf 9663963152)) (node (lf 32437673615379) (lf 33539064487963) (lf 136904835915945) (lf 12885426206)) (node (lf 1482921) (lf 7047028807) (lf 134706483716275) (lf 12214452278))) (node (node (node (lf 1812062219) (lf 15704342624) (lf 1812062219) (lf 1812062219)) (lf 11745452175) (lf 14564368595) (lf 3309861)) (node (lf 12013723795) (lf 30239992635415) (lf 6510313552) (lf 133050571571216)) (node (lf 51131384569883) (lf 68723570860085) (lf 58830449360938) (lf 12214255651)) (node (lf 127005875314855) (lf 58829979639883) (lf 112434676543674628493180980) (lf 12483035194))) (node (node (node (lf 7453250302387237781643) (lf 16913309820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174817449) (lf 1728711) (lf 3211591)) (node (lf 30238650327047) (lf 66524279136309) (lf 1876195) (lf 10201374744)) (node (lf 17044175241230) (lf 614467) (lf 110016382146554406048989228) (lf 15435874339)) (node (lf 11342766217) (lf 14027432139) (lf 2039929) (lf 126456722931776))))) (node (node (node (node (node (lf 286739) (lf 138551351017536) (lf 286739) (lf 286739)) (lf 12416524425) (lf 15906513101) (lf 66528238960728)) (node (node (lf 112711552835723) (lf 138553901154406) (lf 112711552835723) (lf 112711552835723)) (lf 1080959579624636560) (lf 1777753) (lf 3211601)) (node (lf 10268893319) (lf 66524279136281) (lf 57731273482311) (lf 133051108442136)) (node (lf 88521223381137) (lf 1728707) (lf 132507057873069) (lf 16107462768))) (node (node (node (lf 2617434119) (lf 16241942642) (lf 2617434119) (lf 2617434119)) (lf 129205167038635) (lf 62127843434569) (lf 68727262249052)) (node (lf 43433863536647) (lf 133602945179827) (lf 51133398278171) (lf 3309933)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 62129454243913) (lf 126454307012636)) (node (lf 335907) (lf 1630279) (lf 16175177961) (lf 15369355310))) (node (node (node (lf 92919001325703) (lf 827482) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 12470512450370236071954) (lf 3293443)) (node (lf 1543675923) (lf 7852236853) (lf 68725987057693) (lf 105562780467216)) (node (lf 50031738707987) (lf 32989308600346) (lf 136904835670185) (lf 786462)) (node (lf 1026919682631073954) (lf 14564270279) (lf 134156727763122) (lf 126456051843126))) (node (node (node (lf 5033517067) (lf 15435874405) (lf 5033517067) (lf 5033517067)) (lf 16174669997) (lf 16443449557) (lf 3162419)) (node (lf 86321931657363) (lf 30239925518358) (lf 106994141352965631956762658) (lf 10200834072)) (node (lf 86322065875085) (lf 68723839311901) (lf 129758144512202) (lf 12886237248)) (node (lf 127005875298439) (lf 99740291233316286277107722) (lf 139104664576213) (lf 131953878499386)))) (node (node (node (node (lf 1335431) (lf 1597530) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 8707854109071898132620) (lf 136905641238745)) (node (node (lf 774704907479523466) (lf 138554169589866) (lf 774704907479523466) (lf 774704907479523466)) (lf 1466419) (lf 53332287234073) (lf 3277139)) (node (lf 819738705199775878) (lf 66524816023593) (lf 57181517660198) (lf 10469269532)) (node (lf 88521156264080) (lf 827469) (lf 139104396091597) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (lf 129204361715851) (lf 62128917192781) (lf 139104664527069)) (node (lf 96216999387271) (lf 133603213631667) (lf 50583642456090) (lf 3342709)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 66528037642281) (lf 136349911810076)) (node (lf 827437) (lf 12027736542807803314182) (lf 64329148555347) (lf 133052584837166))) (node (node (node (lf 110511187435657) (lf 16107044954) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 1744981) (lf 3326217)) (node (lf 3422773267) (lf 12416622741) (lf 138553297895628) (lf 9664413712)) (node (lf 102814874558611) (lf 12550815898) (lf 9150666052578913616040) (lf 15704342558)) (node (lf 30239724199943) (lf 15638077641) (lf 68727597867123) (lf 136351656640566))) (node (node (node (lf 13624254603) (lf 16107044965) (lf 13624254603) (lf 13624254603)) (lf 12953444497) (lf 16443416725) (lf 3350935)) (node (lf 954862087250813074) (lf 100617327796375) (lf 8929260084949279064226) (lf 102264782405656)) (node (lf 720662262378037388) (lf 4362567736) (lf 1941613) (lf 737315)) (node (lf 8486322021408760414342) (lf 1679437) (lf 139104933028021) (lf 12885450816)))) (node (node (node (node (lf 1597579) (lf 1876163) (lf 1597579) (lf 1597579)) (lf 58827026554891) (lf 43435743043599) (lf 136905574121688)) (node (node (lf 25840603766799) (lf 136355683172466) (lf 25840603766799) (lf 25840603766799)) (lf 63225878470707) (lf 14564368537) (lf 3244381)) (node (lf 88520954929301) (lf 136901614297269) (lf 128108608413863) (lf 102265050841116)) (node (lf 319523) (lf 1745091) (lf 8855504637150434525356) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 1876046) (lf 11208351879) (lf 11208351879)) (lf 8633913990596238000266) (lf 132505178546321) (lf 16980476124)) (node (lf 1187857) (lf 8929043885775664726162) (lf 53332555817045) (lf 83572547584016)) (node (lf 32437673631771) (lf 9150418326558640242840) (lf 132506789404873) (lf 11677319198)) (node (lf 1417379) (lf 1035937878814244998) (lf 63779392602162) (lf 105565330604086))) (node (node (node (lf 900812294652502150) (lf 827488) (lf 900812294652502150) (lf 900812294652502150)) (lf 3154427918) (lf 6241853525) (lf 3178789)) (node (lf 10403094675) (lf 1499191) (lf 53332555800657) (lf 126453501706256)) (node (lf 102265051635850) (lf 35738222026797) (lf 59380809351242) (lf 16912449566)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 68727597867093) (lf 13087752250))) (node (node (node (lf 11476885643) (lf 16643981413) (lf 11476885643) (lf 11476885643)) (lf 16174817453) (lf 1777863) (lf 3260741)) (node (lf 17044108140551) (lf 100617260679318) (lf 860261) (lf 10201186328)) (node (lf 990878240020267148) (lf 12953526433) (lf 68726792478765) (lf 827427)) (node (lf 7046897705) (lf 5436448781) (lf 9150688575524852891828) (lf 12885688384)))) (node (node (node (node (lf 2617319431) (lf 15705071722) (lf 2617319431) (lf 2617319431)) (lf 102816082665643) (lf 43435675926542) (lf 2072701)) (node (lf 43432789794827) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3211625)) (node (lf 101715631349909) (lf 101717107875993) (lf 127558852591782) (lf 10469621788)) (node (lf 1368227) (lf 1745101) (lf 62129655578704) (lf 11677581358))) (node (node (node (lf 7305658333200028598407) (lf 16241279054) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 1728595) (lf 3195139)) (node (lf 10805715081) (lf 4094074931) (lf 68725718605853) (lf 10939924496)) (node (lf 50029859659795) (lf 33539064422427) (lf 128108608430249) (lf 548894)) (node (lf 1876137) (lf 5973352521) (lf 134706483585203) (lf 12214550582))) (node (node (node (lf 2885804043) (lf 16107044960) (lf 2885804043) (lf 2885804043)) (lf 11745419407) (lf 14832804051) (lf 3326245)) (node (lf 14161207443) (lf 252231819058266134) (lf 6510280784) (lf 136349106503696)) (node (lf 414364153013288980) (lf 68723570860077) (lf 130307900334283) (lf 12215148598)) (node (lf 127004935774343) (lf 50033081278475) (lf 112434676557187076642734132) (lf 12483076154))) (node (node (node (lf 1155085) (lf 128658296356966) (lf 1155085) (lf 1155085)) (lf 16174620817) (lf 1728663) (lf 3342663)) (node (lf 10256632912558071889926) (lf 35737953558569) (lf 1908965) (lf 15369175064)) (node (lf 2080587798) (lf 680003) (lf 110016824868412175078228012) (lf 15436374118)) (node (lf 15637749927) (lf 14832738507) (lf 66528306077785) (lf 128655746220096))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 639043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 15906611405) (lf 66528238960696)) (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 1080969475363537040) (lf 66526963769429) (lf 3244369)) (node (lf 12282175639) (lf 35737953542169) (lf 57731273482279) (lf 136349643374616)) (node (lf 106113677893785) (lf 1859779) (lf 139104127639757) (lf 16241279011))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 129204227498123) (lf 62128917192783) (lf 68727262249020)) (node (lf 43433863667727) (lf 133603213615283) (lf 51133398212635) (lf 3285391)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 66527500755017) (lf 128653330300956)) (node (lf 368675) (lf 56630151028807) (lf 16175177937) (lf 126455514972206))) (node (node (node (lf 110511187370119) (lf 1876058) (lf 110511187370119) (lf 110511187370119)) (lf 1417357) (lf 16309199059) (lf 3326211)) (node (lf 1812127763) (lf 12416622771) (lf 105181121517887267174711324) (lf 9664225296)) (node (lf 50031738707979) (lf 32438948806682) (lf 9150666052579048063144) (lf 827422)) (node (lf 1368103) (lf 15638012103) (lf 1099011914909499570) (lf 128655075131446))) (node (node (node (lf 9597722763) (lf 15436914790) (lf 9597722763) (lf 9597722763)) (lf 12953444521) (lf 14564368533) (lf 3277107)) (node (lf 99516339658901) (lf 101717107957927) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 121506572230805) (lf 68723570810909) (lf 129758144512170) (lf 1597603)) (node (lf 6715398561535624495238) (lf 129206375243915) (lf 139104664576181) (lf 133053390143546)))) (node (node (node (node (lf 1597575) (lf 786499) (lf 1597575) (lf 1597575)) (lf 58827026571307) (lf 44535523139655) (lf 136905641238713)) (node (node (lf 918828891648401546) (lf 133057014022256) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 66526963769369) (lf 3342675)) (node (lf 1253401) (lf 66524816023577) (lf 57181517430822) (lf 10940022812)) (node (lf 105563922071704) (lf 11953940565911115726914) (lf 139104396091565) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 737358) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 62128917192777) (lf 139104597410012)) (node (lf 79174434898054) (lf 133602945163411) (lf 50583642390554) (lf 3252619)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 108807456308923179341512744) (lf 138548935098396)) (node (lf 827445) (lf 15503794375) (lf 64329148424243) (lf 136351119769646))) (node (node (node (lf 110512261177481) (lf 16241279066) (lf 110512261177481) (lf 110512261177481)) (lf 25841342136334) (lf 5973385299) (lf 3244303)) (node (lf 5570256915) (lf 16443187381) (lf 121510263619740) (lf 9664462864)) (node (lf 102814874558603) (lf 12550750362) (lf 1925227) (lf 16107044894)) (node (lf 56628540203047) (lf 15638143177) (lf 66528306159701) (lf 138550679928886))) (node (node (node (lf 10403045515) (lf 16108003440) (lf 10403045515) (lf 10403045515)) (lf 16174817455) (lf 9003002018649834406036) (lf 3178821)) (node (lf 954862087519248530) (lf 101167352135846) (lf 8929278099347788546210) (lf 105563317338136)) (node (lf 8117288054694580748428) (lf 4362567736) (lf 68727060930667) (lf 1335386)) (node (lf 1384489) (lf 5436448843) (lf 136905641074869) (lf 13087801408)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 90067113590792198824411146) (lf 43985767317574) (lf 136905574121656)) (node (node (lf 43432789811215) (lf 138554706460786) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 16711885001) (lf 3318163)) (node (lf 101715094462613) (lf 106115288719529) (lf 127008828350631) (lf 105563585773596)) (node (lf 352291) (lf 1679561) (lf 9298226494919463764140) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 15435874382) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 114912656949392) (lf 139104597410012)) (node (lf 43981606076428) (lf 8929061900174174208146) (lf 53332555817037) (lf 85771570872336)) (node (lf 50029859676187) (lf 9150449853405299277976) (lf 132506789404841) (lf 12214255646)) (node (lf 1482915) (lf 1646665) (lf 63228495937586) (lf 12214362166))) (node (node (node (lf 900812294652559497) (lf 1876064) (lf 900812294652559497) (lf 900812294652559497)) (lf 25841342136334) (lf 7852466261) (lf 3227941)) (node (lf 12013707411) (lf 31339772796951) (lf 53332488683600) (lf 128652524994576)) (node (lf 102264984453258) (lf 35738222026781) (lf 59380809351210) (lf 11677319203)) (node (lf 127005338443943) (lf 1663051) (lf 68727597867061) (lf 12482887738))) (node (node (node (lf 13624369291) (lf 16644874360) (lf 13624369291) (lf 13624369291)) (lf 16174653585) (lf 1777815) (lf 3293509)) (node (lf 30238650343447) (lf 1515577) (lf 893029) (lf 10201284632)) (node (lf 990879889489035404) (lf 12953518240) (lf 68727060930637) (lf 1876003)) (node (lf 1384615) (lf 7315628109) (lf 9298262528114529304756) (lf 12885729344)))) (node (node (node (node (lf 4764803079) (lf 16107044931) (lf 4764803079) (lf 4764803079)) (lf 96218878664843) (lf 1712209) (lf 68727329366109)) (node (lf 43433863536651) (lf 92487031319405306755432466) (lf 136903761928345) (lf 3309929)) (node (lf 119307817394325) (lf 136901614297257) (lf 127008761233574) (lf 10469720092)) (node (lf 1400995) (lf 1876173) (lf 7584186472) (lf 11677679662))) (node (node (node (lf 1122313) (lf 16643981390) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 63228026200147) (lf 3219847)) (node (lf 114909770817673) (lf 7852171315) (lf 68725987057749) (lf 95667175669776)) (node (lf 32437673615371) (lf 32439015923739) (lf 136905372803273) (lf 1597470)) (node (lf 1482925) (lf 7047159881) (lf 133605898215603) (lf 12214599734))) (node (node (node (lf 5033287691) (lf 16241279072) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 16443416787) (lf 3162411)) (node (lf 12013756563) (lf 30790016974886) (lf 1859683) (lf 138548129792016)) (node (lf 414364153013288972) (lf 68723570860061) (lf 130307900334251) (lf 12482723875)) (node (lf 100617059360903) (lf 58829174300683) (lf 139104933028083) (lf 15369453626))) (node (node (node (lf 86321394720907) (lf 131956831289446) (lf 86321394720907) (lf 86321394720907)) (lf 16174817425) (lf 14161600663) (lf 3162443)) (node (lf 100615582834835) (lf 35737953558553) (lf 1941733) (lf 126454038577176)) (node (lf 2080587790) (lf 811075) (lf 110016824881924623227781164) (lf 15704342563)) (node (lf 1515689) (lf 15906480331) (lf 66528306077753) (lf 131954281152576))))) (node (node (node (node (node (lf 1138823) (lf 1597518) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 14832738445) (lf 66528238829624)) (node (node (lf 112710479126669) (lf 133056611369066) (lf 112710479126669) (lf 112710479126669)) (lf 1080969475363504272) (lf 53332287332377) (lf 3342673)) (node (lf 12282159251) (lf 66524816023605) (lf 57731273252903) (lf 138548666662936)) (node (lf 106113677893777) (lf 630857) (lf 139104127639725) (lf 16241680498))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 53331750412305) (lf 68727262117948)) (node (lf 81605370723237347941498886) (lf 133602810945683) (lf 50033349713947) (lf 3277173)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 66527500754985) (lf 131951865233436)) (node (lf 434211) (lf 56630151012359) (lf 132506990739664) (lf 128654538260526))) (node (node (node (lf 110512261111943) (lf 15435874394) (lf 110512261111943) (lf 110512261111943)) (lf 1941677) (lf 16309182611) (lf 3350935)) (node (lf 3422740499) (lf 12148170901) (lf 139103053717661) (lf 13087408144)) (node (lf 85231410240267290920763402) (lf 102816351084699) (lf 8855486620552901755048) (lf 1875998)) (node (lf 30239724216359) (lf 13490512009) (lf 133605831098546) (lf 131953610063926))) (node (node (node (lf 10403029131) (lf 15704342629) (lf 10403029131) (lf 10403029131)) (lf 11745435793) (lf 16443482325) (lf 3309875)) (node (lf 117108525703317) (lf 101717107957911) (lf 133606435250403) (lf 95667712540696)) (node (lf 88521223348365) (lf 95509714816837451367415836) (lf 129758144315562) (lf 639011)) (node (lf 8486322024707362447522) (lf 112163810721930) (lf 134706483601589) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 1597536) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 44535523139599) (lf 136905641107641)) (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 12691900403601361141784) (lf 3211609)) (node (lf 48932092846103) (lf 106115288719541) (lf 56631426072614) (lf 95667980976156)) (node (lf 105563922071696) (lf 1646787) (lf 139104127393965) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 786510) (lf 13355786375) (lf 13355786375)) (lf 6862972516324592599178) (lf 62128917192721) (lf 16980541676)) (node (lf 95667176464522) (lf 133603213598867) (lf 50033282596890) (lf 3187075)) (node (lf 1269787) (lf 7084382990303170461848) (lf 108807751488355205353373736) (lf 286750)) (node (lf 10773348927599370633250) (lf 13490512007) (lf 63779392733266) (lf 138550143057966))) (node (node (node (lf 756688309946753158) (lf 16643981402) (lf 756688309946753158) (lf 756688309946753158)) (lf 3154460710) (lf 6241820755) (lf 3211543)) (node (lf 5570453523) (lf 16443154581) (lf 138553297895580) (lf 9664503824)) (node (lf 85772310036618) (lf 102816283967642) (lf 59930565173323) (lf 16241279006)) (node (lf 56628003266567) (lf 14564270217) (lf 66528306159669) (lf 105565599039546))) (node (node (node (lf 11476787339) (lf 16241279077) (lf 11476787339) (lf 11476787339)) (lf 16174669969) (lf 1777875) (lf 3195205)) (node (lf 1237015) (lf 101167352135830) (lf 1876069) (lf 10201096216)) (node (lf 990879889489084564) (lf 532540) (lf 62129722712141) (lf 786467)) (node (lf 3825541159) (lf 6241755211) (lf 139104664330421) (lf 12885540928)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 90068884478223274941366282) (lf 43985767317518) (lf 136905573990584)) (node (node (lf 43433863553039) (lf 138555109113976) (lf 43433863553039) (lf 43433863553039)) (lf 63225878437907) (lf 14564270233) (lf 3309923)) (node (lf 88520954929289) (lf 106115288719513) (lf 127558852821190) (lf 10469531676)) (node (lf 417827) (lf 1745097) (lf 9298240007367613317292) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 15704342606) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 131955422757008) (lf 3162371)) (node (lf 43981606076424) (lf 1482805) (lf 68725987057755) (lf 9663922192)) (node (lf 50031738724379) (lf 1531963) (lf 136904835915977) (lf 12482723870)) (node (lf 1417385) (lf 5973286983) (lf 134706483716307) (lf 13087719478))) (node (node (node (lf 1138699) (lf 15435874400) (lf 1138699) (lf 1138699)) (lf 11745452199) (lf 5973385237) (lf 3260709)) (node (lf 10403111059) (lf 31339772698647) (lf 6510313560) (lf 131951059927056)) (node (lf 1286173) (lf 68723839311931) (lf 59380809154602) (lf 11678277678)) (node (lf 100616656707719) (lf 50033081294923) (lf 112434528969722038816768052) (lf 12482986042))) (node (node (node (lf 13624500363) (lf 16912449637) (lf 13624500363) (lf 13624500363)) (lf 12953395345) (lf 14564253847) (lf 3342661)) (node (lf 30238650327059) (lf 35737953558581) (lf 958565) (lf 10201333784)) (node (lf 17044242358287) (lf 581699) (lf 68727060930605) (lf 1876131)) (node (lf 12416524455) (lf 6241755149) (lf 9298276040562678857908) (lf 15369502784)))) (node (node (node (node (lf 1543626759) (lf 16107724912) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 53331750412365) (lf 68727329235005)) (node (lf 25840603750407) (lf 102816619602099) (lf 1117012018828214424) (lf 3178861)) (node (lf 101715094446217) (lf 136901614297241) (lf 1908841) (lf 10469769244)) (node (lf 1466531) (lf 1876181) (lf 7584186448) (lf 11677728814))) (node (node (node (lf 9740205152083657170950) (lf 16912449614) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417387) (lf 63228026183699) (lf 3227907)) (node (lf 7674566190327676371080) (lf 4094107701) (lf 68725987057741) (lf 100065222246416)) (node (lf 50029859659787) (lf 32989308665898) (lf 136905372803241) (lf 639006)) (node (lf 1876141) (lf 5973286921) (lf 134156727894226) (lf 12214640694))) (node (node (node (lf 2885902347) (lf 16643981408) (lf 2885902347) (lf 2885902347)) (lf 12953444525) (lf 14295916693) (lf 3309867)) (node (lf 14161240211) (lf 30790016974870) (lf 63229100089443) (lf 85772107743256)) (node (lf 88521223397525) (lf 68723839311925) (lf 130307900137643) (lf 12483584058)) (node (lf 127005875364007) (lf 58829979607051) (lf 136905641320661) (lf 126456320278586))) (node (node (node (lf 95117487743115) (lf 133056342933606) (lf 95117487743115) (lf 95117487743115)) (lf 864786797510852752) (lf 1630359) (lf 3293515)) (node (lf 10268893331) (lf 66524816023607) (lf 2007269) (lf 128653061865496)) (node (lf 2080555022) (lf 1630403) (lf 139104396091627) (lf 15704809578)) (node (lf 1384585) (lf 13758980237) (lf 66528305946681) (lf 133053792796736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x142244cc4250829 0xe8244dc37706fa 0x148442f489d8792 0x123437e489f90ae) (w 0x1c02451c5211143 0x2296447885b091a 0x1f9c453c14102f5 0x215a454c84f0ea2)) (q (w 0xd2a450c8811142 0x139c28b48ab825e 0x22be24b83a0915b 0x1b4a458c5210c05) (w 0x1ada459c87d085e 0x196245ac74d085e 0xe340d786750d2a 0x22e60fb82ee916f))) (q (q (w 0x8a41a448bb85e6 0x22fe0fd854a917b 0xe82460c3f91139 0x3742e348c38816) (w 0x19c435686a0918b 0x9722bdc38d0af6 0x8241a648c78452 0xbc2465c12f1193)) (q (w 0x1c9a466c10103ba 0x5f2467c84b0972 0x84412848d18282 0x2356399873711a7) (w 0x136c46bc6010b41 0xabc00c48d986e2 0x1abc33148db833e 0x6bc14d86530cc7)))) (q (q (q (w 0x237617f82dc8537 0x17da46fc35706d5 0xb402948e1859a 0xe41d681e891c7) (w 0x239e07a817e91cb 0x18ba474c2c50561 0x15fc2d348eb8486 0x23be0ef851891db)) (q (w 0x170a478c4990c31 0xc840e148f38bba 0x18f4347848e91eb 0x202c3b680188c7b) (w 0x1e3c41580188edb 0x1fb43b180189057 0x1dc440780188ec7 0x1f4c3af801891ef))) (q (q (w 0x23e612386328ebf 0x22ba47ac32711e9 0xbd417048af8926 0x54c007815091f7) (w 0x54e3bb801882a3 0x18b23bbc28b0681 0x6247ec4fd09fe 0xbca3adc7b70eb6)) (q (w 0x126430b47b783be 0x24060fd81c291ff 0x1ef43f982ff10bd 0x241612f81c29207) (w 0xd22483c66d0719 0x18ba484c19d033e 0x243627e890b89fe 0x70a484c90911ea))))) (q (q (q (q (w 0x24243c7c8790f1e 0x196a487c321064e 0x972323c1af0c8e 0xb9400c865b80da) (w 0x86c1a6834901ba 0x244e2ee86169223 0xd22482c2651209 0x17844804915847e)) (q (w 0x66c30b861909fe 0x13e427f85c09203 0xd2c0398348922f 0x246e11485669233) (w 0x159248ec5dd0b81 0x24143cf491f89ce 0x19ba3b8c77110aa 0x146a31ec38d0c7a))) (q (q (w 0x77c12e490583be 0xd5c1aa872c9243 0x24961b1836e9247 0x249e39483550fc9) (w 0x1472494c22704b9 0xd32495c37f070a 0x6232dc2270cb6 0x3b2496c7570f32)) (q (w 0x596069846902ca 0x1da640387690031 0x24be3a784df0e95 0x2102498c2c701d9) (w 0x16fa499c71f026a 0x7a249ac4f909fe 0xa7c1a441e98336 0x13ec27f8614926f)))) (q (q (q (w 0x3f415482ee9273 0x1d42b384ec9277 0x12ec420493d8026 0x165a49fc71f10c2) (w 0xd0a4a0c4fd0806 0xcca4a1c35d0422 0x79a4a2c1b7037a 0x13f42ca494783ee)) (q (w 0x252e162834a9293 0x194c4a6c6af0c6d 0x84c4a7c1af000a 0x147c3024951841a) (w 0x17362e6860692a7 0x1d424aac48d0c0d 0x84412a49578b96 0x255e4ab875292b3))) (q (q (w 0x18de31c86370009 0x1c12119c23f0465 0x79a31cc2fd05fe 0xbfc3ca41e78336) (w 0x73412a495b8f22 0x257e181895492bb 0x13ae0d084f909d5 0x15a24b0c3570fdd)) (q (w 0x15a24b1c07300ea 0xdc2037c06f00e2 0x15fc2b2496585fe 0x25a62e485b092cf) (w 0x18c24b5c20904b9 0x10bc2d0496d8b92 0x25c62bf862c92df 0x209a4b9c2ff0e71)))))) (q (q (q (q (q (w 0x17ca4bac7ed05fe 0x24c366497788c6 0x12c44b649798e86 0x25f6290888492f7) (w 0x155a4bfc2930681 0x172431749818422 0x16962d285929307 0x169a4c2c56b0c65)) (q (w 0x73416e49878a66 0x262e2b585a69313 0x1a224c6c4670c65 0x19f2344c66d0d5e) (w 0x172c41f467d8d5e 0x26462b68628931f 0x167a4c9c3031001 0x22e40f449958ada))) (q (q (w 0x266623083a0932f 0x17242e586131001 0x169c10085489337 0x26760db83348a93) (w 0x17d24cfc45b0741 0x26863098619059a 0xa1614381b70509 0xa1e3fc84df0ff5)) (q (w 0x151a4d1c2c5065d 0x26963098617040a 0x9724d3c2010c31 0x265c17949a98456) (w 0x1bc437280189357 0x144a6866c8dcb 0xa444a7466d871a 0x6c400c4291851a)))) (q (q (q (w 0xdd40fe83328363 0x253615582f28667 0x18b24d6c2ab069d 0x13e427449af88c6) (w 0x6ec02683a089d3 0x133c1cd84d0809b 0x134621784da899f 0x16fa4d8c2ab0695)) (q (w 0x125430949b388ce 0x81430b49b58a86 0x18c43d749b78c26 0x41c08480189373) (w 0x26f615585c69377 0x181a4dfc2a105dd 0x12dc25449c18b96 0xf5c1ed866c9387))) (q (q (w 0xf2c1e0851a938b 0x272627385be938f 0x17ca4e5c36306d9 0x16524e6c2c90b76) (w 0x17243014595880a 0x27462128416939f 0xdd24e9c56d0aa5 0x50425649d5830a)) (q (w 0x2766186837093af 0x276e1ec81350959 0x16562d382470b29 0x70a4eec3d90ab1) (w 0x7840ea8019043a 0x2786164834893bf 0x5ea4f1c09502f9 0x123430449e58266))))) (q (q (q (q (w 0x12dc25649e78a42 0x27ae0fa825c93d3 0x1a024f6c0a502f9 0x141f086450cd6) (w 0x27c615585c093df 0x27ce291842d0b35 0x70c4fac5830a95 0x27d24fbc5e70bbe)) (q (w 0xa8c17281c30c2e 0x27dc2df85c108b2 0x166a4fac1fb0742 0x1ea43cf89f7884a) (w 0x7ec0f289f50a66 0x1d5c28b851d0a3e 0x15ac27387990f46 0x27e625b862293eb))) (q (q (w 0x27ee2e485e30f5e 0xeb42df879f0742 0x1e6c3ce89f508f2 0x15a42b283e50ad6) (w 0x27d627387990f46 0x171c11685e70561 0x1d5c27389f50b7e 0x124c37349fd801e)) (q (w 0x27fe07780f50902 0x1b9c24683030221 0x4463c8873313fe 0x179c03c807f0385) (w 0x1fe2e385c30aba 0x1fc500c28b05bd 0x1af4024837512b6 0x1e8c3ab808f012a)))) (q (q (q (w 0x120408b817f0f22 0xf43cd81110926 0x27f41d9873313fe 0xf63cf87910f32) (w 0x170a03fc24711e9 0xcc4088c2cd058a 0xf4101805300fe 0xf62fc87a30eae)) (q (w 0x118c03fca010b85 0x1ccc08580f50902 0x1e443738303001e 0x80e09a817a822f) (w 0x280607388f58e1e 0x2804096818311e9 0x5b4233807e9403 0x45408c88f500fa))) (q (q (w 0x1fe3c88a0105ea 0x1af408ac09502fd 0x12044ff803d00fe 0x45c3c884930e66) (w 0x1e644fe83b30f3a 0x160c0e1403d8f36 0x185c4db89a5058a 0x1fe2ef85c30922)) (q (w 0x1eb208bc7a30eae 0xf64fe8117007a 0x45e39989ff02f5 0x1e4208cc4b909ad) (w 0xecc01e812f022e 0x1fa01ec9fd0f32 0x1e203fc5df1392 0x1af4047870f00fa))))))) (q (q (q (q (q (q (w 0x135c4f1817d0972 0x1e4c2df81410aba 0x1ccc24089b108c6 0x45e3cd879f0f3a) (w 0x45a0b6c22d1359 0x5ec07784810906 0x5b439987930282 0xf43cc83b30f3a)) (q (w 0x76429a8518822f 0x178c0e1859711eb 0x27d42df82250bce 0xe6c3d1875709ce) (w 0x272621084da935b 0x19ac25a8677071a 0x3c4002864509ae 0x120c24986e701e6))) (q (q (w 0x1d543cb80ef0902 0x1e6c399844b0f42 0x135a249c79f0f3a 0x124c0bd49fd891a) (w 0xecc08b812f0e66 0xf44d680570f32 0x136c21287a8807b 0x135c25b87af0afe)) (q (w 0x1d5c1a682b0822f 0x1ccc07788a68927 0x124c0b687930902 0x171c1d985e708c6) (w 0x156c3ce89f50b7e 0x3c01e807700ea 0x1e8c03f403d8f32 0x15741a7407f8eae)))) (q (q (q (w 0x1e4c09788db0b8e 0x1e744ff88a702f6 0x1e6401e87330766 0x236c121822e8927) (w 0x12024d6c5c70ad2 0x170c23189bb0766 0x139c2498791055a 0x1e6401e8019135a)) (q (w 0x1e6401e83e70eae 0x12dc4dc403d8736 0x26b618d82f08927 0x12dc26b49b983ae) (w 0x27fe18b837493eb 0x1e72249c4b10925 0x91c0e14a01822e 0xe44dc82f30546))) (q (q (w 0x120c24684810dce 0x1e8c3ab89bb1402 0x1e6c01e80070f32 0x9ec0e149b98f3e) (w 0x109c3d486bd0b06 0x124c15284d9084a 0x4a2249c7a30eae 0x124c15888e901d2)) (q (w 0x120401789fb0b86 0x120c24686e70206 0x1e743cf89b9022e 0xf4004856b0eae) (w 0x19dc1c6403d8f36 0x45e09386e681d3 0xf603f803d0f59 0x142203fc79907cd))))) (q (q (q (q (w 0x41437344938a42 0x26e620e84d88cef 0x8ba4ddc22d11b5 0x1e524fdc2b1001e) (w 0xb1430b4a0193b2 0x28161ae83409407 0x167a503c31d0c31 0x17243114a09884a)) (q (w 0x28363d785bf1417 0x1e8c4d2848309a9 0x1eb4290859a941f 0x1e6c2128a0f1423) (w 0x1e943d48a0d0b72 0x16042b587af096e 0x1e6401e83a10b0a 0x282c2e14a0d8f46))) (q (q (w 0x1ebc2b584b7141a 0x1e6401e83a10b0a 0xdc0f44a0b8f46 0x283e17682ef141b) (w 0x2832509c1410689 0x283617682ef0372 0x282e3ce8a0b0f3d 0xe40ec89bb13f5)) (q (w 0x17dc29c85170a32 0x171c2b482c90386 0x162450584e70b7e 0xf41d083fd0b0a) (w 0xf63cc87a30eae 0x27ee2c084450741 0x188c2e489a51421 0x10942c287af096e)))) (q (q (q (w 0x11bc3cd879d0742 0x15ac3cc87a3088a 0x282e3d487a5007a 0x176433a86950d51) (w 0x182421582c1071a 0x14844f9859b0c06 0x28560fe82f09423 0x1e644fd8a0b0f3d)) (q (w 0xbba505c03d0f46 0x7dc30c40db81b6 0x27da50bc5390a32 0x11e428b879b0a3e) (w 0x286e0ec85189433 0xa8c2e04a1d8a72 0x19c41c64a1f8bc2 0x139c2b58a188ce3))) (q (q (w 0x1e7c01e87a91416 0x145c45f851c9417 0x28662988612917f 0x1e643d189fb1415) (w 0x1774316403d807a 0x8241ea856693f7 0x183e30782ee9417 0x2752510c3a30901)) (q (w 0x12dc26c4a238656 0x240623a8900944b 0x12c4513c48309ad 0x17744fd89a51453) (w 0x1e742128a250f5e 0x1e8c01e879f0f36 0x10405f4a2b8f52 0x28be0fd8546945b)))))) (q (q (q (q (q (w 0x170a518c5c90c4d 0xe32519c5e10546 0x109426a46758cea 0x28de26e85be946b) (w 0x16fc2e382c90bed 0x28ee2128a249473 0x109451ec5210b41 0x1e6c3d287a9147f)) (q (w 0x28ae51587ad0f3e 0x142428781f10a5d 0x29062ee862e83e3 0xf452089f50f5d) (w 0x291604a84169487 0x1af41ea8a47884e 0x70c11f82750ace 0x1e8c3ab85a70a7e))) (q (q (w 0x178450185c29493 0x120c512841d1492 0x29043d787331486 0x1e7c3cd803d1456) (w 0x290e31987ae9407 0x1074200879f144a 0xe8401e8a030a92 0x28ae51587a30f32)) (q (w 0x1e72344c6890719 0x10745124a2b9456 0x280e501879c9493 0x292e3d288b10f51) (w 0x11b2526c5750b35 0x1dc1f3446d81ce 0x19da527c5650ac6 0x19de3ca895b061a)))) (q (q (q (w 0x12c425b862d0f5d 0x294e51d87a894a3 0x29561d180ef0901 0x18b452bc4b109b1) (w 0x10945298a598f5e 0x289452c4a5b8f52 0x1e8c52d8549083a 0x294c524854894b3)) (q (w 0x1e7452c85e30f5e 0x28ac501879f0f36 0x12aa501c03d0f46 0x1dc03f4a2b826e) (w 0x139c2b1891f0736 0x70a03fca03007a 0x1e8c3ab8539047e 0xab40f24a598592))) (q (q (w 0xe42398019142e 0x28e452c85170a32 0x171c03b85bf0c66 0xe841fd8757123e) (w 0x158c3d1879900fe 0x1fe501803d09ce 0x10623abc5310b4d 0xbf41b84a038746)) (q (w 0xbbc01b82ec94b3 0x297618c861694b7 0x238a275c38509d5 0x35449848e383f2) (w 0x13a60d084e89263 0x79215ac19f0569 0x13fc2f941e58336 0x17d627f85f48be7))))) (q (q (q (q (w 0xaca276c1a109d9 0xe0c22442b3833e 0x8be0ce822e8893 0xf9a118c19d0461) (w 0x66c0f543e78702 0xece1bf83b283d7 0xac22f8c4ff0be1 0x13fc47042b1833e)) (q (w 0x17de27f85f691c3 0xfa22c9c4fd0b25 0xe0446043e98702 0x151627d85449183) (w 0x152a2a3c4fb0a8d 0x13f42cb454b89f6 0x164627e85908b2f 0x251a474c19f11d1))) (q (q (w 0x13fc4bb49478336 0x8ce0ce823292ef 0x85a4e6c4ff1399 0x66c4724217832a) (w 0x14b6279852c91cb 0xeaa2ecc4f70bb1 0xde41f143ab86ee 0xf861bc83e087c7)) (q (w 0x14ba10cc1950431 0x13dc2ed452f89e6 0x175e27b85d68bb7 0xa6214ec1970539) (w 0x13d42be4299832e 0x15e627a85788afb 0x110a220c37b0881 0x65410a444386f6)))) (q (q (q (w 0xea61bb83a8842b 0x1382271c19909c5 0x66427244e18332 0x169627e85a489cb) (w 0x277a14dc1970535 0xde44f749df833a 0x24f60d0893c93df 0x27124a8c19512a1)) (q (w 0x6cc48849c586f2 0x190e32180049223 0x12322c6450009 0x18fc002463b8c76) (w 0x1632080048c7f 0x6ba320c653035d 0x195c0d746538caa 0x6be32c81ae8cab))) (q (q (w 0xe3232bc66f0719 0x1abc32e438d8ce6 0x18ee358863a8cb3 0x18fa32bc6b10cad) (w 0x1ab4329463f8d5a 0x197635686708ca7 0x1952002c6a50009 0x1a941c646558d4a)) (q (w 0x192634a8648871b 0x190a337c6950cfd 0x1a5433a46438d2a 0x192e335864a8ce3) (w 0x1912330c66b0cc1 0x66c00c46458cd6 0x6d60da80188337 0x620d0c1a10031)))))))) (q (q (q (q (q (q (q (w 0x67c00c419d833a 0x6ce0d98018833f 0x62335c7310031 0x1e1c00c46738ef6) (w 0x19fe3c180188ceb 0x6234ac70d0031 0x1dfc00c46a58f16 0x6635d80188d5b)) (q (w 0x70a005c00b0385 0x540e140118022 0x70e3b281c2802b 0x1382271c37d09c5) (w 0xdf427244e186fa 0x138e27884e286fb 0xdf2270c4f109c1 0x204c0a9437d89e2))) (q (q (w 0x13961c284e882a7 0x2732276c4f909d9 0xe140d046af88ba 0x70e40981c28343) (w 0x19aa2d2c4030b49 0x205c339466b8e7a 0x19d641186748ce7 0x1a5233fc81f0cfd)) (q (w 0x209c35246958e32 0x1ab640d86ac8d4b 0x24f200cc6c70031 0x91c4a446b180e6) (w 0x2812363c5490d77 0xb9c474470d826e 0x44005819e8e33 0x1d961ec84a88e63)))) (q (q (q (w 0x14962928527116d 0xbba3bdc0730461 0x190c333477f88e2 0x1e0e2c585488ccf) (w 0x171a3c3c45b1365 0x169a3c5c5c108ba 0xd8432346bb8d76 0xd7425d86289027)) (q (w 0x24f61d188be902f 0x276a4a4c5df1431 0x10ec51b49b38976 0x281626e8552939b) (w 0x4400a800b1259 0xc9c1908273146f 0x170a52fc7a306ea 0x76419a4a618876))) (q (q (w 0x105a531c94d05de 0x299e04a8a658852 0x24b2534c5310b29 0x24b2535c1070212) (w 0x10fc4e24a6d8762 0x29be25584ad138b 0x28da538c56b0c45 0x29ce3d183230652)) (q (w 0x12a42d7854f0c45 0x1c342d684aa8a9f 0x11ac0b745ad8c4e 0x4bc09a86310e1e) (w 0x29d62b5859e8e1b 0x165a53bc56b0ac5 0x29ee2b48a798486 0xbd433b830d022d))))) (q (q (q (q (w 0x19c434e41178f2a 0x29fe09a817c94fb 0x2a062bc86710d45 0x5ec3994a83847a) (w 0x15dc2ba88b6950b 0x2a262b6859a950f 0x185a545c5e90c61 0x189c17a8a8d8b92)) (q (w 0x2a461ab836e951f 0x16b625d81370b59 0xd2a549c3190c31 0xc5c4ea4a958516) (w 0x2a662588630952f 0x1e643d183a10bc6 0x1ea421287ab09aa 0x195c33c83aa9537))) (q (q (w 0x226420b85290042 0x12cc54ec4250c06 0xfac3d487970f42 0xf643d68a4b0a02) (w 0x1ea421284d50f3a 0xf945364a9f9536 0x139c2238563117e 0x2a7c3d3803d00fe)) (q (w 0x1eac3d687a31496 0x1352525c79b1536 0x29b63d484251532 0x292e3cd8a4b0b92) (w 0x15f254dc4b10c65 0x156454fc5530476 0x2a8e2c586329543 0x15ac5024aa58962)))) (q (q (q (w 0x111452885bf154f 0x1e6455283a10bc6 0x178c2df4aa98f46 0x162c2a983a109ba) (w 0x10ec20e85a70ad6 0x147c55484a909aa 0xf643d187990c06 0x28de3d18a369557)) (q (w 0x110a556c58b0c5d 0x15ac2a946898d12 0x2aae55587aa955f 0x16dc2a4840112e1) (w 0xfec3194ab189ce 0xe845588ab38ac6 0x1e9c01e807f088a 0x1eb43d187991556))) (q (q (w 0x2abc3174aab8f56 0x16fc3d384dd07b2 0x2ab41d0844500fe 0x1e645258aab0b92) (w 0x1ebc3ce879b0f46 0x841d54a4b8f56 0x109420b88991557 0x25ec25085ae955f)) (q (w 0x1a5c55783d909c2 0x14a432b86710cf2 0x1e5c3d0859b0a42 0x2ac621284b3096a) (w 0x12c43d68ab5930a 0x16c050866c956f 0xe8c20a841b0842 0x16ac301851f0a2e)))))) (q (q (q (q (q (w 0x1ccc38684af087e 0x155c1d084df0f4a 0x1e8c2b5858b0aa6 0xf643aa87970f42) (w 0x1e642d4854d09da 0x2a6c55cc57f0f4e 0x12cc25a84b10f5a 0x1e6c3cf8ab70f52)) (q (w 0x180c0f9852c956f 0x2a8426f85ab0c0e 0x195c32e869b0d42 0x14b61ec8765087a) (w 0x1ebc3cf8ab709ad 0xf6426f85528d37 0x2a862b5857f0f4e 0x1e743cf869b1495))) (q (q (w 0x105426f8aaa8d37 0x1e9c1ec8553082e 0x15ac55887a90afe 0x195c33c87ad1536) (w 0x1e5c3d084b509a6 0x292e3d684850912 0x16401086450cf5 0x226420b8aaf087e)) (q (w 0x2ade21284a9095a 0x2aee26384c90741 0x2afe3878abd8c66 0x1c3a560c42509b1) (w 0x1ccc4ed870d098e 0xe843d383d9095a 0x1e8c3cc858b0afe 0x45c167862e8e1b)))) (q (q (q (w 0x9d451b879506e2 0x109c35e827b04fa 0x1ea4386811789b2 0x2afa386c79b1582) (w 0x1ccc3d18799026a 0x292c3864abf895a 0x1c363d6879d0f36 0x292e2b183d50951)) (q (w 0x2b0e03f84e70876 0x1114502ca050b7d 0x1e9c1d083d90bc6 0x1e642b5803d0b16) (w 0x1ea43cd81170f46 0x1eb43ce879b1582 0x2b163d7870d0f56 0x2abc44c85030b35))) (q (q (w 0xf43d383d90aa6 0x18cc557c4890ad6 0x134c25887ab0f52 0x1e8425a86570cf2) (w 0x2b1e24484850f2e 0x11b62f1844508d9 0x2b1c2368aa50741 0x2b1425884b90e1e)) (q (w 0x1234373870d0f56 0x1e7c3d187990d36 0x1ebc3ce879b0f5a 0x1e7c2418a3488db) (w 0x2ac43cf469b8f52 0x26143cd87a90f5a 0x172454e470d8962 0x1e5c3d08a6d1422))))) (q (q (q (q (w 0x1e9c1ec87a90f5e 0x1eac3d6856b007a 0x26b60ec89ac9423 0x12cc3868a110c65) (w 0x1e7c34d84b1096a 0x1a6e24187af0f36 0x169c28f89830c05 0x1c363d784d5083a)) (q (w 0x28124d7c461135d 0xe842f1845907b2 0x15ac01e858b0f4e 0x1522502c7a30f32) (w 0x28da508c7a31586 0x289c3cf4a6d84ea 0x18ca552c46d153b 0x2ac624187ad1572))) (q (q (w 0x1eac3ce8a050f35 0x12cc55886330f5e 0x1a6c55284b1096a 0x1e743cd879f08da) (w 0x19e4555446d8f5e 0x134c32b8417082a 0x107c296469b8912 0x188a296c4d50842)) (q (w 0x14ac2d04a058b96 0x181429084e0954b 0x6bc15d82bf0b62 0x15d43388697154a) (w 0x121431186270aee 0x10942e58a350912 0x2ac623c88be8aeb 0x15d455cc56d0c45)))) (q (q (q (w 0x1e522bac4b70b96 0x1c3c373818511b2 0x136426d84b9091a 0x2b042588ab4958b) (w 0x1d543d685750f5e 0x45a2bac7a10f2e 0x8f42bc4ab58afe 0x172c563c6230c4e)) (q (w 0x19743508ab50f5e 0x1e5c3d084d9083e 0x121424484830f52 0x29ba55ac7a70f5a) (w 0x5ec537c17d003e 0x60c3878733026a 0x1e8426c84270d7a 0x1a842bc4ac98eaa))) (q (q (w 0xeb429985168af3 0x2b2e05086448d43 0xdc451b829f12b5 0x9d413d87950696) (w 0x1ccc0a08a5f0f26 0xf6425687a9025e 0x136421386bd0f5a 0x12343738ac9156a)) (q (w 0x1eb42ba8489090a 0x1ebc2bf870c92b7 0x188c28f898a8e1b 0x107438685cb0c06) (w 0x15cc0d7470d89aa 0x188c31382bf03e6 0x172c4e086710c06 0x1e9c3b2852d087a))))))) (q (q (q (q (q (q (w 0x1354210841f0e1a 0x1d543cb87a112b6 0x14b62ba87a90f5a 0x12aa386c2c90695) (w 0x29bc453495b8876 0xf6434d4a5f8282 0x1e842bf8aa10f4e 0x1ebc25984b50f2e)) (q (w 0x2a6c3d74a6f896e 0x14b43d68a6f096e 0x1b9a537c5750f52 0x1af40c181871402) (w 0x1a8423684db084e 0x15fc55084ed0f4a 0x1eb43d785a90f32 0x12e438784b11486))) (q (q (w 0x15d43d4852d096e 0xeb428b452d94de 0x1ea2500c4e70aeb 0xe545274a439582) (w 0x2a861ec87a694df 0x1ccc09d868b0885 0x136420f84ad071a 0x1e5c3d083d90eca)) (q (w 0x2b2627386a0956b 0x270c4f480cd0885 0x1a5c1be8509081a 0x107c1c686710d16) (w 0x1e8431185fb09b2 0x15fc3d7856b0f2e 0x1e9c01e8ac90f4a 0x1eac2448485156a)))) (q (q (q (w 0xf141e085a68d17 0x13342f2862c8783 0x80413a8183146e 0x169c35e8395072e) (w 0x45c20e84271422 0x2ad43d387ab09b2 0x1224242848d0dce 0x14b4521868b0906)) (q (w 0x6ba08bc7af0f5a 0xdc41b781ef06c2 0xdf43ca82b70a16 0x9d413e87a5146e) (w 0x2b2428f85410d2e 0x28442d386710d7a 0x136420e841f084e 0x1eac3aa87970f42))) (q (q (w 0x12242428ab50f4e 0x1eb42968a430d16 0x2b2401e4117822e 0x1a2e18882ee86fb) (w 0x284620b8aab0829 0x1e642738a6f1585 0x45e08b84d694df 0x1e9a555c2a305dd)) (q (w 0x1a6c1d683d9115a 0x166c28f85210f4a 0x195c33c84d3155e 0x12d43cb87a10912) (w 0x2a12557c56b0966 0x1cca542c4a30192 0x191454284af0276 0x105420b83a700b6))))) (q (q (q (q (w 0x1e9c1ec85570d36 0x15ac55787a90afe 0x134c25b87af0eaa 0x1e5c3d0848901d2) (w 0x158a34dc4b3096a 0x1a6c3194a8589ce 0x1eac25b87af0962 0x1a6e08b87ad0a5a)) (q (w 0xf643d38a010079 0x14a432b86791422 0x1e842b5859b0a3e 0x2262500c7a50f2e) (w 0x293c1ea8395127a 0x284455084e70ac6 0x1e8c3cc87a51402 0x19e43d484250f5a))) (q (q (w 0x24f63cb87a10cae 0x176630482c10bb1 0x1a9c49e85211162 0x2b1423683b5071a) (w 0x1e5c3d087a9084a 0x12dc25984b50f5a 0x1a6c29687ab022e 0x24f622285be88db)) (q (w 0x1a845544a0188c6 0x1e9c1ec855309ba 0x12dc3d7856b06fa 0x12dc3d784b10c66) (w 0x45c236852d0f56 0x2a862f1893c86fb 0x181a2ecc5d90c05 0x2abe3d78aa992da)))) (q (q (q (w 0x125c0c1804b0255 0x1e5433b830d0dce 0x1af4557827d05ea 0x17642818415084e) (w 0xe841da838d0d4e 0x13a41ec85531542 0x15ac2bf858b0f4e 0x1e5c3d087a30f32)) (q (w 0x12cc25a84b10f56 0x12dc3d784b90e1e 0x11b41be86330f4a 0x12dc3d784b10f5a) (w 0x12e34d852d022e 0x131208bc5e50b81 0x16fa1bec65d0d26 0x1741f1438d8876))) (q (q (w 0x154a1f1c419082a 0x1e72236c3f507de 0x1a8c563404b8096 0x24c409444c58ce2) (w 0x14741e285188a07 0x17dc4708a0c8a5b 0x1a4e20e85a68cef 0x139c54283fb149d)) (q (w 0x1a8e2dc862e8d37 0xebc1d046a78696 0xf241e688ec8dcf 0x1eb62db862e8e1f) (w 0x8b4506c14d0699 0x1eb63d68a4e955f 0x189a55ac30b11bd 0x8fc3bd4ac38bfe)))))) (q (q (q (q (q (w 0xc2c1b54ac58696 0x189c2ea85d3150e 0x88c2cb436b8c52 0x1e7a563c5690ac6) (w 0x14cc275404b8096 0x2b262bf88ed149e 0x29e2566c2ab05d9 0x29e62b18569080a)) (q (w 0x146428b803903c9 0xbc416282b4959f 0x120c30b4ad185e6 0x2b4e1b684d705ea) (w 0x10d256ac2f506e1 0x29b62d381fd14da 0x2b5e24a84910741 0xe822bac5370ae9))) (q (q (w 0x227224dc49d0936 0x268244ec4610802 0x18ca56cc3970a7a 0x161c3194adb8afe) (w 0x2b7e195837495bb 0x18cc570c5850741 0x2b9621284da95c7 0x107426d4ae78906)) (q (w 0x120c2bf85310b4e 0x2bae195861895d3 0xdc451b82730f29 0x1852576c2f503fa) (w 0x18c2577c5eb0626 0x3741594af18bd6 0x2bd61a48af3869a 0x196632086590429)))) (q (q (q (w 0x17b41cd8a7114d9 0x28644d086190b92 0x29c63d787a30a62 0xbca53bc3d514ed) (w 0x2b645384af78552 0x1e7c3d784b70f46 0x1202538c04b0f3a 0x185c178845d0a26)) (q (w 0x2be618f81050c32 0x120257dc3130c2d 0xa7c1a54afd8876 0x1ebc5388a5295ff) (w 0x5ea538c79d0f3e 0xd2c07a8b01825e 0xc4c16287911607 0x185c4db848f146e))) (q (q (w 0x160c2e4868f0f26 0x293c262865714be 0x1e843cc839b0896 0x12c2fc87550f2e) (w 0x1ea43d5879d0a9a 0xbd454684c48d1f 0x1e544e18371087a 0x16042b1827d07aa)) (q (w 0x1e644fa868f0742 0x15343cb87a10f46 0x1eac20f8421096e 0x109c35e84250f52) (w 0x2b643ce804b144a 0x13ac51284250f52 0x12c3d1873314e2 0x13163cf879d0f5e))))) (q (q (q (q (w 0x26e2347ca17146d 0x2b6c29885a70962 0x1af6025879f0afe 0x2b8a3c8c5850c65) (w 0x18640fb851b075a 0x18c42f58a370a72 0x1e642588a8b15ba 0x1af43d48ac10f46)) (q (w 0x1af6025879f098a 0x186252fc539140d 0x2a3629f8a7183fa 0x18cc5468a750f51) (w 0x28dc54687a9084a 0x12c456e86310bd6 0x2b66262804b0f3e 0x25c411f85eb146d))) (q (q (w 0x158c527856507f6 0x290c3cc857f151a 0x131435e84eb15b2 0x1592262c04b0f3e) (w 0x109454446bd89ba 0x293e3d387a91487 0xe9402f85710cd9 0x14242ac8553074e)) (q (w 0x293c29887a509be 0x1d9421e843f13d2 0x12c3aa87970f42 0x12dc3d383d90f56) (w 0x1ea2527c51f0f3a 0x188c2b5856d14da 0xe5c1cd85c90bda 0x1e8c4d086130c32)))) (q (q (q (w 0x1e7425b87a70096 0x13143cf87af149e 0x28d41db8ab68bdb 0x22642cd856b1536) (w 0x140429887a9084a 0xf6402587550f2e 0x1e9c28f85ed0f3e 0x26863d5879d098a)) (q (w 0x29b62a9856b1535 0x197c39981410429 0x12b421f805f0c86 0xe9c11d8a6d0eca) (w 0x137c28485590aa6 0x1d543cb89a10f4a 0x13143d383d90f56 0x8ee28f85ed0f3a))) (q (q (w 0x1ea2347c58d0d1d 0x1a3e2b5868f1412 0x1d5630985eb1536 0x1d543d284df14d9) (w 0xf643cc84ed0f56 0x1e7c3ce84c50f4e 0x1d5611d804b0bda 0x13b42ba868f157d)) (q (w 0x13143d383d90f32 0x17ac3aa879f0f3a 0x17b4025823b0c26 0xcf41a787928bdb) (w 0x184c2e485b10516 0x12b42ac812f0412 0x1d542f687a509be 0xf643d5804b0476))))))))) (q (q (q (q (q (q (q (q (w 0x8ee3ce84c50f4e 0x27d219ec43d1389 0x1e74262c23b0906 0x12c42b586348bdb) (w 0x1ea42128a350b36 0x120c28f860b0a62 0x12c2f687af0476 0x1d56573823a8d1f)) (q (w 0x12c3aa8ae90f51 0x17b62f687af0476 0x107421288ed0f51 0x13b423985168eab) (w 0x8ec3cc868f0bda 0x13143cf45ed8f3e 0x294426b44c58f3a 0x1e8c3cc8ad70b0a))) (q (q (w 0x182c3ce879f0906 0x12c11d84c50f5e 0x1ebc53684d68d1f 0x1e9c52783d909be) (w 0x17b43d2879f0d1e 0x8ec3d5879d0906 0x1d5454d84d48d1f 0x1e7c26287af0b0a)) (q (w 0x120c3cc87a315ae 0x1a3e347823b0096 0x120c3aac9f50f3d 0x29b454e823a8f27) (w 0xf6426f84c50f5e 0x17b43d2868f0f4e 0x170211dc7ab0f3a 0x178457d44c58c1e)))) (q (q (q (w 0xaac11183488bdb 0x1a3e50b8ace8c1f 0x18ba4d0c46f0b7d 0x3d40bd49c58ad6) (w 0x1e4e3c9879c949f 0x29462f082a50b85 0x1ea23c9c7930f5d 0x120c3cf8a35155a)) (q (w 0x8ec3c9804b0bba 0x1e4c02585dd1532 0x1e8c3cc8ad70476 0x10744c547938096) (w 0x172425b84d50c46 0x28d43d485311432 0x1e7c25b87930096 0x1e9c2b58a6e94db))) (q (q (w 0x1ea42128a430b36 0x8ec025851f0a62 0x105254dc79f096e 0x3343448421076e) (w 0x15c454ec9e9089a 0x29bc3d383d90eca 0x184c2e486230ad6 0x8ec2d487970f42)) (q (w 0x1e7c25b87930096 0x1d922b8ca9b14da 0x1e9c274838d871a 0x1ebc529879e89d3) (w 0x142420684d894a7 0x12a41ea856309ba 0x13a403f803d0876 0x8ec3cc8a530a7a))))) (q (q (q (q (w 0x1e943cf84b70096 0xf628f87af0ae2 0x1fc21d85b71495 0xf6454e876480ff) (w 0xe841f5807f0f4e 0x15ac56087a90a7a 0xf42e485df0c46 0x1e5c3d087a30f32)) (q (w 0x12dc025823b0b52 0xf63d787550f3e 0x1fe3d78a3b0f3d 0x8ec02585e115d9) (w 0x184c30c807f0f52 0x1e743c9804b007a 0x10944e2859a807b 0x1774309851f0f3e))) (q (q (w 0x12c01e823b0f26 0x10362c6862e80ff 0x1ea4298879909d1 0x1e4c2ee861300fe) (w 0x13a6025803d0476 0x1e722b8c57f0c5d 0x1fc3d4857109d2 0x12c11d803d0bba)) (q (w 0x8ec01e85dd1532 0xaac507403d8096 0x1fe1ae85ac8097 0x269211dc243045d) (w 0xf82274c3970bd2 0x176a2b8c9070cfa 0xaf62d785b5057a 0x1a3a2d6c5870c5d)))) (q (q (q (w 0xe8233ec619063e 0x172c313468f9516 0x19e632b86788eab 0x5f23c9c3970999) (w 0xe8c2844799825e 0x1e960c383748f43 0x175e33886a90bad 0x175a3d3c3fb1331)) (q (w 0x16fa161c2c308aa 0x188a3d4c4450bbe 0x2532161c6290586 0xe823d7c2ab132e) (w 0x1c3e2bf870f135e 0x267a153c2a70b85 0x199414c499787f6 0x1996298867c8533))) (q (q (w 0x1aa24ccc5370c25 0x1164224499f8ce2 0x145c1e688be88b3 0x14e41968618935f) (w 0x294e0fa81e49497 0xd2a536c39b0b25 0xa2c1764a6f91b6 0xf601e879a9517)) (q (w 0x2b5a54dc5eb0c2d 0x17ac30a4a9d8b16 0x9cc13c8a73146e 0x2ab607a82de94e7) (w 0x18ba55bc3290c31 0x118c2fa4abf848e 0xbba571c61515b3 0x8042a54ae788ea)))))) (q (q (q (q (q (w 0x17542e98a8695d3 0x2bb648186048ba7 0x94257dc2270699 0xc343e54b058412) (w 0x2c2624689f4960f 0x1f2a585c4e70ad1 0xf643dd4b0d891a 0x2c46186836c961f)) (q (w 0x2c4e09c813d0c89 0xd7c1b682c10c4d 0x4ec09f8642962b 0x15f61f8857c962f) (w 0x2c661a8830506d9 0x1f0400a80110eb5 0x8a41a64b1b8016 0x8ce119825c963b))) (q (q (w 0xf9a58fc1d50a31 0x2c862b4856507fa 0x2c6a2ecc99f0bb1 0xc841ba47c18f82) (w 0x2c6e157834a933f 0x29ee54284e714f5 0x2c8e15285e10b81 0xd22592c9cd13a5)) (q (w 0x1522593c34d01ba 0x4dc4a14b29880a 0xc8419387c09657 0x2cbe0658950965b) (w 0xbf448184990ded 0x2cce0e282529663 0xaca59ac2930b61 0xfe421a4b378592)))) (q (q (q (w 0x2cee06c819e9673 0x171c2df82c90561 0x231622388c4967b 0xbc259fc237129d) (w 0x66c12e4b4183be 0x7ec0f24b43833a 0x1ef25a2c5170a3a 0xeb45a24b319662)) (q (w 0x15a411d8562968f 0x2d26017812a8477 0x253a5a5c3ad0741 0x13320e4c1cf0392) (w 0x18c431781cf880a 0x186428f859c929f 0x2d3e49c8874969b 0x19e61bb86790751))) (q (q (w 0x2a2a5a8c29305b9 0x2a2e127833f038a 0x14625a9c1cd10ad 0xd6419f4b558a62) (w 0x163c319428d851a 0x2d6628981e896af 0x27c25adc4df0b61 0x16143174b5d8bba)) (q (w 0x2d7c1c18ad696bf 0x29025afc5dd0b7e 0x1cc25afcb5f09fa 0x184c16284fb0b5a) (w 0x3845af8617136e 0x17742e085bf0706 0x15941fe856896bf 0x25c05286b696c3))))) (q (q (q (q (w 0x1cfc04986c896c7 0x2940bf4b6396c6 0x2d9e0e6825296cb 0x1ef25b4c9f50fe1) (w 0x12dc2554b5396a6 0x1cfc099871a96d7 0x18525b7c7d516db 0x160c2b24b7183fa)) (q (w 0xd3403a83e696e7 0x88c5bacb610ad2 0x185c162873111d2 0x268430984fb136e) (w 0x17042df838301c2 0x1fbc05287389343 0x1b6413587fe96ef 0x44005867496f3))) (q (q (w 0x97c0054b7b90e2 0x97c3984b7d84ca 0x2c3af4b7f84ca 0x425c0c7dd0022) (w 0x1d1c0054b838e8e 0x2e145c1866a970b 0x2e161ec89d09707 0x2e0a5c0c0151701)) (q (w 0x17ca5c1c747002a 0x18cc5c3c62f08ce 0x2e2e08282f29713 0x2c00880150ec5) (w 0x1e2c4704b8d8fee 0xf643f848e18b82 0xb141728330971f 0x139c28c4b9183ee)))) (q (q (q (w 0x2e5606f85c29727 0x2e1e2c38b8715b9 0x15924c6c98d0be5 0x2e6610f8b978b0e) (w 0xd225cdc21b0699 0x26342f84b9d858a 0x109c21788388be3 0x12dc25c872c931b)) (q (w 0x1cac24686de973f 0x213c24686f49743 0x1f6425c87129747 0x2e9e1ec8414974b) (w 0xbca5d4c3d9082d 0xca40054bab83ba 0x130c4284bad8646 0x20ea5d7cb9f0e3a))) (q (q (w 0xa9445e498f931e 0x2ec62028592917b 0x2c825d9c2650385 0x8a42b44bb58452) (w 0x29862e48a60976f 0x2c6a49fcbaf127d 0x15b43a54b95972a 0x18bc5d886309773)) (q (w 0x2eee24684d09763 0x119c55d84010999 0x185c1e68a2e977b 0x28bc30c4bbf8c2a) (w 0x2efc2fa8463072e 0xefc00d803e88c7 0x6c32481ae8037 0x6e05a80b70472))))))) (q (q (q (q (q (q (w 0x8e621b83950871 0x12ba21bca250e85 0x10d221cc3d9025e 0x10dc3a946498736) (w 0x12dc3a044378e82 0x1cc1a54bc18ea6 0x16725e1c2c913c2 0x9ec5c14bc58a42)) (q (w 0x16e42754bc784ea 0xefc00e803e9793 0x109c05b84db0832 0x18bc5de8632803b) (w 0x12c44dc8742807f 0x136205bc58d0c66 0x17ac31743bf8972 0x17ac5138612977b))) (q (q (w 0x2ef42d187430962 0x18ac2d34bcb95e2 0x2a3444e81fd0c2a 0x2f3629f87470e7a) (w 0x18cc3a3873d1539 0x11d41784a9d979a 0x14fc54e8a70979b 0x1d3a54ecbcb1706)) (q (w 0x24bc3a445c58b8a 0x2f3e1ec84ac9797 0x184410283cd0a95 0x2f4610885548c23) (w 0x2f4e1e683c31159 0x8ea5eac8990e85 0x7640ea82b1001e 0x17844dd8b830477)))) (q (q (q (w 0x139c39e85bf0b8e 0x2f660b9870897af 0x2e0c29a823b0a31 0x15a453d82431376) (w 0x8ee273873d150a 0xf9c319839b1471 0x1d1c39e80e10d36 0x157e03b855f09ce)) (q (w 0x1dc2af83b10cd5 0x2f6e223866a8abf 0x157c2e38bdd8762 0x2f622afc4e700ee) (w 0x172423586230976 0x111455085bf0ea6 0x1d041f3806b00ea 0x15ac1d683a10f0e))) (q (q (w 0x1cf42af856516c2 0x8ea2afc4e70e8e 0x111455085bf0bce 0x8ee273839b0f16) (w 0xa8c5ecc8e105dd 0x2f7e0dc854b159e 0x76428c820505e1 0x17dc5c185c10562)) (q (w 0x161451c847d17be 0x8b411d83a10b02 0x1cf4003800f0456 0x15a454282430e8e) (w 0x28e223ec4e70abe 0xec45ee823b15c2 0x2a1427387470e7a 0x8ee1d6847d0abe))))) (q (q (q (q (w 0x14e428c803917ad 0x139c54282431706 0xe8c5ea447d8476 0xff43ab874d0e7e) (w 0x2d8423e83d507f2 0x177c3a3873d0742 0xeb4273823b0bc2 0x2f742df43fd97ba)) (q (w 0x2d7a1fec4e707fa 0x11e42df447d89ce 0xb9430c455f89ce 0xe841e185370a5a) (w 0x8945b0855f0bbe 0x1cf41518a1d1706 0x139c11d83fd0e8e 0x285c1238b828abf))) (q (q (w 0x15945b083a10786 0x177c2f082b11376 0x1c27387470e7a 0x157c11d83fd001e) (w 0x8ec273855f1342 0x1cf45b08b4a8abf 0x139c2af878b0e8e 0x285e0fa85189343)) (q (w 0x8945c18a1d8a72 0x157c2e085e11342 0x8ee273823b07fa 0xff62c085330741) (w 0xff42a5839514f5 0x17043c585e10bca 0x2a145a28b830546 0x1c03b822b044a)))) (q (q (q (w 0x14740fd87470e7a 0x157e11d88ad09ce 0x8bc07081e10cd5 0x178459185bf0b82) (w 0x19ac0f0822e9343 0x16fc2e080e1054a 0x198e331864094f7 0x8240e2824f0e65)) (q (w 0x2d2e273823b0a3a 0x28e45a581e117b5 0x268453d85e70bca 0x139c28e8747037a) (w 0x171a2afc55f0476 0x8fc5c149a1888e 0x14740fd855f14f7 0x157e11d88ad09ce))) (q (q (w 0x147c2bf859d0e99 0x15942b5823b115a 0x165a5a5c4e70abe 0x2d2c5b08bd5848e) (w 0x2d2e273855f0aca 0xff45c185e71279 0x1d1c39e8b4b16e6 0x8ec456851d03f6)) (q (w 0x8ee273855f0aca 0x2e0a1fec07502a9 0x18d22afc2710402 0xc6417645e79576) (w 0x143e26f850e915b 0xad249ec1370959 0x2d2e16485bb01c2 0x222a5ebc43b0b8d)))))) (q (q (q (q (q (w 0xb241764bdb87b2 0xbb406c82b497bb 0xecc2404bdf85e2 0x10c081812a97c3) (w 0x2f96204808c97c7 0x5bc0ba863300ce 0x105c505874a97cf 0x2d8c21388d504a2)) (q (w 0x282e39986b70e7e 0x2fa613c82731705 0x2fae19483231705 0xd2c1a682271675) (w 0x9e413987c097db 0x3a404c864497df 0x2fce2f783a097e3 0x13b25fac35506dd))) (q (q (w 0x91c2d244ed870a 0x28be27d8a2e8b4b 0x1e9a596c3171659 0xe0c4cb47a78702) (w 0x1cc600a8730932f 0x1ac25d5c1091755 0xda459846b189f2 0x2e1e0de8b869663)) (q (w 0x1a2251cc9351471 0xe7c274468986f6 0x175e27b85d689d3 0x2efa2b8c3790ae1) (w 0x124457c4bbf9272 0x2a1e27a8a8695f3 0x174a564c38f1591 0x64c0e445d389ea)))) (q (q (q (w 0x149627985248393 0x2be05780070161 0x158c2b2807707cd 0x1cc60e187308163) (w 0x2b225cac2af1729 0x9b45394ac9872a 0x1eb61c187ac94e7 0x29a5fbc2430b25)) (q (w 0x2e02053c63f0c9a 0x17dc2e0464d8fba 0x7745684b818f16 0x2fee1b1862697f3) (w 0x1b725fec4df0a15 0x1c6a5ffc83f084e 0xf9a35ac6b5084e 0x13f40584c0187f2))) (q (q (w 0x13e4602c39d1807 0xc541878a36980f 0x302e0ef8bbe9813 0x14b42a54c0d85e2) (w 0x41c0ce4c0f8a32 0x304e21287429823 0x15942b18077045d 0x1dc11f822e982b)) (q (w 0x185260bc91f150a 0x10a44174c198a62 0xa841764c1b8d9a 0x185416482ee983b) (w 0x15945b08596983f 0x308e00a8b429843 0x9940e18b7d0022 0x543524b7d84be))))) (q (q (q (q (w 0x309643a800b0022 0x53a613c3d9095d 0xf440294c2981ae 0x30b606b834a9857) (w 0x24dc3bdc77b0695 0x4141774937837a 0x30c615588e0985f 0x1032619c58d0c65)) (q (w 0xd2261ac58d0be2 0x7d45664c378486 0x172c43c4c398096 0x2dea61dc87510e2) (w 0x54352882b0b96 0x30ee61d800b0022 0x30f613580ad16f9 0x2c00880150341))) (q (q (w 0xa7c3984c3f89f2 0x310e00a819a9883 0x311644885cb1119 0x19a232cc2370cb1) (w 0x1d40a746558caa 0x1812334cb27069a 0xe445634c478a42 0x1912563c3850702)) (q (w 0x10bc26c4c4981e6 0x9c413b8c409897 0x313e1558348989b 0xbba628c10705dd) (w 0x314e1558acd006e 0x37e1d980df0901 0x2ec45c48a6d0be5 0x13941d8851a94db)))) (q (q (q (w 0x2f2e5e585b098ab 0x164a62bc3d90e7d 0xf2430c4c598ad2 0xa7c2fa43c98796) (w 0xaa462843cb8556 0x31761238b8898b7 0x91c2b24c5f94da 0x315c2564c619842)) (q (w 0x318e0ef82ec98af 0xbbc17881d91881 0x319e23f851c98cb 0x29862558a610c4d) (w 0x1d2a571cae31525 0x2b6430c4c698476 0x9cc1974c6b8c2a 0x7dc1748c3f18db))) (q (q (w 0x286428b851b059a 0x14c423a847f0c32 0x2e740fe8c3e98df 0xc4c18e8c3e98e3) (w 0x31d6197861698e7 0x1bec00880150dc9 0x1ab263bc6fb0016 0x21a400a80110016)) (q (w 0xc6c0e882f098f3 0x31f604a88d098f7 0x31fe00a800b0339 0xc54640cc3f1701) (w 0x2c3b44c838632 0x321641980150022 0x321e41a81cd0f71 0x322631785a30c29)))))))) (q (q (q (q (q (q (q (w 0x2344645c1330e39 0x137c5e84c8d82fa 0x32461768bee991f 0x19ca649c531159d) (w 0xb4c1498c9316b6 0x70c0cd8c3f1922 0x31e41a4875f04e6 0x2c5bd819d12ce)) (q (w 0x1cc40e180150022 0x13fc2ee85eb187e 0x9e41368c890b92 0x84419f4c8984e6) (w 0x32562ee86149923 0x2102297ca7d0a5d 0x322a53ec82f07b2 0xf644eb4c8b8282))) (q (q (w 0x29ce2d18a72992f 0x19cc64783490c99 0x168c539824b159e 0x31e448e8675033a) (w 0x4439880150016 0x15fc2c68c3f0386 0xc6419184fd0ad6 0x2d42539cc890652)) (q (w 0xd243268c8f839a 0x674339891d16f6 0xc643e082f5033e 0xc8c19481c3187e) (w 0x242c0054c999912 0x322419483231932 0x242c0084c9994e6 0xc8c1948a731932)))) (q (q (q (w 0x242c00a4c999912 0xca41918a731932 0xc641258c931912 0x32241918329187e) (w 0x242c1368a369217 0x9cc64483290646 0x1f644fe86ea9217 0x5400588f694e7)) (q (w 0x19c0464c898022 0x1c2264cc17502de 0x1c4a64dc1370282 0x3d437e4c9d826a) (w 0x2ea43dc4c9f839a 0x4400c4ca18f8a 0x322642a8c889947 0x4400a800b0ce5))) (q (q (w 0x7341274ca590ca 0x1eec4238211194f 0x2dea654c8490fae 0x24c5b34b7b802a) (w 0x32ae36087df0e6e 0x32b6108809304a1 0x94c127805b167d 0x32c61528116995f)) (q (w 0x93a5cbc223172d 0xbf41b64cb38412 0x32de2048596996b 0x32e607f81030339) (w 0x66a55bc539156d 0xbbc01b8bc3185a 0x32ee16482cd05da 0x1e7a65ec0a5105d))))) (q (q (q (q (w 0x24c0bf4cbf84a2 0x330e4e5871e9983 0x8241a488d10fb1 0x20bc3a180a5197e) (w 0x1e7e420879f0592 0x32fe27f84fb0c25 0x234c3e281cd10f5 0x3c1584cc584a6)) (q (w 0x2fc0ff8280998f 0xe0c1c98a388503 0xcb46424cc9870a 0xaac2e14ccb864a) (w 0x26760de899c999b 0x5f2667c4291329 0x204a668c1410126 0x10ac526481386be))) (q (q (w 0x12fc25e80e8949b 0x272624489c899a7 0x191a66ac5a917bd 0x1a2266bc30105f2) (w 0x14b41d04cd9819a 0x15ee1fa857a99b7 0x135a66eccd701d1 0x18da561c36d1586)) (q (w 0x194c2bc413d827a 0x194e21384d88af3 0x275266fc1f503d5 0xeec2b84ce18642) (w 0x178419186168ae3 0x33962178a2499c7 0x19b2673c0f90c6d 0x4cc1a04ce98776)))) (q (q (q (w 0x1a242554ceb86ba 0x176e22885da99db 0x27da677c5dd0c61 0xb5c0bf4cf18ad6) (w 0xc040e382dc99e7 0x9540bb82e28603 0x95416c818099eb 0x4f609c813c99ef)) (q (w 0x72c0e38cf98c82 0xcfc1468cf506b6 0x3dc673433f868a 0x72c0e3829099cf) (w 0x1352107c20b041e 0xc8c1ba4cfb8912 0x33fe25b862699fb 0x16d247dc0ef11f5))) (q (q (w 0x190a2edc5b10bb6 0xac2680c09f0132 0x178c66d4d0381c2 0x339c3204cdb89ce) (w 0x5045304d058416 0x341e0a08777096e 0x342611f82470acd 0x342e5df82c908c5)) (q (w 0x2aea686c2cd0c5d 0x244c64a8cef079a 0x151c1e686169a1f 0x286a688caef0bd6) (w 0xa8c08b4a1b840a 0x1682689c4e7022f 0x161466d4d15884a 0x14dc24e861899b7)))))) (q (q (q (q (q (w 0xe942844d17863e 0x346e05288d09a33 0x2f7a4c0c3d91301 0x9b45074d1d83a2) (w 0x200a68fc3190a62 0x199c14e4b6996d2 0x225c25b884e8ccf 0x348e01681289a43)) (q (w 0x9325f2cbe502e5 0xbc4126c209038a 0x5fc09780ef069a 0x89c5064d2582fa) (w 0x440cd82f29a4f 0x31040e180150016 0x90612081729a53 0x52631f86510291))) (q (q (w 0x272a695c2430699 0x199a696c7f31206 0xdc2065c1970196 0x9041a6466785f6) (w 0xd9e32a83668483 0x159a32ac4e716c1 0xd8c38d4d2f8b12 0x34ce17b86409a63)) (q (w 0x34d604d80a10291 0x20d2518ca3115a5 0x1c22569c8390a62 0x24fc26c44c38986) (w 0x34e61118d2e9a6f 0x263436484250dad 0x34ee11f834c931b 0x146a69ecbc30021)))) (q (q (q (w 0x5841a54d3f8a72 0x12dc213882c9a83 0x1ba26a1c4d709b6 0x1bb2583c639160e) (w 0x285231cc6391326 0x4463f499383a2 0x33bc1594c7f8386 0x35160a5816115e2)) (q (w 0x351e2f583250c2d 0x8c40b985850119 0xacc121800f01c6 0x4a2046ccef0c66) (w 0x17a4159893101b2 0x12419689b71226 0x32fc6a387311a8e 0x12419681289a93))) (q (q (w 0x352e4db8c3e8093 0x353600a8011029d 0x2aec551caa30741 0x18642f4853d1a9f) (w 0x339c4834d518c2e 0x29fc22683ed0132 0x135c1dd84ab095a 0x4d425c817b09b2)) (q (w 0xfb404f8bf09aa7 0x12b453f843f089a 0x136426b83bb0956 0x193a5f8c1350972) (w 0x1cc26aac0fb0c76 0x34926abc27504f6 0x15fc36a4d2595aa 0x1df45f84d598dae))))) (q (q (q (q (w 0x221c39288671032 0xc6c1888d289ab7 0x32ee65d862e9abb 0xd2a6aecd5d05dd) (w 0x90c579408d811a 0x1dec1a44af3837a 0x2dee4388b7a8ef7 0x357e61f8c7f0ac9)) (q (w 0x18ca6b0c5850935 0x25c1284d6394ae 0x1b6c17f86be9acb 0x181c4bd84d69acf) (w 0x35a60cd82ec92f7 0x2e226b5c00b0022 0xd2c39882ab1a56 0x133447e4d2b921a))) (q (q (w 0x20fa6b6c39d073e 0x1d926b7c82d144a 0x28943f84d71896e 0x1d0a6bac8031ae7) (w 0x16ec48a4d7782fa 0xbc240845d0bea 0x6f409483d100a2 0x126430b88f1036e)) (q (w 0x40c0bc866a8beb 0x52c0af85f501de 0x4bc0c78b63029a 0x17d65a6883882f3) (w 0x1d9c4188d530e35 0x2d3639f87b9100a 0x15b42fa4d79905a 0x17d641f88371072)))) (q (q (q (w 0x1c9c6bdc9250ff9 0x17d45608d7d9122 0x17d624c818304ea 0x1fbc38d836319fd) (w 0x15a26bfc82d107e 0x2c9c33482b30b72 0x6f40c182230692 0x1c7c4ed88588567)) (q (w 0x36063a18841105e 0x126430b82b30bea 0xf40bc8183127e 0x33945b38ad282f3) (w 0x20b441f87b90d92 0x12dc36542b396c6 0x12dc3f845f58dba 0x360e501848095a7))) (q (q (w 0x29fa0bcc1791a75 0x1d343938d85814a 0x36265608d879096 0x1c526c5c46b1261) (w 0x1fc46c6cb7714fe 0x361438f4d8f8e72 0x36463a18841105e 0x13626c9c3710fdd)) (q (w 0x5f439c4d95931a 0xf45b1812f06e2 0x4bc1204d979a76 0x1fca6ccc17d0483) (w 0xbd46cb4d9b86e2 0x1b40a74d9782f2 0x1c241b18a309b3b 0x354c3d94a318ea6))))))) (q (q (q (q (q (q (w 0x1fac39c87f10e2a 0x212a6cfc7f50ec2 0x363a6d0c727026a 0x1fca6d1c03d06e2) (w 0x60c6d14cc39986 0x5e60bc82f51b2e 0x22446cbca251095 0x14fc13f4da3931a)) (q (w 0x1ada6d1cac11b46 0x368c1594da58ca6 0x1e641a64da3807a 0x36a6097870c9b4f) (w 0x2f046d5cb051b4d 0xf44788b631b46 0x36b625b86529b47 0x36be40187f10d86))) (q (q (w 0x1cc46d8cc7f0691 0x32fc6d18325065a 0x94a6d1c1790932 0x1ef4679c37119e6) (w 0x368c6d9c7430fe6 0x35fa6d1c03d16c6 0x126466586170b92 0x2407f80de9aff)) (q (w 0x1cc41a540df829e 0x34f406f870d1b6b 0x362429f853d0a62 0x126465f88f10c2e) (w 0x1c366a68db481bf 0x35fc06f8325065a 0x37e49f8499197e 0x36426a6c93313d9)))) (q (q (q (w 0x5e46d1818301be 0x259441e40df807a 0x1b6a0bcc7b90fde 0x13642138d7f92ca) (w 0x1afc6d687ba9b13 0x25943e64d899b12 0x36266c48da3912e 0x1cd46dac9650ea1)) (q (w 0x213c4b287ba9b6f 0x36246d184b71b73 0x2d8c6d981791b5e 0x36be17f89ca9b13) (w 0x1ee43f7883d0e36 0x36bc38e4db3907e 0x354c3954daf909e 0x259441288730f12))) (q (q (w 0xd8c5614daf9b5e 0x36bc38887cb1b77 0x214453f872c9b5f 0x1c226d7c0a51b5e) (w 0x36f63a987511b76 0x24fc6d98d9f1b5e 0x2184696871e9b5f 0x37c6c481831b5e)) (q (w 0x33cc3f740df807a 0xf45b1873f0f72 0x362632986be9a5b 0xd9a6d7cdab0079) (w 0x36bc6d24db3846e 0x1b0a6d7c03d16c6 0x2341a64dbf8ca6 0x35145828348811b))))) (q (q (q (q (w 0x34b46d784b1011a 0x12646a3818f16c6 0x3622046c0df007a 0x34b601e8dbf19e6) (w 0x34b46a2cdb70e71 0x34b601e817916c6 0x36ca6c4c84306f9 0xdbc128830b060e)) (q (w 0x1d643e58daf86e2 0x36ce30d8cf30f7e 0x109c0be84a5082d 0x35146d987f10d86) (w 0x2d8c0ab81791a5a 0x23401e8337031e 0x25c679408d81be 0x1fcc01e86cd105e))) (q (q (w 0x23604687430f7a 0x35e2696caf3186d 0x34c0244db38306 0xd2c0a78c7f01fe) (w 0x351c6a489190692 0x34b431940498932 0xbd44898ac10962 0x361c6c7849906e2)) (q (w 0x36cc6b6804904ea 0x24cc0be40498306 0x35343a140d38e86 0x60c0248d909a5b) (w 0x20bc6a9882c8093 0x20c43b388050e7e 0x35263dc81830e36 0x35363dd8a7f0e21)))) (q (q (q (w 0x213a6c3c9650e55 0x36ce0528d9194fe 0xdec40487651031 0x361c4b28db286f7) (w 0xf40528d4d007a 0x353601e8d9f1b6e 0xdb26c3cd910e55 0x1cd43a88d9185fe)) (q (w 0x35246a68d2c9b3f 0x37c04681830092 0x348c0f44049807a 0x7ec24c8af901ce) (w 0xc7c478810505e2 0x63c30b83cb011b 0x12418f8c2f0932 0x144c6a8854681bf))) (q (q (w 0x1124240837f11ca 0xaac17881fb011a 0x126408288f1031e 0x24e449d80df185e) (w 0x120206fc049063e 0x7a457c85130892 0x7ec6c581290082 0x23c4155861705e2)) (q (w 0x60c6178499020a 0x12418f893b01be 0x39e59982f081bf 0x2f62472c0a51a49) (w 0x1cfa691c2ab09ce 0x1d426a4cb631a4a 0x2d8c6924d4d9a4a 0x313c126894c9aa3)))))) (q (q (q (q (q (w 0x35466a8803c849b 0x36ce35b8bc10ca5 0x352601e8d491aa2 0x2d8c6a48d250e85) (w 0x4141264d25807a 0x1cbc3a28dae849b 0x55c5b183371aa2 0x34946a6803d0c36)) (q (w 0x2d8c0c780df0092 0x30dc6ae4d25807a 0x35243578d829a93 0x12c424186330c62) (w 0x35cc40184d909b6 0x1fcc3f786c3084e 0xf45b18d250fee 0x1abe024810501be))) (q (q (w 0x349638d8dbb107d 0x353649f882f107a 0x21426a8c2f506d9 0x204a6b9c71d1b76) (w 0x107c07483710616 0x27d451284850912 0xd8c38b87210e16 0x2fc444a470b9586)) (q (w 0x20a443b878d0e5a 0x1d52385cd730e16 0x2174430871f06c6 0x2946c3824d0e16) (w 0x36f43a1424d927e 0x93649f8d4d049a 0x3574385c23f189d 0x1c6c5f8883b0556)))) (q (q (q (w 0x1d9c418882d0e7e 0x41401e882f100a 0xf238bc1831ada 0x2b54617472191ca) (w 0x31046ae48e58556 0x35340de8c349a9b 0x1364212874d04f6 0x1d0438484b911ca)) (q (w 0x35b438b87210e86 0x41406f803d049a 0x363c35781830092 0x12601e86af0306) (w 0x94a06fcbff09b1 0xd4433382510036 0x39a00dc36f09b6 0x9fa126c17f01de))) (q (q (w 0x7645ef427f8402 0x5f419d82508d5f 0x13dc27986028e2f 0x23964f186cc8e43) (w 0x1ec4082831f01cd 0x28946d74d7399e6 0x1b042138d730fce 0x1d743ed87d50fae)) (q (w 0x360e0c7815716c6 0x361e5b18cf30f71 0x1eea6c7ca9110a1 0x1b2a679ccf31a36) (w 0x33cc6c34daf9a36 0xe45ac4cf396c6 0xbc45a581fb0902 0xc7c61788f10c2e))))) (q (q (q (q (w 0xf424c8cf3020a 0x361e2428d8899e7 0x36de0e282f505e1 0x36ee5b188d11059) (w 0x136426d83f71b0d 0x202421380b51392 0x346c4278d8f0c36 0x361e6db837087ef)) (q (w 0xfdc6d74d8f84a6 0x2d8c6c18cf31b76 0x63c0ab8049007a 0x20bc68d884087ef) (w 0xfdc6c1c7d919e7 0x1c4a1fbc049007a 0x36163ea87d71b0a 0x115c06183f319d1))) (q (q (w 0x57445384d909ae 0x1c6c1aa84b902b6 0x1d9c418882d16da 0x27c0528099100a) (w 0x12401e8d85191a 0xf46c183f70306 0x43400d40c38092 0x6e21387450e5e)) (q (w 0xad4240800916b1 0x30bc48981fb1696 0xc7c17888f10c2e 0x351c00d8735020a) (w 0x1cfc54887530932 0x363a00dc737007a 0x1d444b28735020a 0x1d0c35b8b630036)))) (q (q (q (w 0x6e02480c3007a 0x2b046a38bc70e99 0x1d0438484b91462 0x30ba0adc73f0932) (w 0x367c1b682f50eee 0x1c2464d835502b6 0x1cdc3a0801b0306 0x6e02480c30e86)) (q (w 0x1ce45bb88d10fe1 0x12401e801b0f9e 0x12629886188037 0x188c31383f11505) (w 0xd2461b8c7e8187 0x56c579873082b7 0xdfc28b415b921a 0x232c127415d870a))) (q (q (w 0x88c57a435582f6 0x11f40ad8d5f07e7 0x24345258d4707ef 0x28c6152877a88af) (w 0x12d426c83ed0959 0x2bce110834c9507 0x2db60038009029d 0xd2a674c2230ac9)) (q (w 0x8846424d859882 0x236a6c7caff069a 0x334a6d7c34b155e 0x546514db79026) (w 0xb243984ca38016 0x1c00481549b77 0x4464986729b7b 0x324e0058015187e)))))))))) (q (q (q (w 0x19d26e0c53f0c31 0x9fc2d34dc38526 0x283c175812a84ff 0x17a41d08d1707a2) (w 0x24e424d86190c2e 0x13245ab4dc5863e 0x244c0fd8bde9b8f 0x1cc46b54bdf8c32)) (q (w 0x3726072816e9ad7 0xf826b4c19f1ad1 0x270c255856d00c2 0x123c1f8844d0862) (w 0x1a1c34880b30c46 0x204c15985c90d02 0xbd417d88f10c2e 0x27d451283bb06e2))) (w 0x20c43b38499021a 0x20b441f84b70f72 0x2b3807a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,105564794527897),(14,79792683118722187589197838),(30,1425454),(31,9335115476167445512386),(36,1121528813870317752),(37,73450729886136926427529384),(38,7822338328240803946633),(55,129207784038539),(63,563013181447299101),(70,9187437916044978790553),(83,1582191371073917348503010435743750),(87,11678122127),(88,129758144512204),(91,1139543210903052318),(97,20771540470983943131799324541116284994),(101,282270278373146871828672757766),(105,10469769230),(109,950360688727310483),(111,1134986279256858716),(115,828762946816827406),(116,15052993570294320398402),(136,133604757151925),(138,43432789852177),(139,1139544311555612853),(140,53332421574685),(158,117570471193471488694116358),(164,1825580289944514897476308764278790),(168,12483526811),(169,125903880405126),(173,76473487382212898962440360),(174,15571148995),(178,121508115734677),(182,8966176068551893532811),(188,136352328237134),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(228,2089335797133173826439968242941962),(231,130306960687260),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(248,891353100192596835057327996998),(257,50029859676182),(263,2028404386284037923464322595741730),(266,10994520702001000833034),(267,10994736874783114616842),(268,10994736881380184383498),(279,837765199746654346),(280,1053937981860438154),(281,8633913992245169733770),(284,16107839632),(285,133606435250206),(288,8117409660680814100507),(294,828762939904483342),(319,72846488431838485972091024),(320,4868293345967603203088656224075916),(322,131954281660560),(323,8634112159971199967296),(326,562982392705753130),(328,16616688732438838669006218255830958086),(332,14757656497436332810258),(333,282280554095039643588122443794),(334,11289920815357093109778),(339,1099011913835520147),(344,837769598330101906),(345,41875732637878927480681313538738233405),(346,1089973376486105234),(350,112434676557185976996888658),(353,20771621605574722358532351492748804162),(384,544965794837422121),(409,9150454355355659141272),(414,2332724719933924086383570313297926),(415,20771215838525594552040946039781605407),(426,842198971391926294),(435,2515266397298923014271456770277404),(437,20771641885506027784754795814830178338),(445,128649035112515),(446,2515266406971510306941989988876316),(454,73753441131984548331741263),(468,1468216364308684806),(469,1468229558448218118),(473,126457260597382),(479,53332421509149),(480,132506990485703),(484,136903225057464),(485,9298262511619103187123),(496,12175328513094859710474),(497,99740291233318485568880710),(499,13691871370),(500,15705137290),(505,8929282580404407533741),(507,5132066194896352061680603759018152),(510,111612913737874),(518,139104597450925),(539,16912089118),(540,698116772222091343),(544,1522266157712302098),(545,1522279351851835410),(548,133055135768722),(555,626472924181683594682300809369),(556,133055471313042),(561,5111783787408652626005323712725159),(566,58830449516621),(574,1139547611231772903),(585,544997684231815238),(589,9187505488733100589209),(609,702630267856855070),(610,75264598406563314047271062),(615,16913244316),(616,62128917250065),(624,194620672491619),(625,194621209362531),(626,15705358563),(628,9335174029561080512725),(629,16242229475),(630,16242262243),(641,534854176828931903333271257224),(647,517972787932479526),(658,2454431560583041301546289728946210),(662,127008761258150),(663,2434166482744992868098160277864488),(674,1117024664621465768),(675,1080992019110232232),(676,74962293209726508034818248),(677,1117024664621220008),(679,37783212025555049519997010),(687,1049444828130189342),(696,2150183032896633045257726674427914),(698,136904701657289),(700,2271899778577775211286597128749090),(701,2515288693821595332952751874785324),(702,13429788193594314203180),(712,1135039063399415980),(713,1080994218401956012),(714,76171219020335037466517712),(715,1135039063399170220),(722,15906717905),(726,139104597401773),(738,9003029036946714148894),(742,544998782736703544),(745,2535600817311215543840439949131810),(747,297140974714950986839901093940),(748,20605488388510002600252167781001789506),(749,112434676557185976996626482),(755,76473561164708135369719965),(758,1121529912375042229),(760,1117027414004564148),(761,1117027414004367540),(762,1134986277444886544),(763,1135043461982617780),(775,1094503914618151085),(776,131957033476281),(795,14351864145614343323654),(796,1116998270905163831),(797,14499438098204019736582),(798,297135835857880420980431011864),(799,14647012050793696149510),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,117112015749264),(805,3350793),(806,837768498281513018),(809,53332488609809),(810,1094503917571121322),(811,14499591248083033849922),(812,2028392006581302911773276692037642),(813,102816082608267),(814,14647165200672710262850),(816,3350827),(817,11326751249810657181730),(818,75264524642109967362801817),(819,4362526761),(820,111612980969628),(821,80273610948638),(822,2028448957264014187361744988487686),(823,3318091),(824,14942313105852063088706),(825,1035908187906162790),(826,1089951383434608754),(827,623996742240588306150480822446),(828,30226244894692669781499910),(830,75264192600716640590872729),(831,1080944184179867760),(836,34458075586179676921987090),(837,824258249557745814),(839,76473745596115677668245698),(841,132506990739537),(842,702641815480746012),(845,8966180598543021744322),(848,132506655146185),(849,1139544312227061939),(850,1116972981198831736),(851,9335147005764091469978),(854,1053922586415644778),(855,73148535320217816925634729),(856,1090000867430719627),(858,702640713217220636),(861,9298244509318241714380),(862,129758144053347),(867,5111781311226121239412233716990152),(882,684627416971264024),(883,8412670172896100368519),(901,133603213631661),(902,8412557569709464420508),(903,76473450479740094625972418),(907,274752016016990222),(908,837771247530205330),(912,8121000024),(920,1026919683100868776),(938,563016481593065532),(939,1121528814205984976),(941,819735405792378934),(943,837749804301860922),(945,864771402066083904),(946,481935743771099215),(948,80273610948686),(950,80273610948698),(952,106114952462382),(955,98410317701146),(957,1053945129088696492),(959,977397129965658290),(961,626472622171585122908373622984),(963,133605831188693),(965,133605831123122),(967,1135006073687965820),(968,139103993299149),(969,121509726724252),(972,10402127886),(975,134702322532448),(976,109408387129442),(978,106115221397649),(979,1026942225639629000),(980,136905506963669),(982,9335147005764628537548),(983,73450729886136376067539078),(987,1040432131183337622),(992,819754099772031030),(1033,123617277192009961460531234),(1035,563009333156601885),(1045,1134987379708313724),(1100,508960089509019718),(1101,6980165699),(1102,1026942225639678146),(1103,1117019159009239136),(1104,1117019161626460249),(1105,69518842983037269615321177),(1106,1117024659184681049),(1107,50031738740758),(1108,136351925075990),(1109,12550815771),(1110,1121502422369714342),(1111,1026940025743884441),(1112,544999334170386520),(1113,8855473062466563088465),(1114,1080943081916342302),(1115,2028448957264014187371642338213922),(1116,824256599686439062),(1117,100617260703894),(1118,1094503914618134703),(1119,74962256293719262832951494),(1120,1026940026280878283),(1121,4787213233618450788608549353701516),(1122,133605830647955),(1123,1058448728514674830),(1124,12550619179),(1125,12549709851),(1126,828762948495417479),(1127,1080949679992873053),(1128,50031738740750),(1129,58827831894030),(1130,837765195383422990),(1131,544997683292143673),(1132,544997683829014593),(1133,8965991420966902775942),(1134,544971292731129894),(1135,68723839295544),(1136,9298276039463032791218),(1137,109962371203209),(1138,648571128201338906),(1139,30238650343438),(1140,837771247731761298),(1141,139104596893867),(1142,1139543212648366288),(1143,1044962122311065775),(1144,136904768422041),(1145,1139547611231568050),(1146,1085494518957400233),(1147,80273610948704),(1148,16980345005),(1149,101714959458342),(1150,16980418780),(1151,136905573728409),(1152,9187573024583421583511),(1153,1116998272918749241),(1154,1044962120432017583),(1155,14315123807345938333762),(1156,9334921798841869369497),(1157,139104932995265),(1158,2072805),(1159,7121285487298574753916),(1160,58639802166859630468505734),(1161,1139547611231617208),(1162,12550815917),(1163,16309330098),(1164,12550815883),(1165,1062978718233223343),(1166,1139547611231699122),(1167,1094504467595583658),(1168,1040432130981970062),(1169,1134992872366907451),(1170,8389140509),(1171,8929061886975671803965),(1172,842269348726947979),(1173,15503745190),(1174,783706608773414958),(1175,1089999759597133854),(1176,116560246309013),(1177,85768349671451),(1178,16309330130),(1179,8633918500243850543278),(1180,16711983288),(1181,842274297670213779),(1182,414381198463688733),(1183,16912711773),(1184,1135039063399211180),(1185,4612167936026263920666),(1186,1116994424628682904),(1187,1035929631336022183),(1188,9187573055923462799573),(1189,102816753819802),(1190,1094477526070509718),(1191,139104597213340),(1192,2170465435547780508135207559380998),(1193,128101225758776),(1194,544999333096259609),(1195,1135043453391888414),(1196,481917598876090382),(1197,116004651491354),(1198,463901001343385614),(1199,544999333096251417),(1200,864759853166862395),(1201,129207784136843),(1202,8120705079),(1203,1139543212648317098),(1204,134697892724786),(1205,96218408665131),(1206,16980344949),(1207,62129387085841),(1208,1139544862318485724),(1209,864757652734271518),(1210,1116999922856960055),(1211,1117027414004408500),(1212,79171280035855),(1213,1139477232688496696),(1214,8855491064220957352039),(1215,517946946456313882),(1216,3984978655114472939567),(1217,16980476021),(1218,16980344941),(1219,1085497268072218825),(1220,463901551636135983),(1221,132506722107501),(1222,131951059804241),(1223,1135040155125456974),(1224,563012083009683516),(1225,100617059377302),(1226,68727060914256),(1227,1026942225236975816),(1228,1121530463137759433),(1229,70125667395848190443806784),(1230,1116998273120706712),(1231,106115020095641),(1232,133605830836371),(1233,7084382990303103352984),(1234,75264635363109006095352008),(1235,136903694680233),(1236,1058442130840731787),(1237,8486326530506415587462),(1238,1040432130579177622),(1239,74962256293719262833090758),(1240,133603213631642),(1241,4612167953620597465117),(1242,136905573867689),(1243,136905573990569),(1244,14026547292),(1245,73450914385104509913620614),(1246,1094498968359362743),(1247,828762948898046099),(1248,563016481593032760),(1249,563003285842837578),(1250,16980541549),(1251,127007620407462),(1252,66526963687497),(1253,68723839270941),(1254,134156726853715),(1255,134698295427160),(1256,508960089509019662),(1257,563012083009732682),(1258,106115221397657),(1259,414381198463688735),(1260,8120705049),(1261,3948017612972643049501),(1262,481939042305957930),(1263,571997214079711165617330774162),(1264,134702725243050),(1265,43432789884945),(1266,32437673631766),(1267,4464621029226963206169),(1268,563003285842771994),(1269,96218677321870),(1270,43433863667738),(1271,262466865186225991416331452422),(1272,1099011914909311159),(1273,508966138433773641),(1274,68725987041368),(1275,508966138500882511),(1276,563013732344275035),(1277,1139547611231781084),(1278,66526963793945),(1279,106115154313369),(1280,133605831155925),(1281,109406776320014),(1282,563016481593196636),(1283,1121523865061089449),(1284,62129655521359),(1285,8707700967988775362590),(1286,102815746990219),(1287,8486331036855090659496),(1288,12027736547206386761800),(1289,409860005039521823),(1290,100616656699542),(1291,127558852821161),(1292,1121530463808970968),(1293,1040455771153162409),(1294,136904701657257),(1295,1121529913046130869),(1296,118761349890119),(1297,136902150955161),(1298,68725987041360),(1299,14563418204),(1300,14832836705),(1301,414381199000559645),(1302,62870046267194771252543623),(1303,1080992019110232231),(1304,8966171564952132108460),(1305,1121529911972389045),(1306,508960090381549647),(1307,810743601982406702),(1308,9298276039463033012434),(1309,563012082338586703),(1310,66528037625936),(1311,544997684231807055),(1312,139104933011692),(1313,4612194984016132972623),(1314,360331405865246737),(1315,436892599530545169),(1316,114907354505307),(1317,1121523315305160857),(1318,563012082808397901),(1319,30238650351641),(1320,1121529911972421813),(1321,100067236438150),(1322,118761349242903),(1323,14831853648),(1324,4362526745),(1325,101167352135815),(1326,1121530462130938039),(1327,1121523315305275561),(1328,73448811145479500027363354),(1329,41210997066852412905024768521708699798),(1330,508950193568358414),(1331,508950193568473105),(1332,623997044324487282064988283088),(1333,824254399454986286),(1334,76473708765688922161709228),(1335,8965991420965225054342),(1336,136904768684201),(1337,837753101695549498),(1338,15905726544),(1339,129207783759947),(1340,9298240006267967611082),(1341,98967523491870),(1342,7181434955),(1343,50029859676174),(1344,2271899778577775247328590166507564),(1345,53332421484570),(1346,1094504467595583690),(1347,2535581007851665260734022372622370),(1348,563012083009781840),(1349,6789226010846232436778),(1350,136905372663977),(1351,9187451394952519974969),(1352,8389140539),(1353,1121523865061171383),(1354,12550619187),(1355,106115154288793),(1356,16980541533),(1357,1139547609419415733),(1358,1139547611097038878),(1359,901257829432717505183217172523),(1360,139104530219221),(1361,76473450448210498852290754),(1362,66528037437481),(1363,130307362480202),(1364,1139531660124684344),(1365,1094475876803190934),(1366,252231819058208793),(1367,129205166907531),(1368,74962256293719262833041608),(1369,1139540463869247693),(1370,563016478237351977),(1371,1121523315305357481),(1372,563013732679901276),(1373,9335079443521531822237),(1374,9335115476166841483421),(1375,16980541613),(1376,62128917282895),(1377,4612231007314788229180),(1378,1053945129088696491),(1379,1135039063264878779),(1380,9335142504913780211913),(1381,1012658830855501810954313785354),(1382,1094477526137757862),(1383,8560329705972183711912),(1384,8929061901822569136274),(1385,864759854442192960),(1386,1515585),(1387,1121521666105114818),(1388,1135041812513890484),(1389,139104396075228),(1390,139103993299117),(1391,136902150979737),(1392,76473302905787504613982402),(1393,623997044361371742119478616244),(1394,62128917250127),(1395,119309361143986),(1396,136355549880520),(1397,1121523865061171353),(1398,74960485185552973719994464),(1399,1139547610493149365),(1400,139104932823221),(1401,102815948292235),(1402,1089973926376145066),(1403,842273746773524627),(1404,1121523315103948953),(1405,102816082509963),(1406,118760544583763),(1407,102816619602074),(1408,10402127894),(1409,842270990544396313),(1410,11476000782),(1411,1116992773347090489),(1412,563016480385097753),(1413,1094503917571096746),(1414,9150404769024406110233),(1415,819713961355730998),(1416,66524816048153),(1417,123615100291544634567647238),(1418,68725651284021),(1419,122407096840658888262115334),(1420,35738087759897),(1421,133603213394067),(1422,129205167055002),(1423,1044962122311000233),(1424,129207784259722),(1425,1121529913046163637),(1426,73753440677124285508771914),(1427,12550750355),(1428,614091105752709613889171071176),(1429,4612167953619255418909),(1430,869296444452053046),(1431,17780452848007418070235588965379039238),(1432,977381181140508729),(1433,11207565326),(1434,522480785270726711),(1435,1103514961828012178),(1436,114912589840528),(1437,873796744135131270),(1438,8966135548799832473746),(1439,16616688737389691836617105506075492358),(1440,1040432681274695830),(1441,7158124910807975280774),(1442,8523413684433464967302),(1443,8523413686082732408966),(1444,65289336892081614470955143),(1445,134704335896755),(1446,6715317457704568078383),(1447,15369437304),(1448,517946396499173414),(1449,1035927976296177703),(1450,1121528813870399654),(1451,139102986543277),(1452,8597079050343285055622),(1453,522480785875066930),(1454,9335174031210079281335),(1455,1139547611231772898),(1456,129207784546474),(1457,9664061455),(1458,43433863667734),(1459,56628540203022),(1460,1135012665723912256),(1461,563003285842837530),(1462,10470252679),(1463,102265051004955),(1464,136905574121641),(1465,1085496717980573866),(1466,129207784399018),(1467,105557411618831),(1468,1089967324742025232),(1469,1089970077414260850),(1470,1026926829993582734),(1471,68915929924028158407205010),(1472,9298276039463032750258),(1473,98967590600734),(1474,4169446099150908809230),(1475,1139547061408850093),(1476,1139547061408858292),(1477,100617260679321),(1478,864790096045736000),(1479,864749957629435968),(1480,1116998273120755879),(1481,1094503917638443174),(1482,134156727574675),(1483,1139539913509134509),(1484,1139539913509036205),(1485,102816082665626),(1486,102816753819818),(1487,1134992874514653275),(1488,9150287705671201398812),(1489,1116976276981891161),(1490,837755298839748666),(1491,481935193277063238),(1492,481935193277063182),(1493,100617260753031),(1494,9187505475537685807239),(1495,138548934877277),(1496,1139544862251368620),(1497,878308042290356396),(1498,1058470169796796554),(1499,1058470170803527855),(1500,1053911039865626654),(1501,544997683828563985),(1502,139104932954293),(1503,9187577558973266985127),(1504,138544975421470),(1505,134702725243019),(1506,66528037666919),(1507,132503231930398),(1508,134705611301043),(1509,73148646198803254827434014),(1510,119309361143974),(1511,481935743771074586),(1512,486447590205251631),(1513,1094503917571219657),(1514,138554573168844),(1515,133605830836307),(1516,76171477315281164491440278),(1517,9298212923638247186507),(1518,1103483076057931942),(1519,626472923480504640305651679401),(1520,8486475166888049688710),(1521,7969822195093433688199),(1522,586850075887736166076705276042),(1523,76472675432724834878128272),(1524,132504104632350),(1525,1121502422503882782),(1526,7158178969947227742342),(1527,1085473625283657782),(1528,2332724721747607905148502559416349),(1529,76473598022154291630325941),(1530,4362559517),(1531,1080994218401956011),(1532,73146875099735434166681735),(1533,563013731270271005),(1534,517972787999858726),(1535,1134986279256858705),(1536,14027415690),(1537,129207986045132),(1538,15772459234),(1539,1925349),(1540,7121276478999942758446),(1541,75264635363083714307678375),(1542,75264635363083714307678358),(1543,9150666051479267508390),(1544,7158160953349493571718),(1545,62127843434526),(1546,8707921672960638042284),(1547,8966180598543021457582),(1548,1121530463808970936),(1549,79172421288017),(1550,828762948898177171),(1551,9187523484988258820246),(1552,9298240006267967209642),(1553,4624869764775942602002249773301894),(1554,1116991675178483832),(1555,481935193411280922),(1556,85772310077578),(1557,1049431082355728518),(1558,102816283811987),(1559,101167352135833),(1560,76171477315281164759933111),(1561,139104395952301),(1562,9335169527061702672557),(1563,130304678707373),(1564,8966153550553824026798),(1565,76171477310752275358351477),(1566,8412584591307429724294),(1567,124806650757288),(1568,8412557571359201657000),(1569,564559297457987292910505246854),(1570,9298249016208954138736),(1571,544999334170386488),(1572,1012654900665982928595003260938),(1573,62128917282833),(1574,8412584595156257628305),(1575,133603213631658),(1576,101167352135827),(1577,1094477526137757831),(1578,1053969871388590215),(1579,481935743770673178),(1580,72544293951494368339001514),(1581,102816686727315),(1582,1139547061408399533),(1583,9335169527061636006068),(1584,1135039063265132714),(1585,1040432681274720431),(1586,69823878640316744065187990),(1587,127008760971415),(1588,133606165790750),(1589,9298280542513306992820),(1590,72844606746842780149285016),(1591,1121528813869793431),(1592,1022419932166848682),(1593,1121521114201645228),(1594,616567892008974100318041473176),(1595,810742502202212376),(1596,1053941280395296874),(1597,824254950418882710),(1598,409871000759689233),(1599,1026919682631098536),(1600,76171477315255875388407976),(1601,623995229164649726271867469996),(1602,98967590600782),(1603,1035927975088218151),(1604,98967590600800),(1605,85765866643483),(1606,85765866643470),(1607,4243215040154167599151),(1608,481918149437308975),(1609,5050916747323688632475662165540966),(1610,1139547611231748280),(1611,3948017612972643278879),(1612,66498447125093785481150608),(1613,85768014356507),(1614,6862891406993494630427),(1615,69518842685763405895426071),(1616,8633895931661399801870),(1617,8412526040113757683728),(1618,1035926881885814886),(1619,56628540203050),(1620,8634112156677161304111),(1621,8486340022605814620207),(1622,481917598876033041),(1623,16616688737389691984191060295848968198),(1624,1139544311555645621),(1625,11476000806),(1626,35738154885145),(1627,1135039063398908045),(1628,873792346222944394),(1629,9335115457474271305909),(1630,52779712503823),(1631,16711983320),(1632,25840603807761),(1633,864776898751496248),(1634,8634112154469883305998),(1635,837769598330101899),(1636,138555110088899),(1637,1121498023584800846),(1638,1099011913835569335),(1639,563012083009576977),(1640,409860004838105105),(1641,123315045737123898500644930),(1642,6863017558368784269427),(1643,123617129618052973334986786),(1644,34458075586179676921987099),(1645,5132056293794110810345937164583078),(1646,20106601885204116591857456178595725346),(1647,126456052375686),(1648,106115020071065),(1649,1121529912375124149),(1650,563012082338586641),(1651,117570471175457090184601610),(1652,1062978719843836077),(1653,562982392370028573),(1654,2312442310632799041287007601115154),(1655,139104933011676),(1656,1067415241073893455),(1657,52780517941279),(1658,16624574905800796888358939),(1659,16624611799288943837659150),(1660,16616688732437931716369072554770653190),(1661,544988887400448073),(1662,136902151151776),(1663,563013731606028348),(1664,122406174417886809864421391),(1665,950361788171845811),(1666,1115127104275570415033066199727847730701328394),(1667,73446855664506345412321311),(1668,15772237997),(1669,5111783787408652626005323712716967),(1670,139104060121269),(1671,76473745663674069454094493),(1672,626472924366146514227314466984),(1673,9335147005214604058805),(1674,62129387085903),(1675,1121523314298642585),(1676,468430992672677961),(1677,409871000759820319),(1678,73146875104243433854066857),(1679,75264524651099022461124776),(1680,1135043453593067613),(1681,623996742166823858299408408726),(1682,76168082564861522787024961),(1683,102816082534539),(1684,68915671624575129729958038),(1685,76473708517959602950963354),(1686,85768350064687),(1687,1058458625931321514),(1688,702630266581557309),(1689,960671696029278924051612762146),(1690,14955417426364607916704153666395979791),(1691,138548934877264),(1692,1058458625931436205),(1693,12550774938),(1694,9039931519648602062987),(1695,1121523314097201318),(1696,995398333932773533),(1697,68725987016721),(1698,136352328237086),(1699,1139547609419391129),(1700,71637267369738137735733398),(1701,9187577551825501847724),(1702,68915671624570731414888598),(1703,76473450448206100000424093),(1704,12415672380),(1705,2028481148238286020342419254665245),(1706,163424406938721689829441093638),(1707,1085492866602918033),(1708,9335119933581074186256),(1709,599233706930433094748199051295),(1710,68915671624574030218207382),(1711,8707921674059747000488),(1712,626472924255488591974731628697),(1713,139104059400272),(1714,43433863757841),(1715,9150404794861318774800),(1716,7158165463545855164550),(1717,564559297605610791693488291986),(1718,16980418716),(1719,138544975315022),(1720,4612167956919938072655),(1721,616550360259727909576281153550),(1722,1135012665723846720),(1723,6442663950),(1724,819740900598595631),(1725,1080969472074711069),(1726,1135039060378878064),(1727,1116971876787609616),(1728,128653330219100),(1729,102261024219167),(1730,8412557571358731862170),(1731,100615380803623),(1732,307037240588872625725987373084),(1733,134702188167317),(1734,7084252335878412034079),(1735,6899906534668493742158),(1736,66524816048183),(1737,12885540920),(1738,131951059804252),(1739,1080932637562642512),(1740,66497819940297229111386126),(1741,12885688376),(1742,85772310036623),(1743,1116992767508578334),(1744,1080949679992332315),(1745,1135043457754038337),(1746,648571678829961246),(1747,102815745957902),(1748,134702725242907),(1749,102807491567630),(1750,563003285842812945),(1751,73450914385104508437086342),(1752,8412557569709867106472),(1753,1134986277444771870),(1754,136343804370974),(1755,20771215915288153484462613428554760226),(1756,136351656394817),(1757,1103507265045233832),(1758,12483518599),(1759,7084198295983297781824),(1760,1121528812863422633),(1761,73145399157525008074858547),(1762,42041886191827449429496972503795630233),(1763,139101979648157),(1764,8117382631936224346265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1966436,get4 s1966436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1966436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32142ce853f1071 0xd9c28f8235047a 0xbd417d82f711e2 0x20144168d5306e2) (w 0x186c6a388310ece 0x126419b803d0566 0x363a159c36f0f72 0x362c247c769029a)) (q (w 0x23c430b81fb005a 0xbbc09581271276 0xacc082831f05e2 0x36aa159c4990036) (w 0x1a1e01e8681814a 0x1a0441e42b38566 0xd9a159c2b3007a 0x5dc11b80c916d6))) (q (q (w 0xd541278caf17e2 0xbc415581c51076 0xbd4183830b185e 0x2014416833706e2) (w 0x27c08288310ece 0x25943dc836f1b56 0xace01e82b30d0e 0x19ec10c895d0755)) (q (w 0x4fc58b86450cbe 0x3ea10cc3770276 0xaac6ae40fb8c9e 0xd560528716860f) (w 0xdbc41687d7007a 0xb45ac848086cf 0xbc40958b4b03f6 0xc7c4788c2f0c2e)))) (q (q (q (w 0x339c33386408c9f 0x1d9c402809902f6 0xd4c1a888d11062 0xdbc0a087b9007a) (w 0x346c6b9465f8faa 0xacc1b3865f014a 0xd543f34687807a 0xacc1b3865f0d0e)) (q (w 0x290232fc36f007a 0x126432746878b0e 0xa8c617464f820a 0x346c41e46918622) (w 0xd9c32f864f0fce 0xd9e159803d0036 0x1eec17f835506d9 0x1ee232fc7d7105a))) (q (q (w 0x25943d84b5992ca 0xf432f8b591a36 0xdbc1aa882c8cbf 0x2b5412643558fae) (w 0xf432f87d5014a 0x8441f084ae995f 0x19bc68083450192 0xc2c61781af0516)) (q (w 0x2a0c04c837105ea 0xd4c0a0871702f6 0x20c43b3880506a2 0x32bc68d803d06aa) (w 0xacc1b3865f06aa 0x672159c36f007a 0xd561a4891914b6 0x6e414f8311141d))))) (q (q (q (q (w 0xf863cf85f086cf 0xacc01e8681105d 0x185a2f8c2b30fb2 0xf2c617465f8796) (w 0x126418f808d0c2e 0x161c1f38566811b 0xd221e5cdc70446 0x7dc28c46818aba)) (q (w 0x2944694717840a 0x32be34d86328f3f 0x17c2680cd1b105d 0xace01e82b319e6) (w 0x51a2f8c4251329 0x51e066863f0ca2 0x12dc492876513d2 0x1946109863f87b2))) (q (q (w 0x2ef65de8d611a8d 0x33ce5c482c90c5d 0x12c42a989cd0ec9 0x17745208cef0ad6) (w 0x351c6a549cd87b2 0x2d7c2c385850936 0x93a24dc5dd1482 0x3f43354d53838a)) (q (w 0xaac1168d5d0202 0x2e22080cc4f0c1e 0x183c1834d5d9976 0x19440518252860f) (w 0x1641284d61849e 0x72c328863f13d2 0x1cbc3a983d91ac2 0x1cd43a0873f0e76)))) (q (q (q (w 0x1d245258a7a80b3 0x2bd4104824f039a 0x1cd424c89cd1a8e 0x36d43a0874b0e7e) (w 0x1d2c02c87350e6e 0x142c10486bc80b3 0x1d3231fc1cd049e 0x18fc3a485311a2a)) (q (w 0x147c2e486230ad6 0x1d4c5e088f10c2e 0x1d2231fc4990e7e 0xa2c11d82dd039a) (w 0x2e0c111834915ea 0x18fc17a8325065a 0x8ee39a8db50e6a 0x2bd43a48209194d))) (q (q (w 0x126424d8bbd08ae 0x115e39a87470e7a 0x12aa31fc42119f5 0x36d219ec4ad067a) (w 0x1cd402c823b08ae 0x361c6b040598e6e 0x1d04082873b0e5e 0x30ba11dc7530e7e)) (q (w 0x23430b81271b16 0x2360828499063e 0x7e46e28dc71705 0x30bc09582f11b16) (w 0xc7c6a38617024e 0x7e6082873d0932 0x313c4a682091aa5 0x1d2447a8d2888af)))))) (q (q (q (q (q (w 0xa7c3a6892f186a 0x15ac6a48a090aa6 0x1cf422b84ed1aba 0x8ec0fc874b0e8e) (w 0x1d0439b874b07b2 0x33a211dc1050e7e 0xc6c2d88b8309ba 0xbcc178828b053e)) (q (w 0xd34097833c88af 0x93c12982090146 0x12242b58457038a 0x255c3a889f50c46) (w 0x1cbc5e08753011a 0x1d3c082873f0e8a 0x115e3a087470202 0x15ac2bf8a090e99))) (q (q (w 0x40422b81f91aba 0x1d1c39f80590476 0xacc39987370e7a 0xcb46e040598036) (w 0x7e62f086168203 0x20e211dc4b71105 0x20f222bc8370ada 0x1a52328c7b905fe)) (q (w 0x1a56008800b002a 0x19fa35ec21113b9 0x23d6008800b002a 0x210c3b58809116d) (w 0x21ac40e88b6939b 0x2f245df4a7b8f02 0x18a420f8578977b 0x12dc42444d589aa)))) (q (q (q (w 0x3844744bc99116 0x1702653c5bf0b82 0x180a674c5bf1a06 0x29042218751090a) (w 0x24bc26f85050d1a 0x14b406687490c8a 0x12c455d8765095a 0x18bc31984dd0b92)) (q (w 0x28c2b58559038a 0x26041ec824f013a 0xcdc3a5821111aa 0x1d1c39d872f0e7a) (w 0x15fc13a8a0a8887 0x13740584505953a 0x18cc2e484c90b62 0x1d34504856b0c5e))) (q (q (w 0x126c3a782930a0a 0x1cf419b864f0e6a 0x2b2224dc73f0e8e 0x2aec2198bc70bca) (w 0x15fc31786331416 0x2362282c7470e7a 0x14143a688d5884a 0x1c24221849b0ea2)) (q (w 0x1cfc3a0833717ea 0xa2c26e85c48937 0x32442ac843b0b56 0x172410883d90eca) (w 0x1cd41058a8a8a0b 0xbfc185836b09aa 0x23fc3a8863f0bfe 0x141446f82f50582))))) (q (q (q (q (w 0x2f041ab8cff0b92 0x1cfc3a0849b0ea6 0x1ccc397873b0e8a 0x16602c801b0566) (w 0xfa160c1450c85 0xf8431743c98792 0x126e351834887c3 0x15642a982090ad6)) (q (w 0xf8226ac4dd09da 0x1d0a282c80f195e 0xb0202cc2b300b2 0x2acc05842b38286) (w 0x34244e38b388583 0x2d4464981c504ea 0x14041e482f5065a 0x2d9a1e4c57f0eae))) (q (q (w 0x4bc1a645c596ee 0x1fe42e287948d47 0xf544e887fc8e67 0x1fe246cc56912ce) (w 0xe822e2c7b30b8a 0x156c24d49c78a86 0x4bc353455b8ac2 0x1ccc3d945618302)) (q (w 0x9d436146a780b2 0x2ccc28e4733884e 0x1a7c67385609417 0x84c2b5857d0f9e) (w 0x15642a98211041a 0xe8c50584dd09da 0xf644e884170836 0x1fec3d987eb0ec2)))) (q (q (q (w 0x282a106c61b0f2a 0x8343f842138746 0x1fbc35387390fe6 0x83602c879516ee) (w 0x1e54109c2130835 0x1fbc3538b8f0ac3 0x15f602c879516ee 0x1ccc15285351719)) (q (w 0x15ac104834f0b4e 0x1ff420e812f0f9e 0x27a44eb85530ab2 0xf6425b89d1082e) (w 0x2ddc3f787390fe6 0x15f427687f109ba 0x1fec353820d1006 0xb8a106c0590f2a))) (q (q (w 0x29dc2ce457d8516 0x147c3fe87ef0ac2 0x1a9c24c867d0cca 0x1643ca8b77041a) (w 0xfdc1e487ce8ccb 0xf263d987ed0fee 0x88c2e48b350f9d 0x27441ea856711d6)) (q (w 0x2e342c383c90ffa 0x1ecc3f787f31a8e 0xfcc3e743c99496 0x16c41928293171a) (w 0x1ecc3ff899b11e2 0x50410c43f38932 0x82412a81cb067a 0xedc2b585770ace))))))) (q (q (q (q (q (q (w 0x28d42ce841907aa 0x14c43fe842513a2 0x200c25b83f30a3e 0x1fd424c8a4b0792) (w 0x153439c87f30ec2 0x13743ca8b770fde 0x1a9c33284e70ffe 0x1fc402c87b3041a)) (q (w 0x2c142b441cb80b2 0x1fbc3ca856107aa 0xa4c4c185b08433 0x82467b85b08793) (w 0xd2c1a485c9025e 0xf243e78cf30c5e 0xf262bf87ff0e72 0xd140c085cf1a09))) (q (q (w 0xa4c0a083010b62 0x129c54a85b48603 0x2ddc39c8181025e 0x2a621f9c7cf0f2a) (w 0x122431f83b9139e 0x3e4322867b0756 0xf6c18083f301ee 0x1fcc3f587610fea)) (q (w 0x1e545bb87ef0e72 0x10944e884190fe2 0x14043f983c90ffa 0x20043ca8b770fde) (w 0x3e419e43018ffe 0x18fc1a5812f0302 0xa4c3e787f1096e 0x200c2e585b10516)))) (q (q (q (w 0x137427387ff0602 0x1fcc3b087f50432 0x2ddc3f787390f66 0x2d8210cc8010f2a) (w 0x72c10c43019376 0x72e10686a700b2 0x3532106cb770f29 0x1b0c3e7873304f6)) (q (w 0x156421387fd0422 0x1fc41ec8ba913a2 0x1fdc26f8b77020a 0x2e3210cc7ef0f2a) (w 0x1ff4361827b0e66 0xf6420b89d1084e 0x8343f786910fe2 0x1fec3f982190ffe))) (q (q (w 0x83602c81cb0ff2 0x24ec1038b971ad5 0x23c40958367011a 0xc7c24c81050c9e) (w 0x72c3f687f70036 0x8662758059041a 0x200c2b585cb13f1 0x1f3a1b3c8d90aca)) (q (w 0xc4439882231426 0xbcc178828b0636 0xd9c1048255038a 0x41439c8b770fe2) (w 0x1ffc27582191002 0x1e540e587f30fee 0x86602c87ef041a 0x39a1d5c5b90c29))))) (q (q (q (q (w 0x346c3ca40e7820a 0xf263f887390fde 0x2e341e4860f0f9d 0x1a443ca80e70636) (w 0x72c3ca821916ee 0x284a106c20d00b2 0x371c07642198422 0x351c0938c651276)) (q (w 0x1264082864f0742 0xf2668b831f15f2 0x2321f9c4b90e29 0x1fdc00d864f0792) (w 0x8340e580590fda 0x1e545bb82528037 0x72c08282f1038a 0x1ccc3fe408d80b2))) (q (q (w 0x276a1fbc4250793 0xfdc5d445618972 0x23418d8311171a 0x72c3f98b770fe2) (w 0x1643f787950ff6 0xe8c2418afc811b 0x1ffc20d89c11386 0x8241a445cf9002)) (q (w 0x18cc3d385668c9f 0x200c45784970b0a 0x16c421d85cb0902 0xd9c26e85150b6a) (w 0xa2c0e282550412 0x1fb43fb8c2f05e2 0x1ffc3f88801020a 0x1996582856686cf)))) (q (q (q (w 0x173c31183d50ad6 0x2e1c40184b70b96 0xbd418d8311171a 0x4145bb87f106ce) (w 0x72c3ca87f30ffe 0x23400d8801041a 0xb0218dc0590fde 0x139c6898b8d0b0e)) (q (w 0x2c2c1ea89e886cf 0x173c10483448b9f 0x2f643e7828b0282 0x26b41b388031a46) (w 0x139c08287390fe2 0x8340e587f30636 0x6e02c808d0036 0x545c18dc30431))) (q (q (w 0x1934005801118f2 0x133431940598f82 0x1641ca824713aa 0x351c49c82010a8e) (w 0x23c4485849909d2 0x72e11f8c7e811b 0x23457a820d8402 0x24e424c88f11a8e)) (q (w 0x1f6c5f88712811b 0x33140c987370fa2 0xdd40c48b6304a6 0xa4c10c431b99c2) (w 0x1f0463c8b8306cf 0x25622e7c31b0c9a 0x20ec44380a5039a 0x1f943a787c910fe)))))) (q (q (q (q (q (w 0x33145b387de8cfb 0x9dc4c68b631942 0x31742e746a784f2 0xc6e33e831b0d4e) (w 0x5f42588bcf0e95 0x2bd44f0812f0c62 0x2d8c1288209069a 0x27541ba81891af2)) (q (w 0xf8218dc08d0636 0x29f426f85530ad6 0xc6c42c885d10ae 0x23601e801b011a) (w 0x1ada18dc0a51989 0x5f43a043e1884e 0x944104834d025e 0xdd40c485cf96c6))) (q (q (w 0x23401e801b1952 0x1f14647887a811b 0x25442ac46a78fc2 0x1f9c012852707b2) (w 0xa5414787d50fb6 0x2d44170850b06ee 0x137c0e6850f05ba 0x1ec435e87b8804b)) (q (w 0x1f0a012c4df004a 0x943ef874906ce 0x1f5a012c67d0d4e 0x211c3dd81cd16a2) (w 0x2e22012c0250cfa 0xc9c190802502b6 0x6c04682f50656 0x29441b408d807a)))) (q (q (q (w 0x142c5b384df125e 0x56e0e688f10a3e 0x84426f8b0f0ab1 0x56c3d887b90f8a) (w 0x2754391415b8cfa 0x220c1498c9106ba 0x1f7c3e1887b10fe 0x1fc4ea8724851f)) (q (w 0x1fe3f0888b1092 0xd142ac84a70b69 0x16c2253c2110526 0x12dc19e8559165e) (w 0xe9c1ec82f90bfa 0x1f543ae87e70fd2 0x143c1dc8377094e 0x137c28581f309e6))) (q (q (w 0x5dc4ab43b9839a 0x9541a282e30b62 0xee43eb82110526 0x1fe0e6807f09be) (w 0x7241dcc0a504a9 0xf7415c82970e6a 0x15542ac85b10ae6 0x1f3410884df0b96)) (q (w 0x1ed43dc87c50f96 0x19f403f87b10f7e 0x1fe147815b004a 0x21240adcd5b0e95) (w 0x6f4164877a8393 0xa3e575861515b2 0xa5e0e68bfd0391 0x1c4439a89b30f75))))) (q (q (q (q (w 0xa5c3dc87c50f9a 0x211c4d98748852f 0x21ec1eec8830e46 0x213214bc297106a) (w 0x2254394874f1366 0x147c14b883b110e 0xa3e01e8a23051e 0xf6425688cb0ab1)) (q (w 0x27546bc8b9f09be 0x95414a89508bfb 0x189c05285b106ca 0x2ebc3a085270b96) (w 0xe9c42788510e3a 0x143c1bb84df09e6 0x27542fe882d039a 0xa2c48a877a86cb))) (q (q (w 0x1f2c3e685cb0b62 0xa5c14784df06ca 0x23403f89d50392 0x20d203fc03d0036) (w 0x27540e4807f07ba 0x1fe00d803d011a 0x275439489b30e9d 0x20ec4438895109a)) (q (w 0x1fe046801b00fe 0x172c139897d0c09 0x222443d888b18f2 0xa2c5628af48393) (w 0x94147c1cd05ba 0x1fc17a832b0642 0x2bd214bc01b007a 0xc8414b8b2d047e)))) (q (q (q (w 0x1fc17a832b004a 0x21f214bc03d0036 0x2744311841d1316 0x2941ec84b71752) (w 0x181428f8749108e 0x220441a88830b96 0xc9c04681c9052e 0x1fc17a832b0642)) (q (w 0x21fa0e4c01b007a 0x940e487c9051e 0x1fc17a832b0642 0x2bd2012c03d0036) (w 0x1f6438f820919c2 0x29f425389b30ab2 0x218426f87431082 0x21643de885d10ae))) (q (q (w 0xf400d8025105e 0x346c3a54025811a 0x20dc42487e100ff 0x13ec62e8058811b) (w 0x27541958327159e 0x24f202cc4ed19c2 0x72638487370972 0x7242b083670e25)) (q (w 0xf400d83d900b2 0xa4c10c873e851f 0x234012828f0faa 0x1584388428f807a) (w 0xa3c3dc873500b2 0x6c01e808d004a 0x2d8c052855e851f 0xa5c46987d6852f)))))))) (q (q (q (q (q (q (q (w 0x6141ba8327159e 0x2d8c469429799c2 0x1a521b2c3750312 0x303c61a8b830266) (w 0x2d4456781c509f6 0xbd419583270642 0x8441498365068a 0x9427682970fae)) (q (w 0xf4147801b011a 0xf76099817c86cf 0x1cd405282970e22 0x9427683670f62) (w 0xf4147801b011a 0x20da046c28f105a 0x2b3a03fc7e100fe 0xc9c3a8895712a6))) (q (q (w 0xd9410c82f50656 0x84a147c03d0526 0x1f5401e83d9014a 0x84e00d828f0e6e) (w 0xf6425b89d70e69 0x84c3d887b90f9a 0x94276803d00fe 0x255c302407f811a)) (q (w 0x2b3c28f879f0ea2 0xd9417a832b064e 0x84e00d87d7007a 0x20fc1088293067d) (w 0x20143b388310e7e 0x1fc42482130faa 0xf42768025011a 0x317a03fc07f0f76)))) (q (q (q (w 0xcac190890f186a 0x1ada046c61b06ea 0x105c21386b50ac2 0x56e5b1815b07b2) (w 0x6140c485cf1af2 0x1fc01e801b011a 0x2bd427d81ca811b 0xdd41938321159e)) (q (w 0x56a147c01b0427 0x1fc14781850312 0x6c01e84ed004a 0x84e0c2821282b7) (w 0x84c01e815b1af1 0x6c276802500fe 0xa5e32986ca82b7 0x84c1478189175e))) (q (q (w 0x2340ad882d0036 0x1fe01284ed00fe 0x1d3c02c85610e51 0x166443803d0036) (w 0xacc0e380a304a9 0xa344f485730c8e 0x1a5c34c8059112a 0xf644c0855909c6)) (q (w 0x208443787c90a02 0x221c3f282110f0a 0x20ec012884d007a 0x1584426405980fe) (w 0x16410987290e9e 0x6c03f883b110e 0x1d0a02cc02509da 0x210442e82930432))))) (q (q (q (q (w 0x1ef401e88590fb2 0x84c696407f80b2 0x6c02c882f00fe 0x9601284ed007a) (w 0x210402cc3d914cd 0x6e42a3407f90b6 0x177464a849d19d2 0x236195890b1226)) (q (w 0x9f43268b631989 0x33844ea832704e6 0x1a545b18a7e82b7 0xc84139827d17d2) (w 0x1b52109c375064e 0x8663f0874b19a2 0x105c146ca7f0d69 0xa3e5b183d90392))) (q (q (w 0xace39f8cd10d91 0x62410c828f0faa 0x8660ad8d6d0426 0x1d2c39280a507b9) (w 0x323219fc7e1106e 0x20b43eb8741014a 0x56e10c815b06cb 0x21ec4428c471111)) (q (w 0xf418d84428433 0x1f8c62387e68637 0xc6c3a043678fbe 0x33141278c87014a) (w 0x172410c83670422 0x33844ea8ce905ea 0x236272808d007a 0x2942b089d10e4d)))) (q (q (q (w 0xd945a683d90392 0x56c04681c9867e 0x23600d803d004a 0x70c29985a31579) (w 0xc9c27f8273159e 0x56e67089d519d2 0xf41b28d6d0425 0x6c012808d02b6)) (q (w 0x1f54646873e8427 0x2d8c1b2833f051e 0x56c109828f8312 0x6c0468025007a) (w 0xc841398c3e82b7 0xa3a109c375064e 0x56c109828f830a 0x94a0adc03d0036))) (q (q (w 0x2c138821396c6 0x303c27f81c503ca 0xcac1938321194e 0x9401e801b06ea) (w 0x3652046c15b011a 0x23e4138831b8962 0xdd41938321187e 0xf40ad828f011a)) (q (w 0x6f45d8408d8036 0x7345e7884682b7 0x1eea19fc2dd190e 0x86419f87b9179e) (w 0xf4401b8124867f 0x303c308854b03ca 0x17242dc833f159e 0x18bc09781650516)))))) (q (q (q (q (q (w 0x91c1a684b10692 0x243c13988f9047e 0xbd419583270642 0x59630d803d06ea) (w 0x9e413987310ef5 0x110e1398a31067f 0x29d4319449d921a 0x136425888cf094f)) (q (w 0x29fc38d4559931a 0x12742ac455f8e7e 0x940b281850312 0x49a046c01b011a) (w 0x6a0b2c47b08de 0x13fc398455986ea 0x15ce61f88e1194e 0x1564193832104e6))) (q (q (w 0x234012801b15be 0x17f653f83648b9f 0xf400d828f0b9d 0x184656f801a8b9f) (w 0x19f63ea88d3106d 0x1a563f182111109 0x147c283851b10f5 0x1a542cf85a10aa2)) (q (w 0x71420b84190746 0x141e129867d04a2 0x15cc138898d16c6 0x7246708375064e) (w 0x9401e801b0c22 0x1d4a0e4c08d0b9e 0x7222a8c7e911a2 0x72601e801b051e)))) (q (q (q (w 0xe7427d84350d75 0xcfc13e828f8732 0x704221457399c2 0x24e413c870d0887) (w 0x6c2b982730656 0x173e3988c808ae7 0x30fc5c0828f0e61 0x110c2b9827904fa)) (q (w 0x234012801b04e6 0x17c4436428f8392 0x321463c878f0b9e 0x2b7c4cf8375064e) (w 0x6c012808d051e 0x1d4c2f8874c8ae7 0x18460be873f0e96 0x184233ec4830901))) (q (q (w 0x8fc5b1834d025e 0xf400d857304e2 0x726046828f0392 0x6242b9c98d1a6d) (w 0x23414781c9030a 0x267c644408d8036 0x234a0e4c27904e6 0x1f6413e86cd012e)) (q (w 0x1d0c5b183dc851f 0xf760c281890e3e 0x1b3460d80970a0d 0x216c41782770a0f) (w 0x322413885068c23 0xf74417899f0c22 0x6c147885b0fb2 0x23442c882f007a))))) (q (q (q (q (w 0x25c53e8416851f 0x243c13886cd1836 0x186c0e4885b06ea 0xc9c1ba43dd905e) (w 0x333c36645078036 0x216c2838c8904e2 0x267c1ee88610392 0x2164417803d0036)) (q (w 0x1fa0e4c28f011a 0x21644178025093a 0x2343a186cd051e 0x9600d81c90312) (w 0x9443089b31081 0x7240c2871f0e86 0x6c046882f10b2 0x70c00a8d6a804b))) (q (q (w 0x4142818c2e80ff 0x6e40de8282811b 0x6245b180e68393 0x39e18b803d13fe) (w 0x1cda012c01b004a 0x278a147c7d5014a 0x61438f87430266 0x2b3c33943dd8d9a)) (q (w 0x2d9c00580150022 0x194a24ec4fd0b46 0x140e3a986b70986 0x2d8c26c828d06c9) (w 0x141e6468708851b 0x167c3e38b6710f9 0x82428d85670ad6 0x106412883d50746)))) (q (q (q (w 0xfec3324611882e 0x18bc61f85ef099a 0xb0413c82730c66 0xb0601e8b630afe) (w 0x24fc14685030e7d 0xb0401e8189030a 0x942ac81850312 0x141c5d2428d8036)) (q (w 0xb0626c83650972 0x140e64685fd0e25 0xf45b181850581 0x15640c4828d131a) (w 0xf743ec428d8036 0x15640c4828d105e 0x127460a428d8036 0x2d8c1398bef187e))) (q (q (w 0xc84193803d04fa 0xb0600d8025051a 0x13f463f80111641 0xf761388c3f182a) (w 0xa0c24ec31b11f1 0xa34193832107ba 0x141e160801b004a 0x14a441d85d30b61)) (q (w 0x83c2cf85a1182e 0x20f441f8c87038e 0x201441887b91072 0x94c20b81950faa) (w 0x18420e3c03d04a2 0x141460d89470a8a 0x2d8c283882f10b6 0xc841ee8283048e))))))) (q (q (q (q (q (q (w 0xb04012803d0656 0x83e146801b064e 0xf45b1898d038d 0x216c60d81c68a0b) (w 0xf545b1820f0a0a 0x8fc2b284dd1a12 0xc841ee8283048e 0xc9c160803d0656)) (q (w 0x71e012801b051a 0x24346af8b0513c1 0x9cc5b1857f0c5e 0xf40e3827d04f2) (w 0x1c32107c01b004a 0x1cfa146cc3f180a 0x29fc36542c19b4a 0xf7626c86b5084e))) (q (q (w 0xf7438d8a7f1059 0x24fc0698b630582 0x9f44ea820f16c6 0x31fa107c01b007a) (w 0xf7661f8b21180a 0x83c190828d155e 0x6c012827904e6 0x19a4684420f838e)) (q (w 0x62414185058446 0x6c01289d506ea 0xf72141c20f038e 0x18446b745078642) (w 0x1842294cb63131a 0x14a4417885b1836 0x2d8c2ad89470a8a 0x342457a8b21123e)))) (q (q (q (w 0x141c111824704e2 0xa0c1958321155e 0x9401e81c7041e 0xc8414645078036) (w 0x20bc47287428a53 0x141c28285288ab3 0x71c00d80250506 0xa0e53a8d62838f)) (q (w 0x1cfa282c17d1b42 0x141469b45078c22 0x34c5b1898d0a0e 0x8040fa8b6313aa) (w 0x83c0e3832704ee 0x96012801b007a 0x1d0c42d8a670d99 0x39c01240d3905e))) (q (q (w 0x17945d8401b8036 0x24640a74025837a 0x346c37040e78696 0x71e37986f50dd6) (w 0x9c413b830f1849 0x1db2107c18706ea 0x141600a80110016 0xd2c48c8c2905dd)) (q (w 0x141e1ba818b189a 0xdd4294c27d0315 0x17be43688f48ab7 0x46638d81191059) (w 0x123441e45fd93da 0x29fc5d146118de6 0x17f45d08611014a 0x92c00d8d2b025e))))) (q (q (q (q (w 0x140a2fec315061e 0x46608c8503814a 0x17f408c85030c21 0x2aaa08cc24b0036) (w 0x2fc4101883b01de 0x1d9c402871b105a 0x9dc03f85031062 0xdd4283818b04e2)) (q (w 0x4646b6824b0036 0x18bc24881ce8233 0x1fc2f58a5d0c62 0xdd40c5827104ee) (w 0x4640e7c3191ada 0x25ea08cc24b0036 0xbd418c8751091a 0x123426d45fd8dc2))) (q (q (w 0x1a5e00d86e10d2b 0x304c34b81cf0ea1 0x17f400d855b0e9a 0x92c00d81190e7e) (w 0x27b44bd883c8233 0x18420e7cd2b025e 0x34ac09781cf13da 0xc3c17a824b0036)) (q (w 0x23e20e7c3150632 0x5f22fec4d70962 0x20b40a0827116c6 0x1f9a34bcc850faa) (w 0x211428246a78282 0x17f457285ee8a0b 0x25ec61245fd8d2e 0x1f9a2fec5fd04e6)))) (q (q (q (w 0x71c68d8697891a 0x17f40e3cba30c22 0xc3c18c8315039e 0x73e125801b05ea) (w 0x1aca24ec2730939 0x184421386db091a 0x9322fec4d709b2 0x73c1ba818716c6)) (q (w 0x13443a641cf8232 0x9c4139848d0d6e 0xc6418a8b830ea2 0x92c00d86e1061e) (w 0x127403f4733839e 0x12761ba81870e8e 0x11d430c8bbb0ea1 0x12740fa820105e2))) (q (q (w 0x6c3708be90e9a 0x12761ba81870d6e 0x72448586950ea1 0x61c35b8427093a) (w 0x1b8408c873306ea 0x73c39f824b0036 0x1fec5d487f08233 0xfdc26c84b115ba)) (q (w 0x23443e741c9971a 0x200425889fc839f 0x72416683130c62 0x2ddc37687ef03fa) (w 0x726125801b0232 0x4bc57f81cf0fe1 0x23243e741cf82fa 0x1fc40e288d104aa)))))) (q (q (q (q (q (w 0x5f4077812f05e2 0x1ce45bb81c902fe 0xc4c54d41198232 0x24346208db08393) (w 0x12763688ca287ef 0x1a5658582431509 0x17d425b82710f1d 0x1b4626d84d7084e)) (q (w 0xaca399c4b7107d 0x1b443ea8c8504e2 0x1c1c24688968567 0x83c2468c7690ff) (w 0x83e18c830f04e2 0xacc43f84b70bfa 0xc64187824b0036 0x232649f84d68567))) (q (q (w 0x18a234bc6970dd5 0x13dc22a820b1502 0xeec212837907b2 0x24f45418cff0686) (w 0x1a5c64d835d09b2 0x6c5d0887f0c22 0x2324105c93f0496 0x1b2a159c3190566)) (q (w 0x136a465c50504e2 0x20b446588d3884e 0x2366159830f1197 0x2362470c2751121) (w 0x92c00d82b31746 0x12dc5ff42b38632 0x17f246cc4db09ae 0x23ae46c887f096e)))) (q (q (q (w 0x1fa47ac24b0036 0x24e41398d1f0592 0x2f02487ca5d1526 0x243c4c684d9049a) (w 0x23d45b188d90906 0x2d8c126874091b3 0xdd40c388d9049b 0x130c560490f8566)) (q (w 0x130e3a9873f0e9a 0x130c12988a7051d 0xbb417781c501de 0x32fc52e807f0592) (w 0x2e7c26b84830416 0x156c0c5827106ca 0x6c1598375121e 0x23d45d1420b8496))) (q (q (w 0x92c00d84831526 0x130e4c684da8567 0x9dc13c82010566 0x61c464420b8416) (w 0x32fc28342b386ea 0x61c15984831746 0x82c125801b049a 0x2b04436424d86ea)) (q (w 0x9f45cf85071066 0x6c12688d9030e 0x9361ba820b0496 0xace138827d0bdd) (w 0x92c00d8ba31195 0x141e1268319061e 0x135c25b86d1107d 0x2e7c56082b28da3))))) (q (q (q (q (w 0x23ac368820f0c22 0xc3c125801b0a0e 0x1d42107c24d0632 0x2e8c26d424d9612) (w 0x2634475824b0036 0x2b34571824b0036 0x9dc13c81f50402 0x82c10781b9062a)) (q (w 0x83e560884a8417 0x136430884251149 0x25c36542b389ae 0x115c3144507905a) (w 0x2b043fe46d1907e 0x1ce45bb81ce9197 0x200a0e7c1190416 0x2b041e448d995a6))) (q (q (w 0x2e3446c87ef09b2 0x73e08c820b039e 0x5ac0b8846901d5 0x281c29f88ca82d7) (w 0x2da4241848d1002 0x200c3f887ef096e 0x6c08c820b0dda 0x263208cc1cf0496)) (q (w 0x5ea0e7c27104e6 0x350a105cb6516de 0x23ac2fa88511746 0x154442843c98bfa) (w 0x1fa40a0885088d3 0x23d620084ca8aa3 0x682487c30f1905 0x1b6249dc1070212)))) (q (q (q (w 0x1caa4a3c83b084e 0x25463f3889719d6 0x26412a805f02f9 0x1abe0dc86ae92a7) (w 0x145a49bc29f126d 0x2c4d5495789f6 0x2c62149598e62 0x20b24bdc0110386)) (q (w 0x5ec052828f0282 0x2afc5d8497d82fe 0x182629086089307 0x262e17681f5141d) (w 0xbbc17881f51881 0xc544ac499b921a 0x26ae4fa874092b3 0x22c451a861d0b35))) (q (q (w 0x1f5a30ec4250a42 0x27fe38989cf826a 0x2f1207ec0fd137d 0x1b7436a86d70ada) (w 0x22146228b5a937f 0x229c38e4a0b911a 0x42459d4a1393ca 0x1462533c2ed1497)) (q (w 0x265253ac1d90402 0xda408c48b39166 0x2a164c8884a94ef 0x30aa545ca730fcd) (w 0x92465b4a99840e 0x2aae0a68af28493 0x307a559c4ff1a79 0x3646164abd8626))))))))) (q (q (q (q (q (q (q (q (w 0xf2e55583ca958b 0x2a0232cc1950cb1 0x13d42bc4a8189ea 0x15ee27a857a8af3) (w 0x2f7a564c4ff19b5 0x20246c44ad3863a 0xa460cb829095bf 0x342a231c93908c5)) (q (w 0x153426a4ae39272 0x176639085d889ab 0x105a569c1b915a5 0xe5c3244af3884e) (w 0x223c505887c8c93 0x90e1218c7e9417 0x1b043ea809715e5 0x2be611f823095e7))) (q (q (w 0x266a582c30f06e9 0x21624acc90d12b2 0xe0c2df4b0b8ada 0x313c11f83f6961f) (w 0x77c60743f7960a 0x160028298965b 0x19e214cc26d0079 0x2e02013c50b004e)) (q (w 0x19e615584e5126e 0x347249bcba10e3d 0x2cac3a04b2f8372 0x2cae39b874b0e12) (w 0x20ba160c2c10e85 0x29fa59ac84118fa 0x1f5c38986c10126 0x2d363c38a389673)))) (q (q (q (w 0x2f125b4c52113ed 0x134435b49c5938a 0x97c39844d18e86 0x2e1e25c8ac096df) (w 0xfda59ccb390e6d 0x2c141ba8c5f062a 0xbb412b83489713 0x2ebe10d8c7e973f)) (q (w 0x26fa5e3cc41173d 0x21ea4b7c52112de 0x220e4b788831166 0x35a2459c2ad18a1) (w 0x26fe66481a11862 0x2f6617980e115a1 0x2f7e1a682211b09 0xd341a582a90339))) (q (q (w 0x1f54453882c97df 0x38c0c1812297e3 0x1a5c4538ba2980b 0x304e07781050dc2) (w 0x1fc260ac4450b85 0x32434443f387e6 0x307e1318504982f 0x1fea614c18f0249)) (q (w 0x30ae3fc87ff0a1e 0x30b63e788a70e71 0x1d72185c30b06e1 0x30d60ca8197068a) (w 0xdc23c1c7830741 0x1364621c0c30bfe 0x31762448485096e 0x36a5f7cafb17dd))))) (q (q (q (q (w 0xb2431840db81c2 0xf0c1e3812898bf 0x150402683d28787 0xf1e0c88c98809b) (w 0x1d2a11dc23b108d 0x1d045e08c5798ae 0x320e26f89dc9903 0x2f5a647c7870995)) (q (w 0xd5c6834bd78516 0x324e0fe82889923 0x2eba651cc3118a5 0x1c4a5d7c25d03fa) (w 0x178c60a4ca986c6 0x305615689a08bc7 0x1b1e35d84fb0d8d 0x169a046c31f0119))) (q (q (w 0xeca657c4fb09fa 0x255c4d74cb7878a 0xe3c1bf88be92af 0x1abe50d86ae935f) (w 0x29e2667c27318fd 0x265e3c38a39132e 0x13e1e981ff009d 0x185c4db89a30b81)) (q (w 0xe0c00b8b3c9347 0x2eb41ba4cd1870a 0x33de2bf80b099b7 0x1c4231cc6390f65) (w 0x33ee3e687c51286 0x1fbc681c137179d 0x1f3c3f887150ff6 0x2a1654288489a0b)))) (q (q (q (w 0x1fec401856d102d 0x205e3fe87150fe2 0x342e052826b0079 0x229c0bf80950d95) (w 0x1cfc3b2874a9a27 0x344c5f84d178e82 0x34760a084aa9a27 0x1fca68fc43b0ec9)) (q (w 0x348e40086ed1612 0x23d2588c3571621 0x184426b46498c92 0x275c3a14d29905e) (w 0x452695c85914fa 0x2a443f84d2d81ea 0x20dc65686c89a7b 0x2945b34cad8e7e))) (q (q (w 0x1d2c3e2887b1a93 0x356e69588409aa7 0x35761ec8c9b0959 0x155c5e7833b1321) (w 0x3d4453433b8ada 0xcee1ec833a9ac3 0x2a163f883571509 0x35ae4258c970e99)) (q (w 0x300a530c77714c1 0xe5c2654c0389f2 0x10ec4e14d73872a 0x5041ab8a609af3) (w 0x1fbc6df87f29b0b 0x36260a08a609b0f 0x323a3cfc79f0079 0x323e34d84e7080a)))))) (q (q (q (q (q (w 0x107c2108b150bad 0x33fc4fa84d908aa 0x175e20789d688ab 0x363e5128b1591a2) (w 0x1ce43f987ef0962 0x2a3c1b64da19522 0x9ec13a85049b57 0x2b0c6d5884e9b6b)) (q (w 0x368442087f106ae 0x50c3444da18962 0x1134244841f1902 0x1d1468b89f509b2) (w 0x1d0c2d484b10e7e 0x13745a64dab8ea2 0x29a44a488f4969b 0x2fa45f581f891eb))) (q (q (w 0x25266d08dab04e6 0x2fae4178bcf10b1 0xeec24286891a39 0x28944fa8a8301ee) (w 0xf26d5c141114e 0x32b613e826d195a 0x9f4136879f0da9 0x25240a08cad13c6)) (q (w 0x9f435b479f9b42 0x2ca24a4c4d9084e 0x12c44a44b298802 0x252639f87431b42) (w 0x104c24080ef0301 0xf5c29285090746 0xd641ad84dd13ae 0x2984225845b0f0e)))) (q (q (q (w 0x217c42b8b290996 0x2154406876f105e 0x104e0a08d730962 0x28944fa8a830ae1) (w 0x170c145834500c6 0x112c22d846713ae 0x20c44198b290996 0x5042a68d730962)) (q (w 0x1e7c64789490826 0x323c25884131b1e 0x1b32031c9490f3e 0x104e0a089e304fa) (w 0x20ba225c3fb1a11 0x104e4a48da10826 0x3474161844d1501 0x27d4541835b0776))) (q (q (w 0x5042d48a61144a 0x17e42cc8831100a 0x252403184131b1e 0x18e3cf854d0962) (w 0x9cc1b981f9187d 0x7e6202856304f2 0xdce00480d917c1 0x109c209c27d0d95)) (q (w 0x20b442084b109b2 0x11a2031cda100c6 0x214419b84d90bae 0x14fc50345258ea6) (w 0x218425885248ae3 0x23a2031c063107e 0x278c36e45d786e6 0x185a3cfc141107e))))) (q (q (q (q (w 0x119c2e18a5d0bae 0xd5c36845d788b6 0xd5c3fd46d18fde 0x1fea474ca61179e) (w 0x1d2a4a4c7fd0676 0x2582656c74d0676 0xdaa474ca6111d2 0x1df444288890c7e)) (q (w 0x258631484f510b2 0x18a44b0856d0e99 0x1b441bd894906ae 0x2a1425888e90282) (w 0x29824a4c0630962 0x345a09bc35d026e 0x36ac3dc435d9a3a 0xab45bf49619062))) (q (q (w 0x2f4401e89610546 0x10ec2df85c309ba 0x188c2e4873f1a3a 0x20cc22b8837107a) (w 0x35aa156c5a9105e 0x29410b433b8676 0x32433083450302 0xd6c34480e9019e)) (q (w 0x341c24283db07ae 0x18fc0a089d71a3a 0x2214444874b146a 0xdec19d885910ce) (w 0x1b5210bc5a9055a 0x12c410b42ad93c6 0x2a2210bc94900c6 0x109451a8ab90bf6)))) (q (q (q (w 0x212c42788491082 0x12c410b882d0677 0x18fc2e9421780c6 0x1cfc3a1873b0e5e) (w 0x2ad439c43d78282 0x189c0a0874d07ae 0x2a1a1ebca610c52 0x18fc4fb8485154a)) (q (w 0x1fcc2908425146a 0x1fbc3f587fd0ff2 0xf5c1ab83590ec2 0x2004648875087af) (w 0x12c464783d710be 0xac21ebc21700c6 0x363c3a645d3888e 0x23922fdc85b1072))) (q (q (w 0x6141608d290792 0x44461f42c1830e 0xb041ba8d0903fa 0x12b421d83d514f2) (w 0x44626784b10956 0x3a424983a70c89 0x265c2428a4d09ba 0x1d1c30e863f0a42)) (q (w 0x1d2439f873b0e5e 0x5040a187430e8a 0x20ba0a1c4b1028a 0x50c08841458566) (w 0x35cc1eb84b10bf6 0x4460318217191e 0x20f40a1cac1111d 0x18c258811110be))))))) (q (q (q (q (q (q (w 0x19bc1d283e28223 0x175434d81af108e 0xe1c211856b0aee 0x2ad41b586290c4e) (w 0x210c404854d0962 0x212c1ab882d0ed6 0x345442042c1909e 0x323c4238521105a)) (q (w 0x213c031884b042e 0x32b436841118222 0x18c25888e90282 0x1cfa1b5cc8f042f) (w 0x26921c3c7ef1b0a 0xef468c43d78b92 0xd5c1eb8cfe87c7 0x347439c87430e8e))) (q (q (w 0xf5e6b984b10876 0x113406783e30d11 0x50468e8a35068a 0x1fe43f984dd0412) (w 0x158c2b387fd0e72 0x13d41ab83eb07f6 0x188c31384cb0ad6 0x24d44d285c908ce)) (q (w 0x85c6b9838707ae 0x18c2d484b106d6 0x36438c40cf8222 0xdae18f8c2e842f) (w 0x16fa1c3ccbf1349 0x34aa1ebc6130a22 0x329c61f82711b2a 0xcdc52e86170646)))) (q (q (q (w 0x115c31143e3956e 0x15de5dc874c8847 0xab22eacbcf18f1 0x5042ea8271192e) (w 0x17242f08423195a 0x12c455b8c8f07c6 0xab608880cf00c6 0x16fc2e083230ba5)) (q (w 0x1b221f1ca5d0c2e 0x174e417883919ca 0x1d0c5b38a770e69 0xca44d345fb8e92) (w 0xf464b8d528653 0x2a4c0a085d504be 0x108c1948547195a 0x357a2eac3870b92))) (q (q (w 0x295a30ec3291a12 0x18742ea4629884a 0xe842f0840507f6 0xab46b983870bae) (w 0x32fc03183370962 0x2102067c111019e 0x33c425882d0c52 0x2b0442040cf80c6)) (q (w 0x2182088c82d1096 0x224425882ad9582 0x18e067883f00c6 0x216a067c4d71ab5) (w 0x36243a145d59616 0x18764fa87f306ae 0x19be41684251095 0x1b32368cd610f79))))) (q (q (q (q (w 0x12c4067471998fa 0x30fa067c0630906 0x1d1e670825f04ca 0x2ca430e82c10fe1) (w 0x6c3a380cf191e 0x120c258849f1472 0x35cc2378935099e 0xb0603184610996)) (q (w 0x221230ec60b0b7d 0xf644e947eb9ad6 0x135c54887f291d3 0x252603184830962) (w 0x21044b0cd1b0e85 0x26965b18250932f 0x293613e826d007a 0xc641788bbd05dd))) (q (q (w 0x1bdc368874294af 0x295c26b88410da3 0x159c1048949149a 0x12640678c8f0ac6) (w 0x132c3d384050582 0x11bc23a89351ae6 0x18c23084830962 0x20fc292886080c7)) (q (w 0x1bfa031c4b100c6 0x1d9442c888913fa 0x21045d184d6819f 0x2cf406c85c68583) (w 0x1a2406489e48a4b 0x2526418871b0e7e 0x2f3c2078c8d0e95 0x2a0c1dd844d1292)))) (q (q (q (w 0xd7425684d909ae 0x12c44f2cc9b1a56 0x16e455f4a4d8b52 0x77c5968c3f05e6) (w 0x6c348810518f6 0x121460b835c94af 0xed45f884d71506 0x20f439f8abb0282)) (q (w 0x12c441788311066 0x293419b80630b52 0x2594151873494bb 0x170c61688a71152) (w 0x18ac07781ff187e 0x261c24083d30b1a 0x2aec1d685330d42 0xd743f5843b195e))) (q (q (w 0x18c26c841d084a 0x34ac52e8a4d066e 0x9d435b4a618962 0x3bc39888a714f3) (w 0xf042d384810402 0x171c55d862b0bca 0x1fac21d8caf0b7e 0x1074212842706ba)) (q (w 0x34ac53084e509b2 0x293403184b114ba 0x24d423c851694bb 0x1c72530c4f909f6) (w 0x9bc00d4a8597ea 0x109c5d1884b0d96 0x2a1e26c84d7084a 0x2974549c82d1082)))))) (q (q (q (q (q (w 0x2a842664a5d8962 0x1a6e34d84e7080a 0x28417f830d1aa9 0x23441b880c907b6) (w 0x5040bd8d1d13ae 0x20bc42f87f30e86 0x2104258880d0ede 0x1e4e1ca879287b7)) (q (w 0x1d32542ca850fe1 0x152255ac73f084a 0x1e4c258857f1372 0x1094646874c956f) (w 0x12b42268949081e 0x136454183bb0956 0x12c464d8ab709ae 0x2526031869b0b52))) (q (q (w 0x2ade2bf803f0a91 0x18c6b689491509 0x304c3d68480950b 0x135c4b2848d0e6a) (w 0x1eb619b87390ea2 0x229c0778afd1a39 0x15fc1e087ad1617 0x32420789ee8f5b)) (q (w 0x30d4541805d003e 0x229c4688d1d13ae 0x1eb426c8ab50282 0x30fa3d6c54d066e) (w 0x12c43d64bb98bca 0x132460184c70742 0x18c52e83db150a 0x1eb6137884a898f)))) (q (q (q (w 0xf6c2638a871059 0x28ac38f43db8962 0x11ec10b88f2898f 0x23ce22d894e842f) (w 0x297665385110902 0x23cc1ebc3d70901 0xcdc48982170bba 0x1394550894e91e7)) (q (w 0x260a479c5dd11e6 0x23cc55d8a858a7a 0xf6c2ee8613197e 0x15fc52048f380c6) (w 0x1e4c34d8a87870e 0x2c2c3a14bbd8bba 0x2ad426c4bd19082 0x83c4164b0b9616))) (q (q (w 0x14f41e28bd11616 0x184c4798bbd1576 0x12c41ed85dd197e 0xcdc1b243db80c6) (w 0x12c4136803d13ca 0xdcc2e343658b52 0xd961b283da91e7 0xd94585c69b156d)) (q (w 0xd963c980631ada 0x1bda4f2c9e50221 0x1ef45dec743149e 0x1d0a5e8cc9b1292) (w 0x2fc60318d6d1292 0x23940c4899f0ee1 0x2f445f88949105e 0x16a44f28d6d1936))))) (q (q (q (q (w 0x44412580630962 0x2f4408847718962 0xd944f287710036 0xf6c2d484b11ada) (w 0x9b41ed436580c6 0xdc13c81e48ee3 0x14cc1d684810a36 0x3641e0848091cb)) (q (w 0x16fc59e85c70c56 0x24d455d88e509ca 0x239421d835c91cb 0xf6c03184b10ee2) (w 0x12c4549833706ca 0x171c19387308ee3 0xacc3a389d504be 0x34ac1ae843b126a))) (q (q (w 0x6c1598d2a86bb 0x1dc4549802506ba 0x18c1ed83650962 0x9e41398bb886bb) (w 0x1dc62bf80b10c5e 0x1b42472cd610ded 0x329a368c4b10566 0x1d1c4ea80b10c56)) (q (w 0x13243b883370da2 0x3d40c046d180c6 0x1d0c37b8141014a 0x6c0a282b30f7a) (w 0x1dc425886d1007a 0x2102368c0630992 0x1b4408847478566 0xd94264835d0ee2)))) (q (q (q (w 0xd761ed80630962 0x9b401e8a771ab5 0x29dc42043658962 0x35b458583648da3) (w 0xbba1b2c79300c6 0xc5c3488c7b16de 0x29343a349e5820a 0x29366b684b113ca)) (q (w 0x293401e81191ab5 0x29fa526c3690962 0x1d0c4f186cd1a16 0x252464d882f0e3e) (w 0xd741b28a4d1ada 0xd94088806307b6 0xd961ae83db0962 0xda425881191a55))) (q (q (w 0xf6c1ae826d007a 0x1dc626487709293 0xf43b889490da1 0xd741ed806304da) (w 0x1c643a146d186ca 0x9ac6ca826b105e 0x258441749498962 0xda44a4803d0232)) (q (w 0x1d1c36883db06ba 0xd741b28a970da2 0x12021aec3db0962 0x14441d0845b042e) (w 0x290427284050a6e 0xf8c1918c3f0b5a 0x244c65f8613136e 0xcdc1ed835d0bba)))))))) (q (q (q (q (q (q (w 0x1a6c594435d80c6 0x347c43443658f26 0xdc21edc833126a 0x3d461643e3960e) (w 0x16b62588d2a8a23 0x1b4638784c906c9 0x16fc2ec84dd1a31 0x10ec45885c908a2)) (q (w 0x131c42b889f07d6 0x16a4258869b099a 0x217c23084830c36 0x2154368885b101a) (w 0x18c1ae85ad105e 0x131e2b5859c88a3 0x227c45885c90c5e 0x114455d8bd310ae))) (q (q (w 0x215442f86d110b6 0x18c1ae84830b5a 0x2102228c35d1452 0x1146228835d1452) (w 0x20bc42c8d030e3d 0x1766230894e8b5b 0xd7422880630bba 0x2aec1ed88448e8f)) (q (w 0x125403184b10e8e 0x2aea434c35d08a2 0x21a43a384c91806 0x18c1ae8451092a) (w 0xe441c984ca80c7 0x158c5e7881a86bb 0x1cf40a0835d0c56 0xe0440588070b7e)))) (q (q (q (w 0x12c403183850706 0x27c4155867680c7 0x1c544ed873888a3 0x20fa3a3c7ef0ff6) (w 0x172459248699a62 0x25261ec8ab90eca 0x25863a5874d0e7e 0x1f2c526c135149d)) (q (w 0x2a4e382872b0ea2 0x2a5e44289b30e99 0x2572585c0a512b9 0x25743d94097812e) (w 0x1f1a592cb770ff2 0x194c3ec4b6f91ce 0x29a25dcc7d50d82 0x118424f84cb073a))) (q (q (w 0x86c3984bd19ae6 0xf645234bd3854a 0x304e6938a6e97e3 0x1d0a47accbf11e9) (w 0x3d45b24c1789b2 0x1a2409d8bce985b 0x1d942428489083e 0x1b0261ac9f509b2)) (q (w 0x1cdc5238ca784de 0x1f543f083d90fb2 0x2d6441e4cad80c6 0x1b6c3678c3499cb) (w 0x33946d28dad0daa 0x217c4b287bc986b 0x30d66c38c3519ff 0x2f4e1a68bd30695))))) (q (q (q (q (w 0x340e2d484b11869 0x26fc4ce822718e1 0x2b3408381051862 0xaac0ef8bab05e6) (w 0x340c06f8860937f 0x26fe65684b1137e 0x19244df8caf14d1 0x32042428cd8937f)) (q (w 0x30c63a887451a2e 0x26fa638cac308a9 0x12c414b49bf84de 0x26fc137882d1082) (w 0x26fe09789e2852f 0x193206fcc3501bd 0x2a2a640c27504f6 0xa5c2588a8b8036))) (q (q (w 0x227447a4cad80c6 0x1f746568a6994d2 0x33fc3f94cad80c6 0x336600d8d28995f) (w 0x107c2108c3109ad 0x10ec5104c17982e 0x28861ec87650836 0x2222618c4850d11)) (q (w 0x3bc510886718ba 0x135c5b2837b0906 0x336460b8c5d814a 0xf465785990b52) (w 0x348a657c4b1052e 0x32be14b8caf0036 0x324244841f0d11 0x135c26c8b65089a)))) (q (q (q (w 0x1d4c43088970eca 0x32bc43b883f1116 0xa5c01e85a90962 0x78c084894c852f) (w 0x1cc0a5819c995f 0x32bc67fcc4f1362 0x32b426782971a07 0x132c2008bd0852f)) (q (w 0x23d647a84610932 0x340c6dc4297852e 0x21143f88a690fae 0xa5e2678063052e) (w 0x35cc265839d1651 0xa5c534c4e50f0e 0x9bc32986c097a3 0x18c25887d50fb2))) (q (q (w 0x440568b42995b 0x98c137800b002a 0x2c8c265839d04d2 0xa5c2728787195a) (w 0x287c6404b4397a2 0xa3c5dc8b670f62 0x18c25887df007a 0x2d0c5e8829709ca)) (q (w 0x121c11e8a80943f 0x219c37f82c308aa 0xdec3b283bb1116 0x1bca1bdc4d709b2) (w 0x1fbc22ac7b914b2 0x1ef46a487429503 0x6440b54bb990ae 0x171c09783731aae)))))) (q (q (q (q (q (w 0xdec241843b179e 0x13942cc85a909ae 0x17145408bb91aa6 0x2c8c2fc84b10036) (w 0x101c1f5839d1ae6 0x133c5e88a1f0996 0xf414b84e50f0e 0x11c4262437b9686)) (q (w 0x12c306859488e3 0x26f44f884710ae2 0xe74200837b0556 0x2f445a18a1f0996) (w 0x12e14b84e50f0e 0x109c1bdc26f0d95 0x1316258884109b2 0xa74293823d0cc5))) (q (q (w 0xadc30286230c4e 0x31c2e08b810b92 0x73446e82e10516 0x1e7422887bb05fe) (w 0x16a4258884f098a 0x21443b588430f0e 0x8f642387f10fae 0x10042d3853f183d)) (q (w 0x3e40a4429d880a 0x254c5b2817d01ee 0x55c0e68741014a 0x14120a4c76b1012) (w 0x26f42388571122a 0x1e740a487bb0556 0x8f459184cb053a 0x12c41687d7108e)))) (q (q (q (w 0x18c14b84e50f0e 0x9f4579404b899e 0x9b401e823d8fb2 0x1f543f083d90096) (w 0xa942e7429780c6 0x2984139829d8ef6 0xa5c534847184f2 0x8f214bc04b04da)) (q (w 0x1f543f0803d07b2 0x1ee447386f2847b 0x34b43a144c58e7e 0x149e3de86f70d9a) (w 0x109c0778a210da9 0x135c26c8b650906 0xcfa2cac5271b4a 0x2c8c19fc4cb073a))) (q (q (w 0x23d42728787047a 0x12c031826d052e 0xa5e1368470847b 0x1eec13e850716cd) (w 0x211c136879d0cf2 0x18c11e87d7052e 0x9b419f42978096 0x23d427287871646)) (q (w 0x12c11e87d7052e 0x2d34474404b80c6 0x1fa43f187650876 0x8f625887d50fc2) (w 0xa5e0f08ae918a9 0x304c19fc14b0341 0x8f414b84719a4e 0x30d406f8860847b))))) (q (w 0x1e1c5588a3881bf 0x216a11eca61047a 0xa5e43088591292 0x200c3fd89490ff9) (w 0xa0f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1425561),(14,79792683118722187589197838),(18,1139544312495554741),(19,2109625644654627942976574546575431),(30,1425454),(31,9335115476167445512386),(36,1121528813870317752),(37,9298253520365921476802),(38,40047374898444427758836872034806734993),(39,574469467897426504578755592326),(44,4169446095851568226321),(49,16309264443),(55,129207784038539),(63,8412544060560386654376),(70,75263602219314245438480520),(75,3800385093794454126609),(83,1582191371073917348503010435743750),(87,11678122127),(88,129758144512204),(91,1139543210903052318),(97,20771540470983943131799324541116284994),(101,282270278373146871828672757766),(103,74962034576931231904710735),(105,131951059796042),(109,116010826260627),(111,5111781309108951312365473147617371),(115,102816283852946),(116,15052993570294320398402),(125,14462490561363849658374),(126,828762948898070675),(128,1121528812863299737),(136,16106881114),(138,43432789852177),(139,1139544311555612853),(140,100611824025647),(155,8965680620359905665053),(158,117570471193471488694116358),(161,9150665990447714500687),(162,1117024659184517198),(163,1683603422718953213516427619811334),(164,47454138854520780340256815),(168,12483526811),(169,125903880405126),(173,1139544862251368629),(174,15571148995),(178,950360687183601812),(181,54407565547911714012545164),(182,8966176068551893532811),(188,136352328237134),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(227,74960263689502904432320543),(228,1139547609419407541),(229,125356406562984),(231,106114482708561),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(248,891353100192596835057327996998),(252,41377150591097325381933436711313350817),(257,50029859676182),(261,837755295752249366),(262,128108406931627),(263,1080917243057619023),(265,9664061478),(266,10994520702001000833034),(267,9335174031207394910359),(268,74962256307231153843945528),(279,837765199746654346),(280,1053937981860438154),(281,8633913992245169733770),(284,16107839632),(285,1135033556780458077),(286,23021416411160680992659162860106328614846224621626),(288,8117409660680814100507),(289,1067478468093370536),(292,138554573168781),(294,9150148063845780013081),(319,72846488431838485972091024),(320,4868293345967603203088656224075916),(321,139095805010000),(322,131954281660560),(323,8634112159971199967296),(326,8670811986741398143132),(327,102258474082319),(328,2028404386284037923462673126735878),(331,623995230898864297747644375119),(332,16174817326),(333,282280554095039643588122443794),(334,5111781311830584140189806779269288),(339,1099011913835520147),(342,1134975283402342479),(344,837769598330101906),(345,1117024659184558172),(346,1089973376486105234),(350,112434676557185976996888658),(352,136349643145306),(353,20771621605574722358532351492748804162),(384,601709891823448838970495361158),(387,73450914538226897512505494),(389,8120705065),(397,131956227571809),(404,136903694753961),(409,9150454355355659141272),(413,74962256307173427872743503),(414,2332724720236450689190755142156294),(415,8375664068916520501382),(426,7158178974896976445586),(430,16913244355),(434,42041866005991375639171289076758757532),(435,74962256289192566078259256),(437,136901480038553),(441,8486475166888049926291),(445,132502895935504),(446,2515266406971510306941989988876316),(451,9187577558973267247304),(454,73753441131984548331741263),(468,1468216364308684806),(469,9187573050975391776947),(473,126457260597382),(476,355810211904405535),(479,53332421509149),(480,132506990485703),(481,7416487435122425118868),(483,544755279586692096805764759696),(484,1135043455740936289),(485,1139539910891774109),(491,75264635376620353927921814),(493,1094503367680163931),(494,1058444880022667402),(496,648571678091763742),(497,136351656902721),(499,13691871370),(500,15705137290),(505,864776896872423488),(507,76473524077542662844252320),(510,111612913737874),(518,139104597450925),(521,132504103895056),(529,8855491066420651589710),(539,16912089118),(540,698116772222091343),(544,1522266157712302098),(545,73451135926180678594896046),(548,133055135768722),(549,129207449002157),(552,5111781311830436557243762615967918),(554,100065759313985),(555,1080992561818869838),(556,133055471313042),(561,623997044361407791257462669479),(564,138550948364302),(566,58830449516621),(568,73450619237199330292244614),(574,1139547611231772903),(583,56524034332005950473420878),(585,544997684231815238),(589,9335147005764091469994),(590,810742502202146832),(595,139102985789520),(609,131951059804248),(610,100065759313934),(611,15905726568),(615,16913244316),(616,79172421222430),(618,1139535512844722250),(624,194620672491619),(625,194621209362531),(626,15705358563),(628,9335174029561080512725),(629,16242229475),(630,16242262243),(641,837755297899864095),(642,98967590600794),(643,5111768931523496759494266948542528),(647,517972787932479526),(648,58035301940160374493143065),(658,8966135548799832473751),(659,819738704729604175),(660,1085473623874175128),(662,127008761258150),(663,2434166482744992868098160277864488),(674,1117024664621465768),(675,1080992019110232232),(676,74962293209726508034818248),(677,1117024664621220008),(679,37783212025555049519997010),(680,1135009369000501275),(684,9664462874),(685,1085473625417679000),(687,85768014512142),(688,3948040130970779901981),(696,1121528812863414441),(697,1135039057962860641),(698,136904701657289),(699,1080992561818869790),(700,277331515939561726010775109666),(701,307042076882487431396084695084),(702,98409981984790),(712,1135039063399415980),(713,1080994218401956012),(714,4746534503373284979654055870980110),(715,1135039063399170220),(722,15906717905),(726,8633778840820672847931),(742,544998782736703544),(743,76171477315282263801692328),(745,1080943083795472462),(746,1080992561818869856),(747,5050921699689747691992854635749562),(748,1139544860976160924),(749,112434676557185976996626482),(753,139104530112690),(755,76473561164708135369719965),(758,1121529912375042229),(759,1080962878159519856),(760,563012083009724495),(761,1117027414004367540),(762,1134986277444886544),(763,1135043461982617780),(765,1035934020321656846),(766,1116976280136065116),(772,544997684231733304),(775,1094503914618151085),(776,1116976276981882958),(782,9187573051525080752338),(788,121503618965583),(795,14351864145614343323654),(796,9150449851754151936057),(797,14499438098204019736582),(798,297135835857880420980431011864),(799,544988887400439881),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,138553297870992),(805,3350793),(806,837768498281513018),(807,12550815787),(808,1116992768381034553),(809,53332488609809),(810,1094503917571121322),(811,14499591248083033849922),(812,247606446115881703097323814922),(813,102816082608267),(814,14647165200672710262850),(815,623997043402050974995499638963),(816,3350827),(818,1062978718232076302),(819,4362526761),(820,111612980969628),(821,80273610948638),(822,2028448957264014187361744988487686),(823,131947905630289),(824,14942313105852063088706),(825,1035908187906162790),(826,1089951383434608754),(827,623996742240588306150480822446),(830,115462009700441),(831,1080944184179867760),(832,1067482319538315442),(835,1139547611231772845),(836,34458075586179676921987090),(837,824258249557745814),(839,76473745596115677668245698),(840,133602945179801),(841,132506990739537),(842,1094503917571096749),(843,9150422813660022513722),(845,76473524266718038999974044),(848,132506655146185),(849,12550750235),(850,1116972981198831736),(851,9150422796067433340955),(854,1053922586415644778),(855,8929264587446643253417),(856,1090000867430719627),(858,702640713217220636),(861,9298244509318241714380),(862,3948044634570407501871),(867,623996742093032377856596476104),(872,5132063721434494096578526498726082),(882,684627416971264024),(883,8412670172896100368519),(901,133603213631661),(902,8412557569709464420508),(903,76473450479740094625972418),(907,127008761127081),(908,5313094688825659580447),(912,8121000024),(920,1026919683100868776),(921,1134960438653182030),(931,8633941003392607019072),(938,563016481593065532),(939,1121528814205984976),(941,819735405792378934),(943,837749804301860922),(945,864771402066083904),(946,481935743771099215),(948,80273610948686),(950,80273610948698),(952,76473524293741835787444381),(955,98410317701146),(957,1053945129088696492),(959,977397129965658290),(961,5132063720829625326867595944067266),(963,133605831188693),(965,133605831123122),(967,1135006073687965820),(968,139103993299149),(969,14832705692),(972,10402127886),(975,9297807599671783677983),(976,109408387129442),(978,106115221397649),(979,1026942225639629000),(980,136905506963669),(982,96216999133274),(983,73450729886136376067539078),(987,1040432131183337622),(992,819754099772031030),(1013,8855491059272215289915),(1033,123617277192009961460531234),(1035,76171182126824894981734459),(1045,1134987379708313724),(1076,1134992873239355453),(1087,9298275989428407902297),(1089,623994323983120669882964648033),(1100,508960089509019718),(1101,6980165699),(1102,1026942225639678146),(1103,1117019159009239136),(1104,1117019161626460249),(1105,69518842983037269615321177),(1106,1117024659184681049),(1107,50031738740758),(1108,136351925075990),(1109,12550815771),(1110,1121502422369714342),(1111,1026940025743884441),(1112,544999334170386520),(1113,133603012305043),(1114,1080943081916342302),(1115,2028448957264014187371642338213922),(1116,824256599686439062),(1117,100617260703894),(1118,1094503914618134703),(1119,74962256293719262832951494),(1120,1026940026280878283),(1121,4787213233618450788608549353701516),(1122,133605830647955),(1123,1058448728514674830),(1124,138548934877272),(1125,8855301899841528520768),(1126,828762948495417479),(1127,1080949679992873053),(1128,50031738740750),(1129,53332220174353),(1130,544997683829006401),(1131,544997683292143673),(1132,1135012665723953216),(1133,8965991420966902775942),(1134,544971292731129894),(1135,68723839295544),(1136,1135002223584968816),(1137,109962371203209),(1138,5608242594003670196255),(1139,30238650343438),(1140,4612194984015730270287),(1141,9298275989429750079579),(1142,1139543212648366288),(1143,1044962122311065775),(1144,136904768422041),(1145,73450730061794905893175443),(1147,80273610948704),(1148,16980345005),(1149,101714959458342),(1150,16980418780),(1151,136905573728409),(1152,9187573024583421583511),(1153,1116998272918749241),(1154,1044962120432017583),(1155,14315123807345938333762),(1156,9334921798841869369497),(1157,139104932995265),(1158,2072805),(1159,76171292622637906039029932),(1160,58639802166859630468505734),(1161,1139547611231617208),(1162,12550815917),(1163,16309330098),(1164,12550815883),(1165,1062978718233223343),(1166,1139547611231699122),(1167,1094504467595583658),(1168,1040432130981970062),(1169,1134992872366907451),(1170,8389140509),(1171,8929061886975671803965),(1172,842269348726947979),(1173,15503745190),(1174,783706608773414958),(1175,1089999759597133854),(1176,116560246309013),(1177,85768349671451),(1178,16309330130),(1179,1116978479696125980),(1180,16711983288),(1181,124806851911818),(1182,414381198463688733),(1183,16912711773),(1184,1135039063399211180),(1185,4612167936026263920666),(1186,1116994424628682904),(1187,1089950282312065105),(1188,73446855736572737691017295),(1189,102816753819802),(1190,1094477526070509718),(1191,139104597213340),(1192,76171477058537498595442719),(1194,544999333096259609),(1195,9150666051479267909830),(1196,5132019140479514595132232758034582),(1197,116004651491354),(1198,463901001343385614),(1199,544999333096251417),(1200,73451099032655141404368926),(1201,129207784136843),(1202,8120705079),(1203,1139543212648317098),(1204,134697892724786),(1205,96218408665131),(1206,16980344949),(1207,623994323982733347670090113121),(1208,1139544862318485724),(1209,864757652734271518),(1210,1116999922856960055),(1211,1117027414004408500),(1212,79171280035855),(1213,1026919682631073959),(1214,102257735753750),(1215,517946946456313882),(1216,3984978655114472939567),(1217,139104597442794),(1218,16980344941),(1219,1085497268072218825),(1220,463901551636135983),(1221,1035929081647349934),(1222,131951059804241),(1223,1135040155125456974),(1224,563012083009683516),(1225,100617059377302),(1226,68727060914256),(1227,52781860216879),(1228,1121530463137759433),(1229,9334894775594703487126),(1230,1116998273120706712),(1231,106115020095641),(1232,133605830836371),(1233,616567893005251421378190950552),(1234,9664061482),(1235,136903694680233),(1236,1058442130840731787),(1237,68725987016734),(1238,1040432130579177622),(1239,9150666051479402201283),(1240,133603213631642),(1241,4612167953620597465117),(1242,136905573867689),(1243,136905573990569),(1244,14026547292),(1245,73450914385104509913620614),(1246,1094498968359362743),(1247,85217453006865),(1248,563016481593032760),(1249,563003285842837578),(1250,1139544854264422503),(1251,75264229480686291741327529),(1252,66526963687497),(1253,68723839270941),(1254,27203930336646697224339496),(1255,837701418608730139),(1256,508960089509019662),(1257,563012083009732682),(1258,106115221397657),(1259,414381198463688735),(1260,8120705049),(1261,3948017612972643049501),(1262,481939042305957930),(1263,571997214079711165617330774162),(1264,134702725243050),(1265,43432789884945),(1266,8966144546653036994713),(1267,4464621029226963206169),(1268,563003285842771994),(1269,96218677321870),(1270,43433863667738),(1271,262466865186225991416331452422),(1272,1099011914909311159),(1273,508966138433773641),(1274,68725987041368),(1275,508966138500882511),(1276,563013732344275035),(1277,1139547611231781084),(1278,66526963793945),(1279,837755296490446875),(1280,133605831155925),(1281,109406776320014),(1282,563016481593196636),(1283,1121523865061089449),(1284,62129655521359),(1285,623996742129952889802278699058),(1286,102815746990219),(1287,8486331036855090659496),(1288,12027736547206386761800),(1289,85765866643478),(1290,100616656699542),(1291,127558852821161),(1292,1121530463808970968),(1293,1040455771153162409),(1294,136904701657257),(1297,136902150955161),(1298,68725987041360),(1299,14563418204),(1300,14832836705),(1301,414381199000559645),(1302,62870046267194771252543623),(1303,1080992019110232231),(1304,8966171564952132108460),(1305,1121529911972389045),(1306,508960090381549647),(1307,810743601982406702),(1308,9298276039463033012434),(1309,563012082338586703),(1310,66528037625936),(1311,544997684231807055),(1312,139104933011692),(1313,4612194984016132972623),(1314,360331405865246737),(1315,436892599530545169),(1316,114907354505307),(1317,873798945037541514),(1318,409857804741091353),(1319,30238650351641),(1320,1121529911972421813),(1321,100067236438150),(1322,118761349242903),(1323,76473708770192521587777689),(1324,4362526745),(1325,101167352135815),(1326,2821376423584265408744178364979396657401790614),(1327,1121523315305275561),(1328,16309346533),(1329,41210997066852412905024768521708699798),(1330,508950193568358414),(1331,7158165463547197448330),(1333,824254399454986286),(1334,76473708765688922161709228),(1335,8965991420965225054342),(1336,136904768684201),(1337,837753101695549498),(1338,127008761110697),(1339,106115153797167),(1340,132502761226256),(1341,594245071879327059109264850984),(1342,7181434955),(1343,50029859676174),(1344,105565331325006),(1345,53332421484570),(1346,9335174031760372342985),(1347,626472924513779041652847608008),(1348,563012083009781840),(1349,1116994973846962234),(1350,136905372663977),(1351,9187451394952519974969),(1352,8389140539),(1353,9150404801464227528795),(1354,12550619187),(1355,72544182816115778732548125),(1356,128103306305670),(1357,1139547609419415733),(1358,1139547611097038878),(1359,901257829432717505183217172523),(1360,139104530219221),(1361,76473450448210498852290754),(1362,66528037437481),(1363,130307362480202),(1364,1139531660124684344),(1365,102815948316811),(1366,252231819058208793),(1367,129205166907531),(1369,1103484724587069579),(1370,131947905556510),(1371,626472622171607642007364239554),(1372,563013732679901276),(1373,9335079443521531822237),(1374,1121523862846480534),(1375,16980541613),(1376,62128917282895),(1377,4612231007314788229180),(1378,12550594707),(1379,1135039063264878779),(1380,626471715551038917278556504230),(1381,1012658830855501810954313785354),(1382,1094477526137757862),(1383,8560329705972183711912),(1384,8929061901822569136274),(1385,9335174016363987919017),(1386,1515585),(1387,1121521666105114818),(1388,1135041812513890484),(1389,139104396075228),(1390,139103993299117),(1391,37480131907821365445066780),(1392,76473302905787504613982402),(1393,623997044361407791257462661287),(1394,62128917250127),(1395,119309361143986),(1397,1121523865061171353),(1398,74960485185552973719994464),(1399,1139547610493149365),(1400,139104932823221),(1402,1089973926376145066),(1403,842273746773524627),(1404,128654538793098),(1405,102816082509963),(1406,118760544583763),(1407,102816619602074),(1408,10402127894),(1409,842270990544396313),(1410,106115154485408),(1411,1116992773347090489),(1412,563016480385097753),(1413,3800385093794454126623),(1414,9150404769024406110233),(1415,134156727894211),(1416,563016478237351961),(1417,123615100291544634567647238),(1418,3394610781664171221023),(1419,122407096840658888262115334),(1420,35738087759897),(1421,133603213394067),(1422,129205167055002),(1423,1044962122311000233),(1424,129207784259722),(1425,1121529913046163637),(1426,8486367065094702358570),(1427,12550750355),(1428,74962293182703810289180872),(1429,8633913981797057028126),(1430,74962256293718160435437736),(1431,8929061902373466005673),(1432,977381181140508729),(1433,11207565326),(1434,52780517810193),(1435,1103514961828012178),(1436,837755302262030383),(1437,873796744135131270),(1438,8966135548799832473746),(1439,16616688737389691836617105506075492358),(1440,1040432681274695830),(1442,8523413684433464967302),(1443,8523413686082732408966),(1444,65289336892081614470955143),(1445,134704335896755),(1447,15369437304),(1448,517946396499173414),(1449,1035927976296177703),(1450,1121528813870399654),(1451,139102986543277),(1452,100063678939201),(1453,522480785875066930),(1454,9335174031210079281335),(1455,1139547611231772898),(1456,129207784546474),(1457,9664061455),(1458,43433863667734),(1459,56628540203022),(1460,4464621031976145264719),(1461,563003285842837530),(1462,10470252679),(1463,8855256872087497941006),(1464,136905574121641),(1465,1085496717980573866),(1466,129207784399018),(1467,105557411618831),(1468,1089967324742025232),(1469,1089970077414260850),(1470,1026926829993582734),(1471,68915929924028158407205010),(1472,9298276039463032750258),(1473,98967590600734),(1474,4169446099150908809230),(1475,508960090314367005),(1476,626472622134709629916601049248),(1477,100617260679321),(1478,864790096045736000),(1479,864749957629435968),(1480,1116998273120755879),(1481,1094503917638443174),(1482,134156727574675),(1483,1139539913509134509),(1484,1139539913509036205),(1485,102816082665626),(1486,102816753819818),(1487,842274297670418607),(1488,9150287705671201398812),(1489,1116976276981891161),(1490,837755298839748666),(1491,481935193277063238),(1492,481935193277063182),(1493,100617260753031),(1494,9187505475537685807239),(1495,68915671633582329186009230),(1496,1139544862251368620),(1497,878308042290356396),(1498,1058470169796796554),(1499,1058470170803527855),(1500,1035927976296439855),(1501,544997683828563985),(1502,83569326612506),(1503,9187577558973266985127),(1504,138544975421470),(1505,134702725243019),(1506,66528037666919),(1507,68915671629080378826129576),(1508,1135035756072149085),(1509,73148646198803254827434014),(1510,119309361143974),(1511,481935743771074586),(1513,8966144543353965183130),(1514,138554573168844),(1515,133605830058035),(1516,8929174493463661822102),(1517,9298212923638247186507),(1518,1103483076057931942),(1519,8412557571358463312011),(1520,8486475166888049688710),(1521,7969822195093433688199),(1522,586850075887736166076705276042),(1523,76472675432724834878128272),(1524,132504104632350),(1525,1053895095537590298),(1526,7158178969947227742342),(1527,7158178974346683564166),(1528,3948040130970779901969),(1529,76473598022154291630325941),(1530,4362559517),(1531,1080994218401956011),(1532,73146875099735434166681735),(1533,563013731270271005),(1534,517972787999858726),(1535,1134986279256858705),(1536,14027415690),(1537,15772459212),(1538,55616380669045303061651592),(1539,1925349),(1540,7121276478999942758446),(1541,75264635363083714307678375),(1542,75264635363083714307678358),(1543,9150666051479267508390),(1544,7158160953349493571718),(1545,73449401720558669792493702),(1546,133605830877331),(1547,623996741834237455744069394462),(1548,1121530463808970936),(1549,79172421288017),(1550,828762948898177171),(1552,9298240006267967209642),(1553,4624869764775942602002249773301894),(1554,1116991675178483832),(1555,481935193411280922),(1556,534848131166699065170480726152),(1557,73148646198845033249505318),(1558,355814610286403609),(1559,101167352135833),(1560,2454453842597533747582325095989266),(1561,139104395952301),(1563,130304678707373),(1564,8966153550553824026798),(1565,76171477310752275358351477),(1566,8412584591307429724294),(1567,124806650757288),(1568,8412557571359201657000),(1569,1393961290185095804584924397894740297394962497),(1570,9298249016208954138736),(1571,544999334170386488),(1572,1012654900665982928595003260938),(1573,62128917282833),(1574,8412584595156257628305),(1575,133603213631658),(1576,101167352135827),(1577,1094477526137757831),(1578,1053969871388590215),(1579,1053892896446726170),(1580,72544293951494368339001514),(1581,102816686727315),(1582,337598990440026192890054511539132287016991),(1583,139102986346675),(1584,1135039063265132714),(1585,1040432681274720431),(1586,69823878640316744065187990),(1587,127008760971415),(1588,133606165790750),(1589,9298280542513306992820),(1590,72844606746842780149285016),(1591,1121528813869793431),(1592,2535583480105261606131404684927036),(1593,1121521114201645228),(1594,616567892008974100318041473176),(1595,810742502202212376),(1596,1053941280395296874),(1597,824254950418882710),(1598,409871000759689233),(1599,1026919682631098536),(1601,4243233078744281899050),(1602,98967590600782),(1603,1035927975088218151),(1604,98967590600800),(1605,85765866643483),(1606,85765866643470),(1607,9298253517067185266882),(1608,73446855664506345747865631),(1609,1080969476101734544),(1610,1139547611231748280),(1611,3948017612972643278879),(1612,66498447125093785481150608),(1613,85768014356507),(1614,6862891406993494630427),(1615,69518842685763405895426071),(1616,8633895931661399801870),(1617,76171477315281164759916679),(1618,1035926881885814886),(1619,1085469776522199056),(1620,6862891425685662310458),(1621,8486340022605814620207),(1623,1094501715594895495),(1624,1139544311555645621),(1625,11476000806),(1626,35738154885145),(1627,128108541304966),(1628,873792346222944394),(1629,9335115457474271305909),(1630,52779712503823),(1631,16711983320),(1632,25840603807761),(1633,864776898751496248),(1634,8634112154469883305998),(1635,837769598330101899),(1636,138555110088899),(1637,1121498023584800846),(1638,1099011913835569335),(1639,8892357570357997428904),(1640,133603750527158),(1641,123315045737123898500644930),(1642,6863017558368784269427),(1643,123617129618052973334986786),(1644,136351119540302),(1645,9187505475536813293703),(1646,20106601885204116591857456178595725346),(1647,126456052375686),(1648,106115020071065),(1649,1121529912375124149),(1650,136351656296513),(1651,117570471175457090184601610),(1652,9003105606937009897652),(1653,562982392370028573),(1654,2312442310632799041287007601115154),(1655,139104933011676),(1656,1067415241073893455),(1657,1139547061408858291),(1658,16624574905800796888358939),(1659,1139543212648317132),(1660,16616688732437931716369072554770653190),(1661,623992508675596551167242788890),(1662,136902151151776),(1663,8965991420967171367046),(1664,432395595966439455),(1665,8966158058001943421085),(1666,8633941019889576411200),(1668,15772237997),(1670,139104060121269),(1671,76473745663674069454094493),(1672,626472924366146514227314466984),(1673,837748699487789078),(1674,62129387085903),(1675,128649035137054),(1677,409871000759820319),(1678,414381199000559647),(1679,950318351422021711),(1680,1135043453593067613),(1682,76168082564861522787024961),(1683,102816082534539),(1684,136349643145294),(1686,355814609212612625),(1687,1058458625931321514),(1689,960671696029278924051612762146),(1690,14955417426364607916704153666395979791),(1691,138548934877264),(1692,1058458625931436205),(1693,12550774938),(1694,105561505611835),(1695,1121523314097201318),(1696,995398333932773533),(1697,68725987016721),(1698,136352328237086),(1699,1139547609419391129),(1701,9187577551825501847724),(1702,68915671624570731414888598),(1703,76473450448206100000424093),(1704,12415672380),(1705,8634112154473037684783),(1707,1085492866602918033),(1708,9335119933581074186256),(1710,5755866086741151178811),(1711,8707921674059747000488),(1712,409860005374976025),(1713,139104059400272),(1714,43433863757841),(1715,9150404794861318774800),(1716,7158165463545855164550),(1718,16980418716),(1719,138544975315022),(1720,4612167956919938072655),(1721,16913244361),(1722,1135012665723846720),(1723,6442663950),(1724,950328247362216010),(1725,1080969472074711069),(1726,1135039060378878064),(1727,1116971876787609616),(1728,128653330219100),(1729,102261024219167),(1733,134702188167317),(1734,7084252335878412034079),(1736,66524816048183),(1737,12885540920),(1738,131951059804252),(1739,1080932637562642512),(1740,66497819940297229111386126),(1741,12885688376),(1742,85772310036623),(1743,1116992767508578334),(1745,1135043457754038337),(1746,648571678829961246),(1747,102815745957902),(1748,134702725242907),(1750,563003285842812945),(1751,73450914385104508437086342),(1752,8412557569709867106472),(1753,1134986277444771870),(1754,132503231930458),(1755,20771215915288153484462613428554760226),(1756,136351656394817),(1757,1103507265045233832),(1758,12483518599),(1763,139101979648157),(1764,8117382631936224346265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1966436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305c5608c5d1121 0x16a466c82970a0e 0x11ec4a64297807a 0x8f425882968a0f) (w 0x18c267804b1ae6 0x1f8c2f887d8847b 0x17163ea87e10fd2 0x218442c88e910b5)) (q (w 0x198e26b882e8be3 0x14e412e821b187d 0x784240851b0062 0x19e652884710762) (w 0xd2c47ac12f0955 0x12c433c843b0b7a 0x1fcc5988d9a8cf3 0x254c0be8da492a7))) (q (q (w 0x984097825d011e 0x14e461f8bd30436 0x13e423881e118aa 0x254e0ea8d3e88e3) (w 0x86c62784710cc5 0x11cc5288953187e 0x171433c848308de 0x78428e44718962)) (q (w 0x6741a446798762 0x304c50fc8db0296 0x11c433c8a219a4e 0x8f402580630b8a) (w 0x23a43f14471899e 0x23a63ea87e10fd2 0x13742f8c4d70be1 0x53419f4a698906)))) (q (q (q (w 0x15de2bb8a08867f 0x23d2558cac11109 0x6f41974ae98962 0x2182579c9b70c2e) (w 0x29a454045d58baa 0x42c2de85b907ae 0x33fc19f8b1b0696 0x2fc10489a4867f)) (q (w 0x35041a48401080e 0x185c23385b90996 0xdc28d8539065e 0x2944240802b0062) (w 0x13744748caf0762 0x29a600d803d00c6 0x16f42db8af30ef5 0x23a4657801b14d2))) (q (q (w 0x2ac22dbc06309ba 0x17c45404a69979e 0xcfc65785b70906 0x11c426e88e90036) (w 0x18c02584cf047a 0x52c3b4433f8962 0x359436645b7829a 0x23a60a68a1e8be3)) (q (w 0x29ba50fcaab0021 0x2ba41a54af391d2 0x120421d85bb15d3 0x32bc28e89a3006e) (w 0x287c57985c50762 0x2c8c1ce801b143a 0x30b437b45c58b8a 0x2d0e3de87431647))))) (q (q (q (q (w 0x1d345a6cc2d0e01 0x187428b4bd18f8e 0x132c2e2846f08e6 0x8f4238833f0f0e) (w 0x8f602584cf00c6 0x212c2b68a091081 0x8f441688511092 0x25243f1423d8096)) (q (w 0xcfe3ea87e10fd2 0x252c11083db0021 0x7f44748a6f069a 0x15c10a43db86ea) (w 0x1a6422386610ebe 0x8dc3c38a390cf2 0x274c2ab84dd09c6 0x1f8c1ec856d1322))) (q (q (w 0x12c43ea87e10fd2 0x15e12585010b52 0x78428d82650a95 0x15e02b8a210762) (w 0x61c5b185951a51 0x33fc00d803d07b6 0x12c6b98057067e 0x133c11e84b100c6)) (q (w 0x7f44a2829c842b 0x34ec118429d86ea 0xa740b083db869a 0x1c657801b14c2) (w 0x35cc02b833f042a 0x12c26780630962 0xcec4284057847a 0x12c402b8215905a)))) (q (q (q (w 0x291c36040578096 0xa761ec873704d6 0xf43ea828f13a1 0x1f8c3ec83d9053a) (w 0x336a14ec7d50fc2 0x29845e9816104be 0x20fa19dc2651442 0x2d8c2ca433f8ba6)) (q (w 0xa940b58187067e 0xd3458d834b00d2 0xf451188e915e6 0x61c1388cda82d7) (w 0x17c219fc833067e 0x5840c3834d0412 0x2eb411f8da688e3 0x1d0c052847106ea))) (q (q (w 0x4bc1ed447190aa 0x1c19f847114d2 0x340c01e84b102d6 0x15c088829d0676) (w 0x133c03184b1047a 0x1d943f040578096 0x5ae25887d50223 0x37c0c180ab1459)) (q (w 0x37c0678d2881bf 0x288427285a91946 0x28e421d816b0962 0x101c2008063099e) (w 0x15c27287870996 0x33e02584b1052e 0x4bc1a582a516fd 0x33d43dc40df8956)))))) (q (q (q (q (q (w 0x25743e2423d990e 0x8f43b280a510f6 0xd341a582090516 0x345c01e84ab025e) (w 0xe7406780df08a2 0x18c258816b0996 0x1e1c51c84470876 0x12c410a805709ca)) (q (w 0x12c44a440cf8096 0x1fa43f187d50fc2 0x5ae113819c81bf 0x20d44f982c309ad) (w 0x201441f84571072 0x2f4a10ac82f1062 0x291c09786d704ce 0x25244b0885b13d2))) (q (q (w 0x28ec442423d87b2 0x224211ec23d10b2 0xe7411e8297855a 0x1e1c26583eb042a) (w 0x17e403180df09ca 0x16a40258057019e 0x2d343e3423d8962 0xa5c6a9894912c2)) (q (w 0x85411e803d0036 0x33c2fc85a90962 0x13943c384cb07d6 0x2ba210ac04b00ae) (w 0x85415589bd0876 0x1394031804b01be 0x148c16140df80ae 0x210c4048a351512)))) (q (q (q (w 0x21041f584250ada 0x1e1c2d484b10996 0x2124428882d0bf2 0x37c423804b1096) (w 0x12e02b84e5019e 0x272426b84851885 0x12c43e787d909b2 0x1f6c3ea804b0a9a)) (q (w 0x18c3f487e70fa2 0x1f6202bc26d0b32 0x15c3f184b11582 0x2a2a02bc0630faa) (w 0x15e02b84b100c6 0x246a067c8e70dd5 0x1cc206fc40507f6 0x1f1a10ac26304d2))) (q (q (w 0x8f644787fd12ca 0x124c14bca5505bd 0xa7642b87bd1206 0x1fba156cac116b1) (w 0xa74156833b9582 0xab6560885e853b 0x2dfc11e829d107a 0xa2c15282af042a)) (q (w 0x118466685c309ba 0x300c22d84670f0e 0x12c464780df0996 0x1d2214ec0570096) (w 0xb7c16e81cd193e 0x1ba458684d6867f 0xcfe583833f0f7a 0x1fe43d986391311))))) (q (q (q (q (w 0x170c145833f867e 0x2ca4265845b08ce 0xa74258803d0036 0xf6e0258c8f1ae6) (w 0xd34324855d0a91 0xa941998161030e 0x116c23387870b86 0xf6c594801b0996)) (q (w 0x35cc14e8057099e 0x2ee21edc04b191e 0xf425881450566 0x323c14e83db0036) (w 0xe7c26541458096 0x119c66643db873a 0xa04109445188b6 0x1ebc4a681c50066))) (q (q (w 0xf45948d3908f6 0xf6c6b984cf1a82 0x132c1fd84070802 0x323c2288677199a) (w 0xd52019c2ab0096 0x111c019860f121e 0xaac2288677199a 0xa7464783db028a)) (q (w 0x159a02bc04b00ae 0x5161fd84051966 0x21f43e38b0b0e99 0x198c26b8bb88427) (w 0xb0c3338578853b 0x107c210835f06c2 0x135c26c8c711582 0x1fa43d887cf0fb2)))) (q (q (q (w 0x1d743ea87db0fa2 0x26dc1318c3e8587 0x116c233878714a2 0xf6c06f84cb15ae) (w 0x73452c86fc880f 0x26dc63a4145828a 0x115e22d846714a2 0x9440a280a50e69)) (q (w 0x10141fd85670412 0x11c615288aa828b 0x159c10481451649 0x115c265840507f6) (w 0x9ec63f41459502 0x1014528827f0ace 0x2b5c44e846f1a72 0x6c01e81450f4e))) (q (q (w 0xb0c1ed8d73080e 0x153402b85f9191e 0x12c42d480630096 0x2b5c2338386828b) (w 0x9fe1ed8d730996 0x2a041098ac11685 0x159c00d803d0412 0x9fc20283fb01be)) (q (w 0x16a425882c3028a 0x15c2fc854d00c6 0x175a0a2c04b191e 0x35cc02b84cb15ae) (w 0x5141ed804b191e 0x1b0404b803c8427 0x1f8a04bc27d04da 0x82404b82c39582))))))) (q (q (q (q (q (q (w 0x84c20283fb0ace 0x1f543ef87b10fb2 0x12c64780630962 0x33f461f4097828a) (w 0x158c69c81f904f2 0x352a0fcc40507f6 0x116c233878714a2 0x357a0fcc1f90996)) (q (w 0x11bc2028a5104f2 0xf6c13981f915ae 0x17841948c3e83f3 0xf414e8483070e) (w 0xfec06f85631a72 0x25c0fc827f080a 0x35cc02b84b1028a 0x342204bc04b191e))) (q (q (w 0x12041d9800707ce 0x119c30b85c305ce 0x193422584cb08b6 0x18c6b985ed0ae2) (w 0x158c29f8c3e828b 0x101422585a71466 0x1e9c56b889d08de 0x323c6b98057028a)) (q (w 0xb0c04b83db0096 0x18c25887d50fb2 0x158c6398c38828b 0x37c1fd84050896) (w 0x51422884cb0427 0x25c0258c8f00ae 0x6c55686f480af 0x170c14582a5042a)))) (q (q (q (w 0x2ca4265845b08ce 0x323c6b987bb108a 0xbfc4208741041e 0x20b402584b10fe2) (w 0x213c3dd80630fae 0x9e4398409780ae 0x116c23385c3054a 0x211459482730996)) (q (w 0x21041078c8f1ae6 0x20b402584b1012e 0x25e02b80630fae 0x1f5c06f81490f39) (w 0x115c203801a828b 0x5142658ad704fe 0x12c2678c8f108e 0x18c3eb882d108a))) (q (q (w 0x51604b80570f76 0x210456081f91095 0x12c2588097028a 0x18c02b87d7105a) (w 0x323c1098032812f 0x25c22884cb01be 0x15c02580630fae 0x132c06f879d14ee)) (q (w 0x1f5c04b84511082 0xce031804b00ae 0x30c2025c9db0e6d 0x33426c84d7083e) (w 0x1f9c3b2863f179e 0x1f843ec87db0962 0x13941c640578faa 0x158439b40978fc2))))) (q (q (q (q (w 0x51651487d8819b 0x244c309821714b9 0x26620a4c5dd028a 0x5242648abb15ae) (w 0x12c402b85dd012e 0x1f5c3ee80330b52 0x1c4a02bc0630faa 0x1f543f087d7019a)) (q (w 0xb0a04bc0630fb2 0x1f543ee84b106ca 0x33603180330fb2 0x119c317857f0585) (w 0xcc25880cd099a 0x15c3ec87d5019b 0x25943e7414980c6 0x7e603187e70f62))) (q (q (w 0xb0a109c28f14fd 0x12c40fc81490ee2 0x18c3ec87d50066 0x514543414980ae) (w 0xb0a0a2c5dd0f26 0x2aec56b86130a7a 0x1f7425881450992 0x52423e85dd0fb2)) (q (w 0xcc03187d500ae 0x22244ed875080af 0x3dc67641458e56 0x2a0c1dd8149890a) (w 0x7e626c84d702f6 0x7e213fca4d0de5 0x20f438d873f026a 0x16a44178831105a)))) (q (q (q (w 0x3dc32241f98962 0xa76074809b0142 0x1d1c25889650289 0x1fc20a2c1f90962) (w 0x5160a2884f12ca 0x1ef438885610e69 0x2b043e341f98f76 0x1ee40fc87c48653)) (q (w 0x1a6c0194145828a 0x231c047855e83f3 0xd940e288dc86cb 0x37c26685e30516) (w 0x1ee439f827f0036 0x9fe416883d0e36 0xcc6b68793156d 0x984133828c86cb))) (q (q (w 0x1d4409a89e30db6 0xa944b2884f0e56 0xcc06f84cd0bc6 0x1d345268700851b) (w 0xab21c6c84b0e4e 0xa3400d838d12ca 0xca43de428d8962 0x12c413f8365051a)) (q (w 0x5140fc80570066 0x12c41b288ca84ff 0x7e413f87f30fde 0x259442f4145828a) (w 0x86c123849a84ff 0x14cc29d80250016 0x28840f0867918aa 0x6c1f1428d921a)))))) (q (q (q (q (q (w 0x2a194c28d055b 0x1394658826304d2 0x10ec3b28ab086cb 0xacc24b81030902) (w 0xd9413f820f075e 0x2aec1948ce51442 0x15c0a28033121a 0x40c374420f8962)) (q (w 0x10ec241848d0902 0x1ef43e2876509ae 0x339410787bb0f96 0x243455d8a21075e) (w 0x12c40198057028a 0x1d2c61686fe841f 0x1d945eb833e84ff 0x1d0461686f4867f))) (q (q (w 0x9fe272827f067e 0x9fc3dd833f0f89 0x83c01e801b1a52 0x2aec258832909ca) (w 0xcc0a28057121a 0x32c4133800a841f 0x288414684e504c2 0x125c1f1427f921a)) (q (w 0x8040ff823907a6 0x15fc152873104ce 0x288448d8349075e 0xf2c1f382ad0452) (w 0x2aec264820f155e 0xcc0a28057121a 0xcfc35082b2841f 0x9fc26a803d0036)))) (q (q (q (w 0x1fec1ec8a470d86 0x9fe39c87f30fde 0xa3648d857f1195 0xf400d8c2d0dd9) (w 0x9fc55783e7051a 0x1fbc3d987f30e72 0x243455d820f0fe2 0x15c0a284c90962)) (q (w 0x16ec07341458066 0x9b4518420f888e 0x156c4a285290666 0x9fc1598d8084ff) (w 0x9fe02b81450962 0xa3612f82650e19 0x9fc00d826d004a 0xcc02b8145121a))) (q (q (w 0xab6136814484ff 0x333a194c4430665 0x35041a682a504f2 0x9fc156832902c2) (w 0xcc02b8145121a 0x34a42fe8526855b 0xab40128333030e 0xcc0a2827f0962)) (q (w 0x6c12f8908804b 0x15c13f802513aa 0xa32012c033028a 0x24341148349054a) (w 0x111c5628be084ff 0xd2c073849f16da 0x9c4386428d8bc6 0x157431742ad84ee))))) (q (q (q (q (w 0x10142b143298b72 0xcfe55084cd07f6 0xccc156c2ad0315 0x1e4c486828d054a) (w 0x5140fc827f0036 0x7e6012803300ae 0xd2415282650e61 0x343213fc90d0452)) (q (w 0xccc146ccb10aba 0xd961a48d4106ea 0x11ec1e981fb0075 0x2c431585bf08de) (w 0xd3411c80af0652 0xebc0238161030e 0xa9446d87310666 0x243455d84c906ca))) (q (q (w 0xf2c13f8aaf0ee2 0x15c0a2802503f2 0xf2c13f801b0066 0x15c019802503f2) (w 0x1643a14025828a 0x16642c885b0d9a 0x118422b41459082 0x29020fcc5dd129e)) (q (w 0x351c4db870d048e 0x15c6b681f90932 0x7e601980250bba 0x42a13fc53f0b4d) (w 0xe1c22d83d716da 0xd345938793129e 0x26dc191832b0486 0x24342028ad71226)))) (q (q (q (w 0x15c0fc890b0c5e 0x7e601980250bba 0x243456b8a850c25 0x2e7461f43298bba) (w 0xca45af85870aba 0x17742648d0f136a 0x7e4520890d1576 0x960198057004a)) (q (w 0x10cc3508aa7130d 0x6c131864c80af 0x1394539811704f6 0x1cdc52386c100ae) (w 0xb0c3ec87e10fce 0x2aec3ec87e107b2 0x1f743eb87d5012e 0x9401980630962))) (q (q (w 0x26c40398c4e80af 0x318c686870c812f 0x22cc0d9411784c6 0x32ec3868919066a) (w 0x32bc29a81170036 0x114415587830b4e 0x298a08bc4050802 0x41c0a741f98556)) (q (w 0x32ec04b8a6f03f2 0x13342028caf14ae 0x25c0a741f988a2 0x7e42728c151362) (w 0x35b43c984cd022e 0x9402b84510066 0x8c400d899c822f 0x313c04b8bab18a6)))))))) (q (q (q (q (q (q (q (w 0x15c155811719fe 0x84c01e4057804a 0x1f540668056822f 0x1202066c0630fb2) (w 0x1bac0828c2f0b7a 0xf0405882f5061a 0xcc2bf83710da2 0x18c3f387dd004a)) (q (w 0x3342648abb0586 0x1f743ea87cf0fb2 0x15c01980630962 0x25340eb87ae819b) (w 0x32ec116870d1276 0x10141fd80df0ace 0x35b419f869b099a 0xcc012860f08a2))) (q (q (w 0x75c146833481bf 0x424629894d060e 0x13246018cff189e 0xcc02b80cd01be) (w 0x1a5c26b4057804a 0xda408c803d13ca 0x9402b87d90fba 0x1202066c4b100c6)) (q (w 0x139428a81f9893e 0x41c60a8af7062e 0x1e4c073820f18b6 0x83e22882ab129e) (w 0x35045c4827907ed 0xaac0198057041e 0x2562107c025019a 0x340c67f8b050212)))) (q (q (q (w 0x183c11480df1a82 0x3341558349041e 0x15e012803300ae 0x1202025c04b0fa9) (w 0x184c10b83c51a3e 0x132455d8ad71226 0x12c43f0804b0e26 0x1f7401980570bba)) (q (w 0x12e03187d50fae 0x2b5c4da85ed0c99 0x177426486871576 0x9bc08b40cd8fba) (w 0x15c06687130fae 0x18c39b8033004a 0x37c2ec838681bf 0x1cdc09a89e30d82))) (q (q (w 0x33438987930d36 0x18c3eb87d50096 0xcc02b85dd004a 0x32bc04b81a08097) (w 0x1774666844716ba 0x31cc3bf8912819b 0x333406684e50c1e 0x12c2ee8b5d0556)) (q (w 0x96019802500ae 0xb7c30380ef0cf9 0x1d6c1bf89750067 0x340098017137a) (w 0x16fc2e485c70516 0x12e41383850706 0xcc00c82f50f49 0x206a00cc3d9148e))))) (q (q (q (q (w 0x133439e80190ac6 0x1774413804b101e 0x1d6c14585c90c56 0xd744de85c70b7e) (w 0xe4440588070fa6 0xe4c00980170702 0xe14006838306fe 0x20f200bc063004a)) (q (w 0x2eac6084019931e 0x25443a8402585e6 0x67c018825c8097 0x2c3a02bc2a905d6) (w 0x162c1d08063870a 0x33647e89fb0bba 0x24f206fccab0f61 0x28406541178976))) (q (q (w 0x84e2ef89b6841f 0x85e01a802907a5 0x1d043a58d5d0e6d 0x29fc38942318e7e) (w 0x229c64e428d8fae 0x19a42b442c382f6 0x122c07443078452 0xb341974329890e)) (q (w 0xd76259857a867f 0xd961898bdd0c2d 0x167a1c6c2a118a1 0xf0621584d907ea) (w 0xf2e20f84b509b1 0xd921ebcc2f0315 0x3c432243db88ee 0x334c030864487eb)))) (q (q (q (w 0x2cba1fbc4d9082e 0x7bc59f440583fa 0x944062805f0046 0xafc0bf817d04a6) (w 0x17e56b86188047 0xdba15fc2470ead 0x602011c3710046 0x100c2b34181825e)) (q (w 0x101e11489ea8807 0x1194163811d01d5 0xd2c034817302e2 0x4760a6800f069a) (w 0x110e216842b0ce1 0x1d8a228c6690acd 0xc7417744578212 0x118608c87f288b7))) (q (q (w 0x2dc2232c8e91b5d 0xfec1f344678a7e 0x440058c2287f7 0xcb41928c7e88ef) (w 0x124e5ce8af488fb 0x1b0a24dc53102b9 0x2c1c31c44cb9afe 0x135617a8d92899f)) (q (w 0x2d9c3d844e38092 0x1f5a28accc50fbe 0x2c2161ca130586 0x3212291c56307f2) (w 0x149e2b881c9081a 0x112e2c6844b0c65 0x12c4417832909ad 0x191c2c688050c66)))))) (q (q (q (q (q (w 0x20c418287670612 0x15c40e48c85046a 0x17a440383a107d6 0xbd430c853d1066) (w 0x14a63f7852706e2 0x98c507828b0b61 0xe84225883709be 0x1bcc18f86190a7a)) (q (w 0x20d441988070a52 0x17242b881c9190a 0x149c2ee883b0bd2 0xa5c284444b89c6) (w 0x184c30b851f05ea 0x16c42da85c90876 0x112c3dc88350526 0x1a4c26c429789c6))) (q (q (w 0x1552293c4b10c56 0x1f54319856b0c9e 0x17242d8828b052e 0x14fc29342979076) (w 0x17ac1318c85105e 0x186447d84808a4f 0x142c287851f0746 0x20d4293879b190e)) (q (w 0x138c2e485af0876 0xa5c41d844b0f72 0xa5c56a8616852f 0x103466542978fde) (w 0x112c48985dd1346 0x20ec26f8296881b 0x20d42a684e5081a 0xfec319429789c6)))) (q (q (q (w 0x15fc4b3856300ee 0x103614b883700ef 0x15fc2068a4109d5 0xa5e2718297106e) (w 0x1fba206c2010a89 0x235c1b8444b8ca2 0x20b468e87d489c7 0x4de25d81368a1f)) (q (w 0x2f1a293c2930f71 0x704294c25f04ca 0x151619389d48a77 0x1d0c3a68b870e81) (w 0x18622aac7090e7e 0x189219fc613067e 0x280c28d455b8ada 0x15ee2908a888af3))) (q (q (w 0x2ec4164826518fd 0x278431745958436 0x306456c80488b8b 0x155e1ec85568ba7) (w 0x175e29f81fd1929 0x19b22ecc17f0e81 0x275c064844d00ba 0x5f400f8a831456)) (q (w 0x135c1dd813302f6 0x7f40e5413389b2 0x2c822f1c3750bbf 0x9ac00d45f189ce) (w 0x26341ec8a448bfb 0x183e36b88851072 0x137c2d885c91305 0x13ac03a8569110a))))) (q (q (q (q (w 0x313c33f828b111a 0x77c43e8b270692 0x184e0ee881f17de 0x2ec433f82cd18b5) (w 0x8a410d8c7f044e 0x7740e8886d0c26 0x77440f8bee8c27 0x52c0a6867e8c3b)) (q (w 0x1c9c12f8d7a8c4b 0x22440ee861d0c4a 0x31145fd46398c26 0xc4c3fe8b95111e) (w 0x1c9c448830f059a 0x19fc42584bb05de 0x18e462085ef1232 0x184c44881d110da))) (q (q (w 0x77430e86250e4e 0x2dfa309c2f10977 0x207c436829f0552 0x1ff456a86128c3b) (w 0xbce25d82f30c3a 0xa2225dc1fd0bdd 0x89c309c25d0152 0x945ce461d8372)) (q (w 0x207c25d830f0c3a 0xba617982e705d2 0xb9c174821b0691 0x1b402b42e985e6) (w 0xd3402bc2eb04ba 0x12ee179881f0692 0x299a30ecc5b0cfd 0xbcc174881f044e)))) (q (q (q (w 0x77430e42f38976 0x12ec174822705e6 0x1f9c17f87ce85d3 0x12ee595875285e7) (w 0x187642581410fc5 0x14ea312c2930689 0x5fc2fd453b861e 0x1d2c21789948bf7)) (q (w 0x1adc3a687430ea6 0xd4c67c817c8c73 0xdbc07c82f705f6 0x190231fc17f06e2) (w 0x5dc673834106a2 0xb7c09e8d328c93 0xa46148864902f6 0xd4c17d809b0142))) (q (q (w 0x18fe1b783710c7e 0x23b2022c0450251 0x3746ce46498402 0xdd416285e281bb) (w 0x4a405c81268c9f 0x1986052841a8173 0x2fb2331c77705dd 0x19b603680130062)) (q (w 0x151c1cb83cd0cbd 0xf3614f82ab18d6 0x19aa32fc29f0429 0xaa404780ef02fe) (w 0x24b45b287688cfb 0x1a1e154866b01de 0x137c10089690c29 0x2edc12e86ad0396))))))) (q (q (q (q (q (q (w 0xa2c49586730d0e 0x68417582e7053e 0xe040a982ab0cea 0x54e33e82a9033e) (w 0x19ce53b89790bf5 0x18cc05f81610319 0x72c1238245069a 0x2f2a33ac29f189a)) (q (w 0x2504291467d82f6 0x1a4e54b884a8d0f 0x54a1fcc3f90805 0x11d430b41538212) (w 0x24bc2d885c90807 0x1cc4110874f16e6 0x174c29f84eb0e92 0x54c14f828b18d6))) (q (q (w 0x174e15582e71272 0x1d42e485670cf9 0x2f7c3ab862f025e 0x6dc2c680b70442) (w 0xa2c3a785d3153a 0x24e40a980ef0556 0x2c045ef40b785ce 0x1b4a2e9c939036e)) (q (w 0x24c36a86d916b6 0x9a401e827b02fe 0x1cc429f86150b92 0xa7c155828b0ba6) (w 0xb9c49c815301de 0xaac2768b55016e 0x1c3c02445d385d6 0x15fc2b384eb07ca)))) (q (q (q (w 0xaac2e9822d12ce 0xb9c49c81530026 0x3bc351817a87cb 0x14fc3988221016e) (w 0xaac14f83e518d6 0x2de0a982e71272 0xf964268b5b1091 0x4d43948b5b0e49)) (q (w 0x4d442343e587ca 0x1cfc0bd83e50e46 0x89c175825c87cb 0x174e0a9866d02a6) (w 0xf222ec45d0891 0x6c07545d38ba6 0x150c55d866d82e6 0x4722a1c9390c32))) (q (q (w 0x17a42a18ad70992 0xd340db80691762 0x4c557814d17be 0x19f43a7411d9272) (w 0x804398414d96ca 0x186449c829f0b1e 0x5341f2454385ce 0xd3429b812f029b)) (q (w 0xa2c2a18bf70742 0x17a42e4801301de 0x47423a86190c2e 0x24e42e9824b053e) (w 0xaac1548153016e 0x271c39843e585ce 0x18cc1f28add0b0a 0x185c2f486190026))))) (q (q (q (q (w 0x54c49c829f08ea 0x8b422843e585ce 0x172452f814c88a3 0x5f43a6414d8c2e) (w 0x14dc5608d768a6f 0x150e56087428a6f 0x14de29b80a50e9a 0xa7c3988a990ce9)) (q (w 0x20bc53b8285020a 0x1334200814d0a6e 0xa2c1a6812f00da 0x18642f4800701de) (w 0x185c31584510962 0x4741f2893908ea 0xb9c05b85d30496 0xaac0a982a9053e))) (q (q (w 0xd1c1008bde823b 0x54c23a8619023a 0x185a08ec2e71272 0x804635414d944e) (w 0xaac08e829f05ce 0xf962768c668553 0xbac15582a9079a 0xaa608e82e7016e)) (q (w 0x24e429c8d090e61 0x100410083cc8803 0xaa4116834d00ea 0xa7c155811d18d6) (w 0x2de05b82e702a6 0x1c6c41f89250fdd 0x116422e8616823b 0x1d342a1873e82a7)))) (q (q (q (w 0xf363a182a99782 0x216a200cbc10e85 0x11664c684519836 0x1cfc3a185770ea5) (w 0x2f2c3a7445d8e9a 0x8b44b1834c899b 0xc7429f8c6a8a87 0x174e1b884608aef)) (q (w 0x15dc1788c6515c5 0xa7c1558731063a 0x29dc2ac4577816e 0x34ec01e8c4d025e) (w 0x292a2acc25f037e 0x29aa2f9c5f30726 0xd342ae8a750ce6 0x2abc2f9863102c2))) (q (q (w 0x2dc0c58cf314da 0xdd44cd8c4d01de 0x99418a82790036 0xa7c155890d0e62) (w 0x3bc0bf41618ab2 0x1d0c17880930be7 0x322462681f50d9a 0x156414f8a7710aa)) (q (w 0x10bc51e88648127 0x21d442a849d165a 0x9ac13282e909f2 0xa7c049803d0a52) (w 0x29dc51b40938ab2 0x24c13c826d1912 0x1592049c559053e 0x255463b42e98452)))))) (q (q (q (q (q (w 0xc546448c251876 0xaac04982f5062e 0x24e0b08559053e 0x17e418c8b4f0aed) (w 0x24e2ac81610126 0x58629d81d100fd 0x2b1447b8a771259 0xbbc52d81611232)) (q (w 0x22b45a78161922a 0x14a604985f90632 0x586049816105d9 0x215453b8b9f0f45) (w 0x21b20b0c09302c2 0x23bc432826d0c12 0x1bec53b848d1812 0x6fc27d887510aa))) (q (q (w 0xc5c17a852909f2 0x97c6d8452982c2 0x302229dc315061e 0xc541878c8914ee) (w 0x24c294853b122a 0x9ac6ca409382c2 0xc56258816184da 0x2eec63b45298c66)) (q (w 0x9ac18b85ef093a 0x317a18bc07f04da 0xc5618782ed062a 0xe141c0839118b1) (w 0xb443158be48703 0xbbc0c580d701a2 0x3466b482a101fa 0x9b4135898d0b3d)))) (q (q (q (w 0xf5a06bc5290ad6 0x15a44b1806b02e6 0x18c42f282cf09d6 0x5a4089818a8723) (w 0xbbc1c8862b05a2 0x44c18d8c5e8227 0x20e408a874c8227 0x56c16482ef01de)) (q (w 0x34406b86d70226 0x7740ef82570702 0xc3c136826b062a 0x99427e8317160a) (w 0x1d42068c25f0a52 0x1b6a06bc0ef02f6 0x9b4135888f1896 0x35c177411381a2))) (q (q (w 0xc3c08984b118be 0x34412f8265184a 0x35c0a0875081af 0x213c06880930fce) (w 0x97c61240d181a2 0x20f206bcb0504ca 0x1b6c3a8814113c6 0x1f9c42780d7030e)) (q (w 0x4cc3a840d78126 0x12dc3c4882510e6 0x24c3f3872b112e 0x35e068884f01ae) (w 0x17bc26c84251909 0x97c3c78299096e 0x44e01e8265160a 0x1d4a0adc1610079))))) (q (q (q (q (w 0x24fc08981870f3e 0xf4068815b096e 0x1fa425b81608227 0x24c01e80d10226) (w 0x20fc21288908227 0x1baa0adc62709b2 0xf5408b416193ce 0x2cd43a141178ac6)) (q (w 0x1f6413581698d9a 0x5a43ec42998126 0xa8c2768b2c82d3 0x77c63183651352) (w 0x220c5054315861e 0x35c13582571842 0xa8c60684eb01a2 0x2d04145826d0592))) (q (q (w 0xa6412f82f105de 0x26342d04317861e 0x44c423884b0a42 0x9b414c824b01ae) (w 0x344c31c40d784d6 0x1f545f887e08637 0xc6c3eb86c10e6e 0xd9427582571842)) (q (w 0x24c23d84751466 0x9ac136829904be 0xc6e18b80ef01ae 0x35c18d84750391) (w 0x41418b40d7862e 0x35cc03281728393 0x3442a5831500da 0x4244828365036a)))) (q (q (q (w 0x7240c5847f08ea 0x3074136826b058e 0x35c0ef892b18c6 0xc3c0dc8299062e) (w 0x1fa032c30f06ea 0x17e418c8b4f04ca 0x44c132850481a3 0xa6412f824b01a2)) (q (w 0x5041a0406580ca 0x35e53b874281a3 0x44e3ec8997105d 0x360a0c5c0ef0cc5) (w 0x19401e80d714ee 0x16b442040658126 0x1c9a049c93f0fb2 0x35e41c88910d26))) (q (q (w 0xf20e4cd8d0e71 0x10a420c429984c2 0xf413086be861f 0x20fa18ac0a5012a) (w 0x26344ca4317932a 0x62e0c5817a8633 0xbc218dc513145d 0xe0c4de40b7816e)) (q (w 0xbb21c0c19d0342 0x75c18e80b7816e 0x90e27e824283af 0xa5a1c8c5dd0b7d) (w 0xc4407e42979216 0xba612382e881fb 0x23201fc90d007d 0x70c23b408d8932))))))))) (q (q (q (q (q (q (q (q (w 0x38607083728387 0x13202bc34700ad 0x8a42ca404d872e 0xf5e1898d1086e7) (w 0x4b2026c4330099 0x2bc01d4433831e 0x14a64b9873488ef 0x5d413380e50395)) (q (w 0x22bc092453b8306 0x14ec0b18559810e 0x60c02083490696 0x278c05286cb007a) (w 0x58e081880b02fa 0x14ee67081850bc5 0x18b22bbc47f05e1 0x13fc27e8871002e))) (q (q (w 0x16b659982ec8b2b 0x461ee8c070021 0x273a1eec1370e11 0x71405b45e39916) (w 0xc6e1e2831a8c57 0x29121e2c25f1765 0x6ca316c6cd14fa 0xa3231cc109020e)) (q (w 0x12e4256428d991a 0x1c2439b8c9b07b2 0x1cfc3a087430e96 0xa341184663851a) (w 0x27f43a84231927e 0x163454e46738e86 0x2b04339874d13f6 0x1c2425c873f0e86)))) (q (q (q (w 0x1d0a33ac7410e86 0x2e0a33ec74113ea 0x109c2b886b704ea 0x17b456084d90e9a) (w 0x12e439f867d0906 0x5c33a8753049a 0x1b843a087430e12 0x1cd41b18cb48ae3)) (q (w 0x2b045f4874c8cfb 0x15c433e873919c6 0x1d4c126873f0972 0x1d0c38480170cea) (w 0x27d424186e10e82 0x1d043a186750ea6 0x101a2b8c0170dc2 0x77c28e440780de))) (q (q (w 0x19f662f87308ceb 0x2ed2203c4071769 0x165c05846938a86 0x148c10685a68b2f) (w 0x20fa106cb610b02 0x148e416882f13f2 0x4429a81f51725 0x2f541cd80b10b06)) (q (w 0x1a6e1cd80b11542 0xe6c0588aa117a9 0x1204077820a8d47 0x1c105c1730766) (w 0x15a4590806b07fa 0x258c034820a8da3 0x92c368822f000e 0x1d4458887368417))))) (q (q (q (q (w 0x82c368c6e10ea6 0x19412584610036 0x82c134803c8417 0x1ea455080170556) (w 0x38422285bf08d6 0x28041cb878b0d36 0x2c435185830022 0x9343a9420b8736)) (q (w 0x93637087410e86 0x188c25b8b5304a9 0x1bd407a87ba84ab 0x1c1c07a87cc8c47) (w 0x2d9431182550df7 0x2dd4104824d014a 0x101c01e801b0ad6 0x2cf405885830022))) (q (q (w 0x384351820b0a46 0xe5c058856b0d36 0x1e2c5508a010736 0x11142df85c90f52) (w 0x1c1c4af87cc8417 0x1eea12ac861112e 0x12dc37a884f12be 0x217c1818aac8a47)) (q (w 0x148c3de869b8dee 0x2ebc09445238802 0x120401780350072 0x337c32d402f8206) (w 0x6c017819f0d47 0x148c12a419f81c2 0x148e34d874284ab 0x1364159841d0d8d)))) (q (q (q (w 0x1b1e29187bc8d37 0x2cf40cf82550d36 0xa2c1cd8393073e 0x16fc23585c90f52) (w 0x384550820b088a 0x67e50083970f16 0x1f643f9835701a1 0x3463a188611082)) (q (w 0x1fc4387c30d0c0d 0x200a391c6f51746 0x12dc383887f0e1e 0x1a6e34d8d210e46) (w 0xd401c80070465 0x6c08284810766 0x19415580d10d36 0x28041cd8397033e))) (q (q (w 0x17243c5828b0f52 0x2a8410584450b7e 0x303c13185ce833f 0xe7c08281df135a) (w 0x67c00d87a91542 0x2e410283308d37 0x2e628c8233015a 0x21dc3f481330e59)) (q (w 0x1c3e42888290f1a 0x1c3c56189231951 0x12c68286bb0aaa 0x1440c180bd127e) (w 0x144c5c88129024e 0x36424080b903aa 0x19e434d8b3d001e 0x28041cd83970036)))))) (q (q (q (q (q (w 0x11ac3d4878b0516 0x2a8410584450b7e 0x355c475404b833e 0xe7c12a82c10566) (w 0x17243d4878b0516 0x12c55084450b7e 0x54403381748173 0x29433140bd82aa)) (q (w 0xcd20a8c571007a 0x1a6e4778b410402 0x5442308bfb0e35 0x319c34d46bb807a) (w 0x1aec41f469b83be 0x346c3f446bb82a2 0x1c8e41f875310a2 0x1c96375830d0fcd))) (q (q (w 0xf412681c709ad 0x67c55087a90d36 0x1f5a0e3c0b90096 0x1c8c25b86f51622) (w 0x1a6c01e472788c2 0x2e40e38d210e4e 0x67c3d48aa10096 0x2e614685708097)) (q (w 0xaca0e3c39f1879 0x9cc607469b84f2 0x71c34d85cf03ca 0x1ea4145839f04aa) (w 0x2a840cf85bf0b92 0x19459e800f0012 0x71e222878b0096 0x3c0e38c3d0035)))) (q (q (q (w 0x12c0328b3d0012 0x5ba025c445073e 0x148c09b871f030a 0x19459e87bd118a) (w 0xd5c1a041858fb2 0x1f640a081850fe6 0x12c3a188611082 0x1ea43c5828b002e)) (q (w 0x2a8422285bf08d6 0x26cc510871e8097 0x1ef4291801b0cf2 0x218442c8841105e) (w 0x1ea414583930e86 0x12c155819f0416 0x28920c2caa10f16 0x173c1308263131a))) (q (q (w 0x71e46d865b03aa 0x222c2b08a210e59 0x71e0e3883f0ea6 0x173c13089e30d85) (w 0x7540978b7f11ba 0xa2c32d834d038a 0x213c3dd8227055e 0x236c0e3882d0e82)) (q (w 0x1ea41c9839f0cf2 0x12c155819f0416 0x71e0c28aa10f16 0x1c1c3828ac30dd9) (w 0x255431388968417 0x152a105c4cf0416 0x1a6c2e78acf04e6 0x4bc4f643418036))))) (q (q (q (q (w 0x8840e4834d10d2 0xdc24041c9943e 0x82a235c3b10a3a 0xa2c12a82c10392) (w 0x287c2b885cf0556 0xacc52985190a6a 0x9541a0846b11b6 0x6140e3801b007a)) (q (w 0x17240cf804b0556 0x1e2c3d485bf0516 0xe4c2228a011542 0xaca025c397073e) (w 0x287c49f818584c6 0x14745a281d50b9e 0x332451c88db08f2 0x67e1558a610096))) (q (q (w 0x285a0e3c201163d 0x72661987310a6a 0x67c53080170566 0xe842038b468417) (w 0x12c5cb83010022 0x120212ac2ab14c2 0xe842dd83ad12ae 0xd0653080170c62)) (q (w 0x1f1a1c9c3030c0d 0x12341c987b915ca 0x1d44616883c873f 0x22621d6c39f0f96) (w 0x1bfc379870107b2 0x2884395446b8dea 0xf41cf884f0972 0x16fc2e4846b075a)))) (q (q (q (w 0xe5445f83a308f2 0xaac0858a610682 0x5c12a81c9055e 0x82c0cf8a610096) (w 0xe0c1bf81f8833f 0x42c025819f071e 0x12020cfc2af0556 0x57403181c98c16)) (q (w 0x16fa031c38306fe 0x16ec30b41c98392 0x97c19781c908de 0x28743988517168a) (w 0xabc155810b14c2 0x20dc20e831683f3 0x3741428537017e 0x24fc110834d025e))) (q (q (w 0x35e0c6803d01ae 0x196c06b82ad06e9 0x35e29885130c1a 0x35c567825f067d) (w 0x11cc23c85bf0722 0x287c180808303f2 0x14c03188db0742 0x67c50e85750e62)) (q (w 0xaac530804b0216 0x1446144053855e 0x287c6c5826100c7 0x145c57588db08fe) (w 0x12642ba801b02ba 0x35e5308a1d0e62 0x9846c580510865 0x1cc400d825f143e))))))) (q (q (q (q (q (q (w 0x20ac521867e81bb 0x183406e86ad0ed2 0x16fc1c880d70a3e 0xba424c8575055e) (w 0x298450e873104c6 0x18a06bc0530036 0x97c50f82611262 0x35c1c1847b11b6)) (q (w 0x28742ba84990e62 0x14c00d8a610096 0x59447c8a3880c7 0x97c498818f1722) (w 0x5c50f865b04c2 0x35e398801b0096 0xdfc6648c33117d 0x1cc406b88db071e))) (q (q (w 0x18c0298a61002e 0x14e029801b038e 0xba413182610289 0x298400d81c70e62) (w 0x5ea031c053105e 0x23dc5308a1f1266 0x18c37b80f5055e 0x14c3a182ab0f7a)) (q (w 0x217c18182de81af 0x1bdc07a80d7143a 0x14c3a187bd00c6 0x20ba029c2ab0516) (w 0x3d42be40639686 0x1c4206bc51d038a 0xc5453f817d0482 0x5c06b87b90f76)))) (q (q (q (w 0x29fc36f40d78556 0x1bd437980a51b32 0x12c075801701ae 0x29840ed8731055e) (w 0x6c01e83b10a3a 0x100206bc0530cf2 0x43c3a884d719de 0x37616e82e30606)) (q (w 0x18c06b86e10e6a 0x6c01e851d038a 0xaac02986790762 0x31a2029c0170516) (w 0x18e39f8741184e 0x212a06bc4390695 0x147c06b88511486 0x21245e484aa81af))) (q (q (w 0x35e1a5812f01ae 0x5164168b6b107d 0x5120aecc370c65 0x10ec1a5812f01ae) (w 0x171c23c85170a62 0x17c206bc01702ba 0x21620b2c9630446 0x21040cfc82f184e)) (q (w 0x5742fb816501ae 0x7ec4bd834b025e 0x10ec23c85170a3a 0x5c02985c70b82) (w 0x102a029ca610096 0x19c13082470472 0x36f41fe8155168a 0x1b0c54886dc80cf))))) (q (q (q (q (w 0x29140a240d78d82 0x2a4439c415d80c6 0x1fba0b2c7370ea6 0x291c0edc7d51522) (w 0x35c0ae81650aa2 0x1c45be8261131a 0x5043ea415d87aa 0x18720fcc73f105a)) (q (w 0x10043b2420b8b36 0x7e4105874118d2 0x5f4031420b931a 0x8e4205856b0416) (w 0x57403c808f0152 0x147c0038083168a 0x147428b81fb12f6 0x18c4f6814480f3))) (q (q (w 0x188c0bf4063923a 0x50425b81108107 0x4462a880a50106 0x1d4c3a68ab51511) (w 0x444031415d98d2 0x147c48e853102ba 0x277c03c81b28223 0x19c48e843b0cf2)) (q (w 0x11ec2e0860d05de 0x14c402585750742 0x298428b81fb12f6 0xe0c22384790a3a) (w 0x1e600b80530b8e 0xf4031811103f1 0xbbc21d80790036 0x145c23d85c10c1a)))) (q (q (q (w 0x18e02985c708f2 0xe84031823f0ca9 0x7ec4bd804b0aea 0x11e428e8a610a2e) (w 0x1c7a031c5c70706 0x45c1ff821f0cda 0x1e634a86550b12 0x67a088ca7d095d)) (q (w 0x1f64430814100f2 0x19c03187431082 0x14c430683a105de 0x12c00b8575123a) (w 0x11ec21d838300a6 0x7ec4bd85c1088e 0x11e428e8a610a2e 0x6c19a40638b8e))) (q (q (w 0x19e03287b705de 0x1f6442c81410221 0x309a03cc7431082 0x15bc4e641118282) (w 0x2a944fb82f9090a 0x212c3028603084a 0x45e088884f0f76 0x221468e835d13ed)) (q (w 0x45e08b88191092 0x181425a84b319b9 0x1ee441e850f02bb 0x201441688310ece) (w 0x57468b4117822e 0x1d143a087350ea2 0x19ea0aec73b0e5e 0x18142128a1119ae)))))) (q (q (q (q (q (w 0x1f9c3d887e307b2 0x1f5c3ae87db0fc2 0x14cc0ae81170faa 0x45e28f8501076a) (w 0x8d408b8b570741 0x7ec4bd80790c36 0x10ec23c851d0a2e 0x14740fd80670706)) (q (w 0x2b7423d84790a2e 0x7ec4bd80631702 0x11e42e485170a3a 0x12c00b85c70b82) (w 0x3232031c05314c2 0x247a033cb3916c6 0x45e1128079848e 0x5442b88d2512a1))) (q (q (w 0x118400d893f0126 0x1f52049c065007a 0xf344f681519522 0x4bc0c8872304ea) (w 0x6c00b817302ea 0x204032803d08c2 0x45c23786170126 0xb946b4804b01d6)) (q (w 0x764398838303c6 0x77c00d8b4b14c2 0x11e422382b10a3a 0x18c402980630516) (w 0x18c02980171696 0xbac4d78340822f 0x29842c6858f181e 0x5c2ee8633036e)))) (q (q (q (w 0x1474306857682bb 0x144c30c419f8a32 0x72428b41b388e6 0xbac17281b30393) (w 0x1cc20cfc5bf033e 0x67c2fb815d14ea 0x16fc0318a610096 0xeb4235415d822e)) (q (w 0x67e0e3803d0d8e 0x4a40cf8ac90c65 0xa2c3988535040e 0x14642ee8cd10b92) (w 0xe845ab851d0746 0x1cc2105ccd10a5a 0x11cc105820516ae 0x14b428c851d0742))) (q (q (w 0x3344530804b002e 0x57459e80d901aa 0x45c2df806300a6 0x8863508aa28417) (w 0x8bc1d185f1033d 0x7ec0ea85170036 0x2d5c1a0419f836e 0x82c110819f0e62)) (q (w 0x298402580170bba 0x33442df85c90516 0x57459e80d9001e 0x67e0318053022e) (w 0x1f5c3f089db0e25 0x97c197420b8faa 0x248c1b6422183ca 0x1554112c20b102e))))) (q (q (q (q (w 0x2240b94241927e 0x884575824104ab 0x17c2110c2f5002e 0x98c11042ad843e) (w 0x79428981b3055a 0x98405641b388e6 0x250c38d41e58466 0x2e40528837107e)) (q (w 0x24fc25d820b1916 0x79400d803d04aa 0x8fc2f841e5802e 0xe840e481b303ca) (w 0x28e450e85750e62 0x231406a80d9033e 0x334459e8009001e 0x14c031811702ba))) (q (q (w 0x2c2029c04b14c2 0x6dc2a38395048e 0x215c58587bc80c7 0x2c206cc743105e) (w 0x42043c0870492 0x18e02980630402 0x212c3f18d610e01 0x35843ec41178f8e)) (q (w 0x21043de86f702bb 0x1d320d9c743033f 0x6cc56081c9822e 0x362c4d080ec83cb) (w 0x9260c181688443 0x12dc12acc7d0fd1 0x212c46887e2855b 0x10241ff85628563)))) (q (q (q (w 0xc062ef8c6085f3 0x120c2614315980e 0xc0430c88f10366 0x301c63081cb04ce) (w 0x109408b43018d26 0x111c4794317956a 0xd76663822e8683 0xd1c07581731191)) (q (w 0x11bc2e3835d055e 0x36418a86190906 0x30842cb820905f2 0x14c0258017036e) (w 0xc56180803d0036 0x143a1aec9d10989 0x421c8c35d014a 0xe440d9439f847e))) (q (q (w 0x10ec49f8571022e 0x1ac0758b3d02e6 0x3c2a1896307aa 0xc541cf8b210ad2) (w 0x18c180801b007a 0xaca031c04b002e 0xbe40b98117927e 0xd1c07580d90b2e)) (q (w 0x6c01e82090446 0x111c2a186931642 0x2e042fb8a3919d2 0x14c025801700c6) (w 0x88c0eb8c7e80c7 0x27c4590819d0cee 0x301c2a18ac70556 0x63414089a4833b)))))))) (q (q (q (q (q (w 0xbe44b1806f02e6 0x5c3438597045e 0x6c0758065007a 0x14c0318c15033a) (w 0x318411f82090096 0x67610f8c6080df 0x3bc4c982238022 0x1a4c03185710586)) (q (w 0x258c0aa428180de 0x644043817285f3 0x5c075828102de 0x1a4c60a82f90096) (w 0x21e031806500de 0x21c0828c7b0445 0x17da031c06300de 0x30544f8838103ae))) (q (q (w 0x107464c8d3680df 0x36402683d30322 0xe8456b8047075e 0x2400680eb04f2) (w 0xf400d8053002e 0x2c84117806f0412 0x160c008853f0096 0x18c603820d0162)) (q (w 0x19ac61686e4808f 0x171a043c75b0ed2 0xf220ebc447055e 0xebc23780d9009a) (w 0x3402383a11472 0x82403781d7010e 0x14c0258b21045e 0x83405885830022)))) (q (q (q (w 0x18c01e801b180e 0x2ce46468570808f 0x9e402683c716c6 0x5c59e846f08f2) (w 0xf405885830022 0x18c10680130742 0x12c00780eb180e 0x1be023822d0036)) (q (w 0x11bc23c804d00cd 0x21e56b8a0680cf 0x5cc2b880671472 0x8b4034806f00cf) (w 0x3ac4b1803d002e 0xe842a0801b001e 0x4402580470026 0x301c10680b10b06))) (q (q (w 0x5b4033406980c6 0x3ac4b1803d002e 0xe842a0801b001e 0x160c008804b0026) (w 0x18c603820d0162 0x11c034856900d6 0x2d8c20b84c480cf 0x134027841d00d7)) (q (w 0x6c01e846f08f2 0x12c00983a10a82 0x83405885830022 0x15a41ea8063180e) (w 0x11c003806700d2 0x28e456b8a70809f 0x4c1d08541009e 0x160c008804b008e))))) (q (q (q (q (w 0x18c603820d0162 0x2c42c1801104d2 0x4e6038063041a 0x1172023c1f51429) (w 0x20fa027c03d12fa 0x18e052828f1522 0x269a033c5071379 0x11ec2e38a3905ce)) (q (w 0x1a6023804b08ea 0x5ba037c3d31185 0x5d433140d9817a 0xf40c88b6302db) (w 0x5c131824504ea 0x2a445c6422380ca 0x88a116c78f0c9a 0x88e131801b01d6))) (q (q (w 0x8be03285d30079 0x984047819102d9 0x5c075822f04ba 0x5b611f824500ca) (w 0x592117c06d02a9 0x46c0b94281851a 0x23c117828102e2 0x8fc0b6801b04ba)) (q (w 0xbc417a822d048a 0x194009804b002e 0x46e0338069182a 0x64412e8275009d) (w 0x5d40aa8073045e 0x5ba027c06502e6 0x214040819102aa 0x4c00b804f00e7)))) (q (q (q (w 0x3ac077806700ca 0x1a449a8731182a 0x414025847b0b8e 0x87412e404f8236) (w 0xb0c2b840818466 0x3bc082804f02ab 0x171a027c0670236 0x892033c2eb08f6)) (q (w 0xbd435d806504c6 0x1704177897b0b92 0x13c0338069122e 0x4c2b88065127e) (w 0x14146b88c848237 0x24c0c28c790f1e 0x11bc5a5861701a2 0xa2c032893f0876))) (q (q (w 0x248c1b7409385ca 0x194131820b102e 0xf4031846082db 0x24c49a873102da) (w 0x4c2b886630236 0x19449f804f00d2 0xf442dd8be08127 0x2341b5849911e2)) (q (w 0x14c02585f7063e 0x13c00d81dd00ce 0x4a405d818e811b 0x16fc172846f024e) (w 0x3b4049808d0b82 0x19c60a80650096 0x8d809e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,129204697268392),(9,1135040712532574388),(10,1026919682631073939),(11,1990877),(12,1135043461780512846),(13,1425561),(14,79792683118722187589197838),(17,30225580753343275612758030),(18,58639654561377445085495434),(19,2109625644654627942976574546575431),(23,4624924243205057563734479222243463),(25,63475910985420550999302194),(30,1425454),(31,1139540462124204226),(34,65289410679054060817121415),(35,12282306710),(36,1121528813870317752),(37,133605831123124),(38,596752388456989396940082192529),(39,9298253512116161380518),(41,133606166773940),(43,58639802157850232190361751),(44,8855491076864669868111),(47,9187523509178924023992),(49,9297996718417587200015),(50,1581239),(51,1094498966547259543),(52,9298253512116161380521),(53,6715299469143843618863),(55,2631803753350576706432392227539197707133485192),(57,4462605537999886971972430989508749),(59,139104396075234),(60,1094503917570859178),(63,8412544060560386654376),(64,8633913992245639692430),(65,819738701105192974),(67,75264192587193745604534441),(70,76171292771257243498086556),(75,133603213631627),(83,1582191371073917348503010435743750),(87,11678122127),(88,129758144512204),(91,1121499123901980838),(92,1094476974502641678),(94,8117405149934226931858),(97,20771540470983943131799324541116284994),(101,282270278373146871828672757766),(102,76473745663681218024734920),(103,6862873374452841963534),(104,1135012671696666674),(105,131951059796042),(107,1135012671697059856),(108,8117405149934361149586),(109,116010826260627),(110,601705353591689693975082680345),(111,8486340043502306934831),(112,1035946674974253203),(115,102816283852946),(116,15052993570294320398402),(125,14462490561363849658374),(126,100617461899411),(128,1121528812863299737),(136,3948013104425213583391),(137,12483035183),(138,43432789852177),(139,9298276037809067458657),(140,100611824025647),(142,138551351279694),(153,2028481148541439861995954996764701),(155,1094443435035156509),(158,117570471193471488694116358),(161,9150665990447714500687),(162,1134960437914877978),(163,1683603422718953213516427619811334),(164,11053877410920335088465727098174566953360583507991),(166,1121530459982667868),(168,102262970630209),(169,1121529362283692178),(170,1094476974502641686),(173,9298239940838367658044),(174,6862621191015651074073),(176,460559638259927847398076268600),(177,310374076195031313857934192924113647165466),(178,138551351525406),(180,12483428448),(181,7158178969948368552070),(188,136352328237134),(192,85214231707662),(197,6789226010846232305690),(205,873790146729820294),(206,9298240006267967234221),(207,837769596450373663),(208,124804368777350),(215,14905419600110310195234),(216,873791246241448070),(217,102266796441696),(218,873797843311214726),(225,8412526041763293757582),(227,127008761045161),(228,1080966177365360752),(229,125356406562984),(231,106114482708561),(235,133605830910099),(237,105565599539278),(242,8855274924977035116623),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(248,891353100192596835057327996998),(252,12482887707),(257,50029859676182),(261,8633913981794842525727),(262,8892389114799929794740),(263,18943101413719356199588435142595698698),(265,1121529912375287977),(266,1085492866602918063),(267,8560262142083443318919),(268,74962256307231153843945528),(272,74055672586945935891988629),(273,4929222291516274171024891096440978),(278,9298023806544731537576),(279,102264984453263),(280,1135035761441341454),(281,8633913992245169733770),(284,16107839632),(285,1135033556780458077),(286,1117024661869609072),(288,76171182126824896995754040),(289,130304208887976),(292,837758051914293344),(294,138555109343262),(298,76169189383013444834549777),(319,1121528814205796521),(321,139095805010000),(322,131954281660560),(323,8634112159971199967296),(326,102265050619918),(328,1115127105272572548936901141727481802067623942),(331,1139547611097399374),(332,11611021358),(333,282280554095039643588122443794),(334,136126905264829674339568645238185835814927),(339,1099011913835520147),(340,138554572021790),(342,623977998429530973903861833745),(344,1080966172666748942),(345,1117024659184558172),(346,1089973376486105234),(350,112434676557185976996888658),(351,1121528813870252205),(352,136349643145306),(353,102265050619926),(372,1058470169796796589),(377,9150449853946866901047),(387,1058470169796796572),(389,8120705065),(391,508950193299922958),(395,72542412185411872010936399),(396,8855085742453987041377),(397,131957033328807),(404,123314123386405014953541657),(409,9150454355355659141272),(413,864753257372418112),(414,2332724720236450689190755142156294),(415,75264192533143952200892568),(416,8966153571996448391315),(426,7158178974896976445586),(430,6715299452102554238990),(434,1121515066753458342),(435,74962256289192566078259256),(437,136901480038553),(441,626470203840163892005428388011),(445,132502895935504),(446,2515266406971510306941989988876316),(451,9187577558973267247304),(454,101167352160403),(457,544999332492271641),(468,1468216364308684806),(469,9187573050975391776947),(473,126457260597382),(476,355810211904405535),(479,53332421509149),(480,7584096333),(481,7416487435122425118868),(482,107215337193647),(483,544755279586692096805764759696),(484,1135043455740936289),(485,53332421501005),(486,16913399838),(491,76473745650164369345388712),(493,9187374865650665439383),(494,8965820250090296008734),(496,648571678091763742),(497,136351656902721),(498,1089999768187617431),(499,13691871370),(500,15705137290),(505,864776896872423488),(506,1012654900665982928595003195398),(507,1393932703973444559008054141442573408223215622),(508,129206643695786),(509,14832722058),(512,16912195614),(513,136905573728407),(514,1089973376687399081),(515,1058470169796796585),(518,136355549880550),(521,132504103895056),(529,8855491066420651589710),(539,16912089118),(544,1522266157712302098),(545,122407908650555156986470466),(548,133055135768722),(549,1116998272918601785),(552,131951059796049),(554,100065759313985),(555,7084373966059203543104),(556,16107307089),(557,1121496924475957398),(558,138554573144094),(560,105565397712943),(561,623997044361407791257462669479),(562,8966176072400452690054),(563,136905574195369),(564,138550948364302),(566,58830449516621),(568,133603213615131),(571,59848248285541806252294279),(574,9187505471138766872729),(583,56524034332005950473420878),(585,1089973926577488042),(589,136905372786883),(590,810742502202146832),(595,139102985789520),(609,131951059804248),(610,100065759313934),(611,15905726568),(613,1116998270368276496),(614,8929278100439849910302),(615,1116998272919207993),(616,79172421222430),(618,12886417486),(624,194620672491619),(625,544997683292143681),(626,15705358563),(628,9335174029561080512725),(629,16242229475),(630,16242262243),(641,837755297899864095),(642,98967590600794),(647,837720113729355807),(648,58035301940160374493143065),(650,8634112156677160951822),(658,8966135548799832473751),(659,819718359335002163),(660,864791192133902366),(663,2434166482744992868098160277864488),(669,1026926829389455513),(673,129207784398987),(674,106114214764697),(675,1080992019110232232),(676,74962293209726508034818248),(679,37783212025555049519997010),(680,1135009369000501275),(682,16107405342),(683,486447589735653418),(684,37886933063521479356941617020387041416),(685,563013732679901244),(687,85768014512142),(696,133601133002782),(697,1135039057962860641),(698,136904701657289),(700,8560329672979988996110),(701,4612231016111888195664),(712,1135039063399415980),(713,1080994218401956012),(714,16980418674),(722,15906717905),(726,828762948695875598),(731,842259452384034894),(738,1139540460647653546),(742,544998782736703544),(746,1135039063197065312),(747,1139547611231821993),(748,6039977998),(749,112434676557185976996626482),(753,837755294678491163),(755,76473561164708135369719965),(758,1121529912375042229),(759,1080962878159519856),(761,10133692430),(762,1134986277444886544),(763,1135043461982617780),(765,1035934020321591310),(766,12953264273),(772,544997684231733304),(775,72544182901684172055339039),(776,1116976276981882958),(777,594269253753459172555980325003),(782,1080966172666748955),(785,819738701105192983),(786,517946396431958042),(788,121503618965583),(789,1121499123901980711),(790,5313144231170406998047),(795,14351864145614343323654),(796,873798944634888330),(797,14499438098204019736582),(798,297135835857880420980431011864),(799,247611886577276428050749472799),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,1139543212648169641),(805,3350793),(806,837768498281513018),(807,1026926829926441120),(808,1116992768381034553),(809,53332488609809),(811,14499591248083033849922),(812,247606446115881703097323814922),(813,102816082608267),(814,14647165200672710262850),(815,8892357567059663937711),(816,355825057190502431),(817,128655343976462),(818,1062978718232076302),(819,4362526761),(820,111612980969628),(821,80273610948638),(823,131947905630289),(824,14942313105852063088706),(825,136345616105497),(826,1040455772025577647),(828,127008761045127),(830,9335079442970366541992),(832,1067482319538315442),(836,34458075586179676921987090),(837,824258249557745814),(839,76473745596115677668245698),(840,133602945179801),(841,129207784399023),(843,9150422813660022513722),(848,132506655146185),(849,8486344547104015343750),(850,1116972981198831736),(851,9150422796067433340955),(855,8929264587446643253417),(856,1090000867430719627),(858,702640713217220636),(862,3948044634570407501871),(867,1116992773347344434),(872,9298276008121984360478),(883,8412670172896100368519),(893,9297978751853000908823),(901,133603213631661),(902,8412557569709464420508),(903,76169189527146776060723231),(907,127008761127081),(908,5313094688825659580447),(912,8121000024),(913,138550948364335),(914,9150422813657874776121),(920,1026919683100868776),(921,1134960438653182030),(938,563016481593065532),(939,1121528814205984976),(941,819735405792378934),(943,837749804301860922),(945,864771402066083904),(948,80273610948686),(950,80273610948698),(957,1053945129088696492),(961,5132063720829625326867595944067266),(967,1135006073687965820),(968,139103993299149),(972,10402127886),(976,109408387129442),(978,106115221397649),(982,96216999133274),(987,1040432131183337622),(992,819754099772031030),(1013,8855491059272215289915),(1033,123617277192009961460531234),(1035,76171182126824894981734459),(1076,1134992873239355453),(1087,9298275989428407902297),(1100,508960089509019718),(1101,6980165699),(1103,1117019159009239136),(1104,1117019161626460249),(1105,69518842983037269615321177),(1106,1117024659184681049),(1107,50031738740758),(1108,136351925075990),(1109,12550815771),(1111,1026940025743884441),(1112,544999334170386520),(1113,133603012305043),(1114,1080943081916342302),(1115,2028448957264014187371642338213922),(1116,824256599686439062),(1117,100617260703894),(1118,1094503914618134703),(1120,1026940026280878283),(1122,133605830647955),(1123,1058448728514674830),(1126,828762948495417479),(1127,1080949679992873053),(1128,50031738740750),(1129,53332220174353),(1130,544997683829006401),(1132,1135012665723953216),(1133,8965991420966902775942),(1134,544971292731129894),(1135,68723839295544),(1136,1135002223584968816),(1137,109962371203209),(1138,5608242594003670196255),(1139,30238650343438),(1143,1044962122311065775),(1144,136904768422041),(1146,85218325913682),(1147,80273610948704),(1148,16980345005),(1150,16980418780),(1151,136905573728409),(1152,9187573024583421583511),(1153,1116998272918749241),(1154,1044962120432017583),(1155,14315123807345938333762),(1158,2072805),(1160,58639802166859630468505734),(1164,12550815883),(1166,1139547611231699122),(1168,1040432130981970062),(1169,1134992872366907451),(1171,8929061886975671803965),(1172,842269348726947979),(1176,116560246309013),(1177,85768349671451),(1178,16309330130),(1179,1116978479696125980),(1181,124806851911818),(1183,16912711773),(1187,1089950282312065105),(1189,102816753819802),(1190,1094477526070509718),(1193,1121523314097250473),(1194,544999333096259609),(1197,116004651491354),(1199,544999333096251417),(1202,8120705079),(1205,96218408665131),(1206,16980344949),(1207,623994323982733347670090113121),(1208,1139544862318485724),(1210,1116999922856960055),(1211,1117027414004408500),(1213,1026919682631073959),(1214,102257735753750),(1215,517946946456313882),(1216,3984978655114472939567),(1218,16980344941),(1220,463901551636135983),(1221,1035929081647349934),(1222,131951059804241),(1224,563012083009683516),(1225,100617059377302),(1226,68727060914256),(1231,106115020095641),(1232,133605830836371),(1237,68725987016734),(1242,136905573867689),(1243,136905573990569),(1244,14026547292),(1245,73450914385104509913620614),(1246,1094498968359362743),(1247,85217453006865),(1248,563016481593032760),(1249,563003285842837578),(1250,1139544854264422503),(1252,66526963687497),(1253,68723839270941),(1254,27203930336646697224339496),(1256,508960089509019662),(1258,106115221397657),(1259,414381198463688735),(1260,8120705049),(1262,481939042305957930),(1264,134702725243050),(1265,43432789884945),(1267,4464621029226963206169),(1268,563003285842771994),(1269,96218677321870),(1270,43433863667738),(1271,262466865186225991416331452422),(1272,1099011914909311159),(1273,508966138433773641),(1274,68725987041368),(1275,508966138500882511),(1277,1139547611231781084),(1278,66526963793945),(1279,837755296490446875),(1282,563016481593196636),(1283,1121523865061089449),(1284,62129655521359),(1286,102815746990219),(1292,1121530463808970968),(1293,1040455771153162409),(1295,8412557569709195894923),(1296,8965991420966634496134),(1298,68725987041360),(1299,14563418204),(1303,1080992019110232231),(1305,1121529911972389045),(1308,9298276039463033012434),(1309,563012082338586703),(1311,544997684231807055),(1314,360331405865246737),(1315,436892599530545169),(1316,114907354505307),(1318,409857804741091353),(1319,30238650351641),(1320,1121529911972421813),(1324,4362526745),(1330,508950193568358414),(1338,127008761110697),(1340,132502761226256),(1341,594245071879327059109264850984),(1343,50029859676174),(1345,53332421484570),(1348,563012083009781840),(1350,136905372663977),(1351,9187451394952519974969),(1352,8389140539),(1353,9150404801464227528795),(1354,12550619187),(1357,1139547609419415733),(1359,901257829432717505183217172523),(1364,1139531660124684344),(1365,102815948316811),(1366,252231819058208793),(1367,129205166907531),(1369,1103484724587069579),(1370,131947905556510),(1372,563013732679901276),(1373,9335079443521531822237),(1374,1121523862846480534),(1375,16980541613),(1376,62128917282895),(1381,1012658830855501810954313785354),(1382,1094477526137757862),(1384,8929061901822569136274),(1385,9335174016363987919017),(1386,1515585),(1387,1121521666105114818),(1389,139104396075228),(1390,139103993299117),(1391,37480131907821365445066780),(1392,76473302905787504613982402),(1394,62128917250127),(1395,119309361143986),(1397,1121523865061171353),(1398,74960485185552973719994464),(1399,1139547610493149365),(1400,139104932823221),(1402,1089973926376145066),(1403,842273746773524627),(1404,128654538793098),(1405,102816082509963),(1406,118760544583763),(1407,102816619602074),(1408,10402127894),(1409,842270990544396313),(1412,563016480385097753),(1416,563016478237351961),(1417,123615100291544634567647238),(1418,3394610781664171221023),(1419,122407096840658888262115334),(1420,35738087759897),(1422,129205167055002),(1425,5608242587406331928607),(1432,977381181140508729),(1433,11207565326),(1435,1103514961828012178),(1437,873796744135131270),(1438,8966135548799832473746),(1440,1040432681274695830),(1444,65289336892081614470955143),(1448,517946396499173414),(1449,1035927976296177703),(1450,1121528813870399654),(1455,1139547611231772898),(1457,9664061455),(1458,43433863667734),(1459,56628540203022),(1460,4464621031976145264719),(1462,10470252679),(1463,8855256872087497941006),(1466,129207784399018),(1467,105557411618831),(1468,1089967324742025232),(1469,1089970077414260850),(1470,1026926829993582734),(1471,68915929924028158407205010),(1472,9298276039463032750258),(1473,98967590600734),(1474,4169446099150908809230),(1475,508960090314367005),(1477,100617260679321),(1478,864790096045736000),(1479,864749957629435968),(1481,1094503917638443174),(1482,134156727574675),(1484,1139539913509036205),(1485,102816082665626),(1486,102816753819818),(1487,842274297670418607),(1488,9150287705671201398812),(1489,1116976276981891161),(1490,837755298839748666),(1491,481935193277063238),(1492,481935193277063182),(1493,100617260753031),(1495,68915671633582329186009230),(1496,1139544862251368620),(1502,83569326612506),(1503,9187577558973266985127),(1505,134702725243019),(1506,66528037666919),(1508,1135035756072149085),(1510,119309361143974),(1511,481935743771074586),(1512,8855256894083166756911),(1516,8929174493463661822102),(1517,9298212923638247186507),(1521,7969822195093433688199),(1523,76472675432724834878128272),(1524,132504104632350),(1525,1053895095537590298),(1528,3948040130970779901969),(1529,76473598022154291630325941),(1530,4362559517),(1532,73146875099735434166681735),(1534,517972787999858726),(1535,1134986279256858705),(1536,14027415690),(1538,55616380669045303061651592),(1541,75264635363083714307678375),(1543,9150666051479267508390),(1545,73449401720558669792493702),(1546,133605830877331),(1548,1121530463808970936),(1549,79172421288017),(1554,1116991675178483832),(1557,73148646198845033249505318),(1558,355814610286403609),(1559,101167352135833),(1561,139104395952301),(1564,8966153550553824026798),(1567,124806650757288),(1568,8412557571359201657000),(1571,544999334170386488),(1572,1012654900665982928595003260938),(1573,62128917282833),(1575,133603213631658),(1578,1053969871388590215),(1579,1053892896446726170),(1581,102816686727315),(1583,139102986346675),(1585,1040432681274720431),(1586,69823878640316744065187990),(1587,127008760971415),(1588,133606165790750),(1590,72844606746842780149285016),(1591,1121528813869793431),(1593,1121521114201645228),(1595,810742502202212376),(1596,1053941280395296874),(1597,824254950418882710),(1598,409871000759689233),(1601,4243233078744281899050),(1602,98967590600782),(1604,98967590600800),(1605,85765866643483),(1608,73446855664506345747865631),(1609,1080969476101734544),(1611,3948017612972643278879),(1616,8633895931661399801870),(1618,1035926881885814886),(1619,1085469776522199056),(1626,35738154885145),(1627,128108541304966),(1628,873792346222944394),(1630,52779712503823),(1631,16711983320),(1632,25840603807761),(1633,864776898751496248),(1636,138555110088899),(1640,133603750527158),(1641,123315045737123898500644930),(1642,6863017558368784269427),(1648,106115020071065),(1649,1121529912375124149),(1650,136351656296513),(1651,117570471175457090184601610),(1652,9003105606937009897652),(1653,562982392370028573),(1655,139104933011676),(1656,1067415241073893455),(1659,1139543212648317132),(1661,623992508675596551167242788890),(1663,8965991420967171367046),(1664,432395595966439455),(1668,15772237997),(1673,837748699487789078),(1674,62129387085903),(1675,128649035137054),(1677,409871000759820319),(1678,414381199000559647),(1680,1135043453593067613),(1683,102816082534539),(1686,355814609212612625),(1687,1058458625931321514),(1690,14955417426364607916704153666395979791),(1693,12550774938),(1694,105561505611835),(1697,68725987016721),(1698,136352328237086),(1699,1139547609419391129),(1702,68915671624570731414888598),(1703,76473450448206100000424093),(1704,12415672380),(1708,9335119933581074186256),(1712,409860005374976025),(1713,139104059400272),(1715,9150404794861318774800),(1716,7158165463545855164550),(1719,138544975315022),(1722,1135012665723846720),(1724,950328247362216010),(1726,1135039060378878064),(1727,1116971876787609616),(1733,134702188167317),(1736,66524816048183),(1737,12885540920),(1738,131951059804252),(1739,1080932637562642512),(1741,12885688376),(1743,1116992767508578334),(1745,1135043457754038337),(1746,648571678829961246),(1747,102815745957902),(1748,134702725242907),(1750,563003285842812945),(1753,1134986277444771870),(1754,132503231930458),(1755,20771215915288153484462613428554760226),(1756,136351656394817),(1757,1103507265045233832),(1758,12483518599),(1763,139101979648157),(1764,8117382631936224346265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1966436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34411682611b29 0x15ec42540938516 0x2142076c4b7108e 0x2f24076883f04aa) (w 0x35c04981651a42 0x8b41308263131a 0x1f82049c28b01a2 0x3463a5884911a2)) (q (w 0x170417288ff0125 0x1a4032801300a6 0x1202049c04f0036 0x126447885bb196e) (w 0x24c2fb831f06d6 0x14c025801b03ba 0x1d7a033c04f00ce 0x2a43b6866b11a2))) (q (q (w 0x11bc49a4093811e 0x9840c840ed997e 0x46e032807302ea 0x46c0f48dbd02e5) (w 0x3b44bd807380e6 0x1a40328053002e 0x19c075808d009e 0x1ca076cc150096)) (q (w 0x2c44612407380ca 0x1e3c63b864d171a 0x19c07580ed00e6 0x14c0258017011a) (w 0x13c0348065182a 0x13fc385897a80cf 0x1a4027806713e2 0x200c25b833a809f)))) (q (q (q (w 0x366c1b887fd0fe2 0x12042dd861705ea 0x11bc1e9406795ae 0xe840338a39081a) (w 0x91c1a482390816 0x86c1308263048a 0x1a60df801704be 0x91c130823900dd)) (q (w 0x98c039c1bf048a 0x210c31e408d802e 0x11a415684bf1012 0x512076c453012a) (w 0x59426d80ed03f2 0x9244c680d709b2 0x434022812b0442 0x2459e846f0876))) (q (q (w 0x13c67485f70bf2 0x15ca076c3b50096 0x3b407581b302e6 0x5c517824504c2) (w 0x234306825f1b7a 0x17dc0048b3d08de 0x1c1f4806919d2 0x3401b802d0072)) (q (w 0x79c0f5804b0026 0xb60db8053009e 0x142c1db84f10c79 0x114c11d889b0a1a) (w 0xde28f84d909b6 0x1d0c417862d10b1 0xb201bc0370073 0x13c02981e704c6))))) (q (q (q (q (w 0x9d401b402d836e 0x2a2415840378bf2 0x147c12f80d102ca 0x6c040808f08d2) (w 0x1bfa034c013005a 0x1a40e487071512 0x1a628f804f0026 0x1f5c3f882d711bd)) (q (w 0x11a40bf84b70f76 0x3b6040803c811b 0xda08dc08f16c6 0x46c13983eb011a) (w 0xe8401c84d90802 0x14c034853d04ea 0x334401681bf0026 0x12c0278ce90bee))) (q (q (w 0xe625b8082806f 0x46c26c84690802 0x1f32034c1b304ea 0x2a2442887e91ac2) (w 0x72426c84011792 0xdc08681b300d2 0x147c027802d0026 0x2b40078b3c806f)) (q (w 0x8e41e9821708f2 0x8ba034c1210306 0x1c41f4408d918a 0x8e405580928243) (w 0xe5404483410816 0x11e40394089802e 0x5bc08f80e3167a 0x5c04483a100d2)))) (q (q (q (w 0x126466881bf00a6 0x204090808d048e 0x1834009802d0036 0x12c0278ce90bee) (w 0x17dc17a832b0482 0x4c025804f19d2 0x23c03180ec80d3 0x15541058817051a)) (q (w 0x46c1184063927e 0xb4009806304ea 0x1ce12f801a80c7 0x33ec4168d610de5) (w 0x23c5be803d014a 0x15c405c820b1916 0x4c49f806300e6 0x1312031c04f037e))) (q (q (w 0x4c08d827303ca 0xb4027807304e2 0x6cc01c84688113 0x4c08d80890802) (w 0xb4027807304e2 0x2400780ac8073 0x6440b780eb00e7 0x5cc06a85c68113)) (q (w 0x2140558093088e 0xda049c08d002e 0x1a412488f1131a 0x17dc122826302e2) (w 0x24c044804f19d2 0x4c0168081011a 0x5c02580630072 0x3ac06a89a080d3)))))) (q (q (q (q (q (w 0x5bc46280bc8103 0xe403180170322 0x12c034801b0102 0xdc21281448113) (w 0x11bc19f81b30392 0x4bc4628b3d0876 0x1a400d8039036e 0x12c67485f704ea)) (q (w 0x2140b98089009e 0x1a400d80810112 0xde025801700c6 0x86c12e40399a76) (w 0x18e0478b63007a 0x2142034c40109b1 0x73c228408597b6 0x293c3e3408984e2))) (q (q (w 0x29414c408d8e02 0x1bca049c17d00c6 0x2f63dc80b9949e 0x100462b40938126) (w 0x4bc04980e38e82 0xb402780130072 0x19c2064039806e 0x3420588af00de)) (q (w 0xa401a83490472 0x98413180ad0062 0xfa412e825f048a 0x6c123865b0436) (w 0x6fc01680370072 0x4c029804b002e 0x4a40b3808a8053 0x6ec0fe806f17c6)))) (q (q (q (w 0x25bc612402d800e 0xde6528c890bde 0x7fc00383e90059 0xe60af8c12805b) (w 0x4a4016812b1262 0x11e401b81fd03fe 0x3324206846f08f6 0x12c00b8b811472)) (q (w 0x4c2c8801b00a6 0x324a016c2390052 0xde24c88f115d6 0x1e3c64483190bdd) (w 0xb401b820118f2 0x155a016c0290026 0x210441788590baa 0x211c1d383f6806f))) (q (q (w 0xedc3b588091086 0x350c5128419018a 0x19e04a89e3022a 0x1a403385f509b1) (w 0x21452386dc80cf 0x9a424e406f8ea6 0x1be0378067084e 0x1be03782691909)) (q (w 0xb403782691911 0x6c014801300a6 0x22e1338c88805b 0x171a049c2670035) (w 0x270c21d89350e62 0x1e3c2828c8507b2 0xb4045809318f2 0xb601480130036))))) (q (q (q (q (w 0x10ec04789350385 0x2d944e1817f007a 0x321463b80f507b2 0x31e43c785051706) (w 0x55c0a340938f82 0x38c051809d1a2e 0x1cbc39f84010ae2 0xae4065409d8e76)) (q (w 0x3d40bd82e305c2 0x26404f88050de6 0x16a45b3809d014a 0x30b437e409d839a) (w 0x27604e8749106a 0xf641ae827b0f8d 0x1cd43dd87c5014a 0x99c01e809d0f72))) (q (q (w 0xa40168093066e 0x24e0298013009e 0x1eec3e68dad0d7d 0x34b438340a38f72) (w 0x17d46b780a300ce 0x1bc4c684d900d2 0x24c051809d007a 0xa4027801300a6)) (q (w 0xf2033c02d066e 0x4545b286cd0116 0x20bc3de86f701ea 0x13c01680670e86) (w 0x12dc55c402d8052 0x1e3c28285ef00cf 0x2b04211406f98f2 0x27344f988468117)))) (q (q (q (w 0x156c3eb835b06b2 0x12dc25e84bf0ada 0x200a045c08b1792 0x18fc26c85f504ee) (w 0x1f340428425148a 0x20a43c688770fd2 0x7b4045883f0ea6 0x5041ec89e8810b)) (q (w 0x20e444288911096 0x1bc04287e30e9a 0xf413287f280df 0x155c2ad821106ae) (w 0x21643ec85d510b6 0x21044178c8910c2 0x18fc3f9406f80de 0x32243de87d904f2))) (q (q (w 0x214c406876f105e 0x2d8c28a40858e86 0x22e134827b007a 0x32141ec8d791679) (w 0x22c63c80150f1e 0x22c2828ce909fe 0x33a42e4806f010a 0x4c0278029005a)) (q (w 0x10ec088401380a6 0x2e0c642864d167a 0xa663c80150a0a 0x1f9a016c9851301) (w 0xb437587b112be 0xb6134801b007a 0x1bcc027c2690035 0xb43dc883d12be))))))) (q (q (q (q (q (q (w 0x257c02786fe805b 0xb601687c51112 0x213c4af804f0de9 0xb600b802d0f76) (w 0xf45a982110771 0x20bc42c87d904d2 0x1654014802d0e86 0x4c67485dd0b52)) (q (w 0x4c00b8c3300a6 0x305402582228053 0x19419a807e805b 0x2045f38662809f) (w 0x41401e819116c6 0x5c023826904f6 0xb403280130096 0x1cc45c5804e80df))) (q (q (w 0x1654037804f92f6 0xa401685a90026 0x3344da873080df 0xb4037891d0bba) (w 0x165402580170052 0x5c4b685a90026 0x5c31840298026 0x31ea037c013005b)) (q (w 0x1cda042c01b020a 0x1cfc3a0874b1302 0x2f9c0aa408b92fa 0x22c01e82670322) (w 0x18cc2b5804701de 0x6dc0328013002e 0x22e02580850102 0x1d0c3a58ab51751)))) (q (q (q (w 0x1f8a049c73f0e82 0x23e4027409d970a 0x165400b808b19de 0x1492027c5a90026) (w 0x228c302408b88f6 0x358438240a38c0e 0x28c3e58751109e 0x28e1b381b30392)) (q (w 0x177402985c9099e 0x13c014801319d2 0x217c44f8aec815b 0x30459e40c590b6) (w 0xf2c31e40cb8d12 0xef4066c825109e 0x1d42071c4f30c02 0xbcc3d840ed8a52))) (q (q (w 0x345422980e28237 0x223a071cac115ca 0x47e3e387fd05fe 0x1ff2071c44b01c6) (w 0x21ac3c0881d0c7e 0xd9c3a688390f8e 0x1f0c31f87f88243 0x13cc62388150ef2)) (q (w 0x345427983bd019a 0x2b04572845306ce 0x1d246238750819b 0x20d4623883c828b) (w 0x4840a280cd028f 0x2b408680c501c6 0x33a42ee80530b92 0x2b60148013009e))))) (q (q (q (q (w 0xf2c468829d114d 0x211c40a87790f86 0x215c623885e819b 0x121427980cc81c7) (w 0x181c3028c470912 0xe9425a80ca8243 0x2e9c5e7843b089e 0x21cc42781410222)) (q (w 0x38c21281211102 0x32e2d48145028e 0x187404685fd0c1d 0x32c42d874d1096) (w 0x1c02046c21906ce 0x1fac4af88cf13aa 0x1f8c41c87c7111e 0x109425340cb90b6))) (q (q (w 0x362c1e180e081c7 0x171c59e848113aa 0xc0c21d84830dee 0x1ef43ec81111162) (w 0x1d0c420885710b2 0x32c045801701c6 0x17242ee808d05ea 0x384071885e81c3)) (q (w 0x23417a80cb002e 0x17242ee8053015a 0x4c014804f19d2 0x38625c81328197) (w 0x1bcc071c9d50e36 0x1ee43ea883d12be 0x20b44188767105e 0xbd4065873f100a)))) (q (q (q (w 0x17242ee80ad011a 0x14c014804f19d2 0x38c22540298026 0x22c4308814705ea) (w 0x20d43ea8839107a 0x20b44188767105e 0x42027c73f100a 0x23600d8b9904ca)) (q (w 0x136a056c62302f5 0x322c05683bf126e 0x13c0468571062e 0x4c0148ce90b92) (w 0x624093408d80a6 0x136c36084830d2e 0x1f8c5d284250ca6 0x12c110808d0fae))) (q (q (w 0x33a42e4804f0116 0x129c0e4408b80a6 0x2364ea87a5131a 0x22e00980170116) (w 0x6c1938b990021 0x172404582f50146 0x14c009802919d2 0x1d3407681448117)) (q (w 0x272443180cc8147 0xdc440040ad988e 0x2b9426c8453015a 0x28c027842506ce) (w 0x1214541829c815b 0x234445386070912 0x212c40e888f0c3a 0x1f8c3e3886b0f02)))))) (q (q (q (q (q (w 0x2b6051804f015a 0x1f0a065ca3f0ff1 0x47c06582ff147e 0x21cc31f88008197) (w 0x32c3e58789104a 0x28c02780ad0236 0x14c0458ce90b92 0x278c13b86cc8117)) (q (w 0x1bdc00d8b990022 0x50462380c50606 0x1ef43ec885b10be 0x22c3a1884110ae) (w 0x14c0148013009e 0x33da027cce90b92 0x3bc4c9408b841a 0x3404453803d0147))) (q (q (w 0x2b63a188410fb2 0xf40528bc51071 0x234445380ef1326 0x20b45b4884a8197) (w 0x1c9434b8608819b 0x33406587e30f9e 0x228457240cb80ca 0x279a066c83510fa)) (q (w 0x1ce437080e3861a 0x2b406680cb0e9a 0x28c45440cb80ca 0x1f9c4278d1b007a) (w 0x2140658751107a 0x2c42b585870022 0x5c02787910116 0x1654014808b00a6)))) (q (q (q (w 0xa45af80130b52 0x5c67740298026 0x1bb2051c013009f 0x27aa058c7b3155a) (w 0x1b61a7814f00da 0xec09280ab031d 0x89c0d881d30086 0x75c025822100da)) (q (w 0x11e423d83830052 0x1b600d806f0b76 0x1cfc3a085570e95 0x82401d808f02fa) (w 0x15ac0e98043025e 0x18cc510834b0692 0xe0c009801700da 0x6c203847908f6))) (q (q (w 0x1b603785bb0052 0x75c036854501cd 0x1b603785bb0052 0x32e01481d701cd) (w 0x200437689e70ff9 0x3361b887f30ff2 0x1341e34111899e 0x1360db858b0742)) (q (w 0x1d3408fc48d15c9 0x442090c7510dc2 0x279a026c633009a 0x1d44370874d0606) (w 0x4963a187490e6a 0x4ce3038c471141 0x9940fa81ff08ed 0x6c40268333030e))))) (q (q (q (q (w 0x1b404080cb1232 0x1654029804b002e 0xa40eb85a90026 0x11e423d83830146) (w 0x2532026c06f0b76 0x1bc2dd804d1172 0x164a026c02908f6 0x1c1d983950a86)) (q (w 0xcc1e28974800f 0x75c46d86a50eb6 0xa2c01489bd0146 0xce2df85c90b8e) (w 0x14c00d81030d46 0x11fc014804d137a 0x14c04580cc80db 0x133c00985a90b2a))) (q (q (w 0x1e0c066406f8146 0x133c03785a507a6 0x28c2d485950096 0x5c009863300a6) (w 0x9dc5b185fa80df 0x11fc077805300de 0x1b4085802b001a 0x80401481d7137a)) (q (w 0x442015c04d007a 0xc40158b7d04d2 0x4c2ca806d0216 0x1344de81d70b52) (w 0xae02980a30052 0xdfc1348b7f0221 0x75c2d480130b2a 0x28c01489bd0b8e)))) (q (q (q (w 0x134015848100a6 0x1b605887388063 0x1be37e89890dd1 0x372040c9550f95) (w 0x2045568749039a 0x1be36384cf00de 0x2dd42c286e71375 0xa42d485950096)) (q (w 0x5c009863306fe 0x2d8c57c8da68103 0x9e413b8007024a 0xf4319808100de) (w 0x6dc00980170062 0x16fc2e485c70516 0x14c0518029137a 0x1e026802b0902))) (q (q (w 0x3144c6859f0479 0x18cc2b5826904ce 0x14c4de85c9002e 0xdfc003801b16fe) (w 0x171c2df802b0902 0xa40eb80a3009a 0x1e2d480130b2a 0xae0a78b6d0d45)) (q (w 0xc623784730065 0x20f442f8ae5111d 0x63c09182f50c0e 0xec45780ab0b16) (w 0xc4006804303a6 0x11d424185a90b2a 0x18cc05185c908e6 0x16fc11080170026)))))))) (q (q (q (q (q (q (q (w 0xac1a682270096 0x75c003846f137a 0x24a019c02900a6 0x23c12c834d0f32) (w 0x74c01d88af0b16 0x349c018800d0086 0x16a42ca82650066 0x18cc003847308ea)) (q (w 0xa420380170026 0xe541348592801b 0x12c203800d093e 0x1c0db80a30052) (w 0x3600b80130c66 0x26ec01d808f04a1 0x6dc2c98b750412 0x1ba018c1f5007a))) (q (q (w 0xe541e7803104f2 0x6c01e849f071e 0xa2c2e48633001a 0x11cc2e385bf137a) (w 0x5c003846f08ea 0xa400980530096 0x72c1a440078146 0x3447c8730801b)) (q (w 0x4c2ca8029000e 0x5d2003c0170b52 0x2d22009c0eb0322 0x120c017848102be) (w 0x4c08180d30986 0x11941ea83e70736 0x91468483311556 0x98c12f802b04c2)))) (q (q (q (w 0x16f461f84f9070a 0x1c2728017055e 0x9c403540298556 0xe542a481110112) (w 0xf5403a8c0107ce 0xf41a682471a12 0x13e427280290036 0xd3400382ab187e)) (q (w 0x133c1b8806c8053 0x6c36383c904e2 0x18a017c2ab0516 0x24fc0be8a2103c2) (w 0xe144c684d90802 0x210402c882e8063 0x98c13080310067 0x30fc01484e7005e))) (q (q (w 0x5c00385b90c62 0x17d2014c34d025e 0xbe26c840113c6 0x12b42008a450be9) (w 0xbc6b7403187b2 0x30fc1308033131a 0xe1c24c8012805f 0x1d41f383950736)) (q (w 0xbc2738d090056 0x97c1318261048a 0x18c415582af187e 0x4bc00b80070b72) (w 0x4a015c029069a 0x151c1ff866904ea 0x2b5c24884951a5e 0x4e19786170c2a))))) (q (q (q (q (w 0x15423a84730075 0xe541388387015e 0xd3403a83e70342 0x4c1398d090036) (w 0x13e41c284e703ce 0xa415582af187e 0x1c2dc802b0036 0x2f439f4013802e)) (q (w 0xbc4f6845c805f 0xbc6368c18805f 0x6c01e801309ca 0xd3409780290056) (w 0x16e431882ab187e 0x2e8a009c017000e 0x4a014c4db144a 0x4e00384f90396))) (q (q (w 0x1c00984f90019 0x4e1ee8736801b 0x1b02015cdb30e7d 0x1f82017c6d5192e) (w 0xbc4f18bf10282 0xf645ff8a44805f 0xbc5e484b70bea 0x1ee40fc80b8805f)) (q (w 0x1c12f8c3e8077 0x1bcc07a897c8087 0x1762025c73f0f72 0x1ec2026c623014a) (w 0x194029c8d1019e 0x15603280a5009a 0x1d0c034827107c1 0xec39f405580aa)))) (q (q (q (w 0x6c01e80550077 0x340038c3f0086 0x30fc00b88f900ca 0x5c47c4043800e) (w 0x1660038c3f00ab 0x342031c1db107d 0x35c04a82b1132a 0x222a034c063131a)) (q (w 0x1a442885510062 0x5940318033131a 0x1d0a018c26304c2 0x3644427402b8056) (w 0x1f5464887ee80d3 0x1b6417806b907e 0x10c00d80590061 0x1660038c3f001a))) (q (q (w 0x306a037c2b10e99 0x1d6037841713a2 0x1d406b80950799 0x342431983d500c6) (w 0x1641318261048e 0x1c61f80170036 0x59202cc043001a 0x159c1ea8075012a)) (q (w 0x72c123803101ae 0x18c61f84f904c6 0xac017808280eb 0x132015cb630226) (w 0x2d9c3a4402f91a2 0xbe06f802f0e6a 0x2d8c01784e70055 0x1c0318075007a)))))) (q (q (q (q (q (w 0xae0218059001a 0x237a017c0530099 0x1ce4370807585fa 0x20639a87530e6e) (w 0x20e3de88e70ded 0x1f543f780750de5 0x28ec3eb40758f72 0xac1308c3e8113)) (q (w 0x294017402b800e 0x294029402f80ea 0xbc41f885100eb 0x34015803d0102) (w 0xf2015c04300b2 0x14c37a402f985a 0xbe01e80a5005e 0xbc3dd88d10f61))) (q (q (w 0x2aa2029c03d014a 0x1b843a8808b891a 0x1f2a049c4cf0e86 0x22c3f3884f1ac2) (w 0x1ba44b287048117 0x24c267808b0dda 0x10c02c802b19de 0x24c0cf8017001a)) (q (w 0x5c02c802b19de 0x31a2015c043001a 0x1663a087370d7a 0x25401e82610db9) (w 0x1094470408b814a 0x2a44045841717fe 0x22c54888608117 0x98452380d68117)))) (q (q (q (w 0x22c23087f3007a 0x1b02045cd0907aa 0x109c051c7e304ea 0x1f5a055c4d91582) (w 0x2aa057c8511a7a 0x22c3ec87e9096e 0x139402a80af00da 0xf2036c05502ca)) (q (w 0x2a4423080318062 0x2245f880a28117 0x22c3eb87d50fc2 0x1c8c018408989ce) (w 0x2260b284e70112 0x139c04481130061 0x10c015805500da 0x360038c3f001a))) (q (q (w 0x84a015c0ff1809 0x99c00640318922 0xc44da8ae08087 0x351402ac5dd13f6) (w 0x5c3a18ab5086e 0x1c00684f9070a 0xe1400b805480db 0x156006800709f2)) (q (w 0x1fbc3618c7d0f9d 0x46c1b840898fe2 0x1d9c14887b88117 0x25404888051062) (w 0x28e68988d1003e 0x36e2055c965109d 0x22404583530146 0x1b5c6b38c468117))))) (q (q (q (q (w 0xdbc04586db0da6 0x139c2ae83490112 0x18c431985b90b92 0x340f6801700aa) (w 0x22e021806d000e 0x2c72051cd750fe5 0x23444f187d9025e 0x210441786cd012a)) (q (w 0x2c63cc8b1c815f 0x1b7404a88d10fd2 0x10c0578a25107e 0x2a4405887d6815f) (w 0x20b442886cb012a 0x1b404580a3015e 0x7f4566406d8086 0x184426d408b83a2))) (q (q (w 0x2a4463e883f00aa 0xbb410083aa815f 0x2c60e881b718e6 0x211c37a80e3109d) (w 0x1b4c07186b28173 0x138c26840bd8db6 0x2e405e80af0ea2 0x1ce2057c00709ce)) (q (w 0x229426d40bd8112 0x1f8a057c459015e 0x1f9c39287df02c2 0x5a405880bd015e) (w 0x116403680850116 0x10c00384e7001a 0x21fa036c00d04d2 0x1ef2014c4db0052)))) (q (q (q (w 0x1bea045c82f1646 0xa2057c623144a 0x262c05685b912e2 0x7f400d84e71872) (w 0x22c057817e8163 0x2d8c0588adb086e 0x1c006801704f6 0x2c6036803d0036)) (q (w 0x16042d388c10cc9 0x9ec30c8b6315ae 0x1c27c838503fa 0xf400680310a7e) (w 0x21a018c0b100da 0x21e29f827f0b02 0x2d8c077817f0da1 0x7f413d80471872))) (q (q (w 0x118432484e70036 0x1074043806d007a 0xe1427c800d0062 0x8042d34087800e) (w 0x20fc30889f48163 0x22c5b280bd905a 0x1e8424040c5849a 0x1bec4fa84831142)) (q (w 0x111406280ef0c46 0x150412683a10116 0x13741c2851f0a7e 0x6c01e84e709f2) (w 0x1604003864900da 0xc420e80b1010e 0xf2404540c5801a 0x7f413d805f049a))))))) (q (q (q (q (q (q (w 0x2c42c08087018a 0xe14018841d0c92 0xf4003800d09f2 0x365a018c06d0036) (w 0x239c383405f9412 0x289437a40878f9a 0x1d64011408b91ce 0x17c27a808b0f6a)) (q (w 0x10dc05180870106 0x10945b7870080bf 0x20c3a14087956a 0x131402f80870117) (w 0x21e65e874280bf 0x29402f845516ed 0x17e02f80870552 0x31637989d91079))) (q (q (w 0x139c02f80550221 0x1b400d803d000e 0xc34554405f8062 0x32e380888f114a) (w 0x16b41558d1b0e49 0x32c05c837105ea 0x118400b80c5014a 0x217c4ec86f68173)) (q (w 0x6c00384e70172 0xf402f84610062 0x1d4205cc05500da 0x1d243a686e101c6) (w 0x139c02a80b90e86 0x1184018801b000e 0x2e6036803d00be 0x32e4db8bbf1799)))) (q (q (q (w 0x16e422d890105d9 0x6dc0038c730196 0x2d9406240cb801a 0x2e41e680ef08c2) (w 0x32c036803d0036 0x1c273803100be 0x33602f800d1176 0x29403784250051)) (q (w 0x33415580ad018a 0x118405c83cd0196 0x6c01e803100be 0x3400384e700da) (w 0xc6023800c8053 0xc423f82010a35 0xa4272800d03b2 0x346c3d84031800e))) (q (q (w 0x17e3dc87350f76 0x164125803100a5 0xa400384e509ba 0x1bb2025c0310096) (w 0x1ce43d987f10a22 0x254c239861880b3 0xce434b406d8a72 0x136c1b6817b05be)) (q (w 0x18fa037c2fd01ea 0x1bac37c86e30dde 0x1be212806e815b 0x2b4037815d1081) (w 0x206049808080df 0x1bc4258d610fc5 0x47c3e3406f815a 0x1bc3e587bd0dd2))))) (q (q (q (q (w 0x1b401d808100b2 0x5c025803d03fa 0x1c01484e5001a 0x35fc35f404b8062) (w 0x2b7a02cc09504ce 0x114c244835708da 0x136417f8ae506da 0x2124425866f109e)) (q (w 0x1be46888410f76 0x1f643eb809d0fc1 0x164146815700de 0x122445b405982f2) (w 0xd4c1a884b50966 0x1d446cf84d915ca 0x1d0c55a874d0e6e 0x1cec39787450e82))) (q (q (w 0x1660bc81ed00b2 0x16439c82670111 0x12c00d81fd00da 0xa4272800d09ba) (w 0x63a025c031000e 0x11cc09581290072 0x99c28d8c5508fe 0x12c1c2820103fe)) (q (w 0xa4272800d03aa 0xdc41f94039800e 0x288401984cf0566 0x12c018820118aa) (w 0x3401484e503aa 0xce01c8007070a 0x5fc3d980f50dd9 0x15c43cc834a8073)))) (q (q (q (w 0x7f4021803280b3 0xcb402c4033801a 0x7540368baf011e 0x26dc2dc804b09f2) (w 0xa4272895308e6 0x28840038033001a 0x14e462a804b070a 0x139400681d50066)) (q (w 0x1062019c0070052 0x1ce2021cbd1084a 0x1b8c01140398072 0x1eea025c8e70df2) (w 0x1b82025c04b1942 0x12c02cc73514b2 0x2f440458039084a 0x22c014804306ee))) (q (q (w 0xc4019801b007a 0xcc00d8031098a 0x115405280588073 0x6c01e803916ee) (w 0x2d8a019c0310066 0xcc134803d04f6 0x16e43bd4039801a 0x9ec6d240438c62)) (q (w 0x5c3a180430802 0x1c0198269036e 0x20a025c00d0052 0x146c23980490792) (w 0x14d40fe81f504f6 0xe4025804300b3 0x6c01881b7002e 0x1c272803304d2)))))) (q (q (q (q (q (w 0x24a01cc00d0052 0x17c00b85d7005e 0x9a401e801b0072 0xbe018800d0066) (w 0xbc0b280a500b1 0xf400d80310072 0x1c272803304d2 0x1b22014c00d0052)) (q (w 0x1bcc07a8cc104f6 0xf4014873f0f72 0xc401982690036 0x9e40064029801a) (w 0x99400d402f8052 0xa2018c029001a 0xea019c00d04ca 0x19401885710a06))) (q (q (w 0x1a9c31140398052 0xbd45b2817d0266 0x6cc0928b63011a 0x61c2e481c90076) (w 0x5c01c83330c62 0x139c02a802f0062 0xa4032803d000e 0x16e434040338066)) (q (w 0x5c01986310c66 0x9940214033800e 0xa400681b7002e 0x482003c0070066) (w 0x33bc01d811300a6 0x1c132803d00ca 0xbc014800d002e 0xbc1e640078062)))) (q (q (q (w 0x9dc22c4033800e 0xa401784b709b2 0x99401e402f801a 0x20b4032804d0073) (w 0x3d45b280388077 0xbc3e68707107e 0xa403280310076 0x1e019800d000e)) (q (w 0x9dc017c1150d99 0x20bc3de86f701ea 0x1940188033000e 0x5ba003c00d0052) (w 0xf416580870302 0x1d0c0c3826b06ea 0x344b287f2801b 0x3d4526802f0e3e))) (q (q (w 0x3641787430dee 0x8243ec8229006d 0x23c12e88df04de 0x1d0a014c1c510c2) (w 0xa40bf4031805e 0x20bc3a182e10062 0x11c43ec40298fe6 0x1562018c8df02fa)) (q (w 0x5c51081750082 0x1c072801b0382 0x237c3ec40338306 0x3bc3f9880f0066) (w 0x1ef4006801b0052 0x21046618017000e 0x254018402990c2 0x1fcc48180290d9a))))) (q (q (q (q (w 0x217c4178743000e 0x22f43ec402990c2 0x24cc5e7813710b2 0xa4670893f0e3e) (w 0x5c3de800d0036 0x217c4178743000e 0x92006c84110c2 0x25c67f803d03ba)) (q (w 0xc43ec8087189e 0x1d0c4078cc311be 0x1c03287f30546 0x1a443f986f7061a) (w 0x1c430800d00ca 0x1794318400d90be 0x1c00b800d0053 0x5fc09f820e801b))) (q (q (w 0x3d46b0817b05be 0xc943de86f70063 0x11bc30b85ed05ea 0x1d0c15b85a90b86) (w 0x1c2f0882f101a 0x239201bc841001a 0xb143ec87bd11fe 0x178401b82a50546)) (q (w 0x1c3a18841001a 0xde3188896801b 0xe62f085e5112d 0x80c36e81870e59) (w 0xdd42a880f513c6 0x11bc24c8a510e0e 0x1d4c42887cd107e 0x1c0278ce30646)))) (q (q (q (w 0x16a418180308077 0x20a44288753056e 0x194c13586dc8063 0x1c1c00d8ce1127e) (w 0x18c43e6883f0062 0x1c00b803b006e 0x194c36e4031801a 0xde6708189127e)) (q (w 0xdc383887f0725 0xe43e6883f06ea 0x17242f082cd0bca 0xc600680070062) (w 0x45a01bc61b0791 0xb341ba818704fa 0xde2f0861b006e 0x33840c4826d0ae5))) (q (q (w 0x186c00680370036 0x1c16683750062 0xf2413e8142806f 0xee30d883d1a42) (w 0x3d41358b650079 0x12dc13e82b28087 0x1ba2021c0430dea 0xec02187bb1612)) (q (w 0x186c05e861b0792 0x26aa01dc61b049a 0xc401d8ce30906 0x344a021c007001a) (w 0x188c3eb893f030e 0xdd402189f509ae 0xc8c241846f14a2 0x34003803b19c6))))))))) (q (q (q (q (q (q (q (q (w 0x1f5a01dc0310c36 0x10e14582a519d6 0x13644f184130cdd 0x39c38e882d0bc6) (w 0x1c7402185c3088e 0x338449f800d0e82 0x39a021c61b000e 0x1a22025c2a5172a)) (q (w 0x1134064840f1062 0x5dc54184ab13d2 0x13641dd82c3051a 0x10c009804d93ea) (w 0x186c49f800d0b52 0xc40038ce10096 0x132009c0370076 0x16a4006861b127e))) (q (q (w 0xde22380e68063 0x19ba01dc04b000d 0x59426c870f0062 0x3400b8631127e) (w 0x1fba018c03b0026 0x35f40ad842510d2 0x17242f2893f09b2 0x34003826f0062)) (q (w 0x4b2018c01b0026 0x4aa01dc12308ea 0xb1c2e1846f08f6 0xee003803b059e) (w 0x1ad43618bf50d81 0x10e03184d9084e 0x13649f8013001a 0xc4003802d0096)))) (q (q (q (w 0x49c24b80508097 0x27840738cb90012 0xb3c16481b91786 0x1794664893f0086) (w 0x1c01d804b0bc2 0x4c018818f001a 0x170c01b804c8077 0xec16682c5005a)) (q (w 0xa9a016c0070062 0x1cda018c007088e 0x1bb201bc7531522 0x2e844e58a93091a) (w 0xb0426784d710fe 0x24fc0168013001a 0xee00380170052 0x170c2378d510c2d))) (q (q (w 0x10e01d80070bc2 0x3402182c50299 0x13c49f80070bc2 0xd8c3f440438076) (w 0x39a025c9230e26 0x13c021804b054a 0x1c01d85e10062 0x1bb452687148077)) (q (w 0x15c401d87b30fe2 0xb6a016c013005a 0x1fc437a862305fa 0x23fc034403b8f76) (w 0x21443eb803b06ae 0x1ec201dc7bb0fe2 0x2374021c7cd1922 0x28c25b8b148097))))) (q (q (q (q (w 0x1f9a026c8030f9e 0x13402588971922 0x154452787068097 0x185c24189f50f9a) (w 0x3401d804b11fe 0xa2c00b80290026 0x1c16282a50592 0x259454887e68077)) (q (w 0x27d424186170097 0xa9402682c9058a 0x4c00b80070052 0x18fc3f4404f801a) (w 0x64c027882910ee 0xa4152804d0076 0x4c0068017000e 0xa4152804d0086))) (q (q (w 0x340098017000e 0x10e03487ba8077 0x10c47f8cb50de9 0x1fc442887d706ae) (w 0xa4009803b0f76 0xb1415282c9002e 0x1ac416403b800e 0x5c0148013001a)) (q (w 0x59401d8007054a 0x1c0148013054a 0x256c528403b802e 0x6c1148c56809b) (w 0xd24097804d049a 0x1ce420080370696 0x58c31140378e82 0x1360be840f13d2)))) (q (q (q (w 0x1ee441e8a830291 0xeec0bd882d1062 0x2142027c4d709b2 0x13c207804d095a) (w 0x1360be817b09b2 0x188c25b89d90e0d 0x3bc4f185f50066 0x6d40268d2102f6)) (q (w 0x4bc0a589191992 0x4c01d80370696 0xb401485a90382 0xce0068017000e) (w 0x2362029c7331059 0x16a402680530066 0x3400980370382 0xa466481b5025e))) (q (q (w 0xd2c0a58919002e 0xce016803b000e 0x5f4255840f00a5 0x5ec31180af095e) (w 0x10ec2378617064a 0x4bc01985e114a2 0xa401d80370696 0x1c0068013002e)) (q (w 0xe401880d88067 0x3940c189071392 0x26c38385f519ce 0x11a46b0817b13c6) (w 0x1e3443b85510fd2 0x12cc25a87cd1052 0xcc01d8037096e 0xb401480530026)))))) (q (q (q (q (q (w 0xb60068017000e 0xbd42f088ff0de9 0xd5c46f8043196a 0x1eec3f888510fae) (w 0x1c00980170052 0x329c30e40318066 0x143c2558ac1084e 0x13642e1843b1a3a)) (q (w 0x1ec402587e88073 0x103c02740438f9e 0x10c0a088d113ae 0x10e26c85a90bc2) (w 0x6c01e80750a1d 0x10c2e180390876 0xec01b8031005a 0x3400980170052))) (q (q (w 0xbba009c033000e 0x1c151847b15aa 0x2c2437640298026 0xa43f888031002) (w 0x17b40328691001a 0xbbc166863108de 0x1c00982a308f6 0x2c040b94029802e)) (q (w 0x9341e482c300fa 0xbbc1aa80ef1276 0xb3c2f28cc91166 0x170c51985c7059a) (w 0x4c15186910052 0x1e00b8007001a 0x6bc006c30906e1 0x158c12185688027)))) (q (q (q (w 0x3f44668d68802f 0x8ac30940298622 0x136c2108cd2805b 0xc343a8403189ae) (w 0xbd461780338dc2 0x1f144b28888806f 0x1c41fd40398ff6 0x10e64589fe8077)) (q (w 0x12e37a82fd0fe1 0x13612280bf0509 0x18c2013c0270a11 0x31ec6a6404f859a) (w 0xfb41f8855280ab 0x7cc0f7850a80b3 0x18e47e867c80bf 0x303a004c00917f1))) (q (q (w 0x2d52034c519040a 0x15e2035c97b187e 0x1df2036c08f04b6 0x1be0ca819913ba) (w 0x1c0c03288e70f91 0x20ea03ac01b0e9e 0x1eac03a874f014a 0x1c0c4ec87fe80eb)) (q (w 0x1ffc52c870280fb 0x18ac127408180ea 0x20e1a982370fca 0x1d4045cad50ffd) (w 0x1ffc04187aa811b 0x1084074408380ea 0xca426b84db0966 0x20c1b740938796))))) (q (q (q (q (w 0xdc2041c0750ffe 0x24c3c28647060a 0x234041882110de 0x20ec03e8893109a) (w 0x1ffc38180810f92 0x1ffc381800d00ea 0x12ba006c85d00ea 0x1d609d817b0192)) (q (w 0x7cc1de86010a5d 0x3600d800c80fb 0x1ffa040c42f0505 0x95c1fc408386de) (w 0x20a046c5810eae 0xc94168408384da 0x27611489e0812f 0x167a051c3570685))) (q (q (w 0x9b444684d90c42 0x1ffc1a1826b128e 0x28e42e800d0146 0x1d3a041c0830019) (w 0xc2c14d80c702f6 0x21bc3e48aef1126 0x17ac0728096815b 0xbfc17e88930e06)) (q (w 0x25c2d180ac812f 0x1ffc134826316f6 0x2b6145800d04da 0x224c2f5853d0bcd) (w 0x21c46178703061a 0x25c3e482f51046 0x20ec4f18036815f 0x1f2405680af15de)))) (q (q (q (w 0xd4c4938371012e 0x9a43ff86d916f6 0xcdc136826f04c6 0xd0c15d828b001a) (w 0xde0518895068a 0x217204bc4251075 0xef467840818102 0x2174560883a815b)) (q (w 0x18cc05680e8815f 0x7c04d84b10c8a 0x2a0c46884d908a6 0x21342128ae5018e) (w 0x223441d817b068a 0x1f940518037112a 0x217443788210f0a 0x15ac3198894806f))) (q (q (w 0x2f3c2ab84b1096e 0x8a4443883b109a 0x21740068209006e 0x12c43188894806f) (w 0x109456089e1144a 0x99c130888d16f6 0x21344f186d904de 0xdc42e800d1076)) (q (w 0x12c433e82ee806f 0x2b0444a82f50f92 0x223454883710c7e 0x9bc1338b7904c2) (w 0x5ec07789e30db2 0x21bc41087851076 0x1f9442e800d10e2 0x2bac0454037806e))))))) (q (q (q (q (q (q (w 0x25400e408b8c32 0x138c2958b791076 0x3a4325808b1126 0xf042d0851f077a) (w 0x434006886f1042 0x136426d84530906 0x25441d401d90ba 0x3940b9807b016a)) (q (w 0x1b640ac8b7b0e52 0x2234137808304d2 0x3426c84b1003a 0x7642e8037025e) (w 0x223203dc94710b9 0x3403d826f012e 0xbba00ec01d10ba 0x224c16382cf0806))) (q (q (w 0xbd418687c902de 0xda41b88a590322 0x34b441d40838e06 0x1c0c3ff80650f92) (w 0x217403d84d88117 0x7d405b840480f7 0x564394808316f6 0x1f24449807b0962)) (q (w 0xdc452c82f5061a 0x34059808b06de 0x743818037025e 0x2a4457f87e480f7) (w 0x2bc2588af08107 0x1f244498083112a 0x29644468b7b061a 0x2de4137826706e2)))) (q (q (q (w 0x4bc006807b0db2 0x7600e8703006e 0x225203dc4b11551 0x1b643f28a910102) (w 0x98444687ff069a 0x74131825f047e 0x360068037025e 0x1d3a00ec2c50f6d)) (q (w 0xfd4194400d801a 0x8040fa851a806f 0x318c5ce8b8c8103 0x1fdc32f826904c6) (w 0x2994361408380ca 0x3104684826107aa 0x231c04787f703fa 0x20c3fe81df0fde))) (q (q (w 0x2c72041c0650452 0x1fb40418b4100ae 0x15e114834900ca 0xa242d1847f1209) (w 0x1edc03285671a12 0x1c40548c6303fa 0x147c03640719242 0x194038876280db)) (q (w 0x92038c7b7020e 0x77c3f680710456 0x1682012cbab00ca 0x2e32036c42900da) (w 0xa8c10081cb00f2 0x77c03287f71726 0x17cc39c4071804a 0x1fdc39882a115a2))))) (q (q (q (q (w 0x15c038802503be 0x1fba03cc08f00ca 0x9843fe86c300da 0x194490807904c6) (w 0x1b602b8071080a 0x72c150845715a1 0x1fdc202806d0456 0x9402b81df00ca)) (q (w 0x96032879500e2 0x1fec3f78b8f0835 0x1e5433a83a3004a 0x94276808f00ca) (w 0x19d40ef83da80af 0x1943ca802509da 0x1fbc08a873880db 0x303c038c26f0d86))) (q (q (w 0x3c56880ef00da 0x1abc02b82330396 0x9427681df0fee 0x310202bc0650f2a) (w 0x1fdc02b821b14ea 0x1943ca802509da 0x3bc038806880af 0x13b402b87b718c6)) (q (w 0x1943ca81df004a 0x1fdc18981ca80db 0x13b402b8c631436 0x1b40328795004a) (w 0x77c01283e480af 0x1b0a036c0650f2a 0x9843fe87ef061e 0x1edc1628b8d042a)))) (q (q (q (w 0x71c047806d1682 0x19d41d180571242 0x943ca87f709da 0x156a012c00700ca) (w 0x2a3c46f40578b96 0x12d4483406d86ae 0x1c00640718966 0x3627f8dba800f)) (q (w 0x70a03ccad71535 0xad2041c26704c2 0x16a4276408b8b52 0x28e2d48448812f) (w 0x13aa054c5a90d61 0x16a44bb40ad8b52 0x2ce2d48ad0815f 0x30aa05ac5a908c5))) (q (q (w 0x16a45ec40b98b52 0x662d48018817f 0x124a062c5a90809 0x16a457a40c98b52) (w 0x3362d48b368197 0x1332067c5a902a5 0x16a400440d18b52 0x34e6b386c28013)) (q (w 0x190406bc35306dd 0x1fba06ec2fb05ee 0x162c5f940df8ca6 0x38e0e086330c62) (w 0x1d343a188b50b3d 0x39e2908bfc81cb 0x1c32075c1b907ad 0x3fe13b8271133e)))))) (q (q (q (q (q (w 0x70a081c1f31b6d 0x104095410b8402 0x9623080248083 0x12450c82cd00d5) (w 0x217a088c26904c6 0xbd40c541139a42 0x13ec52485a6822f 0x1e3c422885509fa)) (q (w 0x24340e081bf0376 0x47e56088328237 0x48608d886d10aa 0x167c2ce842d0205) (w 0x20443ba84ef0c42 0x2e341b8836f10aa 0x21b40df81c10376 0x21e2081c1210236))) (q (q (w 0x48425881030c6a 0x47a081c4fd09fe 0x6ec486878f096e 0x21b442281c1037e) (w 0x169c13e84348237 0x13f427d839d0732 0x40e42a81030236 0x40c00a411b8742)) (q (w 0x2e081800a802b 0x1a3a08fc10315ad 0x40c55d41218206 0x4960818c648247) (w 0x1fa095c1031a99 0x40c5d7407f8206 0x4ce0818a1e825b 0x72a09bc10308f9)))) (q (q (q (w 0x40c1b941438206 0x51e081897a828b 0x1520a4c1030a75 0x40c6a740558206) (w 0x1ae081806a8297 0x20a0a6c1030c9d 0x40c03c40838206 0x3fe08180fe80f3)) (q (w 0x442085c1030215 0xb5c1b841038206 0x53e13480108223 0x20141bc83770cc1) (w 0x9bc36241538e76 0x105444c8427103a 0x1e5c406837906ee 0x5f20a9c80502a6))) (q (q (w 0x312209fc09b027e 0x2b2a0aac15301e2 0x5540bd817f0276 0x1fd43768093027e) (w 0x54c39c87f30ec2 0x56e33986e082b3 0x200c3fd85cb00cd 0xe2033c8010fe2)) (q (w 0x273201cc5cb1572 0xd7c2ce84890a56 0x15b417f89c106c2 0x12dc5e487bb00ae) (w 0x19c01c84bd097e 0x6bc22189948073 0xd841af85d10cce 0x1f2c44489911572))))) (q (q (q (q (w 0xe443987890226 0x19c6d1815300ce 0x4443df80228073 0x2d9405282530326) (w 0x45c1b6405782a6 0x351c131849c80cf 0x2bc403541138202 0x1c208bc2bf04f6)) (q (w 0x135c210813f19ce 0x2e9a0aec15309b6 0x54c2698071076e 0x281c0fd80b682bf) (w 0x5240644161863a 0x326032800713aa 0x27720a4c26b0ff9 0x10c20b1c3d9153e))) (q (q (w 0x339c342813f0122 0x54c25980710cba 0x59e0a9864282cb 0xdf20b4c1530c89) (w 0x54c338416d82a6 0x5c60a9890682df 0x195a074c15301d1 0x54c31b417382a6)) (q (w 0x6060a9863a82eb 0x2c4a0c2c153162d 0x54c673418b82a6 0x4f60a9813c831f) (w 0x34d2061c1530185 0x54c011419182a6 0x6560a983288047 0x18f20cfc1530c7d)))) (q (q (q (w 0x54c07041a182a6 0x29e0a980a681c3 0x24a018c1530061 0x54c03e409382a6) (w 0x160a9800480fb 0xda038c15300e1 0x194230403782a6 0x6ce0ab85e282a7)) (q (w 0x1f2012c0650049 0x12d40ca407d89e6 0xd2a0dac4db09b2 0x5d40b841b7801a) (w 0x6fe0ca89f48377 0x1a0c048809b0861 0x12d4038817302ea 0x9bc0a440918966))) (q (q (w 0x12c431984008293 0x19456a87388383 0x109c53c8ab48387 0x296439a41c78e7e) (w 0x185c006898a8393 0x56c0e481c30092 0x9ec00d87390dc2 0x2ad435b826f04fa)) (q (w 0x135c26c8483084e 0x1362024c7430e7e 0x1263a18049038e 0x3420adc2470381) (w 0x6c428d828b155e 0x42423f82ed19aa 0x11c0fa8201020e 0x34639e80071706)))))))) (q (q (q (q (q (w 0x2bc4617803306e1 0x19439c80d118be 0x1c240ad86310b92 0x12c43a187410972) (w 0x2e0a019c0490802 0xcc068c1fd059a 0x56c20084b10c62 0x2fa407240338092)) (q (w 0x23c437040e58f4a 0x1ce41b881c901da 0x1c245c1820101ca 0x15ac3a187410972) (w 0x56c258863101a2 0xcc02484010382 0x1b844ea873881cb 0x2bc43a8895f12ca))) (q (q (w 0x18c42e480d101ca 0x12e438484010962 0x1240ad87430e82 0x1e2019c0330e6a) (w 0x482024caf10992 0x25a03cc0970aea 0x47c28d8517011a 0x126c003810308e6)) (q (w 0x745a0408d8a62 0x19444f180d2803b 0x319c00e40d186e2 0x16dc1a540d383be) (w 0x97c0bc40e58e36 0x32e424b804481db 0x2bc40728b9f07c6 0x13c4f082cf01c6)))) (q (q (q (w 0x9b464280630fde 0x18c4619880704d2 0x1c6c0298d270962 0x116417882d0972) (w 0x13c5788b9f19c9 0x9b464280630fde 0x5a2081cc3304d2 0x7c21f80e907be)) (q (w 0x5ec2558a83095a 0x37a083c13514fe 0x1a0c218826d06e2 0x164013817300fa) (w 0x48c350883509be 0x122424281070e36 0x1c41e84d709b2 0x20c441688070066))) (q (q (w 0x9e2cc882f0ece 0x40c0138a27052d 0x20dc0038097105e 0x10f42a7407d808a) (w 0x185c40985c901d2 0xdbc1b882f500be 0x135c24183bb00b2 0x23441a84df144a)) (q (w 0x20bc3b38831000e 0x9b43f78045106e 0x166416807d107e 0xdc464280290ca1) (w 0x15ac1318d270162 0x1d54502841d10d2 0x16441e8a25017a 0x1f441f826d0fde))))) (q (q (q (q (w 0x20b44038007008a 0x23d458e4029905e 0x1162a680c3087a 0x119c30b8b9d0021) (w 0xeec02285c90032 0x14c51289f50906 0x8a42cc8831107e 0x17140a7401984c6)) (q (w 0x11613182290afe 0x20b400380290032 0x2340684019905e 0x74136826f0fde) (w 0x20b445380ef03f2 0xa600c87d50066 0x12ac02e843f13dd 0x1d9c41f805313d2))) (q (q (w 0x9a4014801080b3 0x7c02c8077015a 0x98c46888a71506 0x20b401980070a9a) (w 0x640fc87d5105e 0x16609180e28053 0x172417785270b61 0x32143188063009e)) (q (w 0x9c24a8296809f 0x20d426f804f0962 0x201c64280590d42 0xa441b8007012e) (w 0x20bc41880e10e36 0x20b445380ef0ece 0x9e00c87d50066 0xf7c21e843f0375)))) (q (q (q (w 0x27d44f484ab0776 0x20c441f8053144a 0x9a027ca830ece 0x7c134804f04c6) (w 0xcc00388d1114e 0x7e43ea882f105a 0x6601488370032 0x18cc36480531895)) (q (w 0x24842b3803b04c2 0x9e417821f048e 0x11fc49d80810059 0x77c04b80651682) (w 0x9c56a8007015a 0x20e400380ad012e 0x9e03287ef0032 0x2afc4888151107d))) (w 0x1c5c034860d190a 0x23bc0698c671682 0x6440381df0cf2 0xa601380650fde))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,143617366974359995321851920390),(3,114),(4,6863013050369096867955),(5,98967590600839),(6,134702188298408),(8,129204697268392),(9,122105197422654854590119961),(10,98967590600851),(11,1058470170803470504),(12,16174669902),(13,1425561),(14,1040432131384664214),(17,3689641574558494613518),(18,15503646784),(19,124806852108366),(20,127005875363918),(21,6789108968389117878408),(23,648571128201338902),(24,15053106169082507100239),(25,30),(27,16617317561419300461217300369379508230),(28,623996741834588783245792256097),(30,1425454),(31,1139540462124204226),(32,65288783381669163635449991),(33,102265050619931),(34,1139543212647997615),(35,12282306710),(36,9335174004269225779357),(37,864774697379110967),(38,594274090083935938426789019784),(41,138544975421518),(42,6899906538517992513686),(43,819698567253188639),(44,9335137978771412787357),(50,1581239),(51,6751801097942783483930),(53,9187564043223227007144),(54,9187451394952520015931),(55,128648968003619),(56,14315123814493904920648),(57,9866182799),(58,50032745373715),(59,139104396075234),(60,626472924144790108735045910643),(61,1139477232420061240),(63,828762948831117480),(65,98967791739022),(66,12282306713),(67,6442835983),(68,864793392700719135),(69,837768498751094899),(72,1248977860183259209626200691690060969461014534),(73,15052993577442152669209),(75,15705333875),(78,1103511113872875695),(81,116562393710707),(83,193132550029904561722414415878),(84,1062974317032202355),(85,136345482174519),(86,15436898419),(87,1117027412326383731),(89,6863013045421294633075),(90,623997044287575753677314777203),(91,1121499123901980838),(92,70730646814484068185931814),(94,1135043455740551246),(95,7785363769252576936051),(97,2535588436399407120580972234022984),(98,837770147750289523),(100,106115422724249),(101,842273197957398643),(102,1103481976277581939),(103,1121512318041210995),(107,4362559533),(108,8117405149934361149586),(109,116010826260627),(110,117269494144200187054579746),(112,30226724568576032986357789),(114,842270995846381596),(115,4464630041924447559718),(116,1837523629186318408),(117,9335174029561080242357),(118,1116992774891479118),(125,14462490561363849658374),(126,100617461899411),(127,7121285473553605664913),(128,1121528812863299737),(133,1049437680969285774),(136,35737819209751),(137,626472924402976947030134489104),(138,43432789852177),(139,76473745654668521211822225),(140,100611824025647),(141,116561924391106),(142,138551351279694),(146,8523238036351483216022),(149,6899906536868456636566),(150,6899915548466227757198),(153,842272097640358027),(155,1121498023584948377),(158,14351832620417824284678),(159,50033080918027),(161,12080996520),(162,76473413397078220318564523),(163,98967590600871),(164,96216999133248),(165,9335137985368885313693),(166,106114885968032),(168,102262970630209),(169,12281446447),(170,15089589791725851959306),(172,864774697446400064),(174,2028481148239097785172451578339351),(175,960673812940915499691307376719),(176,1121515067021910185),(177,901257829432717505184223846476),(178,10231626630621259445257837276652859721243955486735),(179,1823976541990764550),(180,1841990940500246534),(181,7158178969948368552070),(182,307039356319764441765379637276),(183,1824012830304206920),(184,1747451636638908488),(186,1751918947952836614),(188,136352328237134),(192,1769933346462318598),(194,14942272545964605792262),(197,15089702383366206349318),(199,14351814606019314769930),(200,1825612476385536330874805383479311),(202,15052993577442018426905),(205,873790146729820294),(206,9298240006267967234221),(207,30226060368695790540177439),(208,36271464338120168576712728),(215,14905419600110310195234),(217,102256661995547),(218,15052993577442152677401),(219,1103484724587069594),(223,123315045737123898366459929),(248,891353100192596835057327996998),(252,12482887707),(323,8634112159971199967296),(331,1139547611097399374),(350,112434676557185976996888658),(351,1121528813870252205),(372,1058470169796796589),(387,1058470169796796572),(397,131957033328807),(414,2332724720236450689190755142156294),(434,1121515066753458342),(445,132502895935504),(454,101167352160403),(468,1468216364308684806),(473,126457260597382),(479,53332421509149),(481,7416487435122425118868),(484,1135043455740936289),(485,53332421501005),(499,13691871370),(513,136905573728407),(529,8855491066420651589710),(544,1522266157712302098),(549,1116998272918601785),(556,16107307089),(583,56524034332005950473420878),(590,810742502202146832),(611,15905726568),(613,1116998270368276496),(618,12886417486),(624,194620672491619),(625,544997683292143681),(628,9335174029561080512725),(687,85768014512142),(698,136904701657289),(742,544998782736703544),(749,112434676557185976996626482),(762,1134986277444886544),(776,1116976276981882958),(782,1080966172666748955),(785,819738701105192983),(786,517946396431958042),(788,121503618965583),(796,873798944634888330),(809,53332488609809),(812,247606446115881703097323814922),(813,102816082608267),(823,131947905630289),(828,127008761045127),(837,824258249557745814),(841,129207784399023),(848,132506655146185),(908,5313094688825659580447),(912,8121000024),(948,80273610948686),(982,96216999133274),(1107,50031738740758),(1109,12550815771),(1126,828762948495417479),(1128,50031738740750),(1129,53332220174353),(1130,544997683829006401),(1137,109962371203209),(1139,30238650343438),(1144,136904768422041),(1147,80273610948704),(1151,136905573728409),(1160,58639802166859630468505734),(1172,842269348726947979),(1176,116560246309013),(1177,85768349671451),(1183,16912711773),(1189,102816753819802),(1202,8120705079),(1205,96218408665131),(1206,16980344949),(1215,517946946456313882),(1222,131951059804241),(1243,136905573990569),(1244,14026547292),(1247,85217453006865),(1248,563016481593032760),(1250,1139544854264422503),(1252,66526963687497),(1258,106115221397657),(1260,8120705049),(1265,43432789884945),(1270,43433863667738),(1274,68725987041368),(1275,508966138500882511),(1278,66526963793945),(1286,102815746990219),(1298,68725987041360),(1309,563012082338586703),(1324,4362526745),(1341,594245071879327059109264850984),(1345,53332421484570),(1350,136905372663977),(1352,8389140539),(1354,12550619187),(1369,1103484724587069579),(1374,1121523862846480534),(1376,62128917282895),(1385,9335174016363987919017),(1386,1515585),(1389,139104396075228),(1390,139103993299117),(1391,37480131907821365445066780),(1394,62128917250127),(1395,119309361143986),(1400,139104932823221),(1403,842273746773524627),(1405,102816082509963),(1406,118760544583763),(1407,102816619602074),(1409,842270990544396313),(1420,35738087759897),(1432,977381181140508729),(1433,11207565326),(1437,873796744135131270),(1440,1040432681274695830),(1448,517946396499173414),(1457,9664061455),(1458,43433863667734),(1475,508960090314367005),(1484,1139539913509036205),(1485,102816082665626),(1486,102816753819818),(1489,1116976276981891161),(1493,100617260753031),(1496,1139544862251368620),(1502,83569326612506),(1525,1053895095537590298),(1530,4362559517),(1534,517972787999858726),(1541,75264635363083714307678375),(1558,355814610286403609),(1559,101167352135833),(1561,139104395952301),(1573,62128917282833),(1581,102816686727315),(1583,139102986346675),(1591,1121528813869793431),(1595,810742502202212376),(1601,4243233078744281899050),(1602,98967590600782),(1604,98967590600800),(1627,128108541304966),(1628,873792346222944394),(1642,6863017558368784269427),(1686,355814609212612625),(1693,12550774938),(1699,1139547609419391129),(1708,9335119933581074186256),(1712,409860005374976025),(1713,139104059400272),(1716,7158165463545855164550),(1719,138544975315022),(1737,12885540920),(1748,134702725242907),(1754,132503231930458),(1763,139101979648157),(1764,8117382631936224346265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1966436 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1862016c06509a9 0x16c428f828b15ce 0x2e6441b84df17fa 0x71460580b50b92) (w 0xee0de8835000e 0x1c01d80b719a9 0x196c31c403b837a 0x6f400382f119aa)) (q (w 0x20dc5cc819c809f 0x20f402781c501ce 0x201c003802d0076 0x20d401380191072) (w 0x131c2b2403b8052 0x148407388370456 0x20fc5598150809f 0x13c41e80eb1816))) (q (q (w 0x7740a3838d0ed2 0x20e400381c503a2 0x9c03287ef0032 0x9e01d8029106a) (w 0x5ec047892903f1 0x3bc0848b3b02fe 0xcc01382f105da 0x1943f78ad5100e)) (q (w 0x8a45d88038804f 0x51c1668b9d0642 0xa60fb883901da 0x1bcc014832b1b25) (w 0x2d4417087d501ea 0xa60e287b905ea 0xe60de821b0195 0xa4c0778afd0b65)))) (q (q (q (w 0x172401c87d5114e 0x23c447f84990636 0x9c01487b9105a 0x1c019882f0032) (w 0x1f54455817a8077 0xec3798d6101ea 0x9c3dc882d0066 0x20fc0298422809f)) (q (w 0x17240a38d47013a 0x23c447f849903f6 0xa43dc8b030de6 0xcc4178019004e) (w 0x1fba027c04f000e 0x16c0ba89d501ba 0x7c38d80f70de6 0x3844538d610c4a))) (q (q (w 0x1f540fc8b5111a2 0x29a00fc7671062 0x16e62584ad00ba 0x5e4064871b0972) (w 0x20e4125876702fa 0x7c58186f3009e 0x714003882f0052 0x3dc07c882d0032)) (q (w 0x5ec01387b90066 0x714014801f1156 0x20bc00c80270f72 0x7e0038033105a) (w 0x157c25c813500b5 0x32027c7670e36 0x23c447f803b03f6 0x1bcc02789d50896))))) (q (q (q (q (w 0xb7407c80f701ea 0xa400f828b05c6 0x20b40198007038a 0x6441c824b105e) (w 0xaa00fc0270f72 0x32140858073040e 0x23fc16480cd0072 0x1c17a844b11e2)) (q (w 0x1fbc1b880298192 0x3e407b804f0192 0x6441c80270f72 0xcc416882f0496) (w 0x20d433c80e48057 0x1374349883717fa 0x23fc28f85c90b62 0xbd416a844b11e2))) (q (q (w 0x1fbc015811106e2 0x3dc02781570192 0x20b4019800701f2 0x6441c824b105e) (w 0xd2a015c0270f72 0x3243f783710052 0x5ec09781350e36 0x9c41680330056)) (q (w 0x5144c68d6e8053 0x29643f7826b0696 0x5ec047812f04ba 0xa437980f511ce) (w 0x1ee400c882f0066 0x25aa00cc01f004e 0x7e44688625011e 0x1ee400f80190faa)))) (q (q (q (w 0x20b40198007004e 0x2c641a980128033 0x1ee40b3811900ce 0x358404f809901e2) (w 0x1d9c41888d1114e 0x20b401987d503f2 0x6c379803d105e 0x2ccc05b40138032)) (q (w 0x464009837105ea 0x7e4178019007a 0x123a013caff0265 0x2dc62d81e303b2) (w 0x132014c013005a 0x2a42ba88e3007e 0x91c13a8d3b023a 0x6340098807000e))) (q (q (w 0x100a015c0190036 0x1da401581251566 0x2dc62d81e303b2 0x2d8c04780650026) (w 0xa400c803d003e 0x6401e811915aa 0x2a0c01b401f905e 0x27c04c84d702f6)) (q (w 0x1c6c2af84b9026a 0x20e2014c7671062 0xed421685e90296 0x12c4015c0710c62) (w 0x6fc0da84d7107e 0x3c40aa803702ea 0x20c4403817b1506 0xac029402d8ece)))))) (q (q (q (q (q (w 0xae41888070962 0x16ac26f80c3107d 0x20e40f884a9052e 0x6541d4842b07da) (w 0x135c24184870916 0x1a7433d81b50056 0x4ec0c2817502d2 0x20c404f8099005a)) (q (w 0xa401185f90ece 0xcc003801f106a 0x1bcc3b38831105a 0x6401e81190036) (w 0x1ec4fe401f905e 0x20f405e8611061a 0xf44178119003e 0x7e00c801b0de6))) (q (q (w 0x532015ca9505bd 0x1fbc1a6834b030e 0x2d8c097802b05fa 0x3d4014817f02f6) (w 0x1bcc009801f0f72 0x20bc00c803d0036 0x24a009c033105a 0x1d643df801982d2)) (q (w 0x2d9461680f301e2 0x4ec0b4401f827e 0x5540bf817b0142 0x4fc3ac87bf0126) (w 0x1b3c35c80188053 0x56409d826b0033 0x239c17e817b0142 0xf401480f51a5a)))) (q (q (q (w 0xae086813f003e 0x12c01e826b0d95 0x188c3dd8b65022a 0x562015c10d0056) (w 0xa541b8801904d6 0x34b447382df0142 0x7c014803d01ea 0x1fc200fc10d027e)) (q (w 0xf4365837104d6 0x7c3118b65022a 0x1fc200fc10d0056 0x642014c06506e2) (w 0xcc009876b01ae 0xac57d81b28057 0x8d403f838d0336 0x210c4058167035e))) (q (q (w 0x1b2c133812f0ed6 0xc2418282f5022a 0x5fc04d80a10052 0x77403287f102f6) (w 0x4c00f8b65007a 0x1f5a015c0070066 0x4e40cd871d004e 0x77401580c10262)) (q (w 0x99c0bd812f1016 0x2d9401e81150d96 0x1c0198013003e 0x335423a8364804f) (w 0x9c05b82f10057 0xa417a830d109e 0x4c00f80650fe2 0x2b7a013c0070066))))) (q (q (q (q (w 0x136c4e485cd083e 0x1f5c0d9835713fa 0x252c1b6884f1746 0x1fc408682f50626) (w 0x5b2014c12f00ca 0x27244e085cd083e 0x2e8c18689fd09b6 0xb6421810d109e)) (q (w 0x124241803110a1 0x6cc0c5802d0c2e 0xa7c00687d70086 0x6e40de802905de) (w 0x1fc43b588431016 0x1c009801f00ca 0xcc01380f301de 0x105c1f784d88053))) (q (q (w 0x43c1b8402d883e 0xde03287f10063 0x234c4258db50d95 0x7c014803715ca) (w 0xcc01380070026 0xc457287ac8053 0x278c4f686cb007a 0x1943f880270052)) (q (w 0x1c0198013003e 0x28409d8174804f 0x4fc0aa817f02f6 0x29ec13a80108053) (w 0x194c56083130032 0x172425b89b70c2e 0x1e2403785b10bb6 0x400181a3034e)))) (q (q (q (w 0xa40cb8199034a 0x24c0b781710d52 0x1234241813f0796 0x12000c48b090e) (w 0x4fc0bf88a70142 0x16c42d7843f0062 0x13dc27881ad0ee6 0x1422000c2d30002)) (q (w 0x128c431817d0822 0x1b3c2d78873022e 0x13c4390887710d6 0x107425884f709e6) (w 0x1e3456d87808007 0x24c0b8802900de 0x12c425984210006 0x135c57284db11a6))) (q (q (w 0xf2c0ac800113ea 0x1c00f8065004e 0x608680130066 0x2b6c02c80970d41) (w 0x371c03c4003800e 0x1aa002c00715ba 0xafc6378abd008e 0x28419e40118a62)) (q (w 0x2dc015401982fa 0x7e00381df1682 0x8a013c01b063e 0x29400086e30df2) (w 0x7c01e80330026 0x358a014c027004a 0x31dc008858d083a 0x4014831d0626))))))) (q (q (q (q (q (q (w 0x18a4002402b804e 0xc4c63b86f10026 0xac3808029063a 0x1b7a002c0270002) (w 0xac3808005170e 0x9c00086f50026 0x1c044dc8010800b 0x1438384b71476)) (q (w 0x400980270dea 0x9d457f8c76800b 0x64036812f0dd6 0x120c3598701151a) (w 0x27d43298ac10842 0x19437684b7144a 0x106a008c6e30df2 0x1a7c0ba80a1074e))) (q (q (w 0xf6426f816300ea 0x1b8c38080770dfe 0x9e38386f5027e 0x31da014c16115a5) (w 0xa41da811b1b8e 0x120c36f81a109d2 0x2b9407583bf0966 0x9c2cc84251582)) (q (w 0x1bf41e580110e0e 0x17e437a86f90de2 0x36c0674011815a 0x23c424c8cb70902) (w 0x6c082831f119a 0xcc00380050022 0x142002c0010026 0x117c09381290176)))) (q (q (q (w 0x233406d80a3072e 0x35a4099808a8023 0xf0c06a8931058e 0x12041bf83b3072e) (w 0x1c61788cd0022 0x4604281050036 0xa613083710111 0x194059802b828e)) (q (w 0xde488812a8063 0xdfc18882f50062 0xdc40e280b88063 0xa41d1806515ee) (w 0x541f3801700ca 0xecc1ca8031001e 0xc4417a80ad0036 0x77401a812c801f))) (q (q (w 0xc4400d800f0012 0xdc414385b4801f 0x24005828b05d2 0x41400d80651756) (w 0x2600380ad010a 0x2401b802b017d 0x3c24083830876 0x1c00882f50622)) (q (w 0x41400d80650066 0xdc40124009810a 0x6c0828b4105ea 0x9842fa40098012) (w 0x2e258801b0c62 0x15400a81470165 0x2e00d80af0016 0x24fc2fa818301b1))))) (q (q (q (q (w 0x1a2c14f82c718be 0x109c258800b01fa 0x2424184db09ae 0x4c0038105010a) (w 0x27d40134009800a 0x1bf405686f515ca 0x186c13783c88017 0x1bd41e58701004e)) (q (w 0x138a007c6fd015a 0xf2c005800f084a 0x31da005c7050dea 0x1b7c619800304d2) (w 0x28941df84b10e0e 0x2c46a870109b2 0x19437686f10e0a 0xcc00980050dea))) (q (q (w 0xe0048001000e 0xc213826f0d65 0x1bb400988d50e02 0x14004870500ca) (w 0x29401140038002 0x1be43718003007a 0xcc03280090dda 0xf2001c0010026)) (q (w 0x9f4376826f00ae 0x109c35984250e02 0x5f40b28018800b 0x2bc4041400982f6) (w 0x1acc0b889c90e0a 0x278c0c7803d011e 0x1be40bd89ed02fa 0x12c409f83cb0dc6)))) (q (q (q (w 0x5d4038400b88a6 0x105420b8021076e 0x2c007c13b094a 0x289426c84db0e0e) (w 0x1be4371813f000a 0x3a002c6e90dea 0x3724041400b827e 0x5c4260871d0306)) (q (w 0x102007c4530962 0x5ac17a81831972 0xd3416f871d15f6 0x30414a81310fae) (w 0x1b2c0078175027a 0x25404d80a102ee 0xc002801b011e 0x1c01980130002))) (q (q (w 0x3e405812f0906 0x3dc074806102d1 0x5fc016841701f2 0x136c0058453001e) (w 0x3e019801309b2 0x23c447f8201036d 0x2e6c008c34d026e 0x9ac3f8819f0fae)) (q (w 0x213c20c80950d96 0x2c00789c9076e 0xc002801b025e 0x136401980130002) (w 0x984008400f89b6 0x60c49f40118036 0x42c1678d47024e 0x5600d88f111fe)))))) (q (q (q (q (q (w 0x2ac00d826115aa 0x4c0008003000a 0x136c24184d90066 0x3240c480fe802f) (w 0xc00280170fe2 0x5e01980130002 0x187c2e4863110a1 0x1f5c149897f0b66)) (q (w 0x1c3658441002e 0x136c26c84530962 0x3dc077801313c6 0xcc0be808f02f6) (w 0x356431740178d1a 0x16cc0a485c90bea 0x143416c85a10222 0x105425082bd09c2))) (q (q (w 0x57c4e483b7077a 0x1aac00b8a2500e2 0x26c0b481750d32 0x5f44f180f901ee) (w 0x1400d800f02f6 0xcc00980010006 0x136c26c8453000e 0x5e0c080fa801f)) (q (w 0x31c21f896d0b65 0x5ec0be80a1002e 0x289409f800b0f9a 0x4001800f0f76) (w 0x136c00380330026 0x1e22005c4d90962 0xbd42ff85c911fe 0x6643ac82dd0b62)))) (q (q (q (w 0x3e00381970326 0x154c3ed804510cd 0x12841498a7b10ee 0x16bc2d889f7144a) (w 0x6b41c487bf1086 0x13d41c581ab0352 0x2c27b84f309e2 0x136426d8453001e)) (q (w 0x400180050036 0x2e00380330026 0x6c3e3826f0d7d 0xcc0008003000a) (w 0x4c0058427084a 0x5e24284d6801f 0x63c0ae848502e1 0x5c0744021827e))) (q (q (w 0x28409d81690122 0x1e04010817f02f6 0x1084212888f10d6 0x132a00bc13f083e) (w 0x6c00b826f04da 0xcc0008003000a 0x3c009800b084e 0x23fc6d486c0802f)) (q (w 0x1b74192806d0032 0x44c24e86c30bea 0x9bc13686cf0d72 0x109c210801b04c6) (w 0x5c24c81010016 0x4c0008003000a 0x2200cc0070066 0x2620f8421084a))))) (q (q (q (q (w 0x2409780110c39 0x6422c886b0f02 0x40018005002e 0x4c00584250066) (w 0x19ba004c007001e 0x2c213800906f6 0x400180050036 0x1fca000c0130066)) (q (w 0x2540cf86cd04d6 0x1dbc5de88d10036 0x217a001c14110a6 0x12442b800d138a) (w 0x218417a801d05de 0x2a441b880ef0e3e 0x1fcc40788a717ea 0x210400187bd00ca))) (q (q (w 0x464480330026 0x314137826110b6 0x21043ec80030f7a 0x400380330026) (w 0x4c42087d90e32 0xf2001c0010066 0x1f640a0800313da 0x442080130066)) (q (w 0x164ec885e8007 0x30b43de802302a5 0xf400d80870dee 0x214c3b780130066) (w 0x320c42c40098002 0xdbc5068659060e 0x215c0ee825711ee 0x316c00f80b7015a)))) (q (q (q (w 0x1c17a8309060a 0x92c001833710a6 0x4fc03287f30012 0x442080330026) (w 0x403287f306e2 0x403287f3000a 0x34ec4df86cc800b 0x1bdc082805504c2)) (q (w 0x40098033000a 0x2faa002c0090006 0x2cc400a88ff013a 0x25941b8885f05ea) (w 0x9ac13080830fe6 0x278c04780ef0d9a 0x4c019817d02f6 0x1ef400480031082))) (q (q (w 0x50a003c001000a 0xd2c47f82010592 0x217c17a88f1069a 0x3243f9896506e2) (w 0xcc003812f1266 0x400287bd0006 0x9ac52c87f28007 0xc37b80f5005e)) (w 0x400480050f7a 0x330026 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h64 h88 h94 h95 h107 h111 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1966436 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4077,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u88 (R u82 Z1009 82) 88),(R u98 Z1942 98),Z3091⟩,⟨⟨Z281,Z4156,Z281,Z281⟩,(R u88 Z1230 88),(R (R u107 Z2220 107) u123 123),Z3670⟩,⟨Z546,Z1403,Z2594,Z3936⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 (R u65 Z1692 65) 98),Z2782,Z4009⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4097,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,Z2016,Z3197⟩,⟨Z318,Z1264,Z2281,Z3813⟩,⟨Z608,Z1432,Z2652,Z3953⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),(R (R (R (R Z2884 u24 24) u55 55) u64 64) u184 184),Z4026⟩⟩,⟨⟨⟨Z172,(R (R Z4124 u109 109) u112 112),Z172,Z172⟩,(R u82 Z1108 82),(R Z2086 u43 43),Z3323⟩,⟨Z406,(R u18 Z1303 18),Z2344,Z3902⟩,⟨Z634,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2692,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),Z4043⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4140 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1211 88),(R u98 Z2154 98),Z3525⟩,⟨(R u65 Z452 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2511,(R Z3919 u79 79)⟩,⟨Z701,Z1515,Z2745,Z3987⟩,⟨Z962,Z1875,Z2995,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4083 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u98 Z1950 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨⟨Z293,Z4160,Z293,Z293⟩,(R u88 Z1234 88),Z2240,Z3697⟩,⟨(R u107 Z558 107),Z1411,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3940 u79 79)⟩,⟨Z820,(R u34 Z1721 34),Z2789,Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,Z2021,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z329,Z1273,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3848⟩,⟨Z615,Z1438,Z2664,Z3958⟩,⟨(R u18 Z893 18),(R Z1768 u43 43),Z2912,Z4030⟩⟩,⟨⟨⟨Z184,(R Z4128 u109 109),Z184,Z184⟩,(R u82 Z1121 82),(R Z2115 u109 109),Z3357⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2375,(R Z3906 u103 103)⟩,⟨Z643,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2697,(R Z3975 u79 79)⟩,⟨Z924,(R u98 Z1836 98),Z2965,Z4047⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1215 88),(R u98 Z2161 98),Z3602⟩,⟨Z501,Z1375,Z2537,Z3923⟩,⟨Z710,Z1606,(R (R Z2752 u119 119) u125 125),(R Z3994 u103 103)⟩,⟨Z966,(R (R Z1904 u103 103) u109 109),Z3003,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,Z1965,Z3117⟩,⟨⟨Z302,Z4164,Z302,Z302⟩,Z1247,(R u107 Z2252 107),Z3732⟩,⟨(R (R Z590 u16 16) u140 140),Z1423,Z2623,Z3944⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1731 98),Z2801,Z4017⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4106 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1072,Z2034,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R (R Z351 u79 79) u103 103),Z1282,Z2329,Z3868⟩,⟨Z619,Z1442,Z2678,(R Z3962 u79 79)⟩,⟨(R u82 Z901 82),(R u107 Z1792 107),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4034⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4132 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),(R u34 Z2125 34),Z3445⟩,⟨(R u65 Z434 65),(R Z1337 u94 94),(R (R Z2379 u109 109) u112 112),Z3911⟩,⟨(R (R Z667 u79 79) u109 109),Z1501,Z2710,(R Z3979 u79 79)⟩,⟨Z948,(R u98 Z1841 98),Z2971,Z4051⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1222 88),(R u107 Z2200 107),Z3635⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨(R Z721 u94 94),(R (R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64) u160 160),Z2761,(R Z4000 u112 112)⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z3013,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4093,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1048,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z3122 u123 123) u128 128)⟩,⟨Z314,Z1256,(R u107 Z2259 107),Z3774⟩,⟨Z597,Z1427,(R (R Z2642 u119 119) u123 123),Z3948⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2859,Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4110 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1082 18),(R (R Z2062 u103 103) u112 112),Z3318⟩,⟨Z384,(R u18 Z1290 18),Z2333,Z3898⟩,⟨Z630,Z1453,Z2682,(R Z3966 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2947,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4136 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 Z1158 88),(R u98 Z2145 98),Z3495⟩,⟨(R u65 Z446 65),Z1355,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3915⟩,⟨Z681,Z1507,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3983⟩,⟨Z952,Z1866,Z2990,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z244,Z4152,Z244,Z244⟩,(R u88 Z1226 88),(R u111 (R u107 Z2207 107) 111),Z3644⟩,⟨Z529,Z1398,(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),Z2776,Z4005⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z3071,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z1010 82),(R u98 Z1943 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨⟨Z283,Z4157,Z283,Z283⟩,(R u88 Z1231 88),Z2223,Z3690⟩,⟨(R u107 Z547 107),Z1404,Z2597,Z3937⟩,⟨Z814,(R u98 (R u65 Z1694 65) 98),Z2783,Z4010⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1058,Z2017,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z319,Z1265,Z2283,Z3816⟩,⟨Z612,Z1433,Z2653,Z3955⟩,⟨(R u18 Z885 18),Z1746,(R u88 Z2898 88),Z4027⟩⟩,⟨⟨⟨Z175,(R Z4125 u109 109),Z175,Z175⟩,(R u82 Z1109 82),(R Z2088 u43 43),Z3325⟩,⟨(R u1 Z408 1),(R u18 Z1306 18),Z2345,Z3903⟩,⟨Z637,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2693,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),Z4044⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4141,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 Z1212 88),(R u98 Z2157 98),Z3553⟩,⟨Z486,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2512,Z3920⟩,⟨Z702,Z1516,(R (R Z2747 u119 119) u125 125),Z3988⟩,⟨Z963,Z1877,Z2997,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4084 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z1955,Z3111⟩,⟨⟨(R Z294 u66 66),Z4161,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1235,Z2241,Z3703⟩,⟨(R Z559 u79 79),Z1412,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3941⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1724 34),Z2793,Z4014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4102,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1065,Z2025,Z3220⟩,⟨Z332,Z1274,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3849⟩,⟨Z616,Z1439,Z2665,Z3959⟩,⟨(R u18 Z896 18),(R Z1770 u43 43),Z2920,Z4031⟩⟩,⟨⟨⟨Z185,(R Z4129 u109 109),Z185,Z185⟩,Z1129,Z2117,Z3359⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),(R (R Z2376 u109 109) u112 112),(R Z3908 u109 109)⟩,⟨Z650,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2699,(R Z3976 u79 79)⟩,⟨Z934,(R u98 Z1837 98),Z2966,Z4048⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4145,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1216 88),(R u98 Z2163 98),Z3613⟩,⟨(R Z509 u66 66),Z1381,Z2538,Z3924⟩,⟨(R Z718 u94 94),(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),Z2753,(R Z3997 u109 109)⟩,⟨Z967,Z1905,Z3004,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1039,Z1971,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z308,Z4165,Z308,Z308⟩,Z1248,(R u107 Z2253 107),Z3745⟩,⟨Z592,Z1424,Z2630,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1732 98),Z2802,Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4107 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1074,Z2056,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z353,Z1285,Z2330,Z3895⟩,⟨Z621,Z1444,Z2679,(R Z3963 u79 79)⟩,⟨(R u82 Z902 82),(R Z1795 u103 103),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4035⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4133 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3488⟩,⟨(R u65 Z437 65),Z1341,Z2446,Z3912⟩,⟨(R (R Z668 u79 79) u109 109),Z1502,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3980 u79 79)⟩,⟨Z949,Z1850,Z2977,Z4052⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4149,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1223 88),(R u111 (R u107 Z2201 107) 111),Z3637⟩,⟨Z517,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3928 u103 103)⟩,⟨(R Z722 u94 94),(R u88 Z1649 88),Z2762,Z4001⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),Z3015,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1051,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3177⟩,⟨Z315,Z1259,Z2265,Z3794⟩,⟨Z603,Z1428,(R (R Z2645 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z139,(R Z4111 u103 103),Z139,Z139⟩,(R u18 Z1083 18),Z2064,Z3319⟩,⟨(R u88 Z396 88),(R u18 Z1293 18),Z2339,Z3899⟩,⟨Z631,Z1455,Z2683,(R Z3967 u79 79)⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),Z2948,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4137 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 Z1161 88),(R u98 Z2148 98),Z3496⟩,⟨(R u65 Z447 65),(R (R Z1362 u31 31) u155 155),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3916⟩,⟨(R (R Z694 u16 16) u142 142),Z1509,Z2732,Z3984⟩,⟨Z953,Z1867,Z2991,Z4057⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,(R u88 Z1227 88),(R u111 (R u107 Z2209 107) 111),Z3651⟩,⟨(R Z536 u43 43),Z1399,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),Z2778,Z4006⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3085,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4079 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨⟨Z287,Z4158,Z287,Z287⟩,(R u88 Z1232 88),Z2235,Z3691⟩,⟨(R u107 Z548 107),Z1406,Z2598,Z3938⟩,⟨Z815,(R u98 (R u65 Z1695 65) 98),Z2787,Z4011⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1059,Z2019,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z320,Z1268,Z2285,Z3823⟩,⟨Z613,Z1436,Z2655,Z3956⟩,⟨(R u18 Z886 18),Z1752,(R u88 Z2901 88),Z4028⟩⟩,⟨⟨⟨Z176,(R Z4126 u109 109),Z176,Z176⟩,(R u88 (R u82 Z1114 82) 88),(R u107 Z2093 107),Z3327⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2354,Z3904⟩,⟨Z638,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2695,(R Z3973 u79 79)⟩,⟨Z917,(R u98 Z1828 98),(R Z2963 u125 125),Z4045⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 Z1213 88),(R u98 Z2158 98),Z3559⟩,⟨Z497,Z1369,Z2513,Z3921⟩,⟨Z704,Z1519,(R (R Z2748 u119 119) u125 125),Z3992⟩,⟨Z964,Z1888,Z2998,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4085 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,Z1959,Z3112⟩,⟨⟨(R Z296 u66 66),Z4162,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,Z2242,Z3706⟩,⟨Z565,Z1413,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3942⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2794,Z4015⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4104 u103 103) u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,Z2028,(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z348 u79 79) u103 103),Z1277,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3854⟩,⟨Z617,Z1440,Z2670,Z3960⟩,⟨(R u18 Z898 18),(R u107 Z1780 107),Z2922,Z4032⟩⟩,⟨⟨⟨Z186,(R Z4130 u109 109),Z186,Z186⟩,(R (R (R Z1150 u24 24) u31 31) u151 151),(R u34 Z2119 34),Z3385⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),(R (R Z2377 u109 109) u112 112),(R Z3909 u112 112)⟩,⟨Z652,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2700,(R Z3977 u79 79)⟩,⟨Z935,(R u98 Z1839 98),Z2968,Z4049⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4146,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1217 88),Z2166,Z3632⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),Z2539,Z3925⟩,⟨Z719,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2755,(R Z3998 u109 109)⟩,⟨Z970,(R u34 Z1906 34),Z3007,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1044,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z309,Z4166,Z309,Z309⟩,Z1251,(R u107 Z2257 107),Z3756⟩,⟨Z594,Z1425,Z2636,Z3946⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2804,Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R (R Z2059 u103 103) u112 112),(R (R Z3229 u94 94) u128 128)⟩,⟨(R (R (R Z377 u16 16) u24 24) u136 136),Z1286,Z2331,Z3896⟩,⟨Z622,Z1446,Z2680,(R Z3964 u79 79)⟩,⟨(R u82 Z903 82),Z1799,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4036⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4134 u112 112),(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3491⟩,⟨(R u65 Z440 65),Z1344,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3913⟩,⟨(R (R Z670 u79 79) u109 109),Z1503,(R (R (R Z2722 u55 55) u61 61) u181 181),Z3981⟩,⟨Z950,Z1852,Z2978,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4150,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1224 88),(R u111 (R u107 Z2203 107) 111),Z3639⟩,⟨Z518,Z1394,(R u34 (R u18 Z2560 18) 34),(R Z3930 u109 109)⟩,⟨(R Z723 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2767,Z4002⟩,⟨(R u88 (R u82 Z997 82) 88),(R u34 Z1922 34),Z3016,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4095,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1052,Z2011,Z3194⟩,⟨Z316,Z1260,Z2269,Z3799⟩,⟨Z604,Z1429,(R (R Z2646 u119 119) u123 123),(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),(R (R (R (R Z2881 u24 24) u55 55) u64 64) u184 184),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4112 u103 103),Z141,Z141⟩,(R u18 Z1094 18),Z2070,Z3320⟩,⟨Z397,(R u18 Z1297 18),Z2341,Z3900⟩,⟨Z632,Z1464,Z2690,(R Z3968 u79 79)⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2958,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4138 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3517⟩,⟨(R u65 Z449 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2488,Z3917⟩,⟨(R (R Z695 u16 16) u142 142),Z1510,Z2733,Z3985⟩,⟨Z960,Z1868,Z2992,Z4058⟩⟩,⟨⟨⟨Z275,Z4154,Z275,Z275⟩,(R u88 Z1228 88),(R u107 Z2211 107),Z3661⟩,⟨Z541,Z1400,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1669 1) 34),Z2779,Z4007⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z1937 98),Z3086,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4080 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨⟨Z288,Z4159,Z288,Z288⟩,(R u88 Z1233 88),Z2236,Z3696⟩,⟨(R u107 Z554 107),Z1407,Z2604,Z3939⟩,⟨Z817,(R u34 Z1719 34),Z2788,Z4012⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z2020,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z323,Z1271,Z2294,Z3847⟩,⟨Z614,Z1437,Z2656,Z3957⟩,⟨(R u18 Z887 18),Z1765,(R (R Z2906 u119 119) u128 128),Z4029⟩⟩,⟨⟨⟨Z177,(R Z4127 u109 109),Z177,Z177⟩,(R u88 (R u82 Z1115 82) 88),(R u107 Z2106 107),Z3328⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2374,Z3905⟩,⟨Z639,Z1490,Z2696,(R Z3974 u79 79)⟩,⟨Z922,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),Z4046⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4143,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1214 88),(R u98 Z2160 98),Z3560⟩,⟨Z498,Z1370,Z2525,Z3922⟩,⟨Z708,Z1525,(R (R Z2750 u119 119) u125 125),(R Z3993 u103 103)⟩,⟨Z965,(R (R Z1900 u103 103) u109 109),Z3001,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4086 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,Z1962,Z3113⟩,⟨⟨Z300,Z4163,Z300,Z300⟩,Z1239,(R Z2247 u43 43),Z3726⟩,⟨Z575,Z1421,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3943⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1730 98),Z2799,Z4016⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4105 u103 103) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1070,Z2031,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),Z1280,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3866⟩,⟨Z618,Z1441,Z2673,(R Z3961 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1781 107),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4033⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4131 u109 109),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),(R u34 Z2122 34),Z3424⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),(R (R Z2378 u109 109) u112 112),Z3910⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1499 u95 95) u125 125),Z2706,(R Z3978 u79 79)⟩,⟨Z936,(R u98 Z1840 98),Z2969,Z4050⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1218 88),(R u111 (R u107 Z2197 107) 111),Z3633⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2541,Z3926⟩,⟨(R Z720 u94 94),(R (R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64) u160 160),Z2756,(R Z3999 u112 112)⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z3010,(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1046,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z310,Z4167,Z310,Z310⟩,Z1254,(R u107 Z2258 107),Z3773⟩,⟨Z596,Z1426,(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2805,Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4109 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),(R (R Z2061 u103 103) u112 112),Z3317⟩,⟨(R (R (R Z378 u16 16) u24 24) u136 136),Z1288,Z2332,(R Z3897 u79 79)⟩,⟨Z628,Z1447,Z2681,(R Z3965 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2946,Z4037⟩⟩,⟨⟨⟨Z194,(R Z4135 u112 112),Z194,Z194⟩,(R u88 Z1156 88),(R u34 Z2132 34),Z3493⟩,⟨(R u65 Z443 65),Z1349,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3914⟩,⟨Z671,Z1504,(R (R (R Z2724 u55 55) u61 61) u181 181),Z3982⟩,⟨Z951,Z1854,Z2989,(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4151,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1225 88),(R u107 Z2205 107),Z3641⟩,⟨Z524,Z1395,(R u34 (R u18 Z2561 18) 34),(R Z3931 u112 112)⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2768,Z4004⟩,⟨(R u82 Z998 82),(R u34 Z1923 34),Z3017,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4096,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,Z2013,Z3196⟩,⟨Z317,Z1262,(R Z2275 u112 112),Z3810⟩,⟨Z605,Z1430,Z2647,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),(R (R (R (R Z2883 u24 24) u55 55) u64 64) u184 184),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4113 u103 103),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u88 (R u82 Z1103 82) 88),Z2083,Z3321⟩,⟨Z401,(R u18 Z1299 18),Z2343,Z3901⟩,⟨Z633,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2691,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z912 82),(R u34 Z1814 34),(R (R Z2959 u123 123) u125 125),Z4042⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4139 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 Z1210 88),(R u98 Z2152 98),Z3524⟩,⟨(R u65 Z450 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2499,Z3918⟩,⟨Z698,Z1513,Z2736,Z3986⟩,⟨Z961,Z1872,Z2994,Z4059⟩⟩,⟨⟨⟨Z276,Z4155,Z276,Z276⟩,(R u88 Z1229 88),(R u111 (R u107 Z2214 107) 111),Z3668⟩,⟨(R u107 Z542 107),Z1401,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R u98 (R u65 Z1689 65) 98),Z2781,Z4008⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u98 Z1938 98),Z3087,Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

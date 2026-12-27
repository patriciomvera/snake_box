import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 1138823) (lf 66526426882073) (lf 1138823) (lf 1138823)) (node (lf 1286173) (lf 16175177933) (lf 1286173) (lf 1286173)) (node (lf 1548437) (lf 12885426206) (lf 1548437) (lf 1548437)) (lf 127008023060679)) (node (node (lf 10403045515) (lf 15101305045) (lf 10403045515) (lf 10403045515)) (node (lf 53328528793625) (lf 134156727894194) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622839) (lf 102266795671606) (lf 16711622839) (lf 16711622839)) (lf 14832738507)) (node (node (lf 7674566190327676371080) (lf 123709890896033) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102816082649227) (lf 136905574121656) (lf 102816082649227) (lf 102816082649227)) (node (lf 1548475) (lf 12482986042) (lf 1548475) (lf 1548475)) (lf 132505178595529)) (node (node (lf 118209782161559) (lf 132506789404873) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607889) (lf 85772107743256) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115557105825) (lf 16107724912) (lf 106115557105825) (lf 106115557105825)) (lf 16443449557))) (node (node (node (lf 1597587) (lf 136904298930389) (lf 1597587) (lf 1597587)) (node (lf 121508719763613) (lf 62129655382064) (lf 121508719763613) (lf 121508719763613)) (node (lf 1499191) (lf 737310) (lf 1499191) (lf 1499191)) (lf 14027399367)) (node (node (lf 13624500363) (lf 14832738461) (lf 13624500363) (lf 13624500363)) (node (lf 53328528744465) (lf 16712114419) (lf 53328528744465) (lf 53328528744465)) (node (lf 16711688377) (lf 117659958689846) (lf 16711688377) (lf 16711688377)) (lf 15906611405)) (node (node (lf 12013723795) (lf 133606435250403) (lf 12013723795) (lf 12013723795)) (node (lf 128654538793098) (lf 16443613405) (lf 128654538793098) (lf 128654538793098)) (node (lf 532539) (lf 136351925076026) (lf 532539) (lf 532539)) (lf 132506252353737)) (node (node (lf 88520954929301) (lf 136355080093896) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 105563317338136) (lf 12282388627) (lf 12282388627)) (node (lf 106115489988768) (lf 131955757547606) (lf 106115489988768) (lf 106115489988768)) (lf 48384350765126))) (node (node (node (lf 11208351879) (lf 136903761928345) (lf 11208351879) (lf 11208351879)) (node (lf 144132232251097102) (lf 132506789224625) (lf 144132232251097102) (lf 144132232251097102)) (node (lf 101167352135846) (lf 16107044894) (lf 101167352135846) (lf 101167352135846)) (lf 15638077641)) (node (node (lf 43432789811215) (lf 1761487) (lf 43432789811215) (lf 43432789811215)) (node (lf 106113677861009) (lf 2040053) (lf 106113677861009) (lf 106113677861009)) (node (lf 103366643826858) (lf 128655075131446) (lf 103366643826858) (lf 103366643826858)) (lf 43985767284750)) (node (node (lf 14161436819) (lf 57181517430822) (lf 14161436819) (lf 14161436819)) (node (lf 96768768688294) (lf 15839494332) (lf 96768768688294) (lf 96768768688294)) (node (lf 483383) (lf 12885639232) (lf 483383) (lf 483383)) (lf 63228026216531)) (node (node (lf 7969822186296669536392) (lf 130307900334283) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 133603213631667) (lf 10469228572) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (lf 119311441748119))) (node (node (node (lf 13356032135) (lf 50583642390554) (lf 13356032135) (lf 13356032135)) (node (lf 35736342749213) (lf 132506722107568) (lf 35736342749213) (lf 35736342749213)) (node (lf 1515577) (lf 102266258800686) (lf 1515577) (lf 1515577)) (lf 113813212455051)) (node (node (lf 113811198697611) (lf 53332488683552) (lf 113811198697611) (lf 113811198697611)) (node (lf 1368103) (lf 66528238829624) (lf 1368103) (lf 1368103)) (node (lf 12953559227) (lf 105565599039546) (lf 12953559227) (lf 12953559227)) (lf 53331750412305)) (node (node (lf 47832447000599) (lf 127558852591782) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 105562780467216) (lf 1450033) (lf 1450033)) (node (lf 450591) (lf 131954281152576) (lf 450591) (lf 450591)) (lf 1089987672217763986)) (node (node (lf 50031738724379) (lf 129207784521898) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466517) (lf 123155772080156) (lf 1466517) (lf 1466517)) (lf 1745097) (lf 972895731106496662)))) (node (node (node (node (lf 1204359) (lf 66526963769369) (lf 1204359) (lf 1204359)) (node (lf 121506840682651) (lf 131957302051020) (lf 121506840682651) (lf 121506840682651)) (node (lf 2007229) (lf 1597470) (lf 2007229) (lf 2007229)) (lf 127008023044231)) (node (node (lf 11476787339) (lf 15101305037) (lf 11476787339) (lf 11476787339)) (node (lf 53330676293663) (lf 134156727763122) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (lf 15906480331)) (node (node (lf 7674638247921714299016) (lf 123709622460577) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 129205167055019) (lf 136905573990584) (lf 129205167055019) (lf 129205167055019)) (node (lf 12685107357) (lf 123157785346106) (lf 12685107357) (lf 12685107357)) (lf 132506252353743)) (node (node (lf 118209782145171) (lf 136905372803273) (lf 118209782145171) (lf 118209782145171)) (node (lf 131953275027600) (lf 10200793112) (lf 131953275027600) (lf 131953275027600)) (node (lf 106115288670369) (lf 123159127523406) (lf 106115288670369) (lf 106115288670369)) (lf 16443482325))) (node (node (node (lf 106662426919046) (lf 136903762026649) (lf 106662426919046) (lf 106662426919046)) (node (lf 8117414155484147122316) (lf 62129386946608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107957911) (lf 15033171998) (lf 101717107957911) (lf 101717107957911)) (lf 15638012103)) (node (node (lf 112159850864778) (lf 1008927826794610844) (lf 112159850864778) (lf 112159850864778)) (node (lf 53330676293657) (lf 16712114419) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622809) (lf 12214550582) (lf 16711622809) (lf 16711622809)) (lf 15906480269)) (node (node (lf 14161207443) (lf 128658297348290) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510375) (lf 16376496348) (lf 97318524510375) (lf 97318524510375)) (node (lf 532535) (lf 13087801408) (lf 532535) (lf 532535)) (lf 132505178546321)) (node (node (lf 88520954929289) (lf 136355549880520) (lf 88520954929289) (lf 88520954929289)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 106115221553312) (lf 136353804124246) (lf 106115221553312) (lf 106115221553312)) (lf 48384350765078))) (node (node (node (lf 13355835527) (lf 8265118743802991411352) (lf 13355835527) (lf 13355835527)) (node (lf 1318945) (lf 132506990739664) (lf 1318945) (lf 1318945)) (node (lf 101167352135830) (lf 16241279006) (lf 101167352135830) (lf 101167352135830)) (lf 15638143177)) (node (node (lf 96216999387275) (lf 15034138830) (lf 96216999387275) (lf 96216999387275)) (node (lf 123708011454617) (lf 16712114389) (lf 123708011454617) (lf 123708011454617)) (node (lf 103366643826842) (lf 131953610063926) (lf 103366643826842) (lf 103366643826842)) (lf 936862535504150670)) (node (node (lf 1237015) (lf 127008828350631) (lf 1237015) (lf 1237015)) (node (lf 96768768688270) (lf 9663922192) (lf 96768768688270) (lf 96768768688270)) (node (lf 483375) (lf 123158187999296) (lf 483375) (lf 483375)) (lf 133605092925651)) (node (node (lf 7969822190145161560200) (lf 130307900334251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 133603213598867) (lf 100066027552796) (lf 133603213598867) (lf 133603213598867)) (lf 1859779) (lf 14564384919))) (node (node (node (lf 109960827576454) (lf 50033282596890) (lf 109960827576454) (lf 109960827576454)) (node (lf 53328528793629) (lf 1990771) (lf 53328528793629) (lf 53328528793629)) (node (lf 66524279136281) (lf 105564793733166) (lf 66524279136281) (lf 66524279136281)) (lf 129206509461643)) (node (node (lf 113811198697607) (lf 53332488618016) (lf 113811198697607) (lf 113811198697607)) (node (lf 100617059360903) (lf 66527433523256) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115557187741) (lf 13087752250) (lf 106115557187741) (lf 106115557187741)) (lf 62127843434513)) (node (node (lf 47832447049751) (lf 127008761233574) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783057) (lf 113259361976336) (lf 106114751783057) (lf 106114751783057)) (node (lf 385055) (lf 133053792796736) (lf 385055) (lf 385055)) (lf 14564368595)) (node (node (lf 102814874558611) (lf 1941613) (lf 102814874558611) (lf 102814874558611)) (node (lf 2007219) (lf 11677319198) (lf 2007219) (lf 2007219)) (lf 116561924391106) (lf 1777753)))) (node (node (node (node (lf 1597575) (lf 136903762043093) (lf 1597575) (lf 1597575)) (node (lf 121506572230797) (lf 1974385) (lf 121506572230797) (lf 121506572230797)) (node (lf 2007189) (lf 13825064990) (lf 2007189) (lf 2007189)) (lf 8486430125394151096454)) (node (node (lf 11476885643) (lf 15101304989) (lf 11476885643) (lf 11476885643)) (node (lf 35736342732825) (lf 133605831098546) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184567) (lf 13087719478) (lf 136902151184567) (lf 136902151184567)) (lf 14832771277)) (node (node (lf 10134659219) (lf 1013430876934635680) (lf 10134659219) (lf 10134659219)) (node (lf 129204361715851) (lf 1121530463204868280) (lf 129204361715851) (lf 129204361715851)) (node (lf 1581245) (lf 128655343566906) (lf 1581245) (lf 1581245)) (lf 132505178595473)) (node (node (lf 118209782145159) (lf 136355549880550) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (node (lf 106115490054320) (lf 131955220676686) (lf 106115490054320) (lf 106115490054320)) (lf 9003002018649834406036))) (node (node (node (lf 10134560903) (lf 136904298930377) (lf 10134560903) (lf 10134560903)) (node (lf 2214846487) (lf 132507057856721) (lf 2214846487) (lf 2214846487)) (node (lf 101717107859607) (lf 15435874334) (lf 101717107859607) (lf 101717107859607)) (lf 13490512009)) (node (node (lf 112160656171146) (lf 1843415) (lf 112160656171146) (lf 112160656171146)) (node (lf 106113677893777) (lf 16443662549) (lf 106113677893777) (lf 106113677893777)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (lf 1695823)) (node (node (lf 12013756563) (lf 133056343859394) (lf 12013756563) (lf 12013756563)) (node (lf 97318524510351) (lf 16376496316) (lf 97318524510351) (lf 97318524510351)) (node (lf 532527) (lf 113262583201856) (lf 532527) (lf 532527)) (lf 8855446076609772716176)) (node (node (lf 119307817394327) (lf 1925227) (lf 119307817394327) (lf 119307817394327)) (node (lf 16308986035) (lf 123155503644696) (lf 16308986035) (lf 16308986035)) (node (lf 1630403) (lf 131956428636256) (lf 1630403) (lf 1630403)) (lf 48384350666774))) (node (node (node (lf 11208417415) (lf 9150593986187708924056) (lf 11208417415) (lf 11208417415)) (node (lf 18144022470681) (lf 132506990739632) (lf 18144022470681) (lf 18144022470681)) (node (lf 101167352037526) (lf 16643981342) (lf 101167352037526) (lf 101167352037526)) (lf 15638012041)) (node (node (lf 96216999387271) (lf 1843297) (lf 96216999387271) (lf 96216999387271)) (node (lf 123708011454609) (lf 66528306077785) (lf 123708011454609) (lf 123708011454609)) (node (lf 103366643761306) (lf 133053121708086) (lf 103366643761306) (lf 103366643761306)) (lf 1712209)) (node (node (lf 30238650343447) (lf 127558852821190) (lf 30238650343447) (lf 30238650343447)) (node (lf 96768768655502) (lf 100065222246416) (lf 96768768655502) (lf 96768768655502)) (node (lf 483359) (lf 126456722931776) (lf 483359) (lf 483359)) (lf 133605092909203)) (node (node (lf 1269787) (lf 129758144512202) (lf 1269787) (lf 1269787)) (node (lf 1515699) (lf 102265050841116) (lf 1515699) (lf 1515699)) (lf 1679555) (lf 119311441649815))) (node (node (node (lf 109961364447366) (lf 1810525) (lf 109961364447366) (lf 109961364447366)) (node (lf 18144022437905) (lf 63779392733234) (lf 18144022437905) (lf 18144022437905)) (node (lf 12953526455) (lf 13087653934) (lf 12953526455) (lf 12953526455)) (lf 927853687049044106)) (node (node (lf 927820697673220230) (lf 53332220182560) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 127005875364007) (lf 136904835801273) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559227) (lf 113262180548666) (lf 12953559227) (lf 12953559227)) (lf 62128917192721)) (node (node (lf 100615582834835) (lf 1908841) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 123154966773776) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557171377) (lf 136352327729216) (lf 106115557171377) (lf 106115557171377)) (lf 14832804051)) (node (node (lf 102814874558603) (lf 16175177963) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548473) (lf 12214255646) (lf 1548473) (lf 1548473)) (lf 1630279) (lf 66526963769431)))) (node (node (node (node (lf 1597579) (lf 136903762043081) (lf 1597579) (lf 1597579)) (node (lf 121506840682645) (lf 62129655578672) (lf 121506840682645) (lf 121506840682645)) (node (lf 1098981675520901268) (lf 14362001438) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 8486466154191170060422)) (node (node (lf 13624369291) (lf 14832803997) (lf 13624369291) (lf 13624369291)) (node (lf 53330676293661) (lf 2007157) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526425) (lf 113261912113206) (lf 12953526425) (lf 12953526425)) (lf 15906513101)) (node (node (lf 10403111059) (lf 1859683) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022219) (lf 136904768684216) (lf 129205167022219) (lf 129205167022219)) (node (lf 12953559197) (lf 131953878499386) (lf 12953559197) (lf 12953559197)) (lf 132506252353741)) (node (node (lf 963853893275631750) (lf 131957033582792) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550856883) (lf 102264782405656) (lf 12550856883) (lf 12550856883)) (node (lf 106115490054304) (lf 123159664394326) (lf 106115490054304) (lf 106115490054304)) (lf 1761367))) (node (node (node (lf 10134610055) (lf 136904298930329) (lf 10134610055) (lf 10134610055)) (node (lf 2080595991) (lf 132507057856689) (lf 2080595991) (lf 2080595991)) (node (lf 100617327796375) (lf 15704342558) (lf 100617327796375) (lf 100617327796375)) (lf 14564335817)) (node (node (lf 1171471) (lf 1843407) (lf 1171471) (lf 1171471)) (node (lf 123708011454621) (lf 2007283) (lf 123708011454621) (lf 123708011454621)) (node (lf 102816351084699) (lf 126456051843126) (lf 102816351084699) (lf 102816351084699)) (lf 43985767317518)) (node (node (lf 14161240211) (lf 133056612294850) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 16376365244) (lf 97318524477583) (lf 97318524477583)) (node (lf 532511) (lf 117660629778496) (lf 532511) (lf 532511)) (lf 1728595)) (node (node (lf 7969822190145161576596) (lf 59380809351242) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816619585683) (lf 136349643374616) (lf 102816619585683) (lf 102816619585683)) (node (lf 1663171) (lf 136354475212896) (lf 1663171) (lf 1663171)) (lf 47834259308566))) (node (node (node (lf 13355901063) (lf 50583642456090) (lf 13355901063) (lf 13355901063)) (node (lf 18144022470673) (lf 132506990543024) (lf 18144022470673) (lf 18144022470673)) (node (lf 100617260679318) (lf 100067235512366) (lf 100617260679318) (lf 100617260679318)) (lf 58829979639883)) (node (node (lf 113811198713999) (lf 53332488683600) (lf 113811198713999) (lf 113811198713999)) (node (lf 1008894837687255184) (lf 66528238960696) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 102816283967642) (lf 136351656640566) (lf 102816283967642) (lf 102816283967642)) (lf 62128917192783)) (node (node (lf 47830836387863) (lf 127558852821158) (lf 47830836387863) (lf 47830836387863)) (node (lf 96218677297294) (lf 102264245534736) (lf 96218677297294) (lf 96218677297294)) (node (lf 450607) (lf 128655746220096) (lf 450607) (lf 450607)) (lf 963886882651390098)) (node (node (lf 50029859676187) (lf 129758144512170) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548467) (lf 105563585773596) (lf 1548467) (lf 1548467)) (lf 1679561) (lf 118211661586583))) (node (node (node (lf 13624254603) (lf 53332555816989) (lf 13624254603) (lf 13624254603)) (node (lf 35736342749209) (lf 134156727894226) (lf 35736342749209) (lf 35736342749209)) (node (lf 12416639129) (lf 113261375242286) (lf 12416639129) (lf 12416639129)) (lf 1053954476615417994)) (node (node (lf 114909770817679) (lf 15101304993) (lf 114909770817679) (lf 114909770817679)) (node (lf 127005338427527) (lf 136905574121688) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685107357) (lf 117660227125306) (lf 12685107357) (lf 12685107357)) (lf 132505178595533)) (node (node (lf 100615582834823) (lf 66528037642343) (lf 100615582834823) (lf 100615582834823)) (node (lf 132503030849681) (lf 131951059927056) (lf 132503030849681) (lf 132503030849681)) (node (lf 106115557171361) (lf 15436636262) (lf 106115557171361) (lf 106115557171361)) (lf 14832836821)) (node (node (lf 85772310036618) (lf 15906726093) (lf 85772310036618) (lf 85772310036618)) (node (lf 2007225) (lf 12482723870) (lf 2007225) (lf 2007225)) (lf 56630687948871) (lf 53332287348761)))))
set_option maxRecDepth 65536 in
private def p1872411 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a1b9c18f02f5 0x2ec08a43758186 0x2a411e437780be 0x5641804379837a) (w 0x3cc00543238646 0x94612f825086f7 0xa4a1bec25f0575 0x2f412b437f84fa)) (q (w 0x5460a882fe8703 0x5ea1c1c34b0015 0xc02111c2230442 0x2a1c2c14902aa) (w 0x7f419b4387864a 0xc821c4c32d0652 0xe406b438b8272 0x8406b438d8182))) (q (q (w 0x52e0a582fc871f 0x4c21c8c2a90585 0x5921c9c133004a 0x724111439581ba) (w 0x3dc08843978622 0xbec0aa83188733 0x56c0a982fe8633 0x2f41cc41538632)) (q (w 0xe6605e82588633 0xbea1cdc1d106b5 0xc6a0a6c301029a 0x5360a6814f02b6) (w 0xc6e0b6817304b5 0xe7618682510621 0xe3e060838f0269 0xc5218ec31d0015)))) (q (q (q (w 0x644134439d873a 0x4c214ac297052a 0x44a1cfc13901ce 0xae21d0c05d01de) (w 0x3f409942b98406 0x37414c43a381ea 0x7060e0817a874b 0xe9e012802704f1)) (q (w 0xc421d4c1bd0515 0x40c16543ab81ba 0x51416743ad85a2 0xec61308292875f) (w 0xb3a1d9c25d0575 0x36414443b5827a 0xade12f82b6876f 0x5ea128c25106b9))) (q (q (w 0xb0c1ae43b9841a 0xa1e12f82868777 0x9ba1dec0c501ad 0x7240bd426f848e) (w 0xefe07881168393 0x8f21e0c25f0515 0x7fc11c43c3837a 0xa9607882a4878b)) (q (w 0x85a1e3c0e90225 0x62412c43c983a2 0x7d40f241898322 0x8241dc41e583ee) (w 0x71e0e381c883eb 0x7260cb80770431 0x7de07d81030261 0xa82104c2030575))))) (q (q (q (q (w 0x5140b343b981e2 0xf3610081ec8797 0x6be01881b9035d 0x59a1e7c0f50585) (w 0x87c11c4147828e 0xf4e0dc823c87a3 0x8e21eac159062d 0x61c0d940ab8156)) (q (w 0x5fc0f441878462 0xb2e15482ca83d3 0xb32050c0a10471 0xa40ce43d781ee) (w 0xbea014c27704ea 0x54088419d87aa 0x49416142778226 0x9360b9824c85f7))) (q (q (w 0x7620ebc17103ad 0x5b40c241d982e2 0x6160b7819e82db 0xc620cfc303072d) (w 0x5cc125415d82ba 0xc66181800a8497 0xa5a1afc35f0015 0x9406443978352)) (q (w 0x4cc012807e87ab 0xf6e0cb821a87b3 0x75a1eec04b03ad 0x9ec13743df80a2) (w 0x4cc1ea813084df 0x18c032831c87c3 0xede13d83b687c7 0x7a21f2c0110015)))) (q (q (q (w 0x73c0f541e983a2 0xfa603b809087cf 0x3f416743eb8062 0x89c114817a87db) (w 0x604130825487df 0x95607081688303 0x9d21f8c11f0225 0x74c14f42758492)) (q (w 0xabc15043f3855a 0x62c12b43f581d6 0x4f409a418b84b6 0x9d40d0802887ef) (w 0x3b415040298492 0x1f409a41a1855e 0xf561ea813284eb 0xaea1fcc0f10221))) (q (q (w 0x6dc11d43fb8232 0xffe092816487fb 0x816103820502f5 0x81e108820b02f5) (w 0x82e0ef81a506e5 0x84615881210581 0xdce1588141059d 0x4ca200c0ef022d)) (q (w 0x44a09fc13f01ce 0xf8e06383e301ce 0xa8a201c0f10265 0x8aa155c2ab01da) (w 0xaa416582cd0286 0x101607e82cc8597 0xf7e14f83df0541 0xeb2203c1030265)))))) (q (q (q (q (q (w 0x8aa0bdc17b04fe 0x6fc0e043ad82f2 0x70611382ce837f 0x4ca204c1d103d5) (w 0x15c204437b86f6 0x103615882c28817 0x862207c20b057d 0x64c1354411843e)) (q (w 0x10560de823a8827 0x12e00a804b0015 0x85a20bc0f7059d 0x76c14f4217843e) (w 0x37c06941e183c2 0x106e06181348833 0xf7220ec1550641 0x87416741db83b6))) (q (q (w 0x107e079813287bb 0x13609a804d0261 0xa2a10cc1970431 0x124005442184ba) (w 0x109605e81148847 0xb3c16681a90455 0x44009825a884f 0x10a614182cc8027)) (q (w 0xf7a1ebc27f07ad 0xa7c1eb8171040a 0xf3c0f082a90542 0xbf20f0c2a90542) (w 0xb120abc15b02ae 0xbf214fc18f0322 0x841f2415182a2 0x1072162c0d301a2)))) (q (q (q (w 0xf5e0a883cf82b2 0x6721efc1970821 0x134162415782ae 0x53c0a5419d826a) (w 0x49c08f814b8646 0x2ec02f8116858b 0xd540bf834e8647 0x104607e813087cb)) (q (w 0x10420ebc1dd03ad 0x6f41b2441181ea 0x71c14c41b98372 0xd9610183d2838f) (w 0xb321e9c0bb022d 0x6a4141441d8552 0xb3c16680c30857 0x3fc217c411085b))) (q (q (w 0x10ce0a081308863 0xc621c5c38b02cd 0x9e21c3c38702b2 0x56419644358186) (w 0x56418844378616 0xade15b83338666 0x13e20f804f0545 0x107e166842b059d)) (q (w 0x5640a5812d0715 0x55c06e842e8717 0x52c09c838b01fe 0xe2e0a5813902d2) (w 0x59a215c13d02d1 0xc2a217c1390862 0x3742174431845a 0x52c215814b02ae))))) (q (q (q (q (w 0x3c00a80d48873 0x45408884230877 0xb0c0c98266887b 0x94099443f8582) (w 0x110607d810303ee 0xb32221c13d02c9 0x52a222c2b10282 0x77c16181290242)) (q (w 0x20604082350456 0xbc404082230615 0xc0c14c826307de 0x11141b981a90562) (w 0xc0c146840e8103 0x103e0558300846b 0x7ec103812905c6 0xac418182bf0582))) (q (q (w 0x83415f4207843a 0xa3c103830b0446 0x11140d482350102 0x20618182b106e6) (w 0xac416181290709 0xe52103c08105fe 0x54c1c2820d828a 0x20417f82bd0447)) (q (w 0x3f41604081840e 0x7d4055830a846b 0xc0c10e81fb0502 0x4ac17181290602) (w 0x82c14982b10582 0x4ae04082070606 0x4ac1588235059d 0x3f411140818102)))) (q (q (q (w 0xbfc0fac2cf0257 0x4ae09582fe840f 0x2ae10e82010155 0xb4a105c1c5016d) (w 0x8e404980a904aa 0x88a054c21d05c6 0xc02111c151023a 0x81c09580ab0152)) (q (w 0xbfa095c2e30402 0x86418242078446 0xdfc187821d045e 0xc2403c8285033e) (w 0x7d411282f105fe 0xc5417f812b0616 0xe940644079860e 0x9f40988133004a))) (q (q (w 0xe540ab412b859a 0xc2a0fac0e701ea 0x4ac0da819f046e 0xc1c100828503ea) (w 0xb3c10e831505c6 0x4ae04080790282 0x1fc0658047022d 0xc2c1108225038e)) (q (w 0x4c409980c10156 0xc040a6814b01ce 0x1e40a082cf0256 0x20418a8303060e) (w 0x2a4167407985c6 0xb8c18582030282 0x80c2078081062a 0xb8c04083150616))))))) (q (q (q (q (q (q (w 0x8b40a082cf043a 0xaf4209407980f2 0x7f416383148103 0xb1403740a983f6) (w 0x2ae0c8826a80df 0xf2a095c12d07ad 0x494163419f823a 0x7f410082ec836b)) (q (w 0xbbc0ff836e838f 0x80c17541c7838e 0xa44069421986ce 0xdaa0c8c19104ce) (w 0xb4a0e3c1c70432 0xc4406c80db0752 0x34210cc39502ca 0xac417d40238046))) (q (q (w 0xc2c101831501a3 0x342110c2e303f6 0x3461c2812b03f6 0xc54100822d060d) (w 0x4ac11082e301a2 0xf2a068c155070a 0xc52110c2c50166 0xc1c0ca81fd036a)) (q (w 0x1cc02f80610036 0x5ac06d810100de 0x88418582c502ce 0x3ac0ec406f83f6) (w 0xc1c0fc811300a2 0x6340da831503fa 0xc2c1628179032a 0x1bc03581fb0442)))) (q (q (q (w 0x5440a4830102a6 0x1460688155025a 0x14408a80bb0035 0x1bc05882c500d6) (w 0x3440a4830102a6 0x6e0aa812d02a2 0x7ec08980f900e1 0xbec081821880a3)) (q (w 0x7f4054831504ba 0x6c0288061060e 0xb140fd82210616 0x554180815101a2) (w 0x6e09681530292 0xaa011c02301a9 0x304211402b8356 0x93a028c133026a))) (q (q (w 0x5c4025406b82e6 0x1be0f881da8097 0xf4a038c38b079d 0x3cc027407380ca) (w 0x2a607b81f4809f 0x592068c0c307c5 0x134079c0cb01fe 0x5140b241018272)) (q (w 0x10f20a8c11d0293 0x81a0bcc3190012 0x6361c28155025a 0x8c0bc800f0229) (w 0x2f4133417981aa 0x3dc160829f0222 0x2f421f41d98206 0x7c6096815283b7))))) (q (q (q (q (w 0x7c40bc810303b5 0x5541c2812507fe 0x452092c12b031a 0x62c13541f583b6) (w 0x47408a418b84ae 0x442103c12b070a 0x81c0078423023a 0x4ac18d80d50046)) (q (w 0xdf41864207870a 0x6c0aa8311062a 0x5e408c8125031a 0x5e6095820702aa) (w 0x6ec18580b505a5 0x3dc0b24207836e 0x97c00d83fb0226 0x2f41868125062a))) (q (q (w 0x5540c6831102f2 0x522092c12b070a 0x4ac0bc8125021a 0xde41714125870a) (w 0x4b409281528293 0xe1406d82d2824b 0x7c40928155037a 0xb740dd8362825b)) (q (w 0x6360e8821a82f3 0x86e01d80390631 0xc12111c4090611 0x36c16981bb045e) (w 0x55409683850616 0x442096c1f1024a 0x10fc1ce423581d2 0x45408980b901f6)))) (q (q (q (w 0x55408e8425050a 0x8de09581f1070a 0x6cc0cd81990851 0x3ec074817d0632) (w 0x8dc06780bb01ee 0x47414281150226 0xe14095812503e2 0x84418a419982aa)) (q (w 0xa2c12e821184be 0x49409680d90256 0x4ac05e830d02aa 0xc4a11bc15503e2) (w 0x8dc08880eb0812 0xc24183819900a6 0x55408e801b0462 0x5220ccc3850256))) (q (q (w 0x36c169801b00c2 0xe140aa812503e2 0xbc0d841498256 0x3a418c806b077a) (w 0x4440be801701d6 0x2f412b84250732 0x4ac0aa81f1023a 0x844186402f870a)) (q (w 0xc14095812d005e 0xa2c12e81550332 0xbe092812d01b2 0x19c03581e502f5) (w 0x3a407c80b30482 0x59c00b80eb01f6 0x62c1cc81890222 0x2f40ae831b084a)))))) (q (q (q (q (q (w 0xa14055812b023a 0xe1409281f1005e 0x5761e0830c81f3 0x49409680d901f2) (w 0x57207cc155062a 0x49406c812b017a 0x55418a812d03e2 0x8f4049816682bb)) (q (w 0x4ac08e812d0036 0x3dc1c281550616 0x4ac08e815d0222 0x84a00dc38501f2) (w 0x63c036830b0292 0x64415981b50486 0x33c05e80cb03b6 0x7640b381130222))) (q (q (w 0x474142801b005e 0x4ac0aa812503e2 0x1084160402f870a 0x36400d802f01f6) (w 0x4ac092811d025a 0xecc1cc401b870a 0x6c1d58384805f 0x6e0aa812503e2)) (q (w 0x47407cc1390729 0xbfa092c01b05fe 0x822095c01b01f2 0xecc03c412d84ba) (w 0x6c17f811901fe 0xc5416282e30406 0xb3a0a4c4370252 0x5760af80ff047e)))) (q (q (q (w 0x49609581250292 0xbfc09280dd0855 0x1dc1ef41258036 0x110a095c3310656) (w 0x1c20a4c0dd058a 0x1c606e816b023a 0x8320b5c1950039 0x5241eb417b823a)) (q (w 0x90404180b68313 0x3fc14c82cf0746 0x403f83a2831f 0x82421b80af0006) (w 0x35401a818f04ba 0xcdc08c82e500e2 0xe540c480dd0252 0x4940ac83d70272))) (q (q (w 0x63e0ae8394806b 0xcb417981590255 0xd9416a412b82b2 0x63c196812b015a) (w 0xd400880d30186 0xcdc17280710126 0xe540c480dd0252 0x4940ac83d70272)) (q (w 0xa640e081be8023 0x5dc0c281b2806b 0x2b60008269051a 0x2b414c80350415) (w 0x640618295031e 0xec06a80d3017e 0x4a407f8011064e 0x3740028139072a))))) (q (q (q (q (w 0xf5c092807102b2 0x70c05b40118312 0x6ac0164019838a 0x10e01b8042805b) (w 0xb4021815d016d 0x6414c829702d6 0x30406e818900e2 0xf5c09c83950022)) (q (w 0x4b419640ad824a 0xcdc05680af006a 0xe5407f81290232 0xb9403880dd0272) (w 0x2409281590312 0x441eb80c1070e 0xca41ee83c8806b 0xe8c03a822d0656))) (q (q (w 0xe5407f804f066a 0x441c383d70272 0xcda056c12502b2 0x56408c81290412) (w 0x2b419680f904ba 0x5640c482e507ae 0x40406a40ad824a 0x2d4120803d059e)) (q (w 0x2b414c813d0256 0x3041c3807101ba 0xd4193801107ae 0xe5201ac12502b2) (w 0xd409d807b0746 0x441eb80c1070e 0xf5c0108134806b 0xe1c03d83f681f3)))) (q (q (q (w 0x441eb813b01f2 0x2da07cc0dd01a6 0xfda01bc037045e 0x34c1eb80218042) (w 0xa62080c0dd006a 0x40401e803f015a 0xd406980f9006e 0x624092807101ba)) (q (w 0x4e402640358022 0x840694037870e 0xf5c01a80c301ba 0x4401a80c3006e) (w 0x860bd801187ae 0xc6201ac0470265 0x31c068803782b6 0x55c08e8153073e))) (q (q (w 0x4e41ea839e807b 0xde01b831c807f 0x54033803d007d 0x47408980350222) (w 0x54c054813902ae 0x1104083403d8042 0x5401b803d00d2 0x2a40898111006a)) (q (w 0x4740a9813902ce 0x44a010c02102ae 0xc03f403d80c2 0xe7c06581648007) (w 0x564179403f8272 0x564195406185e2 0x9c03f40718612 0xc12013c04d026a)))))))) (q (q (q (q (q (q (q (w 0xb5203fc32702b2 0x10e410381bb02b2 0x52c010833307ae 0xc340ac832e8153) (w 0x31e061819c815b 0x6dc05480b5086d 0x8419983d70872 0x39c09b40a98296)) (q (w 0x3e6078813081a3 0x3c41fc80150225 0x4960e382388203 0x4ae07381210221) (w 0x10ec18c80470745 0x534060814b077e 0xc1a096c01b05fe 0x18c18a8053079a))) (q (q (w 0xc640be812b0802 0x6c17f801304b6 0x88a009c2c505c6 0x18c02983070402) (w 0xc4c16282e30802 0x4b400d82ff0296 0x7a41844139862a 0x1e4188413b860a)) (q (w 0x6c17f82bb04be 0x3fc18a82c50232 0x5741c0830c82bb 0x30c14d806b0296) (w 0x5ae0a6801b05fe 0x5ee18a81190765 0x2f412580ff0541 0x30c0a580f1025a)))) (q (q (q (w 0x4b600d82ff029a 0x52c090817b02d5 0x5ac101843082d7 0xb141718121062a) (w 0x4ac17f416b8296 0x86c09d412b8036 0x4ac18a81390402 0x52c06a8013061a)) (q (w 0x1ac16282e30182 0x6c17f80c30536 0x4e0b58307029a 0xc54100817b02b9) (w 0x4c05e830d0242 0xb14171814d0296 0x4b4189816b060e 0x53409881170196))) (q (q (w 0x4e00d82ff023a 0x4b600d80e705fd 0xbfc03c828f0599 0x9940ae40798036) (w 0x804035825b061a 0x4e616282e3062a 0x1e409c83e70545 0xc5418380d50402)) (q (w 0x3fc039800f002e 0x14c08683190256 0x4c06080c3008e 0x3f409681310266) (w 0x6c17f811d029a 0x107a009c2c505c6 0x44061807981fe 0x52c21c815f02ae))))) (q (q (q (q (w 0x104400d82ff0026 0x962009c01b05fe 0xada095c24b0306 0x4409e841f054e) (w 0x52c0ab801b05fe 0x4e40c5830c8273 0x32c18a82fd0236 0x4f420f82af00d6)) (q (w 0x52c00984430022 0x55c00d82ff0186 0x4e6065818a8237 0x4f420f82af00d6) (w 0x6c17f84430186 0x52c0ab80110026 0x4ec1e080ac8277 0xb8c0598437037a))) (q (q (w 0x4419984390236 0x110c06d82d301b2 0x52c009801b05fe 0x10e208dc31502ae) (w 0x4f40fb82cf047e 0x4ee0a5801b05fe 0x10dc1e182b50431 0x9e4123829d0276)) (q (w 0x3b40418313004e 0x4c4167841f01ca 0xc5408d81f7026a 0x10e404980110666) (w 0x110c06d82d3027a 0x52c009801b05fe 0x105421b40e582ae 0x107c10e80c30276)))) (q (q (q (w 0xb4c07282b106e6 0x24c09e844301b6 0x55c21c80110666 0x4c00d82ff0296) (w 0xbfc098812d0023 0x9e414140e58036 0xbfc0a080e48237 0x11c08940e58036)) (q (w 0x50417f412d826e 0x11c18c41358036 0x4bc0888113002a 0x4c00d82ff004a) (w 0x44a009c0e50022 0x2f408840e580c6 0x4c09a81328277 0x44073801b05fe))) (q (q (w 0x4ca008c01b05fe 0x101c1dc40138282 0x57615482c0826b 0xb320afc13d0261) (w 0x154175416b827a 0x15c19f405580b6 0xca202dc2e705fe 0x15602a82e500ae)) (q (w 0x40c22080350015 0x3fc0888113002a 0x53c008401581f6 0x53e0ad801080af) (w 0x5ee073803f0221 0x5f605a80db02d1 0xc7c0bdc11d02f5 0x15c0a7807f069a)))))) (q (q (q (q (q (w 0xa8a03fc01b067a 0x83c161414f81e2 0x3dc07a8394830b 0x62615482ce81eb) (w 0x10120c5c055060d 0x8c21e418f81fe 0x6240c983ee8047 0x107a0aec39102ba)) (q (w 0x3f408841898562 0xac04540f781ee 0x1405d80228057 0x64606082748047) (w 0x35a068c07d01a1 0x6dc16f403b8076 0x4ca0cac1b905b6 0x84a044c0890106))) (q (q (w 0xb0c16081df0326 0x15402c82e28327 0x54166405983ce 0x65411d40158282) (w 0x5b60b681f88333 0xf820d5c0e707e1 0x400141b181da 0x47c075803c8003)) (q (w 0xe4c13b800a8007 0x1c004835e823f 0x26e04d82f6836b 0x5920dbc145083d) (w 0x17400541b981c6 0x107a0ddc11304ee 0x840a641bd855e 0x5140b380b10372)))) (q (q (q (w 0x2c60a681570246 0x2da091c193059d 0x3860b3816501c2 0x10320c9c2030691) (w 0x64c17341b98242 0x17602e83c68327 0x16203fc22f00fd 0x12401a40598212)) (q (w 0x1260738134806b 0xd0a01fc11d007d 0xf0c1a1410982aa 0x4d600d834705ae) (w 0x55619f81fd0685 0xdb20a3c11d028d 0x6fe1b8836903fa 0x4d20aac1550691))) (q (q (w 0x3bc072413581b6 0x24023805081cb 0x32c098405180ce 0x10ec02841318222) (w 0x70e204835a8383 0x71600d80570671 0xd3c17482c50079 0xc020e3c1fd0406)) (q (w 0x74c151409b8136 0x766031840083a7 0x26c05380a305e1 0xd441ed834c8137) (w 0xcc20c40a786ae 0x77e07d841683b7 0x74a0f2c3e50699 0x1640c541d3855a))))) (q (q (q (q (w 0xba404a830080b3 0x27c170409585ee 0x62e0d28396813f 0xc2a04fc099013d) (w 0x26c1a982f90132 0x6a41f9822a8133 0xeb2014c0290492 0x294178409b82ee)) (q (w 0x25604a809f05c6 0xd0410e81c905fd 0x6c17a8345067a 0x2960c8837a813f) (w 0x1f40d2c07b0015 0x100c01281a480fb 0x2fc12d41c981f2 0x69405241838306))) (q (q (w 0x78c0a740a58322 0x774155419183ba 0x7761fe8346834b 0x78e11580ed03a5) (w 0x6f2014c22d0051 0x2fc0c1812b04c2 0x682052c143014a 0x57a052c0a50496)) (q (w 0x78a05fc13d07b2 0x4f407081630316 0x5a406e81b081c3 0x6f4116813d01c2) (w 0x3861eb814b027a 0x38405881490379 0x3861eb814b027a 0xf5c07080a507dd)))) (q (q (q (w 0xf5c0a5813d0362 0x386076815e814b 0xd40b6412b8186 0x2fc10a800103aa) (w 0x3b409e81d30266 0x4ac058822d0136 0x2941eb814b0052 0x684139818e8053)) (q (w 0x57c04481670163 0x29401480ed027a 0x109a014c3d70296 0x8b415481a50282) (w 0xa0a052c02907ae 0xaa410282bf04c6 0x78413984108257 0xfbc114815d0256))) (q (q (w 0x89c11282cb0286 0xf5c01480a50452 0x60413783b08053 0x92c1fa40a58396) (w 0xbfc0d782d7014a 0x28c0ee8343068a 0xd140cb833905fe 0x27c11283ef0686)) (q (w 0x6c10e8341067a 0x9407c409f8052 0x6a400a40258806 0x64411680158456) (w 0x322051c029013e 0x72407c802500e6 0x27c07880a30286 0x64400a40258052))))))) (q (q (q (q (q (q (w 0x40200ac22d0052 0x50c0e480f90162 0xa401281c5002a 0xb9c0c980a0804b) (w 0x8b41a182ff0006 0xe00d8029043a 0x3c400a8089033d 0xe01480250006)) (q (w 0x4841c8806f0225 0x5615480f1029e 0x8140d481450839 0xaa400a81c505f6) (w 0xe1a001c0290006 0x1c004833b054a 0xc0b9800502e2 0x18c00540038036))) (q (q (w 0x44a003c11700e6 0xbf2004c0e70822 0x2da00ac05500b2 0x39c08b4025807a) (w 0x10604280408053 0x7bc0d6808f014d 0x1560bf826d0602 0x1660e7814f06b5)) (q (w 0x44c16283c505d1 0x102c1a84063843e 0x52c07f83b906b6 0xce40a683750496) (w 0xc0416282e90036 0x804090835c80df 0xba40a5806f00e7 0x484072406f858a)))) (q (q (q (w 0xd2c0a680bb0016 0x21600d83390296 0xd740e3822d06a5 0x2ec00580ef010a) (w 0xce40a5834b029a 0x3bc00940858036 0xd2c0a680bb0016 0x4e00d83390296)) (q (w 0x25411683d106a5 0x1ec162835105ee 0x2c042801301ca 0x2ec00d83390696) (w 0x4fa009c14b029a 0xd2c01480bb00fa 0x52c0a6801b0672 0xce4060801280fb))) (q (q (w 0x39c219814d0036 0x4e0a5801b0672 0x3c1c180f7071d 0x7640a6800901ae) (w 0x6c19c814b0026 0x3040738006810b 0xce41a58013010a 0x1e0a5814d0036)) (q (w 0x7fc081814f0385 0x12c0dd82e900a2 0x43402980bb069e 0xd4c1a88007021e) (w 0x5341a5801b0672 0x16410b40138296 0x12e00d83390812 0x12c0fd81fd0775))))) (q (q (q (q (w 0x34409b82f700ea 0x43c00980c10882 0x6c19c8053021a 0xd4c1a88007069e) (w 0x22009c14b029a 0x53400d83390182 0x3bc03140098296 0xbdc04c80090016)) (q (w 0xd2c05d801300fa 0x52c0a6801b0672 0xd4c1a88007069e 0xec01c800a8013) (w 0x7440ff81ea8027 0x3c41bb835b05d2 0xce41a5810b0846 0xd3c0a5814d0036))) (q (q (w 0xd7201dc053000e 0x1bc09083990766 0x52c014800f002e 0x46400d8339029a) (w 0x12c07b80508097 0x44416282e903fe 0xd44003834f0076 0xce40a6814b0052)) (q (w 0x8cc004838d0036 0x53400d8339000e 0x11c09b400786a6 0xe8404a400981de) (w 0x252014c3a3027e 0xa403d80470356 0xce41a580c10016 0xa60a5814d0036)))) (q (q (q (w 0x104409d81e503d9 0x53400d833901ce 0x8b41a7822f0296 0xa4180808d000e) (w 0x2ac02082448077 0xb641cc80df0102 0x5c006809d00de 0xba404a81c1001e)) (q (w 0xc8c08b81330242 0x2ec07380f704ee 0xc0400d83390076 0x8b41a7814b029a) (w 0xba2006c093000e 0x52c01dc2c500e6 0x34003822d069e 0xe0c077812c8083))) (q (q (w 0x8c01480d30066 0x53400d83390082 0x50409840238296 0x6c19c814b01ce) (w 0x52c01d814d0046 0x34003822d069e 0xe0c01480d0801b 0xbdc16283a106ee)) (q (w 0xb6404e809705d2 0xc0400d8339001a 0x242006c14b029a 0xbdc03b81ab00a6) (w 0xddc1c180c101a2 0xc0400d83390742 0x341a8814b029a 0x9dc0a08050801b)))))) (q (q (q (q (q (w 0x6c19c80e70226 0x1c116814b029a 0x9441ac400d801a 0x40c06081db030a) (w 0xd2c08f800b00ce 0x9dc089801b0672 0x7941aa81110172 0x8b40a6814b0276)) (q (w 0xe6a011c007045e 0xd5c12580550092 0x8c00480470186 0x39c09d811306aa) (w 0xce4006803105b2 0x52c0a683010036 0xd44116834f00fe 0x6341ad4009800e))) (q (q (w 0xd4400d8339009e 0x1c116834f00ea 0x5c017806e801b 0xe0c05d8117001e) (w 0xd5c1008197001a 0xe8c06180c106ba 0x104407e812101fe 0x53400d833901ce)) (q (w 0x8b41a7807f0296 0xba408c800706a2 0x1e02b8009058a 0x51a004c0b501c5) (w 0x25c1f5400d815e 0x8b4110805a801f 0xb5c05a819e802f 0x3417a8017001e)))) (q (q (q (w 0x4400d83d70682 0xfc11a400f80fe 0x3c07380bf023a 0x541f4400d801a) (w 0x2bc059803105e6 0x10e416a80710126 0x8b409e817d001a 0x3c03f801102b2)) (q (w 0x110c0048166801b 0x4f40ab8021023a 0xb32004c00f001a 0x75a006c14103ee) (w 0x3e1da82a3009e 0x5e00d84390641 0x8e0cd80c504f1 0xdb2014c1590021))) (q (q (w 0xda017c19502f2 0x9dc0898393006a 0x4740bd813d01ce 0x64c01e81548067) (w 0x3ec00d8033026a 0x63c0a88093072a 0xa01ac2cd033e 0x51401a40038462)) (q (w 0x17c0328124806b 0x8740cf81150126 0xde08e811103be 0x2c1de80390331) (w 0x54406d8093006e 0x3ec0db819f046a 0x77c10e8145072a 0xd8201bc11d0222))))) (q (q (q (q (w 0x1418d81b5050e 0x4741ca827b006e 0x54406c8035028a 0x5bc0ba811a800b) (w 0xb24015403782e6 0x2dc0238045020e 0x2c074805d0226 0x61c0ca82888017)) (q (w 0x3640bb81a70346 0x33c05e80bb01b6 0x54400280cb006e 0x51413d811d072a) (w 0x22c012402b806a 0xe9c0118233003e 0xabc082824d04f2 0x1a405b401f859e))) (q (q (w 0x7c1648107010e 0x8c0cc401f8226 0x3ac0ef824d043a 0x24c0158283003e) (w 0x32c01b800b017a 0x36c00280bb072a 0x5140cf811d02a2 0x6c1a34005806a)) (q (w 0x51408e8395000a 0x6c1a440058066 0x422002c0050066 0x12005c30b0066) (w 0x44c07a80fb03ea 0x2a00fc11d0016 0x1b40914005800a 0x140dc82b103e6)))) (q (q (q (w 0x54400f811d02c2 0xcc0a94005833e 0x8bc002400b800a 0x77c0418026800b) (w 0x7e09e815f07ee 0x4a417282b9066d 0x3340b28119058a 0xb541c483c28047)) (q (w 0xcb406a80db0312 0x107c153802301e6 0x4f401083330186 0xc8400380170126) (w 0x5e19682310036 0x1d419a821d0791 0x57c1fb80ed03be 0x8c41958329002e))) (q (q (w 0xc5c190832700fe 0x1c0ad81590036 0xcc00340178022 0x1419e4023802e) (w 0x1c00b802302a6 0x8400340058036 0x1200dc333002f 0x4f400740218152)) (q (w 0x2e004800a801f 0x592011c3af000d 0xf5a012c2d1076e 0xabc01140278016) (w 0x3fc1f640038006 0x4e00980d68047 0x9e2004c009000d 0xae061817302de))))))))) (q (q (q (q (q (w 0x12004c0090465 0xa419a4033835a 0x10ba01ac0070016 0x7e0618435003e) (w 0x1a01ac0030069 0x7402140378016 0xe600b8078803b 0xe8c09782af001d)) (q (w 0x4f40b2819d0006 0xb5401883268007 0xc940ac8302801f 0x10b2001c0030016) (w 0xc06e80e1055e 0x26c0e64003827a 0x33c12981b3045e 0x93401580c30026))) (q (q (w 0xc61e182d48027 0x7c13880130011 0x106c0618083009a 0x5ac1da841f04fe) (w 0x10bc06d8003027a 0xff421b400381ba 0x24c00580050036 0xc421b4013843a)) (q (w 0x6fa018c01b0052 0xbc0098031004a 0x58c04980db0016 0x37409e82b1085e) (w 0x3c1f440038006 0xa4008806100e2 0xc05780b3002a 0x10bc04980db0016)))) (q (q (q (w 0x72001c03301ba 0xb405b80010032 0xe8c01180830136 0x4f40b2812702d2) (w 0x30c03c80c1031e 0x4f400181650822 0x55a000c009045e 0x600080038016)) (q (w 0x1032007c1450311 0x2c19b4011840a 0x42009c029000e 0x3c222800104fe) (w 0xa6c03540018252 0x5614d824c8023 0x31a00cc00b0159 0x9ec144401d8056))) (q (q (w 0xd40d680088047 0xdc00d4005800a 0x6e09e80388013 0x2007c017001d) (w 0x9c00780170056 0xa2a000c00b02ae 0x97c00d844301b2 0x5c00a8019003e)) (q (w 0x4c00580210012 0x3e00080270006 0x107c221813903ed 0x4f400b80110036) (w 0x9c001800f0002 0x364011800c8003 0x84000801d0186 0x9c09e80030012))))) (w 0x380050016 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872411 : (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) p1872411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h136
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2233,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z671,(R u126 Z2793 126),Z671,Z671⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z3966 u79 79),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,Z1780⟩,⟨⟨(R u65 Z231 65),(R u126 Z2367 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z784,(R (R Z2960 u123 123) u125 125),Z784,Z784⟩,⟨(R u90 Z1424 90),Z4034,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u98 Z1936 98)⟩,⟨⟨Z401,Z2476,Z401,Z401⟩,⟨Z1063,(R (R Z3119 u123 123) u128 128),Z1063,Z1063⟩,⟨(R u126 (R u90 Z1533 90) 126),(R Z4055 u109 109),(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,Z2043⟩,⟨⟨Z548,Z2679,Z548,Z548⟩,⟨Z1228,Z3918,Z1228,Z1228⟩,⟨Z1646,Z4096,Z1646,Z1646⟩,(R u98 Z2157 98)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2261,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z713,(R (R (R Z2883 u55 55) u64 64) u184 184),Z713,Z713⟩,⟨Z1341,(R (R Z3971 u79 79) u109 109),Z1341,Z1341⟩,(R u98 Z1826 98)⟩,⟨⟨(R u65 Z239 65),(R u126 Z2375 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z795,(R u126 Z2992 126),Z795,Z795⟩,⟨(R u90 Z1433 90),Z4039,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u98 Z1948 98)⟩,⟨⟨(R u65 Z446 65),Z2525,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u126 Z3220 126),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z4063,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2054⟩,⟨⟨Z592,(R (R Z2697 u84 84) u114 114),Z592,Z592⟩,⟨(R u90 Z1264 90),Z3925,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4120,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R (R (R Z2191 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2269,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z746 u47 47) u143 143),Z2904,(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3977 u79 79),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z1837 98)⟩,⟨⟨Z309,(R u127 (R u111 Z2425 111) 127),Z309,Z309⟩,⟨Z820,(R u126 (R u90 Z3004 90) 126),Z820,Z820⟩,⟨(R (R Z1495 u95 95) u125 125),Z4045,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z2619 u55 55) u59 59) u179 179),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z4069 u109 109),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2076⟩,⟨⟨Z615,Z2732,Z615,Z615⟩,⟨Z1274,(R Z3940 u79 79),Z1274,Z1274⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4163,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2200⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z2300 u47 47) u61 61) u173 173),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z780,(R (R Z2910 u119 119) u128 128),Z780,Z780⟩,⟨Z1394,Z4018,Z1394,Z1394⟩,Z1882⟩,⟨⟨Z342,(R (R (R Z2458 u47 47) u64 64) u176 176),Z342,Z342⟩,⟨Z917,(R (R (R Z3094 u59 59) u64 64) u188 188),Z917,Z917⟩,⟨(R u90 Z1527 90),Z4050,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2020⟩,⟨⟨Z522,(R (R Z2645 u119 119) u123 123),Z522,Z522⟩,⟨Z1182,Z3903,Z1182,Z1182⟩,⟨(R u63 (R u31 Z1572 31) 63),Z4075,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,(R Z2115 u109 109)⟩,⟨⟨Z628,(R (R Z2752 u119 119) u125 125),Z628,Z628⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3952,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u98 Z1736 98),(R Z2220 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z701,(R (R Z2802 u86 86) u114 114),Z701,Z701⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z3968 u79 79),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,Z1792⟩,⟨⟨(R u65 Z232 65),(R u126 Z2369 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z787,(R (R Z2961 u123 123) u125 125),Z787,Z787⟩,⟨Z1426,Z4035,Z1426,Z1426⟩,(R u98 Z1937 98)⟩,⟨⟨Z402,Z2479,Z402,Z402⟩,⟨Z1064,(R (R Z3120 u123 123) u128 128),Z1064,Z1064⟩,⟨(R u126 Z1536 126),Z4056,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2045⟩,⟨⟨Z554,Z2690,Z554,Z554⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z3919 u79 79),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1649,Z4105,Z1649,Z1649⟩,(R u98 Z2160 98)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2265,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z722,(R (R (R Z2884 u55 55) u64 64) u184 184),Z722,Z722⟩,⟨Z1370,(R Z3972 u79 79),Z1370,Z1370⟩,(R u98 Z1828 98)⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z2377 u109 109),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z796,(R u90 Z2995 90),Z796,Z796⟩,⟨(R u90 Z1436 90),(R Z4040 u109 109),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u98 Z1950 98)⟩,⟨⟨(R u65 Z447 65),(R (R Z2537 u81 81) u114 114),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1156,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1156,Z1156⟩,⟨(R u63 (R u31 Z1560 31) 63),Z4066,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2056⟩,⟨⟨Z596,(R (R Z2699 u84 84) u114 114),Z596,Z596⟩,⟨(R u90 Z1265 90),Z3929,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4122,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R (R (R Z2193 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2271,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z777,(R (R Z2906 u119 119) u128 128),Z777,Z777⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3978 u79 79),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z1839 98)⟩,⟨⟨Z329,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z329,Z329⟩,⟨Z822,(R u90 Z3007 90),Z822,Z822⟩,⟨(R (R Z1496 u95 95) u125 125),Z4046,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R Z2007 u119 119)⟩,⟨⟨Z512,Z2636,Z512,Z512⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3897 u79 79),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z4070,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,Z2093⟩,⟨⟨Z617,Z2733,Z617,Z617⟩,⟨Z1280,Z3944,Z1280,Z1280⟩,(R u98 (R u65 Z1695 65) 98),(R u111 Z2203 111)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z2302 u47 47) u61 61) u173 173),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z781,Z2912,Z781,Z781⟩,⟨Z1404,Z4019,Z1404,Z1404⟩,Z1894⟩,⟨⟨Z345,(R (R (R Z2459 u47 47) u64 64) u176 176),Z345,Z345⟩,⟨Z960,(R (R (R Z3096 u59 59) u64 64) u188 188),Z960,Z960⟩,⟨Z1529,Z4052,Z1529,Z1529⟩,Z2021⟩,⟨⟨Z531,(R (R Z2646 u119 119) u123 123),Z531,Z531⟩,⟨Z1216,Z3906,Z1216,Z1216⟩,⟨(R u63 (R u31 Z1573 31) 63),Z4076,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,(R u98 Z2145 98)⟩,⟨⟨Z650,Z2753,Z650,Z650⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z3963 u79 79),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z706,Z2859,Z706,Z706⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z3969 u79 79),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,Z1795⟩,⟨⟨(R u65 Z237 65),(R u126 Z2371 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z789,(R (R Z2964 u123 123) u125 125),Z789,Z789⟩,⟨Z1427,Z4037,Z1427,Z1427⟩,(R u98 Z1942 98)⟩,⟨⟨(R u65 Z434 65),(R Z2487 u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1065,(R Z3121 u123 123),Z1065,Z1065⟩,⟨(R u126 (R u90 Z1539 90) 126),Z4060,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,Z2047⟩,⟨⟨Z558,(R (R Z2695 u84 84) u114 114),Z558,Z558⟩,⟨Z1235,Z3923,Z1235,Z1235⟩,⟨(R (R Z1654 u95 95) u128 128),Z4110,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2166⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2266,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u31 Z730 31),Z2897,(R u31 Z730 31),(R u31 Z730 31)⟩,⟨Z1375,(R Z3975 u79 79),Z1375,Z1375⟩,(R u98 Z1829 98)⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u127 (R u111 Z2414 111) 127),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z817,(R u126 Z2997 126),Z817,Z817⟩,⟨Z1447,Z4041,Z1447,Z1447⟩,Z1958⟩,⟨⟨(R u65 Z449 65),(R (R Z2538 u81 81) u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1158,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1158,Z1158⟩,⟨(R u63 (R u31 Z1562 31) 63),Z4067,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,Z2063⟩,⟨⟨Z598,Z2700,Z598,Z598⟩,⟨(R u90 Z1268 90),Z3931,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4137,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2275,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z778,(R (R Z2907 u119 119) u128 128),Z778,Z778⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3979 u79 79),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u98 Z1841 98)⟩,⟨⟨Z332,Z2435,Z332,Z332⟩,⟨Z823,Z3085,Z823,Z823⟩,⟨(R (R Z1497 u95 95) u125 125),Z4047,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2011⟩,⟨⟨Z518,(R (R Z2641 u119 119) u123 123),Z518,Z518⟩,⟨(R (R Z1180 u95 95) u119 119),Z3901,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z4073,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2106⟩,⟨⟨Z618,(R (R Z2747 u119 119) u125 125),Z618,Z618⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3945,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u98 Z1731 98),Z2205⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z2329,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z782,(R (R (R Z2934 u59 59) u61 61) u185 185),Z782,Z782⟩,⟨(R u90 Z1421 90),Z4021,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z1900 u109 109)⟩,⟨⟨(R Z348 u79 79),(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z961,Z3117,Z961,Z961⟩,⟨(R u126 Z1530 126),Z4053,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2031⟩,⟨⟨Z541,Z2647,Z541,Z541⟩,⟨Z1217,Z3909,Z1217,Z1217⟩,⟨Z1643,Z4077,Z1643,Z1643⟩,(R u98 Z2148 98)⟩,⟨⟨Z652,(R u126 Z2781 126),Z652,Z652⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z3964 u79 79),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,Z1746,Z2229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z2257,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z710,(R (R (R Z2881 u55 55) u64 64) u184 184),Z710,Z710⟩,⟨(R u90 Z1337 90),(R Z3970 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,Z1796⟩,⟨⟨(R u65 Z238 65),(R u126 Z2374 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z793,Z2965,Z793,Z793⟩,⟨(R u90 Z1432 90),Z4038,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u98 Z1943 98)⟩,⟨⟨(R u65 Z443 65),Z2488,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1069,(R (R Z3122 u123 123) u128 128),Z1069,Z1069⟩,⟨(R u126 Z1542 126),Z4061,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2051⟩,⟨⟨(R Z560 u79 79),(R (R Z2696 u84 84) u114 114),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u90 Z1262 90),Z3924,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4115,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2170⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2268,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u31 Z736 31),Z2898,(R u31 Z736 31),(R u31 Z736 31)⟩,⟨Z1381,(R Z3976 u79 79),Z1381,Z1381⟩,(R u98 Z1836 98)⟩,⟨⟨Z300,(R u127 (R u111 Z2416 111) 127),Z300,Z300⟩,⟨Z819,(R u126 (R u90 Z2998 90) 126),Z819,Z819⟩,⟨Z1490,Z4044,Z1490,Z1490⟩,(R (R (R Z1982 u47 47) u55 55) u167 167)⟩,⟨⟨(R u65 Z450 65),(R (R Z2539 u81 81) u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1161,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1161,Z1161⟩,⟨(R u63 (R u31 Z1563 31) 63),Z4068,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2064⟩,⟨⟨Z614,(R (R (R Z2721 u55 55) u61 61) u181 181),Z614,Z614⟩,⟨Z1273,Z3938,Z1273,Z1273⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4139,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R (R Z2196 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z2299 u47 47) u61 61) u173 173),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z779,(R (R Z2909 u119 119) u128 128),Z779,Z779⟩,⟨(R (R Z1393 u95 95) u123 123),Z4017,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z1866⟩,⟨⟨Z336,(R (R (R Z2456 u47 47) u64 64) u176 176),Z336,Z336⟩,⟨(R Z825 u79 79),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4048,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2019⟩,⟨⟨Z519,(R (R Z2642 u119 119) u123 123),Z519,Z519⟩,⟨(R (R Z1181 u95 95) u119 119),Z3902,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z4074,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,(R Z2112 u109 109)⟩,⟨⟨Z622,(R (R Z2748 u119 119) u125 125),Z622,Z622⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3946,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R u98 Z1735 98),Z2211⟩⟩,⟨⟨⟨(R u65 Z227 65),Z2333,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z783,(R (R Z2959 u123 123) u125 125),Z783,Z783⟩,⟨(R u90 Z1423 90),Z4022,(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R Z1903 u109 109)⟩,⟨⟨Z388,(R u111 Z2465 111),Z388,Z388⟩,⟨Z962,(R (R Z3118 u123 123) u128 128),Z962,Z962⟩,⟨(R u90 Z1532 90),Z4054,(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2040⟩,⟨⟨Z546,Z2652,Z546,Z546⟩,⟨Z1218,Z3914,Z1218,Z1218⟩,⟨Z1644,Z4092,Z1644,Z1644⟩,(R u98 Z2154 98)⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R u126 Z2787 126),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z3965 u79 79),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,Z1763,Z2230⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872411 ok1872411)

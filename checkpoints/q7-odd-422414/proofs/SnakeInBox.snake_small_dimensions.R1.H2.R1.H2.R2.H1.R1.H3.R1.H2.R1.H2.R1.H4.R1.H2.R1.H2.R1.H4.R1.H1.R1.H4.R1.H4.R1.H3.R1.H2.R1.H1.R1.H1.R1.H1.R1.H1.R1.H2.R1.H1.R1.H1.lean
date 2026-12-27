import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2370751 : Store4 := (node (node (node (node (node (lf 155655) (lf 92487031301390908245950482) (lf 121510263619740) (lf 737310)) (node (lf 927837190347636870) (lf 139100905906333) (lf 130307900334251) (lf 12885688384)) (node (lf 1286173) (lf 15638143177) (lf 8389615707) (lf 136355146301546)) (node (lf 127005875298439) (lf 1089988771729391762) (lf 3285391) (lf 127005875298439))) (node (node (lf 11208351879) (lf 1499191) (lf 53332287299617) (lf 1335386)) (node (lf 14161207443) (lf 576496490592469024) (lf 1067481769849749676) (lf 16643981379)) (node (lf 18144022437905) (lf 6241787981) (lf 139104597410012) (lf 18144022437905)) (node (lf 58827831894059) (lf 423386749323493398) (lf 9664462864) (lf 58827831894059))) (node (node (lf 13624254603) (lf 16711606441) (lf 1941733) (lf 138550143057966)) (node (lf 30238650327047) (lf 1679561) (lf 134706483716307) (lf 14362214486)) (node (lf 106113677893777) (lf 423381800648753166) (lf 8658034785) (lf 106113677893777)) (node (lf 12684992653) (lf 66526426882073) (lf 10201284632) (lf 12684992653))) (node (node (lf 25840603766799) (lf 67623924949035) (lf 1071983720075411622) (lf 13825065018)) (node (lf 10805780631) (lf 118211393151111) (lf 134706483601589) (lf 16241279072)) (node (lf 1482921) (lf 53331750412305) (lf 3162419) (lf 1482921)) (node (lf 62125695688721) (lf 67626206978123) (lf 10469720092) (lf 62125695688721)))) (node (node (node (lf 1335431) (lf 133602945163411) (lf 6510338139) (lf 15704342558)) (node (lf 114910844559501) (lf 4362592311) (lf 1071986469458690250) (lf 12885819456)) (node (lf 121508719730829) (lf 1663051) (lf 8255332411) (lf 16912449648)) (node (lf 3288670247) (lf 7852466261) (lf 3187075) (lf 3288670247))) (node (node (lf 13356032135) (lf 12282388647) (lf 4722803383716721328160) (lf 16241680498)) (node (lf 7748434236364146507923) (lf 581699) (lf 16040943791) (lf 13825163342)) (node (lf 53328528793617) (lf 15906480331) (lf 1056891) (lf 53328528793617)) (node (lf 129204361715851) (lf 122609976631447) (lf 136349106503696) (lf 129204361715851))) (node (node (lf 11476885643) (lf 16711590041) (lf 57181517660230) (lf 113261912113206)) (node (lf 118207768879239) (lf 1876173) (lf 134156727894226) (lf 827482)) (node (lf 105563922038928) (lf 113813078204559) (lf 8657838145) (lf 105563922038928)) (node (lf 1433647) (lf 136903762043093) (lf 128653061865496) (lf 1433647))) (node (node (lf 25840603750407) (lf 1548349) (lf 136904835915945) (lf 827450)) (node (lf 14563877013) (lf 8486430125394151096454) (lf 9150688575524852891828) (lf 917605)) (node (lf 1876149) (lf 114912858316945) (lf 3350935) (lf 1876149)) (node (lf 106114751783085) (lf 4501428942383386017818) (lf 10469900316) (lf 106114751783085)))) (node (node (node (lf 1597579) (lf 4094074931) (lf 6376087639) (lf 16912449566)) (node (lf 7674638247921714299016) (lf 4228341807) (lf 1071985919098699946) (lf 737347)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 2072701) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 16443416787) (lf 9663922192) (lf 15637749927))) (node (node (lf 92919001391241) (lf 100617260679318) (lf 133606435250403) (lf 16912769148)) (node (lf 86321931657363) (lf 1630403) (lf 1076488969238724782) (lf 128656685744206)) (node (lf 53328528777233) (lf 15906611405) (lf 70376932229182) (lf 53328528777233)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 10939990040) (lf 4094042157))) (node (node (lf 86321394720907) (lf 16711491737) (lf 128108608643239) (lf 128655075131446)) (node (lf 819738705199775878) (lf 56630151028807) (lf 2007157) (lf 917594)) (node (lf 1368227) (lf 8781587041621250719886) (lf 3350935) (lf 1368227)) (node (lf 279249018239107086) (lf 136903762043033) (lf 10469228572) (lf 279249018239107086))) (node (node (lf 96216999387271) (lf 68723570860061) (lf 1117020815994978472) (lf 917562)) (node (lf 50029859676187) (lf 7047028745) (lf 70376865300568) (lf 16644874360)) (node (lf 88859811120682653817520134) (lf 114912791167120) (lf 3293509) (lf 88859811120682653817520134)) (node (lf 106114751783057) (lf 68725987057755) (lf 11677319198) (lf 106114751783057)))) (node (node (node (lf 2617319431) (lf 16443154611) (lf 6376054815) (lf 12886237248)) (node (lf 5570453523) (lf 4228243487) (lf 139104127639757) (lf 15436636262)) (node (lf 18144022470681) (lf 1053954476615417994) (lf 4722929499900524331068) (lf 18144022470681)) (node (lf 1908905) (lf 16443482325) (lf 105562780467216) (lf 1908905))) (node (node (lf 900812294652502150) (lf 12953510057) (lf 893029) (lf 11677679662)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 576522881690370096) (lf 138552290541646)) (node (lf 53330676293657) (lf 1695823) (lf 8658067569) (lf 53330676293657)) (node (lf 15906218155) (lf 999917328870719638) (lf 105563317338136) (lf 15906218155))) (node (node (lf 112710479126669) (lf 1116992775226982552) (lf 1071984270166999238) (lf 138550679928886)) (node (lf 1253401) (lf 127008023060679) (lf 136905641320661) (lf 1876064)) (node (lf 10773348927599370633250) (lf 1712209) (lf 3178789) (lf 10773348927599370633250)) (node (lf 1071953480082833550) (lf 1117012018962530456) (lf 105563585773596) (lf 1071953480082833550))) (node (node (lf 113811198697607) (lf 106115557073053) (lf 549498535348355114) (lf 13087801408)) (node (lf 50031738740763) (lf 13490512009) (lf 16712114393) (lf 136354877866086)) (node (lf 127005875314855) (lf 133605092925651) (lf 3244381) (lf 127005875314855)) (node (lf 1466419) (lf 105181121517887267174711324) (lf 548894) (lf 1466419))))) (node (node (node (node (lf 9518817198302440800262) (lf 92487031319405306755432466) (lf 138553297895580) (lf 786462)) (node (lf 44532435656719) (lf 864795044384964764) (lf 130307900137643) (lf 15369502784)) (node (lf 3394471143134332141588) (lf 14564270217) (lf 8389615675) (lf 138554169589866)) (node (lf 6715398561535624495238) (lf 6241820755) (lf 3309941) (lf 6715398561535624495238))) (node (node (lf 13355835527) (lf 34088551858198) (lf 4722803383716721393744) (lf 1335392)) (node (lf 12013756563) (lf 12953559217) (lf 1135037413527748780) (lf 16644595832)) (node (lf 35736342749209) (lf 7315628109) (lf 139104597409980) (lf 35736342749209)) (node (lf 96218878664843) (lf 122610110882003) (lf 15369109520) (lf 96218878664843))) (node (node (lf 10403045515) (lf 16711606425) (lf 2007269) (lf 12214288438)) (node (lf 47832447049751) (lf 1745097) (lf 134706483716275) (lf 136353804124246)) (node (lf 106113677861009) (lf 114912858300559) (lf 8658034753) (lf 106113677861009)) (node (lf 15906349229) (lf 53332287332377) (lf 10201333784) (lf 15906349229))) (node (node (lf 43432789811215) (lf 4501284810151336230938) (lf 1908841) (lf 14362001466)) (node (lf 10268893321) (lf 127007486173319) (lf 139104933028053) (lf 16643981408)) (node (lf 1876137) (lf 62127843434513) (lf 3309875) (lf 1876137)) (node (lf 62126769446957) (lf 4501428942933745877066) (lf 10469769244) (lf 62126769446957)))) (node (node (node (lf 1597575) (lf 819754100241744018) (lf 6510338135) (lf 917534)) (node (lf 114910844690577) (lf 4362592303) (lf 1071986469458690218) (lf 136352327729216)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 8255266907) (lf 136355683172466)) (node (lf 11879653543) (lf 7852433429) (lf 3219847) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 12282388631) (lf 4722803383716452892704) (lf 16643981347)) (node (lf 15944596496403) (lf 614467) (lf 16040911055) (lf 13825212494)) (node (lf 53330676293663) (lf 13758980237) (lf 1056831) (lf 53330676293663)) (node (lf 783720904639398026) (lf 118211661586583) (lf 138548129792016) (lf 783720904639398026))) (node (node (lf 13624369291) (lf 12953395353) (lf 57181517660198) (lf 12214550582)) (node (lf 118209782161559) (lf 1876181) (lf 134156727894194) (lf 1876058)) (node (lf 319523) (lf 122609439662223) (lf 3162371) (lf 319523)) (node (lf 279249568330498086) (lf 119311441764505) (lf 10201464856) (lf 279249568330498086))) (node (node (lf 43433863667727) (lf 35738222026805) (lf 136904835670185) (lf 1876026)) (node (lf 14563942553) (lf 1646665) (lf 9298276040562678857908) (lf 1876080)) (node (lf 1026919682631073954) (lf 114912858284177) (lf 3178821) (lf 1026919682631073954)) (node (lf 97318524526737) (lf 1810525) (lf 136349911810076) (lf 97318524526737)))) (node (node (node (lf 1335443) (lf 7852171315) (lf 6376087631) (lf 12215148598)) (node (lf 7674638256168252850316) (lf 4228341791) (lf 1941613) (lf 1597530)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 4722929499901061333084) (lf 8117414155484147122316)) (node (lf 1450153) (lf 14295916693) (lf 10939924496) (lf 1450153))) (node (node (lf 110511187435657) (lf 12953510069) (lf 8634112179769926238370) (lf 100067235512366)) (node (lf 117108525703317) (lf 1663171) (lf 62129454063665) (lf 13825343566)) (node (lf 53330676293661) (lf 14832738445) (lf 1958111) (lf 53330676293661)) (node (lf 11879686315) (lf 999917878962176150) (lf 95667712540696) (lf 11879686315))) (node (node (lf 95117487743115) (lf 864791196094234776) (lf 131407143526599) (lf 12214730806)) (node (lf 963870386017198226) (lf 56630687948871) (lf 112434528969722038816768052) (lf 16241279066)) (node (lf 1400995) (lf 8781650092566125297806) (lf 3178773) (lf 1400995)) (node (lf 96218744414351) (lf 136903762026649) (lf 10940022812) (lf 96218744414351))) (node (node (lf 113809185431687) (lf 95509714830349899516968988) (lf 1925227) (lf 16241279034)) (node (lf 50029725442067) (lf 14027399367) (lf 70376865202264) (lf 16912449637)) (node (lf 100617059377319) (lf 114912656949392) (lf 3342661) (lf 100617059377319)) (node (lf 106114751766673) (lf 53332555816989) (lf 12214255646) (lf 106114751766673)))) (node (node (node (lf 9597689991) (lf 1548469) (lf 6375989279) (lf 1597603)) (node (lf 12013707411) (lf 1581121) (lf 139104127639725) (lf 15705071722)) (node (lf 18144022470673) (lf 1053955576127045770) (lf 139104664527069) (lf 18144022470673)) (node (lf 15637749897) (lf 16443416725) (lf 13087408144) (lf 15637749897))) (node (node (lf 5033517067) (lf 12953510041) (lf 958565) (lf 11677728814)) (node (lf 47830836387863) (lf 1646787) (lf 1990771) (lf 14362034262)) (node (lf 53330676293649) (lf 423382350740144198) (lf 8658067553) (lf 53330676293649)) (node (lf 12685025453) (lf 1777753) (lf 13087473688) (lf 12685025453))) (node (node (lf 112711552966797) (lf 1116998272919339160) (lf 1071984270166999206) (lf 12885426234)) (node (lf 396334361072549908) (lf 118210990497927) (lf 136905641320629) (lf 15435874400)) (node (lf 1384611) (lf 53331750412365) (lf 3195173) (lf 1384611)) (node (lf 1071952929991475342) (lf 1117012018962432152) (lf 13087506460) (lf 1071952929991475342))) (node (node (lf 927820697673220230) (lf 139101174472877) (lf 549497984988561450) (lf 113262583201856)) (node (lf 10470252690) (lf 14564335817) (lf 136905574121688) (lf 138553901154406)) (node (lf 100617059360903) (lf 133604958691475) (lf 3318163) (lf 100617059360903)) (node (lf 32439284441139) (lf 139103053717661) (lf 1597470) (lf 32439284441139))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 138553297830044) (lf 1875998)) (node (lf 44533509529617) (lf 1135012671898681516) (lf 131407411962027) (lf 126456722931776)) (node (lf 103914386186381) (lf 15638012041) (lf 8255332459) (lf 16241279088)) (node (lf 8486285992611741450374) (lf 7852433491) (lf 3342709) (lf 8486285992611741450374))) (node (node (lf 11208417415) (lf 34088551759894) (lf 3579091739248066953248) (lf 15436374118)) (node (lf 14161240211) (lf 12953460897) (lf 16040943847) (lf 16913031292)) (node (lf 53328528793625) (lf 14027432139) (lf 139104597278908) (lf 53328528793625)) (node (lf 129204361732267) (lf 119311441748119) (lf 126453501706256) (lf 129204361732267))) (node (node (lf 11476787339) (lf 12953493657) (lf 1892455) (lf 105565330604086)) (node (lf 118207768879251) (lf 1876169) (lf 134706483585203) (lf 138552827412566)) (node (lf 88521156264080) (lf 131405666967751) (lf 8657969249) (lf 88521156264080)) (node (lf 15906218125) (lf 53332287234073) (lf 15369175064) (lf 15906218125))) (node (node (lf 43433863553039) (lf 4501284810151336165402) (lf 66528037642343) (lf 737338)) (node (lf 10805780629) (lf 127008023044231) (lf 139104933028021) (lf 16912449632)) (node (lf 1482925) (lf 53331750363153) (lf 3326259) (lf 1482925)) (node (lf 62126769446953) (lf 4501428942933745877018) (lf 15369207836) (lf 62126769446953)))) (node (node (node (lf 1204363) (lf 1089971177462849698) (lf 6510338127) (lf 16241279006)) (node (lf 6493974569610265067656) (lf 4362592287) (lf 1071986469458493610) (lf 138551351017536)) (node (lf 8117288054694580748428) (lf 99740291233316286277107722) (lf 8255266875) (lf 138554706460786)) (node (lf 1384615) (lf 14564368595) (lf 83572547584016) (lf 1384615))) (node (node (lf 1122313) (lf 12282290327) (lf 1859683) (lf 16644333688)) (node (lf 46731190542357) (lf 680003) (lf 16040911023) (lf 15369617486)) (node (lf 35736342732825) (lf 14832771277) (lf 1007711) (lf 35736342732825)) (node (lf 1053936882281627786) (lf 122609976533143) (lf 85772107743256) (lf 1053936882281627786))) (node (node (lf 13624500363) (lf 16711688361) (lf 57181517430822) (lf 12214599734)) (node (lf 118209782145171) (lf 1026937276964864194) (lf 134156727763122) (lf 15435874394)) (node (lf 417827) (lf 8781650092566125297862) (lf 3187075) (lf 417827)) (node (lf 279249568330498062) (lf 136903762043081) (lf 136349643374616) (lf 279249568330498062))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 1117020816129425576) (lf 15435874362)) (node (lf 7969714099905612644488) (lf 5436416071) (lf 2039929) (lf 16242221170)) (node (lf 1368103) (lf 114912791199944) (lf 3227973) (lf 1368103)) (node (lf 106114751783081) (lf 53332555817045) (lf 138548935098396) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 1482931) (lf 6376087583) (lf 475171)) (node (lf 7674638256168252833928) (lf 4228309039) (lf 68727060930667) (lf 1597536)) (node (lf 8117414157133615890572) (lf 1053955576194228418) (lf 4722929499901061333052) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 14832836821) (lf 100065222246416) (lf 15637815465))) (node (node (lf 756688309946753158) (lf 12282405017) (lf 8929278099347788546210) (lf 11677417518)) (node (lf 954862087250813074) (lf 1728707) (lf 576522881959002192) (lf 133054732320846)) (node (lf 35736342700049) (lf 15906480269) (lf 1949918) (lf 35736342700049)) (node (lf 12684992683) (lf 972895731106496662) (lf 100065759117336) (lf 12684992683))) (node (node (lf 95118293049483) (lf 1116998272919437480) (lf 131407143526567) (lf 133053121708086)) (node (lf 963870386017198214) (lf 118211393167559) (lf 112434676543674628493180980) (lf 16643981402)) (node (lf 1466531) (lf 8781650092566125265038) (lf 3277077) (lf 1466531)) (node (lf 1071953480082866342) (lf 136903761928345) (lf 100066027552796) (lf 1071953480082866342))) (node (node (lf 113811198713999) (lf 106115557138589) (lf 549498535348551754) (lf 16643981370)) (node (lf 50031738724379) (lf 14564270279) (lf 576527280542384216) (lf 16913309820)) (node (lf 96218610196615) (lf 1728595) (lf 3244363) (lf 96218610196615)) (node (lf 106114751733905) (lf 68725718605853) (lf 475166) (lf 106114751733905)))) (node (node (node (lf 13355786375) (lf 2007221) (lf 14967038159) (lf 13825761358)) (node (lf 14161191059) (lf 576496490592567328) (lf 130307900154029) (lf 1597552)) (node (lf 35736342749213) (lf 1679437) (lf 139104664527037) (lf 35736342749213)) (node (lf 1400875) (lf 1761367) (lf 113259361976336) (lf 1400875))) (node (node (lf 10403029131) (lf 16711688375) (lf 1876195) (lf 11677859886)) (node (lf 47832447000599) (lf 1679555) (lf 67627817787443) (lf 14362083414)) (node (lf 88521223381137) (lf 423382350740144142) (lf 8658067521) (lf 88521223381137)) (node (lf 11879686285) (lf 66526963769431) (lf 113259898847256) (lf 11879686285))) (node (node (lf 918828891648401546) (lf 1116998272785121432) (lf 1044962122311188646) (lf 548922)) (node (lf 396334361072549896) (lf 127007083520135) (lf 139104664576213) (lf 15704342624)) (node (lf 1417379) (lf 53331750412361) (lf 3326245) (lf 1417379)) (node (lf 1450033) (lf 1117012018828214424) (lf 113260167282716) (lf 1450033))) (node (node (lf 927837190414786698) (lf 139101174472861) (lf 131407546245347) (lf 117660629778496)) (node (lf 10470252682) (lf 15638077641) (lf 8389615731) (lf 15704391786)) (node (lf 127005875364007) (lf 133605092909203) (lf 3342691) (lf 127005875364007)) (node (lf 32439284424723) (lf 139103053652125) (lf 13825064990) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 133602810945683) (lf 1826911) (lf 15435874334)) (node (lf 88520417992845) (lf 4362592315) (lf 129207851638955) (lf 128655746220096)) (node (lf 121508719763613) (lf 8560262142083443769480) (lf 8255332443) (lf 16643981424)) (node (lf 8486322021408760414342) (lf 6241853525) (lf 3252619) (lf 8486322021408760414342))) (node (node (lf 13355901063) (lf 279253416822489110) (lf 4722803383716721393696) (lf 1335408)) (node (lf 14161436819) (lf 106115489988768) (lf 16040943823) (lf 117661569302606)) (node (lf 35736342749201) (lf 14832738507) (lf 139104060407996) (lf 35736342749201)) (node (lf 129204227498123) (lf 122609976631495) (lf 9664593936) (lf 129204227498123))) (node (node (lf 13624270987) (lf 16711688373) (lf 57731273252903) (lf 13087719478)) (node (lf 100615582834823) (lf 1745101) (lf 133605898215603) (lf 786522)) (node (lf 105563922071704) (lf 122609573945487) (lf 8657969217) (lf 105563922071704)) (node (lf 8707709976289488486540) (lf 66526963769369) (lf 126454038577176) (lf 8707709976289488486540))) (node (node (lf 25840603750411) (lf 4501284809600976371738) (lf 136904835915977) (lf 786490)) (node (lf 10268876937) (lf 7896134315035445444742) (lf 9298276040563618513076) (lf 15436914790)) (node (lf 1876141) (lf 62128917192721) (lf 3244349) (lf 1876141)) (node (lf 62126769446929) (lf 4501428942933745811482) (lf 128653330300956) (lf 62126769446929)))) (node (node (node (lf 1335435) (lf 1089970077883973778) (lf 6510338079) (lf 16643981342)) (node (lf 7674566190327676371080) (lf 4228341815) (lf 1062978719843958954) (lf 13826023502)) (node (lf 8117414157133615939732) (lf 129206509478091) (lf 8255135803) (lf 138555109113976)) (node (lf 11342766217) (lf 14832804051) (lf 85771570872336) (lf 11342766217))) (node (node (lf 84122371432583) (lf 100617327796375) (lf 106994141370980030466244642) (lf 16912449571)) (node (lf 10182981059645553156114) (lf 811075) (lf 16040714415) (lf 126457662455886)) (node (lf 53328528777241) (lf 15906513101) (lf 1007679) (lf 53328528777241)) (node (lf 1417261) (lf 999917878962176198) (lf 10200793112) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 16711688345) (lf 128108608643271) (lf 15369420854)) (node (lf 118209782145159) (lf 1630279) (lf 133605831098546) (lf 15704342618)) (node (lf 811043) (lf 8191291231262545068174) (lf 3326211) (lf 811043)) (node (lf 279249568330465294) (lf 119311441666201) (lf 138548666662936) (lf 279249568330465294))) (node (node (lf 113809185431691) (lf 68723839311931) (lf 1049465172316979368) (lf 15704342586)) (node (lf 32437673631771) (lf 5973352521) (lf 70376865300584) (lf 16643981413)) (node (lf 56628540203047) (lf 114912791199888) (lf 3260741) (lf 56628540203047)) (node (lf 97318524493969) (lf 53332555817037) (lf 1335326) (lf 97318524493969)))) (node (node (node (lf 873787397950750854) (lf 12685058227) (lf 6376054863) (lf 1335354)) (node (lf 3422724115) (lf 4228309023) (lf 110016824868412175078228012) (lf 1876163)) (node (lf 1318945) (lf 927853687049044106) (lf 4722929499901061201980) (lf 1318945)) (node (lf 1384585) (lf 16443449557) (lf 9664151568) (lf 1384585))) (node (node (lf 900812294115631238) (lf 16711606453) (lf 827491) (lf 105564793733166)) (node (lf 1237015) (lf 1859779) (lf 576522881958805552) (lf 136353267253326)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 8658067577) (lf 53328528744465)) (node (lf 11611234445) (lf 999917878962077846) (lf 10201022488) (lf 11611234445))) (node (node (lf 95118293082253) (lf 1116998272919437464) (lf 131407143297191) (lf 136351656640566)) (node (lf 963870385950048390) (lf 127007486189767) (lf 139104933028083) (lf 16912449626)) (node (lf 1859747) (lf 8781650092016033906830) (lf 3293461) (lf 1859747)) (node (lf 1071953480082866318) (lf 977398781112287384) (lf 10469457948) (lf 1071953480082866318))) (node (node (lf 113811198697611) (lf 139101174472885) (lf 549498535348551722) (lf 16912449594)) (node (lf 50029859659787) (lf 15638012103) (lf 16712114409) (lf 15435956326)) (node (lf 127005338443943) (lf 102158438002440724053245970) (lf 3162451) (lf 127005338443943)) (node (lf 797232803100295312) (lf 68725987057693) (lf 12885426206) (lf 797232803100295312)))) (node (node (node (lf 10134610055) (lf 16443220149) (lf 14967029966) (lf 737315)) (node (lf 12013723795) (lf 4722659250934311682080) (lf 139104127393965) (lf 16241942642)) (node (lf 53328528793629) (lf 6241755211) (lf 139104127525053) (lf 53328528793629)) (node (lf 32438747488267) (lf 423386749323591702) (lf 9664413712) (lf 32438747488267))) (node (node (lf 11476770955) (lf 12282306713) (lf 1908965) (lf 136351119769646)) (node (lf 30238650327059) (lf 1745091) (lf 64329148424243) (lf 126458199326806)) (node (lf 106113677893785) (lf 423382350740111374) (lf 8658034801) (lf 106113677893785)) (node (lf 15906250925) (lf 53332287348761) (lf 117657945423896) (lf 15906250925))) (node (node (lf 1171471) (lf 67624059232307) (lf 1071984270166769830) (lf 1597498)) (node (lf 10268893333) (lf 127008023109831) (lf 139104664576181) (lf 917600)) (node (lf 1417385) (lf 62128917192783) (lf 3211559) (lf 1417385)) (node (lf 62126769446959) (lf 67626206978131) (lf 117658213859356) (lf 62126769446959))) (node (node (lf 927837190414786694) (lf 139100905971869) (lf 130307900334283) (lf 12885639232)) (node (lf 10403070090) (lf 14027399305) (lf 8389615723) (lf 133056611369066)) (node (lf 127005338427527) (lf 963886882651390098) (lf 3244397) (lf 127005338427527)) (node (lf 63225878470707) (lf 138553297895628) (lf 14362001438) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c462d081e10c75 0x1b8a389c2fb0599 0x171a38ac6db08ca 0xf1c2e54717878e) (w 0xd4a38cc7070dbe 0x1c5c36d471b86d2 0xbec1ee46f98df2 0x1c7621884588e2f)) (q (w 0x10aa38fc3cf0599 0x143c2984721881e 0x1bdc1b385a48e47 0x1c9e0c682308e4b) (w 0x1ca6118816d0895 0x1cae15982b70911 0xb32396c19108e1 0xb32397c36906d6))) (q (q (w 0x161c2bf4731866e 0x125e15c84970ada 0x17a22bfc1df0541 0x10aa399c6d107e6) (w 0xeda39ac367026e 0x143433247378192 0x103c30047398a16 0x1054301473b8812)) (q (w 0x73239dc73b0d8e 0x49c2d041cd8342 0x16242b041278256 0x56410085590ac3) (w 0x1cf610e84ea8ab3 0x1cfe17982fb076d 0x12323a0c46509e5 0xeda3a1c1d7008e)))) (q (q (q (w 0x82a22bc53508ae 0x6e42914745842a 0x9bc14e4747836a 0x1d2e29d812b0e93) (w 0xa7a3a6c4d70999 0x103c214474f850e 0x104620886008ea3 0x19da147c28f0be9)) (q (w 0x199a3a9c6650a02 0x19fa3aac65b0a92 0x5a3abc6c70a92 0x5a310c6930c42) (w 0x5a352c6310d4a 0x5a30cc6790c32 0x5a33cc6230d2a 0xd3230bc65f0c2e))) (q (q (w 0x6fc153469585be 0x1c7a3acc27b0a4e 0x5f40ea471f8796 0x104c20b86ba8eb7) (w 0x3f400680fa8ebb 0x17f420c86a681f7 0x7e413140fd8eba 0x110422185208ebb)) (q (w 0xa1c14985f68ebf 0x191c30980168ec3 0x191e0f482a68c27 0x5f4118476384f6) (w 0x1d9e0f4816a8ecb 0x1da622084430a45 0x18c637a863102d5 0x15723b5c27b054d))))) (q (q (q (q (w 0x1d9a2a8c1590aa2 0x110c265455d83da 0x5541184767887a 0xad41dc476d82a2) (w 0x135c265476f8562 0x1dce218848a8ee3 0x13ea3bac2d506a9 0x1514305477789ae)) (q (w 0x14dc37147798c06 0x1514371477b8a76 0x1504345477d8a7e 0x150c371477f8d02) (w 0x1daa3bfc77f0a92 0x1b9431d816b0aba 0x1b3a2aec6230db2 0x188e39c866f0a1e))) (q (q (w 0x1ce62f882930c69 0x1dae14c82910be9 0x10442ff47818e72 0x106420a86ba8823) (w 0x12b422f44118822 0x9b42f6478382fa 0x13f4298478584de 0x17dc14585f08f0f)) (q (w 0xa3414c86368f13 0xadc23046378f12 0xa3415047898562 0x1dbc3b680168f17) (w 0x1a3c30e80168edb 0x10f422184c88c3b 0x1e3e14c81ce8f1b 0x1c1a0c2c1510309)))) (q (q (q (w 0x1df63be86df0a82 0x178c37283f50d8d 0x6d40e1848c8f23 0x110419784a28f27) (w 0xb0c1638372865f 0x9c40d082648f2b 0x96c0b082568f2f 0x96e0ff826284af)) (q (w 0x1b323ccc2e10055 0x13c23cdc64b02de 0x152c001479d878e 0x125428c454b8a9a) (w 0x1e7e01383548a9b 0x6b23d0c359096d 0x45c14e47a38366 0x7e411147a584d2))) (q (q (w 0x1ea6134829c8f4f 0x18fa3d5c16d0449 0x7423d6c6750342 0x12c24847af82de) (w 0x11c24847b18092 0x78425c47b3808a 0x1ede136829c8f6b 0x14923dcc3990801)) (q (w 0x12e23ddc4d104d2 0x5bc0e747bd83be 0x1f0605c82228f7f 0x5438f80c50761) (w 0x7fe0ff82228763 0x1f0e0da81bb03ad 0x149a3e2c2770a49 0x16242bb47c78732)))))) (q (q (q (q (q (w 0x1344278456b8ad6 0x162623184f28aef 0xeda3e4c4d109dd 0x125425b47cb85aa) (w 0x1f3e0c681848f9b 0x13ba34ac4ab0d29 0xe5416647d188ca 0x84014834e8fa7)) (q (w 0x1f5e0dd82828fab 0x9723ecc2e10771 0xe3c16647db82be 0x13ec0cc846e8fbb) (w 0x1f3e3e782308fbf 0x16c62dd85b1002d 0xa9a2ddc5770999 0x12a421947e18436))) (q (q (w 0x56c00b47e3895a 0xa9c0c9825882b7 0x1f9e23284b88fcb 0x14823f4c1e1039d) (w 0x135c29047eb872e 0x1fbe1fa85188fdb 0x1012219c43d0865 0x10aa201c403058e)) (q (w 0x1c7c39b440586ce 0xe661cc84c88e6f 0x1fc629785290539 0x14a43f9c3bf084d) (w 0xf3427d47f58a5a 0x66427d446b88d6 0x1dce25287728fef 0x98a296c52d073d)))) (q (q (q (w 0x14c23fcc29304de 0x13223fdc4090a76 0x150c14e47fd8862 0x20061af833c8fff) (w 0x11d627f849508e9 0x7600e82f90071 0x3e41f34197832e 0xc2c07883e69007)) (q (w 0xc2c23d40f18a16 0x11941e384f288f7 0x2ec1df83a0900b 0x24c00d8038900f) (w 0x12642444809812a 0x8a4265480b861e 0x12d61af84b4901b 0x203e03183610679))) (q (q (w 0x18f2408c0c30741 0x119425a463d8a8a 0x204e1f98426896b 0x109a40ac3c7084d) (w 0x18f431d481787e2 0x206616983a08c7b 0x14c22b9c5730571 0xa5c319481b8a06)) (q (w 0x207e2538534903b 0x1f02410c4650891 0x140429847c1852e 0xebc01383b29047) (w 0x1fe607c87f8904b 0x209641282e9075d 0x108a413c35f096d 0xeec21348298776))))) (q (q (q (q (w 0x20b607c83e49057 0x160a417c11f0851 0xae426a85710af6 0x20ce31b85309063) (w 0x116a41ac4a50a69 0x20e62348837831a 0x20ee234817908b5 0xb9a2b6c56d0571)) (q (w 0x20f622c845b0052 0x1cb622c872d08c1 0x99a41fc311091d 0x8f431b484181f2) (w 0xee406583dc9087 0x15c415c4845875e 0x211e1f886388ae3 0x212628084150a61))) (q (q (w 0x1324267821909d5 0xb4e16984489097 0x2072224c125084d 0xcf2421c5f11086) (w 0x18c19f484d80c6 0x15ae2b582b8909f 0xc5a401c50f1005 0x21462458489009a)) (q (w 0x16ca40ec81d0be1 0xeba319c6330476 0xb3c19f485385be 0x18d6287863490ab) (w 0x83a219c1570865 0x5440c1420f82aa 0xdfe15a837e8307 0x10d2274c44309d1)))) (q (q (q (w 0xac4173443582ae 0x6ae0a981aa85cf 0xc5a0d6c1530359 0xad41c043178566) (w 0x61e0a881868703 0x139a174c2b105d1 0x55410644e78886 0x82e0aa820a841b)) (q (w 0x13aa39ec4430e79 0xacc18c44eb8886 0x128622084a08633 0xc6a18ac2b30629) (w 0x10fc236431b8566 0x11be21f846e88db 0x128a238c43f08e1 0x5543a244a38882))) (q (q (w 0x1a5620e86948e8b 0x1f8a3d1c1530f45 0x10ec26a47e382ae 0xc36155830c89ab) (w 0x80a269c43b09a5 0x5341004203829a 0xdde15683768403 0x10ba0a5c14b02e1)) (q (w 0x10743ec4171829e 0x1e762a0879c885f 0x101239ac5450e69 0x5342ac44058a8a) (w 0x1e5e28187968ab3 0x1d2a3ecc5010ff5 0xa5c111474b851a 0xf8e28083e28ff7))))))) (q (q (q (q (q (q (w 0x10aa42bc549084d 0x102440b4859881a 0x201e207880690b7 0xf9225ac5450969) (w 0x106c427485d8812 0x217e2a08804909f 0xa430c5430541 0x156c0ac40038a9e)) (q (w 0xae62b782b882b3 0x15b20acc58b02b1 0x160415c454f8b0e 0x155e2bd85568573) (w 0x15922adc57b0ae1 0x15a400145658ad2 0x5460a880168007 0x5a0abc157002d))) (q (q (w 0x55400b415382a6 0x5760ae801682ab 0x5a2b4c5ef002d 0x18a400b456d8c4a) (w 0x15c631380168adf 0x5a2bdc5d3002d 0x164c00b45818c5a 0x26004816a802f)) (q (w 0x5aa007c00f02d5 0x186c0b540138026 0x10dc157817082d7 0xabe15b843282e3) (w 0x1f8a219c43d0869 0xadc0ab4435887a 0x5ae34b816a82af 0x15b22b4c5fb0ad1)))) (q (q (q (w 0x1a7c2b7456d8d32 0x15c634e85708adf 0x16022bdc5db0af5 0x166c00b45818d46) (w 0x161e1488796802f 0x200a2c5c40d1001 0x14ec42d4415882a 0x166e20c88108b27)) (q (w 0x82a2e9c53b1091 0xb941bf45db8302 0x1d122f7c0a702aa 0x29c265461b8456) (w 0x3c00481548c4b 0x1324312837e8c4f 0x18a628585308c4b 0xe7a316c26f0e9d))) (q (q (w 0xe3c1cc4697817a 0x132c1c884ce8733 0x1a7606187fa8d33 0x14d223ac30b08e9) (w 0x70c250469f8956 0x9c43f7474f8a4a 0x1f8e13c82a68f2f 0x21323f7c3f501e1)) (q (w 0x66423847fb86c6 0x200e1ba84cc9003 0xc2c1f1481183f2 0x212607a83e487c7) (w 0x21361e080bb073d 0x124442dc1b90945 0x2196010815090c7 0x1492433c5070a61))))) (q (q (q (q (w 0x1eec27847a98f52 0xc2c19d47bb853a 0x1d3e3a785208677 0xdda434c13310ad) (w 0xff416643778ad6 0xe543f5456b87f6 0x21ae16c84588fd7 0x1c72436c2c110a1)) (q (w 0x10c4244471d894a 0x1322438c4a510df 0x132a439c4dd06f2 0x21de102887589be) (w 0xfe62a7857907f1 0x116a2bcc2cf076d 0x10aa43cc46105ee 0x18d431c487b86be))) (q (q (w 0xc9c42846358a62 0xeda31cc43110de 0x1304291487d85ca 0x341bf485190a2) (w 0xc2c19e487f862e 0x1244198885a9103 0xd7c214485b8912 0x116401481829107)) (q (w 0xf24166488588b6 0x119c4354887879a 0x21f6067887c90d7 0xf4e1ea83d30599) (w 0x1c4e1ca832d0e25 0x222624d87930a4d 0x60a445c4990599 0x1174012818d045a)))) (q (q (q (w 0xa04293422d876e 0x127c293488d8936 0x215e09c8856911f 0x232448c1c30a49) (w 0x6e40d5489380ae 0xb0c27187de912b 0x225e24d852289c7 0xd4a34bc3bf0d2d)) (q (w 0x129c1898491008a 0x2266161840086a7 0x78e0f181e50aa1 0x134a0f2c37b0599) (w 0x1f4a2a8c55b0b06 0xbdc1a6455b864e 0xde426c84c88fa7 0x1c6e187871a9137))) (q (q (w 0x1f7244ec2170415 0xb8c22f47dd864e 0xc04396489f8302 0x107429a48a188b2) (w 0x18d631e86349147 0x112a31ec1bf0a45 0x49431948a5885a 0x18d42958427052e)) (q (w 0x2072319c8470be2 0x18fc1e385b30476 0x18ec31a86331086 0x10c439645b38c82) (w 0x9405081508c67 0x18fe17083b68c77 0x164a320c3f30851 0xf1c2154843878e)))))) (q (q (q (q (q (w 0x153627f854c908f 0xa7214fc1df053d 0x3c30948a784d6 0x2172309c64f0026) (w 0x2430948a987e6 0xe5c1c684c88c27 0x762456c2cd1157 0xe341bf48af80e2)) (q (w 0x7643d181da9163 0x22ce13f85248f47 0x12442458329062d 0xf6416183da916b) (w 0xf6e327861287b3 0x14c2309c1f30fc5 0x152429842918522 0xc1440447e3851a))) (q (q (w 0x218a0cdc0950336 0x752404c86f0862 0x70402e486382ee 0x161a02ec10d021e) (w 0xc2c1f3458781ea 0x91412583da916f 0x80c28184d49173 0x158e10985630b06)) (q (w 0x17422c1c5030ccd 0x9c42e848bb8262 0x11de0d08476917b 0x22fe170807306a9) (w 0x18ee1d7863b076d 0x12e23d5c7ab08c1 0x27c0aa44b98e2a 0x132410c820a9183)))) (q (q (q (w 0xbd417448c3899e 0x231e1dc83b3118b 0x23260a9815103b5 0x116423081910305) (w 0x233609c85c09197 0xeda467c1a10db9 0x2346170842f071a 0x225624888950911)) (q (w 0x10020e5c1e10395 0x234e29285230662 0xeda46ac7850539 0x231246bc30105ee) (w 0x23161dc83b30046 0x11822bcc3bb0af1 0x1b6a46cc0210046 0x2ac08148db82de))) (q (q (w 0x29c3a240ab81e6 0x135c079c4cb0992 0x122c194849091bb 0x19403585908653) (w 0x17f4030859c80cb 0xa542f948df80ca 0x236c32648e18532 0x238e2a2887a91b7)) (q (w 0xe7a472c1df0f15 0x4a42cc48e78186 0x1802474c6810bee 0x1ac2fb48eb824a) (w 0x242b748ed8cf6 0x4a2b7c6ed001e 0x2430b48ef8c0a 0x1882478c66b001e))))) (q (q (q (q (w 0x17ca479c00f0012 0x5440ea428f851e 0x5ac007800902a6 0x15a4302800e91eb) (w 0x23dc302800891ef 0x10c43248ef91de 0x190a432c1d703aa 0x23c247bc2970526)) (q (w 0x23dc14748f18026 0x207247cc23b11ef 0x4c47a481d91c2 0x23e43b085f491eb) (w 0x3c009861891f7 0x144a47ec6830012 0x1a6439e48ff87ea 0xa3432d49018996))) (q (q (w 0x23e647c876111f6 0xfdc47dc3610851 0x85411482549207 0x10c42304905831a) (w 0x2426218845a920f 0x242e0c9818d03a9 0x13a2486c38f06fd 0xcc425044e98f8e)) (q (w 0x1482250c5250a46 0x6943d147c79122 0x126c245489183b6 0x139a487c4a9034a) (w 0xd9c35944e789d2 0xfcc2f644e986c2 0x127c291491187e2 0x245642f86889227)))) (q (q (q (w 0x245e2f583c70b59 0x246636a83c70b81 0x19c248dc4ad0a69 0x19d4336866710be) (w 0xfcc2eb491d8b6e 0xf1c39a491f8cce 0x1aac23d86c68e6b 0x248e0bd82309243)) (q (w 0x24442f083f70dad 0x148a492c42707ef 0x1344401492789ae 0x1e461fb87909007) (w 0x24a630182970c99 0x22ba495c4950c11 0x940ec417582ea 0xdc2457c533003e))) (q (q (w 0x7521b7c36f0582 0xdc629981b9037e 0x24b630885010c01 0x24be0ec80450359) (w 0x64c0c6815f1216 0x24ce2a482a09263 0x22c2424c50f1091 0xfc43004887910e)) (q (w 0xc0417a871c926b 0x82c00688948603 0x136c477817902ee 0x10c425284c9099e) (w 0x24e641c88ee926f 0x24ee21884a509b6 0x24f621882c70c49 0x2374102883b11dd)))))))) (q (q (q (q (q (q (q (w 0x15a4189893d1012 0x129449d84cb014e 0x24ee17182df0862 0x21bc2b4830f03c9) (w 0x17ec49d81b9034e 0xb5c17184a50c0a 0xb341bd856883cb 0x79424883290626)) (q (w 0x10c425286050bf6 0x116a0f2c2d705c6 0x127449b88ef08d2 0x136c166830f10e2) (w 0x17ec0f284c909b2 0xb5c21884a50c0a 0x140447f85d083cb 0x87c05286010226))) (q (q (w 0x27431284d109d6 0x1264308884b06fe 0x14fc2498331066a 0xb1c187860b10e2) (w 0x27630784310c0a 0x44a10fc4a51011 0x14c2187c5d104d2 0x143c24ec60b0a7e)) (q (w 0x12440d485f50f02 0x180420885690626 0xdee21884a506f6 0x7140e181130ba1) (w 0x140424984a30f2e 0x11c444247978c22 0x21be252815f034a 0x5dc22d819503b1)))) (q (q (q (w 0x1dcc43788ef0356 0x82405185f50f2e 0x87c1a483130ad2 0x137430086110a6e) (w 0xdec26484e10736 0x27416683990d32 0xb8c16b81e50c1e 0x129430285fb05be)) (q (w 0x66422d409d8862 0x23bc0d58177032b 0x7960268431094a 0xc5c29382c71095) (w 0x81c0f281b50c72 0x129430285fb014e 0x134241809d0862 0xb5e400883c83cb))) (q (q (w 0x7942b482dd05ca 0x10c42fd809d009a 0x44c45e41e5894a 0xb9c003837e85c7) (w 0xb941be85688693 0xdec436834886f7 0x1340f284cf0d32 0x10c425285fb0906)) (q (w 0x1941a041e5813a 0xc243d980410122 0x62c0bb85f1062e 0x212c10c849b11de) (w 0x3f443f84c9099e 0xbcc16c82f910f2 0x17f416786050586 0x794194848b013a))))) (q (q (q (q (w 0xc3a241c431094a 0x1404289851507ea 0x1844268839b0a6e 0xb9c1bc88730992) (w 0xc5c00280410096 0x120c16683990c02 0x79424583290926 0x10c425286050bf6)) (q (w 0x87a0f2c60f013a 0x87e21882c710e6 0x11c444282051201 0x5e40ca430f82c2) (w 0x23bc265820b032b 0xb3424c830f09d6 0x340d482e7043e 0x27430285fb000a))) (q (q (w 0x79424888710372 0x212a187c431094a 0x17ec1bd821f1116 0x79443884310c0a) (w 0x12942fd830f05ae 0x182a10fc09d0862 0x1644032833f06c6 0x63447740658122)) (q (w 0x124443881b909be 0x189439e8431094a 0x87c16182d910f2 0x79621884a503ca) (w 0x21c424881b91271 0x10c425282c110fe 0x79426d84d9013a 0x136404e837b0692)))) (q (q (q (w 0x5dc0d5421f83ca 0x1294477846908b6 0x15a216bc1e50862 0x116c44280290412) (w 0x57c0d284f7061f 0x17ec166832905ae 0x136c26c84a50c0a 0xb5e21884cf03ca)) (q (w 0x144c28a83eb05c5 0x14e424981c50386 0xc3c0d2860b0916 0x140c21884a502be) (w 0x28c04d85f51272 0xb5c23382dd0ad2 0x134426d821f099e 0x18440f28431094a))) (q (q (w 0x17d4147881a843f 0x14e421884cb040a 0xb1c18b428f8c16 0x129444888950692) (w 0xa3c47784310992 0x2364014883d08d2 0x29c07e856905ba 0x87c26484cb06f6)) (q (w 0x10c425285fb0c22 0x1dca07ec1e5013a 0x20ec477849b0e8e 0x135c46e84cb040a) (w 0xb9a10fc431094a 0x20d427d83a708ce 0x18142fd84c9110e 0x1294194800d000a)))))) (q (q (q (q (q (w 0x79410f80fd034e 0x21e2147c09d0862 0xa3c26c82cd0452 0x20ec47781a70652) (w 0x3f430285fb040a 0x10c425281e5043e 0x3426d820a851f 0xa3c0f2821f01fa)) (q (w 0xa3e218828f01e6 0x17c40c5818f00c9 0x6a401f88ef065e 0x21fa01fc5fd0372) (w 0x124419482cd05b2 0x27425286050bf6 0x10c41478699099e 0xb3c39d803e80cb))) (q (q (w 0x13443887b3013a 0x69c477846908b6 0x136c10f80fd00ca 0x10c40f2828f0996) (w 0xb04404403f894a 0x132c26d84df08e2 0x69c46588ef040a 0x644002804d0352)) (q (w 0x1c7421884a508c2 0x5fc0d54065807e 0x132426580a70ad2 0x10c42308165043a) (w 0x2762528065007e 0x2741c884f709d5 0x15a207ec03f0e3a 0x62e053817f8bb6)))) (q (q (q (w 0x1940c580fd0995 0x1294230809d0a22 0x232a07ec03f0862 0x11840bf80070412) (w 0x62e1f5852682ff 0x104430787810939 0x3f430884d706fa 0x133c300850f0996)) (q (w 0x17d403281a502fe 0x11840c8809d11de 0xfc38e8431094a 0x2440e58590831f) (w 0xbf4182856911b2 0x135c3058471031e 0x132c26780fd0c22 0x6942f8878102fe))) (q (q (w 0x27447781b3036e 0x6440b6819d00ca 0x1c7421884a508c2 0x8542654065807e) (w 0x64424d88ef09be 0x122c01f871d08c2 0x276252843100ca 0x3f60b2817d0415)) (q (w 0x2442c888df0fd1 0x5fc3c087b30626 0x124401f846102da 0x17c4252843100ca) (w 0xc1427584cb01fa 0x64423882c305fa 0x182c01f871d08c2 0x128c0e281bf02ca))))) (q (q (q (q (w 0x194245809d0652 0x1e5a0c7c4a50862 0x18042fa817f0096 0x1a6426480fd0726) (w 0x119c16684d90732 0x128c29c8165031e 0x1c7430285fb0c16 0xca4245803f08c2)) (q (w 0x10c425280650922 0x18ca04ec09d0c22 0x3f625282c309b2 0x3f442584670599) (w 0x81c26488ef0936 0x64430285fb014e 0x122c01f871d08c2 0x10c425280650652))) (q (q (w 0x126c275409d813a 0x137c25140fd91de 0xb3423380fd02ca 0xca404e84cb0d32) (w 0x11840c880650916 0x1294218803f0e3a 0xd4201fc6050bf6 0x1c3a032c34f0a66)) (q (w 0x2763bd86e50a82 0x3f60f4823311dd 0x5fe1de83c10b85 0x5fc2e683bf0dc5) (w 0x1af41e385be831f 0x180c1e385ae8397 0x23dc149823d0c1e 0x29c10741e58ec2)))) (q (q (q (w 0x14d2102c219098a 0x72c36142078952 0xfcc424418f831e 0x8661858702841f) (w 0x87e1d782f71049 0x792022c04503a9 0x9d447741e591f2 0x6a43a1428f84f2)) (q (w 0x11602281d885af 0xb76126824711dd 0x23d2171c03f0c19 0x5de21e82af02ee) (w 0x180a173c2f9006d 0x49e09385910276 0x98a187c11f1025 0x10ca197c27101de))) (q (q (w 0xadc21a4349856e 0xd4611d88b8869f 0x72a093c12711d1 0xacc2ad417f82fe) (w 0xdee15a87dc8397 0x18b21cdc41d10a5 0x14e43e644118a7a 0x10d620e88be8867)) (q (w 0x158a234c0130c4d 0x10744684483897a 0x12f629c854c893b 0x218a270c41911cd) (w 0x33c4914513895a 0x3c620980f08a2b 0x1fba2a6c2b50bdd 0x1cec2d9455b8826))))))) (q (q (q (q (q (q (w 0xa1e14388a68ac7 0x220a207c40f0fc5 0x143423b45b38a8a 0xb5e25482d688ef) (w 0x212a2dfc00b0e6d 0xab41bb45db8f1a 0x138e16584e286ef 0x15fa21dc43b0aa1)) (q (w 0x14dc29845518512 0x189e2a285308bdf 0x2132319c41b0ff5 0x150414e44198832) (w 0x1d0e14482a08e6f 0x20623bdc5410855 0xa2c2bf4417882e 0xa4628782908f2f))) (q (q (w 0x1fa3eec53f09e5 0x35203ec07d000a 0xc5a03fc0d3000e 0x34e244848b009a) (w 0x1a5a06ac16b08d1 0x10342d9440b8816 0x16ce20688e288d3 0x17ba2a8c5470aa1)) (q (w 0x1034313469789fa 0x18a62098628881b 0x18b231cc4a50c71 0x4e439b462d8a92) (w 0x1e5e2a387968e6f 0x17b23f1c2b510a1 0x23c22f6c6e5023e 0x13ac26547e98cd6)))) (q (q (q (w 0xa3429847fb8d32 0x1f7623287dc9003 0x202635c83610b55 0x75402281b90359) (w 0x8e411988f49033 0x20f619283169077 0x2126164844101a5 0x8f43b0484b887a)) (q (w 0x294267484d91ee 0x214e1af885890a3 0x11c2024c04910c9 0x183a238c45b10f2) (w 0x54c01187830b12 0x20ec0d283490412 0x8c411c8471087a 0x21340f282930a56))) (q (q (w 0x75447b87890ec2 0x162625681d9008a 0x183c0f2852b0b75 0x6941a4884d0526) (w 0x8e411988ef08e2 0x7c46081530142 0x7640ea80450b12 0x23dc14984ad0f12)) (q (w 0x15b21a4c761109a 0x16262c085710e82 0x183c0f2852b0e81 0x796303860b109a) (w 0x7921a4c2930692 0xa4c47b834902fa 0xd261cc862483cb 0x6aa1fac3f50979))))) (q (q (q (q (w 0x1362458489009a 0x1aaa0f2c1e50f01 0x3f21b1c5a106c6 0xa4c0f2878103da) (w 0x128a07ec76111ee 0x23220f2c48b0652 0x4c2c042938026 0x16063788009001e)) (q (w 0x55a2bbc5770a49 0x10f4004800f0026 0x1d8600981508b77 0x1acc2f4855b0df9) (w 0x156e30587090da2 0x11be23782fd0fa5 0x182a3c1c3f10979 0x504153478988d2))) (q (q (w 0x20ee0c784268fa7 0x17d22b9c1e30ae5 0x12a4248484d81fa 0x7940df848a90b3) (w 0x21962c9860090c7 0x200e1f288030a2d 0x1822436c3bd084d 0x91c2dd403f807e)) (q (w 0x9042dd486f849a 0x4c2d8487f846e 0x171400485c5001e 0x4c00481528b63) (w 0x8e42dd87fa9107 0x10743544885847a 0x3c004861c910f 0x99230ec6ad0026)))) (q (q (q (w 0x1ce431a46ad81fa 0x224607785e08e73 0x11e20e6c0fd0399 0x1b1a23cc50d0342) (w 0x992453c6ab0616 0x142412d42658a1a 0x224607c889084b7 0x14c245cc30b0829)) (q (w 0xfcc31048bd8a82 0x4c004857b0cf2 0x2433c48bf801e 0x1632464c00f0026) (w 0x1742098c131025e 0x1682468c0f501f2 0x5a090c121024a 0x1b6446448d9801e))) (q (q (w 0x4c004856c9193 0xd022b6c6e7001e 0x30c11243418836 0x98e07e826291bf) (w 0xffa471c1230539 0x166087810b00b2 0x1612473c28d1099 0x84c10084d30aca)) (q (w 0x110c21f84fa8403 0x1596006820a89a7 0x176a474c1f1054d 0x23c615b82b5057e) (w 0x1f6a47fc1f3054d 0x143c1f347db82ca 0x248e0be837087cf 0x78e26a81e30b09)))))) (q (q (q (q (q (w 0x75a191c323092d 0x1e43d144978352 0x161607e829c89ab 0x14c229ec26f0a7a) (w 0x1a641bf493781fa 0x24bc2894939899e 0xfd613883f48a27 0xcbe28180fd065d)) (q (w 0x1aea3e9c1f10fa5 0x9b42c2493b8a1e 0x24fe07e8722927b 0x96a4a0c5470541) (w 0x135c292425b81fa 0x20ee39d883a9287 0x11e24a2c50d126d 0x124c23b44798616))) (q (q (w 0x2526077825a928f 0x252e39d89370cc5 0x82a4a6c43111b9 0x1374292494f814e) (w 0x1b042a2894a92a3 0x1af6331893b0d7a 0x200a49dc26904b5 0x1d7428183f101f2)) (q (w 0x1d7628180fd01f2 0x12360d981bf0919 0x200e10e821b0a45 0x1b3a4a5c43110ed) (w 0x1b524a9c4ff0a02 0x19fa4aac70f07e2 0xfc43684957902e 0x256e03a841e92b3)))) (q (q (q (w 0x257621383df0a59 0x13f627f84fd0dfd 0x1c2203cc07903b5 0x1b5227fc53b0a8a) (w 0xd7c2d3486d90da 0x1b7a274c4e90b3a 0x1404298859d8a72 0x1b524afc6e50d8e)) (q (w 0x64c0ec4961877a 0x25960f581d692c7 0x167a4b3c39d083d 0x5cc0ec496986c2) (w 0x5cc4b1496b83de 0x5ac007888292c7 0x1dc43fb85ba9107 0x142c37f496d89ae))) (q (q (w 0x151434446ff8a0e 0x1b7a4b8c54912df 0x25c434089738a8e 0x25de1de881292eb) (w 0x10124bcc23f0011 0x142c36e497b877a 0x209e0ef882692fb 0x10a24bfc4e90855)) (q (w 0xfac415498189d2 0xb2c200875e9307 0x256438442c98592 0x16ac1f8859e92b3) (w 0x261e2348688930b 0xed249ac9350c21 0x174c33f498985d2 0x263636483f89317))))) (q (q (q (q (w 0x1bf44c7c3f301e1 0x26462f4860b0da2 0x264e33288230ced 0x264c391881b0dad) (w 0x206e40d86669327 0xef443249958dca 0x103a432c60f0c22 0x25dc2eb49978a1e)) (q (w 0x1c8c36349778cea 0x140c36b49998cce 0x267631185309337 0x267e30087230be9) (w 0x19c24b6c0d512d9 0x25cc14e49a188d2 0x1e224d1c5e304da 0x192a4d2c5d107e6))) (q (q (w 0x1e2a4d3c6bb0186 0x23923c5c12b0a92 0x18d4368812b0a92 0x257429848e5851a) (w 0x1b3c28286d29353 0x4c46c46ff8dfe 0x1c07f48d98012 0xff444749ab800a)) (q (w 0x143c4cd488f8502 0x26b628786d09337 0x18d43c581df0ce1 0x1eb4380478b851a) (w 0x1e2c4cb88e48f5b 0x126c14089268f17 0xaa4155834091cb 0x1e2c4b988008553)))) (q (q (q (w 0x200628786c68683 0xd063c586670682 0x1e2e2998199106d 0x183241bc5331169) (w 0xd042fa460d90ce 0x1b5c2858702916b 0xef4279495392a6 0x1ac424a86b292e7)) (q (w 0x265e1f98468892b 0x3c00480130af5 0xa0413f87e88af7 0x1524391860084ff) (w 0x22d41a085f10516 0x2400985708a93 0x143c30045f1801e 0xa140e0810c916b))) (q (q (w 0x122c0da804c935f 0x253c26549b18a66 0xc9c293494f8992 0x26ce4d880d30912) (w 0xd061a085490c05 0x196a2a4c5331365 0x26d633f89b38a1e 0xd7c34449b78a62)) (q (w 0x26ee08f85d89373 0xd0433f89b31065 0x21060d088409067 0xd04340896f1065) (w 0x20ce20085268683 0x175a4b7c1b31105 0x141438149b3823e 0x26f634b86b88a0b))))))))) (q (q (q (q (q (q (q (q (w 0x15ea148c2910be9 0x167437240ef81de 0x27061858632937f 0x270e35586df0d8e) (w 0x271606a80131271 0x19b433887d10ce9 0x9ec13b85ba938f 0x19d428687009393)) (q (w 0x182428685f49397 0x47c094858e8a1b 0x9ec13b8580939b 0x2746127877c939f) (w 0xa9a4e9c341133a 0x35449c49d58286 0x17ac2c386d49273 0x161e33a87010e1e))) (q (q (w 0x14c22f6c5ed0c21 0x254c29849d789fe 0x16844e186dc93b3 0x22ec2c849c38c06) (w 0xd7c21948bb939a 0x198403585f4939b 0x274e47c89d293b7 0x165c2eb89030ced)) (q (w 0x1d4e4cd87529207 0x26c40f284411105 0x19824cdc5330b76 0x253c2b749039206) (w 0x26c4220851d0026 0x147613b827b1392 0x18ca2b7c8b50be9 0x1ac19e48b58612)))) (q (q (q (w 0xc94019836c93bb 0x3ba4efc093011a 0x23bc4d8825b0882 0x272428e87e907b6) (w 0x3be134827b04fa 0x20400d883d0129 0x7043c989df008e 0x50c15380ef1336)) (q (w 0x91412589d30a66 0x22d400b425b8682 0x4c00784910ae2 0x13422088830012) (w 0x14cc30e88ef0b76 0x22d63be8980907b 0x1b7c38883630971 0xfac2738431116a))) (q (q (w 0x126c2a485270a46 0x3bc1538117107a 0x1df4122824b13a6 0x3be12d8341049e) (w 0x1ada12dc2910c01 0x96e12d89dd117a 0x1c242d586330c21 0x96c48185030d72)) (q (w 0x26543be84e91176 0x3bc3be899284b7 0x3be1a0824f103a 0x1d6429183270f71) (w 0x220c00788368523 0x7cc2dd804d0882 0x213c2cf404d8a66 0x15bc4e3850f0d52))))) (q (q (q (q (w 0x37c1da82cf0a62 0x10c4025871f0216 0x139c18b87e3083e 0x1df4291888f09a2) (w 0x6f40b382a3054a 0xacc0df81b30916 0x13a429981f7091a 0x92c12280ef009a)) (q (w 0xd044e9881d049e 0x2074127877d1332 0x93c3be89930682 0x96a025c341103a) (w 0x1234184804b0522 0xa8c02681f7037e 0x9143be80ef054a 0x274c299824f0496))) (q (q (w 0x12e1a0881d0c6a 0x13635c8501110d 0x220a077c5010b3d 0x16ec29988371092) (w 0x3be07785aa84b7 0x17fa148c9970c01 0x182c307859112f6 0x46e08d85e28973)) (q (w 0x12e1a0823b0095 0x2400986270ae1 0x9f446482c9001e 0x14c22a4c27b04ee) (w 0x188c1a089d1103a 0x1fa428485488ae3 0x207413d82770a3a 0x1b4a28ec5710682)))) (q (q (q (w 0x143c28486cb138a 0x152620e87e90b76 0x189e2cf812910d9 0x19c4319c3bd0fb9) (w 0x189c28786750cda 0x148c1f584e70ee6 0x6cc0df81f30eb2 0xa9c4cf85310a92)) (q (w 0x1df420e86bd1332 0x91409f824f0f73 0x15c41a0881d0096 0x143c4bb47e38a3a) (w 0x126c29383eb0c4e 0x1af4298856f0a92 0x50c08b877d083a 0x2074122824f0f72))) (q (q (w 0x12c2b8851d0fc6 0x1df440e89990682 0x275a025c341049e 0x257c0258753103a) (w 0x1742025c04b103a 0x12e228ec60107e6 0x92c02544b9883a 0x12e1a0823b0682)) (q (w 0xd0620e88650bfd 0x141e283850f0ce5 0x152609581250b71 0x15c62e087230b6d) (w 0x141c33285090da5 0x4ac09c85ae8a0f 0x170428785b68c4f 0x192c28786428f73)))))) (q (q (q (q (q (w 0x20e629988388fc7 0x2ec29883bf12b9 0x16e42a4867d107b 0x724025867f0bee) (w 0x1602424c41d0ed6 0x7cc0fa884f8466 0x24e2432c141054e 0x8cc436c0130b76)) (q (w 0x50415381f303ea 0xc841c1898c9107 0x1064215842706ca 0x23ca1b2c6910b3e) (w 0x7d411984198026 0xd940a082a703e6 0x1dac41e86cb0daa 0x9f428886bd0202))) (q (q (w 0xd960e4804b031e 0xd940e4804b0ae1 0xd9620e876b047a 0x9f430288830971) (w 0x18341b2823d083a 0xd963b583650c02 0x4942c681f30b61 0x8cc4cf84b98252)) (q (w 0xd9408b82a70326 0x1dac0e4804b04fa 0x19b439186cc86cb 0x1b5440985ea8c1b) (w 0x177c40986ba9107 0x1b44232860c8bbf 0x188c27984630e3a 0x201c29882cf0a0e)))) (q (q (q (w 0x177c2b88883107a 0x724025823d031e 0x177e1b2841d0ed6 0x17fc2d7851d0fe5) (w 0x10740e4804b0bbe 0x47c2d6451d86ca 0x4bc2e845df824a 0x14742efc5df0b5e)) (q (w 0xd960e4804b06ca 0x212228ec6eb0be1 0x21ec360436586ca 0x204c44345f18d4e) (w 0xf1c35b45ff8bba 0x16cc4c8460d8b7a 0x10ac1af87328dd7 0x1c622ffc5ff084e))) (q (q (w 0x24641f9871d88d2 0x12c2ff89170c1a 0x1c622ffc41f0392 0x8f42ff47f386be) (w 0x201e28588b68bff 0x72402585df0bfd 0x204e43d851c8bff 0xfac3ac814109d1)) (q (w 0x23fa424c4270856 0x212430e48838282 0x10663658418911f 0x212644788491025) (w 0x1c02447c3c70ce9 0xfac44485c9078e 0xcf423483090616 0x14cc44184e90e32))))) (q (q (q (q (w 0x160245ac60d04fa 0x1ac45a85b1078e 0x8e4424860d1232 0x7240258233047a) (w 0xf1c2c648498bfe 0x10a430683610b52 0x8e425c48b5884e 0x212408b82a70466)) (q (w 0x17fc13e81c90096 0x1644202860a9093 0x23bc3078883078e 0x9f4119823d0472) (w 0x72402585af0bfe 0x211c30748b79092 0x8e40f988ee908f 0x4dc15385910466))) (q (q (w 0x21242d788b7022e 0x72402585ff04fa 0x1a1c440867e8bff 0x26e421483eb111a) (w 0x724025854911fa 0xf1c4dc842a9093 0x15242dc82410d16 0x2052440c1c90096)) (q (w 0x8dc292868b07d6 0x2204424821b043a 0x152447685b90cf6 0x12c1b285ff0bee) (w 0x190433f48498392 0x152442485d91372 0xd942ff85f70cf6 0x23621b2c1c90096)))) (q (q (q (w 0x4dc2c745ff8b46 0x18c2098c1310b5a 0xd844c283f11106 0x1c3a1b0c42b084e) (w 0x16c22c7c5cf078e 0x8cc4418865078e 0x223c2db4641847a 0x107438e860c9093)) (q (w 0x1e440e4804b031e 0x221c3534865884e 0x109c1f888089103 0x25a444048098856) (w 0x261420289589103 0x259c4404405884e 0x22d41f8858e9103 0x2206440842a910f))) (q (q (w 0xfdc44188130c39 0x12c48c84271102 0xfde11e82330392 0x1ae2404c8871011) (w 0x109c48883f106c2 0x1834488871c86c3 0xfdc40483610c82 0x8f411981c90096)) (q (w 0x1064441840486c3 0x12c0c784270f22 0x2ec4d443f78392 0xfdc1f885cf0d8a) (w 0x10741a0818f084e 0x12c119823d06c2 0x16421a0c2390392 0x16bc477813703e6))))))) (q (q (q (q (q (q (w 0xa9c11982390972 0x7240258341022e 0x12c48c89248683 0x244443243618392) (w 0x205c20c436186c2 0x18c42d88581078e 0xd840e4804b04f2 0xd861a08233047a)) (q (w 0xa3c13c81250b61 0x12c1b085df04ea 0x1b42147c3410392 0x1fcc306434188d2) (w 0x1e441b0c4270852 0x4a409b85ae87ef 0x1644092858c826f 0x8e414744b9826e))) (q (q (w 0x1ae424a8518851f 0xa3e3b5828e892b 0x17dc2a489570d19 0x7240258365051e) (w 0x19ec1f889868a33 0xefc33e841d0cfe 0x15242dc868d0a32 0x12c1b2828f0bee)) (q (w 0x7cc274428f8392 0x14663b5853086cb 0x1906354887b0da1 0x14c233ec0d50ee1) (w 0xefc320471d8a0e 0x1906092876b107a 0x1b5436887410d99 0x14d441e86410956)))) (q (q (q (w 0x4943b5829b051e 0x1c72320c23d077e 0x141438647f38ed6 0xd8227ec53109fa) (w 0xe5c412450587d6 0x22ac1ee470d8586 0xee41d982d908a6 0x1c3439e48138456)) (q (w 0xd9c0f084328e1b 0xfc423486c08e7b 0x1a9e35d86c50d4e 0x452432c3f108d1) (w 0x9e402a81c7054a 0xfac1b28428854b 0x9e402a82a5038e 0x162152c15707ee))) (q (q (w 0xedc1dd897f0282 0x26ac06782310052 0x121423e8279054a 0xa6c1478901110a) (w 0x1b9a02cc233016a 0x35428e858110be 0x10ac4048918854b 0xd9608a814109d2)) (q (w 0xd941ff8331107d 0x121613c8055034e 0x16c0e28317091d 0x14141b2448f836e) (w 0x9e4242848f06cb 0xfdc02c84c7054a 0xdf41bc8233016a 0x14d411e883501b2))))) (q (q (q (q (w 0xa6c14786410d4e 0x15c1fb4059824a 0xdb44bf81f30122 0x741dd83dd058e) (w 0x23141dc83b305b6 0x13342dd822b118e 0x164119870d0992 0x36441a823d11e2)) (q (w 0xa3c09286410d4e 0x20542c340598536 0x3e442e436d8f22 0xdb6092836c87ef) (w 0x18c43f483f107ed 0xd921fbc7530832 0x8c4067815d00aa 0x2404442845504f2))) (q (q (w 0x121611980b511e2 0x153422ec8d708b9 0x59c02d8055059a 0x123c13c8364891f) (w 0x131c114822b07ee 0x36411980b5090a 0xde41be88f10a6a 0x1a9c11e837506da)) (q (w 0xa6c14781250c82 0x16429a84b100b2 0xd960e4829b051e 0x114c2758397075d) (w 0x8cc4098901099a 0x1a9c11e853501b2 0xa6c14781250c82 0x22ac412436d86ca)))) (q (q (q (w 0xdb415785db0586 0x16411e88f106ca 0xa3c09286410d4e 0x16a202cc2390536) (w 0xf1c38c87010e7a 0x49406c84050b1e 0xa6c147869e86cb 0xabc480436d80b2)) (q (w 0x9e402a8112872f 0x12160a08612880b 0x8f4115836d072d 0x16414d828f103e) (w 0x1b140c7881686db 0x123e09280d90d76 0x3541fb83750f19 0x65c18183b687ef))) (q (q (w 0x22b41db41978072 0x1dbc1a2836b06d2 0x1bc0298090868b 0xf72037c76d032e) (w 0x1cc1db87990606 0xd1403782e1093a 0x14d41fb816703e6 0xd941cb82090452)) (q (w 0xdb4247869f055e 0x36414d828f103e 0x8f411980590c82 0x33c0ab40598472) (w 0xcbc2f5406f819a 0x1c12066c6750e1e 0x1ad20cbc7090d2e 0x4942d94345937a)))))) (q (q (q (q (q (w 0x1ada1b2c7070d6e 0x10fc22c4345868a 0x21ec0cb870686d3 0x16411e876b068a) (w 0x207c27e4197824a 0x1dac0cb829b051e 0xb7c1db419780b2 0x163c3c3870a85bf)) (q (w 0x16406c876b047a 0x1f3a02cc197078e 0x1d820cbc0d50012 0xd16007816b0012) (w 0x1ac21b5c27b01a9 0xd7c2938661128e 0x109c21583eb0e66 0x25fc21685bb090a))) (q (q (w 0x13d4231822c86db 0x133c26883a50756 0x20d40e4836d0a4a 0x22fa116c42707d6) (w 0x8b41b6c27d04f6 0x17c421383eb0ebe 0xa6c147869f0456 0x17c2116c2390466)) (q (w 0x21cc1ee4397824a 0xecc1dc82f508a6 0x1aa41f985dc87ef 0x25fc242882b0dd6) (w 0x115c2658443001e 0x8c40c0845502a2 0x1dbc11c869f106a 0x8f41fb837d0466)))) (q (q (q (w 0x60614d828f0a6a 0x128430e827d0dd5 0xb3416c845c88a7 0x9ec29285230662) (w 0x131c102845302ce 0xfdc1bc81810452 0xd9411683970ede 0x1a7c119823d0472)) (q (w 0x190409280d9106a 0x16414d828f0a6a 0x8b631e84a08303 0xd964e4847d0a4d) (w 0xb3424c836d0a4d 0xad41d283ab060e 0x1d7c1b284cf0d32 0x10ac01683eb06b2))) (q (q (w 0x12c42f880dd084e 0x11b405b81250392 0xb440f899c805b 0x8cc11e82390456) (w 0xa3c29a86410ed6 0xb60c080590536 0x1aa21b2c27b112d 0x1f521b6c6610a1e)) (q (w 0xf7438b82c10632 0xe5e00282e10c76 0x1afc360885f0d85 0x126c2428832874b) (w 0xb04162819704f6 0xa44bf863b07ba 0x1dbc11887cf000a 0xa6c14785350962))))) (q (q (q (q (w 0x8141b240298392 0x3641bc8029054a 0x12c411c8233005a 0xa6c14785350392) (w 0x60411e83a500b2 0xf72014c1250c82 0x65c17a849b0fd6 0xa43c683b30772)) (q (w 0x3640e484b1074a 0xa6c14785350c82 0x8cc016818100b2 0x1f3a014c239047a) (w 0xb63b78231072e 0xa440f86230a31 0x14c2014c29b051e 0xa3c41a823d1396))) (q (q (w 0x62a0c0c3c70536 0x273c2c084690936 0x8f411c87190c1a 0x14d40e484b10466) (w 0x159a0c5c29b051e 0x84413983ef0a9e 0x2104132820f07ca 0x6bc48c837501f2)) (q (w 0x1eb43808581099e 0x212435086ef1396 0x21dc11e82390456 0x7240c5881f055e) (w 0x14443b5829b051e 0x1ac1af88548317 0x1c640c7860d076e 0x244a0cbc3bb047a)))) (q (q (q (w 0xb5401682cd040a 0x16041db83b310e6 0x63c37886a3139e 0xabc43b823d0472) (w 0x6040c58197103e 0xeec1e183c5078e 0xa6c14781c90052 0x16409280d90ed6)) (q (w 0x247c33240298fe6 0x1663c485fc805b 0x17f41af823d108d 0xa3c29a860b0956) (w 0x16420c0c0290536 0x6042ef8137090a 0x364119823911de 0x201430540d98052))) (q (q (w 0x364303823d0c1e 0x91446c40298052 0x7da06cc1290b46 0xd9c3da4137837e) (w 0x8ec2b8418188ca 0x15ea014c0290ed6 0x12f4368418b8bca 0x179c23c85dc832f)) (q (w 0xbfc01c41f78bc2 0x12a049c08d0126 0x1074026404b880e 0x83e07e8266809b) (w 0xcea132c0fd04c9 0x129c38d42678826 0x1e6257807884e7 0x11ea152c53312c5)))))))) (q (q (q (q (q (q (q (w 0xa2447142ff8a16 0x60629f81808513 0xc8a0bbc34f02ed 0x102418743238872) (w 0xcee14a87be861f 0x14c21a7c50b1081 0x10243ae43978836 0xeae14b88de874b)) (q (w 0x201a0ffc0fd03fd 0x151c41343b98826 0xd3e07e834e87cb 0xe921fbc299072d) (w 0x3d445443a58a76 0x1b540c086d0880f 0x199a0c0c6cd0b3e 0x160c3724409926e))) (q (q (w 0x1b7441a86da8827 0x165c287859e8837 0x115615a84c888a7 0x115e03081e10f1d) (w 0x267222ec0a1099d 0x12b4238447981fa 0xef4333447b82fa 0x24dc33a448f8cc6)) (q (w 0x336066860e893b 0x22ec2d0811b0c05 0x1b941de86c48237 0x12b613c86468943) (w 0x2472258c1190bc5 0x245c2f144bd8476 0x254c49b84bc899b 0x13d60d281d6897b)))) (q (q (q (w 0x1ce401487811035 0xa437284bd040e 0x12f625e82070e72 0x12f441a878113b1) (w 0x176a25ec4bd1236 0x40a544fd8732 0x5340ac85590abe 0x10dc21c84768003)) (q (w 0x6c410881890002 0x7341a7826503a2 0x2672000c0f90342 0x143c366414b8f02) (w 0x1f241b2414d8cda 0x1b7c37188c90e2a 0x110406a84ca82b3 0x6261b285230b76))) (q (q (w 0x52c119823902b1 0x52e25e87390052 0x1b820acc92f03a9 0x19d20d8c6670a12) (w 0x81c3114211891e 0x199c43d866084cb 0x14d4257853101fa 0x81c311814b022e)) (q (w 0x504399434f8296 0x1b7c213842b09d2 0x45c29a84af069e 0x1f7428e434f8296) (w 0x1d8c11c856d0b02 0x12f40a5834f0466 0x24dc11d85b6869f 0x188c24e8409078e))))) (q (q (q (q (w 0x52e1a7814b040e 0xee21a7c23b0b61 0x2514333440981ea 0x221bc7390052) (w 0x106a21cc06b01fa 0x111439c8029086e 0x9ec47f441b8296 0x60358000886f)) (q (w 0x52e0a5891b0835 0x79220dc06d092d 0x189c2fb447782a6 0x4e42db44978a92) (w 0x217c2db449d8cb6 0x1cda282c66d097b 0x239c32d450b84de 0x239c344454d81fa))) (q (q (w 0x157e3a086848ab3 0x157a133c35f04cd 0x23e42dc455f8296 0x239c0a5855f078e) (w 0x26da2acc14b0ab2 0x156431a814b0f2e 0x198439186a88abf 0x15640a589b68acf)) (q (w 0x185c28786208adb 0x1f9c21087408ae3 0x77c2af812b0c0e 0x10862ac86350ada) (w 0x14c22afc9bb0bed 0x10843388559135a 0x9942ac85308843 0x4ac2e842658842)))) (q (q (q (w 0x26d2210c55f0266 0x19c22acc56f0256 0xa34307455f935a 0x9940a585310d16) (w 0x106e254841a851b 0x15b633a850f0da9 0x14c2132c265051a 0x28c428428d8a9a)) (q (w 0xc5e1a183168147 0x4e609d81390b19 0x1a0a09dc39907fd 0xe921a1c6050256) (w 0xdf4267457b84de 0x104433045838412 0xda61b488a08b0f 0x163e15d82b10e59))) (q (q (w 0xe642ed837b10b5 0x55c0ae847686f7 0xad400a88c282af 0x1cec2984399856e) (w 0x1ae41dc86d688ef 0xc9c18a45a38e06 0x65e0cb86ce862b 0x1796011801f076d)) (q (w 0x19fc34383f50d19 0x179a1fac6890bb2 0x3c42eb45e78772 0x3c633286610cde) (w 0x1cec41645f18bea 0x229c20a86028c0b 0x18b42fb44158dba 0x170c09086028c27)))))) (q (q (q (q (q (w 0x4ac33f41218972 0x105620a86c68973 0x1d22214c73b0851 0x22e4305461d81fa) (w 0x12e625c86008c4f 0x17da0e6c1df0399 0x4662ec85b90232 0x19fa2d6c1230b59)) (q (w 0x1cec213463b919a 0x19fc13781968c7b 0x19060958468832f 0x191e39d80fd1045) (w 0x198e16082c307fd 0x168234fc73b11f5 0x4d609c85c3026a 0x54a09cc8b90d0d))) (q (q (w 0x1b1a0a9c0710412 0xcc409d46a78972 0x24da09dc6390862 0x10b427e46b58e76) (w 0x1c04f898889fb 0xf8e39d83e28d77 0xcea360c37d0415 0x27c30d41e183c2)) (q (w 0x13e03e804e8d8b 0x66a373c4d30fbd 0x13220cdc32d0666 0x11a2375c4fb089e) (w 0x24ac30546f1824a 0x132c12386c08e17 0x1772360c23d0992 0x180a2f3c2710bce)))) (q (q (q (w 0x18142fe470d88d2 0x1c8e37583ae8e37 0x16b2396c6f10b81 0xd7c36845ad823a) (w 0x27435a47338d52 0x167435a473d8ea6 0x14ec49b459d8ea6 0x16762ce87530e76)) (q (w 0x914256824b0b75 0x189c37e4749827e 0x3f420687088c4f 0x167437286b90ea6) (w 0x11e639d84788b3b 0x16fa38dc71b0d51 0x246421342db85b6 0x178a2dfc73b0d8e))) (q (q (w 0x47430144098812 0x47621086810bc6 0xecc461809f099d 0x1a1c4c785d88843) (w 0x1e341d384588bb3 0x10fe299843d087e 0x1d7605880c501d9 0x1dfc3b0c73b127d)) (q (w 0xcc443984008edb 0x1b1a31cc6390862 0xb0444c47878eda 0x1e661a086a88f1f) (w 0x1eb62fe835f0c15 0xfac3dac7610f31 0x18123bfc7870efe 0x4cc2f047bf8a1e))))) (q (q (q (q (w 0x1db425c47c98cfe 0x1aaa25cc77f0f0e 0x102636e86c70812 0x246c0cd804f02b9) (w 0xccc0a3825310fa 0x1db630289a4809f 0x1db430087570ea1 0x38438d809509d2)) (q (w 0x1dc422783b701c6 0x1d1c02782430e8a 0xccc10d82830376 0xe3c20088d3065a) (w 0x1fdc391837506fa 0x13ec20483150c46 0x12e407d83eb09ae 0x1e3c26b86e70b3a))) (q (q (w 0x13e08e859d0972 0x87c265837d0c35 0x15ac23388d7055e 0x135c27d84d3009e) (w 0xa72027c59d0972 0x1e3c37340e38a8e 0x180a18ac83509ae 0x1c6a196c6c70f7e)) (q (w 0x1e6428786050f12 0x23942dd4333865a 0x125c124824311ba 0xdd418a8333065a) (w 0xfac0278835043e 0x12e426b84fb0fee 0x268c340404f8b3a 0x1d3210fc11d01fa)))) (q (q (q (w 0x12a18ac3a90d8a 0x94c0dd874703aa 0xe3c469821b0506 0x3cc228844f076a) (w 0x1bac1da43338a66 0x6ec0cd898088a3 0xe3c20088d30506 0x8dc121814708a2)) (q (w 0xfac10f89710666 0xc5426b87f709f6 0x1e3c373873b023a 0x189c359414789ae) (w 0x125c3cb419b8da2 0x10544b8828f0336 0x1d1c11681d50e72 0x85406a82430502))) (q (q (w 0xabc26580f30452 0xfac0a3856b08ce 0x135c27d87f709a6 0x13c299859d0972) (w 0x18e437341478e76 0x11da10fc4d70f1e 0x25c43da422d8a1e 0xcb2199c375065a)) (q (w 0x25b41248333092e 0xbdc1da837511ca 0xc540a3821f0ad6 0x134c27d87f7009e) (w 0x16741f584b909ae 0x51e448820e809f 0x1aca0d0c1a105fd 0x1bf2107c6b70a7e))))))) (q (q (q (q (q (q (w 0x183a10fc7010a7e 0x83c10f86d51172 0xfac0cd84790a7e 0x83e39d85188337) (w 0x21e41db80251195 0x87e252843105b2 0x180217bc77d0ec1 0x1784368835f105e)) (q (w 0x1df417b86a90d8e 0x62217fc73b07d6 0x5a60b481630886 0x1b5436888210d99) (w 0x1084167842d0ec2 0xb3410f877d075e 0xff41fd827d02d2 0x1674027820705fe))) (q (q (w 0x64c20c432d8336 0x1d1443a82a7090a 0x17040c0813f114a 0x1b34378816f08ca) (w 0x1b1c36886010c96 0xdf417b86a90daa 0x5a4166821f065a 0xbfc1fe83fb04fa)) (q (w 0x66c103873907d6 0x5a639d859d009e 0x13c0b4877d0295 0x23a409041698e76) (w 0x1df41b08181822e 0x10620cdc6c70e76 0x4fc12287630496 0x1cb20cdc27d0336)))) (q (q (q (w 0x1b44300819b0096 0xbfc17b86a90d8e 0x5a4027859d07d6 0x143c468826282d3) (w 0xebc18a83b48337 0x119c22782cd071e 0xd9449382af0662 0x1b0412385bb1392)) (q (w 0x135c26984fb0fee 0x13e2ce804f02d2 0x1a2418588ed0b15 0x47c30041698d0e) (w 0x15041dd83eb084e 0xbdc2f086d50d8e 0x16fa131c73b009e 0x1b54363854111d6))) (q (q (w 0x98c1fe871f0b82 0x167402786cb07d6 0x20443df426385ee 0x66e26b86030336) (w 0x2ac05683770f7d 0x17a42e5835d0206 0x15143d686b30dd2 0x177c4688427084a)) (q (w 0xe740cd873b0976 0x2ae13483d10776 0x17042f0812f0681 0xc7405586a90d8e) (w 0xe541f5840111a6 0x98c1e8859d09ae 0x215c34140ab809e 0x1b642e2876904fa))))) (q (q (q (q (w 0xf441e680ab0ad6 0x167402783bb04c6 0xffa027c73b07d6 0x1a6a055c2bd057e) (w 0x211429984890772 0x3e4055851b09ae 0x1a3c1cc84c90bf6 0xac415f82b30d26)) (q (w 0x13c15b82bb056a 0x4b42e8404f87d6 0x2ae08c85ad0b5e 0xa7a056c73b0519) (w 0x1fbc30541038516 0x1eba08cc73b0dfa 0x1ebc322412d80d6 0x4be3b588ed0d0a))) (q (q (w 0x16420cdc73b101d 0x4ac2fa42638d3e 0x11d2145c65b0cce 0x19c41f1837509fa) (w 0xfac330866f0cee 0x1c2c1f2429f809e 0xafe47b84768577 0xa7e027829f0cc9)) (q (w 0xfac32d86410be9 0xbde33386710cc2 0x8f429c88f70c51 0x19bc33b867105ee) (w 0x199414f804f0cc2 0x1d4c146429f809e 0x13c33b86750a6e 0x1d2425e428d8e76)))) (q (q (q (w 0x4ec333837b0cda 0x12a4338828d0cc6 0x19d4335829f0806 0x17bc33b413b809e) (w 0x1d4c39d86750c6e 0x14c2146c13b009e 0xa34333802911c2 0x19d429b813b0e72)) (q (w 0x1cec02786770ea6 0x193432085f28277 0x3ba146c6490ca6 0x4b430540ef8252) (w 0x26fa096c6f70ca6 0x103c2fa429f89fe 0x13c3a9865b0cce 0x199c206867085ff))) (q (q (w 0x23dc02786610ea6 0xc7612685ba862b 0x4ec18a823d05fd 0xbfe314866e8277) (w 0x199c2eb81331305 0x1bc42db41338e76 0x151447b82fe862b 0x199c33086650ce2)) (q (w 0x13c17b42ff809e 0x17d408f89a085ef 0x199c33083eb0bae 0xc0410f432d809e) (w 0x10c06f810a843f 0x77404a808d0e7e 0x1d7430b8051039e 0x11a409485970066)))))) (q (q (q (q (q (w 0x16dc09f83cf05b6 0x5bc2fa89db0de2 0x1ce4338821f0cda 0x190c33083eb040e) (w 0x15ac1fe866705fe 0x23dc13e804f0cd6 0x1cec09d82f7065a 0x1504094869e8067)) (q (w 0x1f4c025831480a3 0x17d433880510b2e 0xbdc196827d0066 0x198409d83eb0cea) (w 0x1b9a019c04f0cce 0x196c26b878f0266 0x12744d0408d8eaa 0x239423585bb0492))) (q (q (w 0x19ac1f5808d0ad6 0x253446e84d70cce 0x1e3c41486e6811b 0xd7c2a284d707d6) (w 0x4ce39d86670ce2 0x9f423582470311 0x253404681330ad6 0x198417f803309ae)) (q (w 0xce09d804f0cd6 0x1aca046c73b1179 0x4ac2f941338f2e 0x16ec33e412b8c9a) (w 0x16dc42484488277 0x17d433a85410476 0x13c01982f70cce 0xbda0c4c73b07d6)))) (q (q (q (w 0x197c0198189047a 0x1cec2154033809e 0x62639d8422809f 0xe7a0e7c73b0741) (w 0x1cec1f4421f8e76 0xbde39d833c85b7 0x1a5a17fc73b067d 0x1cec43343018e76)) (q (w 0xcb639d8634862b 0x1cd2198c73b0ef5 0x1cec4a243338e76 0xcfe39d8868867b) (w 0xf9a1a0c73b0e71 0x1cec411435d8e76 0xdde39d883c86c3 0xa2147c73b051d))) (q (q (w 0x1cec38e40298e76 0x52e39d814a86f7 0x159a132c73b04c9 0x1514382439d8e76) (w 0xe8615b8454873f 0x73a1dcc0bd039d 0x13643fb43d1859e 0x86010818687c7)) (q (w 0x1b421f2c8910d59 0x33c31f41198232 0xfbc21443e7883a 0x10741d943e986b6) (w 0x107416f43fd8d76 0xffe04e847685bf 0x452201c53908ed 0x8f40a5440f8112))))) (q (q (q (q (w 0x12600680488297 0x108629785290f75 0x108e29785290afd 0x18f218bc325062d) (w 0x1ec3e14425878e 0xa3e1478680884f 0x1394215c21b0a49 0x6ec0e080948893)) (q (w 0x3c00482928383 0x113e03182f68527 0x178a07cc0f905b5 0x25d434086670f6e) (w 0x11464ba847685b7 0x1a0222ac9750851 0x34a098c131026a 0x1d0a192c489064a))) (q (q (w 0x14e435c44758246 0x12760d2896488f3 0x13a056c9750159 0x12ce27982a10966) (w 0x182a016c02d01e1 0x17442fe86030522 0x1acc0e686b08523 0x7520e6c6610cf6)) (q (w 0x25ba010c1d70042 0x25d402744b98326 0x136614d8450897b 0x1a02272c431106d) (w 0x1df423b44fd8a92 0xee61e083b889ff 0x18f20f0c06103c1 0x6a442c43c1877a)))) (q (q (q (w 0xa5c42645198626 0x14de42488528a63 0x14a421483e105ed 0x11e02383168a73) (w 0x1b4218bc08b081d 0x4642f4440f88ca 0x1b6c09285c68233 0x48c27e45498c0e)) (q (w 0x125c091c5c30c06 0x1b6c1bb85c689fb 0x159e36686070d7e 0x1a322bfc29f08ed) (w 0x17f22cec70903be 0x180c49a860b0e1a 0x16fe49a86028b5b 0x1b7a2e2c3430db1))) (q (q (w 0x18421b1c4e906c6 0x17f430185f70576 0x14c04942bb8c16 0xa841474053800a) (w 0xa3e4ba828e8127 0xca2e3c3610d8d 0x18f22f7c5331146 0x17bc0c781810a82)) (q (w 0xfac40184e70476 0x23d20c0c5230a4e 0xb24151c5330546 0x9ec13e82770472) (w 0x8e415141818302 0xa8e220827b04ee 0x14742ff83330b61 0x14cc47a81f10476)))))))))) (q (q (q (q (w 0x60411c84410466 0xcce38c804e8593 0xccc04680fd0a09 0x1012046c5410dfe) (w 0x132c34c851b016a 0x12403b84e9011a 0x45c0b28011001a 0x75c0a2849b055e)) (q (w 0x1d8c29981e90372 0x542b585768093 0xf640c783070b12 0x1ec20e83470696) (w 0x150401a81450092 0x6e40eb846d0882 0xd63b1853303d2 0x19b433884b50cc1))) (q (q (w 0x1de31184768093 0x1d402480fd0a82 0x8a40bd81d7006a 0x248c24d81b90476) (w 0x8e416481e906e2 0x14cc0c084930546 0xd7c48c804e806b 0x1d42f586b7131e)) (q (w 0x270448c4049890a 0x1b0a03ac367009e 0x1adc20e86d506ee 0x183c02485a900ea) (w 0x1df4383870103ae 0x3f4299849b0372 0x1d8c08b81e90cea 0x12601a823b0b9a)))) (w 0x1d8c08b877d0c79 0x139c2f7818f07d6 0x12429381650a46 0x24c23b04f6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909093241120251830303),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,109412682498185),(16,71939572589096243238879400),(20,869295341987176495),(22,1053955572971814943),(25,133605495595214),(26,626472621507335678327390150753),(31,133606165790750),(34,1071953480082833547),(35,14027415695),(36,626472621507335678327390576737),(37,14966702233),(38,1135029716073275470),(39,576514084523606048),(40,4464548965584403161105),(41,435807186068978857755702050955),(44,927794855726546974),(46,544755278406032920444406988938),(50,936862535504150670),(55,1022435325195247754),(59,15704522814),(60,932341341542989959),(62,113261375783055),(63,117659959230615),(73,552179292712705930623476686880),(78,16913465473),(81,133605830647955),(85,105563586494497),(86,1572986),(102,1135043456009175090),(105,8781713157805590560972),(106,1026919683100868776),(108,477896845173195353846318374943),(113,508942496182009888),(119,9297807599122430304287),(120,8634004053787389935647),(121,134156727894198),(124,4501415426636164587551),(125,1278107),(126,516155),(129,4722875425365692899360),(140,1053928083101188175),(141,10470162465),(142,12886179873),(144,10201727009),(145,105563317600289),(147,12886081569),(149,100059920646177),(150,69519949747130600958320682),(151,69520835551190734189486122),(152,864776900563828769),(153,927784408554266656),(154,83572547919905),(155,1067450430144184464),(156,579413970219510251416828993567),(157,76473745663674068514472104),(163,5755933622590868111391),(165,122058744193152),(166,15436046438),(168,873790146729820294),(169,4929105909737559610537468450955402),(170,873796743799586950),(171,76171108344353298612043910),(172,8781704118167319969958),(173,873791246241448070),(174,873793445264703622),(180,579418205149254745556691451951),(181,107214464712872),(184,194621209395299),(186,8781442908838773792903),(187,70730536080009972552138919),(191,117657945710681),(193,819750800968704134),(194,1035923583082487942),(195,1035927981128999046),(196,576514084792107088),(197,810742502202245148),(199,136353804386393),(202,1071983720075288745),(203,8633940986350176780347),(205,436892599530545169),(208,3948044634570407501871),(213,95669055742090),(214,128654404575370),(216,16241352800),(224,7674696810111240904840),(229,1026942225639629000),(230,8634004073577659621390),(231,48384350666774),(240,4169428061659701960721),(241,20605407258874308076646580062158987298),(242,9298230999068712468650),(251,70729761208635094513082396),(255,63225878470678),(256,36272091640008663909163026),(257,11289920815357093109778),(258,16443400371),(259,15772401839),(261,100067639189650),(262,133053122248883),(263,8590934063),(264,136353803870266),(268,9298212923638247186507),(271,48384350765078),(278,70374851592251),(299,136352328237208),(301,71032620078056829302931594),(305,43526052309509266626314270),(306,9150621010532305469537),(307,4169446099150908809286),(313,8670969627573977489550),(319,1139514620849135674),(323,576496490391183392),(324,4722659249834464370713),(325,12885377057),(326,927841584970997814),(327,1004408282301333551),(328,113260166905886),(329,589328374629706489465985630350),(335,2064513),(338,1004403333962997902),(340,43435205845006),(343,15705358563),(348,14794739153262386675778),(349,9298212968725001658398),(351,12214861946),(361,468430992672743503),(363,1062978716488294539),(365,864776896805060640),(366,136902151077918),(367,1040450275608486038),(369,129208119345182),(371,896308694488260742),(372,1035941177416278150),(379,43985767317518),(383,43985767284750),(384,68727597850686),(390,12175328519691929477130),(391,4722803382067185049629),(394,70376462442558),(395,66498631664601462463430801),(396,128656552321162),(397,128656686538890),(398,1121521114738491564),(401,307042076882487431396084695084),(402,8781713157805590585550),(404,1071985919098724522),(406,11677450286),(407,562982392370028573),(408,544988887132012576),(413,463901001410535438),(414,8590811195),(415,436899747295928349),(416,1425454),(417,125906967076897),(418,1026919682631073959),(420,1099011914909589718),(423,7121267470151286325272),(424,106114416058422),(425,8670987650219026014347),(430,414381198463688730),(432,70377133531198),(433,13825605713),(434,1139544861915488429),(436,9150657044280013168838),(437,76472970675221550868095144),(438,13825433678),(439,14027440272),(443,316941969865882273801390252057),(445,16241393726),(447,117661972979858),(448,133055269986450),(459,576527827814826015),(460,16309051574),(461,1040450275608510671),(462,113258288234558),(463,133049564938337),(464,16376553667),(466,73446855664506345412321311),(469,47832447107103),(472,564567761230167837053526679699),(476,544983388365709337),(480,4722911471757045719072),(488,109407313256470),(489,9187505488733100589209),(492,136354006220952),(493,819754099772031030),(497,1121529912375287977),(498,5755933623141227905055),(499,972895730905047175),(500,4722803382066581446688),(506,9298212961026004484155),(507,576527827814703135),(508,2515266406971510306941989988876316),(510,569517707998579934009062768787),(511,138555109097534),(513,68727664943166),(515,4501442453182268006429),(516,8634004053787658649659),(517,436896998114123801),(518,549501283456376894),(519,66527500755034),(520,562985691509030944),(521,16912441440),(522,1053955568945561659),(523,463919145969901590),(524,98967590600794),(525,1058442681200550027),(528,76472675212027008029040672),(529,554004880936001568),(530,4722911471757045268505),(531,589321725353208649168901456006),(532,576514084792041504),(533,139104597278901),(535,968389382498336903),(537,563012083009585200),(538,8781618567368733237383),(539,1139516820207960209),(540,2312459644815663563120083932143647),(541,297140974714950986839901093940),(543,1094501718413795543),(548,139104932823221),(551,360331405865246737),(552,12885901374),(553,9664684048),(554,864744460943753248),(555,508932598966509585),(558,1094498966211584147),(564,508960090381475872),(565,1121530462063894697),(566,136355080093864),(567,71939683485758758525157544),(568,9150657044280012767398),(570,4722659247085215539225),(571,8590934078),(572,1135020364452995150),(573,9150625516330956480680),(577,14905523218638552064018),(578,106114483200145),(582,1071985917487882413),(583,117655865073722),(586,623992509560914200552901558332),(587,105563317608481),(590,8781708621217057087630),(592,1135024762164027481),(593,138554371571884),(598,869290946961080477),(600,702614320642777113),(601,316949224232501751111798472736),(602,4464621031976145264719),(604,125356406612139),(606,864744460675317792),(614,1116978479696125980),(617,16711983320),(618,71939720275638273239498887),(620,8187813950),(624,396364601467789343),(625,1139547610359202005),(626,73450914551757489147560074),(628,113259362132049),(629,1135043461982617780),(634,8781708621766947348622),(638,12886147105),(639,16643997758),(643,1982587),(645,37783396411907901565132825),(646,15704481822),(649,589330189383476958465745035430),(650,968374537145409671),(652,1058470171138973835),(662,553991138517336086),(664,516151),(667,614064203389569415217758552096),(668,37178048031371698632917006),(670,68723839295520),(676,126454038577185),(677,14351864145614343323654),(678,1572927),(679,14647165200672710262850),(680,508942495712141344),(683,3318037),(684,105561371451425),(685,1135035762783518832),(686,58337312380965099768905774),(687,1007728),(688,3186995),(689,138551418535982),(690,100067639189643),(691,69521130518922244183801888),(692,80273610948638),(693,9335079443521531822237),(694,16644006008),(695,1007646),(696,80273610948731),(697,18777373889419200718953653516160606242),(700,999917324843294791),(701,73446855664506345747865631),(703,16912433214),(704,1116991675178483832),(705,1094498968694874259),(706,576496490458341408),(707,7600621551207072530464),(709,508960089509019662),(711,9150657044280147460291),(713,563003285842886688),(717,396364600662482975),(718,1135012667535532079),(721,9298212968720438624282),(726,138552289787934),(728,810742502202212376),(729,508960090113040416),(733,124806650757288),(735,16912195614),(738,15369502753),(739,70377133572158),(745,563003285842673695),(748,579413972580720521047492263967),(749,9298276039463033012434),(751,85772108308513),(754,999917878961627271),(755,4746593925703395521247078032826394),(758,138548935098401),(759,133605629862103),(760,1053955572972093498),(767,810742502202146832),(774,9150512885652569923662),(777,58033051464402230443245598),(779,80273610948666),(780,864771402066083904),(782,576529476142719008),(784,80273610948698),(785,1917051),(786,1099011914909532372),(790,4612122903329330561056),(792,1135006073687965820),(793,544997684231807063),(797,864774697849143329),(798,576514084792107040),(803,70377133531195),(828,80273610948704),(842,1040449725382910154),(846,47832447205407),(847,4722803382616336891921),(850,1134987379708313724),(851,12885639201),(858,8590934075),(862,1753174),(883,1121530463070650568),(888,4169401060405050335257),(892,1117019161626460249),(904,783705507583754289),(905,1026942225639678146),(906,1117019159009239136),(907,1117012018828288152),(908,136349643309145),(911,8412692696941886718105),(912,4722803380417380745247),(914,1035907085978312785),(915,100617260703894),(916,6752310054181720088674),(917,130857723322563),(919,8412670175645416308881),(920,4787213233618450788608549353701516),(921,113256207958097),(923,4464548950739855573017),(926,16913465403),(928,576527280341049432),(931,139104596893867),(933,563003284097818655),(934,1139547611231568050),(935,1139544861848600780),(937,2064507),(940,1139531664957218976),(941,8781690611216795689130),(942,65289927079803932852248712),(943,16980418780),(944,8590680123),(946,1040432131183337622),(947,16309330098),(949,516143),(951,122060220686486),(952,1139547611231699122),(953,1094504467595583658),(954,71939277589827445923061902),(955,1139547611231748312),(956,1056798),(958,2031745),(960,1425471),(961,4612194984015663161404),(962,1134992872366907451),(965,127008761438377),(966,16309330130),(967,14832705692),(968,16912711773),(969,1071985917487980717),(970,14295900304),(971,62126769430560),(973,1035927975893524519),(974,66528238903321),(975,71939277558301695017074823),(976,941322698448797744),(977,8781704117616959930506),(978,851268848849526846),(979,98410451886102),(980,76473561092595556689625120),(981,71939609680754861305946134),(982,113256207884318),(983,3800308532600788828174),(984,1071985919098314891),(985,1071985919098216587),(988,10201554968),(990,4722875446807511965743),(991,414381199000559647),(992,30239925461017),(993,1071960626908471438),(994,1139544860908855477),(995,139104597278893),(996,864776896872398881),(997,8191327264457946112150),(998,4722929494952654798896),(999,8486326530506415587462),(1000,576527280542457959),(1003,864795044385005724),(1004,68725987041342),(1005,136352328163480),(1006,66528037625944),(1008,106115020226720),(1009,12214820918),(1010,74960522106096258303393944),(1012,98967590600762),(1014,1139547611231781084),(1016,67624327675936),(1018,4538335941879778246681),(1019,136905573990569),(1020,37783433278374451018612767),(1021,9298276039463032750258),(1022,1099011915513651410),(1023,544971293200973856),(1024,8255176763),(1025,16980476085),(1029,9335124487216131858637),(1030,1099011914909278375),(1036,8781717660852106420390),(1038,12215238719),(1039,15772401871),(1048,2515308503280075497729613917339700),(1050,15772475614),(1051,8670987650768647307402),(1052,1121523315976691881),(1053,74961296707188075134681120),(1057,4612231007314720849945),(1060,1116976276981882938),(1061,130857656164558),(1063,9150454355904878149752),(1065,4722875442959758254112),(1070,4501442453732627988506),(1071,544997684231807001),(1072,544971293200875552),(1073,9298230999068712509610),(1074,4612194978517702271008),(1077,9187550532427432255689),(1078,8966144558197707735208),(1079,136904432951468),(1080,1094504467595583690),(1081,1139544311555875029),(1083,1139544311555612853),(1084,1071983720075436198),(1087,136904432869548),(1092,9335124487215729164461),(1093,76473302905787504613982402),(1094,1139539913106366621),(1096,85765866643483),(1097,53199119357155448965939336),(1098,8781708649256549990538),(1101,1121529913046393045),(1102,103916064104594),(1103,8781695141206782566535),(1106,124801549918246),(1111,1004399485672153223),(1112,119311374639250),(1113,1139544860908757149),(1117,85771571437601),(1120,873796744135131270),(1121,1094498968359321746),(1124,98967590600800),(1127,1053895093322637355),(1128,85768014356507),(1129,1139544860371943580),(1130,76168082596369125979152416),(1133,1035927976296177703),(1134,1139547611231699126),(1138,9335174031210683146397),(1140,869298093920878737),(1143,98967590600734),(1146,71939498793112749145948328),(1147,1491007),(1150,864790096045736000),(1151,869298093786661009),(1154,136352328212647),(1155,8966189605742276296870),(1156,8966189605742343676070),(1157,130853629149353),(1158,121510397894802),(1159,1139539913509036205),(1162,7084094716490738565145),(1164,1116976276981891161),(1165,15503966383),(1168,7600608056353324007466),(1169,8744797145060078903469),(1171,1139547611231781052),(1172,12214599743),(1174,16912441374),(1176,130857588613289),(1177,436884902143983648),(1181,851243555451494426),(1182,576496490391011357),(1184,508942496181911584),(1185,1139547611231649980),(1188,4243021385370123362333),(1189,9335147005214604058805),(1191,1099011914909270196),(1192,1139544311153205436),(1193,16913350779),(1194,1135043453593067613),(1197,1004420376393031823),(1200,1116946039942357079),(1205,8781474434036165386382),(1209,576527279737020503),(1210,1572993),(1212,8412539555310954815623),(1214,128651115626587),(1218,1134986277444886544),(1221,7084112727588498554911),(1232,436899746691891232),(1235,963870381855465495),(1237,1269895),(1239,5111711971772919535653629929406612),(1240,8707921672963121193134),(1241,702614872076328991),(1242,12885909568),(1249,128656686055520),(1251,1117019160015962170),(1252,1139535513248047272),(1254,4612194984015663063088),(1255,9335169500120178032760),(1258,869298093987930257),(1261,113253590360079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2370751,get4 s2370751 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2370751 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12401a8239109d 0x8e42568580806b 0x107441d40498466 0x4fc2d4869f0d6e) (w 0xfc402481170282 0xd4387809d0daa 0xe1425f82008093 0x140c20385170132)) (q (w 0x884066827107e2 0x1c3c36a80490bd6 0x12633a8035013a 0x23ba03ac23b0bbd) (w 0x8cc256834f024a 0xd0403a81170472 0x8ec21285b080eb 0x8cc11c863107e2))) (q (q (w 0xd404e804900ea 0x8ec42440498682 0x27433b83f10c7a 0x1d61a0803500ea) (w 0xd0403a80350e79 0x3f420186d080eb 0xd43a986d70cca 0x236274804e806b)) (q (w 0xd204cc75308ed 0x1c2201ac1c900ea 0x8f401a407586be 0x1b942818402806b) (w 0x1b7c33380fd04f6 0x1b920a2c0350283 0x13440bf85ef0a4a 0x13bc27981b10a06)))) (q (q (q (w 0x1c5433380fd08ee 0xcf436e417f8dc6 0x5fc0be81d5034a 0x1df436f823b028a) (w 0xd433381e90a66 0x20043334035847a 0x8e411988c8828b 0x8f4024417f806a)) (q (w 0xd40e482390832 0x1b1a01ac23302fe 0x1e04024c667045a 0xd0411e877d0052) (w 0x10243334029806a 0x14ec308417f8f22 0x6c629884768303 0x14d2100c7910851))) (q (q (w 0x1e0433084af006a 0xd607e854d11ee 0x5cc0ac423388ee 0xacc1ab415991ea) (w 0x8f43be42398562 0x11e4359414b8296 0x52e014814a8477 0xb6a11ec9750465)) (q (w 0x14b2151c52f0fea 0x25f436340bb8176 0xa601489748567 0x2422164c4d70991) (w 0x17bc1a442db894a 0xcf62a381028667 0x14a132c54104c9 0xa640e8405382be))))) (q (q (q (q (w 0xa5e14b82248533 0xff20b5c16b0525 0x4941bb4293814e 0x8ee11d8494868f) (w 0x159a1a4c5430965 0x150c23b434b8a92 0x9962768264869f 0xa4a14ac2950f5d)) (q (w 0x1dac0964293813e 0x92c1228008825b 0x1ac27a832c86e3 0xcc290437780be) (w 0xe1622184410dda 0xff60f487c3054d 0x14cc12d884b001d 0x19c429f867484b7))) (q (q (w 0x14e0218052880b 0x12f2203c14900b9 0x11a42ad44098296 0x16120bfc79102fe) (w 0x10960a5828f0052 0x9b4293849303ed 0xd720fbc42504d2 0x17d4468830b07e6)) (q (w 0x180430186090ba2 0x7dc0bf435d8bfa 0xa3c1ae802d039a 0x15342f7841d065a) (w 0x16ca0bfc14b023a 0x17a42f185dd099a 0x1614134826d1286 0x47401485ef083a)))) (q (q (q (w 0x176433d41cd8296 0x4620fbc67f0d02 0x1e142d1823b01c6 0x22440fb81cd0f22) (w 0x153420e8291005a 0x38e311814b023a 0x9c40fd843b0a2d 0xd6c1e383c3065e)) (q (w 0x1aa42e085e10c96 0x466177853b0d22 0x18f408c85e70749 0x10542d1853b0852) (w 0x1e4425d81f70296 0x12c42e141199122 0x4642f841cd8bbe 0x210c3074119839a))) (q (q (w 0x177c1f9805883f7 0x180430185d1083a 0x15340a588f680b3 0x13942b287fa8477) (w 0x96c23d81a5121e 0x18342c9426d8862 0xbbe25180d284e3 0x1d4c3c0820f0659)) (q (w 0x6e441b87b303ae 0x226c04e84a3037e 0xb1c20e80d310e6 0x8c1da420f8a66) (w 0x45c08780aa865f 0x180c0fd86108157 0x192a0fdc5af0c02 0xffa1adc5c10172)))))) (q (q (q (q (q (w 0x83c4a9889b11ee 0x1fe4340435d90e6 0x180c37286c70cce 0x15344a983fe882b) (w 0x83c44d835d0296 0xf408a420f90e6 0x5fa1aec0ff01f6 0xffe02c832d00d6)) (q (w 0x19da212c9af021d 0x184438186d70002 0x46402c40018d72 0x46614d8953083a) (w 0x16ca14dc13f0959 0xda41da443b878e 0x1d3c16684c505b2 0xda621f85ef0a66))) (q (q (w 0x17242de82670b95 0x18b42d542678b82 0x1842220c5970b32 0x132a23cc5f50c26) (w 0x133c1d3845909ee 0x12c12e447b8a66 0x13fa24ac14b0eca 0x125431184a391ee)) (q (w 0xe9c22c84610322 0x149a258c3a90a66 0x12c4136849b1362 0x6441a2847b0ff6) (w 0x133c1d3845908c2 0x10fc2f7841d0a66 0x10c04881488323 0x16f2136c113022a)))) (q (q (q (w 0x116635586b70e6e 0x45c09080530849 0x82c114846080a7 0x14cc0c883a706fa) (w 0x8bc2c783688417 0x14cc24f849b08e2 0xa3a117c15f087e 0x12c19683ff08b2)) (q (w 0x1d6c0a5854d083a 0xa040da81bb0ee6 0x135c117852704d2 0x116a117c5ef0a66) (w 0x8a429983ff89ee 0x1e2c06a42298992 0x83c11484eb045e 0x82c2648191087e))) (q (q (w 0x127c13d85268453 0xb340cc80d504aa 0x17bc299887908b6 0x8a41cc843f041e) (w 0x82c26484d70322 0x1e2c1b58904845f 0x243c1b4849f0a4e 0x8bc3c580d50306)) (q (w 0x10fc10785ef09ae 0x27c00383990992 0x64410582291186 0x4663c88118813f) (w 0x21c0e3422f84f2 0x3c2043c07b03a6 0x44c3c88059028e 0x21c0eb819d036e))))) (q (q (q (q (w 0x10743a985ef0a66 0x7140898118810f 0x7a411782a7010e 0x21e0c185ef04a6) (w 0xa4407888d507e9 0x3c614f8791023a 0x1094089813d084d 0x21c12780f100b6)) (q (w 0x23dc2f7841d0a66 0x69427240878306 0xffc20e8183010e 0x20e443580d5059a) (w 0x28c04d809f0bb6 0xe644618007001a 0x7e410584c90452 0x83c299843f0322))) (q (q (w 0x26e1268496810f 0x26e04d824d0245 0x1b6c326806b0529 0x8ca04fc6030d56) (w 0x1d84338404d809a 0x1d8433340a38da2 0x69401041198d8e 0x26c0a3c25b0247)) (q (w 0x14cc0a341838a66 0x19c42bd8688828f 0x12220c8c7090da2 0x71629983350656) (w 0x71e29984b910c5 0x71a046c3bb0119 0x71e20e85331096 0x133a0e9c35f0145)))) (q (q (q (w 0x802105c37d0526 0x82c05a80ff0226 0x74c17782c1038a 0x60c142804d0232) (w 0x6a427c8251049a 0x71c0a3815f03ca 0x83c2f7841d0a66 0x60e079829f010e)) (q (w 0x13409787970259 0x93404d841d053e 0x14cc0af81e5033a 0x60c196804b010e) (w 0x162c026409b91ee 0x134035839c809b 0x44c0518059009b 0x107400389ab016a))) (q (q (w 0x12c14f820f0bde 0x232003c8f7065a 0x55c048820b0242 0xb0400380810072) (w 0x225419280d30612 0x6dc0dc809f0732 0x6740d981b5034e 0x12c14f80870a66)) (q (w 0x107412d88f7065a 0x28c0268118800f 0x70c05a811300b2 0x343d883090082) (w 0x1c41b84910916 0x12c196809b04b6 0x14cc10785ef0306 0x1e47b829f083a))))))) (q (q (q (q (q (q (w 0x83c00384eb129d 0x52c2a6857e800f 0xf92003c0070ea6 0x1e5c0c840398f0a) (w 0x105414784970576 0x1fec0ac81f9065a 0x254c299823f0482 0x58c0af814b0a9a)) (q (w 0x1360c886de8083 0x20608b835d0155 0x2361d4822b099d 0x1c20e81930081) (w 0x9a419e804c8083 0x15417982bb04da 0xac40ae82e900a6 0xaec3cb804c8123))) (q (q (w 0x26ac21281170137 0x17bc20e828f0122 0x2d40a58007010e 0x10400e8583041e) (w 0x764011815c803b 0xac400e832d008a 0x13e412180f1076a 0x1e3426485db01aa)) (q (w 0x1c107841d0a66 0x1040a5854d0b06 0x101c071401d8462 0x7640ae80ff00e2) (w 0x52c2f78533008a 0x2543d281128047 0x17c03e817f00ae 0x17bc20e89ab0056)))) (q (q (q (w 0x1534196828f0052 0x14c04d402b8296 0xac0ae80e30296 0x354011832d051e) (w 0xc1416082fd016a 0x13ec373824309a6 0x21c10785ef083a 0x52c2a68583000e)) (q (w 0xe9c1d182b50082 0x8e118801d040a 0xdbc0b383070e61 0x1c40d681b70036) (w 0x75440c831b02aa 0x11b4025804503b2 0xe8c1d3802304ba 0x1074299801d056a))) (q (q (w 0x1c043820f0bde 0x8c402085830296 0x23f41a184108037 0x35431887e91192) (w 0xa4049832c803b 0x38a011c14b0a9a 0x8c0f58149022a 0x52c2f780b50102)) (q (w 0x8e0dd81bd03ba 0x7da015c04301fd 0x11e42a680cd10c2 0x44407281128087) (w 0x1054093802b0086 0x12c12181db03d6 0x6f40dd81b30046 0x7e400d81dd003a))))) (q (q (q (q (w 0x17bc20e85330462 0x52c0038953041e 0x17200dc0410b06 0x15402d814901fe) (w 0x23400d401d80ae 0x1e8c0d181da8037 0x10e00380e28047 0x83c029c24309d5)) (q (w 0x10e00d8043101a 0x1b3c337857b0d0d 0x203400d40558c12 0x1f0a029c20f00a6) (w 0x17608a84250056 0x75c08981a301fd 0x15ec30b407d8f86 0x1a9431085690c32))) (q (q (w 0x1f2036c06d0cf2 0x1e3203ec01d03d6 0x1f2040c4d30746 0x5ec02e814900da) (w 0x13202ec14b003a 0x45c036c2bb0206 0x26ac089842504d2 0x1741968185051e)) (q (w 0x14cc0408345003a 0x1c04385ef083a 0x1040a5854d0052 0x14c05a80430036) (w 0x1b203ec583041e 0xa3c4d5811304d2 0x7402e832d030a 0x52c2a680290a66)))) (q (q (q (w 0x23f42858580803b 0x7431885b10fd2 0x1fec0fc8415092e 0x10c02980b500fa) (w 0x21c10785ef083a 0x15342c1800712a6 0x6e00d80410296 0x15fa00ec5330045)) (q (w 0x1c47b802392a6 0x86436b40078036 0x1060c086028037 0x52c2a6802900ed) (w 0x1fb40e180d48087 0x472029c7711286 0x1b5202ec1170222 0x1df403b406d8ec2))) (q (q (w 0x23dc003894f09ae 0x246439040438086 0x1f63be89c680ef 0x128c0e9850f00ed) (w 0x1f42ef80590efa 0x1b6036867480ef 0x53428787d10da9 0x1df447b89c708ee)) (q (w 0x19c411686d080fb 0x1f63be88f700fa 0x1f2040c9b508ed 0x1f6043894f09a2) (w 0x1260a5854d0091 0x23635484b50da1 0x8b433888490e81 0x16ca046c77d011a)))))) (q (q (q (q (q (w 0x23435786f70df2 0x1df402484970a9a 0xfa42b9408d8296 0x2461af84b7050e) (w 0xb3417588530786 0x1b5434587070b9a 0x1adc33a86a10dde 0x125c04686a30c56)) (q (w 0x126c12d823f0092 0x10743be80d30926 0xa92024c14b0a66 0x33c1ee84c5065e) (w 0x96c0ad823f0a2a 0x12244d881b50622 0xca424c85270a42 0x160c02482c1057a))) (q (q (w 0x21c10785ef00fa 0x1c25d83850086 0x14a021c533083a 0x17bc02188dd0482) (w 0x107425d8007070a 0x1a2c48a85b8800f 0x182a021c6810d0a 0x12630785af0876)) (q (w 0x10a42df844f1309 0x8ec23b40538616 0x104131407d8ea6 0x51a020c5fd0b7e) (w 0x68436e40878862 0x23636386ab0cce 0x198203ec29f00f9 0x73402c40938ec2)))) (q (q (q (w 0xb6407083b48137 0xabc166825901d6 0x126c24f84c109ba 0x1d6429385251286) (w 0x17bc0a5807d04f6 0x1c2dd843d056e 0x250c0e187ec813f 0x188c04f80ac8157)) (q (w 0x1ae42c3867a816b 0x1343e68054819b 0x1c0a069c97509d2 0x13a406986d700a6) (w 0x49c06689751386 0x14c23c860280a7 0x14e0ee81eb024e 0x19ea020c0410c05))) (q (q (w 0x1aac35c86610af6 0x35622085a081a7 0x6ec2938753057d 0x12c05a8087037e) (w 0x1c2dd85ef083a 0x170a043c09f12ea 0x6c2c540b588ea 0x2194332401b8d72)) (q (w 0x38e3a980ac81c3 0x1344251807706d9 0xabc446849b0a42 0x1de2f780ab083a) (w 0xfda049c0930d51 0x183a075c3410c46 0x8ec2b785f7069e 0xd3c2d9868881e3))))) (q (q (q (q (w 0x188c4ba806d078e 0x1b426c85b880db 0x8ec03b84310c46 0x10744ba84fd0126) (w 0x1f400385bb0156 0x4642f7809f010e 0x1f6a036c09f12ea 0xfa03bc5ef0156)) (q (w 0x17f430085f50342 0x16dc2bd85ce810f 0x40e2e185b90b82 0x18c19681eb0b55) (w 0x1d417b411180d6 0x1d60ee84110222 0x77403a84110dc9 0x7ac0cd80d480eb))) (q (q (w 0x1d41478681065a 0x14cc0ee848d0612 0x11a40c840758476 0x356340868d07e2) (w 0xf141e183230121 0x1bcc02685b308d2 0x11cc0d7857b0c5e 0x2464ba83770552)) (q (w 0x354048853d0dc9 0x1dc157810300ea 0x34c299823b09fa 0x268203ac41d00ee) (w 0x199c330867707e2 0x107427e807700ea 0x199430e867e80eb 0x1dc4ba80750dae)))) (q (q (q (w 0x1eb422a407589fa 0x107403a86030b7e 0x182a03ac07709fa 0x17dc01f826f0f06) (w 0x180430186110bea 0x34e2bd81968123 0x34c33f81390cf5 0xfc43a5867e81a7)) (q (w 0x19c2069c41d01a6 0x1074069866101c2 0x6c38440d38862 0x5f402981d900be) (w 0x12ec0698001065a 0x88411d841d0a66 0x33200dc431088a 0x15402681df139a))) (q (q (w 0x24427e801a809b 0x199c30e86808037 0x1dc03a801b0dca 0xb200dc97509fa) (w 0x3a408981f70072 0x1c402e83b50082 0x6740db81b505ca 0x14c02281d502aa)) (q (w 0x131c104802b0a42 0x1d94311801d0986 0x14cc218892302fa 0x12c15b85ef083a) (w 0x3940e0401d8196 0x54403d80a901ce 0x6ec3e182d7008e 0x3ec29385150462)))))))) (q (q (q (q (q (q (q (w 0x223424d84c30982 0xabc03e87c71112 0x6c02580cb003a 0x14cc2dd809f00da) (w 0x1c15b85ef083a 0x8c40a981d48037 0x14cc0b9896b00de 0x6c0f78007056e)) (q (w 0x7bc2998174803b 0x13c2ac84768057 0xd6408c854d12ea 0xeec38f8105066e) (w 0x4f4058875d0152 0x149c4ba82570062 0x26d414487b8805b 0x31407884770fc6))) (q (q (w 0x9a414184c3005a 0x121c29387ed0a42 0x17bc29981d50902 0x15344ba815f087a) (w 0xac0ad837d003a 0x7bc20d8007056e 0x38c00d818d0036 0xae38f875c803b)) (q (w 0xafa016c3c907c5 0x180430880318a02 0x17dc2a689408073 0xb4235888a8083) (w 0x102016c4d70fda 0x17dc2c8860b03ce 0x17bc0164041824e 0x6c003843d056e)))) (q (q (q (w 0x11e4ba829c805b 0x14417b83e1072d 0x19ec345859900c6 0x9a402386810cfe) (w 0x202023c9750a4a 0x79c499405192ea 0x2502029c6670ce2 0x14c11686d103ce)) (q (w 0x169a029c05112ea 0x14c2d485a50fa2 0x11c268843112ea 0x15342f7841d005a) (w 0x740208127000e 0x1a044c5868c808f 0x1b94280839680a7 0x19da02ac6c70d56))) (q (q (w 0x153402a85d3045a 0x199202ac41d12ea 0x1b442cf81e70822 0x11c02980550dae) (w 0x7402081270a9a 0x11e42f86d48083 0x102028c54d00a1 0x7600e841d06c6)) (q (w 0x10635482710d71 0x77c36f85d30da1 0x173a02ac0530b3a 0x193202ec65908ea) (w 0x174c2e04063816a 0xfc4146406d88ea 0x174031806d0c96 0x25d401c805300aa))))) (q (q (q (q (w 0x2b201cc41d0a9a 0x1e5c38387190842 0x17bc01c802d0086 0x153419680070862) (w 0xe600e804b09fa 0x1c1c38c8421069d 0x13f42a685ef0f2e 0xcb401c804b051e)) (q (w 0x10e016854d003a 0x4ca029c41d0b59 0x13f44ba875307ee 0x10c029841d051e) (w 0x74196804b09fa 0x200ec0390a9a 0x153425d82bb009a 0x15344ba87a9011a))) (q (q (w 0x5641a0828f088a 0x14cc0c982310986 0x10f421685ef083a 0xabc0bc822102be) (w 0x8fc27e8007003a 0x66422f40018036 0x14cc0bc8001075a 0x1c00e82af0036)) (q (w 0x194421c86428003 0xe632485f30c96 0x740e4897501d5 0x1c157842d010e) (w 0x1aca021c41d003a 0x13f401c80430aa2 0x1c15784450002 0x625d841d003a)))) (q (q (q (w 0x433f81690cf5 0x74216841d011a 0x24c41964001800e 0x153400d85330002) (w 0x24c40254001803a 0x7400d85330002 0x762d986d08003 0x144a01cc9210db9)) (q (w 0x57c29982af02ee 0x4125801a8087 0x16cc29c8918809b 0x2462029c35f08ee) (w 0x11dc2d985370a1e 0x45c05180930232 0x24c029811880ab 0x149c13e809b0146))) (q (q (w 0x242c0ec848100be 0x14cc0f6823b031a 0x13400d85ef083a 0x4003802d0efa) (w 0x464035805280bb 0x26c02c80a30126 0x14e3be804d083a 0x14c13e80550fc9)) (q (w 0xb43be804d083a 0x40a5881d065a 0x7b4021402d80ba 0x23407580488087) (w 0x1f943be81170126 0x1261a0814b1286 0x9343be80eb0125 0x12413e805900a7)))))) (q (q (q (q (q (w 0x17bc20e802d0086 0x400d8007085a 0x1074029402d809a 0x12412681fa8093) (w 0x1c00d8043009a 0x1842024c02d0002 0x180c01f860b0f06 0x494133403f8c02)) (q (w 0x199c467803880a7 0x117c167803f00a6 0xa9c0c6819904d2 0x12408b812103ea) (w 0x107429980430ac6 0x6c000804d085a 0xb44a98007055e 0x40a580308073))) (q (q (w 0x11a018c02d053e 0x1b3436885c1049a 0x217c126870e807f 0xc438485cf0df6) (w 0xb4000804d007e 0x1c01c84310036 0x1b1c1b086e4800f 0xb447b829f000e)) (q (w 0x11da000c0010296 0x1b94280809d1252 0x15342e340078d8e 0x27437280070296) (w 0x1c26f842a800f 0x1122003c0010bde 0x114200dc0010bde 0x1404000823b048e)))) (q (q (q (w 0x1b1c003801b0dca 0x14ec00d8708800f 0x149200dc0070a8a 0x17bc00d870f139e) (w 0x150429d800102c2 0x137c387401b800e 0x14ec2a0801b09b6 0x19da00dc0070002)) (q (w 0x17bc3e286d70ec2 0x410e801b0002 0x183c3788706805b 0x144435b89550b9a) (w 0xf1c2c9801c8063 0xd842e0401d824a 0x7601888f7003a 0x742de81250081))) (q (q (w 0x1034305401d8a22 0x742fe86010a02 0x6c016824711ee 0x914000841d000e) (w 0x149404c40078002 0x42f7801b8436 0x874003854d12ea 0x137c45940078002)) (q (w 0xb61ae810e803b 0x42f7821d0035 0x1c014814b0a9a 0x1e12281208003) (w 0x6e365850f0cd5 0x52c13b831d11b9 0x6c2b582830a0e 0x141c10d84d70742))))) (q (q (q (q (w 0x1b9c1dd833e8053 0x1d1c1b28773136a 0x1b1c2f080290063 0x15ac31183eb0a1e) (w 0x141c26b83a10036 0x135c01840298a3e 0x1fa2018c6230a0e 0xc41418039849a)) (q (w 0x86c01485d70cce 0x6c2b583eb0a3e 0xa628384d70742 0xe541c787fd09c5) (w 0x6c2b5802911a6 0x141c26b83a10c46 0x1d3410a85ba8053 0xb4c35e40318592))) (q (q (w 0x11fc237803306da 0x8dc46e842d08fa 0xa4233814d08c6 0x1fdc09d85070c46) (w 0x94409d403f8eee 0xfa020c2c50492 0x126c26b8029058a 0xfe28389270c46)) (q (w 0x1f8c1b680bd082d 0x11f423f887f069a 0xbd41e686bd0c4a 0x1ee401f83bb05f6) (w 0x20d424d814d0082 0x141c26b89270c46 0x1fc201fc0290586 0x4244da8095026a)))) (q (q (q (w 0x9340c98283020e 0x200c13485070276 0xa8c35e40438a3e 0x7040984047879a) (w 0xa742dc4049822e 0xa0413d8049008e 0xf5417d83030086 0xb141f5852f0a52)) (q (w 0x11e01f82690052 0x1fdc09d82810f1d 0x141c26b8803008e 0xfc28f8029058a) (w 0x10c431140298ea6 0xa43a984d70666 0x2394020403f8a0e 0x1e4c49340418f1e))) (q (q (w 0xeec18740478936 0x21b2024c5290fee 0x175c02380490492 0xd1c3dc80410ad6) (w 0xabc33286670ade 0x14cc2978529007e 0x19ac32f80010d7a 0xa43a984d70666)) (q (w 0xd7c338403f8a0e 0x5bc1d5856e8093 0x1f5c3f18021065a 0x1fdc127824304fe) (w 0x14cc297824907a6 0x19ac32f80010d7a 0x10c43368487064e 0xccc311847f124e))))))) (q (q (q (q (q (q (w 0x1d4c01f802909ae 0x138c20040218a0e 0x135c21887f704fe 0x10044728042809b) (w 0xe540e587130606 0x11fc4938021009a 0xccc01f83270c46 0x197c335875309ae)) (q (w 0x108a010c5070052 0x93419689b50c76 0x143c299852f1216 0x188c49384810042) (w 0x141c01484d70666 0xc41ba840a807f 0x10c43f87e3007e 0x10418186d10f72))) (q (q (w 0x435e856b11ca 0x8428786c70c46 0xa4199843d0e26 0xfe28384d70742) (w 0xfac13b833f1369 0x92c14140438776 0xf5c02380430832 0x10043c785e1064e)) (q (w 0x14cc1ca803f11a6 0xa426b86230002 0x8428786c70a0e 0x17843e4893c807f) (w 0x272420c89b50502 0x1b1c19985290436 0xa43fb80210a1e 0x10e283803f09ae)))) (q (q (q (w 0x1ee41df80bb0c01 0x1b9c018804106ea 0x1fdc02189270936 0x435e86c7007e) (w 0x188c21880210a1e 0x141c01484d70666 0x92c09340218ea6 0x26d427e87f08053)) (q (w 0x12641e9894304d2 0x93426b83a10fee 0x2ac224813b0fda 0x141c3a980210ebe) (w 0x86c09d40218c46 0xfe010856c8063 0x3c00480130ae1 0xa601481208083))) (q (q (w 0xdea021c4d70fed 0x9f43f240478976 0x134c018404d8296 0xeca018c9430086) (w 0x10e00083790796 0x87a029c3fb12a1 0x12944834055877a 0x12a4000853480b3)) (q (w 0xc6055803080bb 0x227a031c0010a0d 0x52c27e406d8956 0x52c19c823c80df) (w 0x1d619c823280e3 0x1c203bc14b024d 0x7c3cf40718042 0x20620e881e80f7))))) (q (q (q (q (w 0x2cc0768395062d 0x15c0dd808f0e5e 0x171411a89791126 0x1dc039802f023a) (w 0x31c0a5800b022e 0xe34067842e805f 0x15e038871707b2 0x118c232806d0299)) (q (w 0xbc204814480db 0x15e1ac83bb00ae 0x1b601f806d0abd 0x1022017c02f00dd) (w 0x1af401f8145077a 0x15c1f38359005e 0x81c3de832c805f 0x157c4ba8339006a))) (q (q (w 0x188c036814b136a 0x1be4b986bc80af 0x5141b38453086a 0x157c253897500ae) (w 0xbc036814b007e 0x1bc0a2402f8c46 0xfc036802f0002 0xbe0a589750a0e)) (q (w 0x137c10d84810a45 0x8c40b9801310ee 0x8243118767034a 0x125429a40578ea6) (w 0x129c010802f0f9e 0x6ac0af81650c46 0x15c4283820900ae 0x1ca40a64057805e)))) (q (q (q (w 0x10b401f855f08ca 0x8243118431029a 0x4a036c02f0ae2 0x122c43b849b0e4e) (w 0x188c253875300da 0x15c2b882090ece 0x1e5a02bc507005e 0x52c4da804b09fa)) (q (w 0x1b619c8035065a 0x77c03687a106a5 0x122419684930abe 0x25d419c80350a32) (w 0xc4c253814b136a 0x51202bc0570c46 0x1be01f806d84ca 0x188c28380570862))) (q (q (w 0xef43ee855e80e3 0x1c400081450d7a 0xfc02b8431029a 0x26d202bc5070c46) (w 0x5141de814b0692 0xce401a803f0d7a 0x5142ac85070002 0x102038c55f0296)) (q (w 0x6c218894b032a 0x188c24d84a70a0e 0x1c401f806d0ea6 0x1be038806e80db) (w 0xc4c2b888c108b9 0x1cac037843110e2 0x141c31184a700da 0x100a017c057005e)))))) (q (q (q (q (q (w 0x9e400940578a02 0x14c432a406d84ea 0x1b82037c54d0296 0x1bc1164071873e) (w 0x1be33980710da6 0x15142e5405980b2 0x1ce1d2806e80e3 0x1de32985450c99)) (q (w 0x1b8a038c0710b85 0x21e30785a90252 0x23636885450d8d 0x52c329853f0cad) (w 0x21bc164408f92ea 0x9ec44e820d014e 0x25d40a5877d053e 0x15143334091842e))) (q (q (w 0x15142f140938ce2 0x3d404640958bd2 0x26e05c81fe8133 0x24a04ec86f0ee1) (w 0x25d40a580770136 0xdd43d3874c8137 0x250c1f580930f7e 0x1c405c809b00de)) (q (w 0x1df4127814b00ee 0x1de404689750a56 0x27449d806e80e3 0x1c43be809104f6) (w 0x9f404a809912ea 0x23a03bc97500e2 0x9dc13d83db049a 0x25d4038814b00ee)))) (q (q (q (w 0x9dc13d803880ef 0x10144ba807100ee 0x132c037403980ee 0xe601c829e80e3) (w 0xe403a407788ee 0xe40178074811b 0x23e4ad804a80eb 0x5aa048c23b00ed)) (q (w 0x24e29981ef03d6 0x24204ac0390361 0xe435a4099925a 0x276218806e8137) (w 0x13a04fc0390541 0xe431e404f8072 0x29e01c84f08147 0x13ba054c03909e5))) (q (q (w 0x12ec1c040ab8072 0x2ce01c8428815b 0xa7205ac0390311 0xe439040bb8072) (w 0x32e439806e818f 0x1ba066c0390629 0x3cc03740cf8c4a 0x35601c876081a7)) (q (w 0xd1a070c039061d 0xcc03740e38072 0x396472806e8067 0x1ba073c0390c8d) (w 0x12ec28340eb90da 0x3ce16d806e81e3 0xd2a07ac0390781 0x7403740fb8072))))) (q (q (q (q (w 0x6000806e803b 0x462023c039008d 0x14c03740398072 0x17602e806e80a7) (w 0x1ba018c03100dd 0x258436340438086 0x40e1f980f480df 0x17ca082c23b008d)) (q (w 0x12141a84107824a 0x16d4083864c8213 0x17cc08f864c820f 0x193409485f28223) (w 0x4ac08486448227 0x4442ea81130b2a 0x13440554107820e 0x26e2b8809a8213))) (q (q (w 0x199c24780e10be9 0x49a088c5d70cca 0x540154007800e 0x914125800e8057) (w 0x19e409480168227 0x52c04a8106802f 0x92c47740958a1a 0x440f80328233)) (q (w 0x183c07282dc8257 0x181c09586bd0c66 0x254023860b05c6 0x2560a581070a62) (w 0x11a072c5df0c05 0x47c363412d8a62 0x142403b412f8bc2 0x4ce298864e8263)))) (q (q (q (w 0x110c21e80cd019d 0x336365854d0596 0x188c37a812b0ebd 0x1dc36580f10a02) (w 0x1da066c54d019a 0x33400d814b0266 0x336250870e8037 0xd4253874f0045)) (q (w 0x192011c2c70672 0x121c06940cf8f2a 0xdcc03d804b00f2 0x1fc01180cf0632) (w 0x7c0138025000a 0x2b4486807501ae 0xdfc1c882c70586 0xef44aa407b8142))) (q (q (w 0x87a059c21f0166 0xdd405b850f0422 0x243405680310d7a 0xd403b80a11162) (w 0x15436340cf8672 0xc406780558daa 0x22c448680ad016e 0xc61ba80a10d7a)) (q (w 0x1b1c36f80570dc9 0x1f64066821e80af 0x15c35e80b700aa 0xc6402c80310dce) (w 0xdd419c803506ae 0x7c0138025000a 0xe4416382c3015a 0x28406b88b106fe))))))))) (q (q (q (q (q (q (q (w 0x1426a403180ea 0x2cc086811c80ab 0x14841ac80890116 0x34c243848100ca) (w 0x12c049824903e2 0x51403b40578036 0x1e402a80ff00ae 0x8c018804b115e)) (q (w 0x2b41c9839100f6 0x9c00f890d06fe 0x1af403f8005004a 0x2dc19c803501ae) (w 0x7e03a80a106ea 0x167c368879b08ad 0x7e040801e8047 0x16da012c0170ad1))) (q (q (w 0x1da013c5f5024a 0xd400f80318c46 0x188c046401f8672 0x35c20e8535094e) (w 0x44a01ac14b000a 0xca02ac01b04f2 0x8ec06f802d008e 0x34401a8055027e)) (q (w 0x160a5800501ae 0x1c7a016c01b0599 0x6c1d840358036 0x4e00d8012808f) (w 0x22007c01b001d 0x6c38940098036 0x15e00d856a80ab 0x23d202cc01b0395)))) (q (q (q (w 0x6c0b540658036 0x1ee00d80ea80f3 0xdc203fc01b0e5d 0x6c02040818036) (w 0x1b600d806c8083 0x44a015c01b0055 0x2524333401b8036 0x1de15980768113)) (q (w 0x22e0a5864d0a62 0x1de33380fd00ed 0x23614d82450231 0x24e1cd801f05bd) (w 0x143c15682ab01f1 0x118c08440a18bf2 0x1a44050865c815b 0x24c02a86948143))) (q (q (w 0x336000841e8167 0x242067c15f0245 0x8ec01840d18042 0xfbc1f688308063) (w 0x2b403840d38142 0x5b4311809d01e6 0x1c6111822503f2 0x1ffa000c0011069)) (q (w 0x157c04840ad8476 0x2ee11d80ba81af 0x28c2c9821301a5 0x31c34e82ed014e) (w 0x8ec0e840a38b36 0x27e11d809e814f 0x89a069c23b0449 0x8ec18040df8476))))) (q (q (q (q (w 0x3ce11d840c81d7 0xfe2001c0a10005 0x2842a740f98142 0x3fe05082b881fb) (w 0x1eaa050c0a10a95 0x8ec07141098476 0x3ee11d80fa81c7 0x1c2086c23b0261)) (q (w 0x3400240718476 0x360e680e4800b 0x33a072c4a90939 0x92c03640cf8952) (w 0xfbc25f885c80db 0x3fc241820301ee 0x15542ab85610142 0x25c1c580af0aa6))) (q (q (w 0x37406d82f10032 0x2a40698213024a 0xf1c05c87c10f3a 0x169c094860a8033) (w 0x12b412585fe812f 0x26c30b40a1848a 0x18e03180908137 0x49a00cc0e10031)) (q (w 0x232057c1eb03d2 0x7c405788bb01b2 0x36608b824b054e 0x13206dc9b30be9) (w 0x177c08b8095003a 0x49404c8125020a 0x48424282dc803b 0x1ee4092801d0bbe)))) (q (q (q (w 0x174045401d8122 0x740a58107025a 0x52c46d80d2809b 0x403b405d8682) (w 0x180c05c812d00ba 0x742e1814b020e 0x761258001809a 0x1f2026c9d50001)) (q (w 0x26a026c04d04fa 0x91400780090026 0x1340f9801d0002 0x23bc08f88c8803b) (w 0x39c300404d8316 0x13408b88fe80bb 0x22e00e80010496 0x10dc2f6805d01b5))) (q (q (w 0x408b824b009a 0x178a02ec01d0c06 0x43406d40898112 0x52c0838089003a) (w 0x1740458269003a 0x2660a0808a8113 0x264026c24b0099 0x4ba04cc01d0002)) (q (w 0x9a413d85ed00e6 0x404c804d01b6 0x22402e808b003a 0x200ec001048a) (w 0x5c2fd404d848a 0x2e0058011002a 0x406280050049 0x11a002c01d0236)))))) (q (q (q (q (q (w 0x4c02d802b05ce 0x26ac01280a50496 0x18c0878115007a 0x7408d8001022e) (w 0x46c0368011809a 0x9200ac001003a 0x9e404080150036 0x400e811b0022)) (q (w 0xf3c17c83b68023 0x92c01b401580c6 0x1400e8001002a 0x1b6c34a8032802b) (w 0x1b7c33387dd021a 0xf3c02c80550776 0x2c076824f010e 0x45c00280150022))) (q (q (w 0x2d200bc01d0002 0xfac05987dd0e4a 0x3ac07986b88037 0x25c00d803301e2) (w 0x1640438057002e 0x3b412783bb079e 0x408b8005002a 0x4400e800b0236)) (q (w 0x6f44d5810a8017 0x46c08b808104f2 0xa9c000800b003a 0x46c005808104f2) (w 0x2e00e8001022e 0x26004800f0049 0x1b942d581290c21 0x461278000801f)))) (q (q (q (w 0x1600080c90009 0x5628880ef1259 0x1140ec85e50049 0x54048401780c6) (w 0x236c2264015803a 0x18c41a86db0e2a 0xd0438884330dba 0x1b7c0a580110536)) (q (w 0x2400a83b7059e 0x46c02680b10496 0x400580e9003a 0x5a008c00500c6) (w 0xcec1a080af095e 0x24c17086db030e 0x41c1b18083010a 0x541db85a10296))) (q (q (w 0x134058824b0012 0x2c074801d0236 0x4400280630002 0x2e0318834800b) (w 0x2c36d81e10b41 0x52c083860300ee 0x1572005c6df003a 0x13408b800b0052)) (q (w 0x242005c01d000a 0x74005812908a6 0x4404a85268023 0x45c153824b026e) (w 0x46c13e800b01b2 0x400e8005001e 0x162ac81448003 0x242005c01f075d))))) (q (q (q (q (w 0x60008005800a 0xd02007c25f0175 0x3542db40118f2e 0x18c068818e802b) (w 0x5600a85c0802f 0x33200dc32101f1 0x183a00ec10500ea 0x18c35e86d501c6)) (q (w 0x9605e8070803f 0x9407d840f0151 0x5c031856f01c6 0xa604e8108804b) (w 0x7c04880250fc5 0x18c00e86bd020a 0x962998028803f 0x180c14b84470151))) (q (q (w 0xee416780250db6 0x193404880bd0566 0x7c37180630d7a 0x5e00e8105002e) (w 0x5200fc56f0121 0x33a00ac0d1002e 0x1e200bc14b03d2 0x7c404787e101ca)) (q (w 0x5412580630a66 0x260098008804b 0x92c003811b0536 0x44433a4007802a) (w 0x1a7400781108027 0x24401f802f0fc6 0x33403186bd00a2 0x844051400f820a)))) (q (q (q (w 0x199c32186690cea 0x35403186bd020a 0xe0c00d4029803a 0x138419880f505da) (w 0x1b54037853d039e 0x1b1c32589a70cca 0x1af4014867f0d92 0x74007810100c6)) (q (w 0x3e00f800501a2 0x6e14d824b00f5 0x23c3f083fd00c9 0x45c003824b03e2) (w 0x5402580630a66 0x3c1228014800f 0x188c0a18024803b 0x31c1b380910b3e))) (q (q (w 0x12c06a806f0da2 0x4c00386bd002a 0x6c01c8063001e 0x12c0828063003a) (w 0x1742009c00f002a 0x1804046860f0206 0x5402580130c06 0x3c00380630d7a)) (q (w 0xc2be400781a2 0x1c48d400382e2 0x14406b87970682 0x1a9c06a828b001f) (w 0x3d4333400f801e 0x81c00840138cea 0x4600386230ce2 0x1c03f87750059))))))) (q (q (q (q (q (w 0x460088090802b 0xe2413581e30abd 0x103c05480ad0156 0x1b2430f803f013e) (w 0x244007814d0a1e 0x1f2007c1050022 0xb2007c00f0a22 0x142008c0350f96)) (q (w 0x1982002c005001e 0xb4407e400f8092 0x162c186857505fe 0x24441a86228037) (w 0x98406f401d800e 0x4fc0504025814e 0x7c403240298b1a 0x12b4122824b0012))) (q (q (w 0x81c0184009822e 0x53c001402b800e 0x5613980148007 0xbe17f8579009d) (w 0x1c354873300d6 0x29c0cf80028067 0x5422940378896 0x129c01b805f00c2)) (q (w 0x1e6c23280430066 0x157c0a2803f06b6 0x30435e876f029a 0x11cc05b80c3017e) (w 0xd04048850f0a12 0x52c00e80310056 0x7f40014015800e 0x37c225806900ce)))) (q (q (q (w 0xfc3cd8465004a 0x52c00a814d0abe 0xac1a0803108e6 0x2442878509003a) (w 0xe0a580910fc6 0x3200ac0290235 0x1f8413e80650496 0x360f8811711d2)) (q (w 0x4a409280150dae 0x5600e80170952 0x3409080090235 0x12a400b80150826) (w 0x740114009803a 0x140c00483410296 0xc01880910a1e 0x5600e86cc801b))) (q (q (w 0x14c03f83d106a9 0x1d4c097806f04fa 0x1ac1b684a70472 0x540b7802500be) (w 0x435e80c3001a 0xd04010814b020e 0x142428785030012 0x1c01880030122)) (q (w 0xe00380108003 0x1d4c00188a51015 0x19c4232865f094e 0x5bc04880210cea) (w 0x74336802b0682 0x2e42db81050086 0x432180c30d7a 0xba004c0b70296))))) (q (q (q (w 0x24330800f13b6 0x199c05b80c30d7a 0x52c321802b0682 0xa004c0070002) (w 0xb416a80350016 0x212400c4003800e 0x19d430a86690b6e 0x202c0658002800f)) (q (w 0xf7c0094003894e 0xc35e8211043e 0x1d4c003844b085a 0x199c32f80f10cca) (w 0x19b41a0816f0042 0xec1f0801a8007 0xa642c58387063e 0x3c4ed84690b66))) (q (q (w 0x11cc00480030cc2 0x19c423286670cd2 0x5bc04880210cea 0x52c321802b0682) (w 0x188c00e80010cda 0x91402040038122 0x165c013824b090a 0x199c00180db0252)) (q (w 0x1400f80910002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h55 h59 h79 h92 h93 h95 h109 h112 h120 h123 h125 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2370751 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1259,(R (R Z2377 u109 109) u112 112),(R (R Z3971 u79 79) u109 109)⟩,⟨(R Z352 u79 79),Z1546,Z2733,(R Z4070 u112 112)⟩,⟨Z671,(R u98 Z1839 98),(R u63 Z3127 63),Z4160⟩,⟨Z963,(R Z2116 u109 109),Z3823,Z963⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2453,(R Z3998 u109 109)⟩,⟨(R u65 Z447 65),(R (R Z1631 u28 28) u160 160),(R Z2802 u120 120),Z4099⟩,⟨Z782,(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z782⟩,⟨Z1038,(R (R Z2195 u59 59) u171 171),(R Z3909 u112 112),Z1038⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1429 92),(R u98 (R u82 Z2586 82) 98),Z4033⟩,⟨Z529,(R u98 Z1735 98),Z2946,(R Z4120 u120 120)⟩,⟨Z817,(R (R Z1984 u55 55) u167 167),(R u63 Z3270 63),Z817⟩,⟨(R u82 Z1119 82),Z2233,(R Z3930 u109 109),(R u82 Z1119 82)⟩⟩,⟨⟨Z308,Z1465,(R Z2646 u123 123),(R Z4053 u93 93)⟩,⟨(R u92 Z597 92),Z1790,Z3001,(R Z4138 u112 112)⟩,⟨(R u82 Z907 82),Z2020,Z3553,(R u82 Z907 82)⟩,⟨Z1192,Z2284,(R Z3951 u109 109),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1277,(R u63 Z2385 63),(R Z3976 u79 79)⟩,⟨Z395,(R u63 Z1560 63),(R Z2747 u125 125),(R Z4075 u120 120)⟩,⟨Z717,Z1852,(R u63 Z3137 63),(R Z4164 u120 120)⟩,⟨(R u18 Z971 18),(R u34 Z2131 34),Z3866,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1369 92),(R Z2459 u176 176),Z4012⟩,⟨Z455,(R u34 (R u1 Z1663 1) 34),(R u127 Z2847 127),(R Z4104 u109 109)⟩,⟨Z786,(R u98 Z1937 98),(R u63 Z3232 63),Z786⟩,⟨Z1065,Z2209,Z3916,Z1065⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1436 92),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4038⟩,⟨Z547,(R u98 Z1740 98),(R (R Z2959 u123 123) u125 125),(R Z4125 u109 109)⟩,⟨(R (R Z828 u79 79) u112 112),Z1997,(R u63 Z3274 63),(R (R Z828 u79 79) u112 112)⟩,⟨Z1129,Z2252,Z3935,Z1129⟩⟩,⟨⟨Z317,Z1500,Z2682,(R Z4057 u93 93)⟩,⟨(R u92 Z607 92),Z1795,Z3015,(R Z4145 u120 120)⟩,⟨(R u82 Z914 82),Z2041,Z3613,(R u82 Z914 82)⟩,⟨Z1210,(R Z2302 u173 173),(R Z3957 u120 120),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1293 18),(R u63 Z2394 63),(R Z3980 u79 79)⟩,⟨Z402,(R u63 Z1568 63),(R Z2752 u125 125),(R Z4083 u109 109)⟩,⟨Z721,Z1888,Z3177,Z721⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),(R Z3897 u79 79),(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R (R Z1393 u95 95) u123 123),Z2525,Z4016⟩,⟨Z486,(R u98 (R u65 Z1689 65) 98),(R Z2855 u120 120),Z4109⟩,⟨Z792,(R u98 Z1948 98),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u191 191),Z792⟩,⟨(R u18 Z1087 18),Z2218,Z3921,(R u18 Z1087 18)⟩⟩,⟨⟨Z275,(R u92 Z1440 92),Z2624,Z4045⟩,⟨(R Z559 u79 79),Z1752,Z2965,(R (R Z4129 u109 109) u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2007,Z3328,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2259,(R Z3940 u79 79),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z332,Z1510,(R Z2699 u120 120),(R (R Z4061 u93 93) u120 120)⟩,⟨Z622,(R u34 Z1815 34),(R (R (R Z3094 u28 28) u59 59) u188 188),Z4150⟩,⟨Z941,(R (R Z2062 u112 112) u120 120),Z3639,Z941⟩,⟨Z1216,Z2332,(R Z3963 u79 79),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1323 82),(R u63 Z2401 63),Z3988⟩,⟨(R u1 Z426 1),(R u63 Z1573 63),Z2787,Z4092⟩,⟨Z778,(R Z1903 u109 109),(R Z3201 u190 190),Z778⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2160 98),Z3903,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R Z191 u66 66),(R u92 Z1425 92),(R u34 (R u18 Z2560 18) 34),(R Z4024 u109 109)⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u55 55) u184 184),Z4113⟩,⟨Z796,Z1958,(R u63 Z3266 63),Z796⟩,⟨(R u82 Z1109 82),(R Z2222 u123 123),Z3925,(R u82 Z1109 82)⟩⟩,⟨⟨Z288,(R u92 Z1444 92),(R Z2641 u123 123),Z4049⟩,⟨Z565,Z1780,Z2994,(R Z4134 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3488,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1180 u95 95),(R Z2272 u112 112),Z3946,(R Z1180 u95 95)⟩⟩,⟨⟨Z345,Z1540,(R (R Z2724 u55 55) u181 181),Z4066⟩,⟨Z634,(R u98 Z1829 98),(R u92 Z3113 92),Z4156⟩,⟨Z952,Z2093,Z3745,Z952⟩,⟨Z1235,Z2354,(R Z3967 u79 79),Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1260,(R (R Z2378 u109 109) u112 112),(R (R Z3972 u79 79) u112 112)⟩,⟨Z362,(R Z1547 u93 93),Z2736,Z4072⟩,⟨(R Z694 u142 142),(R u98 Z1840 98),(R u63 Z3128 63),Z4161⟩,⟨Z964,(R u34 Z2122 34),Z3848,Z964⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2456 u176 176),(R Z4000 u112 112)⟩,⟨(R u65 Z449 65),(R u92 Z1643 92),(R Z2805 u120 120),Z4100⟩,⟨Z783,(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128),Z783⟩,⟨Z1052,Z2197,Z3911,Z1052⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1430 92),(R u98 (R u82 Z2587 82) 98),(R Z4034 u93 93)⟩,⟨Z531,(R u98 Z1736 98),Z2947,Z4122⟩,⟨Z820,Z1988,(R u63 Z3271 63),Z820⟩,⟨(R u82 Z1120 82),Z2236,(R Z3931 u112 112),(R u82 Z1120 82)⟩⟩,⟨⟨Z309,(R Z1470 u157 157),Z2647,(R Z4054 u93 93)⟩,⟨(R u92 Z599 92),Z1791,Z3003,(R Z4139 u112 112)⟩,⟨(R u82 Z909 82),Z2021,Z3560,(R u82 Z909 82)⟩,⟨Z1197,(R Z2297 u173 173),(R Z3952 u112 112),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1282 u93 93),(R u63 Z2388 63),(R (R Z3977 u79 79) u120 120)⟩,⟨Z399,(R u63 Z1562 63),(R Z2748 u125 125),Z4077⟩,⟨Z718,Z1866,(R u63 Z3138 63),Z4165⟩,⟨(R u82 Z997 82),(R u34 Z2137 34),Z3868,(R u82 Z997 82)⟩⟩,⟨⟨Z139,(R u92 Z1370 92),(R Z2460 u176 176),Z4013⟩,⟨Z460,(R u34 (R u1 Z1666 1) 34),(R u127 Z2849 127),(R Z4105 u112 112)⟩,⟨Z787,(R u98 Z1938 98),(R u63 Z3236 63),Z787⟩,⟨(R Z1070 u93 93),Z2211,Z3917,(R Z1070 u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1437 92),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4040 u109 109)⟩,⟨Z548,(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),(R Z4126 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2002,Z3317,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2253,(R Z3936 u120 120),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z320,Z1501,Z2693,(R Z4058 u93 93)⟩,⟨(R u92 Z610 92),Z1799,Z3017,(R Z4146 u120 120)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2044,Z3632,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1211,Z2329,Z3959,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1297 18),(R u63 Z2396 63),Z3984⟩,⟨Z403,(R u63 Z1569 63),Z2753,(R Z4084 u109 109)⟩,⟨Z722,Z1894,(R Z3198 u190 190),Z722⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2152 98),Z3899,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z185,(R u92 Z1421 92),Z2537,Z4017⟩,⟨Z498,(R u98 (R u65 Z1692 65) 98),Z2878,(R Z4110 u120 120)⟩,⟨Z793,(R u98 Z1949 98),(R u127 Z3260 127),Z793⟩,⟨(R u82 Z1103 82),(R Z2219 u123 123),Z3922,(R u82 Z1103 82)⟩⟩,⟨⟨Z276,(R u92 Z1441 92),Z2632,(R Z4046 u120 120)⟩,⟨(R Z561 u79 79),Z1763,Z2989,(R Z4130 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2008,Z3412,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1167,Z2265,Z3942,Z1167⟩⟩,⟨⟨Z333,Z1526,Z2700,(R Z4062 u93 93)⟩,⟨Z625,(R u98 Z1826 98),(R (R (R Z3096 u28 28) u59 59) u188 188),Z4151⟩,⟨Z948,(R (R Z2063 u112 112) u120 120),Z3641,Z948⟩,⟨Z1222,Z2333,(R Z3964 u79 79),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u92 (R u82 Z1325 82) 92),(R u63 Z2402 63),Z3992⟩,⟨(R u65 Z440 65),Z1606,Z2788,Z4094⟩,⟨Z779,(R Z1904 u109 109),Z3220,Z779⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3905,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u92 Z1426 92),(R u34 (R u18 Z2561 18) 34),(R Z4025 u112 112)⟩,⟨Z519,(R u98 Z1730 98),Z2912,(R Z4114 u109 109)⟩,⟨Z797,(R (R Z1979 u55 55) u167 167),(R u63 Z3267 63),Z797⟩,⟨(R u82 Z1113 82),Z2223,Z3927,(R u82 Z1113 82)⟩⟩,⟨⟨Z293,(R u92 Z1445 92),(R Z2642 u123 123),(R Z4050 u93 93)⟩,⟨(R (R Z588 u28 28) u140 140),Z1781,Z2995,(R Z4135 u112 112)⟩,⟨(R u82 Z901 82),Z2013,Z3489,(R u82 Z901 82)⟩,⟨(R Z1181 u95 95),(R Z2274 u112 112),Z3948,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z348 u79 79),Z1541,(R (R Z2726 u55 55) u181 181),Z4067⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),Z4157⟩,⟨Z960,Z2100,Z3756,Z960⟩,⟨Z1236,Z2374,(R Z3968 u79 79),Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,(R (R Z2379 u109 109) u112 112),(R Z3974 u79 79)⟩,⟨Z373,(R Z1548 u93 93),Z2739,Z4073⟩,⟨Z705,(R u98 Z1841 98),(R u63 Z3135 63),(R Z4162 u120 120)⟩,⟨Z966,(R u34 Z2125 34),Z3849,Z966⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2457 u176 176),Z4006⟩,⟨(R u65 Z450 65),(R u92 Z1649 92),(R u127 Z2843 127),Z4102⟩,⟨Z784,(R u98 Z1932 98),(R (R Z3226 u125 125) u128 128),Z784⟩,⟨Z1053,Z2200,Z3912,Z1053⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1432 92),Z2594,Z4035⟩,⟨Z542,(R u98 Z1737 98),Z2948,Z4123⟩,⟨(R (R Z825 u79 79) u112 112),Z1990,(R u63 Z3272 63),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1121 82),Z2241,Z3933,(R u82 Z1121 82)⟩⟩,⟨⟨Z310,(R Z1471 u157 157),Z2652,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u92 Z603 92),Z1792,Z3004,(R Z4140 u112 112)⟩,⟨(R u82 Z910 82),Z2029,Z3561,(R u82 Z910 82)⟩,⟨Z1200,(R Z2299 u173 173),Z3954,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1283 u93 93),(R u63 Z2390 63),(R Z3978 u79 79)⟩,⟨Z400,(R u63 Z1563 63),(R Z2750 u125 125),Z4078⟩,⟨Z719,Z1877,(R u63 Z3139 63),Z4166⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2145 98),Z3895,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z141,(R u92 Z1375 92),Z2488,Z4014⟩,⟨Z472,(R u34 (R u1 Z1668 1) 34),(R u127 Z2850 127),Z4107⟩,⟨Z789,(R u98 Z1942 98),(R u63 Z3239 63),Z789⟩,⟨(R Z1074 u93 93),Z2214,Z3918,(R Z1074 u93 93)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1438 92),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4041 u112 112)⟩,⟨Z554,(R u98 (R Z1745 u66 66) 98),(R (R Z2961 u123 123) u125 125),(R Z4127 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2005,Z3318,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2257,Z3938,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z329,Z1503,(R Z2695 u120 120),(R Z4059 u93 93)⟩,⟨Z613,(R u34 Z1800 34),Z3071,Z4148⟩,⟨Z917,(R (R Z2058 u112 112) u120 120),Z3635,Z917⟩,⟨Z1213,Z2330,Z3960,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 (R u82 Z1316 82) 92),(R u63 Z2398 63),(R Z3985 u93 93)⟩,⟨Z405,(R u63 Z1571 63),Z2755,(R Z4086 u112 112)⟩,⟨Z723,(R Z1899 u109 109),(R Z3199 u190 190),Z723⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3901,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u92 Z1423 92),Z2539,(R Z4018 u93 93)⟩,⟨(R Z509 u66 66),(R u98 (R u65 Z1694 65) 98),(R (R Z2880 u55 55) u184 184),Z4111⟩,⟨Z794,(R u98 Z1950 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z794⟩,⟨(R u82 Z1107 82),(R Z2220 u123 123),Z3923,(R u82 Z1107 82)⟩⟩,⟨⟨Z281,(R u92 Z1442 92),Z2633,Z4047⟩,⟨(R Z563 u79 79),Z1777,Z2990,(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2009,Z3417,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1177 u95 95),Z2269,Z3944,(R Z1177 u95 95)⟩⟩,⟨⟨Z336,Z1538,(R (R Z2721 u55 55) u181 181),(R Z4063 u93 93)⟩,⟨Z628,(R u98 Z1827 98),(R (R Z3097 u28 28) u188 188),Z4152⟩,⟨Z949,Z2064,Z3665,Z949⟩,⟨Z1225,Z2339,(R (R Z3965 u79 79) u93 93),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u92 (R u82 Z1329 82) 92),(R u127 Z2425 127),Z3994⟩,⟨(R u65 Z441 65),(R (R Z1629 u28 28) u160 160),Z2789,(R Z4096 u120 120)⟩,⟨Z780,Z1905,Z3221,Z780⟩,⟨Z1023,Z2170,Z3906,Z1023⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1427 92),(R u98 (R u82 Z2577 82) 98),(R Z4030 u120 120)⟩,⟨Z522,(R u98 Z1731 98),Z2919,(R Z4115 u112 112)⟩,⟨Z814,(R (R Z1982 u55 55) u167 167),(R u63 Z3268 63),Z814⟩,⟨(R u82 Z1114 82),Z2229,Z3928,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1446 92),(R Z2644 u123 123),(R Z4051 u93 93)⟩,⟨(R (R Z590 u28 28) u140 140),Z1782,Z2997,(R Z4136 u112 112)⟩,⟨(R u82 Z902 82),Z2016,Z3496,(R u82 Z902 82)⟩,⟨Z1182,(R Z2275 u112 112),Z3949,Z1182⟩⟩,⟨⟨(R Z350 u79 79),Z1542,Z2727,Z4068⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1837 98),(R u63 Z3125 63),(R Z4158 u120 120)⟩,⟨Z961,Z2106,Z3774,Z961⟩,⟨Z1247,Z2375,(R Z3969 u79 79),Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1271,Z2382,(R Z3975 u79 79)⟩,⟨Z381,(R u63 Z1557 63),Z2745,Z4074⟩,⟨Z713,Z1850,(R u63 Z3136 63),(R Z4163 u120 120)⟩,⟨Z967,(R u34 Z2128 34),Z3854,Z967⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1367 u59 59) u155 155),(R Z2458 u176 176),(R Z4010 u120 120)⟩,⟨(R u65 Z452 65),(R (R Z1656 u95 95) u128 128),(R u127 Z2846 127),Z4103⟩,⟨Z785,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),Z785⟩,⟨Z1059,Z2207,(R Z3914 u120 120),Z1059⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1433 92),Z2604,Z4037⟩,⟨Z546,(R u98 Z1739 98),Z2958,(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),Z1993,(R u63 Z3273 63),(R (R Z826 u79 79) u112 112)⟩,⟨Z1126,Z2242,Z3934,Z1126⟩⟩,⟨⟨Z314,(R Z1473 u157 157),Z2681,(R (R Z4056 u93 93) u112 112)⟩,⟨(R u92 Z605 92),Z1794,Z3013,Z4142⟩,⟨(R u82 Z912 82),Z2031,Z3601,(R u82 Z912 82)⟩,⟨Z1202,(R Z2300 u173 173),Z3956,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1286 u93 93),(R u63 Z2392 63),(R Z3979 u79 79)⟩,⟨Z401,(R u63 Z1566 63),(R Z2751 u125 125),Z4080⟩,⟨Z720,Z1881,(R u63 Z3140 63),Z4167⟩,⟨(R u82 Z999 82),(R u98 Z2148 98),Z3896,(R u82 Z999 82)⟩⟩,⟨⟨Z172,Z1381,Z2513,Z4015⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1669 1) 34),(R u127 Z2852 127),Z4108⟩,⟨Z790,(R u98 Z1943 98),(R u63 Z3240 63),Z790⟩,⟨Z1076,(R Z2217 u123 123),(R Z3919 u79 79),Z1076⟩⟩,⟨⟨Z244,(R u92 Z1439 92),Z2623,Z4043⟩,⟨Z558,Z1746,(R (R Z2964 u123 123) u125 125),(R Z4128 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2006,Z3327,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2258,Z3939,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z330,Z1504,(R Z2696 u120 120),(R Z4060 u93 93)⟩,⟨Z621,(R u34 Z1810 34),(R (R (R Z3093 u28 28) u59 59) u188 188),Z4149⟩,⟨Z935,(R (R Z2061 u112 112) u120 120),Z3637,Z935⟩,⟨Z1214,Z2331,(R Z3962 u79 79),Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1319 82),(R u63 Z2399 63),(R Z3986 u93 93)⟩,⟨(R u1 Z414 1),(R u63 Z1572 63),Z2778,Z4090⟩,⟨Z777,(R Z1900 u109 109),(R Z3200 u190 190),Z777⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z2157 98),(R Z3902 u93 93),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R Z190 u66 66),(R u92 Z1424 92),(R u34 (R u18 Z2551 18) 34),Z4019⟩,⟨Z512,(R u98 (R u65 Z1695 65) 98),(R (R Z2883 u55 55) u184 184),Z4112⟩,⟨Z795,Z1955,(R u63 Z3265 63),Z795⟩,⟨(R u82 Z1108 82),(R Z2221 u123 123),(R Z3924 u93 93),(R u82 Z1108 82)⟩⟩,⟨⟨Z287,(R u92 Z1443 92),Z2639,Z4048⟩,⟨(R Z564 u79 79),Z1778,Z2992,(R Z4132 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2010,Z3418,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1179 u95 95),(R Z2271 u112 112),(R Z3945 u93 93),(R Z1179 u95 95)⟩⟩,⟨⟨Z342,Z1539,(R (R Z2722 u55 55) u181 181),(R Z4064 u93 93)⟩,⟨Z633,(R u98 Z1828 98),(R u92 Z3112 92),(R Z4154 u120 120)⟩,⟨Z950,Z2088,Z3697,Z950⟩,⟨(R Z1231 u120 120),Z2345,(R Z3966 u79 79),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1332 82),(R (R (R Z2430 u79 79) u109 109) u112 112),(R Z3997 u109 109)⟩,⟨(R u65 Z446 65),(R Z1630 u160 160),Z2799,Z4098⟩,⟨Z781,(R u34 Z1910 34),Z3223,Z781⟩,⟨Z1037,(R (R Z2193 u59 59) u171 171),(R Z3908 u109 109),Z1037⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1428 92),(R u98 (R u82 Z2583 82) 98),Z4032⟩,⟨Z524,(R u98 Z1732 98),Z2922,Z4118⟩,⟨Z815,(R (R Z1983 u55 55) u167 167),(R u63 Z3269 63),Z815⟩,⟨(R u82 Z1115 82),Z2230,Z3929,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1454,(R Z2645 u123 123),(R Z4052 u93 93)⟩,⟨(R u92 Z594 92),Z1789,Z2998,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z906 82),Z2019,Z3500,(R u82 Z906 82)⟩,⟨Z1191,Z2282,Z3950,Z1191⟩⟩,⟨⟨(R Z351 u79 79),Z1545,Z2732,(R Z4069 u109 109)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1838 98),(R u63 Z3126 63),Z4159⟩,⟨Z962,(R Z2112 u109 109),Z3813,Z962⟩,⟨Z1248,(R (R Z2376 u109 109) u112 112),(R Z3970 u79 79),Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879686289) (lf 66527500754985) (lf 1597475)) (node (lf 13892722831) (lf 1728707) (lf 134705476960436) (lf 16107044931)) (node (lf 12550643867) (lf 13893189830) (lf 3391803) (lf 12550643867)) (node (lf 11879653543) (lf 120960977617098) (lf 3375485) (lf 11879653543))) (node (node (lf 4765048839) (lf 7852171315) (lf 129207784521898) (lf 11677491246)) (node (lf 96766755176584) (lf 13490512007) (lf 1056863) (lf 123159932829786)) (node (lf 10537361549) (lf 63228026200147) (lf 3162443) (lf 10537361549)) (node (lf 58827831861259) (lf 139103053766869) (lf 102264245534736) (lf 58827831861259))) (node (node (lf 900812294115631238) (lf 12416524441) (lf 139104396091597) (lf 13825065014)) (node (lf 1237015) (lf 58829174317131) (lf 3326211) (lf 15704342629)) (node (lf 319523) (lf 1777863) (lf 3162467) (lf 319523)) (node (lf 7315267629) (lf 6510338127) (lf 102264782405656) (lf 7315267629))) (node (node (lf 9887797121270329483274) (lf 2072757) (lf 132506990739632) (lf 15369453626)) (node (lf 119307280507029) (lf 8634004080183119200394) (lf 3309861) (lf 15704457322)) (node (lf 1482925) (lf 15101272217) (lf 3342701) (lf 1482925)) (node (lf 96768768688270) (lf 860261) (lf 102265050841116) (lf 96768768688270)))) (node (node (node (lf 1597575) (lf 16174686353) (lf 108807751488355205353373736) (lf 15033720928)) (node (lf 113811198697611) (lf 1745091) (lf 70926621024345) (lf 983107)) (node (lf 14698111123) (lf 6510207053) (lf 3522875) (lf 14698111123)) (node (lf 11879653513) (lf 1810525) (lf 3359103) (lf 11879653513))) (node (node (lf 10134610055) (lf 2007221) (lf 68726792478797) (lf 123156980039726)) (node (lf 5570453523) (lf 598087) (lf 8658067577) (lf 131956025983066)) (node (lf 10403111055) (lf 14698586323) (lf 3490127) (lf 10403111055)) (node (lf 129205167038635) (lf 123709890928797) (lf 123154966773776) (lf 129205167038635))) (node (node (lf 5033385995) (lf 1414164371814629418) (lf 1974385) (lf 1876022)) (node (lf 10268893331) (lf 58829174300683) (lf 3482023) (lf 933989)) (node (lf 1368227) (lf 1728663) (lf 3408231) (lf 1368227)) (node (lf 1450157) (lf 6510321753) (lf 123155503644696) (lf 1450157))) (node (node (lf 918828892453707914) (lf 1135009372759752860) (lf 1666395641519816754) (lf 12483182650)) (node (lf 972861642219094152) (lf 7315497035) (lf 3408175) (lf 138554572243056)) (node (lf 1368103) (lf 1008925627771322520) (lf 3482023) (lf 1368103)) (node (lf 26941189365777) (lf 1908965) (lf 123155772080156) (lf 26941189365777)))) (node (node (node (lf 1335443) (lf 63225610018867) (lf 1630362445917470794) (lf 15704809578)) (node (lf 13892968591) (lf 1745101) (lf 13872528070709319761976) (lf 123159127523406)) (node (lf 120409073868947) (lf 7584096335) (lf 3195205) (lf 120409073868947)) (node (lf 15637749897) (lf 68725718605853) (lf 3473791) (lf 15637749897))) (node (node (lf 13355901063) (lf 11437260579116744491030) (lf 68727060930605) (lf 128654538260526)) (node (lf 12013723795) (lf 14564270279) (lf 8658034785) (lf 15369764960)) (node (lf 1261710) (lf 7852433491) (lf 3391835) (lf 1261710)) (node (lf 129205167022219) (lf 139103053717661) (lf 9664610320) (lf 129205167022219))) (node (node (lf 10403045515) (lf 12550758555) (lf 70926084153393) (lf 933942)) (node (lf 10268893319) (lf 120410416455883) (lf 3178765) (lf 16913309820)) (node (lf 368681) (lf 66526963769429) (lf 3211625) (lf 368681)) (node (lf 1433647) (lf 15101296856) (lf 128653061865496) (lf 1433647))) (node (node (lf 43433863553039) (lf 1515697) (lf 68727597867123) (lf 14631329882)) (node (lf 1269787) (lf 15906611405) (lf 3359031) (lf 1269787)) (node (lf 30239724199943) (lf 51133398278171) (lf 3309941) (lf 30239724199943)) (node (lf 11879702701) (lf 1612345848116297798) (lf 10469916700) (lf 11879702701)))) (node (node (node (lf 4764803079) (lf 63225610002451) (lf 129758144512202) (lf 1335416)) (node (lf 792713258540826760) (lf 1630279) (lf 1711438235534524508) (lf 131955220676686)) (node (lf 10478164982626875817996) (lf 7584096329) (lf 3342661) (lf 10478164982626875817996)) (node (lf 58827831877675) (lf 68725987057693) (lf 85771570872336) (lf 58827831877675))) (node (node (lf 110510650499207) (lf 66524279136297) (lf 132507057873101) (lf 138550143057966)) (node (lf 15944596496403) (lf 14564270217) (lf 3195139) (lf 15033319520)) (node (lf 53328528777241) (lf 16443449557) (lf 3408225) (lf 53328528777241)) (node (lf 8633913991695749628042) (lf 9298167940976811278492) (lf 10200834072) (lf 8633913991695749628042))) (node (node (lf 13624369291) (lf 1532061) (lf 16175169768) (lf 13087752250)) (node (lf 31338296188951) (lf 120410416439435) (lf 3293473) (lf 983142)) (node (lf 1482915) (lf 66526963769369) (lf 3457387) (lf 1482915)) (node (lf 11142112669538808283150) (lf 106994141352965631956762658) (lf 138548666662936) (lf 11142112669538808283150))) (node (node (lf 96216999387275) (lf 680003) (lf 68727329415221) (lf 835651)) (node (lf 50031738707987) (lf 5302214671) (lf 3506487) (lf 50031738707987)) (node (lf 1384489) (lf 121510733439179) (lf 3424633) (lf 1384489)) (node (lf 132503030849705) (lf 1908841) (lf 11678277678) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 16174686381) (lf 66528037642313) (lf 1597603)) (node (lf 113811198713999) (lf 1859779) (lf 66528306077785) (lf 16107724912)) (node (lf 14698127515) (lf 13893189774) (lf 3440955) (lf 14698127515)) (node (lf 12416524455) (lf 120960977617050) (lf 3391869) (lf 12416524455))) (node (node (lf 9597689991) (lf 1482931) (lf 1941613) (lf 13087653934)) (node (lf 1204243) (lf 13893165191) (lf 1056831) (lf 15369715802)) (node (lf 14832345237) (lf 63228026183699) (lf 3244363) (lf 14832345237)) (node (lf 90068884478223274941366282) (lf 139103053766861) (lf 13087408144) (lf 90068884478223274941366282))) (node (node (lf 900812294652502150) (lf 101716906541208) (lf 139104396091565) (lf 14630469686)) (node (lf 30238247673875) (lf 58829040082955) (lf 3350935) (lf 15705350250)) (node (lf 352291) (lf 14564253847) (lf 3309923) (lf 352291)) (node (lf 11879686315) (lf 6376087631) (lf 13087473688) (lf 11879686315))) (node (node (lf 86321394720907) (lf 1417373) (lf 64329148555347) (lf 12483084346)) (node (lf 101715094462601) (lf 8634058123378647646346) (lf 3326245) (lf 138554169589866)) (node (lf 1876141) (lf 14564270233) (lf 3285391) (lf 1876141)) (node (lf 96768768655502) (lf 893029) (lf 13087506460) (lf 96768768655502)))) (node (node (node (lf 1204363) (lf 8855234388183685070992) (lf 132506789159081) (lf 1876131)) (node (lf 11745222791) (lf 1679561) (lf 13872528070710125199448) (lf 1597560)) (node (lf 12550627467) (lf 7583948877) (lf 3350935) (lf 12550627467)) (node (lf 15637815465) (lf 53332555817037) (lf 3383707) (lf 15637815465))) (node (node (lf 11208351879) (lf 11437260579666835947558) (lf 68726792478765) (lf 11677769774)) (node (lf 10134659219) (lf 7047028807) (lf 8658067569) (lf 14630666330)) (node (lf 10335993998) (lf 14698569875) (lf 3162451) (lf 10335993998)) (node (lf 102816082649227) (lf 139103322218701) (lf 9664512016) (lf 102816082649227))) (node (node (lf 5033517067) (lf 1414164371814629402) (lf 7584194665) (lf 835638)) (node (lf 10268893331) (lf 58829979607051) (lf 3514795) (lf 1876082)) (node (lf 1400995) (lf 1630359) (lf 3424615) (lf 1400995)) (node (lf 15906250925) (lf 53332555800609) (lf 10201374744) (lf 15906250925))) (node (node (lf 1171471) (lf 4228341815) (lf 1666395641519685682) (lf 12483231802)) (node (lf 972878684850667668) (lf 893005) (lf 3440943) (lf 983154)) (node (lf 30239724216359) (lf 1794139) (lf 3359091) (lf 30239724216359)) (node (lf 26941189333009) (lf 1941733) (lf 15369207836) (lf 26941189333009)))) (node (node (node (lf 1597587) (lf 63225878454323) (lf 1630362445917470762) (lf 16107462768)) (node (lf 7600842263877932630150) (lf 1876173) (lf 68727329366109) (lf 15369617486)) (node (lf 8043618171440365453450) (lf 6510206993) (lf 3227973) (lf 8043618171440365453450)) (node (lf 1400875) (lf 68725987057749) (lf 3506559) (lf 1400875))) (node (node (lf 13356032135) (lf 1515577) (lf 110016382146554406048989228) (lf 131953073193006)) (node (lf 14161207443) (lf 15638012103) (lf 8657969249) (lf 15033221216)) (node (lf 1228942) (lf 14564368595) (lf 3490139) (lf 1228942)) (node (lf 6862972516324592599178) (lf 139103053652125) (lf 9664659472) (lf 6862972516324592599178))) (node (node (lf 11476787339) (lf 102816283967642) (lf 7584161841) (lf 983094)) (node (lf 1237139) (lf 129206509478091) (lf 3277079) (lf 15704342630)) (node (lf 10773348927599370633250) (lf 53332287332377) (lf 3342697) (lf 10773348927599370633250)) (node (lf 11142112670088899674150) (lf 1843420) (lf 131951596797976) (lf 11142112670088899674150))) (node (node (lf 43433863536651) (lf 1507504) (lf 66528306159701) (lf 15033983072)) (node (lf 50029725442067) (lf 1062970472097464460) (lf 3408183) (lf 50029725442067)) (node (lf 56628540203047) (lf 12765570287955625001034) (lf 3252619) (lf 56628540203047)) (node (lf 97318524526737) (lf 1612345848116297766) (lf 10469965852) (lf 97318524526737)))) (node (node (node (lf 1543626759) (lf 63225878437907) (lf 129758144512170) (lf 16912769148)) (node (lf 79724123619464) (lf 56630151012359) (lf 1711438235534458972) (lf 13825359950)) (node (lf 86322065875085) (lf 7583899665) (lf 3162439) (lf 86322065875085)) (node (lf 32438747488267) (lf 123709890978005) (lf 10939924496) (lf 32438747488267))) (node (node (lf 92919001325703) (lf 66524279136281) (lf 132507057873069) (lf 12482723894)) (node (lf 29139004497941) (lf 15638012041) (lf 3219847) (lf 15033368672)) (node (lf 53328528777233) (lf 14564368533) (lf 3440993) (lf 53328528777233)) (node (lf 1417261) (lf 9298154428528259072156) (lf 10939990040) (lf 1417261))) (node (node (lf 13624500363) (lf 2072763) (lf 132506990739632) (lf 113262180548666)) (node (lf 84628054252200188107210772) (lf 129206509461643) (lf 3178789) (lf 16912449638)) (node (lf 1417385) (lf 15101272277) (lf 3178861) (lf 1417385)) (node (lf 97318524510351) (lf 106994141370980030466244642) (lf 10940022812) (lf 97318524510351))) (node (node (lf 113809185431691) (lf 811075) (lf 68727597867093) (lf 1597542)) (node (lf 50031738707979) (lf 5302181903) (lf 3522871) (lf 50031738707979)) (node (lf 3825541159) (lf 121510733439131) (lf 3449251) (lf 3825541159)) (node (lf 11879702673) (lf 66528037642343) (lf 442403) (lf 11879702673))))) (node (node (node (node (lf 1204359) (lf 11879653521) (lf 66528037642281) (lf 13825761358)) (node (lf 11745222795) (lf 11953940565911115726914) (lf 66528306077753) (lf 933955)) (node (lf 120409073885339) (lf 13893157006) (lf 3473723) (lf 120409073885339)) (node (lf 15637749927) (lf 120960977551514) (lf 3416479) (lf 15637749927))) (node (node (lf 10134560903) (lf 1515701) (lf 68727060930667) (lf 113261375242286)) (node (lf 5570224147) (lf 927851487757353094) (lf 778303) (lf 14630568026)) (node (lf 14832345229) (lf 12470404363979179180050) (lf 3342667) (lf 14832345229)) (node (lf 96218878664843) (lf 139103053766813) (lf 113259361976336) (lf 96218878664843))) (node (node (lf 1138699) (lf 1531963) (lf 9298226494919463764140) (lf 15033172022)) (node (lf 30238247673863) (lf 58829979639883) (lf 3416479) (lf 16107044965)) (node (lf 417827) (lf 1777815) (lf 3342691) (lf 417827)) (node (lf 1417387) (lf 1843297) (lf 113259898847256) (lf 1417387))) (node (node (lf 95118293082253) (lf 2072749) (lf 64329148424243) (lf 128655343566906)) (node (lf 119309428007063) (lf 1679437) (lf 3244331) (lf 16107061360)) (node (lf 1876149) (lf 123709622493337) (lf 3375473) (lf 1876149)) (node (lf 96218677297294) (lf 958565) (lf 113260167282716) (lf 96218677297294)))) (node (node (node (lf 1335435) (lf 1466419) (lf 128108407095464) (lf 1335398)) (node (lf 13892706439) (lf 1745097) (lf 13872528070710125199416) (lf 16913031292)) (node (lf 14698111115) (lf 6510207049) (lf 3547567) (lf 14698111115)) (node (lf 12416524425) (lf 68725987057755) (lf 3408255) (lf 12416524425))) (node (node (lf 13355835527) (lf 11437260579666835947542) (lf 59930564993069) (lf 15369355310)) (node (lf 10403094675) (lf 729161) (lf 8658067553) (lf 14630715482)) (node (lf 10335993998) (lf 981901281160872082) (lf 3277139) (lf 10335993998)) (node (lf 129205167055019) (lf 123709890863261) (lf 128652524994576) (lf 129205167055019))) (node (node (lf 9597722763) (lf 1414164371814563866) (lf 62129722695729) (lf 15704342582)) (node (lf 10268893319) (lf 99739700883462732043010058) (lf 3547567) (lf 983141)) (node (lf 1466531) (lf 118761350283414) (lf 3457383) (lf 1466531)) (node (lf 1417357) (lf 106390194929471084095537184) (lf 15369175064) (lf 1417357))) (node (node (lf 25839664226315) (lf 4228341807) (lf 1666395090623021106) (lf 138550948364346)) (node (lf 972878684850667656) (lf 14832738507) (lf 3457327) (lf 16912449650)) (node (lf 56628003282983) (lf 52233044189267) (lf 3391859) (lf 56628003282983)) (node (lf 62125695688745) (lf 2007269) (lf 128653330300956) (lf 62125695688745)))) (node (node (node (lf 873787397950750854) (lf 32439284424723) (lf 1630362445917274154) (lf 933923)) (node (lf 1187857) (lf 1876181) (lf 14020102025498824900700) (lf 13825261646)) (node (lf 51129237069845) (lf 7583948817) (lf 3260741) (lf 51129237069845)) (node (lf 32438747504683) (lf 53332555767837) (lf 3539327) (lf 32438747504683))) (node (node (lf 7305658333200028598407) (lf 31339772813337) (lf 110016824881924623227781164) (lf 11677876270)) (node (lf 14161240211) (lf 13490512009) (lf 3162371) (lf 128657893703776)) (node (lf 10335993998) (lf 14832804051) (lf 3318163) (lf 10335993998)) (node (lf 8633859947400709554314) (lf 8265136760400524181660) (lf 138548129792016) (lf 8633859947400709554314))) (node (node (lf 13624270987) (lf 1532085) (lf 13577380161132188991536) (lf 16912449590)) (node (lf 1237127) (lf 129207314784459) (lf 3490073) (lf 16107044966)) (node (lf 1384611) (lf 66526963769417) (lf 3359083) (lf 1384611)) (node (lf 11142112670088899674126) (lf 1843416) (lf 10201481240) (lf 11142112670088899674126))) (node (node (lf 43433863536647) (lf 581699) (lf 66528306159669) (lf 1597541)) (node (lf 32437539397643) (lf 1695823) (lf 3424567) (lf 32437539397643)) (node (lf 56628003266567) (lf 12765570287955625000986) (lf 3375481) (lf 56628003266567)) (node (lf 132503030849709) (lf 1612345848116068390) (lf 138548935098396) (lf 132503030849709)))) (node (node (node (lf 4764852231) (lf 98968060313746) (lf 1062978719843958954) (lf 11677384750)) (node (lf 96766755192972) (lf 12027628456416746422278) (lf 16980484317) (lf 13825409102)) (node (lf 10537361557) (lf 7584096273) (lf 3211591) (lf 10537361557)) (node (lf 58827831894059) (lf 123709890977997) (lf 95667175669776) (lf 58827831894059))) (node (node (lf 110511187435657) (lf 11511025036863824265240) (lf 139104127639757) (lf 548918)) (node (lf 86321931657363) (lf 1663051) (lf 3285391) (lf 138553498501216)) (node (lf 53328528744465) (lf 14832803989) (lf 3490145) (lf 53328528744465)) (node (lf 3288703019) (lf 9298167940976408625308) (lf 95667712540696) (lf 3288703019))) (node (node (lf 15944059559947) (lf 16980074677) (lf 16175169712) (lf 119859250413626)) (node (lf 84628054252200188107210760) (lf 129207314768011) (lf 3195173) (lf 131957099724906)) (node (lf 1482921) (lf 14564368537) (lf 3244397) (lf 1482921)) (node (lf 792729753094504590) (lf 125359560868002) (lf 95667980976156) (lf 792729753094504590))) (node (node (lf 9731956871) (lf 1630403) (lf 68727597867061) (lf 15704342595)) (node (lf 10537361555) (lf 12322848423038629232654) (lf 3211577) (lf 10537361555)) (node (lf 7046832169) (lf 121510733373595) (lf 3187075) (lf 7046832169)) (node (lf 16174686383) (lf 62129454243881) (lf 1335350) (lf 16174686383))))) (node (node (node (node (lf 1335431) (lf 16174686377) (lf 108807456308923179341512744) (lf 14631067738)) (node (lf 13892706443) (lf 1679555) (lf 66528305946681) (lf 1597554)) (node (lf 12550627475) (lf 113813011087502) (lf 3506491) (lf 12550627475)) (node (lf 12416589993) (lf 120410617757850) (lf 3441021) (lf 12416589993))) (node (node (lf 13355786375) (lf 1482901) (lf 62129722712109) (lf 119858445107246)) (node (lf 5570256915) (lf 1646665) (lf 210015311609918) (lf 128657491050586)) (node (lf 990878240020267148) (lf 12470512450370236071954) (lf 3457359) (lf 990878240020267148)) (node (lf 129204361732267) (lf 139103322218709) (lf 119856431841296) (lf 129204361732267))) (node (node (lf 2885902347) (lf 32439015923739) (lf 9298240007367613317292) (lf 827446)) (node (lf 1252013892092182534) (lf 50033081278475) (lf 3449251) (lf 16108003440)) (node (lf 811043) (lf 1728711) (lf 3359079) (lf 811043)) (node (lf 15906218155) (lf 53332690051161) (lf 119856968712216) (lf 15906218155))) (node (node (lf 112711552868493) (lf 2072733) (lf 1666395641519816786) (lf 131953878499386)) (node (lf 828746454143238280) (lf 630859) (lf 3359023) (lf 16107110512)) (node (lf 1026919682631073954) (lf 123709622395033) (lf 3457393) (lf 1026919682631073954)) (node (lf 1450033) (lf 1876195) (lf 119857237147676) (lf 1450033)))) (node (node (node (lf 1597579) (lf 32439284441139) (lf 1925227) (lf 15704342563)) (node (lf 113811198697607) (lf 1876169) (lf 13872528070710125068344) (lf 119860592590926)) (node (lf 14698373275) (lf 7583948873) (lf 3178821) (lf 14698373275)) (node (lf 15637881001) (lf 53332555816989) (lf 3441023) (lf 15637881001))) (node (node (lf 11208417415) (lf 11437260579666835849238) (lf 68727060930637) (lf 11677777966)) (node (lf 10403111059) (lf 860233) (lf 8658034801) (lf 138553095848026)) (node (lf 1261718) (lf 5973385299) (lf 3359067) (lf 1261718)) (node (lf 129204361715851) (lf 139103322218653) (lf 131951059927056) (lf 129204361715851))) (node (node (lf 10403029131) (lf 11584834533905444192282) (lf 8657969257) (lf 16107044918)) (node (lf 1253527) (lf 99740291179273090748661770) (lf 3383707) (lf 1876088)) (node (lf 1859747) (lf 1777753) (lf 3178857) (lf 1859747)) (node (lf 1941677) (lf 15101296856) (lf 10201382936) (lf 1941677))) (node (node (lf 25839664226311) (lf 4228309039) (lf 2007157) (lf 13826023502)) (node (lf 972878684850651272) (lf 15906480331) (lf 3522863) (lf 16912449656)) (node (lf 56628540153895) (lf 52233044189211) (lf 3424627) (lf 56628540153895)) (node (lf 62125695688721) (lf 57731273252903) (lf 131951865233436) (lf 62125695688721)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 1630361895557480490) (lf 1335410)) (node (lf 97316511015049) (lf 1026937276964864194) (lf 1711438235534524524) (lf 128656685744206)) (node (lf 10478164982626875818004) (lf 6510190609) (lf 3293509) (lf 10478164982626875818004)) (node (lf 58827026571307) (lf 53332555702301) (lf 83572547584016) (lf 58827026571307))) (node (node (lf 84122371432583) (lf 66524279136309) (lf 139104396091627) (lf 11677925422)) (node (lf 14161436819) (lf 15638143177) (lf 3187075) (lf 131956428636256)) (node (lf 18143888220177) (lf 14832836821) (lf 3375457) (lf 18143888220177)) (node (lf 8633913990596238000266) (lf 9298167940976811344028) (lf 85772107743256) (lf 8633913990596238000266))) (node (node (lf 11476885643) (lf 1532077) (lf 132507057856689) (lf 12482797626)) (node (lf 1253401) (lf 129207314800843) (lf 3490077) (lf 933990)) (node (lf 1417379) (lf 53332287234073) (lf 3391851) (lf 1417379)) (node (lf 11142112670088899641358) (lf 63229100089443) (lf 10201530392) (lf 11142112670088899641358))) (node (node (lf 9731956875) (lf 614467) (lf 68727329415253) (lf 1876163)) (node (lf 50031738724379) (lf 5302214727) (lf 3473719) (lf 50031738724379)) (node (lf 92370185240710) (lf 12765570287955624935450) (lf 3408249) (lf 92370185240710)) (node (lf 11879702697) (lf 1612345298024710182) (lf 11677319203) (lf 11879702697)))) (node (node (node (lf 4764917767) (lf 1482805) (lf 129758144315562) (lf 102266258800686)) (node (lf 96766755192968) (lf 13893181639) (lf 139104597410012) (lf 138552290541646)) (node (lf 121506572230805) (lf 1728595) (lf 3260743) (lf 121506572230805)) (node (lf 58827026554891) (lf 139103322218715) (lf 9664118800) (lf 58827026554891))) (node (node (lf 110512261177481) (lf 12416622745) (lf 139104127639725) (lf 1597494)) (node (lf 954862087519248530) (lf 50033081294923) (lf 3293443) (lf 1876070)) (node (lf 1297089471455625232) (lf 1777875) (lf 3514795) (lf 1297089471455625232)) (node (lf 7315234859) (lf 6510338139) (lf 10200989720) (lf 7315234859))) (node (node (lf 24740957921293) (lf 1482909) (lf 16175136944) (lf 123157785346106)) (node (lf 101715094462613) (lf 8043708269824413548682) (lf 3227941) (lf 15704408170)) (node (lf 1876137) (lf 15101272265) (lf 3309933) (lf 1876137)) (node (lf 96768768688294) (lf 827491) (lf 10469425180) (lf 96768768688294))) (node (node (lf 11745239183) (lf 1663171) (lf 112434676543674628493180980) (lf 15705071722)) (node (lf 10537361547) (lf 113813078204559) (lf 3359035) (lf 10537361547)) (node (lf 7046897705) (lf 120410684874907) (lf 3219847) (lf 7046897705)) (node (lf 132503030849681) (lf 66527500755017) (lf 12483584058) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc62d481ef0c51 0x13aa2a3c58b0a8d 0x14c18146f38af6 0x1acc1fd86ba8deb) (w 0x1acc1ac85ce8def 0x15ec2bc46f98db2 0x1bee1b182968af3 0x122a37ec58b09cd)) (q (w 0x162425346ff87f6 0x162c2c44701899e 0x1c0e25385370b13 0x13fa2a3c5470ae9) (w 0x14d427047058b16 0x1c1e14281530a2e 0xfdc2a6c4c90a99 0x16262c485748e13))) (q (q (w 0x1c3637f870b894e 0x1062387c2d70701 0xc02388c27f0506 0x15400a47138532) (w 0x14418147158052 0x1c660d681e48e2f 0x129a38dc17303a5 0x2bc09845938b26)) (q (w 0x4ca38fc1330e3b 0x6740ea4721819a 0x1c96159840c8e47 0x1c9e254847d092d) (w 0xf4a394c43708b1 0x10dc20c472b873e 0x1cbe11f81668e5b 0x4ca398c36707a9)))) (q (q (q (w 0x33c0974733819e 0x1cde04881308e6b 0x1ce630e80910c81 0x18fc2fe80850029) (w 0x133c2c0473b8c3a 0x14f629f853c8e7b 0x14a2293c5690a4d 0x131c27a45298a7e)) (q (w 0x14dc2c5852e8e7f 0x132e26585068a5f 0x14ca283c5850a01 0x181c00a44cb8996) (w 0x1a3400a47418ce2 0x19cc00a47438c36 0x17fc00a47458c12 0x3f407f87478cb2))) (q (q (w 0x1d2e0e482688e93 0xcac00a474d84e6 0x163e2c784a68e9f 0xa5c3a8c3ab07a5) (w 0x1d4e1ea836706ca 0x1d561d583a7052d 0x1bea397c2410e5d 0x244347435d86ba)) (q (w 0x21c34746fb8c4e 0x132427647578e82 0x1d1404386908eb3 0x1bf637e85808eb7) (w 0x1d7634880910c51 0x523a7c74f070d 0x1d7e14b860b8c16 0x4243b0c10d0029))))) (q (q (q (q (w 0x9fc14083808ec7 0x1ac41df86a28ecb 0x1af41df86ae8ecf 0xfac1f6849e8ed3) (w 0x18fc2fe80148ed7 0x13b42b485908edb 0x1dbe0eb84ed894e 0x782277c4cd09dd)) (q (w 0xe8c14b41a5834a 0x1dce2c285828ee3 0x4c23bac0910269 0x95c3974777810e) (w 0x18ec32485fd0ef3 0x1df628782848ef7 0x1dfe368861b02cd 0x130e0a984c309c5))) (q (q (w 0x4ba271c0850261 0x1e0e08387818192 0x1e1631481ab0e89 0x1e1e04380850c49) (w 0x43c08581070e81 0x42c08380148f13 0x1e3628384f28f17 0x4ba3c7c2310496)) (q (w 0x161429847918212 0x1e4e3aa83ce8a63 0x1aea3cac75507a5 0x1aea3cbc4ad0952) (w 0x194a3ccc4af0966 0x13d23cdc6450962 0x48c05f46f38de6 0xa5a091c227067a)))) (q (q (q (w 0xf4c180827f05da 0x2ae05581228f3b 0x48e056811d017d 0x523cfc3fb07e9) (w 0x2fa3d0c5f90c46 0x47e056833d023e 0xcf633786050029 0x1e8e35984b10db1)) (q (w 0x1b9a3d2c18508bd 0x1e663cc86b70962 0x159a3d3c2b708bd 0xe4435044c98992) (w 0x15522b3c5e90d7a 0x162e2ba85558b16 0x4c406680c90ec1 0xfe422f47a98266))) (q (q (w 0x1eb60ce824c8f57 0x1294078810f0cbe 0x56c0b082428f5f 0x13142c184988f63) (w 0x11c424785770f67 0x1ede22f86b68f6b 0x1eda3dcc57b0add 0x12341fc87b78dee)) (q (w 0x11a42b584cf0aea 0x1ad435983d70942 0x1eee35d86bd08e2 0x5cc35b81fd0c51) (w 0x13cc246822b0dee 0x15b426784c50aea 0x128423487bb0ad6 0x1ad435983d7094a)))))) (q (q (q (q (q (w 0x1bde35d86bd08e2 0x108c212845b0d6d 0x15dc3db848c8f7b 0x1ef424b8583098a) (w 0x9c41128243031e 0x1af423886b50942 0x1de435c82330d76 0x8cc37b82170cbe)) (q (w 0x1ae432286b10c12 0x1ede211845a8ef3 0x12341e383f9092a 0x16042ba84a1091e) (w 0x1ef60c7845e878f 0xb823dfc2a30609 0xe0c1c387c185da 0x74437d80910f87))) (q (q (w 0x1f1e02981308f8b 0x1f2613e82810699 0x1f2e354831d0b4d 0x1f3613e827f0601) (w 0x4ba3e7c08d0029 0x34c09747d18162 0x190c0b986a48fa7 0x1f5e1ae834c8fab)) (q (w 0x15542c047d985fe 0x15b42c284f28aab 0xc041a383868fb7 0x126439e856a8fbb) (w 0x1cf6250821708d2 0xef23efc2a3060d 0xa243b283870206 0x1f8613f8281050e)))) (q (q (q (w 0x176c3f1c3990e79 0x1cd408781030bfe 0x185c121847107ae 0x5642fe860d0c22) (w 0x1d5c3f0801502aa 0x21c3bc83c1077e 0xcdc1a647e5811a 0xe0c16882ff077a)) (q (w 0x34c084832b070e 0x1974083812e85a3 0x11c41eb83990e7a 0x190c35286ab0bce) (w 0x1de41df82d10d4e 0x4ba168c7e501a6 0x1f9406982d101fa 0x1f96112826885a3))) (q (q (w 0x1f023f3c5750921 0x94c1c3838300a6 0x85c18f865b021e 0x19bc2348467041a) (w 0x1cbc10183c68f83 0xd641fd85c50d32 0x133c2ba848f091a 0x11c41eb87c10ad6)) (q (w 0x1a5c32086950d36 0xb44302868f0d26 0xf041df82330942 0x43c09842d18ef2) (w 0x15ac23482170cb6 0xd642478575099e 0x11c41eb87a90b8a 0x1a5c32086950d36))))) (q (q (q (q (w 0x128433786050d1e 0xf1e1e083bf0466 0x354397c0d30029 0xe1c09a82d90f53) (w 0x1fae22e86e48fd3 0xc123f6c3eb0889 0x43400a87ef8062 0x1fc60998131015e)) (q (w 0x1de43f082d1078e 0x5540ac8242878f 0x2bc06a87608fe7 0x15da3b0c1330262) (w 0x1fcc1e347f58ee6 0x1e221e3c2d10e66 0x1974099813101aa 0x133c2b58469042e))) (q (q (w 0x1fce1ac848f0aea 0xf5c23887330b8e 0x1a9c32186a50d56 0x8cc25082d1078e) (w 0x1d82168c779077e 0x1e421e3c61b0d1a 0x2343a187f781a6 0x1a7c1e387f9810e)) (q (w 0x1de41e082d10ed2 0xf1e3fb801485a3 0x1fa23fdc087011a 0x1fc23f4c1350692) (w 0x1a2c34e86ad0ff6 0xefc1e082d10c32 0x30409942d18ef2 0x764379822a8ef3)))) (q (q (q (w 0x1bce2528217033a 0x94c3fec1c50369 0x21c046878b0fff 0x94c02987fc9003) (w 0x1a441e186a09007 0x19cc400810f100b 0x12d2403c6091006 0x426d88098afa)) (q (w 0x65c0cf880b82a6 0x1bcc403865e901b 0x8340e8806b0d72 0x203e239848e900f) (w 0xf840a984270811 0xe4c23b8498884f 0x109c0a883fd086a 0xb0c1428353101e))) (q (q (w 0x31c0cf8413082e 0x156c25c84d30002 0x12f426d850f0a9e 0x147428f84b70976) (w 0xaac00f829d0a36 0xfcc1fb83e104ea 0x155c27a854b045e 0x131426385750b02)) (q (w 0x139c27484eb099e 0xf5c1e084a50942 0x19642ff87fa803f 0xf041df865b0cba) (w 0x5460f38272818f 0x84400f819f83ae 0x1ac16884a50432 0x1a1c3fd401f828a))))))) (q (q (q (q (q (q (w 0xb0e30b869b0d56 0x201c1df83c1003e 0x1a5c4008664803f 0x184436f83c1042e) (w 0x74400f86b50cfe 0xd64247401f841a 0x79c3dd86b88727 0x13d426384eb03ae)) (q (w 0x1294035801f0456 0x88c3e8821c87fb 0x1e24213c253029a 0xf5c3e04477811a) (w 0x1a7c34d868f08e2 0x13142b684770d3a 0xf041df819309e6 0x131c27581d907fa))) (q (q (w 0x129400f822b09ea 0x1fec353447780d6 0x12e633f86110d2e 0x31a25dc3c1077e) (w 0x76425d819d08ee 0x8ac27a84c709d6 0xff403584a5003e 0xff62c2856c803f)) (q (w 0x1d14084832b0f85 0xf0c042808b0d42 0x19cc3ae862905ea 0x42419587c488ef) (w 0x1bec312808b067a 0x17e41e344bd8f0e 0x1f8425e8091011a 0xefc1e086fb0f0e)))) (q (q (q (w 0x7e00f83c788ee 0x129423487db0459 0x7c0b983c689a7 0x1a921e3c6b3003f) (w 0x1a54306867b0ff6 0xf1c1e083bf0a37 0x1fec320401f803e 0xf1e31f85fd0c86)) (q (w 0x147e1e083bf003e 0x19122a7c19d03b1 0x116200fc01f0a3e 0x8ec2e4451f8846) (w 0x8c23aec7350ab7 0x1eee25284690fb6 0x1a823aec75d0d75 0x12643d7846706da))) (q (q (w 0x13142c085010ada 0x75c27384e9099e 0x5cc139812f03ce 0x12942508477019e) (w 0x1aec238864500d6 0x1ad435c86b307ae 0x191435d823b0b92 0xdb600f82d10d7a)) (q (w 0x9a225ec66f0979 0x40c00a815702b2 0x1443f087890212 0x31c3f185e48adb) (w 0xf040878103011a 0xcee19d80be818f 0x1ebe07380ed04aa 0xdb41df80c70ad9))))) (q (q (q (q (w 0x15b615c8040818f 0x2b407380eb0312 0x234040801504e6 0x19c430385c70252) (w 0xb4402880c70d1e 0x8ec1b683c1077e 0x1cd42dd40c7803e 0xb463f0833d0ff6)) (q (w 0xb4404387350b89 0x4ba168c7d30eae 0x31c16887c18052 0x8ec1b683c1077e) (w 0x1a7a00fc3d7003e 0x7c063c7690ff2 0xefc28d836d0782 0x1fea00fc36d0782))) (q (q (w 0x1ab434e86190d16 0xdb41e083bf0a37 0x11c4063401f803e 0x12e400f80c78a36) (w 0xb0c1b683bf0782 0xf1c1b683c1077e 0x7e1b683bf0782 0xb0e25b84b50001)) (q (w 0x4c21b6c2d90605 0x141c2a443c78206 0x12de0fe845e896b 0x11aa25cc0330609) (w 0x4243a2451b88e2 0x1f160e181b68f87 0x13a23e8c02f0265 0x1fe628087db8b0a)))) (q (q (q (w 0x78a25cc4b903c9 0x7923e2c1e50f8a 0x1f143fdc1490296 0x7c3fd87f08f8b) (w 0x11c43f147f18fc2 0x185c2ed85ff07ae 0x186430885fd0c1a 0x1efc3a18745002a)) (q (w 0x19ac0ce86368fc7 0x42408187e29003 0x1f8400f810d021e 0x17fc10b87ba8fc7) (w 0x94c0b983d708e2 0x17f430686170bf2 0x53430c861b0c22 0x4d43f480c10296))) (q (q (w 0x1f8400f87f10fc6 0x1ae41e0869a8c37 0x19141e086408f77 0x1aec1e0869c8fc7) (w 0x1a7c1e086bc8fe3 0x203e3048760900f 0x5cc02d81e50c49 0x8bc19e838702d2)) (q (w 0x30406a80d30692 0x43c267813509e2 0x1cf4247865b0aea 0xf5c1cc823b06b2) (w 0x1a5c34a85e50b8a 0x11c425284a10782 0x204e02d83869023 0x35406983490e8a)))))) (q (q (q (q (q (w 0x197c0878253026a 0x8ec37b820d042e 0xf1c39988110b92 0x1eec3f187f1100e) (w 0x1a3a30dc01f0c36 0x1bde40283bf0782 0x1ccc2e3823b0fe5 0x1ab423886430942)) (q (w 0x1aac1eb83bf0d56 0x1fce1df86a70d4a 0x140c24c836f0495 0x15bc26784c70b02) (w 0x128410b84690ad6 0x1d74269436f894a 0x1ae432281350182 0x1d763df878a89a7))) (q (q (w 0x197c304867309a6 0xf5c35d847106de 0x1ae435086b30d6a 0x1da437b87f30c8a) (w 0x1d12269c01f0c36 0x354069830700b6 0x1d7409a82530696 0xdbc32f84d3041a)) (q (w 0x1ae435083d708e2 0x1ad432286bb0d66 0x1bdc3f986730c12 0x7e00f861b0ed2) (w 0x123a1b7c555082d 0x19cc1a7835d0ab6 0x129410b824e89a7 0x156e0b981d88aab)))) (q (q (q (w 0x1262266c4cd0a11 0xe643f8850988e2 0x543ef88070bca 0x12843f081090206) (w 0x108c24b461b8782 0x1ab420c84710ebb 0x1d9c3b4867107ba 0xefc00f84a10c36)) (q (w 0x12841cc84988c37 0x201606a81328fe7 0x1fcc2f380fd0e82 0xefc3b486ad08e2) (w 0x204627f84cf0b02 0x17943f984710fe1 0x204416b8103100e 0xf0400f80570c36))) (q (q (w 0x13fc26785810296 0x156c352461b8262 0x204603584a50df6 0x189411d808b05a1) (w 0xc7c1c382d70d3a 0xefc00f80c708d6 0x2343a740c78782 0x30409742d185ae)) (q (w 0x85c25280c7045a 0x140c263856f09e6 0x1314274861b1022 0xefc1e081930a02) (w 0x22c0468624818f 0x52c0638109002a 0x186c40887e100a6 0x64c28084c509d2))))) (q (q (q (q (w 0x1062063c3bf0782 0x1a540e383dd05ae 0x7640b981b30d7e 0x20443f080c703a2) (w 0xf041df801f094a 0x13a412281930296 0x14c0358501098a 0x8ec1c940c78c36)) (q (w 0x186e39a85c50727 0x4bc01480d30679 0xf0400f805305a2 0x523a7c7e10296) (w 0x34c409c3491026 0x1f843a7813501aa 0x234397474f8296 0x19c4098812f00a6))) (q (q (w 0x52c1df874f0dee 0x64c063855501e2 0x1cbe059812e818f 0x1f4c09780d51025) (w 0x1f7a3a7c7e10296 0x205616b8813811a 0x15c084865b002a 0x7c3f0874f021e)) (q (w 0x1d3e0a580c70782 0x1e2440bc08d0f7d 0x30409a4819877e 0x139c2788811045e) (w 0x8ec1c98575099e 0x5cc40c87350b8e 0x197423881ad0c4e 0x1da437b86ad0d4a)))) (q (q (q (w 0x129425080c70e9e 0x64c1e083bf003e 0x5404887de818f 0x43c02b81090366) (w 0xb5c20c81c70fba 0x192432084e787ba 0x244181474f8296 0x190c3f0874e8fbb)) (q (w 0xf041df801f018e 0x1a6c36584e6818f 0x52c1e0801f0fc2 0xefc06386ab018e) (w 0xb5c1ee8420818f 0x139e34d86cb0c2e 0x139a3a7c17307ed 0xefc00f86ab0fc2))) (q (q (w 0xf72273c0c70782 0x186a3efc14f07ce 0x12542c184c50aee 0x128419583830712) (w 0x11c43f1841b0846 0xb5c40383c10d3a 0x31c3f087df0842 0x4ba30dc4e7003e)) (q (w 0xf04302861b0e2a 0x1f843ef842105ae 0x1ea409a801f018e 0xb741e082d70c0a) (w 0x7c06387df0842 0x1c142c0461b8fc2 0x1fcc38ac24b0e0b 0x40c32d85e5042e)))))))) (q (q (q (q (q (q (q (w 0x11c430d80f1021e 0xb5c3f188070d3a 0x12943f087df0842 0x139c06383c1003e) (w 0x171c3ec87328c37 0x15dc2358393063e 0x160c26784c50ad6 0x11c433884a10b02)) (q (w 0x206432e82170d5a 0x234099456b877e 0x179c07e87410fb3 0x1ab4238856b0fe6) (w 0xefc33886070f52 0xbbc16d87a9025e 0x190c1ee841b0842 0x1da437b86710c0e))) (q (q (w 0x31c273861b0ece 0xc1a063c01f077e 0x34c3d4875b05b6 0x1824339834b01aa) (w 0x16421044e785ea 0x1c5424c456b80ae 0x85c3a280fd0ace 0x1294250878b0cbe)) (q (w 0x3c435e86090ce6 0x1f7c2b587bf0c37 0x7c273812f0ce6 0x1ae435e86bb08e2) (w 0x23437b80c70c8a 0x139c097856b0c36 0x1aec3ef86b908e2 0x19cc00f86f70c8a)))) (q (q (q (w 0x1d8230dc0c70d7a 0x1aec269834d005a 0xe2418f838105aa 0x16042b7849908d6) (w 0x140c26784c70aea 0x128410b824b09fe 0x1824339801f094a 0x186c06386bd0d62)) (q (w 0x1d12269c0c70d72 0x42408684ff81aa 0xc0a2b7c0c70c36 0x11c435c471585ae) (w 0x15bc26987698d76 0x43432f87450c8a 0x31c35e810f0212 0x4ba269c0f10c36))) (q (q (w 0x1efe304856f8f52 0x1f86063867309a6 0x10823f9c3150d6d 0x1f84403c05300aa) (w 0x31c339801f0fbe 0x1f841a481348fc3 0x204630d84d3070e 0x4d440882dd0f51)) (q (w 0x182430d84d30fc2 0x7e00f80c70ce6 0x1f9a063c31d0d31 0x18142b744d387f6) (w 0xb5c16e827f0782 0x1f8621b841a8c37 0x76437881930d6e 0x13d426384eb03ae))))) (q (q (q (q (w 0x129431481730456 0x186c3df47e7803e 0x4ba30dc27f05ba 0x1efe30d86f709ce) (w 0xfec0f3845f0d51 0x13ac24881d707f2 0x13d426784c70aea 0x181c2b744c789e2)) (q (w 0x1bdc16d87bf077e 0x172227ac27f0c36 0x1f9c1a6823b06ba 0x1ac03e808b005a) (w 0x1acc35d86b10fbe 0xb5413f86090f52 0x164084874506fe 0x13d4087865f042e))) (q (q (w 0x127a2b7c6b90c8a 0x15bc3b0461b88de 0x197a2b7c27f0c12 0x2343f3878b042e) (w 0x4cc03580910102 0x1ae435986450fbe 0x13d402c86090f52 0x1efe2b786f704fe)) (q (w 0x59c1ae818901d9 0x9cc13085c904ca 0xb4c3df82330476 0x1aec3d4856f0dee) (w 0x7c30486b10c8a 0x15be27a805904fe 0x8ec05a87d70b8d 0x1d9c32186ad0e82)))) (q (q (q (w 0xb5c169808d05fe 0xefc27a805904fe 0xd7407646bb8ade 0x8ec00a85c50046) (w 0x1fc434982d50212 0x4cc35d86f70fc6 0x13d402c827f0f52 0x1aee119856f0782)) (q (w 0x1efe30282d70c0d 0xd34115834f098d 0x5cc32e80b5042e 0x1a9437d87890e82) (w 0xbfc32186ab0d5a 0x129425082d7011a 0x1ea4099806b0d76 0x15bc1df83c10f7e))) (q (q (w 0x131e13f84f500b2 0x124421b83fb0d31 0x133c0d985750836 0xd3c11584f104ca) (w 0xb4312834d02e6 0x196c00a82170116 0x1a541bf810f0212 0x1bdc3f187f10f76)) (q (w 0x128435d8133098e 0x1ea43ef801f094a 0x15bc1df83c10f7e 0x131e13f84f500b2) (w 0x127a267c78d0455 0x21c16844f1886e 0x22c00a42d18fd2 0x4bc08781090366)))))) (q (q (q (q (q (w 0x10fc3b080530f52 0x1f7c21084190296 0x15be10b846c89eb 0xf7235dc0570f8d) (w 0x6ca1eec14f0506 0x4cc04680910f12 0x1e360a580570f52 0x4c409780870f51)) (q (w 0xefc338814b0f1a 0x106421f84210dee 0x7c263876707ba 0x2443c581b28f1b) (w 0x4bc0998057011a 0x1bdc3c6867309ce 0x106421f84210296 0x7c263876707ba))) (q (q (w 0x1f7c0a5842089cf 0xb461c3828105a2 0xe043b8c3a10ee1 0xa843b183868f1b) (w 0xf0433747bf868e 0xcac1c347d78ce6 0x12942ad47e78222 0x1fa63eb84f48ab7)) (q (w 0x7c099834b060e 0x7a3f8c4e7098e 0x1fa627384c70fd2 0x108420c843f0365) (w 0xb443018283021e 0x1fa4043809109ea 0x1fc427384c7003e 0x10fe14f830085a3)))) (q (q (q (w 0x4c1ae80cb0699 0x139e0b986f2898f 0x13d623384230c35 0x976401825d0439) (w 0x156230dc1110705 0x15a628285598ad2 0x197c0ce8555082e 0x7240f046f38d72)) (q (w 0x6040f047e9838a 0x60401781768fe3 0x181a0c0c1e103ca 0x792303c609077e) (w 0x18a4408c7c500ae 0x1efe3df82969033 0x182613e86090d62 0xf0430286930f7d))) (q (q (w 0xe041d083a30c12 0x9f400f83030dee 0x8a42404347868e 0xa441d0c2ef093e) (w 0x1bdc170869306fa 0x181602c82d1003e 0xb8c14882ed0741 0xe86168801f0ece)) (q (w 0x6741fb84b50aa9 0x17e42ff83d702e6 0x17f430686170ff6 0xa8c3c480150c22) (w 0xb441df83c10c0a 0xe8408480f10532 0x4d413e834700b2 0x1bcc40c44b58696))))) (q (q (q (q (w 0x1ae43a283d70066 0x43c35a86450d66 0x1641d08109096a 0x4d40788347057a) (w 0xd1e168827d0696 0x93225ac2170495 0x18122b4c4150ad2 0xe8440783c1060a)) (q (w 0x190a1d0c34700b2 0xe840984605877e 0x18262c285568743 0x1bce09a8349070d) (w 0x1d9e3a283c10679 0x4243b380070ec1 0xc1c37b86f3021a 0x1f5a1d0c3470742))) (q (q (w 0xd1c1d0827f060e 0xe861028098868f 0x155a379c4cd0491 0x4243c045578fb6) (w 0x4243c4865c8ec3 0x1efe00283bf0fa6 0x1efc32f878b025d 0x34c0098011000a)) (q (w 0x1f8c04387ce8f17 0x197a2fec63f0bfa 0x21c12e865b0782 0xb4400f801500a2) (w 0x43c12947bf868e 0x53430385ff0f9f 0x1d6c1df87568bff 0x181e37b82f5011a)))) (q (q (q (w 0x1efc1e0808d0cb5 0x17fc1a386590cbe 0x1bdc087825c8def 0xd1c168801f0c0e) (w 0x7443e9801f8bfe 0x7443c5801e84bb 0x19741df865e8bff 0x17fa37bc109020e)) (q (w 0x1ad22ffc193033a 0xd1c16885ff0976 0x17fe18e86e48977 0x1a923abc1e708bd) (w 0x19123adc6b3077e 0xefc35546058c0a 0x131428085550d72 0x1d6c302855b09d2))) (q (q (w 0x1ac3e980f10212 0x972302c4bb068e 0x443fe86050dee 0x9760e882d10016) (w 0x43c40181610439 0x52c02981b9036a 0x9fc14083868c0b 0x1acc1e086948def)) (q (w 0x140426284e90ab6 0x1d9a3adc7bb0aaa 0x4ba3b3c0150f9a 0x2343ad878b81e2) (w 0x17f4035876701aa 0xd1c3038605003e 0x4ba3adc1d105a2 0x14402a83870692))))))) (q (q (q (q (q (q (w 0x3c42aa4349868e 0x13142dd85010e6a 0x156c27384e90476 0x1864308860d0c2e) (w 0x181400f83490eb6 0x12ec12e85fd0c0e 0xd1c03582d103a2 0x9762be852a803f)) (q (w 0x1ea43c843498a1e 0x2442fc86230f42 0x12f437d8787011a 0x7c23b83bf0782) (w 0x148200fc34705a2 0x2443d042d18afa 0x22c19e4347811a 0x1bec08483470c4a))) (q (q (w 0xf06099812f00a2 0x1c8223bc2d7070d 0x52c3ff44bb811a 0xae405044bd84a6) (w 0x139e212849a898b 0xa5a274c57b0a95 0xcdc14b4501873a 0x14ae08481348a43)) (q (w 0x116422e818b0819 0xd6c1af82968a97 0x156e15882968aab 0xd322bdc55507a9) (w 0x17f617683790aaa 0x14022a3c54707e5 0x13d420846058736 0x181e1ea801e89eb)))) (q (q (q (w 0x126a37dc5590829 0x67421281d50dfa 0xc1a37ec4a50942 0x16ec00a47218122) (w 0xf0c35145bb8b86 0x894139475b8d26 0x1e1e2c0849a8ecf 0x27410280430135)) (q (w 0x2024287479180ee 0x202a287c2850002 0x1ab23d4c20f042a 0xeea3ddc69d0786) (w 0x523dfc25b04b2 0xf0c19e415582aa 0x1dc09847d78e82 0x190c1e186408fb7))) (q (q (w 0x17141e185c68fc7 0x200e05781328fff 0x127a404c1c904e5 0xadc1ea43398672) (w 0x57c01f8296901f 0xedc14883b8807f 0xee60438132876f 0xe0a40cc2d70601)) (q (w 0x123a40dc38705da 0x11c42c4c4a70b12 0x1c0e38183cc903b 0xdcc40fc5310b19) (w 0xb1c2874373894e 0x16417042c7857e 0x1112410c3830702 0x11bc245444585e2))))) (q (q (q (q (w 0x1094208482387f2 0x9c15a8042904b 0xd9414b4027831a 0x72c22242b586ce) (w 0x10a413c45f08b2 0x10e050809d0046 0xdda414c2110e0d 0x1fc40f2482b871a)) (q (w 0x1c5e02c87168fe3 0x14be1ba852f0799 0xb3c260850b0a49 0x1dc09545258002) (w 0x20b618886328257 0x129a417c20504e5 0xe64381458d8b1a 0x160c2c2858c9063))) (q (q (w 0xe343814583892a 0x146628c82848b0b 0x4d204cc0e30131 0x13342ca4833810e) (w 0x20de253824f106b 0x9ca41cc34f07a9 0x96c30f483b8466 0x13ee28684fa907b)) (q (w 0x1436253822d0b2a 0x17e631185f90ec5 0x9ca3b1c0690139 0x20fe103845f031e) (w 0xfc2420c3d30c51 0x144c142484387f6 0x211604083028a27 0xe02423c2bd083d)))) (q (q (q (w 0xa12424c2d5073a 0x164425345178a2e 0xd261a482848b23 0x129a299c53f0a65) (w 0x1c343194835906a 0x9ac30f484b8c5e 0x20d641a824a909b 0x207e253881f06e9)) (q (w 0x213e1e9833707a9 0x214609780510265 0x12023efc2830fbd 0x53410e43ed87da) (w 0xcb6140832c843b 0x6da0d9c14b0365 0x52c0da41b78296 0xb7e13f82de836b))) (q (q (w 0x1c920bbc14902ed 0x9f4152448187d2 0x6e60a581b8854b 0xb82171c27f05c5) (w 0xfac22342e184fe 0x10361f4840c888f 0x68a1a3c087068d 0x12bc37f41a38286)) (q (w 0x101e1f084068dff 0xb3a23fc3e508fd 0x9dc16642cf84ee 0x10261f08408859b) (w 0x10ca21ac3e30869 0x9e4192443387c6 0xc9e13c8326864b 0xf6214ec2750539)))))) (q (q (q (q (q (w 0x51c1ed43d9828e 0xe4e258839287b7 0x1ff2392c3bf1055 0x1fec0c047fd8296) (w 0xdb6043836c8303 0x1e3a292c2770a49 0x50c406478f84d6 0xb1e13b82c68ff7)) (q (w 0x16122fec27f0bf9 0xefc2974585877e 0x12fe25f80008a5f 0x54a000c4c10001) (w 0x13740a944c189b6 0x137626f815289b7 0xa120a9c4e102a5 0x145414244df8a22))) (q (q (w 0x129e2ca84a6850b 0x135a26ac53f09a9 0x15f42a044d78a7e 0x136e2bf84da89c3) (w 0x137226fc57f09bd 0x15cc28944dd8ae6 0xa162b182848a23 0x12fa26cc53509b1)) (q (w 0x14d428b44bf8a6a 0x628580008a27 0x520a4c1490029 0x53c00a415982b2) (w 0x52e0a58014829f 0x520a6c14d0029 0x183400a415782ae 0x145630b80148a17)))) (q (q (q (w 0x5228bc6130029 0x186400a45358bb6 0x150630880148a7f 0x59a00ac59b0029) (w 0x340b34007800e 0x460088166801b 0xf620b3c60302cd 0x9ec1ed43d984f6)) (q (w 0xf661ef83d887b7 0x182a1edc3df07b5 0x61424045638cee 0x53e141814e8903) (w 0x142a0b3c67702cd 0x1a1c28a450b8cf6 0x145e34185168a2b 0x14fa29ac5e30a69))) (q (q (w 0x19fc2a0453f8d16 0x562d180148a83 0x16122b9c26d0f59 0x103422f457d895a) (w 0x1fb40e5815b0aff 0x9ac30e45858a96 0x166e07b824a8b2b 0x176e00680070299)) (q (w 0xf4a301c3ad07a5 0x1d4431c460b8712 0x1846298858c8c1b 0x1c1a309c2c506e5) (w 0x12f21ffc3ff0802 0xa5a30bc00b016a 0x1866311862d109e 0x4c23a8c4410a95))))) (q (q (q (q (w 0x15417147ad81e2 0x1fb2171c3050602 0x1fb622c845f0396 0x3fc098804d024d) (w 0x4400387a0824f 0xc54312480d801a 0x214e11d85889057 0x116242ac0050225)) (q (w 0x18441bb48239046 0xb1e19182c690af 0x187a3d9c7b30b19 0x11941ba45958b2a) (w 0x1172232c4990b36 0x71c22348598876 0x10cc289855e90b7 0x157e03e81328867))) (q (q (w 0xf5c37f858b1049 0x85c30e458b88e2 0x1e82082c1050c3e 0x21761bf87171026) (w 0x214e23888530c39 0x131e26380d10f41 0x10be218842f0e0d 0x10c613981c90415)) (q (w 0x11961c880f708c9 0x162a1f6c22907d9 0x10643198631058a 0xbb41ee862f0a96) (w 0x186431a862d05e2 0x18341a783d30c6e 0xf5431386250c32 0xfb61f6849e8b17)))) (q (q (q (w 0x10d2306c2ed0831 0x217e20b8411037e 0xc9a406c62d1019 0x99c2ee43498692) (w 0x101a431c38f10c3 0x118c2c4848b02fe 0x217c2c7857907ae 0x137c28885510aba)) (q (w 0x182416286130642 0xf5c20844078b1a 0x108c21b8631058a 0x10dc104845c8aa3) (w 0xec41d9829690cb 0x1174104859c8763 0x90440643b38626 0xeca433c26104e6))) (q (q (w 0x18bc18886330aa2 0x189c312858d0c12 0x154631486390c6a 0xce22b0c4c30ac1) (w 0x21a61f68339866e 0x101e1868309080d 0xeca435c4250929 0x142431c43b3886e)) (q (w 0x1dcc31983b310db 0x21be31886370b1a 0x182431783d710bd 0x16343b985090b1a) (w 0x14442ae8637058a 0xd541a8886f0612 0x18dc18886210c56 0xece1d986388a23))))))))) (q (q (q (q (q (q (q (q (w 0x125428fc3f90a3d 0xecc238855d8916 0x16343b9858f0af2 0x18c428484068767) (w 0x16343b985110766 0x18cc31b86210c56 0x4e443043b38622 0xf1417a8550880f)) (q (w 0xece1d9838d06d6 0x18d2159c2b308b1 0x82422f43b38766 0x154622088208a23) (w 0x127e31b8823093d 0x219a411c2611019 0x16f409d859d0412 0x97c4064407880e))) (q (q (w 0x984102880c90bf 0x1674430c26504e6 0x119c054832490cf 0x82413940a988d2) (w 0x8cc189859d064b 0x18d41888633103a 0xe401a486f8c6e 0x17e406a807d0542)) (q (w 0xbdc2ce83f702d2 0x104415e83850626 0xca414b862f07ae 0x10dc22086311042) (w 0x18b4311849f0846 0x15e4274838905ea 0x18e42c686090b1e 0x20b41d9862710de)))) (q (q (q (w 0x80c42f40358c6a 0xe61198273040e 0x101a01ac3c90069 0xa861d285dd04ca) (w 0x18d21d2c4c30aa5 0x127a2a9c7b308e2 0xe122a8c6230aa2 0x11b415e85dd020a)) (q (w 0x110c18f8411080e 0x18c424f85510846 0x219431883d70542 0x163c2bc87b90c5e) (w 0x18e431a858d0c12 0x1c0c189859d0aa6 0x18dc17a83110c66 0x4161d98627006a))) (q (q (w 0xa862c687730a11 0xd631b80350aa5 0xe0c12881c50365 0xacc263834c880f) (w 0x18b431184070ee2 0xca41bc83ec8567 0x106c16a82dd0566 0xace21b87df0832)) (q (w 0x1304160842d0821 0x14b418482848583 0xb56310862b0152 0xb0a160c2c10ef9) (w 0x14343d08219008a 0x188406080cb01a2 0xdec1f643798bee 0x1ff420882530846))))) (q (q (q (q (w 0xb0c30f80450592 0x11b41068219042e 0xde41a6831f0652 0xa6414d816f0582) (w 0x121c23a83f107e6 0xf5c30e82d50906 0x13a43dc86090c5e 0xacc318858f0b1a)) (q (w 0x17dc310862b0c6a 0x16f41a88355069e 0x189c31b810506b2 0xd601a86390766) (w 0x20b2082c47110d5 0x88c10e4035806a 0x1ca2160c253041b 0x32c3d042c9856e))) (q (q (w 0xd442040cb81a2 0xd9c42985bc81a3 0xb5631c83d5069e 0x111a05bc0b70c2d) (w 0x6a621084190352 0x2ae07680ab01dd 0x162c1bcc35f07a9 0x101e1af83ce8767)) (q (w 0x110e3b985790ab9 0x1864068839d0765 0xde401a862905ea 0x1d5201ac0350c52) (w 0xece1e980d186f2 0x106421082f110b5 0x137427281a288db 0x119c24984108347)))) (q (q (q (w 0xe0c1c2831f057a 0x119e1cc85dd0206 0x13d2243c06b0261 0xe0c1c2831f057a) (w 0x127e21c84588927 0x1862263c4390831 0xb1a272c28d0522 0xe2424d42c78642)) (q (w 0x154617b83f089eb 0x1c4a2a9c2d30601 0x204098455d857a 0x17e6199870e8b17) (w 0xb3a30bc1c70365 0x11a2167c77d05a2 0x1672389c4790422 0xfb23fec5dd0276))) (q (q (w 0x14ea410c297087a 0x1082221c5390886 0x1bd616d85398dea 0x131a2fcc3370bf1) (w 0x1f9c3d044c785a6 0x71c37a88130366 0x1bd616b84190842 0xe14416c0b510b9)) (q (w 0x1472420c2d70e1e 0x8cc433485389be 0x15d431c8491063a 0xfec425870108e2) (w 0x208a42dc62f0c66 0xa341da482384ca 0x13c401c854b076b 0x11bc2388639086e)))))) (q (q (q (q (q (w 0x18dc316848b0922 0x18e4238844288df 0x15e423783f90e52 0x1ff2221c6370a76) (w 0x123c1fc80390a22 0x12642c3857908de 0x20fc411863908e2 0x18a437a8443079a)) (q (w 0x18b41ee84c70c6e 0x18a431a863710b6 0x208a01cc0350c4a 0xc742ce88610482) (w 0x1c042c085090c72 0x110e31983590b7a 0x11be31b82a10c71 0xdca247c29f0a95))) (q (q (w 0x32c247834d063e 0x106431382bd05b6 0xd3c23784370566 0xe422183590b7a) (w 0xf7431486350c6e 0xe601a86250c5a 0x216c41f882310d9 0xfca065c7010b02)) (q (w 0x20a20b7c40102de 0x1254234842b0852 0x85c41e42b388e2 0x5bc159863908d2) (w 0x32c1aa835109d2 0x1c042c0858f0f72 0x17dc30e862f07ae 0x1042159c62b0c42)))) (q (q (q (w 0x137c26d842d05ce 0xfcc010829d0a3a 0xacc23a848307e2 0x32c1aa835102de) (w 0x163c2c684e90c12 0x18bc01c863107ae 0x17dc310862b0c3a 0x18d431b8629006a)) (q (w 0x32e17685208073 0xa5a159c2db0605 0xce621b82c90672 0x12421a8c43708b9) (w 0x25c02043558e16 0xe41c48840812f 0x119a1b9c0350c4a 0xf5c2c6860907fa))) (q (q (w 0x40c1c282d70c62 0x189c1c483990bba 0x18943148039071a 0x18e431a862f006a) (w 0x10b6040830487bb 0x189c31488630071 0x11041f6444387ba 0xdcc22143ed8522)) (q (w 0xd1e084834686e7 0xfe422584590c65 0xc14211829907e2 0x182427483470822) (w 0x18c41eb858d0b1e 0xe041c1870f057a 0xd431280390712 0xd1e31a862f0886))))) (q (q (q (q (w 0x18241fe882d0925 0xdcc31883d70b1a 0xf7401c8389068e 0x18bc01a86250886) (w 0x147c20840398c6a 0x11c4425434787e2 0xf761e9803886e7 0x15ea221c70109a5)) (q (w 0x18b401c83dd075a 0x152c1b943dd8c46 0xbc41a7862d0c6e 0xf541e983bb0516) (w 0xf7431c803909ca 0xf76265824c86e7 0xe7430c82d50c6d 0xe41e983730072))) (q (q (w 0xdce1dd83d285ab 0x1e5416ac2d50c69 0x119e01c86230c5a 0xd7c237c7551041) (w 0xb54311862d09ca 0xac417144838072 0x189424184670516 0xb241714035806a)) (q (w 0xf52164c28b0562 0xb543958039006a 0x81c41140358072 0x12c431b403988be) (w 0x12a431b42d58c52 0x18da233c0350c72 0x120e3198035095e 0x18b431182b70f29)))) (q (q (q (w 0xd416a83d50072 0x93201ac48308ce 0xbc422c4039899a 0x128c3da42d5852e) (w 0x120e040813288cf 0x10be23e847b085d 0x190223dc0f706e9 0xc742cf448f8626)) (q (w 0x125618886408927 0x144263c0fd0ed9 0x134e18a864e8997 0x190426fc3150b3d) (w 0x193c188864489cb 0x147e188864e8a3b 0x124a290c3130b3d 0x1fc290453b8102))) (q (q (w 0x1252290c61d0e72 0xd642df453b8a76 0x33c2df45878ca6 0x18660d682528bef) (w 0x17de32983590bed 0x193a311c1fb03c5 0x3fc2634495892a 0x1914249864e898f)) (q (w 0x6c60d882528927 0xea61d683a9052d 0x94a315c10f070d 0x343b642238446) (w 0x77a317c6490022 0xe3c297463183fa 0x18be003862e8a5f 0x1fc437ac17703c9))))))) (q (q (q (q (q (q (w 0x1c3e1e986448e17 0xe02280c3370a01 0x4c21c0c385016a 0xccc1c143858202) (w 0x2441824333866e 0x42c083876c8707 0x106c17782de8e53 0x12e438547b58842)) (q (w 0x192431744b98122 0x1ff612082728c5f 0x156a410c7170ed9 0xbb6181830505da) (w 0x78a2adc3590ca5 0x97c31748238106 0xaec021482984c6 0x5da416c0a10322))) (q (q (w 0x954317483d830a 0x12b4381484184ae 0x137e26f864e9097 0x18ba410c0af1041) (w 0x117242dc23f0482 0x1c14273485d83fa 0x7d422e45738ae6 0x14ae069852a83eb)) (q (w 0x6da058c0b10299 0x1f14385817702b6 0x125a42fc70b00ae 0xc542d448618856) (w 0x52c0a481e490c7 0x9f413f872090cf 0xc0c02d870a90d7 0x1fe63fc824c90db)))) (q (q (q (w 0x92a3e1c10d0f85 0x185c20c44cf899e 0x34c2dd46178842 0x21c6086813090df) (w 0x21ce0ba816d1015 0x16822b9c3990ae5 0x214c14e487583de 0xff4235429d84ea)) (q (w 0x74e27781d287fb 0x202a235c2170455 0x15221efc27b07be 0x73c22345498c12) (w 0x21de22e866690a7 0xbb243cc1730d65 0xbb61e983d5109e 0x4c243dc3d3003d))) (q (q (w 0x17c405487d81fe 0xf5c234405d80ba 0x106c177842080bf 0x13b627681d890ff) (w 0x19123b7c1730edd 0x1474320487990f2 0x220618886d48a3b 0x106a441c43b0835)) (q (w 0x129a442c87f10a6 0x7ec2d846f38de6 0x340038514910f 0x7c400348898d96) (w 0x1e0c330488b83ee 0x52c0ef488d8022 0x5240b3800d000e 0x1d1a0a4c00d000e))))) (q (q (q (q (w 0x223e330800d000e 0xf420a4c1670291 0xa4c14a87bf06c2 0x9bc406836b0292) (w 0x18bc135888d111e 0x158a448c23f0482 0x4bc09880cd010a 0x1d02449c6a3021e)) (q (w 0x176c003814b0f9e 0x223c4488893001a 0x9bc135880d111a 0x90411f862f02ce) (w 0x223613587468bb7 0x334448c08b0265 0x2236446876c9127 0x1872426c26f1099))) (q (q (w 0x1dee426877b04da 0x73c18a845d0c9d 0x1fc0e887390b3e 0x95c3bd81c503c2) (w 0x168418a8876912b 0x1fc44a826b0cb6 0x73c3bd81e10122 0x78243bc257038a)) (q (w 0x176a44bc1ab010a 0x158c0a445db90ee 0x95c3c18893112e 0x203243bc241047e) (w 0x2036420825704de 0x21de120823f10ee 0x225442d477b8ef6 0x196c18985a0912b)))) (q (q (q (w 0x7140f0809100fe 0x2266008888e912f 0x9ac330865f112e 0x176c43b877b112a) (w 0xcf22edc241047e 0x176a3bdc091062a 0x440a445db84e2 0xdec19a832c8293)) (q (w 0xcd60c181de865b 0x244170437b830e 0x196a43bc3871036 0xc7433348958626) (w 0x226e0458134912f 0x7760c3818303b9 0x1662063c313018d 0x17d244ec5ef063a))) (q (q (w 0x1d1244fc38d071e 0x228632f810b020e 0x16f2451c3150a2d 0x14ba452c5dd0272) (w 0x229e1ac852f8946 0x22a62f983590b6d 0x22ae35683590b8d 0x189c2ee88a70b79)) (q (w 0x21444648a78c6e 0x9ac31748ad8116 0xe3c2f0488f911e 0x9ac33048af8cbe) (w 0x2252458c0110c5e 0x77437a48958122 0x34c06a888d00ae 0x9b430e81330262)))))) (q (q (q (q (q (w 0x10dc22d41dd84d6 0x9ac0db84d30deb 0x7dc0c78269066a 0x4bc26582250486) (w 0x21439c80d30b3e 0x774045873b00fe 0x9b430e85db0f62 0x60c0bb41dd84d6)) (q (w 0xcd60f081df0116 0x90a265c8951099 0x132c0f18183044a 0x176c0ee863b109a) (w 0x132c0fe88968997 0x132e0ee863b109a 0x1516261854507b1 0x223633086590765))) (q (q (w 0x3f43e9489583ba 0x78c13488ad1167 0x1ec412181f70306 0x77431d884d0bb6) (w 0x132c32f8895044a 0x15c0f044cb83ba 0x4c406980d50e8e 0x16840fd807f0266)) (q (w 0x77431d884d0996 0x7ec12881e083bb 0x34c06a810b002a 0x132e0ee81330262) (w 0x523e9c1070fa5 0x2136045807f010a 0x132e0ee87d30996 0xb8244ac3110b5d)))) (q (q (q (w 0x226a170c3871036 0x21dc295438781aa 0x1bdc1c3814b0656 0xe1e0d681ab021e) (w 0xf42295c31d0db9 0xc4c3c287bf068a 0x9441448287025e 0x22c048814b067a)) (q (w 0x6ac3e9838703a2 0x1e141a283d4870f 0x52c435866f0626 0x1f4c1c3813301aa) (w 0x132c0e881dd0356 0x8941bd8242870f 0x228a1c3c5db070e 0x87412944cb83fa))) (q (q (w 0x9bc3214785844a 0x9bc3b646278c4e 0x9bc32247a18f42 0xe6435746298c52) (w 0x16c23dfc89f0bce 0x77243bc5b508e2 0x2294453489b84b6 0x156c09b852e913f)) (q (w 0x9bc2cf85bf0bbe 0xcb41e88629113e 0x189c078831f067e 0x119e1c88466867f) (w 0x177c32986550ca2 0x18dc23386348a5f 0x14bc13785dd0c72 0xcfc313834d069e))))) (q (q (q (q (w 0x1f4016810f0202 0x8cc06a8133025e 0x7743e983870bb6 0x14c3c2433f9136) (w 0xcfc3d0810b0262 0x7760ee87d3070e 0xcfe327826f0c65 0xb02233c3d70c95)) (q (w 0x954406452f80a6 0x189e3e987a08bbb 0x18a609780290261 0x21c272c4e5067d) (w 0x177410382050262 0x18a431381dd04e6 0x9bc415859c8c67 0x4c404386330c6f))) (q (q (w 0x9cc1038205067e 0x1774314862703ba 0x1f6431b84e48c4f 0x9bc2cf44e5867e) (w 0xc5419f459d8b3a 0x9cc102859d040e 0x189219fc5dd03ba 0xc122cec64104de)) (q (w 0xcfc2ce80310252 0x41c3d0820509ca 0x9cc10386270216 0x39a19fc5dd03ba) (w 0x33401d80ed0676 0xcee18985c48077 0x39a272c7290261 0x42c098459d8312)))) (q (q (q (w 0x9540b388668bbb 0x177413981f703e2 0x132c42645dd867e 0x9cc0428091067a) (w 0x4c419f808b070e 0x189601787188997 0x189e34888630d6d 0x189c06388950b49)) (q (w 0xbc12881e4818f 0xcfc04584cb0266 0x4a41c385dc8b4b 0xe1e26585a5067e) (w 0x5428b877b0265 0x169419f81fb03fa 0xe1e1c384cb0216 0x95c12a837b0291))) (q (q (w 0x158c13982510bbb 0x132c2d283870216 0x1cbc170433f867e 0xa341dd43878016) (w 0x1efc2b344cb8516 0x132e26583d28ac7 0x78a19fc7d3067d 0x6da2b3c029005e)) (q (w 0x56c1bd81e300a6 0x11521bdc1870306 0xf407445a587f6 0x8a611484f0807b) (w 0x104a278c2c506ed 0x12c43774627833a 0x1642319c7970d7a 0x215a31bc3d70e12)))))))) (q (q (q (q (q (q (q (w 0x117231cc26d01ee 0x73c0a44709839e 0x1cbe02981de8e33 0x78a044c08910d9) (w 0xad41ea472f8e5e 0x62c0c281e28ef7 0x1e1629585ac830b 0x18ba3cbc3110cdd)) (q (w 0x18ba3d0c2070406 0x1dea3dfc201040a 0xd7c280480d875a 0x18fc17a87e31057) (w 0x1db23f1c01f0c92 0xcb2426c0c9019a 0xfac22240b5816a 0x11160198176865b))) (q (q (w 0x1422065c27f0195 0x12ac27345098952 0x215e066855e89cf 0xf7a431c8b1111d) (w 0x9e41a44147828e 0xb3e13b82ce8693 0x15ca044c0030111 0x57401d43df8966)) (q (w 0xe1e08483868077 0x1e42259c4af0e19 0x12a440e45738006 0x10be1f1842e8e1b) (w 0xffa3c8c14110e5 0x16c16f43ff87c2 0x41216fc4190836 0x1401d4105895e)))) (q (q (q (w 0x184e1e186128077 0x142240ec6611131 0x774139486d8722 0x223e0e281e090e7) (w 0x215244ac3d707e5 0xbb432248558006 0x7f42cf864f063a 0x192443581e303f6)) (q (w 0x7ec0fe84de85db 0xbb432081e309bf 0xbb6135826d0c3a 0x9b430e84df10e5) (w 0x2084098487384d6 0x190418280330266 0xce13582ed10e6 0x117422f818f0e31))) (q (q (w 0xc5432782730ece 0x1ce403f84df0b3e 0x9b430e86490066 0xc4c2da403384d6) (w 0xc4c2f2426b8d3e 0x71c0db426d8b32 0x116a176c1df0e5e 0x11722f2c3e907d6)) (q (w 0xc542d9471985da 0xcf418a80148e5f 0x136c27e823c8e73 0x136e06583d2847b) (w 0x13f636d83fb0ddd 0x139a439c07f0265 0x16c0d948998722 0x1fba44dc41b0832))))) (q (q (q (q (w 0x21fc223408f811e 0xfec37544478836 0x44433489f8dae 0x59c445800d114b) (w 0x14fa445c1f103ee 0x1b3c003800d0022 0x22b6217849a914f 0x90a458c2c5082d)) (q (w 0x120418248b58f7a 0x102c22f48b783c6 0x1b2c23886d09173 0x11c444448bb8d9e) (w 0x34008853f0e86 0x1a6a45dc8bb000e 0x53a45ec5b1062a 0xf9c003800d0022))) (q (q (w 0x1ba423886e4917f 0x17c41c886aa9183 0x137e26f86409187 0x172462c3fb0919) (w 0x46408b80b90176 0x2e623e870680bb 0x2ee22381cb0835 0x2aa08bc4a90541)) (q (w 0x2ae13983d10312 0x17020e5c2170459 0x752116c033067e 0x174420f81930ff2) (w 0x7bc2e080f70dfa 0x174c2dd85970fa6 0x152c03580870102 0x12942e688130606)))) (q (q (q (w 0xeb42db87dd0b7a 0xd7c2aa80cb05e2 0x170c2e685c70ffe 0x9c18242a18712) (w 0x9e040809f04e6 0x142223ec2bd0fb9 0x1704129819306de 0x16fc2eb84710e7a)) (q (w 0xdf416c80290162 0xc0418282bd0bfa 0xf5c1cf85d90712 0x20642e885cf0baa) (w 0x17341cd8297053e 0xa7e00f839d0b86 0xa7c00f82a10c0d 0xa7c06885d8853f))) (q (q (w 0xa7e00f85c30b9a 0x1ffc1ce85550c0d 0x170c2e6801f053e 0xa8606a886e853f) (w 0x150216cc091116d 0x1b0c008800d000e 0x44003814a86df 0x1a540b986408737)) (q (w 0x16562ca80348a13 0x17f61f483eb08b1 0x15a6019819d0ad1 0x1bf6019826f0c75) (w 0x77a383c5e50291 0x1a6a39ec1690326 0x67432647f980e2 0xe3c3a047ff8c76)))))) (q (q (q (q (q (w 0x1d12437c5350e8a 0x22de0068011000e 0x231e29a813b0029 0x232609d81390b2d) (w 0x22da235c03308d5 0x1c28548b78d62 0x232e35f800d0022 0x129a444c0111111)) (q (w 0x5cc36c41d383a6 0x12ac2c848cd8ca6 0xcc41a48cf8066 0x23460b986d2906b) (w 0x234e0eb87230c9a 0x2356019833f0cb5 0x10821eec3dd06ed 0x121424b42dd85ba))) (q (q (w 0x3f43c0448588aa 0x236603f813091af 0xe0246dc5590825 0x3fc3ed48dd85ae) (w 0x2386019870091bf 0x117a01cc039094d 0x78401588e3907a 0x180c3bd48e583be)) (q (w 0x11f623e872491cf 0x1172474c60b09cd 0xac41e48eb893a 0x22e645c8296907b) (w 0x11ea476c3af07a5 0x1ac0f0447b871e 0x12d601984b491df 0x782478c2171069)))) (q (q (q (w 0x1bd41bd48f380fe 0x1e9417646f5831e 0xb5c29c861685db 0x1e9c17882968a73) (w 0xf6431347a588ba 0x189e416846087b3 0x66c0b8816b0f51 0xe3424c482d832a)) (q (w 0xcc0ce86f291eb 0x7b60f6842e8de7 0x1e92267c033099d 0x67412447a5866e) (w 0x7e60fc86f491ef 0x1b9221ac5610869 0xe6413545618622 0xaec020426d84da))) (q (q (w 0x1a6c18985b08577 0x1ece1c687b28deb 0xe6a0f9c1f303c1 0x22221cdc167001a) (w 0xe5428c48898d96 0xf8424548f9872e 0xb9c1bb43e187ca 0xe2e1c5858d0a62)) (q (w 0x199a400c8010dc1 0xb1c1ba48fb8622 0x4c28542c786ee 0x4429a4375801e) (w 0x196a47ec00d000e 0x3fc09548fb91f6 0x1c00885168257 0xe3435348ff801a))))) (q (q (q (q (w 0xc4419e49018dc6 0x3e407d84be9207 0x241e0e7845a920b 0x62e0c581c30735) (w 0x19aa484c1731129 0x23163318667118a 0x242e1328261117d 0x2436333819d0db9)) (q (w 0x243e0ae81610415 0x165243ac8750ccd 0xd4237ec33f0dfa 0x1c3a04911840e) (w 0x23fa489c011001a 0xd6434e48ff8d8e 0x1a8c48949158b8a 0x16cc1ac85969227))) (q (q (w 0x24561e689150626 0x23242db813d0b31 0x17641ac86ee8b33 0x1a3c03885a69193) (w 0x1a3c0f781d68d1f 0x1a52347c6a90b4e 0x10dc44d48819102 0xa4614883689137)) (q (w 0xda6374870d0dc9 0x245e336819d0dc5 0x17a1b4c3690dcd 0x17e37286dd1182) (w 0x160a42cc20310b1 0x52c21048c1884a 0x23f62f588fc9233 0x6ca48dc0ff0eed)))) (q (q (q (w 0x1dc43841b38d76 0x21c610189068d77 0x16c2483c0510225 0x33c15047f98ff2) (w 0x92e019824a8543 0x93a126c0330499 0xcc124424f8066 0x166e019859a8493)) (q (w 0x11ea391c0330e45 0x904055447b877e 0x169625785a48157 0xf72219c3e30865) (w 0x51441643dd8066 0x1dbe137876e905b 0x20da21ac3e30869 0xcc46948378066))) (q (q (w 0x1ea60a287a891a7 0xe23d9c4ad0f65 0xcc23240398066 0x17609b805c88cb) (w 0x72a252c4a50df9 0x12b447a41cb8066 0x13c61e184f08dfb 0x1e9247ac03311ed)) (q (w 0xefc3d947a58bca 0xb1e1e182c6877f 0x17e373805f0da9 0x1c8a1cdc1c70735) (w 0x6d2243c0f1090e 0x7bc2d647238386 0x1d123d9c19d121a 0xe442f048f791be))))))) (q (q (q (q (q (q (w 0x144049490d8cba 0xd5438684fc923b 0x95c12a8888923f 0x4cc48e812e9243) (w 0xf542628042923b 0x247c44f4043839a 0x6b422344c586aa 0x13141b4489f84ae)) (q (w 0x1316101870886d3 0x12442bb877311d1 0x1bc435b457787f6 0xfcc010829c8de3) (w 0x1b540f785aa8043 0x12341fd88ca853b 0xcf2246c8ff1176 0x1d12451c0151146))) (q (q (w 0x922474c5171206 0x7dc13949038326 0x111e0a58446923f 0x219a03dc07b0565) (w 0x40429a486b90d6 0x145a29ac10b020e 0xb72491c10b020e 0x15b407342dd835e)) (q (w 0x42c29f456d81d6 0x237c29f4925820e 0x24a63a88296924f 0x1f8644d81c50fc1) (w 0xa2c14982ef0a95 0x7d2177c2e30602 0x1d9448c41f58876 0x24661eb88b08877)))) (q (q (q (w 0x1a5635283c30d29 0x24ae35483c30d31 0x32435c09110d5 0x7a0d2c88b034a) (w 0x4c28b47938f26 0xd7c494488b801e 0xfa42c2492986b6 0x24a43c943e98fda)) (q (w 0x1a7a2c2c01f0bfa 0xaca3c9c6af0786 0xcac30d42b3810e 0x70e0e181b28657) (w 0x186e13f82d30aa9 0xd7c367868b052d 0x12343fa81048fdb 0x1b4436586cf0d86))) (q (q (w 0x5940af81630d8e 0x3c00987d6891b 0x3542af46d18012 0x1f5e3f186408abf) (w 0x19fc346857706e9 0x123428080091116 0xe241a784a107d2 0xdd600f839d073e)) (q (w 0x108441f81db0afd 0xdf41ba846d0c2e 0x4cc097810f021a 0x1fb411d87df068a) (w 0xa7c1ad839f073a 0x1a9a1a2c01f06c2 0x24ac2bb86970786 0x1f7c2a584190d2a))))) (q (q (q (q (w 0x1d542aa879305e2 0x1eec36880cb0476 0xa7c3eb83450eb6 0x12841a7836110f6) (w 0x21ca1a2c607003e 0xd043ce4375819e 0xd1400f83d5109e 0x8ec2fe848c86fb)) (q (w 0xf4c1b08389053e 0xdf4367864907aa 0x217a1bec01f0942 0xd0c4338775020e) (w 0x2441c180890546 0x1e5400f40898f9a 0xa8e1be83450f9a 0x8ec0b985470921))) (q (q (w 0xd84044829f0c5a 0xfec1ea83d3069e 0x161435f86c707ae 0x1b3c32486c30d96) (w 0x7c250837d0546 0xc02044c3450f9a 0x7c1a2861b0682 0xc141a18482853f)) (q (w 0xd0c09942a38102 0xa8c21880910706 0x5940af85fd0486 0x7c3038361053e) (w 0x111a044c3450112 0xde400f429f82ae 0x53c14f401f8112 0x6dc0ad84448113)))) (q (q (q (w 0x1ec43f2429f8f8a 0x42c3ed42a384e6 0xd1640381308687 0x1c021bcc43705bd) (w 0x12a4374437d803e 0x13c435743c3895e 0x13c21f4c6e30d3e 0x12ac37344318c22)) (q (w 0x9ac35e44458952 0x13c400f861084d7 0x7c07b83dc888f 0x12362c084e688db) (w 0x197a248c0d50161 0x5cc27644a18622 0x10c435a44ed803e 0x152a218c01f0d22))) (q (q (w 0x8243b3450185e2 0x15de46f85408a8f 0x23822bfc1c50365 0xf0c3774585803e) (w 0x1846120891e8c0f 0x7c35088ab0e05 0xed614583b48c37 0x18b634e84af0d31)) (q (w 0x1a5635684af0d51 0x1a6634884b10d39 0x1a7645b84b1114d 0x67440084b10d69) (w 0x1a7e00f82450b2a 0x1afe36c84af0da9 0x1d52368c4af0e5d 0xd841ea470186be)))))) (q (q (q (q (q (w 0x111622286068e5f 0x16ae2d581730b3d 0x199a303c1010e69 0x193a250c65b0942) (w 0x163a36ac6d502e6 0x7c40f458f803e 0x1dd621b885c8eb7 0x1c1643687050b35)) (q (w 0xdda1e6c01f0799 0x7c17e4377803e 0x1c0e00f870285fb 0x1432386c01f0e19) (w 0x7c2c4450d803e 0x129e00f84a68b13 0x164a2c6c01f0b19 0x7c2c84593803e))) (q (q (w 0x1e4e00f88368b23 0xd2232c01f08c9 0x7c31c4035803e 0x18de00f86368c73) (w 0x160a259c01f0965 0x7c2ca4583803e 0x45e00f81168b2b 0xf723cec01f1069)) (q (w 0x7c46743dd803e 0x1bce00f86f28f63 0x74a3ddc01f1095 0x7c3b741d3803e) (w 0xe2e00f838a8edf 0x245201cc01f0071 0x7c47847d7803e 0xda600f83688fc7)))) (q (q (q (w 0x2302221c01f0885 0x7c1aa47f5803e 0x7e00f883086ab 0x1182403c25f1111) (w 0x61e0ad8187065a 0x782015c02b02ed 0x146240fc1df107a 0x221a1a9c35306ae)) (q (w 0x132c2b94357862a 0x15ce3d283d48a33 0x215c09780fd0a29 0x1dc28a412b8256) (w 0x21c37a483180fa 0x145241ac8df10fa 0x222241bc0cd0192 0x98c12f81210742))) (q (q (w 0x20c428a8131004a 0x20dc2ea813d0b62 0xc92012c0d3106a 0x1b7a04cc2090132) (w 0xc4434d83df0566 0x18d444482610dda 0x2740fd8201040a 0x13c33480990dca)) (q (w 0x1dc09880f10216 0x4ec2ea85b1106e 0x9601285f10272 0x266120823f1111) (w 0x94097409d84e6 0x145404686f48243 0x4cc02880fd0256 0x75c0f684328257))))) (q (q (q (q (w 0x20b4198830d0936 0x13bc2c082bf058a 0x194401c879d077e 0x129c1be875b0c72) (w 0x99437686330dd6 0x185434286c90376 0xe3c0198635078a 0x264192856083db)) (q (w 0x42433486ab03da 0x204418869b020e 0x17c409d85b110e6 0x3c4099806b0256) (w 0x4ca090c0250242 0x4ae09780fd1062 0x4f409c85b10be2 0x9601281210baa))) (q (q (w 0xf4c090c1250141 0xf4c35c4125831a 0x1604456418d804a 0x5e4019837d0b12) (w 0x98c12c88890cd2 0x8ec30a868504be 0xf0c1d482a70ca2 0x1bac1d786ed0892)) (q (w 0xf4c1c486cb0d0e 0x7b601286b90baa 0x7b2159c3830d35 0x81c3d241ed869e) (w 0xe861be87868707 0x1164211826f0952 0x22243b381fd0c6a 0x1bb415b86510706)))) (q (q (w 0x6341c483af0752 0x7b437282630dd6 0x9435c86870d96 0x63601286b907aa) (w 0x7b6019833f0cd1 0x160420284031159 0x8ec1be83550b12 0x1a14375865103da)) (w 0xf4c1a783890c2a 0x175401286b907aa 0x56f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,38690238350584107506073629),(16,59485062437019639940388342522091995207),(18,7651205153),(19,113811265880209),(21,11275657359),(25,516155),(26,11677450286),(28,70372703944730),(29,828755250638954631),(30,7969898747490334834833),(31,7822338328240803946633),(33,8301827561822746771601),(46,386577386038278509654456906192164514570246),(47,13651725653608265285682),(61,129206508986507),(68,76171182131329593450250374),(71,113811198763143),(75,7379494858986439647366),(76,101716369547378),(78,96768567222386),(84,111838108835827811588194388),(85,123709555024025),(88,873796744135131270),(90,14832787611),(91,1053958323832209555),(92,170161290407195015609613930756355599433762),(93,9298240006267967250602),(99,131956429406352),(101,1026942225639629000),(104,1139536065151606978),(130,114852565094406983399596124),(139,563016481593065534),(143,121508115734677),(144,995392285209403528),(145,116560313409685),(146,8301868095868727697553),(147,120956816359563),(149,86321730297970),(163,29922832695026112912244742),(164,8412526042313250930856),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,1507377),(169,14905419600110310195234),(170,873791246241448070),(171,873793445264703622),(172,873797843311214726),(179,107214464712872),(183,13208413748962376736809),(187,11275657350),(192,96218677174414),(194,128104850071694),(195,76171219020335036996460713),(197,1049464069583937707),(198,86321864261665),(207,11142662116940020236302),(209,2150183021712667094620374800023562),(210,8412526041763025109131),(212,76171182131347189529133243),(216,1058448728715903115),(217,102266259734699),(218,1053937981860438154),(219,1053944578930204810),(220,1053944579064422538),(225,102266461077675),(229,11437499272096421175318),(233,4722645732437975711782),(238,1515583),(246,933951),(249,788225053955334286),(250,132506923163821),(252,9335137971074227364009),(262,1466514),(270,12081062034),(273,102816485294234),(276,1139543212648267957),(278,10201063448),(286,247605237042488134778759692312),(292,172627285393450),(293,172627285393434),(294,172627285327898),(295,1414162721943142426),(302,3187027),(309,1135030265225281660),(310,9298086840444423774301),(322,14794739153262386675778),(328,1008925627301560472),(334,1080943082251624495),(335,70729503089362892556976266),(336,10134568984),(337,1135009372491186328),(338,113263121064070),(345,108863396134990),(346,8412728726838417309849),(347,5608386727887135186977),(349,1049431081818857606),(352,102815746965650),(353,14351864145614343323654),(355,57491443542417847953778846112267059206),(356,9335137988668561154249),(358,12175256455500821782538),(359,262473514573395310948597170186),(360,3187019),(362,72846340947973834312057026),(364,128106997612719),(366,1058470171944280203),(367,8707921672962785788108),(368,8634062630277010899082),(369,1053962173465329862),(374,72846525442416925302186153),(375,1085496167688167622),(382,1504245711217672206),(402,16174743697),(403,1522279351851835410),(405,120960977428627),(406,1135037413930541228),(409,120411087610010),(410,101716638163114),(412,76473450479740094625972418),(413,927825092631789585),(414,927821796849270862),(415,1531967),(417,12550545547),(418,129207784128651),(419,896376796195283413657660768326),(420,34458075586179676921987090),(424,139104396075184),(425,123314123386405014953541657),(426,4722911475605067776056),(427,797233348963344463),(430,1026940025743884441),(436,76171181649404297254256696),(438,14698537099),(439,1053941280395296874),(441,9298172442926768554140),(442,11745304721),(443,1558296054712582170),(444,76473450479738995181469900),(445,1053944579802652841),(446,27717009470),(448,120960977551507),(449,1085489020795371689),(450,12550643854),(451,128657558978707),(453,4722803382066447106074),(457,13872496542762679066649),(461,1067478468093370536),(464,576529479028670526),(466,13318999609771288756258),(468,8412728729037172129949),(472,9335079443521531822237),(473,139103523578050),(474,1008927827197239452),(475,1135030266232520860),(476,13892763787),(479,563013731606028350),(480,82469412519982),(481,138554572284025),(483,14698127502),(486,12987084341976316444704),(492,896375582583995310105178890287),(493,194621209395299),(494,3394610777814538207258),(496,1693423836756484184),(500,856730678146176996341057290266),(502,139104395952333),(510,1878064824006098994),(511,2454431560583041301546289728946210),(515,15101296841),(516,13282196226605859799080),(518,15638003880),(531,12550750362),(534,13893157009),(535,2535600817311215543840439949131810),(536,4746638506656493238599231621021722),(537,277331515939597768003812868140),(538,307042983687456028022492430370),(541,581900130890490747562029564038),(543,13893189833),(545,38690090848697359949873208),(546,16913399937),(547,38689574245281106233901082),(562,7708172398800220013494626989596701),(563,63229100056630),(565,11437499272096421175334),(566,3394610777814538207261),(567,76473229087284363116740802),(571,1058466323049865370),(573,12765583798204147130397),(574,104579721136910600143331354),(575,13724936101522781667380),(576,15637995687),(577,13892763793),(578,7708226811946787259666526789640240),(579,11142315338119512449051),(582,1855551773537558620),(583,113256207663121),(584,106664641618058),(585,131956428898358),(586,131955220553782),(591,132506923630797),(592,1080987069697179706),(594,1425471),(595,28992077886),(601,4464634545523806371902),(602,1414193508872806426),(603,16175136943),(604,13892968618),(605,13892788359),(606,8633918497494601515146),(607,14942159955973048975366),(608,14315123789751604543522),(609,15089887040847405711394),(610,1974445),(611,86322065752118),(612,3481969),(613,1135030815786868892),(614,3547451),(615,2176968032516785356826),(617,131946697375761),(618,3514649),(619,3514653),(620,3318049),(621,1026944424662884552),(622,14647165183078376472610),(623,113261577363510),(624,3187043),(625,11745312907),(626,102813867753526),(627,1711436585461702748),(628,3449191),(630,38689426536200734379425806),(631,3547439),(632,12765628834750780792858),(634,1711489363026616428),(637,3547447),(638,138546787524713),(639,1008889339457912928),(640,1085492869354594504),(643,3416379),(644,113254932537383),(645,80273610948710),(646,4722645736836559159318),(647,2028448957264014187361744988487686),(648,16175136913),(649,14942313105852063088706),(650,80273610948722),(651,1080944184179867760),(652,623989789920668042692085776523),(653,13651153631026661179442),(654,131956429406262),(655,131947905540150),(656,78621591388206),(658,262466865186225991416331452422),(659,3481935),(660,3514703),(661,1080992560543703057),(663,842257802512687243),(664,3416411),(665,3514715),(666,102814740168732),(668,8670987648569691291822),(669,78622665482294),(670,3514721),(671,80273610948728),(672,1053922586415644778),(674,282281160255261575416230772770),(675,16174719121),(676,2974055),(677,132506990706888),(678,3481959),(679,91277847263391892178780174),(680,13208337187768711635019),(681,129206509478086),(682,1026944424662892738),(683,2973999),(684,3481963),(685,53332287078425),(686,13892149319),(687,1187975),(689,1135030266030686301),(691,96768768532615),(692,3984978645767281827866),(693,129207784136843),(694,55616786497414924738887814),(695,13651108582383788974135),(697,1085491220087062704),(699,8633783371911648034922),(700,3449209),(701,125359426732226),(702,4612122917624927993888),(703,12483674283),(705,4722929496601989447742),(706,27717009467),(707,83569393999926),(708,4722911482202137542712),(709,13892796561),(710,27918336062),(711,28186771518),(712,28455206974),(713,28723642430),(714,12483674158),(716,702645114417979425),(717,1414180314733232157),(718,6789199049178161004692),(722,13577348635934797389872),(725,79167991635984),(733,684627416971264024),(749,12416393279),(750,8412557572458511982762),(754,16175112368),(763,83019638186038),(764,1058466323519676623),(766,1974501),(767,131949046538257),(769,15101173917),(770,8412728729038447247554),(771,12550643865),(772,3416427),(773,1843293),(774,1062978719844114637),(776,11745435801),(777,38689574245281106435366974),(779,8670987639222433071242),(780,1058448728716075162),(781,554663029665406070188411437088),(785,96218408689806),(786,8670811983991209574535),(787,8892393589807288295564),(788,1261703),(789,120410617757883),(790,131955220815950),(791,98967590600758),(792,132502896591014),(793,16913268865),(795,38689869460746876463071270),(796,38689020838445948128845853),(839,6125881977415719326687508350492710),(842,131956026122330),(844,123159127793742),(846,1008905284121591937),(847,8634085128478770290731),(861,14698029195),(863,16107184230),(872,79173495169103),(874,131948911910951),(888,8855446057364291846193),(889,576519580135342127),(890,113259362271329),(891,14698438810),(892,123155503693913),(893,1914089222441615402),(894,1711436585662947419),(895,13872496542763753201752),(896,9335079445721964552386),(897,4722803382616941117472),(898,37783396492986988307562525),(899,8892141388229699272872),(900,16174678189),(901,96218677100678),(902,4612231017210124419128),(903,14764736566),(904,15839617219),(905,13651153627726985224245),(906,129207314800782),(907,13892804747),(908,8892384588107202551974),(909,91277699689437103546294314),(910,10134642830),(911,1204366),(912,113813011087535),(913,1053939631262097546),(914,12765709902292852490266),(915,1711436585998581813),(916,102814740168758),(917,16980386011),(918,1139543212648317130),(919,1843353),(920,15101141145),(921,1253518),(922,1261721),(923,13892968602),(924,7600716163088030679153),(925,657604169670508590),(926,96768767647783),(927,3449143),(928,981864992377716826),(929,1134987379708313724),(930,1008886590141939808),(931,837749804301860922),(932,837755852756664378),(933,1135009372759793820),(934,1135009373028253852),(935,13208332681418425950255),(936,1139543212178383048),(937,1139536065151385753),(938,9335079445721964413122),(939,16175136817),(940,3481903),(941,4722780864068645797914),(942,1711498159119638644),(943,64080595611984007657504902),(944,14698094739),(945,61661710828964941218824330),(946,14765744323),(947,1482928),(948,123153691877472),(949,16980418780),(950,80273610948662),(951,4722830383871055749134),(952,9335079443522806939842),(953,3416445),(954,139104396075183),(955,13892796555),(956,1163287),(957,1026944423790395545),(958,14315123807345938333762),(959,1135006073687965820),(960,10336018579),(961,12550611091),(962,1080992563093913697),(964,102814740168794),(965,1228827),(966,76472970792326687528386754),(967,2176963526167573512214),(968,2089335797133173826439968242941962),(969,576493191252230170),(970,1139536065151434946),(971,113262784815201),(972,16107962497),(973,15033442358),(974,70372704010266),(975,13208413754460270542886),(976,132503232192566),(977,15033442406),(978,1085489020795371696),(979,132505715417264),(980,2028404386284037923462673126735878),(981,16174678121),(982,1163291),(983,56524071171448703609356424),(984,233104854622267),(985,594281947880267333963476230187),(986,8670987648019868237962),(987,132506721845357),(988,3449203),(989,4612122918174683807776),(990,132503567728809),(991,98967925956662),(992,10335936647),(993,1008926723457204320),(994,8633913992245169733770),(995,11476877451),(996,14497112214),(997,1080983767000817754),(998,1695939),(999,120409074057386),(1000,11208343687),(1001,1532051),(1002,119852807610407),(1003,871572052945076654060780355616),(1004,13892763783),(1005,10335953035),(1006,13893189807),(1007,227),(1008,9335137998015013798062),(1009,576523978181894170),(1010,1135009373095297180),(1011,120410080764051),(1012,11745468558),(1013,129754184171632),(1014,1013429227398725752),(1015,113809588076679),(1016,96218677321870),(1017,1080987062314328081),(1018,38690238436166247341850686),(1019,1794195),(1020,927820695726317583),(1021,2170465435547780508135207559380998),(1022,11812544665),(1023,1053944571010342955),(1024,1053944579064004651),(1025,10403078286),(1026,1163399),(1027,94569275564146),(1028,1507501),(1029,2028404384168011861222355525255174),(1030,8412728729036769173657),(1031,15638208713),(1032,8633913992245169840270),(1033,13893189767),(1034,129207314800775),(1035,1695879),(1036,129207314800838),(1037,120410617782426),(1038,837768498281513018),(1039,128104917229738),(1040,932330345151381558),(1041,932341891634348177),(1042,13356005721448725102666),(1043,9298244509318241878237),(1044,11275575350),(1045,8412728729038447386818),(1046,247607957310063223079140941863),(1047,12349415569),(1048,80274080784498),(1049,113809789468811),(1051,84122774093938),(1052,1843289),(1053,1441849),(1055,1974441),(1056,12550733878),(1057,13208413754460270772294),(1058,13893189777),(1059,129758144053323),(1060,1058469622188753101),(1062,84122774093878),(1064,1228939),(1065,138554573168844),(1066,981886983818403975),(1067,10268844167),(1068,16175161517),(1069,101716369547318),(1072,14020102025498824892461),(1073,837768498281513023),(1074,139104396075153),(1075,7158124910807975280774),(1076,139104060408025),(1077,932341339932147846),(1078,14020088512500852285469),(1079,67707889381477186628796509),(1080,16175136941),(1082,8855274904080005603375),(1083,1134986279055695888),(1084,123151745146919),(1086,10537255051),(1087,129207784546474),(1088,131955220594785),(1089,1085496717980573866),(1090,1135039063265132714),(1091,97318524043280),(1092,98967590600818),(1094,139103321931834),(1095,96768768712846),(1096,11745280135),(1097,11745304711),(1098,13208386729564038815782),(1099,1080966171660337169),(1100,14020088508102268903453),(1101,76473450479738993033724076),(1102,1080949682140356636),(1103,9298240006267967332527),(1104,1008891537675518010),(1105,8855364977177836732550),(1106,4624869764775942602002249773301894),(1107,98967590600824),(1108,702645111263797276),(1111,8264979100320718872634),(1112,13355924648408021327914),(1113,1286291),(1114,1085469227102896280),(1115,1008905284121591904),(1116,72846193301954303540723881),(1117,1135006073687965813),(1118,113259362271345),(1119,124806650757288),(1121,981870489063276637),(1122,113647882318670430227349560),(1123,47153494062834282639663137),(1124,1134990677303369817),(1125,98967590600806),(1126,8053448743),(1128,1053900590612340775),(1129,11142887295272188502030),(1130,13825065023),(1131,10537345171),(1132,11745312913),(1133,1914089222441812010),(1134,1058466873409659027),(1135,10537279627),(1137,132502963675270),(1138,132502963740842),(1139,1026944423119003801),(1140,8855446074956612452486),(1141,139104395960496),(1142,16980385949),(1143,96768768688143),(1145,96768768688273),(1146,1414189110826254383),(1147,8264848490437457002592),(1148,123314123386407213708361757),(1149,1080977172749623354),(1150,810742502202245148),(1151,1080962878159519856),(1152,9298212975316300472413),(1153,172634801659954),(1154,122407096840672632358789126),(1155,8043618171440365453455),(1156,108203104088588605979025455),(1157,16980402344),(1158,8043618171438351753274),(1159,1080963428250927248),(1160,139104396075177),(1161,981883686357368922),(1163,9298212957725321977899),(1164,109412029908202684592807978),(1165,13892821131),(1166,927837190817448070),(1168,12550733938),(1169,1080966725309087856),(1170,102814740168824),(1171,707145415577878648),(1172,9335137994166656245954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae434386cb0765 0xade15b86ed004a 0xadc1efc4af0dd5 0xe0c0218888856f) (w 0x8241e9876707aa 0x4dc2d882b70dca 0x1a1c2ea818d0be2 0x75a021c0250d72)) (q (w 0x1e7401c84ef105a 0x1b243fc818d894e 0x20dc07342b78d0a 0x12ec1818041010e) (w 0x248433480f7056e 0x2644448635044e 0x824101820703fa 0x19440f6845d03ce))) (q (q (w 0x17c435586ed0952 0x32c3aa86eb05e2 0xf4c15a83a90c0a 0x1cc434386cb07aa) (w 0x10602180250d72 0x3a61e8811f01d1 0xcc420284030171 0x1d6c37683550b12)) (q (w 0xe243aa82e50d56 0xf4c1a782b50c0a 0x4bc07883d50e62 0x1a1436486870d96) (w 0x6ec01286b90c2a 0x1bac25785db0466 0x2e602086e50086 0x1ae405c80e507a9)))) (q (q (q (w 0x2e64048043004a 0x49a08fc10b0361 0x9a415a80e1075a 0x138c105890f0156) (w 0x13640a940ab8fb6 0x254117813f0472 0x18d41058195105a 0x83c30a86850d92)) (q (w 0x4fe1be858081c3 0x8e40d181bf0741 0x7440f28169045e 0x934125820f01c2) (w 0x185436484fb099a 0x194406080d7004a 0x1b94257804503da 0x10c41b86ed0082))) (q (q (w 0x5741c884a7081e 0x4342f8874d0d56 0x3c402880ff00ae 0x1b2c08f86690156) (w 0x8340f682730d0e 0x1ae405c80990192 0x10437284af004a 0x2ae02188370dda)) (q (w 0xdf42c084f507a5 0x2ac36f80e1884a 0x7b401286b90dda 0x1d4c02086e5095e) (w 0x1ae434386cb0dd6 0x25a020c043004a 0x222411380e70046 0x62409180e68157))))) (q (q (q (q (w 0xd9c1b280ab02ba 0x104099812f07aa 0x1ae405c809904e6 0x1d52012c043004a) (w 0x15cc1e940418e62 0x2ae21e841e8087 0x1e4a05cc1710f51 0xa941a64123833a)) (q (w 0x2ae16980aa8347 0x1de20d8c4b10dd5 0x73405041bb80d6 0x44405982e083cb) (w 0x6ac3f881a48223 0x7960e481e48417 0x92e00680071149 0x93215bc53309e1))) (q (q (w 0x1c4433f41bf837e 0x3c009801485a7 0x198c3b7863a85c3 0x69c0f942f191a6) (w 0x4fe09f849683e7 0x9ca1b3c3fd0b19 0xe860d681fd0bba 0xe0e1e9838307a9)) (q (w 0x16421fec6fb0b21 0xac0ef44038ab2 0x20438a402b83c2 0x13661c78376883f) (w 0x162227ac1fd11c9 0x12a409f45618476 0x15ce0788376827f 0x19521fec2c507f9)))) (q (q (q (w 0x11722edc64f06a2 0x193c32a82610f42 0x177632984af0952 0x3dc2b482ed0b29) (w 0x18ec47685df058a 0xf3a176c4230c9a 0xbb432187650aaa 0x176c12d86490c82)) (q (w 0x9843d082650c5e 0x12bc32784410f36 0x12a432a85dd093a 0x1f342aa42ed8ca6) (w 0x110424e82ed079e 0x12a432786550bba 0x194c324879b095e 0x16563d283d285db))) (q (q (w 0x176e019833f0c75 0x75c0ec87b310e9 0x181617382cc8bbb 0xbb601982ed0e05) (w 0x4ca272c09109c9 0x1c5604886fb811e 0xa7a3b2c0910e15 0xc14181876500b6)) (q (w 0xa7e38a84e50122 0x1db226cc0f709b1 0xa7c25c81af0e3e 0x60214fc0910e2a) (w 0x1db4098813300ae 0x137c2b344b98e3e 0x12e609984b9053e 0x193a26fc29f09bd)))))) (q (q (q (q (q (w 0x190431f83150086 0x1fc2cf829f09be 0x7fc28f44b98972 0x4cc057876d0ace) (w 0x190403f88d90d76 0x7fe25c8645053e 0x74406785210265 0x167a26fc4b90c8a)) (q (w 0xe3c189864303fe 0xa7c320813905da 0x191426f85bf0ab6 0x34c39d41ff8972) (w 0x18ea14fc131025e 0x131c39485df03fe 0x20120ffc1d1053e 0x7fe0ff829f8116))) (q (q (w 0xc0c18282b10195 0x1a0c3aa84448197 0xf4c1ea835f0d8e 0x100c20b42ed8d6e) (w 0x47e106811e8807 0x8360e7849d0659 0x1e4a0ddc1bb045d 0x12a437544b9842e)) (q (w 0x284026806889bf 0x10dc169404d813e 0x27e0d6841a80d3 0x197a169c32f059d) (w 0x1396400869f0962 0x9ca28fc7cd0cdd 0x200c39b452183f6 0x1bec3a3455b8122)))) (q (q (q (w 0x2442ad873700b2 0x23543ee833f0066 0x16419f861e80b3 0x1662ed803304de) (w 0x187e47f84af114d 0x1a5234fc26104ca 0x113c1f946958e56 0x229c254877e889f)) (q (w 0x137e26f86ec8d6f 0x99437dc2610d39 0xf4c16487548e2b 0xb262fe83d50e56) (w 0x4d2394c1fd04e5 0xfac1cd473b811a 0x215c35d85408737 0xd6c3f647798ec2))) (q (q (w 0xe8e1d183ec8f0f 0x4421f6c26f0e35 0x17f441341118016 0x152e2fe854a8e37) (w 0x14023d9c31500b1 0x63c0c345018516 0x92e0b3824a830f 0x7a255c4ab0fe9)) (q (w 0x33c0d1401f895a 0x2e005811e8347 0xdf208fc3c306d1 0x12bc221436984de) (w 0x110e13784ec8787 0x82a276c2930a01 0x8fc003420b810a 0x155c0ec45018482))))) (q (q (q (q (w 0x102c2304557882a 0x1f7607b85e88817 0x16ba176c6d105d9 0x189a368c5b3095e) (w 0x19b20e6c1cd039e 0x17ba313c66b0952 0x19aa3f6c5f3095e 0x1c0a3f8c667095e)) (q (w 0x62c22c426d84da 0x62e43f843908ba 0xd22015c1a70055 0x29e05381a7865e) (w 0x10820c5c18b06f1 0xf521cdc4190736 0x136e265884509b6 0x1bb2203c4070a95))) (q (q (w 0xcdc16a47f59186 0x334011813285ab 0x180e301857a9007 0x1d52382c2170e09) (w 0x20261d785eb0bc6 0xfe102803f0099 0xfc2026c19d0071 0x9fc21040218042)) (q (w 0xd042a943f18506 0xbac20843418aaa 0x5ec1f942e785ce 0x12b42c1417b82fe) (w 0x8940e788b682ff 0x19941eb866285d7 0x119e233864c895b 0x210a2a9c19d07d9)))) (q (q (q (w 0x1f7c21045838552 0x20d61d483d2904f 0xde621b860d06f1 0x22c4023829b0a1d) (w 0xb9c15483230642 0x184c1eb84f105fa 0x16442ac8527058a 0xe2023c5930a66)) (q (w 0xaea154c79d105a 0x1f041e341918322 0x15641a342bb8206 0xc8e407840c8643) (w 0x11da1a3c0290fdd 0x1b82059c0b3015e 0x112c24b44378962 0x16042ba84710916))) (q (q (w 0x17cc1e484af06fa 0x45c2f943c98bd2 0x112c30583c90897 0x112e0fe87188793) (w 0x6ae10581ab0445 0x354150813d0029 0x22c3a3420b81a6 0x1682111c13109c6)) (q (w 0xcc25281fb0f66 0x1ca4333447784e6 0x77401984a508ee 0x63c0a441dd867e) (w 0x1794139876704ae 0x354085851488ef 0x137a287c1330262 0x1ef4490452784b6))))))) (q (q (q (q (q (q (w 0x79c0f782730dca 0x1ac32885270ede 0x145436b808b0c6a 0x20c42d8812f0216) (w 0x14522f2c7d30a1e 0x179409480290a5e 0x111a287c7d30a1e 0x111e35584df0fea)) (q (w 0x32c035876f0dad 0x137c36583d507a6 0x3822f2c65103ce 0x1b9437684df03da) (w 0x237c459851481c3 0xcc41a4460b8abe 0x111c30984ab01e6 0x1b2430585f10fea))) (q (q (w 0x1bb40ee836b09be 0xbd4185830f117a 0xc2e03f88bc81e7 0x7b40e981730dad) (w 0x7b4253430f8ca2 0x9e10480268693 0x22e2255c3590dd5 0x1a1c164460d840e)) (q (w 0x1c660d886b909be 0x11b4211838910d1 0xb140ce83d50ad2 0x17c407b87190d36) (w 0x6c435c84df11da 0x1f822b4c6ab0cd2 0x18d42b486df0fbe 0x1b922b4c50f09be)))) (q (q (q (w 0xf622b4c56907be 0x1ea425f81bf0a86 0x4c40788793042a 0x5c40b5806b00da) (w 0x18540e9855303aa 0x67432886c90d0a 0x15641a484cd09de 0xf4a1ecc1ed0b22)) (q (w 0x38444484bf830e 0x3dc2f8826704c6 0x103c3b38273009a 0x1ac3d6804c81c3) (w 0x1aac07081e703aa 0xd242778669033a 0xaa411740e183da 0x79c1a4c2730466))) (q (q (w 0x63625384fb031a 0x1f7c22181930f69 0x3fc28a87d90dae 0x634060812f01fa) (w 0x7b432886c90d0a 0x21f41a385148a87 0x1ac3fc871f0266 0x19a407086df0a86)) (q (w 0x241411a81528a87 0x91c0b8816b0a1a 0x13bc0ea81d7032a 0x2e41174235894e) (w 0x7a413982330a1a 0x175411a81e703d6 0x4bc03580c1019e 0x150c07880fb0f5a))))) (q (q (q (q (w 0x1a1430a84a709f6 0x1aac32881ed0d92 0x143c33485690b62 0xb242f240b98c6a) (w 0x6c29240fb8d0e 0x12c174822f03ae 0x8cc01c82a9042a 0x1d342cd86390936)) (q (w 0x1a1430a86ed0fea 0x3dc07086510d92 0x13bc35586690be2 0x1dcc25384cd09f6) (w 0x15ea00dc1ed0b1a 0x3ec487801b0156 0x1b7c34386cb03ce 0x143c05c863501c2))) (q (q (w 0x9a200dc2f50ad2 0x7bc37282c9098a 0x304099806b03ae 0x9cc11982a9045e) (w 0x1a1c36486850ece 0x19a42f880f70ca2 0x129c27d84ef0d56 0x70c00d404b83da)) (q (w 0x143c2b485b10096 0x247200dc0b90c6a 0x634060812f10aa 0x17c407b801b0ff2) (w 0x7b436486850172 0x15a435586690ca2 0x202a00dc6350a1e 0x6540b8816b043e)))) (q (q (q (w 0x7540eb88890336 0x18540f382050402 0x19440f686c90d0a 0x175406287a88097) (w 0x1a14444809902f2 0xc9a04cc6510d92 0xafc03084d104ba 0x18e408c84990662)) (q (w 0x99437687f50eb6 0x1e740cd81950132 0x12c3b382730072 0x144089806b0146) (w 0x254060812f0266 0x129c277859309ae 0x3dc0f6858d0ee6 0x9435586690be2))) (q (q (w 0x129c27d834880c3 0x8bc11c86ea812b 0x1e7415481950f52 0x194425384fb0072) (w 0x1cc34286c903da 0x1a14030818d00ea 0x3dc32881ed0d92 0x18635586690be2)) (q (w 0x201a039c0c10255 0x1b243428095040a 0x7b403982630ca2 0x9cc092824280e7) (w 0x20c402588d70ece 0x1cc07c87ad00d6 0x7b425384ef00c2 0x32a025c6ab0cd2)))))) (q (q (q (q (q (w 0x1a6c1ea83d30102 0x18d4365801b0096 0x17c200dc5690a1e 0xb4a025c38f04ce) (w 0x18e40cd819d055a 0x110c381838b0eb6 0x235c2f886d7071e 0x21c097851501e2)) (q (w 0x1ccc25d80cf00d6 0x9432881ed0d92 0x12c37640618d36 0x7b4255857d0e06) (w 0x1aac03085d5004a 0x15a428786690c6a 0x69a025c01b0d72 0xe3c23d8703061a))) (q (q (w 0x164c18485330d92 0x182c37a406183da 0x2940c6407385ea 0x18e423d806105f2) (w 0x1cc2f880f7071e 0x19443648685004a 0x12c0f685930a66 0x1aac2b4801b0d72)) (q (w 0x6e28786690c6a 0x824139818f0a21 0xdc3b08514804b 0x9444481e5039a) (w 0x1b9435d82090ece 0xbd400d83110dea 0x1a1c1ce857a804b 0x9435c83d30d96)))) (q (q (q (w 0x1f7c29c40258036 0x6c012869b0a1e 0x7bc1ef83d88097 0xc3a030c6df0cd2) (w 0x1ae40d88669033a 0x1ea412440738dbe 0x1b5c221806f00da 0x141c03981eb03d2)) (q (w 0x1a1435c81b10b1a 0x67432881ed0d92 0xf62036c6690dbe 0xf4c3d284df03ce) (w 0x1b9403683d50592 0x1b7c334868700c2 0x143c012869b0096 0x141c12640618c6a))) (q (q (w 0xf7c098858d01e2 0x1b7c0ce81ed0102 0x18d402580270dca 0x9434d850f0cd2) (w 0x9e03085b101ae 0x12ec3b0836d0a29 0x1a6c01385d50036 0x41c30c401b804a)) (q (w 0x6c34385150162 0x940458624804b 0x1b2c0d540258036 0x12e08580278036) (w 0x15aa013c0270049 0x9601280270fbe 0x2bc34380b104a5 0x1faa013c04b0a2a))))) (q (q (q (q (w 0x7b41fe8423117a 0x2364293869b0dbe 0x4443558193015e 0x76c0258515004a) (w 0x145438e80270036 0x24438e40278096 0x9c02585150036 0x43c22382b2804f)) (q (w 0xe14098825b01e2 0xc436f801b03da 0x9601380250052 0xc01780290f89) (w 0x15c28a40278036 0xbe00d88d90212 0x1e4017888703c1 0x1a6c00d88bd062a))) (q (q (w 0xbc07986aa805f 0x94013869b0dbe 0x2bc46c88bc805f 0x6c013802f0a2a) (w 0x10142a24027804a 0x7840f384550b4a 0x105441281930332 0x1b2430a8303057a)) (q (w 0x1c9c3d885590992 0x7b41be8581084a 0x6a017c01b0dda 0x9c017804b8122) (w 0x9433486eb0dbe 0xb6c38e8514804b 0x94025808f0606 0xd5c00d40258036)))) (q (q (q (w 0x5a441d822e804f 0x304328802703c6 0x6c0f684a709f6 0x6c012869b0616) (w 0x7f42ff8886804b 0x1e7c36b40278036 0x208c18281690532 0xc7434d85b10106)) (q (w 0x2222017c01b0622 0x1b9422e8767039e 0x12e013869b0622 0x117c025807f0309) (w 0x1a6c37a83110dca 0x1b92025c0270036 0xc14240845f005e 0x13a400d808303c6))) (q (q (w 0x9c0f681b10b1e 0x117a017c04b0dd6 0x16c418e86e505b2 0x6c013804b005e) (w 0x9c1ea86b8804f 0x1ae43438594805f 0x12e00d81fd004e 0x12c1e787550659)) (q (w 0x117c22e881f038e 0x6c34386cb03fa 0x1232025c0270d72 0x1d5437684df06fa) (w 0x7b434386cb0712 0x1b9436f80270d72 0x9c35c83d30096 0x1ae4145857a8097)))))))) (q (q (q (q (q (q (q (w 0x12c3658687004e 0xf540fe87a68097 0x18600d80270d72 0x17541a7823b0785) (w 0x1b94375877b07aa 0x1a1c365828b00c2 0x1b5c01386b903da 0xf0c1a7802e80c3)) (q (w 0xa8a017c6d703da 0x1b2c04e83a1106a 0x1ae40fa80610d0e 0x6c0fe804b004e) (w 0x1843ba801a80c3 0xbe025802f0dca 0x12bc012836101d5 0x22243728261044e))) (q (q (w 0x9cc30881fd03e2 0x6c119823b0baa 0x1bac01780270d72 0x9622b881e8037) (w 0x152a00dc01b0ca1 0xd02013c28b0882 0xbe2e285cd0b86 0x11cc2a685830041)) (q (w 0x12bc1fd84b30b22 0x1554172834f0b96 0x175c2e685c300b2 0x11c409f40218036) (w 0x1d442a585d90846 0x174a025c5d70b9a 0x6c1eb804b0042 0x1642aa835f0b9e)))) (q (q (q (w 0xbc2e885cd0b86 0x11c40ee84b28043 0x173400d846f0bb2 0xd7c1a785d70b86) (w 0x101a017c5cf06b6 0xbc2e984ed0872 0xbe2e685c30aaa 0x12cc23887950bb1)) (q (w 0x170c1af834f045a 0x6c2eb85d30b9a 0x84c11e404b8b9e 0x21840bd8469042e) (w 0x163c2c084e90f72 0x12a4386847106fa 0x6c1eb80270bb2 0x175c2e785cb0b72))) (q (q (w 0x174402585c10066 0x17342e18555005e 0x24a40254027869e 0x1dba017c5cd0b86) (w 0x79c0fe85bd00e2 0x1d7423040618b7e 0xc941fc859700c2 0x15d42c082330916)) (q (w 0xd3c19f837d0b12 0x9c02585cf0042 0x175c01785d90952 0x9e238801a8043) (w 0x175c01785d90042 0x85c00d402187aa 0xdc41b3402f8b7e 0x11c410b81170fc6))))) (q (q (q (q (w 0x11ac39e82488097 0x67416283dc80c3 0x237c45985ba80db 0x12c42eb40718abe) (w 0x16ec043833a80e7 0x165c15d87f7078e 0x16ea03ac5c900e2 0x166435d855f0fee)) (q (w 0x48a03ac5c900ea 0x175c2e885bd0962 0x85c3ef856b0302 0x4cc2df85c90036) (w 0x42c2e0805701e2 0x157c2dd80770262 0x3dc017879c80f3 0x16dc03c87d30b82))) (q (q (w 0x1d42e385c900e6 0x1b0c33f83b2805f 0x12a448b84370d6a 0x1b82039c1d11002) (w 0x1cc12d86e30952 0x1d60e884e480e7 0x96c039819d1119 0x1a34254868a80f3)) (q (w 0x5940af86b68103 0x81c0c38272811f 0x111412b82550d6e 0x1e431383d300f2) (w 0x18ca039c073033a 0x1ce039807504b6 0x1d632784af0ca5 0x105203cc4370d69)))) (q (q (q (w 0xfa04ac3f50a92 0x19aa04cc3d30756 0x76204ec65f0962 0x140c3ac873f0376) (w 0x18ca052c4a30a0a 0x59c02140ab897e 0x2e63b387090c66 0x2ae05c80ab04e5)) (q (w 0x81c191871b07a5 0x342055c0ab0c66 0xf4c2fe80ab0a3e 0x81c10186fa8173) (w 0xfd42ae855681a3 0x117c22e83f90846 0x76427584e901a2 0x1cc25187a302e6))) (q (q (w 0x1a64055879b00f2 0xa6404a40d18172 0x1ac1818305057a 0x108c3d1817301a2) (w 0x1cc22f845d07f2 0x2e434c879b00f2 0x2ac05c8715040e 0x2e6103845c812b)) (q (w 0x156420983d70f45 0x27410b82490a0a 0x108c00d879b04b6 0x2ac03c80730172) (w 0x4c203cc0ab0e2a 0x3dc036409d8226 0x178c12d865900db 0x254055867f0ce2)))))) (q (q (q (q (q (w 0xe7c03689128173 0x207447e83d30712 0x99c132826106de 0x1e404a80ab04b6) (w 0x2e4205875480db 0x1e41c4839f041a 0x99c036820702be 0xf4c03c406d8156)) (q (w 0xbb4316406d80da 0x1e6407b869480f3 0x57c0b1861e812b 0x5cc35f40ab82ca) (w 0x140c39f82310173 0x4cc07880c1049e 0x1cc251806b0262 0x6c12d87f1042e))) (q (q (w 0x762068c06d00ea 0x128c28287590172 0x344036807500e6 0x2e404a824e8173) (w 0x1fc410b80730fda 0x1b403a801b04b6 0x1ce036879911da 0x111204ec71f0139)) (q (w 0x15ea036c06d00e6 0x111404083d309da 0x12bc2e9407382ca 0x1ce13080728173) (w 0x20425780690d05 0x226a034c40f0d16 0x1b40e888bf04b6 0x344101835081a3)))) (q (q (q (w 0x386039806d0d3e 0x38422288590d6d 0xe0c039c06d00e6 0x3860368069088a) (w 0x113a05cc0b90bad 0x1b3426084e107b6 0x13a4117823b0dce 0x1b420784a30e7e)) (q (w 0x83c0a2817302f2 0x3ce0ca8075042e 0x1ea40eb806f0da1 0x1a2436681e7040a) (w 0x128c119823b04e6 0x6540cd807502f2 0x114400e81d680df 0x13841ed83f307ee))) (q (q (w 0x1a2436687a90982 0x1b420784a30dce 0x85c107814502e6 0x760ca819b00ea) (w 0xfdc244801901b9 0x1ea427083db07e6 0x12bc36286810982 0x13e42a684d5003a)) (q (w 0x13ac037822f09ee 0x1b420784a301e6 0x83c0a2817302f2 0x6540cd8075042e) (w 0x2641d383d28033 0x384039815b00d2 0x5441f6401d80da 0x141405287590466))))) (q (q (q (q (w 0x1b4409b8019049a 0x1afc0b9878f003a 0x96c3f8809500ea 0x38403982670fda) (w 0x8cc3ac819e8033 0x85c25a84cf0a0a 0x304099806b0036 0x96c3f880950032)) (q (w 0x1d435f81730946 0x2e407082670fda 0x1b403980e11222 0x2ac3a984448033) (w 0x7603680690032 0x1be3bd8163011d 0x342039c2070ff9 0x127c438806f04c2))) (q (q (w 0x1b40348731081a 0x6600c801d00e6 0x1b40e8825b0fc1 0x7600c86330f32) (w 0x1b431989111215 0x6600e80190f32 0x2640f1809100f1 0x99c132869f0306)) (q (w 0xf1424e871104e6 0x128c00c8035074e 0x7e43cc401d91d6 0xd4139801d0d3a) (w 0x98413284a30032 0xd443cc401d84b6 0x1a7a00ec01d07a6 0x74034c1fd03ee)))) (q (q (q (w 0x762518019006a 0x128c00c80690069 0x1a7a036c27300d3 0x128c00c80350e0e) (w 0x1b2037c26104ca 0x1bc00e825b06f6 0x128c00c803500d2 0x18cc0408042803b)) (q (w 0xd400e844503fa 0x117a00cc4a30032 0x434271401d88ee 0xa4c14a83ba80d3) (w 0x16ea036c4db07a6 0x7f400e406f827a 0x1d600c83cc803b 0x115203cc0190935))) (q (q (w 0x6424b40818032 0x25600c8498811f 0x143204cc0190e05 0x641be40a58032) (w 0x2e600c85888157 0x163a068c019094d 0x642c640dd8032 0x3ce00c859281c3)) (q (w 0x184a07cc0190b21 0x6423240fb8032 0x46600c85848223 0x18da092c0190c71) (w 0x643ce412b8032 0x51600c86f2827f 0xf820a8c01903a5 0x643b741678032))))))) (q (q (q (q (q (q (w 0x60600c838a82f7 0x1f5a01cc0190071 0x6446241858032 0x63600c87e2830f) (w 0xda20c7c01906a9 0x64221419f8032 0x6ae00c861a834f 0xbc20d8c0190eb5)) (q (w 0x6425c41bb8032 0x73600c84028387 0x48a0e9c01904d9 0x642b041238032) (w 0x13600c804c83b7 0x11a0f4c0190861 0x6424240478032 0x6600c804a83db))) (q (q (w 0x18c2025c30d058d 0x1f7c44f81fd11c6 0x7be14f81ad04b6 0x21404887d31145) (w 0x7414f813111b2 0xe4415b80f283eb 0x96c3a1420d83ba 0x1e2429a80f1041a)) (q (w 0x21ac19e81ef0a82 0x7d4083829f0216 0x2140d7870a83df 0x85c05240858006) (w 0x3e41eb88da835f 0x133410988f483eb 0xfec44a420f81a2 0x198c484863a8427)))) (q (q (q (w 0x157c47b42158cca 0x8d610b8122845b 0x1db43fb83d50769 0xb402884c7054a) (w 0x167a11cc34d0266 0xed418984c70abe 0x4e404c423d8c8a 0x16fc11e81030bbe)) (q (w 0x176c1af83630c8a 0x194a11ec34f0712 0x1dc4121c655022e 0x91e1c4863f0c92) (w 0x13c42cf88650c99 0xc44299813b0c9e 0x19141db80f30132 0xd3c1c4864101e2))) (q (q (w 0x93e2ef82470c86 0x90a129c1170ca9 0x9761c485db0756 0x5c07985330095) (w 0x974322824f098e 0x191c14b82470c86 0x190407885db0bf6 0xcdc324863f0712)) (q (w 0x8e411e80b50472 0x9ca025c0b50c82 0x16fc2cf820901ca 0xc4409c813b0c9e) (w 0x3961a785db0132 0x12c07287010c89 0x192431f85df0c82 0x4a4065404b8712))))) (q (q (q (q (w 0x210c23184b28197 0x1d44321864f0362 0xa6415882970ee2 0xd3c1c4863f0c92) (w 0x3742748653066e 0xaf418040e58c96 0x1db4084864306ee 0xe241dc8305011a)) (q (w 0x39432480cb01e2 0x45c32a80f10096 0x3cc29983890ca6 0x1cd42df404b8bb6) (w 0x1c0432280990272 0x194c02581170caa 0xd3c1c4863f0c92 0x7a025c5df0bb6))) (q (q (w 0x96c12940cb8272 0x23a072c3890ca6 0x3941e9408f8846 0xe6408b40e58bb6) (w 0x194c2ed85df0363 0x8e412d86548473 0xf4a072c0e50c8a 0xa2c14842398096)) (q (w 0x18141ff8550847b 0x10440d0819908ea 0x192c23381f50152 0x3743dc84e90bf6) (w 0xa1429680f90ab2 0x18f4323877d05a2 0x68615380a9881e 0x193419c88190929)))) (q (q (q (w 0x18fc32482b10342 0xce424a41a18c86 0x91e31f86490bf2 0x91c32684670821) (w 0xa5c194878d057a 0x21a4211823d0342 0xe3c1cb83950c86 0x2642ac86550712)) (q (w 0x192432980f90196 0x18ec2ed834f0c7e 0x191409c80d701ca 0x193a065c5df0472) (w 0x1ccc42d853b064a 0x1d409d859f04ca 0x193418c80a881af 0x193c4348423087a))) (q (q (w 0xe3c1ca86430746 0x6c432a804b01ae 0xb9432981190a6e 0x191406585bf06ba) (w 0x1924072863b0472 0x176c2ef834f0c7e 0x1d8435d876c8097 0x16fc2cf88570153)) (q (w 0x90a065c1390276 0x176c1e98389075e 0x4e4322404b8096 0x19241d887550bbe) (w 0x237c3b640d78c7e 0x177a072c55f1166 0x8e609c81a184ce 0x99401f82610c5d)))))) (q (q (q (q (q (w 0xebc2ef81370b3e 0xa2c14682390c8a 0xfe31f85bf01ae 0x216c13982610f7d) (w 0x10432240d784ca 0x192406b859f0276 0xfe0d0803f0c7e 0x4b404d80631099)) (q (w 0x4b609c870e8083 0x35c2df803f0bbe 0x4ec38740d784ce 0x35c2cf82670bbe) (w 0x211c092403f807e 0x139c31d84230c9a 0x210430e81b300f2 0xc9441781fb0c9e))) (q (q (w 0x167c1cc885b04e6 0x191409c85bf0276 0xfc32a80ab0b02 0xaf426c40d78bb6) (w 0x95c0e7863b05e6 0x3cc29980d700ce 0x191409d859f0bb6 0x167c42b80a90c86)) (q (w 0x191409c85bf0276 0x1472033c5df07a6 0x73c071845d0906 0x38e139885b03ca) (w 0x177c071820101ad 0xf4c42b80a90c86 0x2a409685be8153 0xad41e840a98bbe)))) (q (q (q (w 0x4dc09d85bf0c8a 0x18fc32480a90b3e 0xeda033c0670bbe 0x19c01f86450196) (w 0x12c00d40678bbe 0x19e033804b87aa 0x39a050c7bf0141 0x46c02040a9909a)) (q (w 0x19c04d80630152 0x1dc03e876c8083 0x10403b80a880c7 0x1dc05e806280ef) (w 0x282020c0670082 0x19c42d8065047e 0x131c3c040418082 0x10401b806700c6))) (q (q (w 0x19c263813080cb 0xde0328041006e 0x1ff409381890151 0x216a020c0671052) (w 0x106033804104c6 0x12ec26387770ed9 0x123c03388d700cb 0x19c020880d0c8a)) (q (w 0xdc2cf86490c7e 0x2134097811d0083 0x81c269407780ce 0x4bc06f82731052) (w 0x167c033807701fe 0x1943208041006e 0xde0338041017a 0xea415c87bf0241))))) (q (q (q (q (w 0x19c31f864907a6 0x10bc2c080788083 0x183432780ab0172 0xea41d68337054e) (w 0x192431e85fb0712 0xfc32a85db0c7e 0x194c0bc834f00ce 0x9cc414823307a6)) (q (w 0x10bc040406580ce 0xfec055831b0aca 0x20a40bc864b0966 0x176c31e85fb0ca6) (w 0xfc32a8067069e 0x1943d0864f03ce 0xfe1ea80410b3e 0x191409e80e50b3d))) (q (q (w 0x19c01b85bf007e 0xdc12f8066806f 0xfe2a680f8806f 0x1a82020c06b02f5) (w 0x90400640658fba 0x8d4361400d847e 0x82c3a24067806a 0x13fa03bc8050266)) (q (w 0x4dc2e3408181a6 0x4fa04dc5a70bce 0x286097821701e2 0x1d12054c261116d) (w 0x2e62af86bb0fee 0x37205ec7df0f69 0x85c03040cb8f72 0x35e252803480c3)))) (q (q (q (w 0x37e084810d0e8d 0x57c0b2833f10c5 0xe7c3b540e382c6 0x1b3c08b801a81cb) (w 0x5940b1815f0efe 0x46e07183d30712 0x3dc090c25b0cc1 0x2024070853109e2)) (q (w 0x1a8c3b58389051e 0x1b0c08d80e501c6 0x210c14c82e2824b 0x57c0b288cb07ae) (w 0x13a4367829302c6 0x1a4c2fe86c701ba 0x39407186c3024a 0x11b409041258236))) (q (q (w 0xe6c20d82bd0326 0x57c1f38165024a 0xe241f5828f1012 0x46c07286a30ed6) (w 0x1cdc01a40e58036 0xc443618693028a 0x17f40c986c70836 0x63426680f10492)) (q (w 0x39435883e701a2 0x6c324821707d6 0x19a08dc25b0cc2 0x224c33080f105be) (w 0x181c39a84bb0576 0x17341f5829307ce 0x192406e85790726 0x22ec07286b10d9e))))))))) (q (q (q (q (q (q (q (q (w 0x58c0b2811b0036 0x1443af406782be 0x22cc399873500ce 0x19dc14a8293051e) (w 0x3742bc83930b9a 0x39435886cf0c92 0x58c0b2811b1176 0x6c42f5406782be)) (q (w 0x1ac4367801b00ce 0x57c08d877f01ca 0x19e071816502c6 0x5ea030c23300c1) (w 0xc7436a40e385f6 0x4aa072c5ab10f2 0x1db4285854102e6 0x48603386028237))) (q (q (w 0x42092c067052d 0x19c003401180ce 0x49e033878c800f 0x239a096c0670291) (w 0x19c0d2413b80ce 0x526033824a827f 0x14020afc0670af5 0x19c16a416380ce)) (q (w 0x626033818a82cb 0x320c5c0670765 0x19c415400d80ce 0x67443c815080cf) (w 0x1ad40f381fd006a 0x5120cec65f0066 0x3c40264145842e 0x1ad40a2801a834b)))) (q (q (q (w 0xd63228033006a 0xd41bd82eb08b9 0x674139819d0cbe 0x7843f481b6806b) (w 0x9cc0fb80a8828b 0x79c0f640a984ca 0xbf20cec23304e6 0x734294819311de)) (q (w 0x9ec13b827501e6 0x9e413d856e836f 0x12da065c01b0196 0x195c0d6809f004a) (w 0xfda012c7df0196 0x188404fc173007e 0x19e413d8275004a 0xcc19f8656804b))) (q (q (w 0xcc0db4025804a 0x19f40fe801d0cae 0x13a419040cb804a 0x16413a80dd01f2) (w 0x19e4012867d04f6 0x27a012c0cb04ee 0x19e4012862104de 0x1a22012c27b04ea)) (q (w 0x9ec13a86791086 0x94340803f807e 0x1a04019803e80b3 0x162012c657004a) (w 0x9631e8025067e 0xce0928329024d 0x249a01fc0d50e75 0x26202cc8b30abe))))) (q (q (q (q (w 0x56c015409f86b2 0x1d9c45a82728057 0xde411440cb83fa 0x3ce0ee80f2824b) (w 0x622093c1dd01a1 0x7740554125824a 0x2960ee80a48157 0x4c2070c1dd01c1)) (q (w 0x63400d415b8126 0x2660ee80988313 0x248c33380f10311 0x6b63278781000a) (w 0x85c459859b0bdd 0x1aa432780d1099a 0x34600d81dd0fee 0x34606887d30ccd))) (q (q (w 0x7520dbc1dd03ad 0x7740ec41d583ba 0x7660ee822e83af 0x8c20f0c1dd0455) (w 0x943fd41e583ba 0x7de0ee870c83db 0x372114c1dd0af9 0x77407c40dd83ba)) (q (w 0x3ee0ee80fa81f3 0x144a000c0250001 0x94161422b804a 0x8c60128790845f) (w 0x172095c1dd0255 0x94219405d804a 0x45e0ee8116846b 0x54211cc1dd0f75)))) (q (q (q (w 0x7741df415183ba 0x90e01288f8847b 0x1a3a0c0c1dd0301 0x94482424783ba) (w 0x47e0ee811e8497 0x63a127c1dd0785 0x77400f418f83ba 0x6ae0ee81aa803f)) (q (w 0x1772129c02506a5 0x7740e6425d83ba 0x74e0ee81d2839b 0x7a20edc1dd03b5) (w 0x9402341e983ba 0x7740bf402583ba 0x5fe0ee83c8808f 0x46a00cc1dd0031))) (q (q (w 0x7740d8411b83ba 0x6be0ee81ae8363 0x153a0fac1dd03e9 0x774107426d83ba) (w 0x27e0ee809e841f 0x48a0eec3471041 0x13bc09341238436 0xdb446e843a8437)) (q (w 0x9be1c0836d029e 0x9d644a854d01f1 0x1e205dc0bb03bd 0x1bc00a4277837e) (w 0x205416b826e80df 0x9e63e8886a84df 0x6e20e1c0f10385 0x116c34141b98c2e)))))) (q (q (q (q (q (w 0x71c0a883f9089a 0x6d439181f504ea 0x5cc0a581930a82 0x54606b850b0eda) (w 0x2ac2c0838d00f1 0xa241c28372838f 0x9fc140862b050e 0x9d40e3874484eb)) (q (w 0x69c035862b0e82 0x35c140872d0e86 0x9fc0a784190846 0x71c12d81a8838f) (w 0x54413f8287029e 0x6e428581930eda 0x6c0a7814b04fe 0xe20d4c1ef02a3))) (q (q (w 0x1d1c0c986f701e2 0x52c13f82810c56 0x64c10b82488073 0x1d1c09384cd0036) (w 0x76a0d4c1a90eda 0x6e62d9887706b2 0xd640e3c47103b5 0x157c46f80590e86)) (q (w 0xdc45982670372 0x28202cc01b027a 0x17840e580a18182 0x49c2fa84fb04b6) (w 0x22a42f9823b03ee 0xdc09c801b00b2 0x11ac06c81e480b3 0x148406b40d9842e)))) (q (q (q (w 0x4cc43e820a8273 0x6e627d81e4827b 0x82e27d817301b1 0xbe1e2802f0b31) (w 0xcec48d808d00dd 0x22cc0388597027a 0x1722017c059005e 0x22cc11640598042)) (q (w 0x2043ec874480df 0x1fca038c8b31236 0x36400d413d806a 0x35c43c812709f6) (w 0x197c3a280770116 0x16401b810101fe 0x1de017806f1166 0x1bc2d488270279))) (q (q (w 0x204098805500a6 0x1c43488077025e 0x1d1202ac259005e 0x9143e988a10fb6) (w 0x1940c4406f8abe 0x2e401780370cbe 0x17a409b85a900de 0x156017805900aa)) (q (w 0x11a411783e50981 0x50c10b81950336 0x19ac0e3866c80cb 0x66c0a3806480df) (w 0x5c40b5806f032a 0x13bc3dc81d5036e 0x37410f801b069e 0x80400883d5024e))))) (q (q (q (q (w 0x62c15181e7040a 0x44c03580130146 0x82c0934065813a 0x1fdc06f801b0a16) (w 0x6243a4406f806e 0xdc078806f00ca 0x157c02a802f00b2 0x29411d853e80cb)) (q (w 0x1d1c037c01b042e 0x19409780c101a6 0x157c0178059006e 0x4bc37b849080cb) (w 0x109a03bc10f0f9e 0x157c3e981d102a2 0xe4408b853e8147 0x1d0412d87430036))) (q (q (w 0x1f4c0e8815100ee 0x1942af80a30a6a 0x62c027851880cb 0x3c46f86bb0fb6) (w 0x1782027c05500ca 0xa72032c5a1026e 0xc8a051c25d02e6 0x10c1af8165040e)) (q (w 0x17ba021c3d507a6 0x1d2a05cc5af026e 0x62c06cc2a3121e 0x13c02a81d10892) (w 0x4f402180b8827b 0x13c02a802f00b2 0x168c09b85e2827b 0xbc02c813d028f)))) (q (q (q (w 0x8ec0d7413d809e 0x1f2400d868b0182 0x7dc34641518cb2 0x1e1c11d801b04ce) (w 0xdc1438151069e 0x54602a802f00b2 0x4f602a813d0242 0x5962da81370be9)) (q (w 0x5ae08b839102fd 0x59405c809b0036 0x13c09e825904b6 0x1da0b8c02f00b2) (w 0x14bc08786290352 0x1de3e9810f0262 0xe2412c811702c9 0x3c0c583d30036))) (q (q (w 0x56e314815a832b 0xb41a6834f03ed 0x4a60e880930252 0x35400a81370a69) (w 0x2d40b281290266 0x1f4c0e8815b0202 0x10a00ac0370476 0x6a05ac2f50a3e)) (q (w 0x51c0c583d3002a 0x65405a815b0202 0x744017805902e2 0x15409e8077009e) (w 0x17cc09b85b2802b 0x13c017805900ef 0x1a2c02a8121002a 0x5440a34015802a))))))) (q (q (q (q (q (q (w 0x6a40fd88f2809f 0x13c00780130012 0x35c0f7802f00b2 0xf5402a404f802a) (w 0x26c382817e816b 0x59403380b90036 0x1940c583d30196 0xdc090807703de)) (q (w 0x13c05a802f00b2 0xbe02a801501ae 0x4840c5888f0fc9 0xbc29081fb00fe) (w 0x5406b81ef009e 0x7ec151401580aa 0x6e4093402f8242 0x5fc2f7404f90f2))) (q (q (w 0x6343a340558bea 0x9042ce406584b6 0x19e05680110ffa 0x1ccc02884bb00c9) (w 0xea032c73501e2 0x24c0b1800704ce 0x144067806700ca 0xdc13287350e66)) (q (w 0xee00d801504c2 0x44c463872b0f85 0x994449806704ce 0x144067803b03de) (w 0x5413087350e66 0x19c0c487468077 0xec2af825b04ca 0x144067803704c2)))) (q (q (q (w 0x5439a80f10e66 0x1963ea82468077 0x25a03bc11d0ad9 0x3ac07383631006) (w 0x33c3998767044e 0x25e00a823f02ba 0x7bc30880770e99 0x142c0bd80d70272)) (q (w 0x9cc0f381c900ce 0x1ccc028806b019e 0xf443a2409b8e6a 0x7dc1c483cb069e) (w 0x1d0c29f8233022e 0x24340828664816b 0x6342c0866b0cda 0x106c06b81ad033e))) (q (q (w 0x73c0e281df08ba 0x1fdc46b801104e2 0x1f7c0bb80b50fa6 0x1cd4078873300a2) (w 0x6c04b809b0482 0x4600a80370076 0x73c22e818d030d 0x2ac2ba823304e2)) (q (w 0x19aa04dc0f108e2 0x1d34078809b031a 0x2d61b080e88137 0x1f642af803b04d5) (w 0x1ccc0088023016a 0x5439a80cf012e 0x9cc1318162816b 0x15fc3da81bb03ce))))) (q (q (q (q (w 0x1cd4028806b0c0e 0x22c06b80cf0fb2 0x58a028c7df0e66 0x14442a87af04ae) (w 0x8c00280cf0e6a 0x26c0b140058e66 0x1cd408781030e9a 0x14410d800480a3)) (q (w 0x6c04b8011016a 0x1601b80150076 0x6ea008c7ab031d 0x34428b401583ce) (w 0x1d1c037876c8077 0x157c45982a10182 0x6243b6405191be 0x3c42af88b311be))) (q (q (w 0x237c3a38051025e 0x14612c855f1166 0x1be09780c90aed 0x1bc07f80fd0a81) (w 0x20bc1b7406f90ae 0x361308265001a 0x215c3c183430a81 0x9dc11a80788117)) (q (w 0x3416786e30622 0x3dc1c786c1008a 0x1de4353808b0cca 0x2b401e81a2801b) (w 0x15040648483025e 0x60418f832f001a 0x14cc28384d908f6 0x2ac07980e10b02)))) (q (q (q (w 0x3dc1a78857055a 0x1de4353808b0cca 0xe3c04c806f0bda 0x1de4353806f0bda) (w 0x9941b7400d800a 0x150201ec07304c2 0xf4480876106da 0xc7434b86dd0976)) (q (w 0x16b400280990626 0x1c241b74045801a 0x1162037c0730ece 0x3bc21180cd0322) (w 0x89c1cc807901d6 0xdbc11f825f0bda 0x1cc006806f0406 0x2ac2c0803d0dc6))) (q (q (w 0x16b4022834f0a56 0xd64370400d801a 0x1e1201ec00d0ba2 0x1b72022c1fd03f6) (w 0x1b4c022824f0022 0x342e886e10476 0xe4a008c03d0c9a 0x1b8c0558575004e)) (q (w 0x1744370864d04ce 0x932013c5ed001a 0x96c33280f50336 0x90c37185070002) (w 0x26400f80e1055e 0x14360860f031e 0xd6411d801101ae 0x30c06280270dc2)))))) (q (q (q (q (q (w 0x600685d10c9a 0x15c423f82210149 0x8ec0c782af0456 0x1744370800106b2) (w 0xe54360864d001a 0x76c0138399072e 0x342e886e106b2 0x1b841ac80990c9a)) (q (w 0x46002800d0ba2 0x342e8809f0dc1 0x45425a401f800a 0x13cc26a850701b6) (w 0x199201ec1cb09f2 0xe64371803d04b6 0x9c0008011003e 0x1744370823b06b2))) (q (q (w 0x6002864d001a 0x75a006c1f10055 0x1b32008c1430282 0x7a4350401f82ce) (w 0xae21f8032804f 0x19b432e84710df9 0xce05585810cd6 0xf60cc842b0825)) (q (w 0x1160cc81c10825 0x10d2037c839031d 0x139c336407985ce 0x25e00086b48117) (w 0x142204dc1731101 0x51204fc6d50622 0x162a056c08303f6 0x60c0a440b581e2)))) (q (q (q (w 0x78c0f981390ece 0x2e60e8808303f6 0x2212061c3470a15 0x97c1928205117e) (w 0x5cc0ec823304e6 0x98c0d982670186 0x2e406b807b0226 0x30420f812709f6)) (q (w 0x1ee2c58483015e 0x13406f80310859 0xdb405680d7012e 0x1ec05a858b0906) (w 0xdec112813e8063 0x35c09c8083015a 0x984457808a8107 0x804333881d04be))) (q (q (w 0x22e1398209040a 0x8cc0ec81730cc5 0x49c27d865d0116 0x20c04b80ab0b02) (w 0x20c02684830182 0x1ec04b80b50062 0xf041a587208063 0x4ba03dc2f501ae)) (q (w 0x53a041c1090166 0x74429c8083102a 0xdb41b582d700f6 0x156c13c881080f7) (w 0x37a045c7370122 0x1fdc3a340ad902e 0xdb40568131011a 0x2b610b88f4811b))))) (q (q (q (q (w 0x25c09384cd011a 0xdb403d808b01ae 0x99c089408d8036 0x11f433640af810a) (w 0x15c3b240b38cba 0x2bc02bc08b0006 0x3c40c6865f0166 0x3cc29987370ab6)) (q (w 0x1f7c3f08896815f 0x99c44e40b38b42 0x209c15e87cb09b2 0x1f7c3f082650366) (w 0x2bc05980f30a66 0x1bc402081328167 0x1acc02787e10182 0x197c10b80d70fbe))) (q (q (w 0x8f2020c0af0166 0x1cc03b404f88e2 0x3042e3812f0fb2 0x7942f383930466) (w 0x1f2c0d8847108d6 0x85c35686af0faa 0x85c05081e480e7 0x1cc02788cc80ef)) (q (w 0x5cc36d80ab0aea 0xcc09384fb00ee 0x23402080af01ae 0x1c42f440738062) (w 0x197c35086bd0222 0x3cc299804100e6 0x2ac2c08127099a 0x199a018c08d0062)))) (q (q (q (w 0x198c335821305de 0x198c3a783ef0532 0x37427484ad042a 0x49c26680d7015a) (w 0x23401880af012e 0x15c39b40318036 0x1ac05181ba8083 0x1ac0d2813080af)) (q (w 0x1c609384ef04da 0x1ce2ad808510d5 0x9cc3b381f90259 0x4ca046c7e103fa) (w 0x24403981fd0ace 0x4242c584928123 0x284409876c8143 0x119c00d40a186da))) (q (q (w 0x25c05082bd039a 0xdb404580d70ffe 0xaf401540a180f6 0x6c23383a3082e) (w 0xdb404580d70ffe 0xae03d80e10c12 0x148c16680490099 0xf420b84dd0852)) (q (w 0x191c233820f03ea 0x192c07086090bf6 0x5b401586550ca2 0x1ffc1b582f50c96) (w 0xdb404580d700e2 0x25c050807b0c76 0x162a015c03100f6 0xf6249848303ba)))))))) (q (q (q (q (q (q (w 0x54c118824b0245 0x195402786528093 0x6c32187df0fc2 0xf601e86450122) (w 0x1240228487037d 0x133430482cb041e 0x7340b6817509de 0x7d4038812701c2)) (q (w 0x192c2fd864708ce 0x10406b87ff0036 0x18ec321803d012e 0x219a015c0310056) (w 0x1fdc063807f0abe 0xc601587df05ba 0x1dc018809f01ad 0xac09384fb0942))) (q (q (w 0x4bc44887c28063 0x2a411980a50182 0x13ec03b887901ae 0xc432f8217024e) (w 0x1fdc14f8088807b 0x1d1c0b98076808b 0x26c03b40498a16 0x35c48180ba809b)) (q (w 0x1f7c03b816910f2 0x85c09384cd09f6 0xc601e80310cbe 0x6a201ec2650119) (w 0x1d9c19a82690576 0xb7400681fd04e6 0xdfc016834c801b 0x74c0978133069e)))) (q (q (q (w 0x12415d80d50abe 0x1fdc00680d70c2e 0x1f7c01e812709f6 0xb40868344805b) (w 0x1fdc006402d8fbe 0x13ec03b887901ae 0xf4016865f024e 0x363ef802b0062)) (q (w 0x188a016c56b0689 0x15fc05e403180fe 0x19743ea8076807b 0x31a024c12709f6) (w 0x1dc018c1690062 0xac47d812709f6 0x49c27d804c80f7 0x1ec06b404d91f6))) (q (q (w 0x70a026c02b009a 0x2043da812f0326 0x1dc43c80d7010a 0x1ee09384fb0fbe) (w 0x1fe042829f0e89 0xac026807b0cbd 0x184019404d801a 0x1f7c09281fd04e6)) (q (w 0xce09384cd09f6 0x1f7c019802d0079 0x22cc03f80d6805b 0x44403b85e910f2) (w 0x160429984fb099a 0x1af408c80f3024e 0x494016865f0d42 0xac006804d0fbe))))) (q (q (q (q (w 0x1dc01880d6801b 0x133427d8097015a 0x3401584a1024e 0x88c14f80de805b) (w 0x8243db40318fee 0xc4c17b85a10822 0x35c10a874f07f2 0x182406e84e90062)) (q (w 0xc6256866301c2 0xfe417d801508c1 0x13d406b82150e9e 0x246420881930846) (w 0x25c018865d058a 0x374274812709de 0x196c01a80e10c12 0x112a00ac4ad0cc6))) (q (q (w 0x2b403b80d702d2 0x133427d8097002a 0x340158015824e 0x214022400d805a) (w 0x36006801a805b 0x1cca018c17300e1 0x1472019c735120e 0x18ba01ac00d0056)) (q (w 0xc4c41f859f0a8e 0x1f7c0ff857f1106 0xac01a86410c8a 0x99c3b14045801a) (w 0x167c10486bb00c6 0xe1c1d182650626 0x682026c6410c8a 0x13432182c509b2)))) (q (q (q (w 0x18ec28e80f30a66 0x11404b86410c8a 0x167a026c02b001a 0x7dc1198313064a) (w 0x177c081812f0bee 0x1e2a030c6530362 0xb1411487250bee 0x3cc29980610c86)) (q (w 0x19140268655006a 0x3402280970c82 0x1e5a006c01b0056 0x3434186730f9a) (w 0xd63e6800c8057 0x2400781a907e1 0x5400680458026 0x5600d80350056))) (q (q (w 0x1d41c4826f0ac5 0x19a015c0f30a7a 0x23b40198735019e 0xce132872b04c2) (w 0x62a01ac839049d 0x16411d80350d06 0x62a019c3c50066 0x19ec0c5404d8d16)) (q (w 0xce00a804d0066 0x13ec05688d100ed 0x852026c127099a 0x199c331866b07f6) (w 0x13606e84e9009a 0x19ac23888390dfd 0x186333866d0cc6 0x146c18f884902bd)))))) (q (q (q (q (q (w 0x35c0b988cd0db6 0x18410b8077005a 0x2ac2ba812709f6 0x1082016c0dd0f72) (w 0x3c009827f0072 0x6c3ef802d0012 0x19aa016c0150066 0x1dc333866d02d6)) (q (w 0x21b436d403982e6 0x160401c86d900c7 0x12409380ab09f6 0x484039805501ae) (w 0xb400a801b102e 0xdd401740398066 0xfec11d806e805f 0x1bbc08886ac80cf))) (q (q (w 0x18c352406f8cd6 0x48402a806f00ce 0xa7c01d872f00b2 0x3cc29983c5010a) (w 0x2ac2c08127099a 0x76411d866a8077 0x6436d406380ee 0x18c0b988cd0cc6)) (q (w 0x214406080cf00b2 0xec06b803d0092 0x6c09384fb078a 0xcc01680150072) (w 0x6a4429841c8033 0x3c009827f050e 0xcc00c82830012 0x22c02680d68033)))) (q (q (q (w 0x272016c36d0036 0x1b402b81310e2e 0x35c09384ef0276 0x1b406c40398082) (w 0xb402080390242 0xbc14f8738805b 0x85c06b805f00d2 0x6c3fb8061009a)) (q (w 0x3743dc80ab0aea 0x67401a402d805a 0x20e408f402f884a 0x48402a806f0476) (w 0x3cc29983c500b2 0x2ac2c08127099a 0xb600d872f005a 0x19ec346802f0cfd))) (q (q (w 0x160401686830d16 0x5400c80ab0aca 0x10c00a40198066 0x108433f402d8032) (w 0x6a427a80d70062 0x4c13f86590cf6 0xb41418009001e 0x74404940138032)) (q (w 0xb60e881b48033 0x12f2017c1d1016d 0x7bc06b403183a2 0x7600e80d68067) (w 0x3200ac0050029 0x3600a863f006e 0x32009c0050025 0x1022006c0130096))))) (q (w 0x9140064013874a 0xde12d800c802b 0x3201cc2590019 0x43c006403b84aa) (w 0x106085800c807b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704342625),(2,33),(3,98967590600839),(5,15772115083),(6,186),(8,166029410197518),(9,2434166482744992814041768730624034),(10,59),(12,7600707155339020124207),(13,114),(14,16174768174),(15,25233760344),(16,15100739608),(18,2332742054721878788405404268511246),(19,70730425570698803507068954),(21,623992812456807693926334660640),(22,1053936882281431087),(23,1053958323831988271),(24,8633918497493259206703),(25,1531950),(26,1013376444195987512),(27,253),(28,157),(29,181),(30,1794203),(31,13892796551),(32,1269899),(33,16175079618),(34,1925315),(35,563013732344275036),(39,563016481593106523),(40,1286289),(42,1135039057962623004),(46,47189622319117936396342877935039029254),(50,91282754799957861403934767),(60,60150082105389812032584132286841421858),(65,129207314800787),(71,208923115102324),(74,208915598835804),(75,15705309290),(76,53332488683552),(83,34458075608697675058839579),(85,413),(88,873796744135131270),(99,131956429406352),(104,16107331696),(110,420),(112,416),(113,3800385102591084068911),(114,1080987065535291431),(116,68010047157495888950247560),(121,428),(124,424),(125,481935743771099215),(139,68727597850716),(141,70727547518295753483665455),(147,432),(149,517972787932479526),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(170,873791246241448070),(171,873793445264703622),(172,873797843311214726),(177,101716369547399),(183,13208413748962376736809),(189,463901001410535438),(194,106393072869272050417238048),(211,463901001343385614),(213,8265123213309704355872),(219,1360113478899384334),(240,1396146674501828646),(246,264949393471234821048244518918),(262,4612167953620597448730),(270,12081062034),(284,563003285909995552),(297,15052993577442018426905),(334,1080943082251624495),(352,102815746965650),(368,107212048482320),(375,1085496167688167622),(382,1504245711217672206),(405,120960977428627),(406,1135037413930541228),(409,120411087610010),(414,927821796849270862),(438,14698537099),(439,1053941280395296874),(443,1558296054712582170),(500,856730678146176996341057290266),(577,13892763793),(585,131956428898358),(609,15089887040847405711394),(610,1974445),(613,1135030815786868892),(619,3514653),(628,3449191),(631,3547439),(632,12765628834750780792858),(637,3547447),(638,138546787524713),(651,1080944184179867760),(660,3514703),(665,3514715),(666,102814740168732),(670,3514721),(672,1053922586415644778),(677,16175169736),(678,3481959),(686,13892149319),(687,1187975),(689,1135030266030686301),(697,1558330689396105290),(707,83569393999926),(709,13892796561),(772,3416427),(789,120410617757883),(892,123155503693913),(905,13651153627726985224245),(921,1253518),(922,1261721),(929,1134987379708313724),(935,13208332681418425950255),(939,16175136817),(948,123153691877472),(950,80273610948662),(959,1135006073687965820),(964,102814740168794),(975,13208413754460270542886),(986,8670987648019868237962),(988,3449203),(995,11476877451),(1001,1532051),(1007,227),(1011,120410080764051),(1035,1695879),(1037,120410617782426),(1049,113809789468811),(1079,67707889381477186628796509),(1090,1135039063265132714),(1098,13208386729564038815782),(1100,14020088508102268903453),(1104,1008891537675518010),(1113,1286291),(1117,1135006073687965813),(1124,1134990677303369817),(1140,8855446074956612452486),(1150,810742502202245148),(1156,108203104088588605979025455),(1161,981883686357368922),(1169,1080966725309087856),(1170,102814740168824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x32024c1010019 0x95c006404b820e 0x15e128800c809b 0x3202cc7890019) (w 0xb04006402f805e 0x5600a88a080bf 0x32030c7d30019 0x14d40064063924a)) (q (w 0x1a6491800c80cf 0x32018c0310019 0xcac006400b8016 0x1be315800c80db) (w 0x32019c0330019 0x1f9c006401d803a 0xf941f18046801b 0x164106833c80e3))) (q (q (w 0x12c02080f100ce 0x1b8c27e890880e7 0x23f203ac6550db6 0xdbc3bf89131132) (w 0x1ee047841a80ef 0x1fe108823703c1 0x69c0be81970025 0x8640f6401382f6)) (q (w 0x4c238816f08d2 0x3743dc8713034e 0x24240b9812b0556 0x5ea009c0f90a9a) (w 0x153448483f90eae 0x52c02f408181f2 0x4bc0148018810b 0x58401640198262)))) (q (q (q (w 0xb6018805f043a 0x21203ec07d0261 0x1f1c042400b8016 0x22e08b85b28113) (w 0x16e02d834b060d 0xcc1b680b10061 0x14e029805e811b 0x17a047c0610015)) (q (w 0x62044c0610112 0xcc044800300fa 0x1cc3da80008007 0x55c0a780370efe) (w 0x540a5815502b2 0xc01e804b0082 0x10402b87b48003 0x66001803d0fbe))) (q (q (w 0x1314011816301d9 0x8e41a781850e66 0x158c06383e9004e 0x14f42af8019006e) (w 0x3c406a80f30a66 0x4001803d0092 0x25423c84c28003 0xc5c0de81eb04a6)) (q (w 0x16cc2eb81a702f6 0x2324038804f0ca6 0x158c0d5802b0df2 0x13bc00880ab0b02) (w 0x64c03d4003824e 0x1af43598769034e 0x2ac2c080030c8a 0x1ac01b80830fbe))))) (q (q (q (q (w 0xe406981350906 0xfc39a80330016 0xccc1a640038002 0x3440d83bd05fe) (w 0x53409a802f00da 0xdb404680390062 0x16a005c03f0066 0x21402f8833010e)) (q (w 0x2422006c001007e 0x3940db829d08a6 0x49c27780d10926 0x161a013c0dd09d2) (w 0xbbc1eb82990e9e 0x37427480990df2 0x204359402b812e 0x1ac013802b0c8a))) (q (q (w 0x22cc0698563026a 0xdc005858b001a 0xcc39a8003012e 0x108c02340038002) (w 0xdc20d88bb0efe 0x5640ab886f029e 0x10400a814b02aa 0x205c01e804b0092)) (q (w 0xdda005c0030002 0x164437811b0aba 0x12c024804101e2 0x205c01e80f30a66) (w 0x401980030016 0xe029802c8003 0x23a000c0050001 0x2e09781310052)))) (q (q (q (w 0x4c409780d30005 0x1d0a001c00b0066 0x12c020854100e6 0x3603a86e88017) (w 0x341c8805d0115 0x1c00f817900ca 0x15401d804d069e 0x3cc26b801707aa)) (q (w 0x2ac2ba812709de 0x152a003c0dd09d2 0x1c26283d3065a 0x354099806b0022) (w 0x49c27780210abe 0xdc26580190016 0xf402480f10066 0x45a003c0030002))) (q (q (w 0x19c3a180630722 0xc025804100b2 0x1340b1400b806e 0x3a41b280bf01ce) (w 0x2c06681330046 0xec001804b0092 0x1a2003c001000e 0x1040ab815500ee)) (q (w 0x2ac2c0804b0092 0x2212005c003007a 0xc01b80570fbe 0x602180008007) (w 0xc01d88170015 0x6c00380370002 0x2001c0090003 0x9f400040078502)))))) (q (q (q (q (w 0x2e00780008013 0x2006c27f0001 0x19d4000400f8c02 0x2c03088e88023) (w 0x11400040158006 0x9cc1198034802f 0x640f380e28033 0x145c337868b0f3e)) (q (w 0x5cc06e84e9002a 0x2c00180010cf6 0xcc000863f00c2 0xddc0538098802b) (w 0x19ec437802501f6 0xc34299800500a2 0x3cc18982e10612 0x19fc0378671058a))) (q (q (w 0x44339866f002e 0x184001800b001e 0x1600680070002 0x3c4024886f09e1) (w 0x19c4002806b0262 0x19fc079853300de 0xc005866f002e 0x34003800100c2)) (q (w 0x4c03c8410800b 0x22541eb807f0802 0x13a409384fb0892 0x1a2c070860901ba) (w 0x19c416282fd0536 0x19bc079852900de 0x19ec0d3819702e6 0x5400b867f0eda)))) (q (q (w 0x2c0008011001e 0x34003800300c2 0xe242b940038036 0xc03583d30262) (w 0xb140798533000a 0x19fc337806f0ce2 0x340038001002e 0x341808015003a)) (w 0x12 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h91 h94 h95 h96 h107 h111 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1222 96),Z2656,Z3990⟩,⟨(R u79 Z335 79),(R u98 (R u65 Z1694 65) 98),(R (R Z3015 u121 121) u124 124),Z4095⟩,⟨(R u79 Z647 79),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3591,(R u79 Z647 79)⟩,⟨(R u82 Z997 82),(R (R Z2323 u111 111) u125 125),Z3873,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1297 18),(R (R Z2752 u119 119) u125 125),Z4020⟩,⟨(R (R Z405 u80 80) u104 104),(R u107 Z1781 107),(R u63 Z3235 63),Z4124⟩,⟨(R u94 Z705 94),Z2070,Z3661,(R u94 Z705 94)⟩,⟨Z1043,Z2361,Z3902,Z1043⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1437 96),Z2793,(R Z4038 u91 91)⟩,⟨Z512,Z1855,Z3327,Z4143⟩,⟨(R u18 (R u1 Z833 1) 18),(R u123 (R u107 Z2204 107) 123),Z3765,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1089 18),(R u63 Z2390 63),Z3924,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u96 (R u94 Z1539 94) 96),(R (R Z2911 u104 104) u128 128),Z4058⟩,⟨Z595,Z1901,Z3495,(R Z4160 u124 124)⟩,⟨(R u82 Z910 82),(R u107 Z2256 107),Z3817,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3945,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1228 96),Z2673,Z4000⟩,⟨Z342,(R u98 Z1732 98),Z3088,(R Z4099 u124 124)⟩,⟨(R u79 Z657 79),(R u40 Z2013 40),Z3596,(R u79 Z657 79)⟩,⟨(R u82 Z1008 82),Z2329,Z3880,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u94 (R u82 Z1332 82) 94),Z2761,Z4025⟩,⟨(R u1 Z426 1),(R u40 (R u34 Z1800 34) 40),(R u63 Z3265 63),Z4129⟩,⟨(R u79 Z761 79),(R u107 Z2091 107),Z3686,(R u79 Z761 79)⟩,⟨Z1058,Z2368,Z3909,Z1058⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1469 u30 30) u61 61),Z2859,(R Z4043 u91 91)⟩,⟨(R u79 Z539 79),Z1868,Z3335,(R Z4147 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u123 (R u107 Z2212 107) 123),Z3786,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u40 Z2446 40),Z3931,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R Z298 u66 66),(R u94 Z1551 94),(R (R Z2934 u59 59) u61 61),(R Z4062 u121 121)⟩,⟨(R Z613 u80 80),(R u34 Z1911 34),Z3538,Z4164⟩,⟨Z917,(R Z2275 u124 124),Z3830,Z917⟩,⟨Z1185,(R u98 (R u82 Z2583 82) 98),Z3952,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1239,(R (R Z2721 u55 55) u61 61),Z4008⟩,⟨(R u79 Z346 79),(R u98 Z1739 98),(R Z3096 u59 59),Z4105⟩,⟨Z663,(R u40 Z2019 40),Z3633,Z663⟩,⟨(R u82 Z1012 82),Z2339,Z3884,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1367 u59 59),Z2768,Z4029⟩,⟨(R u65 Z446 65),(R u98 Z1827 98),(R u63 Z3270 63),Z4134⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z2125 34),Z3735,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1069,Z2374,(R Z3915 u121 121),Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R u94 Z1481 94),Z2877,(R (R Z4047 u91 91) u121 121)⟩,⟨(R u107 Z547 107),Z1880,Z3372,Z4152⟩,⟨(R u18 Z890 18),Z2235,Z3794,(R u18 Z890 18)⟩,⟨Z1129,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3935,Z1129⟩⟩,⟨⟨Z310,(R u96 (R u94 Z1643 94) 96),Z2966,Z4084⟩,⟨Z618,(R u98 Z1948 98),Z3572,Z618⟩,⟨Z934,Z2283,Z3848,Z934⟩,⟨(R u96 Z1210 96),(R (R Z2615 u55 55) u59 59),(R Z3958 u121 121),(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1251,(R (R Z2747 u119 119) u125 125),(R Z4014 u124 124)⟩,⟨(R Z400 u80 80),Z1746,(R (R Z3200 u30 30) u61 61),Z4110⟩,⟨(R Z695 u30 30),(R u40 Z2028 40),Z3641,(R Z695 u30 30)⟩,⟨Z1032,Z2345,Z3896,Z1032⟩⟩,⟨⟨Z174,Z1403,Z2782,Z4033⟩,⟨Z460,(R u98 Z1840 98),Z3319,(R Z4138 u121 121)⟩,⟨Z790,(R u98 Z2157 98),Z3759,Z790⟩,⟨Z1075,Z2379,Z3920,Z1075⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u94 Z1529 94) 96),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4052⟩,⟨Z571,Z1893,Z3473,(R (R Z4156 u115 115) u124 124)⟩,⟨(R u82 Z903 82),Z2242,Z3806,(R u82 Z903 82)⟩,⟨(R Z1155 u55 55),Z2512,Z3939,(R Z1155 u55 55)⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1668 1) 34),Z2972,(R Z4091 u115 115)⟩,⟨Z637,(R u40 Z1962 40),Z3578,Z637⟩,⟨Z970,Z2307,Z3860,Z970⟩,⟨Z1215,Z2647,Z3982,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1223 96),Z2664,Z3992⟩,⟨Z336,(R u98 (R u65 Z1695 65) 98),Z3085,Z4096⟩,⟨(R u79 Z648 79),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3593,(R u79 Z648 79)⟩,⟨(R u82 Z998 82),(R (R Z2325 u111 111) u125 125),Z3874,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z115 65),(R u94 (R u82 Z1319 82) 94),Z2753,Z4021⟩,⟨Z406,(R u107 Z1790 107),(R u63 Z3236 63),Z4126⟩,⟨(R u94 Z716 94),Z2083,Z3665,(R u94 Z716 94)⟩,⟨Z1046,Z2363,Z3905,Z1046⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1444 u91 91) u124 124),Z2794,(R Z4040 u91 91)⟩,⟨Z515,Z1862,Z3328,Z4144⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2205 107),Z3773,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1103 82),(R u63 Z2396 63),Z3927,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R u96 (R u94 Z1540 94) 96),Z2920,(R Z4059 u115 115)⟩,⟨Z599,Z1903,Z3496,Z4161⟩,⟨(R u82 Z912 82),(R u107 Z2258 107),Z3823,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3948,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1231,Z2692,Z4004⟩,⟨(R u79 Z343 79),(R u98 Z1735 98),(R Z3092 u59 59),(R Z4100 u124 124)⟩,⟨(R u79 Z658 79),(R u40 Z2014 40),Z3613,(R u79 Z658 79)⟩,⟨(R u82 Z1009 82),Z2331,Z3881,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1363 u59 59),Z2762,Z4026⟩,⟨(R u65 Z434 65),(R u34 Z1802 34),(R u63 Z3266 63),(R Z4130 u121 121)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u107 Z2103 107),Z3697,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1063,Z2369,(R Z3912 u115 115),Z1063⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1470 u30 30) u61 61),(R u40 Z2871 40),(R (R Z4044 u91 91) u115 115)⟩,⟨(R u107 Z542 107),Z1872,Z3337,(R Z4148 u121 121)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u123 (R u107 Z2216 107) 123),Z3787,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),Z2448,Z3932,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R u63 Z1566 63),(R (R Z2935 u59 59) u61 61),(R Z4063 u124 124)⟩,⟨(R Z614 u80 80),(R u40 (R u34 Z1917 34) 40),Z3539,(R (R Z4165 u121 121) u124 124)⟩,⟨Z922,Z2276,Z3833,Z922⟩,⟨Z1188,(R u98 (R u82 Z2586 82) 98),Z3954,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1242,(R (R Z2722 u55 55) u61 61),Z4010⟩,⟨Z349,(R u98 Z1740 98),Z3194,Z4107⟩,⟨Z669,(R u40 Z2020 40),Z3635,Z669⟩,⟨Z1023,Z2341,Z3885,Z1023⟩⟩,⟨⟨(R u65 Z130 65),Z1394,Z2776,Z4030⟩,⟨(R u65 Z447 65),(R u98 Z1828 98),(R u63 Z3272 63),(R Z4135 u115 115)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z2145 98),Z3739,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1070,Z2375,(R Z3916 u124 124),Z1070⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),(R u40 Z2878 40),(R (R Z4048 u91 91) u124 124)⟩,⟨(R u107 (R u79 Z551 79) 107),Z1881,Z3427,(R Z4153 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2236,Z3800,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1151 u55 55),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3936,(R Z1151 u55 55)⟩⟩,⟨⟨Z316,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2968,Z4086⟩,⟨Z625,(R Z1955 u104 104),Z3574,Z625⟩,⟨Z935,(R Z2297 u61 61),Z3854,Z935⟩,⟨Z1211,(R (R Z2616 u55 55) u59 59),(R Z3959 u124 124),Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1254,(R (R Z2748 u119 119) u125 125),Z4016⟩,⟨(R (R Z401 u80 80) u104 104),Z1765,(R (R Z3201 u30 30) u61 61),(R Z4111 u121 121)⟩,⟨Z702,(R u40 Z2030 40),Z3642,Z702⟩,⟨Z1037,Z2356,Z3899,Z1037⟩⟩,⟨⟨Z175,Z1404,Z2783,(R Z4034 u91 91)⟩,⟨Z471,(R u98 Z1841 98),Z3320,(R Z4139 u124 124)⟩,⟨Z792,(R u98 Z2158 98),Z3760,Z792⟩,⟨Z1076,Z2380,Z3921,Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u94 Z1530 94) 96),(R (R Z2907 u119 119) u128 128),Z4053⟩,⟨Z588,Z1894,Z3488,(R Z4157 u115 115)⟩,⟨(R u82 Z906 82),(R u107 Z2250 107),Z3810,(R u82 Z906 82)⟩,⟨Z1158,Z2513,Z3942,Z1158⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1669 1) 34),Z2977,(R Z4092 u115 115)⟩,⟨Z638,(R u40 Z1965 40),Z3579,Z638⟩,⟨(R u18 Z972 18),Z2309,Z3861,(R u18 Z972 18)⟩,⟨(R u96 Z1216 96),Z2652,(R Z3983 u91 91),(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1225 96),Z2665,Z3994⟩,⟨(R u79 Z340 79),(R u34 (R Z1729 u2 2) 34),Z3086,(R Z4097 u121 121)⟩,⟨Z654,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3594,Z654⟩,⟨(R u82 Z1000 82),(R (R Z2326 u111 111) u125 125),Z3875,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z116 65),(R u94 (R u82 Z1325 82) 94),Z2755,Z4022⟩,⟨(R u1 Z421 1),(R Z1795 u115 115),(R u63 Z3246 63),(R Z4127 u115 115)⟩,⟨(R u94 Z717 94),(R Z2086 u43 43),Z3670,(R u94 Z717 94)⟩,⟨Z1052,Z2365,Z3906,Z1052⟩⟩,⟨⟨Z194,Z1447,Z2804,(R Z4041 u91 91)⟩,⟨Z520,Z1866,Z3331,Z4145⟩,⟨(R u18 (R u1 Z838 1) 18),(R u123 (R u107 Z2206 107) 123),Z3774,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2435,Z3928,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z287,(R u96 (R u94 Z1541 94) 96),Z2922,Z4060⟩,⟨Z601,Z1905,Z3521,(R Z4162 u121 121)⟩,⟨(R u82 Z914 82),Z2262,Z3826,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z3949,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1235,(R (R Z2697 u115 115) u124 124),(R Z4006 u115 115)⟩,⟨(R u79 Z344 79),(R u98 Z1736 98),(R Z3093 u59 59),Z4102⟩,⟨(R u79 Z659 79),(R u40 Z2016 40),Z3620,(R u79 Z659 79)⟩,⟨(R u82 Z1010 82),Z2332,Z3882,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1364 u59 59),Z2763,Z4027⟩,⟨(R u65 Z437 65),(R u40 (R u34 Z1810 34) 40),(R u63 Z3267 63),(R Z4131 u124 124)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z2115 u121 121),Z3703,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1064,Z2370,Z3913,Z1064⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1471 u30 30) u61 61),Z2872,(R Z4045 u91 91)⟩,⟨(R u79 Z543 79),Z1874,Z3339,(R Z4149 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u107 Z2218 107) u111 111),Z3789,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2458,Z3933,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z303,(R u63 Z1568 63),(R (R Z2938 u59 59) u61 61),Z4064⟩,⟨(R Z616 u80 80),(R u98 Z1936 98),Z3540,(R Z4166 u121 121)⟩,⟨Z924,Z2277,Z3835,Z924⟩,⟨Z1189,(R u98 (R u82 Z2587 82) 98),Z3956,Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1247,(R (R Z2724 u55 55) u61 61),(R Z4011 u121 121)⟩,⟨Z353,(R u98 Z1742 98),(R Z3198 u61 61),(R Z4108 u115 115)⟩,⟨Z678,(R u40 Z2021 40),Z3637,Z678⟩,⟨Z1025,Z2342,Z3886,Z1025⟩⟩,⟨⟨Z139,Z1397,Z2779,(R Z4031 u121 121)⟩,⟨(R u65 Z450 65),(R u98 Z1829 98),Z3317,Z4136⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2148 98),Z3756,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1072,Z2377,Z3917,Z1072⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u94 Z1527 94) 96),(R Z2881 u55 55),(R Z4049 u91 91)⟩,⟨(R u107 (R u79 Z556 79) 107),Z1886,Z3437,(R Z4154 u115 115)⟩,⟨(R u82 Z901 82),Z2240,Z3801,(R u82 Z901 82)⟩,⟨(R Z1153 u55 55),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),(R Z3937 u121 121),(R Z1153 u55 55)⟩⟩,⟨⟨Z319,(R u34 (R u1 Z1663 1) 34),Z2969,Z4089⟩,⟨Z626,Z1958,Z3575,Z626⟩,⟨Z936,(R Z2299 u61 61),Z3858,Z936⟩,⟨Z1212,(R (R Z2619 u55 55) u59 59),Z3960,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1285 u91 91) u121 121),(R Z2749 u119 119),(R Z4017 u91 91)⟩,⟨(R (R Z403 u80 80) u104 104),(R Z1768 u43 43),(R u94 Z3223 94),(R Z4112 u124 124)⟩,⟨(R u94 Z703 94),(R u40 Z2031 40),Z3644,(R u94 Z703 94)⟩,⟨Z1038,Z2357,Z3900,Z1038⟩⟩,⟨⟨Z185,(R Z1415 u32 32),Z2787,(R Z4036 u91 91)⟩,⟨Z486,Z1852,Z3324,Z4140⟩,⟨Z795,(R u98 Z2161 98),Z3762,Z795⟩,⟨(R u18 Z1077 18),Z2381,Z3922,(R u18 Z1077 18)⟩⟩,⟨⟨Z249,(R u94 Z1533 94),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4055⟩,⟨Z590,Z1898,Z3489,Z4158⟩,⟨(R u82 Z907 82),(R u107 Z2253 107),Z3813,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),(R (R Z2538 u115 115) u121 121),Z3943,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 (R u65 Z1689 65) 98),Z2978,Z4093⟩,⟨(R u79 Z645 79),(R Z1984 u55 55),Z3582,(R u79 Z645 79)⟩,⟨(R u18 Z983 18),Z2311,Z3866,(R u18 Z983 18)⟩,⟨(R u96 Z1217 96),Z2654,(R Z3984 u91 91),(R u96 Z1217 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1226 96),Z2670,Z3998⟩,⟨(R u79 Z341 79),(R u98 Z1731 98),Z3087,(R Z4098 u121 121)⟩,⟨(R u79 Z656 79),(R (R Z2010 u111 111) u119 119),Z3595,(R u79 Z656 79)⟩,⟨(R u82 Z1007 82),(R (R Z2328 u111 111) u125 125),Z3876,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u94 (R u82 Z1331 82) 94),Z2757,Z4024⟩,⟨(R u1 Z424 1),Z1799,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4128⟩,⟨(R Z719 u80 80),(R Z2088 u43 43),Z3684,(R Z719 u80 80)⟩,⟨Z1053,Z2367,Z3908,Z1053⟩⟩,⟨⟨(R u1 Z211 1),Z1464,Z2805,(R Z4042 u91 91)⟩,⟨(R (R Z534 u15 15) u43 43),Z1867,Z3333,Z4146⟩,⟨(R u18 (R u1 Z840 1) 18),(R u123 (R u107 Z2210 107) 123),Z3784,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),Z2436,Z3930,(R u82 Z1109 82)⟩⟩,⟨⟨Z289,(R u96 (R u94 Z1542 94) 96),(R (R Z2933 u59 59) u61 61),Z4061⟩,⟨(R Z612 u80 80),(R u40 (R u34 Z1906 34) 40),Z3536,(R Z4163 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2267,Z3829,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,(R u98 (R u82 Z2577 82) 98),Z3951,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1236,Z2700,Z4007⟩,⟨Z345,(R u98 Z1737 98),(R Z3094 u59 59),Z4104⟩,⟨(R u79 Z660 79),(R u40 Z2017 40),Z3632,(R u79 Z660 79)⟩,⟨(R u82 Z1011 82),Z2333,Z3883,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1366 u59 59),Z2767,(R Z4028 u115 115)⟩,⟨(R u65 Z443 65),(R u40 (R u34 Z1811 34) 40),(R u63 Z3269 63),Z4132⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z2119 34),Z3733,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1065,Z2371,Z3914,Z1065⟩⟩,⟨⟨(R u65 Z225 65),(R Z1473 u61 61),(R u40 Z2876 40),(R Z4046 u91 91)⟩,⟨(R u107 (R u79 Z545 79) 107),Z1875,Z3341,(R Z4150 u124 124)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2223,Z3793,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3934 u115 115),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z306,(R u63 Z1571 63),Z2965,Z4080⟩,⟨(R Z617 u80 80),(R u98 Z1937 98),Z3543,(R Z4167 u124 124)⟩,⟨Z926,Z2280,Z3837,Z926⟩,⟨Z1192,Z2604,Z3957,Z1192⟩⟩⟩,⟨⟨⟨Z88,Z1248,(R (R Z2726 u55 55) u61 61),(R Z4012 u121 121)⟩,⟨Z385,(R u98 (R Z1745 u66 66) 98),(R (R Z3199 u30 30) u61 61),Z4109⟩,⟨(R Z694 u30 30),(R u40 Z2026 40),Z3639,(R Z694 u30 30)⟩,⟨Z1027,Z2344,Z3895,Z1027⟩⟩,⟨⟨Z172,Z1398,Z2781,(R Z4032 u124 124)⟩,⟨(R u65 Z452 65),(R u98 Z1839 98),Z3318,Z4137⟩,⟨Z788,(R u98 Z2154 98),Z3758,Z788⟩,⟨Z1074,Z2378,Z3918,Z1074⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u94 Z1528 94) 96),Z2898,Z4051⟩,⟨Z565,Z1892,Z3456,(R (R Z4155 u115 115) u121 121)⟩,⟨(R u82 Z902 82),Z2241,Z3803,(R u82 Z902 82)⟩,⟨(R Z1154 u55 55),Z2499,(R Z3938 u124 124),(R Z1154 u55 55)⟩⟩,⟨⟨(R u79 Z328 79),(R u34 (R u1 Z1666 1) 34),Z2971,Z4090⟩,⟨Z628,(R u40 Z1959 40),Z3577,Z628⟩,⟨(R (R Z967 u91 91) u115 115),(R Z2300 u61 61),Z3859,(R (R Z967 u91 91) u115 115)⟩,⟨(R u96 Z1213 96),(R (R Z2620 u55 55) u59 59),Z3981,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1288,(R (R Z2750 u119 119) u125 125),Z4018⟩,⟨(R (R Z404 u80 80) u104 104),(R u107 Z1777 107),(R (R Z3224 u125 125) u128 128),Z4113⟩,⟨Z704,Z2064,Z3647,Z704⟩,⟨Z1039,Z2358,(R Z3901 u91 91),Z1039⟩⟩,⟨⟨Z186,(R u96 Z1432 96),Z2788,(R Z4037 u91 91)⟩,⟨(R Z510 u66 66),Z1854,Z3325,(R Z4142 u115 115)⟩,⟨(R (R Z802 u15 15) u32 32),(R u123 (R u107 Z2199 107) 123),Z3763,(R (R Z802 u15 15) u32 32)⟩,⟨(R u18 Z1083 18),(R u63 Z2385 63),(R Z3923 u91 91),(R u18 Z1083 18)⟩⟩,⟨⟨Z261,(R u96 (R u94 Z1538 94) 96),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4056⟩,⟨Z594,Z1900,Z3491,(R Z4159 u121 121)⟩,⟨(R u82 Z909 82),(R u107 Z2254 107),Z3816,(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R Z3944 u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 (R u65 Z1692 65) 98),Z2990,Z4094⟩,⟨(R u79 Z646 79),Z1997,Z3589,(R u79 Z646 79)⟩,⟨(R u18 Z985 18),Z2320,Z3868,(R u18 Z985 18)⟩,⟨Z1218,Z2655,Z3986,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

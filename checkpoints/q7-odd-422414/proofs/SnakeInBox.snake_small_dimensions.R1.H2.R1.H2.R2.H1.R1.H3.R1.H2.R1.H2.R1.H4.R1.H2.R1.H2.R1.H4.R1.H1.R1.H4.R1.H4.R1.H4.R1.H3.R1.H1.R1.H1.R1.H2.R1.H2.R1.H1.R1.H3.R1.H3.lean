import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1712209) (lf 83572547584016) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 53332555817037) (lf 16107462768) (lf 14161240211)) (node (lf 6912663591) (lf 1657395039200477232) (lf 6912663591) (lf 6912663591)) (node (lf 1423171020843745308) (lf 3473719) (lf 1423171020843745308) (lf 1423171020843745308))) (node (node (lf 40133852274697) (lf 114912858284177) (lf 10200989720) (lf 40133852274697)) (node (lf 17044376608787) (lf 1843408) (lf 13825065018) (lf 17044376608787)) (node (lf 1417387) (lf 136355683926196) (lf 1417387) (lf 1417387)) (node (lf 13893165191) (lf 3162439) (lf 13893165191) (lf 13893165191))) (node (node (lf 13624369291) (lf 16309199059) (lf 126454307012636) (lf 13624369291)) (node (lf 17044242358287) (lf 127558852821190) (lf 13825253454) (lf 17044242358287)) (node (lf 32439284424723) (lf 3293443) (lf 32439284424723) (lf 32439284424723)) (node (lf 58829174300683) (lf 3514795) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 113809185431687) (lf 66526963769429) (lf 16107044894) (lf 113809185431687)) (node (lf 352291) (lf 1117024664621220008) (lf 133055940280416) (lf 352291)) (node (lf 1396146674501730326) (lf 3473695) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14027432139) (lf 3424627) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1204363) (lf 53331750412305) (lf 9664151568) (lf 1204363)) (node (lf 17044108140563) (lf 12839352759550854397980) (lf 475190) (lf 17044108140563)) (node (lf 7046832169) (lf 1990771) (lf 7046832169) (lf 7046832169)) (node (lf 11953940565911115726914) (lf 3391803) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1812062219) (lf 123709085556881) (lf 123155503644696) (lf 1812062219)) (node (lf 32437539397643) (lf 106994141352965631956762658) (lf 15435874362) (lf 32437539397643)) (node (lf 166029477363726) (lf 1693423836756377656) (lf 166029477363726) (lf 166029477363726)) (node (lf 5436416071) (lf 3342667) (lf 5436416071) (lf 5436416071))) (node (node (lf 918828892453707914) (lf 16309182611) (lf 136349911810076) (lf 918828892453707914)) (node (lf 1288081172555055118) (lf 1908841) (lf 133054732320846) (lf 1288081172555055118)) (node (lf 92487031319405306755432466) (lf 3514795) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 129206509478091) (lf 3424615) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 10035389090457605750796) (lf 53332287234073) (lf 1335350) (lf 10035389090457605750796)) (node (lf 1400995) (lf 199018785882154) (lf 16241279077) (lf 1400995)) (node (lf 66524279136297) (lf 3260709) (lf 66524279136297) (lf 66524279136297)) (node (lf 1695823) (lf 3424633) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1543626759) (lf 62128917192777) (lf 126453501706256) (lf 1543626759)) (node (lf 30238650327059) (lf 6376087631) (lf 15033172022) (lf 30238650327059)) (node (lf 3959791659) (lf 1666395090623021106) (lf 3959791659) (lf 3959791659)) (node (lf 14228750536) (lf 3277117) (lf 14228750536) (lf 14228750536))) (node (node (lf 5033385995) (lf 132505178546321) (lf 133051108442136) (lf 5033385995)) (node (lf 32437673615371) (lf 133056343859362) (lf 16643981370) (lf 32437673615371)) (node (lf 3288670225) (lf 25636634718) (lf 3288670225) (lf 3288670225)) (node (lf 14027399367) (lf 3391835) (lf 14027399367) (lf 14027399367))) (node (node (lf 43432789811215) (lf 6241820755) (lf 475166) (lf 43432789811215)) (node (lf 1286289) (lf 136904835915977) (lf 126458467762266) (lf 1286289)) (node (lf 4094074931) (lf 3457297) (lf 4094074931) (lf 4094074931)) (node (lf 129207314800843) (lf 3457387) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 5570224147) (lf 12765570287955625000986) (lf 13825761358) (lf 5570224147)) (node (lf 10773348927599370633250) (lf 1925325) (lf 133056342933606) (lf 10773348927599370633250)) (node (lf 32439015923739) (lf 3440943) (lf 32439015923739) (lf 32439015923739)) (node (lf 12322848423038629232654) (lf 3416479) (lf 12322848423038629232654) (lf 12322848423038629232654)))) (node (node (node (lf 11208417415) (lf 132505178595533) (lf 136349106503696) (lf 11208417415)) (node (lf 83573018345606) (lf 53332555800657) (lf 16107044918) (lf 83573018345606)) (node (lf 7181000715) (lf 1990837) (lf 7181000715) (lf 7181000715)) (node (lf 12027736542807803314182) (lf 3178821) (lf 12027736542807803314182) (lf 12027736542807803314182))) (node (node (lf 10403045515) (lf 1728595) (lf 10469457948) (lf 10403045515)) (node (lf 85772310036618) (lf 1892455) (lf 16107044931) (lf 85772310036618)) (node (lf 1466419) (lf 3162371) (lf 1466419) (lf 1466419)) (node (lf 15638012041) (lf 3318163) (lf 15638012041) (lf 15638012041))) (node (node (lf 2080497671) (lf 1720518) (lf 15033171998) (lf 2080497671)) (node (lf 15100747921) (lf 132506789159081) (lf 136354072559706) (lf 15100747921)) (node (lf 31339772796951) (lf 3244315) (lf 31339772796951) (lf 31339772796951)) (node (lf 1053955576194228362) (lf 3441009) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 10403111059) (lf 14698561690) (lf 15436374118) (lf 10403111059)) (node (lf 98967590600866) (lf 1679533) (lf 136355146301546) (lf 98967590600866)) (node (lf 1414162721943142426) (lf 3162419) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 936862535504150670) (lf 3441023) (lf 936862535504150670) (lf 936862535504150670))))) (node (node (node (node (lf 1138823) (lf 53331750412365) (lf 85771570872336) (lf 1138823)) (node (lf 14161436819) (lf 53332555816989) (lf 16241279011) (lf 14161436819)) (node (lf 127004935774343) (lf 13577380161131920359472) (lf 127004935774343) (lf 127004935774343)) (node (lf 581699) (lf 3506487) (lf 581699) (lf 581699))) (node (node (lf 110511187435657) (lf 132506252353743) (lf 10201022488) (lf 110511187435657)) (node (lf 32437673631771) (lf 1859683) (lf 14630469690) (lf 32437673631771)) (node (lf 1417357) (lf 2039929) (lf 1417357) (lf 1417357)) (node (lf 15503777927) (lf 3211591) (lf 15503777927) (lf 15503777927))) (node (node (lf 15944059559947) (lf 133605361361107) (lf 128653330300956) (lf 15944059559947)) (node (lf 1288046537603203086) (lf 127558852821158) (lf 126457662455886) (lf 1288046537603203086)) (node (lf 63225878470707) (lf 3326211) (lf 63225878470707) (lf 63225878470707)) (node (lf 99740291179273090748661770) (lf 3162467) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 79174434898054) (lf 53332287332377) (lf 16241279006) (lf 79174434898054)) (node (lf 417827) (lf 1925227) (lf 136354475212896) (lf 417827)) (node (lf 1396146124410372118) (lf 3490079) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1679563) (lf 3539315) (lf 1679563) (lf 1679563)))) (node (node (node (lf 1335435) (lf 62127843434513) (lf 113259361976336) (lf 1335435)) (node (lf 30238247673875) (lf 6510338139) (lf 548918) (lf 30238247673875)) (node (lf 15637749927) (lf 203417369460818) (lf 15637749927) (lf 15637749927)) (node (lf 1679561) (lf 3506491) (lf 1679561) (lf 1679561))) (node (node (lf 2885804043) (lf 132505178579089) (lf 126454038577176) (lf 2885804043)) (node (lf 50031738724379) (lf 106994141370980030466244642) (lf 15704342586) (lf 50031738724379)) (node (lf 166029477330958) (lf 13872528070709319761976) (lf 166029477330958) (lf 166029477330958)) (node (lf 5973286983) (lf 3457359) (lf 5973286983) (lf 5973286983))) (node (node (lf 1171471) (lf 1089990970819895442) (lf 286750) (lf 1171471)) (node (lf 1288081172555022350) (lf 66528037642343) (lf 136353267253326) (lf 1288081172555022350)) (node (lf 98968060313746) (lf 3547567) (lf 98968060313746) (lf 98968060313746)) (node (lf 113813212455051) (lf 3457383) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 10035389090457605750792) (lf 66526963769369) (lf 475171) (lf 10035389090457605750792)) (node (lf 1466531) (lf 1630361895557480490) (lf 16643981413) (lf 1466531)) (node (lf 66524279136281) (lf 3309861) (lf 66524279136281) (lf 66524279136281)) (node (lf 12322848423588720623686) (lf 3449251) (lf 12322848423588720623686) (lf 12322848423588720623686)))) (node (node (node (lf 4764852231) (lf 62127843385361) (lf 128652524994576) (lf 4764852231)) (node (lf 30238650327047) (lf 6376087583) (lf 827446) (lf 30238650327047)) (node (lf 7181017131) (lf 133605831098546) (lf 7181017131) (lf 7181017131)) (node (lf 1630279) (lf 3309885) (lf 1630279) (lf 1630279))) (node (node (lf 5033517067) (lf 132506252353681) (lf 136349643374616) (lf 5033517067)) (node (lf 50029859659787) (lf 133056612294818) (lf 13825065027) (lf 50029859659787)) (node (lf 7583703081) (lf 8658034801) (lf 7583703081) (lf 7583703081)) (node (lf 15638012103) (lf 3490139) (lf 15638012103) (lf 15638012103))) (node (node (lf 5301739535) (lf 6241853525) (lf 548894) (lf 5301739535)) (node (lf 15100780689) (lf 136904835915945) (lf 128657491050586) (lf 15100780689)) (node (lf 4094107701) (lf 3490065) (lf 4094107701) (lf 4094107701)) (node (lf 120410416439435) (lf 3506539) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 3422773267) (lf 12765570287955624935450) (lf 14630469667) (lf 3422773267)) (node (lf 1384611) (lf 1925293) (lf 136354877866086) (lf 1384611)) (node (lf 1414163272303001642) (lf 3457327) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 114912858300615) (lf 3359103) (lf 114912858300615) (lf 114912858300615)))) (node (node (node (lf 13355901063) (lf 114912858316945) (lf 85772107743256) (lf 13355901063)) (node (lf 10330573028832560988168) (lf 12987084341976450695256) (lf 16241279030) (lf 10330573028832560988168)) (node (lf 94569476931722) (lf 2040021) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893181639) (lf 3227973) (lf 13893181639) (lf 13893181639))) (node (node (lf 11476787339) (lf 63228026200147) (lf 113260167282716) (lf 11476787339)) (node (lf 1286173) (lf 1612345848116297766) (lf 16241279043) (lf 1286173)) (node (lf 32439284441139) (lf 3187075) (lf 32439284441139) (lf 32439284441139)) (node (lf 1044949476249747592) (lf 3375457) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 43432789794823) (lf 1720470) (lf 827422) (lf 43432789794823)) (node (lf 1843353) (lf 136904835670185) (lf 126458870415456) (lf 1843353)) (node (lf 30239992635415) (lf 3391773) (lf 30239992635415) (lf 30239992635415)) (node (lf 1053962173263995018) (lf 3457393) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 12013723795) (lf 14698496154) (lf 15704342563) (lf 12013723795)) (node (lf 1368103) (lf 131957100478636) (lf 133057014022256) (lf 1368103)) (node (lf 33539064504349) (lf 3309875) (lf 33539064504349) (lf 33539064504349)) (node (lf 114363102478478) (lf 3473791) (lf 114363102478478) (lf 114363102478478))))) (node (node (node (node (lf 1204359) (lf 53331750412361) (lf 9663922192) (lf 1204359)) (node (lf 15944596496403) (lf 53332555767837) (lf 16241680498) (lf 15944596496403)) (node (lf 92370185240710) (lf 16175145169) (lf 92370185240710) (lf 92370185240710)) (node (lf 614467) (lf 3522871) (lf 614467) (lf 614467))) (node (node (lf 900812294115631238) (lf 132505178595473) (lf 113259898847256) (lf 900812294115631238)) (node (lf 50029859676187) (lf 63229100089443) (lf 15033172026) (lf 50029859676187)) (node (lf 2886000655) (lf 1693423836756508760) (lf 2886000655) (lf 2886000655)) (node (lf 1035941177416278150) (lf 3342663) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 24740957921293) (lf 16309248211) (lf 131951865233436) (lf 24740957921293)) (node (lf 10551960965571011592206) (lf 127558852591782) (lf 128656685744206) (lf 10551960965571011592206)) (node (lf 63225610002451) (lf 3449251) (lf 63225610002451) (lf 63225610002451)) (node (lf 99740291233316286277107722) (lf 3309923) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 1187857) (lf 66526426865689) (lf 16643981342) (lf 1187857)) (node (lf 811043) (lf 199018786078794) (lf 15704342629) (lf 811043)) (node (lf 31339772813337) (lf 3522847) (lf 31339772813337) (lf 31339772813337)) (node (lf 1712333) (lf 3252619) (lf 1712333) (lf 1712333)))) (node (node (node (lf 1335443) (lf 62128917192781) (lf 119856431841296) (lf 1335443)) (node (lf 17044108140551) (lf 6510338127) (lf 13825065014) (lf 17044108140551)) (node (lf 15637749897) (lf 203417369460786) (lf 15637749897) (lf 15637749897)) (node (lf 1745097) (lf 3522875) (lf 1745097) (lf 1745097))) (node (node (lf 5033287691) (lf 132506252353737) (lf 128653061865496) (lf 5033287691)) (node (lf 32437673615379) (lf 133606435250403) (lf 16107044922) (lf 32437673615379)) (node (lf 166029074677774) (lf 2040040) (lf 166029074677774) (lf 166029074677774)) (node (lf 7047028807) (lf 3490127) (lf 7047028807) (lf 7047028807))) (node (node (lf 43431850270727) (lf 1744981) (lf 1335326) (lf 43431850270727)) (node (lf 10551960965571011592206) (lf 132506789404873) (lf 123159932829786) (lf 10551960965571011592206)) (node (lf 1482805) (lf 3383707) (lf 1482805) (lf 1482805)) (node (lf 129207314784459) (lf 3391851) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 936828446616682632) (lf 1794139) (lf 1335354) (lf 936828446616682632)) (node (lf 1859747) (lf 129207784521898) (lf 128658296356966) (lf 1859747)) (node (lf 11511308765289616048152) (lf 3359023) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12322848423588720623630) (lf 3187075) (lf 12322848423588720623630) (lf 12322848423588720623630)))) (node (node (node (lf 10134610055) (lf 62128917192721) (lf 131951059927056) (lf 10134610055)) (node (lf 10268893331) (lf 6375989279) (lf 15435874358) (lf 10268893331)) (node (lf 3959775243) (lf 2040051) (lf 3959775243) (lf 3959775243)) (node (lf 56630151012359) (lf 3350935) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 80396297311661228071944203) (lf 8265082710607389065360) (lf 10469228572) (lf 80396297311661228071944203)) (node (lf 50031738740763) (lf 827491) (lf 15435874371) (lf 50031738740763)) (node (lf 7583703057) (lf 8658034785) (lf 7583703057) (lf 7583703057)) (node (lf 15638077641) (lf 3244381) (lf 15638077641) (lf 15638077641))) (node (node (lf 2080497675) (lf 1745107) (lf 13825064990) (lf 2080497675)) (node (lf 1843357) (lf 136905372803273) (lf 131956025983066) (lf 1843357)) (node (lf 1482931) (lf 3424531) (lf 1482931) (lf 1482931)) (node (lf 129206509461643) (lf 3285391) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 82814444134824463330082835) (lf 12765570287405265141786) (lf 14631067738) (lf 82814444134824463330082835)) (node (lf 1482921) (lf 1974477) (lf 131957099724906) (lf 1482921)) (node (lf 1414163272303001626) (lf 3522863) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 114912858300559) (lf 3383707) (lf 114912858300559) (lf 114912858300559)))) (node (node (node (lf 13356032135) (lf 123709085573321) (lf 10200793112) (lf 13356032135)) (node (lf 84122707067016) (lf 12987084341976450695248) (lf 16643981366) (lf 84122707067016)) (node (lf 1417261) (lf 2039989) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 3293509) (lf 15503794375) (lf 15503794375))) (node (node (lf 13624270987) (lf 63228026183699) (lf 119857237147676) (lf 13624270987)) (node (lf 10478020865789331144716) (lf 1612345848116068390) (lf 119860592590926) (lf 10478020865789331144716)) (node (lf 63225610018867) (lf 3195139) (lf 63225610018867) (lf 63225610018867)) (node (lf 1663051) (lf 3440993) (lf 1663051) (lf 1663051))) (node (node (lf 5301854223) (lf 1622166) (lf 15435874334) (lf 5301854223)) (node (lf 1843345) (lf 1117024664621465768) (lf 128657893703776) (lf 1843345)) (node (lf 1396146674501828646) (lf 3408159) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 5436448843) (lf 3482023) (lf 5436448843) (lf 5436448843))) (node (node (lf 14161207443) (lf 120410617757850) (lf 15704809578) (lf 14161207443)) (node (lf 3691323431) (lf 1974385) (lf 136355548954736) (lf 3691323431)) (node (lf 33539064438813) (lf 3408183) (lf 33539064438813) (lf 33539064438813)) (node (lf 114363102445710) (lf 3506559) (lf 114363102445710) (lf 114363102445710))))) (node (node (node (node (lf 1335431) (lf 62128917192783) (lf 9664118800) (lf 1335431)) (node (lf 1237015) (lf 53332555702301) (lf 16644333688) (lf 1237015)) (node (lf 1384489) (lf 16175136976) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 3178809) (lf 811075) (lf 811075))) (node (node (lf 900812294652502150) (lf 132506252353741) (lf 119856968712216) (lf 900812294652502150)) (node (lf 32437539397651) (lf 106993846205060452603936802) (lf 827450) (lf 32437539397651)) (node (lf 166029477363750) (lf 1693423836756508728) (lf 166029477363750) (lf 166029477363750)) (node (lf 1646665) (lf 3162443) (lf 1646665) (lf 1646665))) (node (node (lf 42333143965709) (lf 14698569875) (lf 133051376877596) (lf 42333143965709)) (node (lf 1288081172555055126) (lf 127008761233574) (lf 131955220676686) (lf 1288081172555055126)) (node (lf 92487031301390908245950482) (lf 3482023) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410416455883) (lf 3342691) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 44533509398537) (lf 66526963769417) (lf 442403) (lf 44533509398537)) (node (lf 1368227) (lf 199018786078762) (lf 16107044965) (lf 1368227)) (node (lf 66524279136309) (lf 3178789) (lf 66524279136309) (lf 66524279136309)) (node (lf 1679501) (lf 3375481) (lf 1679501) (lf 1679501)))) (node (node (node (lf 89070240874630) (lf 62127843418129) (lf 123154966773776) (lf 89070240874630)) (node (lf 30238650343447) (lf 6510338079) (lf 14630469686) (lf 30238650343447)) (node (lf 1400875) (lf 203417369329714) (lf 1400875) (lf 1400875)) (node (lf 1745101) (lf 3178813) (lf 1745101) (lf 1745101))) (node (node (lf 2885902347) (lf 123709085524113) (lf 131951596797976) (lf 2885902347)) (node (lf 50029859659795) (lf 128658297348258) (lf 16241279034) (lf 50029859659795)) (node (lf 7583703085) (lf 1056863) (lf 7583703085) (lf 7583703085)) (node (lf 5973352521) (lf 3539279) (lf 5973352521) (lf 5973352521))) (node (node (lf 2080514063) (lf 5973385299) (lf 442398) (lf 2080514063)) (node (lf 1286297) (lf 132506789404841) (lf 14630559834) (lf 1286297)) (node (lf 3825639475) (lf 3457291) (lf 3825639475) (lf 3825639475)) (node (lf 120410282221707) (lf 3441003) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 3422740499) (lf 12765570287955625001034) (lf 13825064995) (lf 3422740499)) (node (lf 827433) (lf 1974507) (lf 131956831289446) (lf 827433)) (node (lf 33539064487963) (lf 3408175) (lf 33539064487963) (lf 33539064487963)) (node (lf 12322848423588720590862) (lf 3219847) (lf 12322848423588720590862) (lf 12322848423588720590862)))) (node (node (node (lf 13355835527) (lf 123709085573325) (lf 133050571571216) (lf 13355835527)) (node (lf 10268893319) (lf 1843297) (lf 15704342582) (lf 10268893319)) (node (lf 7181131819) (lf 1990869) (lf 7181131819) (lf 7181131819)) (node (lf 12027628456416746422278) (lf 3547567) (lf 12027628456416746422278) (lf 12027628456416746422278))) (node (node (lf 13624254603) (lf 8855378520966094717072) (lf 10469425180) (lf 13624254603)) (node (lf 85232590957988797898440714) (lf 860261) (lf 15704342595) (lf 85232590957988797898440714)) (node (lf 11216124826914660876304) (lf 8657969249) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027399305) (lf 3342685) (lf 14027399305) (lf 14027399305))) (node (node (lf 43432789794827) (lf 14161600663) (lf 14630469662) (lf 43432789794827)) (node (lf 1253521) (lf 136905372803241) (lf 133055537627226) (lf 1253521)) (node (lf 31339772796967) (lf 3424537) (lf 31339772796967) (lf 31339772796967)) (node (lf 129207314768011) (lf 3375473) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 14161191059) (lf 14698561738) (lf 15033720928) (lf 14161191059)) (node (lf 1482925) (lf 1974445) (lf 133056611369066) (lf 1482925)) (node (lf 1414163272302936090) (lf 3178801) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 114363102478534) (lf 3408255) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 13745036271623) (lf 132505178595529) (lf 10939990040) (lf 13745036271623)) (node (lf 1269787) (lf 12987084341976450662480) (lf 548922) (lf 1269787)) (node (lf 4094042157) (lf 1745077) (lf 4094042157) (lf 4094042157)) (node (lf 15503843527) (lf 3342661) (lf 15503843527) (lf 15503843527))) (node (node (lf 11476885643) (lf 14698586323) (lf 123155772080156) (lf 11476885643)) (node (lf 10478164998020038606868) (lf 1612345298024710182) (lf 123159127523406) (lf 10478164998020038606868)) (node (lf 63225878454323) (lf 3227907) (lf 63225878454323) (lf 63225878454323)) (node (lf 58829979639883) (lf 3490145) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 113809185431691) (lf 14094483606) (lf 15704342558) (lf 113809185431691)) (node (lf 319523) (lf 1080992019110232232) (lf 131956428636256) (lf 319523)) (node (lf 1396146674501828630) (lf 3440927) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 6241755211) (lf 3391859) (lf 6241755211) (lf 6241755211))) (node (node (lf 12013756563) (lf 53332555817045) (lf 16107044899) (lf 12013756563)) (node (lf 3691307015) (lf 1657395039200673872) (lf 136355683172466) (lf 3691307015)) (node (lf 1423171021246464044) (lf 3424567) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 113813011087502) (lf 3539327) (lf 113813011087502) (lf 113813011087502))))))
set_option maxRecDepth 65536 in
private def p2261233 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a280c24504b1 0x13c0944503826a 0x141e1f583708a0b 0x7ea284c0b5018d) (w 0xfac1f4450b8436 0x143e05a84a48a1b 0xdb2288c2ad0581 0xfac1de436d87ea)) (q (w 0xc921dec29f07d2 0x2d425443258596 0xff419843e989a2 0x144e1b1834907fb) (w 0xfcc19845158196 0x145e1f3834d869a 0xcc41dd83f507e5 0x10121fac29f07e7))) (q (q (w 0xdaa28cc461042a 0x624078839d0772 0x147628b83288a37 0xafc1e5c3470795) (w 0xc9628b83248a3f 0x9da290c1d104ed 0x540fe4523848a 0x86c11081908a4b)) (q (w 0x72e0e581908a4f 0xd4a1b2c34b06c9 0x40409343538782 0xdcc1ee83608a53) (w 0x14b604b825c8a57 0x9ea297c0b50191 0xa3c22b45318072 0xa4c22c45338516)))) (q (q (q (w 0x4a2299c533099a 0x14de2288535822e 0x9721bcc3ed06f1 0x8640c845398362) (w 0x6960d881a50a77 0x4aa29ec52b0191 0x32c1b0834706e6 0xefe1e083be8a7f)) (q (w 0xeb21d5c3dd0755 0xd141bf43ad8782 0xe222a0c161068b 0x15161ae854387e2) (w 0x3a23ac475001d 0x11b4007454788ee 0x15260cf81f688db 0x9ea1fcc3f90661))) (q (q (w 0xd1c1b9454b838e 0x85e10b81908a9b 0xd8c0b083490705 0x153e1a2835e8707) (w 0xfea234c469001d 0xdce198837307ba 0xd2c1ba45518256 0xd261a4836286eb)) (q (w 0xa721b1c3990311 0xfc41d8455387e6 0x30e2a780c28763 0xd822aac19b03f9) (w 0x15660f785578756 0x156e22c833508c9 0x1576199833709c5 0x157e24883350939))))) (q (q (q (q (w 0x18a1bfc50706fd 0x141e0fe81f7007a 0x13622b0c1d304ed 0xaf22b1c4650526) (w 0xa5426545658596 0x11c4007456788ca 0x136c147845c88e3 0x15ae152845e8ad3)) (q (w 0xa9426e456d88c6 0x15b62b6828f09c2 0x11de23b828f0899 0x15be26d833509e5) (w 0x13f20d2c1a5060d 0x15762ae84df066a 0xf821a3c34707b5 0x40426843db87d6))) (q (q (w 0xdfc0964571891e 0x15ce1f6833886ff 0x15d6078800106ce 0xca208cc1130232) (w 0xfc41ef432984d6 0x15de08b812c87bf 0xce619d83390001 0xdba19dc16b0a81)) (q (w 0x45c258454187e2 0x15ee10f81908af3 0xe322bec14302f1 0x5ac194434b8696) (w 0xac607682b08653 0xc0a1c6c1d103fd 0x11522bfc215026a 0x11622c0c28d051e)))) (q (q (q (w 0x16062c084bf052a 0x10a22c1c53303a2 0x113a2c2c41d051e 0x3a2c3c491051e) (w 0x30c0af447788ee 0x117a061c16b011e 0xf422c4c4dd051e 0x45c17443d187ba)) (q (w 0x16361f883cc8b17 0xf861f083eb079d 0xf320b9c34b02e5 0xfb41d343cd8a82) (w 0x150611182a0874f 0x7fa1e4c3eb0791 0x66c0fb458f833e 0x164e03c825a8b23))) (q (q (w 0x9622cac1a104bd 0x87410b41f383e6 0x87620f800e842f 0x62400085730731) (w 0x4ec0a085748733 0x3ce079800e883f 0x96a116c22d0321 0x7440fb4573848a)) (q (w 0x166602784068b2f 0xfda14dc3f30535 0xfce198826f0762 0x166e0da81b10589) (w 0x7622cec54502ed 0x76613c82770082 0x167e0af854f0195 0xc1a1fdc3fb0661)))))) (q (q (q (q (q (w 0x89c11645a18592 0x168e05180c6845b 0xb2c13583bd0655 0x97e0cf825e877b) (w 0x57a289c513018d 0x81414f454f8a9e 0x169605a8512853f 0x6221fbc3f70661)) (q (w 0xd2c1ff439f873e 0xfda2d3c33102f2 0xe5c1c245a987e2 0xcc40af83ff070b) (w 0x18e06c8062872f 0x6e12c801b04b5 0x16ae0fd801703ed 0x16540d0801503fd))) (q (q (w 0x16be103829c8b5b 0xa822d8c2f10321 0xb4c19645b383ca 0xe6e1cd81888b6b) (w 0x5dc1c4c5a90711 0x7360e682768b53 0x6222dbc0b504e5 0x145c1954189873a)) (q (w 0xe761e083b28657 0x9621c4c38902e9 0x14406443b3833e 0x1442ac80c88783) (w 0xabe07682ae8a2f 0xaca082c0e70209 0x3a408d42b381da 0x3ae075814a8237)))) (q (q (q (w 0x7120a5c1830331 0x6140e14199830a 0x52607181488387 0x65a0a3c0e3028d) (w 0x39415441978306 0xa9e07282a6838b 0xca2154c0e50555 0xa4c28442ab866a)) (q (w 0x46607081188653 0xef2284c2950a2d 0xd0400043bd866a 0xd0e1a180008683) (w 0x219ec33d0001 0xd3c01a4001867e 0x1d61aa8074806b 0x3c219fc36701e1))) (q (q (w 0xdac078434f86d2 0xcc61ff833081e3 0xd5a1aac3f106b5 0xfac03a435787d6) (w 0xd461ee835080eb 0xf0a01ac3dd0069 0xfb41d0435b87da 0xcf61f7833c86cf)) (q (w 0xe6a000c3e50001 0xf541a7436987ca 0xd061dc8340869f 0xd0a0c4c3b90311) (w 0x39c0074343872a 0x3b6076800e81cf 0x3a074c0e9001d 0x11e4007436b889a))))) (q (q (q (q (w 0xe6e242800e872b 0x3a1d0c481001d 0x11f400743b9890e 0x1e00380f8801f) (w 0x3e2005c00b01f1 0x61c0e2400d801a 0x7160c382a681f3 0x3e2153c1870551)) (q (w 0xad40e240f9856a 0xa9e15a82a6838b 0xfca154c19303ed 0xd041bd43c3837e) (w 0xf7612a831287ab 0x7f40fb803d03b5 0x27c11c827887cb 0xfb60f0827687d7))) (q (q (w 0x9da1f7c08704b9 0xe8c0a543f1837a 0x4e009814a87e7 0x92a0a5c23904b1) (w 0xffe12e825900fa 0x11360ce82cd0581 0x4e0f6801303d5 0xda61b483b50511)) (q (w 0x6621dac20707e9 0x11e60f781eb005a 0xb0a23ec19304b9 0x122240c2c70366) (w 0x68c12e448581a2 0x121e11c830e8347 0xd8a28bc1bd04f5 0x41223cc479074e)))) (q (q (q (w 0x7616182c1003a 0x7622acc19d04b9 0xf6c18545b984aa 0xaf22ddc3f90617) (w 0x23c06345bd8592 0xaa60de82a88b7f 0x46a2e0c19f0581 0x149412e411b8242)) (q (w 0xe9c0e141218342 0xc6c0c841c386c6 0x149612a8520874f 0x754176803b03f5) (w 0x17160de81fa8b87 0x142a2e3c1d503f5 0x7240fb450b8392 0x86610c857a8393))) (q (q (w 0xf9210fc21f0b21 0x1f41d9457b8336 0x97a2c8c19f04ba 0x64212fc08100f2) (w 0x85c15045c983ca 0xde61bc81488b97 0x167a2e6c2f5074d 0xeb41e9459f811e)) (q (w 0x9c6055827087a7 0x39e00c807d01cd 0x123a2e7c1a104b9 0x2c41a145d1837e) (w 0x2c23445d3815a 0x76a2eac007001a 0x91c2c941db83c2 0x175e29c85c88b27))))))) (q (q (q (q (q (q (w 0x11dc2d68015047e 0x15240cf81ff0072 0x97e299858104be 0x16aa2cbc5d70b2d) (w 0x16042ca823f0bae 0x8fc13b45958a66 0x16040f985330322 0x8842998191047e)) (q (w 0x11da10dc5810436 0x9dc299422180f2 0xb9c18583ce8b57 0xc2e11c8451022e) (w 0x86c2c0805f03f5 0x68403081f8879f 0x14cc12385aa8b5b 0x16ac1e784768b57))) (q (q (w 0xf3e10d85810b5a 0x16ae0d0806103f9 0x86c2d5859308ed 0x160429983cf03a6) (w 0x16ac23b824704f2 0x16041e781d30436 0x542ca421b8a66 0x6440f285c2879f)) (q (w 0x16040d0819b08ee 0x5401d84768b27 0xbb42c9859703fe 0x91c122823f0562) (w 0x14cc2c085830a42 0x14c629884768077 0x16221e7c1ff079e 0x9142b684630616)))) (q (q (q (w 0xee29982b90076 0x9640d0822104b5 0x14cc2c0856104f2 0xc0201dc03b0443) (w 0x4ac1b6830b87ae 0x87c07d8461026a 0x12c2a581910b36 0x15240ff825f0402)) (q (w 0x67c10d8405065e 0x8fc2c0803b08ba 0x120210dc5330442 0x74c159819101ce) (w 0x97410d8583038e 0x14cc1108245047e 0x160401d845d033e 0x964073825c8077))) (q (q (w 0x7dc10f853a8437 0x88411f85c884bf 0x14c40fd436d8a66 0x91c2c0836d0242) (w 0xf3a1b6c5330442 0x91c2c0836d0336 0x138a1b6c5330442 0xe140af816b065a)) (q (w 0x12940a1831107c6 0x14b42c284e10472 0x161c043824708ee 0x15a42b681b504ba) (w 0x6440cd821b0b36 0x16040e9823f038e 0x884122803b051e 0x4841b685830a66))))) (q (q (q (q (w 0x16041b681d308ee 0xee2998221048e 0xc4a0e3c1db03f9 0x55418941db848a) (w 0x3ac1894221848a 0x412110c2450442 0x41616082c70216 0xdb6252811709b9)) (q (w 0xb1a08dc11b05d9 0x64c15f43cf833e 0x11de0ce819087c7 0x1022296c19f0209) (w 0xf7c1874531826a 0x49e1ba81268a67 0x97229dc14302b9 0xad42ba454b833e))) (q (q (w 0x6cc12e4569830e 0x62c29c857a8367 0x15ee08084da8adb 0x15d22c0c2010b41) (w 0xbb2021c043008a 0x174202404583c6 0x13c205457580a6 0x4b22c1c57508aa)) (q (w 0x17428a458586e6 0x154608085508b0f 0x10ea2bdc57b0921 0x162625084550146) (w 0x12b423080a30889 0x165610381ec8b27 0x11b20b9c1730661 0x165e006800b000e)))) (q (q (q (w 0x34003800b06d5 0x16b615682c68b43 0xef22e1c22d060d 0x6fc0f543bd842a) (w 0x8a4117819083d7 0x8be0c782348453 0x18602f806106d5 0x9dc13c80410171)) (q (w 0x176611682a08baf 0x168216bc2d70659 0x115a16bc2d7063a 0x6fc13945db837e) (w 0x8c611881908bbb 0x16c22efc11705cd 0x16820cec19d062e 0xb1c08582f30632))) (q (q (w 0x42e156819d0a22 0x676152851f07f5 0x8da163c26b0839 0x118a288c18d031e) (w 0x174246410b8216 0x16de14985b68a3f 0x14ba1e0c2950781 0x3942b4452f8526)) (q (w 0x16be19b85ae8ad3 0xc920e1c1850385 0xa342ca43258666 0x16be14685ae8b2b) (w 0x2e21e1c2910785 0xaea002c003000a 0x74413d45e1854a 0xb0c24082e08bc7)))))) (q (q (q (q (q (w 0x116406e840485c3 0x179e103820b0bcb 0x13fa026c04d00d5 0xee22f4c4f10596) (w 0xee6003800b001a 0x9a2f5c1bf05d5 0x79c02440278372 0x6e606884348093)) (q (w 0x1c005800d01d9 0x17b6122801a83cf 0xcb2046c08d0685 0x4d420245ef836a) (w 0x17ce0a1815e8be3 0x340058007001d 0x130c080848c8beb 0xcb416a85cc8bef))) (q (q (w 0x1736051843c85ab 0xc322fcc0c90a5e 0x50c15285df07c2 0x17ee1ed835e87c3) (w 0x125a2e6c0b50b99 0x151a2fec489022e 0x151e005800d000e 0x10d22ffc33507e9)) (q (w 0x1152300c0ab016a 0x10e2301c2910526 0x1c1ca4605814a 0x108a1cac00b001a) (w 0x36c216460781b6 0x13c080853e8c13 0x10242548451011e 0x6f4174460b8846)))) (q (q (q (w 0x49e09383308c1b 0x9e2307c225060d 0x6c42804611848a 0x184e05185be8a03) (w 0x96a30ac05d0195 0x13c064407b80f6 0x99c14f4617816a 0x18661e280f8853f)) (q (w 0x171230dc04b03f9 0xf4417345c58096 0x187e05883388c3b 0x332034c04300d1) (w 0xce2066c1770a8a 0xa0c13846218126 0xe260a183888c47 0x154a312c17d067d))) (q (q (w 0x3f40ae46278506 0x3040b1416982d2 0x2b430f4629825a 0x187e0488620815b) (w 0x45407f80fd083d 0x45c0b941158222 0x7160e2830c82e7 0x712310c33f06b6)) (q (w 0x1541a041c5878a 0x14ac09443c580b2 0xbb401f827a8c57 0x8ae1158230807f) (w 0x1aa118c05d0a5d 0xb640c840218042 0xb662f782a080d7 0xba22c5c1bf0b15))))) (q (q (q (q (w 0xc6c2e545c58b8a 0x5261ea81488b97 0x2da1eac2cf0c1d 0x4b2000c00106b2) (w 0x52205bc0cb0a56 0x100a0a4c0e300e6 0x147c2274359809e 0xa1c142839e8a3f)) (q (w 0x161c2c48512850b 0xec40ee82728c5b 0xec614083f70aa6 0x13e2317c0b50911) (w 0xdfc0b145798af2 0x1c00683a086ff 0x12e428d40078016 0x1782005c47f09ce))) (q (q (w 0x33c221400d8202 0x13d416a84f88743 0x117c30b84128a37 0x17c423046178956) (w 0x12b408b84f48be3 0x128402e84508c63 0x14c629884ac8c67 0x100a31ac0a30781)) (q (w 0x164c09a84090146 0x185e30b84d28807 0x18de26c80b50961 0x102231cc1930589) (w 0x344206463b809e 0x18fe06885828c7b 0x104208dc1d10235 0x2d4204464181a2)))) (q (q (q (w 0x32c063804f081a 0xecc12a83fe8c87 0xb2c1954645833e 0xc8417c85b88c8f) (w 0x19260dd81908b73 0x192e21c80a50945 0x10222bfc2cb0afd 0xca421e464d81ae)) (q (w 0x14f4094443d8b46 0x9e08680268a7b 0x7aa024c1230091 0xa2c31141eb8522) (w 0xa3e14785a28517 0x15fa146c28d053d 0x38c08a429f8666 0x100e20185f0822b))) (q (q (w 0x161a20fc0e3083d 0xcd4146457f852a 0xa4614885dc851b 0x1442117c18d045d) (w 0xc8619082a10a4a 0x45c31881350825 0x84e10981888a4b 0x84a1f7c19307dd)) (q (w 0x14dc22f420f841e 0x18042e684568427 0x12842d284bc8a6f 0x171e02f85c68b0f) (w 0x6422eec24104b5 0x78c0fb462385ea 0x20418943e587ca 0x172c01d407f80fe)))))))) (q (q (q (q (q (q (q (w 0xec2d981908103 0x115c14a84bc8c9f 0xc5c10b46038c06 0x107414a84248ca3) (w 0x1344149845c8ca7 0xdac14a84708cab 0x75e0eb827688e3 0x195e26a829308c1)) (q (w 0x107232cc03d03f9 0xea32dc4270526 0x7cc13b465d8542 0x197e10b823f03e7) (w 0x16cc17d80f70b71 0x73c13b40f78076 0x118c14a84c8839f 0x86c07683ce85f7))) (q (q (w 0xf410dc19f0b22 0xa54228459183fa 0x73c0ec45b98942 0x75e0eb81d8839f) (w 0xa5622782950919 0x193a1f6c3ed03b1 0x17bc0c8418b8316 0x8b407b818b8316)) (q (w 0x197401d83ed047e 0x75c03c847081ef 0x6c12d81cd04f2 0x5ac06d8652839b) (w 0xdf2116c2950076 0x14e404385f30a66 0x50c2b385b1045a 0x8e40c582fb052a)))) (q (q (q (w 0x3dc32e81cd047e 0x197c32e40f78b72 0x123a07bc03b01ee 0x196a0c5c44f0526) (w 0x62c01d816b01b6 0x3dc32286028317 0xf642868326845b 0x62c100832f05fe)) (q (w 0x158c11686550596 0xec32e82230cae 0x180c04080f70c06 0xfb4150408181ee) (w 0x3de04082450076 0x91407b81f30541 0x73207bc03b0102 0x3dc04082450a42))) (q (q (w 0xec328865c81ef 0xee04080f70c06 0x2060c7824303b1 0x5e00b801504b9) (w 0x169428a80510819 0x3de01d85870076 0xa6a0c5c03b07f9 0x4042c2418f8076)) (q (w 0xec2a941cd8076 0x12f410384d483e7 0x13341188458845b 0xa4e01d834c8487) (w 0xa5601d8383018d 0x81e22a820708c1 0x131a14dc54502f1 0x13d217dc4cb0666))))) (q (q (q (q (w 0x262197c4f90666 0xcd4265434d819e 0xcd41dc4383897e 0xccc23043d98a8e) (w 0xcd426e43ed88ca 0x13321fec1170af2 0x13ba238c4d9066a 0x1062279c4f30666)) (q (w 0x101a286c3330416 0xdca29cc4110202 0x40424c43738076 0xec1fc454589de) (w 0x154e2ed845e87f3 0x32a063c03b018d 0xec06440cb8076 0x31601d80c48193))) (q (q (w 0x9ba139c03b04e5 0xec14e426f8076 0x9d601d8274853b 0x7ba0f6c03b03d9) (w 0xec0f841ef8076 0x145601d851483e3 0x168a29fc03b0a7d 0xec1cb45638076)) (q (w 0x147601d851c872f 0xfda198c03b0661 0xec1fd43f78076 0x4e01d801287f7) (w 0x144a2b3c03b0b4d 0xec23c45138076 0xfd601d83f488f3 0x672138c03b04e1)))) (q (q (q (w 0xec2dd419d8076 0xef601d83bc8b0b 0x17e22c3c03b0b7d 0xec30545a38076) (w 0x16e601d86128b4f 0x5ca2ddc03b0bfd 0xec06641738076 0x16fe01d8626819b)) (q (w 0x1542093c03b024d 0xec1d845518076 0x16a601d85a88763 0xe222cfc03b0b3d) (w 0xec19243898076 0x176e01d8616864b 0x191a29ec03b0a79 0xec05b45ef8076))) (q (q (w 0x10f601d843c816f 0xcaa2f9c03b0c85 0xec316432b8076 0xed601d83b48bf3) (w 0x18522d2c03b0b49 0xb5427d403b8076 0x35422345ff866e 0x169e2d384888c07)) (q (w 0x31e06383290c09 0x86a302c0510195 0xfbc0f74017802e 0x98c134839e8437) (w 0xfbe02f81fc84c7 0x9ec11f81e30321 0x14bc04f84d704f2 0x834185460b8192)))))) (q (q (q (q (q (w 0xc2e02e81ee841b 0x184e10182810539 0xb7a30ac55703dd 0x28c06441b38366) (w 0x185e31580ca85bf 0xcc2313c09f0189 0x4540b0462b86ca 0x190e08a812a8c5b)) (q (w 0x1412323c1170acd 0x17fc27f4505826a 0x71c0ff45ff866a 0xc2e0c9830a838f) (w 0x32216bc2d708c9 0x1812327c3af06ca 0x12230ac0510c2a 0x1260fd806d006e))) (q (q (w 0x58a2d9c5b3074d 0x8fc0c846518286 0x195618282a08ca7 0xf060f685570781) (w 0x6f404f864f03d9 0x7b22abc27704f2 0xd841d582a10402 0x322327c1bf0192)) (q (w 0x31c2514657809e 0xd1c1fd40c7887a 0x62c1a480c8868f 0xfda32dc05d087b) (w 0xeac1fd45338a66 0x197e16783068cbb 0x9ca330c3d107f5 0x5ac28e42738506)))) (q (q (q (w 0x101c31a84368a3b 0x18d606e80d5089e 0x4ac09685250a61 0x93c01683988cc7) (w 0xec413885b700e2 0xd240648011073a 0x6bc05185130316 0xf02008c1f3031e)) (q (w 0x2ac139402d80a2 0x37402784148157 0x774005424f88c2 0x26c01a81af04ca) (w 0xd5c0be8067083e 0xd8402180cd0c2e 0x50407e811506be 0xa5407f85630276))) (q (q (w 0x164c0b5808f0186 0x11fc25c8499095a 0x13f4222846109ce 0x37420a80d5049e) (w 0x2e26f80db085e 0x12b201ac66105d5 0x159a021c4d5016a 0x35c01340678286)) (q (w 0xdc013c60f00da 0xde0fe81a103f6 0x9c0f181230909 0xdc0fe81a103f6) (w 0xde164832c804f 0xf242b282bd09fe 0x126c080819307f2 0x67c278802709f6))))) (q (q (q (q (w 0xa84270406d83fa 0x9c27d806d066e 0x18ac2974027844a 0x3ec240860a80db) (w 0xdd41b284f1025a 0x118c02e8331039a 0x26e17182b3022e 0x3fc20f81c105d1)) (q (w 0x5e4096817d01fa 0x150c2c6854d02ee 0x28c064835d06c2 0x13a425d80d5088e) (w 0x138408b846300ba 0x26e24d809b0bfe 0xa8406e82f1046d 0x13ec19984ff05b2))) (q (q (w 0xd240c582ef03d2 0x35422380a30192 0x26c27b846300ba 0x28c06784468137) (w 0x23c1b284310192 0x13842ff857f0662 0x118c02e849b0136 0x13c06c84168137)) (q (w 0x28c2dc80c90862 0xd9424d84af08c6 0x13da066c6030662 0xd6c07c82ef0bbe) (w 0x4540bb817d067e 0x58409d810101fa 0xb5427f816b02be 0x23c24184e90976)))) (q (q (q (w 0xd742c685430146 0x10c42dc835f068a 0x111c24d846301b6 0x172c27f40d981aa) (w 0x33406c84fb0666 0x336257809b0992 0x3662ff803705fd 0x34421885b9088d)) (q (w 0x36410a841701ae 0xa4c1eb849b08c6 0x3662ff833106ca 0xaf419281ab032d) (w 0x13c42f483a50202 0x32402a854b0686 0x28c04380910126 0x118c24184bb051e))) (q (q (w 0xf2419883650992 0x10c2091c4ff07f2 0x48c22382ab019e 0x26c24d80d909fe) (w 0x13ec14983e7095e 0x36606684e10bfe 0x12c0278027082d 0x12bc04d84c908c6)) (q (w 0x4841cd402781b2 0x91c10c827b03a6 0x2d426b8279047e 0x9c21e8463013e) (w 0x33427085ff01b2 0x12bc231809b0992 0xfe0e8803e804f 0x14f204dc08f0b49))))))) (q (q (q (q (q (q (w 0x1740f840cd809e 0x48e027853e81b3 0x506230833708b1 0x92a0bbc3470605) (w 0x75415941a184aa 0x48a0d7c3cf0b1e 0x12920e0c40f0a06 0x7ee2bc83fd066a)) (q (w 0x7f210ac2d50705 0xee20f0c1ff03c2 0x1062125c0070666 0x332127c40f066a) (w 0x1ac2e142658146 0x9c611f827880d7 0x75a0e7c561039d 0xcdc10641d78ac2))) (q (q (w 0x9ce19985ee841b 0x16aa155c3370769 0x37422c42eb8a4e 0x4b217fc05d0aea) (w 0x1672192c2e9079a 0x2a1a3c2df0146 0x28c258400b8a1a 0xd5e2c983330892)) (q (w 0xe0e20c83330829 0xe6e22483330889 0xe9625683330961 0xe601c803d04f5) (w 0xf6213808f091d 0x9604e80d70049 0x128204ec08f0075 0xed622a84bd016a)))) (q (q (q (w 0xee62d1864b0191 0x1244214808f0a25 0xff610481f28783 0xef2008c2830021) (w 0x1074230840502d6 0x116422e844f08ca 0x8ac0d88234877b 0x7b20d8c30705ea)) (q (w 0x8d6172822b87a6 0x87a1e9c0d70819 0x87e0cd82190cb2 0x10e220bc1bf03d9) (w 0x192a052c0a50c02 0x45c2d444198b9a 0x10f6317848e8863 0x1522223c13509f9))) (q (q (w 0xb92231c1210b22 0xa9425441dd83ba 0x45c29442e58956 0xbc0ca83988907) (w 0x6a411e823b0bd6 0xa9414881f103ba 0xeac0df84170786 0x62c1ce83fb07a2)) (q (w 0x10540278460832b 0x77610c83e48353 0x64211ec3350a35 0x9040f0c19f03c2) (w 0x7c02642918766 0x161c0b5854e803f 0x23c091404d811e 0x153432182648733))))) (q (q (q (q (w 0x46a1d5c2df06c2 0xf442e2403f807e 0xe7a08dc3fb0a2a 0x63c1fa827f040a) (w 0x62c1df861304c6 0xf0e28b859484c7 0x2bc289807104e9 0x87a038c18b073a)) (q (w 0x67c231418d831a 0x7aa111c223043f 0xc5c2ec41eb8cba 0xa940df823487a3) (w 0x9c21382ef085a 0x144215820107a2 0xa841198401083a 0x155a11ac541084a))) (q (q (w 0x10740288235047e 0x10042a084250402 0x8d62ec82a10466 0x96c00d80790439) (w 0x89c11f827103ae 0x10b20ebc2a10bb2 0x294028864f05de 0x88c21280d5083a)) (q (w 0xa841198401084e 0x1812052c23503ae 0x2620ebc0510436 0xffc03e827b000a) (w 0x64c0de825d04b2 0x10740518509005a 0x37420d84010a22 0x804052842501aa)))) (q (q (q (w 0x172c1508423062a 0x109c2d2841c800b 0x152c1d98087047e 0x10bc1998423042e) (w 0xb60028433014a 0x86e05280dd0a21 0x8a420081d70839 0x62c1b283ad0436)) (q (w 0x1421983330662 0x10bc01684250402 0x4d4200402d814a 0xa4c1eb830301ba) (w 0x804016842b0596 0x10cc052842f0666 0x9a002c2a1000a 0xa041b1402d8b5a))) (q (q (w 0xc5401340a584fe 0x10cc16a842e8437 0x14ca10ec335066e 0x88e0a1806707d6) (w 0x14620380510919 0x89e23285bb08b1 0xcdc2bd81c108b1 0x12642a2837e8383)) (q (w 0x12420e0c1c10352 0x10a2114c499066e 0x45c132421d843a 0x8ce20384970912) (w 0x144c28a80a30c75 0xdb211ac51506b2 0x7ec16a8631066e 0x13c06e841283f7)))))) (q (q (q (q (q (w 0x5ac316804c84e3 0x188410d404d8146 0x3141ae83df0202 0x3f419f80ad024a) (w 0x45407f80e10222 0x17f408b84b709ca 0x45619b823c818b 0x13211ec2d509e9)) (q (w 0x16e4047835f068a 0x125c06a844308be 0x45426e84b709ca 0x12ac11e85790c12) (w 0x312026c11509ba 0xeac29f859f02ca 0x149422f8271011e 0x37421684430826))) (q (q (w 0x139424b80db01aa 0xbf419784ab096e 0x13608a84dd009a 0x3fc0a2813d0231) (w 0x3160b0815f01fa 0x4f624c83330939 0x94410780210311 0x5fc05e80bf008e)) (q (w 0xe4404280a100ea 0x594078834f0232 0x44c08b80e10b3e 0x14fc07f80fd06be) (w 0xd841a8835d06aa 0x86027808f0196 0x840ab80c50435 0x32c29f835f068a)))) (q (q (q (w 0x14c4228808f009e 0x37421184390812 0x18c41d280db01aa 0x17f4253849f03f6) (w 0x165a010c04d022e 0xbdc17a831700d6 0xd1406280270632 0x13c0b580cb06be)) (q (w 0xb5421184090af2 0x127c0fd80db01ba 0x840268117094e 0x23c30381fa8043) (w 0x13408b84890042 0x13408b84508043 0x45426e40218042 0x1360478004808f))) (q (q (w 0x3741cd82650705 0x30c27e407581aa 0xe0c09a804f085e 0x35406e807506ae) (w 0xe941f6813d01b6 0x3ac041807a810b 0x18d4244407b82aa 0x129419a84b08107)) (q (w 0x2f602783468143 0x9a05fc313004d 0x12840a180c387a2 0x10942c1816b0b3e) (w 0x123422a80db01ba 0x3162a082d50996 0xbd41ec831f0321 0xc1a075c2d505ee))))) (q (q (q (q (w 0x197c07580f1859a 0xaf41548324822b 0xdc41e483070592 0x4542b78101025a) (w 0xb542af80470042 0xb9a08cc0c5042a 0x163418b8027054a 0x15bc080812d06de)) (q (w 0x13c2af80470042 0x31416a855b049e 0xacc18285c0828b 0x13c08c8219028a) (w 0x85416a855b049e 0x46410c8317018a 0xb542ad824f009e 0x15ba08cc0c5042a))) (q (q (w 0xc6401383e1022a 0x284112855f008e 0x46416a80c5042a 0x2dc02580488143) (w 0x35c068821d011e 0xf54086856f0202 0x89417b80a107b2 0x842ad81190c1e)) (q (w 0x31410a82d50abe 0x28602e855a8093 0x3160df81db08e1 0x1ec01080a1064a) (w 0x157c08080470092 0x43615c82af05aa 0x64208ac22b05d1 0x6fc23883170a02)))) (q (q (q (w 0x12401080a1022a 0x197c10082f5008e 0x43616a810d0ade 0x954047862704f9) (w 0x35c1b2821d0ab6 0x6c40f7822f075e 0xb542af81e90326 0x4b41e682e68233)) (q (w 0x11c20a2c101054a 0x4540de81bf0232 0x197c160820105aa 0x2840a2856f059e) (w 0x8408680270566 0xb542af80470092 0xacc00e856e821b 0x842af8309028a))) (q (q (w 0x46608682d5008e 0x3ac08c8501004d 0x80408a81bf08e2 0xb5402380490042) (w 0x43407581b5021a 0xc9406280268233 0xabc2b78101028a 0x11c024807b0042)) (q (w 0x3c2023c2d50abe 0x3aa023c0470232 0x1240508047021a 0xf742ec404785aa) (w 0x1ec17b831903ce 0x195400e407b808e 0x168402e8145072a 0x12401085d50bea))))))))) (q (q (q (q (q (q (q (q (w 0x1ec1598027008e 0xc7c2ec401d85ee 0x12a200ec01d008e 0xc9410081010cbe) (w 0x128c31981bf022a 0x7a401084ab0912 0xbfa03dc01d0092 0x27400240a1852e)) (q (w 0x6f413b85d0800b 0x16342ec82e904aa 0x8424b808306ba 0x1ea041c0470092) (w 0x76401384190afa 0xd742a18255062e 0x7a400282f500d6 0x11c00e80d501b6))) (q (q (w 0x1604180210092 0x45412a81d90aa5 0x197c2e182f50402 0x1ee22f81e9059e) (w 0x115c040c081004d 0x1144035858b028a 0x163422f81e905ea 0x1174080812d06de)) (q (w 0x14227804900f6 0x2840108047003a 0x177a002c0470092 0x129200ec10101f2) (w 0x10fa023c4ad066e 0x151a024c445066e 0x1512003c007066e 0x4b40948539026a)))) (q (q (q (w 0xfb2035c0050042 0x8406e8383017a 0xe6c03dc0050aba 0x103c19b81a88107) (w 0x13ba050c141009e 0x1a05ec4db066e 0x1204169819105f2 0x70405b80fb0586)) (q (w 0x8418d80d10142 0x2de0028141063a 0x1242dc80a30535 0x504010808f016e) (w 0x11c01381430566 0xa6c16f40b7800a 0x35c02480a10146 0x8405b821d019e))) (q (q (w 0x11c01381430282 0x16ca05bc315000a 0x8ca05bc0b705b2 0x1424c8407026a) (w 0x31406a8436818b 0x2dc002822901ba 0x1d205bc0b7089e 0x15741f683a50042)) (q (w 0x195a03ac0b7000a 0xe0c027806b0a56 0xae4042816f01ba 0x15741f683a50042) (w 0xb9a035c0b7000a 0xcfc2c6835b01f2 0x5ec23f84e706ba 0x100c1cd81350cae))))) (q (q (q (q (w 0x8406e80d50706 0xfb408383a5065e 0x47c05b80050aba 0x354041406b80d6) (w 0xe942ae807500d6 0x72035c0b7000a 0x153419f812d06b6 0xd8423f84e70b1a)) (q (w 0x5ec098813506ba 0xd5c02780cd0cae 0xe0c1cd83ed00f6 0x92c08e80dd01aa) (w 0xcbc09e855d0042 0x9c18c80b7074a 0xe0a00ec06b000a 0xd2432b806b81ba))) (q (q (w 0x841ab81790716 0x741d281430aba 0xfb400280b7027a 0x157406a8005016e) (w 0x16e2002c005016e 0xad422d830d0bf6 0xb642d8401d8286 0x169a010c31b000a)) (q (w 0x4fc0ba40758a62 0x5ac223407b82f6 0xe0c04782950732 0x354177813d06ae) (w 0xfb2041c00501ba 0xccc217408585de 0x31621982ef016f 0x8400280850106)))) (q (q (q (w 0x1401080c4819b 0x3ae1778004818b 0x5e4088801d0c41 0x158c1ae854307be) (w 0x50c06a839b06ae 0xfb4156808f004e 0x40427983a505c2 0x3ac09e80c501fa)) (q (w 0x53406680fb01be 0x76002802105c6 0x1400e82f30495 0x8da00ec0eb0042) (w 0x264081859b03ca 0x31612e825900fa 0x8404280fb0105 0x2c30a4083800a))) (q (q (w 0x1940c9819f05f6 0xc8432280c48017 0xa5c00585ad0542 0x7404282ef01ea) (w 0x20c03280050042 0x140108085011e 0x7605b84328017 0x4f400e800b00d5)) (q (w 0x2e010800505de 0x4d41af833b09f9 0x13c1cc808f0196 0x40406e838307da) (w 0x2c010813d09e6 0x1401082ef003a 0xb6c003400b81b6 0xa8c02282f30322)))))) (q (q (q (q (q (w 0xf7c0bc830d021e 0x9c1ae81430a86 0xc5418d80a305be 0x5040508049063a) (w 0x140058229008e 0xb5419680cf01ae 0x761788004800f 0xcb400e82d1074d)) (q (w 0x9c0a5830e803b 0xf7c15e8193062a 0x58c1c0837d0796 0x1c10e8141011e) (w 0x8a400e80bd0202 0xcb4164800b05aa 0x11c18a80270286 0x1e00582d50452))) (q (q (w 0x2c00382ef0ab9 0x1e3158005800a 0x1452005c0050661 0x1432d401d800a) (w 0x11e00281768043 0x126002826b0a39 0x9a035c2c708c9 0xab40134083848a)) (q (w 0x28618482b2810b 0x9a05bc241004d 0x1418040bd8492 0x336002829c818b) (w 0x63a075c3090561 0x141cb40f1800a 0x3e618b802681eb 0xfe2081c0050525)))) (q (q (q (w 0x141fb410d800a 0x466002818a822b 0x144a08ec00507f5 0x8840134129800a) (w 0x4f600283f48263 0x161209fc0050339 0x17b40134141800a 0x52e00281f2828b)) (q (w 0x5ca0a6c611004d 0x141934155800a 0x57e00285be82af 0x1542093c005024d) (w 0x142bf4165800a 0x5ce00283b082df 0xcaa0bac0050711 0x142fc4177800a))) (q (q (w 0x5fe00285a482f3 0x73203fc07f004d 0x148c0134189800a 0x3de00280f68317) (w 0xdca0c7c0050c25 0x14033419d800a 0x26e002809a80cf 0x4201ac0050069)) (q (w 0xc240d04011800a 0x6860028532833f 0x9a0d7c309035d 0x1432341b18632) (w 0x1b6002806c837f 0x10c20e0c0050781 0x140ca41cd800a 0x76e00283fc832b))))) (q (q (q (q (w 0x9a0f2c00504c5 0x15cc01341e78522 0x9e2ee802683e7 0x1c208dc0050235) (w 0x140f54071800a 0x7ee002865c83d7 0x8d2107c0050445 0x160c3314005800a)) (q (w 0x474152861c842b 0x12ac09f84a8843b 0x116428c80c4827f 0x15ac2ef422188c2) (w 0x1122111c45d08be 0x132114c4e30516 0xb2c2f0404d81b6 0x12a400684888457))) (q (q (w 0x34421b400d8956 0x8ce0a181be845f 0x47211ac09f0251 0x13c0b2411d8796) (w 0x8a611484d8846f 0x1224247806d089d 0x4c403f814c847b 0x11a403c81f280ff)) (q (w 0x62c13c8041028a 0x4d411b40418106 0x6340e5825e80f3 0x17c29381f88263) (w 0x516027801c80bf 0x62e0d7859b03cd 0x17ca0c6c61b0039 0x4d40914007800e)))) (q (q (q (w 0xbbc10d82dc8247 0x3cc0c880230376 0x87c1f781c90132 0x95c03e852705d6) (w 0x7d43244023816e 0xbbc176804505ba 0x11607480f301da 0x3ce09580c50a89)) (q (w 0xdd4079801d0be1 0x3ce081800b07ae 0x103426a85710245 0x804079412388ae) (w 0x1140ea813103ee 0x412022c04b016e 0x6dc2e44085810a 0x1f404380450a0e))) (q (q (w 0x25c0428023016e 0x11b2022c21b04ae 0x7541b5847502fe 0x21c04b804503fe) (w 0x48a022c25700fa 0x86c1de807502fe 0x640168023010e 0x48405b82570432)) (q (w 0x6603e80450132 0x64011c07d033d 0xb62f882208033 0xbb201cc0390719) (w 0x5401c80e901da 0x1f400c838d03a2 0x32c1b5401984ae 0x1f4043804b002a))))))) (q (q (q (q (q (q (w 0x4641a481ff0073 0xdc232404584ae 0x17c422e829f008e 0x101422c84610a32) (w 0x104c152814080eb 0x6a4065408580f2 0x3a60a28410812f 0x3a404285990039)) (q (w 0xd2403a8085812e 0x14b4081811907ae 0x97c022800300be 0x8fc12b8239010e) (w 0x11600c80830142 0xd2411c80870109 0x74c07383cf0232 0x20c00c80a1008a))) (q (q (w 0x17c10c818c80bf 0x17e11f8257010e 0x4641a4803903f9 0x8fc12b805f0a4e) (w 0x50201cc04503a6 0xf3c01c845d0ad6 0x28402281d301ce 0xe600c82390106)) (q (w 0x1f41b58015038d 0x11600c803904ae 0x9bc14180cf0869 0x115c11c81ff037a) (w 0x116412b8119073a 0x11400180990072 0x17c40b2404580fa 0x1f4022804b00c2)))) (q (q (q (w 0xdaa022c44f08ba 0x2dc09882190242 0x95c03e8045033e 0x166c0f040458072) (w 0x95c23180e7002e 0x53c0b88378802f 0x5840b18073014a 0xe741c2827504de)) (q (w 0xa8c08c800b006a 0x6f40d381b50b82 0x62c2c781e101f6 0x1164229845b0472) (w 0x4aa02fc0b708ae 0x11a030c0fb033a 0x17c403082c50592 0x118400b805f0096))) (q (q (w 0x21c05b82190a4e 0x6422f844f0072 0x11412b84630402 0x5e01c807d033e) (w 0x63200cc0390045 0x149c0034023810e 0xe40438023016e 0x5e12b8019002e)) (q (w 0x5c00a80630131 0x95410b401580fa 0x5c12b801503fa 0xc06d8098802b) (w 0x5600b807d002a 0x194200bc2290961 0x117422784510202 0x1e0868345000e))))) (q (q (q (q (w 0x1892001c0030699 0x29c0aa833902f6 0x3fc11981430152 0x28c0e0401981fa) (w 0x8e06880d7087e 0x152a01cc1fb01b1 0xe200ac3b3002a 0x5425981850306)) (q (w 0x47415f403988a6 0x60c01c84b50202 0x32201cc48b030e 0x232022c0570166) (w 0x109202bc0390112 0x64202fc40b01ae 0x18607c82f10ab2 0xe4010802f0c3d))) (q (q (w 0x11430f80a480c7 0x4f40788349040a 0x7aa039c0390232 0xe414c80a50356) (w 0xcf410283f280eb 0xeb404981ed03e2 0x1f601c8119003a 0x1a2042c5270b8d)) (q (w 0x96a00fc039003e 0xe41a04069812a 0x23601c83428113 0xd8a04bc03906d1) (w 0xe41cf40998072 0x2a601c8338814f 0x11e205bc0390679 0xe42e940e78072)))) (q (q (q (w 0x3b601c83c481d3 0x107a079c0390c3d 0xe405640ff8072 0x41601c8284815b) (w 0x522000c0390001 0xe4008411d8072 0x48601c81948023 0x292091c03903c9)) (q (w 0xe400c40a58072 0xe611a814c8033 0x1022001c0090005 0x195c2cc84130466) (w 0x2608c83490192 0x1592098c2af00fd 0x34c2c1414188fa 0x132c0b5842481a7))) (q (q (w 0x526067843a828b 0x4a402d80af0119 0x124c0918057003a 0x4641a4804508ce) (w 0x7b40ef814a80af 0x60e08c83ad0406 0x3c604c826101e1 0x3cc03982610131)) (q (w 0x26608c8349008a 0x9cc164860f08c1 0x18e40f7418582ee 0x46402383ad0592) (w 0x15a40a1830c808f 0x2de05b83a2830f 0x4040a0808702c1 0x62e29b81748283)))))) (q (q (q (q (q (w 0x158c00780030885 0x63600d8087012a 0x50c0d0823904b6 0x86c08c83490956) (w 0x3a0cac45f092e 0x96c00d80950006 0x3cc0b4833e8007 0x5d403d802b02fa)) (q (w 0xa3c16f80a300ce 0x11ec25583a10286 0xd9422f849709ca 0x13e4005834b070a) (w 0x8e40d0400f832a 0x1fc06b85da8037 0xabc00781190692 0x5fc0c7809880f7))) (q (q (w 0x2e20bec1030776 0x5340e78003012a 0x5f4269808303e6 0x11ec1338015098a) (w 0x13e422f849709ca 0x12ac03d800f032a 0xaac00a84c48007 0x17d2001c07b0006)) (q (w 0x80432f82f70362 0x25603d800f027a 0x134c041818d03e5 0x99c00a84c502fa) (w 0xd2400184f5012a 0x125c272847b0232 0x3c0ca84f908be 0x5da001c4ab00f6)))) (q (q (q (w 0x5ac09e800f8b02 0x12ac04d845e80f7 0x134c24b8003085a 0x50c0478162812b) (w 0xe14255807f08be 0x13b408080950016 0x10b424b8015055e 0x27422f40958006)) (q (w 0x10b424b81190692 0xe04a84c50006 0xd204ac0af0251 0x1332017c02f0062) (w 0x84409e40318a1e 0x38406f812c8137 0xa9c04683c6813b 0x1860438060815f))) (q (q (w 0x12c4244828d0131 0x4641df818f094e 0x8205cc4a50133 0x3b41bd40df816a) (w 0x544037812d828e 0xd941d681d6827b 0x194a0a3c00b0232 0x28417a81d9089a)) (q (w 0x51e10481468143 0x5320bbc08703e5 0x24c065417d813e 0x32c0698178831b) (w 0x1762065c1190692 0x133c19f40818102 0x642069c0b5015a 0x188a0bcc5270aaa))))) (q (q (q (q (w 0x65607c81dd0336 0x1044285802702f1 0x5dc094419b810e 0x16e02d818c8343) (w 0x6f406cc47d01b1 0x134065418d84f6 0x4641a486348197 0x32e065848d0912)) (q (w 0x194194863d018d 0x3de08c834901ee 0x69e07b816f0941 0x174118863d0771) (w 0x4641a48243028e 0x177c07686188353 0x12f423784c500da 0x18406582b90352))) (q (q (w 0x69c08a858d0122 0x128c05c84a080c3 0x32c0d3806108d6 0x35c02840618436) (w 0x122402b806d0842 0x146248848f091a 0x97202bc0cb00c2 0x37c266822d0616)) (q (w 0xb540438119075a 0x1094008814880c3 0x12f426084bf08de 0x32c07b808f00c2) (w 0x37e06b842280c3 0x181404684090246 0x11423584a7012a 0x67a07bc1190692)))) (q (q (q (w 0x96c0d1802500ee 0x23c21185590b6a 0x128402d80f7010e 0x32c03084a50946) (w 0x9602b81190692 0xac04482330389 0x2d4036806701c2 0x50c08683db0572)) (q (w 0xf4a015c0930122 0x133425e803d028e 0x15c06581a70056 0x2a405280f08057) (w 0x16c02280b9012a 0x128c250828d031e 0x129c23584b1094a 0xeec1a480250056))) (q (q (w 0x14406581030232 0x94c14440258196 0x47c09b82ab0b5e 0x5542bb853501fa) (w 0xedc1bb807d0332 0x3a405680b10752 0x274010818305be 0x27c0c6402b80ba)) (q (w 0x21c08c83ad0042 0x8fc23b4045804a 0x5ba028c25b04ba 0x3b40e24045808a) (w 0x4641a480c90466 0x15e0a1810d07b6 0x109402b80cf0b11 0x128415c8091011e)))))))) (q (q (q (q (q (q (q (w 0x51202bc04508de 0x4a407a8589019e 0x114250814300ae 0xe40128177008b) (w 0x96a01cc025008a 0x12940a18045890e 0xae40a1802a80af 0xdd408183bb04da)) (q (w 0x4641a4805b0016 0x1934211402b828e 0x23c02b81470056 0x9406580870122) (w 0x960b7810d07b6 0x12840a180870089 0x4a431f85888057 0xf6c012802b003a))) (q (q (w 0x86c01c4025821a 0xb7c1174025804a 0x12340a384070a3e 0x124424481190692) (w 0x9600a80250196 0x1252001c00309b9 0x9401cc117043a 0x141432040458006)) (q (w 0x28c2a281010882 0x1140a182330c52 0x4341a28003022e 0x116012800b06ea) (w 0x3fa02bc60d04f5 0x1fa02dc133025e 0x17601282af008a 0x5fc0df813d0399)))) (q (q (q (w 0x10f42478467047a 0x18602e80450006 0x133c314805900b5 0x10c24181010312) (w 0x45c1f480b50162 0x2c1ba810d068a 0xadc08480fe80ef 0x60405d801702ae)) (q (w 0x49c1c98239023e 0x154076821b017e 0x4e409d815b02b2 0x324048809301c6) (w 0x1dc09481bf039a 0x4641f38349073a 0x9415780610206 0x1740228003022e))) (q (q (w 0xea40cc80d8802f 0xac04e818301d2 0xeb404380c10126 0xdd408683db0232) (w 0x58a015c0b10016 0xaa022c16f0bee 0xfc022826d05c6 0xd140a1801701d6)) (q (w 0x17a015c025021a 0x23c01580210cae 0xd2400b803f008a 0x3ac08683450232) (w 0xf2015c143004a 0x1e40b1840d01ae 0x2d41f480430ae2 0x50c012810d068a))))) (q (q (q (q (w 0x41c0d9832c807b 0x21c012832302da 0x440c04045811e 0x17627584d90023) (w 0x11402e8169030d 0x14ec1c3838f02a6 0x38408881250152 0x19c048809300aa)) (q (w 0xf409480c902ea 0x4641a481430056 0xae08683db068a 0xf60b8805b0a51) (w 0x18da022c17d0341 0xa9c0b382bb006e 0x4cc1e3815d01a6 0x59407481710222))) (q (q (w 0xd1406080930312 0x15c41f4810d0792 0xde05a8473004a 0x740b180590079) (w 0x10c2b884cf006e 0xd1405a80b107d2 0x940058375021a 0xf607280ae806f)) (q (w 0x86c15d82cb0995 0xf2426184c70bee 0xf8a021c021021a 0x10c0cd825d0202) (w 0x24c0258055007a 0x4a406480870122 0xac02280370cae 0x4641a4801705c6)))) (q (q (q (w 0xae012810d0792 0x1e4011c023081d 0xac01284db09be 0x123428f83c28057) (w 0xde04f843d007e 0x23201ec2670135 0xf405381c300e2 0x5e4126831b093a)) (q (w 0x142c01f848f02e6 0x101c025805900aa 0x8432b80c9091a 0x4641a483ad006e) (w 0x124c01282e301d6 0x10f201bc49908ce 0x3e40bc403d8082 0x123402585990a16))) (q (q (w 0x104247802100da 0x5c2488037007a 0x15c2b840178056 0x50c04f80b50c52) (w 0x4341a281170466 0x4542c6800b06ea 0x624268402b804a 0xde04f80c1029a)) (q (w 0x2d401b80570be5 0x4641a48117013e 0xac01281150b1a 0x64c2de81a4807b) (w 0x21c12e85cf004e 0x4a40ad84110816 0xf40df80210cae 0x4341e481190692)))))) (q (q (q (q (q (w 0xed201ec02b004a 0x4641a4803b00fe 0x45c01580b5006e 0x89408d403b804a) (w 0x45c05a80370076 0xaf201bc02b004a 0x42400884d108fa 0xe3c08f813701de)) (q (w 0x3cc093807f06ee 0x4ec0ad808700aa 0x73409480c901c6 0xf40328037037e) (w 0x4341a483c90056 0x9415782fd0232 0x15c21e4011822e 0x4542c68117013e))) (q (q (w 0x940088038806f 0xde00880368073 0x1bc0a8812d0191 0x6fc0e681290692) (w 0x119c01c80370232 0x4600b80030022 0x4600882ef002d 0xbbc248802b0005)) (q (w 0xc200bc0170022 0x4404f8017029a 0xd2432b8022802f 0x4600b80110232) (w 0x11ac250821b0131 0x2dc0cb40178946 0x12c2011c0930122 0x3411582c9065a)))) (q (q (q (w 0x40408683c90956 0xae01284a90912 0x1e4204808f01bd 0x12b424480250952) (w 0x53c08e40318022 0x58402c8055006f 0xe6094801d02c6 0x12a4080802b0062)) (q (w 0x9408683450912 0x97a015c011095a 0xb240f182bd0326 0x8642b683070322) (w 0xabc03f80168077 0x1fc013803a807b 0xabc2528087007a 0x1224080810d0792))) (q (q (w 0x4401580250952 0x122425481010072 0x94008810d068a 0xde01b81608073) (w 0x183c01180b30011 0xee244846b03d2 0x1cc0908299082d 0x129c01d84a10c66)) (q (w 0xeb425584a508d6 0x6b4164802b0232 0x12a42448101027e 0xe408683c9001a) (w 0x2201dc011004a 0x7a43078023005e 0xb2417284ab08d6 0x1224080813f035a))))) (q (q (q (q (w 0x4341e4800d0952 0x4140ed4009804a 0x40468377026e 0xbc08980630212) (w 0x18cc010818902ca 0x6b401d80090942 0x129c080800d027e 0x12ac25284a908d6)) (q (w 0xac17e810d0792 0x24c012803905ca 0x600884890122 0x13c164860f0811) (w 0x74012800d0c66 0x4341e480390002 0x11b2000c02b0022 0x2f400b808505d6))) (q (q (w 0x1e4204825b0106 0x122401384ad0952 0x4400084a5010e 0xdc0b14009804a) (w 0x74014810100b2 0x4341a280090252 0x4424480250952 0x3617780008013)) (q (w 0x34400340098012 0x2400085e3018e 0x4a404f81190692 0x7431980250062) (w 0x600680110062 0x262448007809a 0x12006c0d50001 0x16006800101ba)))) (q (q (q (w 0x1c21b859905bd 0x37406a80050012 0x600081190692 0xa8c18882390a41) (w 0x50c033810f05da 0x744228810d07b6 0x11842f880c4800b 0x1e08183d70a32)) (q (w 0x26000845905de 0x3608a858d0445 0x460008195000d 0xc3200bc24700d1) (w 0x114422e81430ad6 0x4a00ec10d07b6 0x115c2a9807506ce 0x4e22d8119075a))) (q (q (w 0xd2010c00108b1 0x1fc04182a307e2 0x8e0008451022e 0x413d809f0009) (w 0x8ec0e1400583a2 0x19c0b982110066 0x18040af80ab0516 0x4641ce845b086a)) (q (w 0x940688008804b 0x116422882e303d2 0x14000845708c2 0x114400a800c800b) (w 0x175a002c0050002 0x57c22b80170036 0x410380cf086a 0x25c2f8820c8013))))))) (q (q (q (q (q (w 0x118422d80bb01a2 0x64c00d8258802f 0x5c21a828701ce 0xeb4081814308b6) (w 0xaac0a582530232 0x6e4003401788c2 0x1074134801702be 0x11440a182070012)) (q (w 0x422a84610556 0x14000845905c6 0x10d400c8214800f 0x112c22d80d7019e) (w 0xc005837508a2 0x260008005000e 0x9a40098117041d 0x7415c8009083a))) (q (q (w 0x115423082ab08a2 0x1422c82070296 0x1600380030002 0xb2003c16b0309) (w 0xf5c024841d01ae 0x86c00084650206 0xbbc002c021000a 0x400684508013)) (q (w 0x340988010801b 0x1ac00340118012 0xb5c00880d7083a 0x117400282f705aa) (w 0x3403f40078002 0x10d4104815f08ae 0xabc06b80cf080a 0x400384550012)))) (q (q (q (w 0x5ac0078226800f 0xb5c003841d00d6 0x400282f705aa 0x3340508012800f) (w 0xae42028209044e 0x3e22a8119077e 0x35c20e806b00f5 0x33401180128023)) (q (w 0x10140078209044e 0x5422a828d0022 0x240018119077e 0xb5c16a80070572) (w 0x84000800505ee 0xe141e481408007 0x422e800b021a 0x118406d841d02d6))) (q (q (w 0x16001800108ca 0x172c2f8858302c9 0x1e000845d01ba 0x30a002c003000a) (w 0xc00282ef001a 0x21c1788050800b 0x1144085814301ea 0x406d841d02d6)) (q (w 0x7a004c00108ca 0xe140bd808b02d2 0x179c2f8858306a6 0x464005818b01ea) (w 0x5ac004801508aa 0x3742f2841d086a 0x42c0a180db01aa 0x116c0028003052e))))) (q (q (q (w 0x119423084510896 0x160c10940098002 0x37400a800d8be2 0xc004800b06ea) (w 0x113a004c001000a 0x12001c0030002 0xbbc004400f802a 0x4ac07d80468023)) (q (w 0x101409a820b00a6 0xb5406e8461000e 0xdd400784550006 0x1e00080110016) (w 0x1c00780a10101 0x1600180050012 0x1429b82330185 0x4228845f01aa))) (w 0x160048003000e 0x4003819d0019 0xb5400180dd001e 0x844f000a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2261233 : (runProg 5 (evenMask 217) (s2261233,get4 s2261233 0) p2261233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h96 h97 h107 h108 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u95 (R u80 Z1635 80) 95) 96)
  have u92 := (R u96 (R u95 (R u80 Z1638 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1640 80) 95) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u122 := (R (R u126 (R (R (R Z3226 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3227 u94 94) u110 110) u125 125) 126) u128 128)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2011,Z3895,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),Z2331,Z4010,(R u65 Z450 65)⟩,⟨(R u23 Z935 23),(R (R Z2883 u54 54) u55 55),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R Z1526 u32 32) u62 62),Z3577,(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩⟩,⟨⟨Z159,Z2044,(R Z3923 u91 91),Z159⟩,⟨Z619,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),(R Z4053 u93 93),Z619⟩,⟨(R u118 (R u82 Z1109 82) 118),(R u122 (R Z3015 u114 114) 122),(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨(R u107 Z1790 107),Z3642,(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩,⟨⟨(R u65 Z238 65),(R u107 Z2093 107),Z3955,(R u65 Z238 65)⟩,⟨Z735,(R (R Z2641 u119 119) u123 123),Z4106,Z735⟩,⟨Z1247,Z3325,Z1247,Z1247⟩,⟨Z1868,Z3763,Z1868,Z1868⟩⟩,⟨⟨Z333,Z2235,(R Z3977 u79 79),Z333⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2699 u114 114),Z4138,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3464,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1932 98),Z3837,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2020,(R Z3902 u93 93),(R u65 Z28 65)⟩,⟨Z513,(R Z2354 u62 62),(R (R Z4034 u91 91) u93 93),Z513⟩,⟨(R u18 Z983 18),Z2912,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3591,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u1 Z205 1),Z2052,Z3931,(R u1 Z205 1)⟩,⟨Z626,Z2512,(R Z4059 u93 93),Z626⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z3094 u58 58) u59 59),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u34 Z1800 34),Z3670,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R Z298 u66 66),(R u107 Z2106 107),Z3959,(R Z298 u66 66)⟩,⟨(R (R Z748 u16 16) u31 31),Z2647,Z4111,(R (R Z748 u16 16) u31 31)⟩,⟨Z1260,Z3337,Z1260,Z1260⟩,⟨Z1881,Z3787,Z1881,Z1881⟩⟩,⟨⟨(R Z377 u16 16),Z2241,(R Z3984 u91 91),(R Z377 u16 16)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2724 u54 54) u55 55) u61 61),Z4147,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1403,Z3493,Z1403,Z1403⟩,⟨Z1958,Z3860,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2028,Z3912,(R u1 Z99 1)⟩,⟨Z524,(R u63 Z2396 63),(R Z4041 u91 91),Z524⟩,⟨(R u23 Z1025 23),(R (R Z2938 u59 59) u61 61),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3602,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u1 Z212 1),Z2056,Z3937,(R u1 Z212 1)⟩,⟨Z632,(R (R Z2538 u97 97) u114 114),(R Z4063 u93 93),Z632⟩,⟨(R u23 Z1188 23),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u23 Z1188 23),(R u23 Z1188 23)⟩,⟨(R u98 Z1826 98),Z3735,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z309,(R u34 Z2122 34),(R (R Z3965 u79 79) u93 93),Z309⟩,⟨(R u96 (R u80 Z817 80) 96),Z2681,Z4127,(R u96 (R u80 Z817 80) 96)⟩,⟨(R u18 Z1293 18),Z3395,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1892,Z3806,Z1892,Z1892⟩⟩,⟨⟨(R u1 Z421 1),(R Z2299 u61 61),Z3994,(R u1 Z421 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u126 (R u118 Z2787 118) 126),Z4155,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1464,Z3539,Z1464,Z1464⟩,⟨(R Z1984 u55 55),Z3875,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2040,Z3916,(R u65 Z128 65)⟩,⟨(R (R Z559 u79 79) u91 91),Z2446,(R Z4046 u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u23 Z1039 23),(R u126 (R u122 Z2998 122) 126),(R u23 Z1039 23),(R u23 Z1039 23)⟩,⟨(R Z1770 u43 43),Z3632,(R Z1770 u43 43),(R Z1770 u43 43)⟩⟩,⟨⟨(R u65 Z231 65),Z2064,(R Z3945 u93 93),(R u65 Z231 65)⟩,⟨(R (R Z665 u79 79) u93 93),Z2594,Z4095,(R (R Z665 u79 79) u93 93)⟩,⟨Z1235,Z3317,Z1235,Z1235⟩,⟨(R u98 Z1841 98),Z3756,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u23 Z317 23),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),(R Z3972 u79 79),(R u23 Z317 23)⟩,⟨(R u80 Z821 80),Z2692,Z4131,(R u80 Z821 80)⟩,⟨Z1344,Z3445,Z1344,Z1344⟩,⟨(R Z1901 u97 97),Z3828,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2325 u110 110) u111 111) u125 125),Z4006,(R u65 Z443 65)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u126 (R u118 Z2799 118) 126),Z4160,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3553,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2006 u111 111),Z3883,(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2013,Z3896,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),Z2333,Z4011,(R u65 Z452 65)⟩,⟨Z953,(R Z2884 u55 55),Z953,Z953⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3578,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z185,Z2045,(R Z3924 u93 93),Z185⟩,⟨Z621,Z2488,(R Z4055 u93 93),Z621⟩,⟨(R u118 (R u82 Z1121 82) 118),Z3071,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨(R u107 Z1792 107),Z3644,(R u107 Z1792 107),(R u107 Z1792 107)⟩⟩,⟨⟨Z249,Z2096,Z3956,Z249⟩,⟨(R (R Z745 u16 16) u31 31),(R (R Z2642 u119 119) u123 123),Z4108,(R (R Z745 u16 16) u31 31)⟩,⟨Z1248,Z3327,Z1248,Z1248⟩,⟨Z1875,Z3765,Z1875,Z1875⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2236,(R Z3978 u79 79),(R (R Z347 u79 79) u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2700,Z4139,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3465,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u118 (R u98 Z1937 98) 118),Z3841,(R u118 (R u98 Z1937 98) 118),(R u118 (R u98 Z1937 98) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2021,Z3906,(R u65 Z29 65)⟩,⟨Z515,(R u63 Z2385 63),(R Z4036 u91 91),Z515⟩,⟨(R u82 Z1000 82),(R (R (R Z2933 u58 58) u59 59) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u98 Z1735 98),Z3595,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z206 1),Z2053,Z3934,(R u1 Z206 1)⟩,⟨Z628,Z2513,(R Z4060 u93 93),Z628⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z3096 u59 59),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u34 Z1801 34),Z3684,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨Z300,(R Z2115 u97 97),(R Z3961 u79 79),Z300⟩,⟨(R (R Z749 u16 16) u31 31),Z2652,Z4112,(R (R Z749 u16 16) u31 31)⟩,⟨(R (R Z1282 u91 91) u93 93),Z3339,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z1882,Z3789,Z1882,Z1882⟩⟩,⟨⟨(R Z378 u16 16),Z2242,(R Z3985 u93 93),(R Z378 u16 16)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2726 u55 55) u61 61),Z4149,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1404,Z3495,Z1404,Z1404⟩,⟨(R Z1979 u55 55),Z3861,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2030,Z3913,(R u1 Z101 1)⟩,⟨Z529,(R u63 Z2398 63),(R Z4042 u91 91),Z529⟩,⟨(R u23 Z1027 23),(R (R Z2964 u123 123) u125 125),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z1746,Z3603,Z1746,Z1746⟩⟩,⟨⟨(R u1 Z213 1),Z2057,Z3938,(R u1 Z213 1)⟩,⟨Z633,(R (R Z2539 u97 97) u114 114),Z4079,Z633⟩,⟨(R u23 Z1189 23),(R u63 Z3269 63),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R u98 Z1828 98),Z3739,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u23 Z310 23),(R u34 Z2128 34),(R Z3967 u79 79),(R u23 Z310 23)⟩,⟨(R u80 Z818 80),Z2682,Z4128,(R u80 Z818 80)⟩,⟨(R u18 Z1299 18),Z3397,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1893,Z3808,Z1893,Z1893⟩⟩,⟨⟨(R u1 Z423 1),(R Z2300 u61 61),Z3997,(R u1 Z423 1)⟩,⟨(R u82 Z901 82),(R u126 (R u118 Z2788 118) 126),Z4156,(R u82 Z901 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3540,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z1985,Z3880,Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2041,Z3918,(R u65 Z129 65)⟩,⟨(R Z590 u16 16),(R Z2458 u16 16),(R Z4047 u91 91),(R Z590 u16 16)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u126 (R u122 Z3003 122) 126),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u107 Z1777 107),Z3635,(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩,⟨⟨(R u65 Z232 65),Z2070,Z3949,(R u65 Z232 65)⟩,⟨Z671,(R (R Z2616 u55 55) u59 59),Z4097,Z671⟩,⟨Z1236,Z3318,Z1236,Z1236⟩,⟨(R Z1850 u108 108),Z3758,(R Z1850 u108 108),(R Z1850 u108 108)⟩⟩,⟨⟨Z318,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),(R Z3973 u79 79),Z318⟩,⟨(R u96 (R u80 Z822 80) 96),Z2693,Z4135,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1355,Z3452,Z1355,Z1355⟩,⟨(R Z1903 u97 97),Z3829,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z2326 u110 110) u111 111) u125 125),Z4007,(R u65 Z446 65)⟩,⟨Z917,(R u118 (R Z2802 u114 114) 118),Z4162,Z917⟩,⟨Z1506,Z3560,Z1506,Z1506⟩,⟨(R (R Z2008 u111 111) u119 119),Z3884,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2016,(R Z3897 u79 79),(R u65 Z25 65)⟩,⟨Z460,Z2342,Z4012,Z460⟩,⟨(R (R Z964 u87 87) u91 91),(R u118 Z2897 118),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3579,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R Z190 u66 66),Z2047,Z3928,(R Z190 u66 66)⟩,⟨Z622,Z2499,(R Z4056 u93 93),Z622⟩,⟨(R u23 Z1141 23),(R (R Z3092 u58 58) u59 59),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R Z1795 u97 97),Z3651,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z261,(R u107 Z2102 107),Z3957,Z261⟩,⟨(R Z746 u16 16),(R (R Z2645 u119 119) u123 123),Z4109,(R Z746 u16 16)⟩,⟨Z1251,Z3333,Z1251,Z1251⟩,⟨Z1877,Z3773,Z1877,Z1877⟩⟩,⟨⟨Z353,Z2239,(R Z3979 u79 79),Z353⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2721 u54 54) u55 55) u61 61),Z4143,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1397,Z3467,Z1397,Z1397⟩,⟨(R u118 (R u98 Z1943 98) 118),Z3854,(R u118 (R u98 Z1943 98) 118),(R u118 (R u98 Z1943 98) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2025,Z3908,(R u65 Z31 65)⟩,⟨Z517,(R u63 Z2390 63),(R Z4038 u91 91),Z517⟩,⟨(R u82 Z1012 82),(R (R (R Z2934 u58 58) u59 59) u61 61),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u98 Z1736 98),Z3596,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u1 Z207 1),Z2054,Z3935,(R u1 Z207 1)⟩,⟨Z630,Z2525,(R Z4061 u93 93),Z630⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u34 Z1802 34),Z3686,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z307,Z2117,(R Z3962 u79 79),Z307⟩,⟨(R Z750 u31 31),Z2679,Z4124,(R Z750 u31 31)⟩,⟨Z1288,Z3341,Z1288,Z1288⟩,⟨Z1886,Z3803,Z1886,Z1886⟩⟩,⟨⟨(R Z402 u88 88),Z2276,(R Z3986 u93 93),(R Z402 u88 88)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2752 u119 119) u125 125),Z4153,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1420 u32 32),Z3536,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z1982 u55 55),Z3866,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2031,Z3914,(R u65 Z125 65)⟩,⟨(R u107 Z542 107),(R u63 Z2402 63),(R Z4044 u91 91),(R u107 Z542 107)⟩,⟨(R u23 Z1037 23),(R u126 (R u122 Z2992 122) 126),(R u23 Z1037 23),(R u23 Z1037 23)⟩,⟨Z1765,Z3613,Z1765,Z1765⟩⟩,⟨⟨Z218,Z2059,(R Z3940 u79 79),Z218⟩,⟨Z634,(R u34 (R u18 Z2551 18) 34),Z4091,Z634⟩,⟨(R u23 Z1192 23),(R u63 Z3270 63),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R u98 Z1837 98),Z3745,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u23 Z314 23),(R u122 (R u98 Z2151 98) 122),(R Z3969 u79 79),(R u23 Z314 23)⟩,⟨(R u96 (R u80 Z819 80) 96),Z2690,Z4129,(R u96 (R u80 Z819 80) 96)⟩,⟨(R u122 (R u82 Z1323 82) 122),Z3405,(R u122 (R u82 Z1323 82) 122),(R u122 (R u82 Z1323 82) 122)⟩,⟨Z1894,Z3823,Z1894,Z1894⟩⟩,⟨⟨Z429,(R Z2302 u61 61),Z3998,Z429⟩,⟨(R u82 Z907 82),(R u126 (R u118 Z2793 118) 126),Z4158,(R u82 Z907 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3543,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z1988,Z3881,Z1988,Z1988⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2042,(R Z3919 u79 79),(R u65 Z130 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z2459 u16 16),(R Z4048 u91 91),(R (R Z615 u92 92) u108 108)⟩,⟨Z1076,(R u126 (R u122 Z3004 122) 126),Z1076,Z1076⟩,⟨(R u107 Z1780 107),Z3639,(R u107 Z1780 107),(R u107 Z1780 107)⟩⟩,⟨⟨(R u65 Z233 65),Z2083,Z3951,(R u65 Z233 65)⟩,⟨(R Z692 u16 16),(R (R Z2619 u55 55) u59 59),Z4104,(R Z692 u16 16)⟩,⟨Z1239,Z3319,Z1239,Z1239⟩,⟨Z1852,Z3760,Z1852,Z1852⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),(R Z3975 u79 79),(R u23 Z320 23)⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z2695 u114 114),Z4136,(R u96 (R u80 Z823 80) 96)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3462,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 Z1906 34),Z3830,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2327 u110 110) u125 125),Z4008,(R u65 Z447 65)⟩,⟨(R u23 Z922 23),Z2859,Z4163,(R u23 Z922 23)⟩,⟨Z1508,Z3574,Z1508,Z1508⟩,⟨(R (R Z2009 u111 111) u119 119),Z3885,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2019,(R Z3901 u91 91),(R u65 Z26 65)⟩,⟨Z512,Z2344,Z4014,Z512⟩,⟨Z970,(R (R (R Z2910 u88 88) u119 119) u128 128),Z970,Z970⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3581,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R Z191 u66 66),Z2051,Z3930,(R Z191 u66 66)⟩,⟨Z624,Z2511,(R Z4057 u93 93),Z624⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z3093 u58 58) u59 59),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨Z1799,Z3661,Z1799,Z1799⟩⟩,⟨⟨Z262,(R u107 Z2103 107),Z3958,Z262⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z2646 u119 119) u123 123),Z4110,(R (R Z747 u16 16) u31 31)⟩,⟨Z1259,Z3335,Z1259,Z1259⟩,⟨Z1880,Z3774,Z1880,Z1880⟩⟩,⟨⟨Z372,Z2240,(R Z3983 u91 91),Z372⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2722 u54 54) u55 55) u61 61),Z4145,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1398,Z3488,Z1398,Z1398⟩,⟨(R u118 (R u98 Z1950 98) 118),Z3858,(R u118 (R u98 Z1950 98) 118),(R u118 (R u98 Z1950 98) 118)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2027,Z3909,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z518,(R u63 Z2392 63),(R Z4040 u91 91),Z518⟩,⟨Z1023,(R (R (R Z2935 u58 58) u59 59) u61 61),Z1023,Z1023⟩,⟨(R u98 Z1739 98),Z3598,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u1 Z211 1),Z2055,Z3936,(R u1 Z211 1)⟩,⟨Z631,(R (R Z2537 u97 97) u114 114),(R Z4062 u93 93),Z631⟩,⟨(R u23 Z1186 23),(R u63 Z3235 63),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u34 Z1810 34),Z3688,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u23 Z308 23),(R u34 Z2119 34),(R (R Z3964 u79 79) u91 91),(R u23 Z308 23)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2680,Z4125,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u18 Z1290 18),Z3366,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1887,Z3805,Z1887,Z1887⟩⟩,⟨⟨(R u1 Z420 1),(R Z2297 u61 61),Z3993,(R u1 Z420 1)⟩,⟨(R u18 Z893 18),(R u126 (R u118 Z2781 118) 126),Z4154,(R u18 Z893 18)⟩,⟨Z1453,Z3538,Z1453,Z1453⟩,⟨(R Z1983 u55 55),Z3868,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2039,Z3915,(R u65 Z127 65)⟩,⟨(R u107 Z547 107),Z2435,(R Z4045 u91 91),(R u107 Z547 107)⟩,⟨(R u23 Z1038 23),(R u126 (R u122 Z2997 122) 126),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R Z1768 u43 43),Z3620,(R Z1768 u43 43),(R Z1768 u43 43)⟩⟩,⟨⟨(R u65 Z227 65),Z2060,(R Z3944 u91 91),(R u65 Z227 65)⟩,⟨Z643,(R u34 (R u18 Z2557 18) 34),Z4093,Z643⟩,⟨(R Z1208 u32 32),(R u63 Z3272 63),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u98 Z1838 98),Z3749,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z315,(R u107 Z2211 107),(R Z3971 u79 79),Z315⟩,⟨(R u96 (R u80 Z820 80) 96),Z2691,Z4130,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1343,Z3434,Z1343,Z1343⟩,⟨Z1898,Z3826,Z1898,Z1898⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z2323 u110 110) u111 111) u125 125),Z4000,(R u65 Z441 65)⟩,⟨(R u82 Z910 82),(R u126 (R u118 Z2794 118) 126),Z4159,(R u82 Z910 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3545,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3882,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z146,Z2043,Z3921,Z146⟩,⟨Z618,(R Z2460 u16 16),(R Z4051 u93 93),Z618⟩,⟨(R u18 Z1087 18),(R u126 (R u122 Z3010 122) 126),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u107 Z1789 107),Z3641,(R u107 Z1789 107),(R u107 Z1789 107)⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z2091 107),Z3952,(R u65 Z237 65)⟩,⟨(R Z694 u16 16),(R (R Z2620 u55 55) u59 59),Z4105,(R Z694 u16 16)⟩,⟨Z1242,Z3321,Z1242,Z1242⟩,⟨Z1866,Z3762,Z1866,Z1866⟩⟩,⟨⟨Z330,(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z3976 u79 79),Z330⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2696 u114 114),Z4137,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3463,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 Z1910 34),Z3835,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u65 Z449 65),Z2330,Z4009,(R u65 Z449 65)⟩,⟨(R u23 Z934 23),(R (R Z2880 u54 54) u55 55),Z4165,(R u23 Z934 23)⟩,⟨(R (R Z1522 u32 32) u62 62),Z3575,(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨(R (R Z2010 u111 111) u119 119),Z3886,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2261233 ok2261233)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s1872382 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704809578) (lf 90119) (lf 90119)) (lf 1433647) (lf 132505178595473) (lf 68727329415221)) (node (node (lf 43433863553039) (lf 16912449603) (lf 43433863553039) (lf 43433863553039)) (lf 16443154581) (lf 8120901705) (lf 3522841)) (node (lf 7896026202252887867526) (lf 16980123837) (lf 1876069) (lf 3408225)) (node (lf 1417379) (lf 14027399367) (lf 68726792478797) (lf 113259361976336))) (node (node (node (lf 4764852231) (lf 126455514972206) (lf 4764852231) (lf 4764852231)) (lf 62126769446959) (lf 120410953392339) (lf 9298276040562678857908)) (node (node (lf 26939175837705) (lf 131955757547606) (lf 26939175837705) (lf 26939175837705)) (lf 100617260679318) (lf 1558296054712647754) (lf 3522863)) (node (lf 1286299) (lf 12953559225) (lf 1612345298024710182) (lf 3309929)) (node (lf 100617059360903) (lf 50033081278475) (lf 9298240007368016167084) (lf 10201096216))) (node (node (node (lf 900812294115631238) (lf 131953610063926) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030800529) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 136901614297257) (lf 51133398294557) (lf 3342663)) (node (lf 14832345243) (lf 1646787) (lf 62129453998121) (lf 3391859)) (node (lf 15637749927) (lf 5436448843) (lf 62129722695761) (lf 105563585773596))) (node (node (node (lf 13624369291) (lf 138551351017536) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 119311441748119) (lf 3227907)) (node (node (lf 47832447000599) (lf 138554572243056) (lf 47832447000599) (lf 47832447000599)) (lf 12685041819) (lf 1135028616360984732) (lf 3391829)) (node (lf 12953297049) (lf 56630687883271) (lf 1630362445917470762) (lf 3375485)) (node (lf 15771984011) (lf 114912858300559) (lf 1666395641519685682) (lf 12215148598)))) (node (node (node (node (lf 1138823) (lf 16644333688) (lf 1138823) (lf 1138823)) (lf 11142049619144025096206) (lf 1728595) (lf 112434528969722038816768052)) (node (node (lf 9731956871) (lf 13825253454) (lf 9731956871) (lf 9731956871)) (lf 31339772796951) (lf 119311441764505) (lf 3195173)) (node (lf 10330573028832560988180) (lf 16980091053) (lf 958565) (lf 3514795)) (node (lf 1876137) (lf 14564335817) (lf 68727060930605) (lf 15369109520))) (node (node (node (lf 13355835527) (lf 136351119769646) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 120410953375891) (lf 1693419988130267192)) (node (node (lf 1204243) (lf 14630559834) (lf 1204243) (lf 1204243)) (lf 66524816023607) (lf 121510733439179) (lf 3309875)) (node (lf 1269907) (lf 1597507) (lf 15638257831) (lf 3441003)) (node (lf 8486322024707362447522) (lf 129207314784459) (lf 1974507) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 12885450816) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 15944596496403) (lf 16913309820) (lf 15944596496403) (lf 15944596496403)) (lf 136901614280857) (lf 8389369885) (lf 3342667)) (node (lf 121508719730837) (lf 1745097) (lf 136904835915977) (lf 3539315)) (node (lf 12416524425) (lf 100344827939109294114947084) (lf 1657386792527921200) (lf 117658213859356))) (node (node (node (lf 15944059559947) (lf 14630469699) (lf 15944059559947) (lf 15944059559947)) (lf 7852204085) (lf 118761685827734) (lf 3350935)) (node (lf 12282175639) (lf 12617924778) (lf 23623073872) (lf 3424599)) (node (lf 1335331) (lf 118210990497927) (lf 15906726091) (lf 3506557)) (node (lf 4094009387) (lf 13893165199) (lf 134706483585203) (lf 1335363)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 11879702695) (lf 63228026200147) (lf 136905641320629)) (node (node (lf 11745222795) (lf 131955220676686) (lf 11745222795) (lf 11745222795)) (lf 101717107957927) (lf 136903762026649) (lf 3326245)) (node (lf 14563877015) (lf 9298023808193998979228) (lf 2007269) (lf 3342691)) (node (lf 1026919682631073954) (lf 15638012041) (lf 132507057873101) (lf 133050571571216))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 8043744303020015894674) (lf 136905641238713)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 66524279021593) (lf 120960977617050) (lf 3350935)) (node (lf 1794203) (lf 811075) (lf 1908841) (lf 3285391)) (node (lf 3288670247) (lf 120410416439435) (lf 1925351) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 133602945179827) (lf 14832803989) (lf 139104127525053)) (node (node (lf 954862087250813074) (lf 136354877866086) (lf 954862087250813074) (lf 954862087250813074)) (lf 136901614182553) (lf 121510733389981) (lf 3359055)) (node (lf 1237135) (lf 1876181) (lf 136904835670185) (lf 3252619)) (node (lf 1400875) (lf 15906611405) (lf 16175145169) (lf 128653330300956))) (node (node (node (lf 95117487743115) (lf 15435874371) (lf 95117487743115) (lf 95117487743115)) (lf 12685058227) (lf 48934106603545) (lf 3547567)) (node (lf 118209782161559) (lf 11946770586) (lf 63229100089443) (lf 3359067)) (node (lf 811043) (lf 8486466157489772093634) (lf 15772442827) (lf 85771570872336)) (node (lf 12684992683) (lf 5436465225) (lf 134156727763122) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 117659421818926) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 50033618214931) (lf 139104933028021)) (node (node (lf 13892968591) (lf 119861129461846) (lf 13892968591) (lf 13892968591)) (lf 828762948696850582) (lf 1117012018962432152) (lf 3162411)) (node (lf 1269787) (lf 174826644226094) (lf 57731273252903) (lf 3457383)) (node (lf 100617059377319) (lf 58829174317131) (lf 130307900154029) (lf 10939990040))) (node (node (node (lf 40133852274697) (lf 12214640694) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 1744981) (lf 136905574121656)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 106115288719529) (lf 6241869909) (lf 3178821)) (node (lf 33537051025429) (lf 1859779) (lf 66527500755017) (lf 3457393)) (node (lf 7046766601) (lf 8634004080183119200394) (lf 1892527) (lf 10469269532))) (node (node (node (lf 10403045515) (lf 128655746220096) (lf 10403045515) (lf 10403045515)) (lf 16308953267) (lf 1540279456911474710) (lf 139104060407996)) (node (node (lf 30238247673875) (lf 136355146301546) (lf 30238247673875) (lf 30238247673875)) (lf 9150418326558640242840) (lf 1135028616763703500) (lf 3490127)) (node (lf 1581213) (lf 56630151028807) (lf 9150666052578913616040) (lf 3449251)) (node (lf 11611234443) (lf 1504246261309063238) (lf 1990771) (lf 138548935098396))) (node (node (node (lf 918828891648401546) (lf 16107044931) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416622741) (lf 48934106505241) (lf 3375377)) (node (lf 12282159239) (lf 68723570745373) (lf 133606435250403) (lf 3490139)) (node (lf 1859747) (lf 7047028807) (lf 1941613) (lf 100065222246416)) (node (lf 15906250925) (lf 7583965261) (lf 68727597867123) (lf 1876131))))) (node (node (node (node (node (lf 286727) (lf 16107044899) (lf 286727) (lf 286727)) (lf 26941189349391) (lf 941365585509941392) (lf 68727597867093)) (node (node (lf 9961448974183116652550) (lf 16913031292) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 9002857885867424759956) (lf 5973286937) (lf 3244315)) (node (lf 1253401) (lf 12685058205) (lf 827491) (lf 3440993)) (node (lf 1482915) (lf 14564270279) (lf 68726792478765) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 128654538260526) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 133605092925651) (lf 2039929)) (node (node (lf 10035389090457605750796) (lf 133055269191766) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1515577) (lf 1558296054712647706) (lf 3211569)) (node (lf 10537361555) (lf 12953559217) (lf 15638257891) (lf 3342697)) (node (lf 127005875364007) (lf 58829174300683) (lf 8855504637150434525356) (lf 13087473688))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855301943827497320616) (lf 14832804051) (lf 2072701)) (node (node (lf 14161240211) (lf 16242221170) (lf 14161240211) (lf 14161240211)) (lf 136901614297241) (lf 68725718605901) (lf 3457353)) (node (lf 121508719730843) (lf 1679555) (lf 108807751456828358694338600) (lf 3424627)) (node (lf 12416589993) (lf 6241755211) (lf 62129722695729) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (lf 3825639475) (lf 119311441649815) (lf 3260675)) (node (node (lf 10268893331) (lf 136355683172466) (lf 10268893331) (lf 10268893331)) (lf 12684976283) (lf 193520221225040) (lf 3424597)) (node (lf 12953297041) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 3391869)) (node (lf 8633859947400709554314) (lf 13893198023) (lf 1666395090623021106) (lf 12885426211)))) (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 50033618231379) (lf 112434676543674628493180980)) (node (node (lf 96216999387271) (lf 15369617486) (lf 96216999387271) (lf 96216999387271)) (lf 3825655847) (lf 136903762043081) (lf 3227941)) (node (lf 10330573028832560988168) (lf 16980091037) (lf 1876195) (lf 3539297)) (node (lf 1482925) (lf 15638077641) (lf 68726792233005) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (lf 91880723694654925561987088) (lf 133605092909203) (lf 1693419988130136120)) (node (node (lf 1812127763) (lf 15369715802) (lf 1812127763) (lf 1812127763)) (lf 31339772715033) (lf 121510733439131) (lf 3522871)) (node (lf 14698111123) (lf 581699) (lf 15504007367) (lf 3457387)) (node (lf 8486285992611741450374) (lf 120410282221707) (lf 1974503) (lf 15369175064))) (node (node (node (lf 2885804043) (lf 13087801408) (lf 2885804043) (lf 2885804043)) (lf 63225475784723) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 29139004497941) (lf 128658296356966) (lf 29139004497941) (lf 29139004497941)) (lf 106115288604825) (lf 139103053766869) (lf 3391821)) (node (lf 8117414155484147122316) (lf 1876169) (lf 136904835915945) (lf 3277173)) (node (lf 15637881001) (lf 14832738507) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 24740957888523) (lf 14631329882) (lf 24740957888523) (lf 24740957888523)) (lf 7852236853) (lf 118211594469526) (lf 3449251)) (node (lf 14429659287) (lf 12617924762) (lf 23623041104) (lf 3473751)) (node (lf 319523) (lf 127008023109831) (lf 15906726059) (lf 3539325)) (node (lf 4094042157) (lf 936862535504150670) (lf 133605898215603) (lf 1597603)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 96218744414351) (lf 50033483997203) (lf 139104664576213)) (node (node (lf 13892706443) (lf 133054732320846) (lf 13892706443) (lf 13892706443)) (lf 101717107957911) (lf 136903761928345) (lf 3162407)) (node (lf 14564139161) (lf 532535) (lf 1892455) (lf 3359079)) (node (lf 1368103) (lf 8560262142083443769480) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 113261912113206) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 8929188018558074372242) (lf 136905641107641)) (node (node (lf 5570256915) (lf 133055537627226) (lf 5570256915) (lf 5570256915)) (lf 106115288719541) (lf 120960977551514) (lf 3408193)) (node (lf 14698111123) (lf 1630403) (lf 66528037642343) (lf 3375473)) (node (lf 7046766631) (lf 129207314768011) (lf 1925327) (lf 133051108442136))) (node (node (node (lf 80396297311661228071944203) (lf 12885729344) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12148170899) (lf 16443416725) (lf 139104597410012)) (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 7084382990303170461848) (lf 139103053766813) (lf 3408207)) (node (lf 10335993998) (lf 1026937276964864194) (lf 9150666052579048063176) (lf 3375481)) (node (lf 10994466657705893576714) (lf 14832738445) (lf 16175145137) (lf 131951865233436))) (node (node (node (lf 95118293049483) (lf 15436636262) (lf 95118293049483) (lf 95118293049483)) (lf 12148170901) (lf 5973401673) (lf 3383707)) (node (lf 12282159251) (lf 1548349) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 1368227) (lf 7896134315035445444742) (lf 15772442795) (lf 9663963152)) (node (lf 11611234445) (lf 7583965263) (lf 1099011914909499570) (lf 14630469667)))) (node (node (node (node (lf 873787397950750854) (lf 119858445107246) (lf 873787397950750854) (lf 873787397950750854)) (lf 792729753094504590) (lf 63228026183699) (lf 9298276040563618513076)) (node (node (lf 7600842263877932630150) (lf 15369683030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 101167352135846) (lf 1117012018828214424) (lf 3244331)) (node (lf 50029725442067) (lf 1581121) (lf 1612345848116297798) (lf 3506535)) (node (lf 96218610196615) (lf 58829979623499) (lf 139104396091565) (lf 95667712540696))) (node (node (node (lf 92918464454791) (lf 15369420854) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833297) (lf 7852433491) (lf 136905573990584)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 106115288719513) (lf 8389369947) (lf 3195205)) (node (lf 10478164980977407000588) (lf 696393) (lf 66527500754985) (lf 3482023)) (node (lf 11879653543) (lf 8634058123378647646346) (lf 1695919) (lf 10940022812))) (node (node (node (lf 11476787339) (lf 131954281152576) (lf 11476787339) (lf 11476787339)) (lf 133602945163411) (lf 1540279456911376406) (lf 3162371)) (node (node (lf 47830433718291) (lf 138554169589866) (lf 47830433718291) (lf 47830433718291)) (lf 9150449853405433495704) (lf 995415378645057692) (lf 3539279)) (node (lf 1253521) (lf 56630687948871) (lf 1925227) (lf 3506553)) (node (lf 15772000427) (lf 1504246261309063182) (lf 64329148424243) (lf 11677319203))) (node (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 66526426882073) (lf 3490065)) (node (lf 14429642887) (lf 12953559221) (lf 8634112179769926238370) (lf 3539291)) (node (lf 335907) (lf 4899528713) (lf 68727060930667) (lf 105562780467216)) (node (lf 12684992653) (lf 5436448785) (lf 66528306159701) (lf 15435874339))))) (node (node (node (node (node (lf 548871) (lf 16107462768) (lf 548871) (lf 548871)) (lf 3288719375) (lf 1080978823360118928) (lf 68727597867061)) (node (node (lf 9731956875) (lf 117661569302606) (lf 9731956875) (lf 9731956875)) (lf 1499191) (lf 8120901657) (lf 3522845)) (node (lf 48929945346069) (lf 16980091061) (lf 860261) (lf 3473761)) (node (lf 1417385) (lf 15638012103) (lf 59930564993069) (lf 119856431841296))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 62125695672337) (lf 133605361361107) (lf 66528306077785)) (node (node (lf 10035389090457605750792) (lf 136353804124246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 31339772813337) (lf 1558296054712582170) (lf 3162419)) (node (lf 10537361547) (lf 12953526449) (lf 128108608643271) (lf 3359083)) (node (lf 127005338427527) (lf 58829979607051) (lf 9298226494919463764140) (lf 113259898847256))) (node (node (node (lf 900812294652559497) (lf 136351656640566) (lf 900812294652559497) (lf 900812294652559497)) (lf 8855234388183685070992) (lf 16443416787) (lf 1711436585663037532)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 106115288703129) (lf 51133398229021) (lf 3162443)) (node (lf 12684861581) (lf 1745091) (lf 108807751488355205353373736) (lf 3473779)) (node (lf 11879653513) (lf 6241787981) (lf 62129454063665) (lf 13087506460))) (node (node (node (lf 7453250302387237781643) (lf 14362001475) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852171315) (lf 118761685926086) (lf 3293443)) (node (node (lf 100615582834835) (lf 138554706460786) (lf 100615582834835) (lf 100615582834835)) (lf 12013887643) (lf 193520221225040) (lf 3359063)) (node (lf 12953264273) (lf 118211393167559) (lf 1630361895557480490) (lf 3416479)) (node (lf 1417261) (lf 113813078204559) (lf 134706483716307) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 97318524510351) (lf 63227757764691) (lf 139104933028083)) (node (node (lf 11745239183) (lf 126457662455886) (lf 11745239183) (lf 11745239183)) (lf 3691307031) (lf 119311441666201) (lf 3260709)) (node (lf 10330573028832560971784) (lf 139101174472885) (lf 1908965) (lf 3162467)) (node (lf 1876141) (lf 15638143177) (lf 110016824868412175078228012) (lf 128652524994576))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 133605361344659) (lf 1693419987324829752)) (node (node (lf 3422740499) (lf 126458467762266) (lf 3422740499) (lf 3422740499)) (lf 66524279136281) (lf 121510733373595) (lf 3162431)) (node (lf 1269899) (lf 614467) (lf 15504007335) (lf 3506539)) (node (lf 8486322021408760414342) (lf 129206375243915) (lf 1974479) (lf 126454038577176))) (node (node (node (lf 5033287691) (lf 113262583201856) (lf 5033287691) (lf 5033287691)) (lf 11289650596080848748562) (lf 14564368533) (lf 139104664527037)) (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 136902151184553) (lf 121510733455517) (lf 3440973)) (node (lf 1269911) (lf 1745101) (lf 136905372803273) (lf 3309941)) (node (lf 15637749897) (lf 15906480331) (lf 1657386792259289136) (lf 15369207836))) (node (node (node (lf 24740957921293) (lf 1876035) (lf 24740957921293) (lf 24740957921293)) (lf 7852171285) (lf 1777753) (lf 3482023)) (node (lf 100615582834823) (lf 12617859226) (lf 193520221225040) (lf 3490135)) (node (lf 352291) (lf 118211393151111) (lf 130307900334251) (lf 3383707)) (node (lf 7315267629) (lf 1712209) (lf 134156727894226) (lf 13825064995)))) (node (node (node (node (lf 1597579) (lf 13087653934) (lf 1597579) (lf 1597579)) (lf 11745452199) (lf 63227623530515) (lf 139104664576181)) (node (node (lf 11745222791) (lf 136353267253326) (lf 11745222791) (lf 11745222791)) (lf 101717107859607) (lf 977398781112287384) (lf 3211559)) (node (lf 119309428007049) (lf 532527) (lf 57731273482311) (lf 3408231)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 13745036271623) (lf 117659958689846) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607919) (lf 8929206032956583854226) (lf 136904835801273)) (node (node (lf 82814444134824463330082835) (lf 136354072559706) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101717107974297) (lf 120410617757850) (lf 3522881)) (node (lf 14698111115) (lf 1663171) (lf 62129454243913) (lf 3408241)) (node (lf 3825606697) (lf 8634058124478226456770) (lf 1925295) (lf 136349643374616))) (node (node (node (lf 9597722763) (lf 15369502784) (lf 9597722763) (lf 9597722763)) (lf 16308936883) (lf 1761367) (lf 139104597409980)) (node (node (lf 954862087519273109) (lf 131957099724906) (lf 954862087519273109) (lf 954862087519273109)) (lf 9150449853405433594024) (lf 139103053717661) (lf 3440975)) (node (lf 1286297) (lf 1630279) (lf 8855486620552901755048) (lf 3408249)) (node (lf 10994736874783114616866) (lf 8707854109071898132620) (lf 132507057856689) (lf 133051376877596))) (node (node (node (lf 774704907479523466) (lf 15704342595) (lf 774704907479523466) (lf 774704907479523466)) (lf 16443154611) (lf 8120901719) (lf 3358987)) (node (lf 14429642899) (lf 68723839311901) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 1400995) (lf 8486430125394151096454) (lf 129207851638955) (lf 10939924496)) (node (lf 15906218155) (lf 5436465169) (lf 133605831098546) (lf 14631067738)))) (node (node (node (node (lf 1105927) (lf 11677769774) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 102158438002440724053245970) (lf 9150688575524852891828)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 101167352135830) (lf 1794139) (lf 3309867)) (node (lf 50029725442059) (lf 4362575929) (lf 1612345848116297766) (lf 3178857)) (node (lf 100616656707719) (lf 58829040082955) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 7852433429) (lf 1121530463204868280)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 136902151184567) (lf 6241869853) (lf 3293509)) (node (lf 10478164998020038606868) (lf 696397) (lf 66528037642313) (lf 3506545)) (node (lf 12416524455) (lf 8634058124478159274122) (lf 1080992568866095278) (lf 95667980976156))) (node (node (node (lf 13624270987) (lf 133053792796736) (lf 13624270987) (lf 13624270987)) (lf 16308920467) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 30238247673863) (lf 133057014022256) (lf 30238247673863) (lf 30238247673863)) (lf 9150449853405299277976) (lf 1135028616763703452) (lf 3293523)) (node (lf 1581209) (lf 47834057990151) (lf 59930564976683) (lf 3187075)) (node (lf 11745452171) (lf 1504246261309030414) (lf 1666395641519816786) (lf 11678277678))) (node (node (node (lf 43431850270731) (lf 16241942642) (lf 43431850270731) (lf 43431850270731)) (lf 12685058197) (lf 8120901717) (lf 3522833)) (node (lf 14429905047) (lf 12953559213) (lf 8929260084949279064226) (lf 3318163)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 62129722712141) (lf 9664225296)) (node (lf 15906349229) (lf 7583965257) (lf 66528306159669) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3154436111) (lf 1080978823360086160) (lf 68727329169461)) (node (node (lf 96216999387275) (lf 119860592590926) (lf 96216999387275) (lf 96216999387275)) (lf 3825655859) (lf 136903762043093) (lf 3178789)) (node (lf 10330573011789929414664) (lf 12684992669) (lf 893029) (lf 3490145)) (node (lf 1482921) (lf 13490512009) (lf 68727060930637) (lf 9664503824))) (node (node (node (lf 11208351879) (lf 133052584837166) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 133605361377491) (lf 1693419988130267224)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558553) (lf 1558295504352788506) (lf 3277107)) (node (lf 14698127515) (lf 106115490054320) (lf 15638257863) (lf 3391851)) (node (lf 127005875298439) (lf 99740291233316286277107722) (lf 9298240007367613317292) (lf 117657945423896))) (node (node (node (lf 1138699) (lf 138550679928886) (lf 1138699) (lf 1138699)) (lf 8855301943827363070096) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184565) (lf 68725718605853) (lf 3293515)) (node (lf 14832607389) (lf 1679561) (lf 136905372803303) (lf 3506547)) (node (lf 15637815465) (lf 7315529805) (lf 1657386792527921232) (lf 113260167282716))) (node (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (lf 4094107701) (lf 118761685926038) (lf 3326211)) (node (node (lf 10268893319) (lf 138555109113976) (lf 10268893319) (lf 10268893319)) (lf 103366039781530) (lf 23623073880) (lf 3408215)) (node (lf 105563586494608) (lf 127008023060679) (lf 15906726115) (lf 3441021)) (node (lf 3288703019) (lf 13893197967) (lf 134706483716275) (lf 1597475)))) (node (node (node (node (lf 1597575) (lf 100067235512366) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 47834460741651) (lf 136905641320661)) (node (node (lf 13892722831) (lf 128656685744206) (lf 13892722831) (lf 13892722831)) (lf 11437233557518980268054) (lf 136903762043033) (lf 3309861)) (node (lf 12416393367) (lf 139101174472877) (lf 1941733) (lf 3309923)) (node (lf 1876149) (lf 14564270217) (lf 139104396091627) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 8929206034056162730178) (lf 136905641238745)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 66524816023577) (lf 120960977617098) (lf 3277119)) (node (lf 14698111115) (lf 680003) (lf 1044962122311188646) (lf 3178861)) (node (lf 1384489) (lf 129207314800843) (lf 1974447) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 12282405043) (lf 16443482325) (lf 139104664395965)) (node (node (lf 954848893111279762) (lf 133056342933606) (lf 954848893111279762) (lf 954848893111279762)) (lf 136902151184537) (lf 139103053766861) (lf 3457357)) (node (lf 1269903) (lf 1876173) (lf 136905372803241) (lf 3342709)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 16175177905) (lf 126454307012636))) (node (node (node (lf 42333143965709) (lf 1876163) (lf 42333143965709) (lf 42333143965709)) (lf 12416622771) (lf 5973401685) (lf 3514795)) (node (lf 118207768879239) (lf 103366039781530) (lf 1859683) (lf 3539287)) (node (lf 417827) (lf 127008023044231) (lf 130307900137643) (lf 83572547584016)) (node (lf 11879686315) (lf 62127843434573) (lf 134156727894194) (lf 13825761358)))) (node (node (node (node (lf 1335443) (lf 113261375242286) (lf 1335443) (lf 1335443)) (lf 11745452175) (lf 63228026216531) (lf 139104933028053)) (node (node (lf 13892706439) (lf 138552290541646) (lf 13892706439) (lf 13892706439)) (lf 100617327796375) (lf 1117012018962530456) (lf 3309863)) (node (lf 7969822186296669536392) (lf 450607) (lf 57731273482279) (lf 3424615)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 119858981978166) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766673) (lf 8929206034056095482002) (lf 136905574121688)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 136901614297269) (lf 1810525) (lf 3547567)) (node (lf 1286173) (lf 1728707) (lf 62129454243881) (lf 3441009)) (node (lf 7046832169) (lf 8043708269824413548682) (lf 1892559) (lf 138548666662936))) (node (node (node (lf 13624254603) (lf 126456722931776) (lf 13624254603) (lf 13624254603)) (lf 12282388627) (lf 1540279456911474758) (lf 139104597278908)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 9150449853405433594008) (lf 139103053652125) (lf 3457359)) (node (lf 1286289) (lf 47834058006599) (lf 9150634525732254580904) (lf 3424633)) (node (lf 11745468587) (lf 1695823) (lf 1085497268139327664) (lf 136349911810076))) (node (node (node (lf 918820095555379338) (lf 15705071722) (lf 918820095555379338) (lf 918820095555379338)) (lf 12685090997) (lf 5973401625) (lf 3244303)) (node (lf 118209782145171) (lf 68723570810909) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 1466531) (lf 5436416071) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 12685025453) (lf 62127843434513) (lf 2007157) (lf 1876003)))) (node (node (node (node (lf 1543626759) (lf 15369355310) (lf 1543626759) (lf 1543626759)) (lf 35737416622097) (lf 102158438020455122562727954) (lf 9298262528114529304756)) (node (node (lf 26939175854089) (lf 128657222615126) (lf 26939175854089) (lf 26939175854089)) (lf 101167352037526) (lf 51133398212635) (lf 3326251)) (node (lf 1270030489893355530) (lf 1441187618913452080) (lf 1612345848116068390) (lf 3211625)) (node (lf 127005875314855) (lf 58829979639883) (lf 9298240007368016167116) (lf 105563317338136))) (node (node (node (lf 900803498022609030) (lf 128655075131446) (lf 900803498022609030) (lf 900803498022609030)) (lf 132504104607913) (lf 102762974726248130400632852) (lf 136904768684216)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 101717107875993) (lf 68725718605909) (lf 3342661)) (node (lf 10478164998020038557708) (lf 11953940565911115726914) (lf 66528037642281) (lf 3359091)) (node (lf 11342766217) (lf 1679437) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 136352327729216) (lf 11476885643) (lf 11476885643)) (lf 8929043885775664726162) (lf 119311441748167) (lf 3195139)) (node (node (lf 47830433718279) (lf 136355548954736) (lf 47830433718279) (lf 47830433718279)) (lf 12685041835) (lf 1135028616763637916) (lf 3342675)) (node (lf 1581201) (lf 56630151012359) (lf 1630362445917470794) (lf 3219847)) (node (lf 15772016811) (lf 1504245711217672206) (lf 1666395641519816754) (lf 12214255651))) (node (node (node (lf 43431850270727) (lf 16644595832) (lf 43431850270727) (lf 43431850270727)) (lf 16443220149) (lf 5973385241) (lf 3522835)) (node (lf 118209782145159) (lf 12953559197) (lf 8929278099347788546210) (lf 3375457)) (node (lf 1384611) (lf 99135754527527676485877768) (lf 62129722712109) (lf 13087408144)) (node (lf 8707709976289488486540) (lf 7583965201) (lf 68727329415253) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2042474c42708c9 0x1dea475c2230452 0x23ae47587770442 0x146a476c3f307b1) (w 0x1db438948ef86aa 0x23ce24287ac91e3 0x12143d848f58a66 0x2ec17548f791be)) (q (w 0x1ad633886b491f3 0x1d5a479c8f311a1 0x1d6439b48fb8eb2 0xe2424d48fd8eae) (w 0x2406246835291ff 0x240e18a8313101d 0x1d5c482c7590e05 0x18ac484c4eb120f))) (q (q (w 0x243629986269217 0x1d4a487c76d0ea5 0xffc3c5491191e2 0x1bf43474913919a) (w 0x245619f817d0d7a 0x148438cc66d0e31 0x24660de829c922f 0x1cca48dc427095d)) (q (w 0x1bfc275491d8eda 0x1c2433d491f8ce6 0x248612c82e88cf7 0x11a2491c3ff09d5) (w 0x5543e440ef81de 0x121444c87a7097a 0x249627584e908ea 0x249e0bb825d0035)))) (q (q (q (w 0x54a352c75d0d49 0x9ec310492981fa 0xe041c484689257 0x171c48e8712925b) (w 0x18b447e85c8925f 0x24ce2bd85331263 0x24d60f881f50ca9 0x218249bc48f0c7d)) (q (w 0xb140c8493985fe 0x24e618589389277 0x24f63b187650e01 0x24fe43387f10035) (w 0x250640780991065 0x1f844a1c0910035 0x20aa4a2c80f1062 0x250e40688831286))) (q (q (w 0x1b5a4a3c7090e0d 0x1c2436c46d78e76 0x25263b686f08db3 0x1fd400d494b8dfe) (w 0x25243b047f590d6 0x2034441801a929b 0x212c3f2801a929f 0x24ee165893a92a3)) (q (w 0x24024a9c3b11099 0x16ec40844898912 0x1fe400d4901909a 0x4ac097801a8ff3) (w 0xcd419b84ae92ab 0x143c288865292af 0x256e3ac86e892b3 0x6a4aec76d0dc9))))) (q (q (q (q (w 0x1a823f0c8310fc2 0x256c36a46718ce2 0x20d415488a48d43 0x133c1a9495f909e) (w 0x20d423a884492c3 0x25964ae86fe92c7 0x25a6274896788b6 0x6424b5c7650ec5)) (q (w 0x1c1c274496d8382 0x8c40c8466f8cde 0x226c3f8881905f6 0x203449d496f83ee) (w 0x25c617e83011192 0x1fc644d87f10321 0xba24b9c6b9067d 0x19524bac17502ee))) (q (q (w 0x24ec4bbc50f0a22 0x20340c8493b92ea 0xb2c49d880d9192 0x4b449342c5858a) (w 0xb2a49dc8150597 0xb2e49d83171062 0x19a60be86690d21 0xf72348c6e508b5)) (q (w 0x183431d493b8da2 0xc9c0f782e892eb 0x18444b6497985fa 0x5cc31d863f0a22) (w 0x25ee28885ee92db 0xbc24bec30105d5 0x4c40a9497f80b6 0x260e04989509303)))) (q (q (q (w 0x26160498091102d 0x261e0b981770541 0x4c409681290fe9 0x262e08781529313) (w 0x4b44c6c09102a5 0x260e4c1884c931f 0x2646199833708d5 0x2644c9c3171021)) (q (w 0x25024cac84d105a 0x26564ca83150626 0x265e4a883130fc1 0x24ee37f86731275) (w 0x13b24ccc09902a5 0x18342f7499b927a 0x267e3b686d0933b 0x1d9437949a18dfe))) (q (q (w 0x128c4d1c6e70de7 0x269e38c86ea934b 0x9f4228814901a5 0x9f63ac86d48293) (w 0x22b24d4c3b1095d 0x20aa4d5c8cf082e 0x147a4d6c7bd05ea 0xf7444249af8a66)) (q (w 0x205400d49b188b6 0x261c00d49b38fba 0x6a4dac991130f 0x34a3f7c8630fde) (w 0x14442f6427384e6 0x5cc0d549b78a16 0xbec12782e88357 0x143428886389373)))))) (q (q (q (q (q (w 0x26f612b829c9377 0x19b439c49bf81ca 0x206423a88288cdb 0x1c963b687249383) (w 0xb5e16d818705ad 0xb6e0c2818b05b1 0x1cfa3a1c7590e85 0x554188473f8eda)) (q (w 0x271613b83109387 0x271e0c2818b05a9 0x6a24e4c25705d5 0x241c27641a9837a) (w 0x27363a9862c9397 0x1d5c324866b0ecd 0x3ec07a801a8cd7 0x169628785a4939f))) (q (q (w 0x2746137827705d5 0x19143aac96b0ea9 0x7c40f149d38c52 0x196a4eac2eb05e2) (w 0x1c34389d78eba 0x17ec31549d982fa 0x2776242862a93b7 0x1d024efc2f305d5)) (q (w 0x1cfc3a949e18eca 0x14824f2c5df13c7 0x1d9438a49e78326 0x178c29087418e82) (w 0x27ae0ae87a693d3 0x196e32e865b000d 0x197617e81ef064d 0x17824f6c96b0e69)))) (q (q (q (w 0x110c27049ef8bf2 0xa9c15487b493e3 0xaa609884b0854f 0x27724f9c5f90c91) (w 0x12144e589dd855a 0x27d606b81529397 0x13f60bc850b09f9 0x18b24fbc4c90c89)) (q (w 0x17324fcc4ed120e 0x18b24fdc3ff0446 0x247436849fd8a66 0x27fe2fb8652923b) (w 0x14cc500c3ff0b99 0x258626589609407 0x27fa502c44b0c39 0xbb24ffc5dd0af2))) (q (q (w 0x4cc2584a078956 0x282e39d872a9413 0x27aa393c7650e4d 0x257e142895f055a) (w 0xc9a4f5c4450865 0x23c0b34a0d8572 0x284609882f0941f 0x12d2509c44f0cb1)) (q (w 0x27e250ac335066e 0x18aa4fcc3ff0a66 0x1d743624a178bee 0x28662fc88968d8b) (w 0x286e04b80991365 0xbc44eac17513a9 0x287e1808656943b 0x87e412821f0f1d))))) (q (q (q (q (w 0x87a110c2010442 0x15ec325421f91d6 0x288e4ae87329443 0x352512c2ad10bd) (w 0x31e0638279089a 0x172a06ac4270969 0x1d6438b42798af6 0x246648c81aa944f)) (q (w 0x28a6015802f08d5 0xfaa515c44906a5 0x260a516c027005e 0x11a24c1c84d012e) (w 0x243c3684a2f805e 0x28c61e584b0921f 0x54a519c0f508d5 0x11ac4274a358256))) (q (q (w 0xab414f882c946f 0xdb42354a398546 0x278e4f1862a9477 0x187a51ec18505b9) (w 0x28fe31b863f04f6 0x17e4520c47b0c55 0x291631d885e9487 0x1f963f2884b139d)) (q (w 0x18da4ffc9ff0abd 0x18fa523c5310bee 0x9bc1694a498a62 0x18ec0e585549497) (w 0x6f40d54a4d8c6e 0x294648c82a0949f 0x1e663d187990035 0x192a39bc7370b99)))) (q (q (q (w 0x1ae2339c6730ec2 0x1ae619f800713ae 0x3340648039006a 0x13ea4ebc1090216) (w 0x1882529c5b90b6a 0x6a52ac64f04fe 0x144451f417f82fe 0x9641504a3f8c6e)) (q (w 0x296612c82f094af 0xc4252dc2fd05d9 0x13ea52ec64f04fe 0xf41a944fb8a16) (w 0xe0c1b9403d8312 0x13741a684de86e7 0x137e384873c89bb 0x3ba52fc42708cd))) (q (q (w 0x113c2f640ef8912 0x298e21284b114c3 0x29962a8848b0c6d 0x299e31b81cb0c75) (w 0x17d2518ca310969 0xac40854a6984b2 0xe8435c4a6b806e 0x1841dc4a6d872e)) (q (w 0x1872537c4b1095e 0xbaa538c2750bd2 0x19cc3784a738262 0x268427146738942) (w 0x157a378c3f307b6 0x25942754a758af6 0x1ae253cc45b14ef 0x1bda205c4190816))))))) (q (q (q (q (q (q (w 0x1594250872b0e76 0x9d413f82e88e57 0x1214484862c94f7 0xdac23549098a66) (w 0x29fe25d84a494fb 0x128c540c94b09cd 0x177438487469507 0x137c3834a858df2)) (q (w 0x2a1e12c85ee89bf 0x2a2629a83fd0b8d 0x13ac545c9a107b1 0xfd40ad8776951b) (w 0x2a4617982ec951f 0x1c4e28d891f0e25 0x6422c9c5930321 0x139a48fc811059a))) (q (q (w 0x171a374c6e9120a 0x78452c490587e6 0x2a5624284e69527 0x6aa54bc15d0f35) (w 0x13dc28d4a998376 0x9642f84a9b8e1e 0x199437e8696953b 0x146c00381b3032a)) (q (w 0x1c0427346978a42 0x191454fc7630eca 0xc2c3de4aa18976 0x2a8e25d84bd1056) (w 0x1dda348c76d0d21 0x2a844154aa582be 0x171a550c5f70c26 0xcfa553c4e709be)))) (q (q (q (w 0xa3422d46bf8d7e 0x1db438d86e50a42 0x2aa638386ff0e12 0x95453385931499) (w 0x2aae04981528b27 0x17b2497c92f0a35 0x2abe2258aad8ace 0x183c5564ab188ca)) (q (w 0x1bb638486ec9567 0x2ad62bc8aa11559 0x2ad255bc1e1124d 0xdd45588ab31382) (w 0x2ac640d85b3102a 0x12d43ee881512a9 0x171a4aac5691562 0x2094299890d11fa))) (q (q (w 0xc0440848fd9042 0x1adc3554ab19206 0x119401684668d57 0x206a557caaf1567) (w 0x1f742c94ab5956a 0x183c2f8860f103e 0x11b44aa8aaf1382 0x1da43254593956a)) (q (w 0x255627387070e12 0x164c257844f1559 0x20941f988fc8b27 0x164e2b4859291fb) (w 0x171a556c2f305d1 0x2abe1f988ed123a 0x164a55ac23f064d 0x11b431f45938b62))))) (q (q (q (q (w 0xfcc2e384e30a62 0x204416685b3102e 0xdd42324ab99206 0xfcc2744abb9566) (w 0x1c042d98817157b 0x17dc32287630eca 0x11aa55fc82b0bda 0x159c55f4ac181fa)) (q (w 0x12ec2c888250af2 0x164c1a985951056 0x247a55fc81f102a 0x14c431c826f1206) (w 0x1f74526846d154e 0x2a9a48fc825103e 0xb0431c846d0a62 0xac0d54ac3949a))) (q (q (w 0x2b1e14d829d158b 0xa6c14e81871589 0x24be298892e958b 0xf3455f84af1035) (w 0x20542c9835307a2 0xffc2744593903e 0x247e2f4891e957f 0x1d9438087351571)) (q (w 0x184432281910ec6 0x1cd640f87dd0bee 0x1cd42b3891f0bdd 0x15e42d9881707e6) (w 0x64239ac8250b26 0x247e2f482511586 0x25b4380846d09c5 0x1d8c16087650536)))) (q (q (q (w 0x17dc30886450322 0x205c1f9891f0bde 0x207c3ee85670b66 0x1d8e41285930af2) (w 0x128c48fc94b09d1 0x12ec3b187349573 0x1cd62ca85991056 0xd4c22084451499)) (q (w 0x164c40a881f0e6a 0x1cec38284e88e6b 0xfcc2e387638e72 0x12ec2d988171587) (w 0x14cc2bc85951056 0x208441287351052 0x171c51184569593 0x13aa511c3f306b6))) (q (q (w 0x171c39c873b0e0a 0x2b2e2d988168e73 0x20644e08a239446 0x14cc56483530846) (w 0x207c41287351052 0x164c2048579102a 0x2a9239ac5a91042 0x29dc22b4aa587fe)) (q (w 0x13dc4974a7787e6 0x1bf4168870f0c7e 0xcfc30886bd0322 0x11dc2378a4d0f36) (w 0xd6c53b846d08e6 0x204c2d9881707e6 0x207c40e87dd0fb6 0x10242bc855b0bb2)))))) (q (q (q (q (q (w 0x166441288210b26 0x16442138819077e 0x1cd440d842506a6 0x11be40f88150b26) (w 0x20a44e085331445 0xd4c2c8882508de 0x206c21384251032 0x15e440a881f0e6a)) (q (w 0x11be41085930812 0x11622c8c5330a35 0xa6a2c9c70312b6 0x2fc14e47358572) (w 0x288e54084a0925f 0x29de2e389ed0c89 0xbaa237c5b108dd 0xeb42bb4a8184fe))) (q (q (w 0x15da1d6c01b156e 0x23b40a9839505ca 0x3ec23583550052 0x1bfc3b686d1075a) (w 0x17d423788150fba 0xeb641285b3102e 0x2c05e837508d5 0x2aec23684e3075a)) (q (w 0x20542d9881707e6 0x20ac25d85f5104a 0x1dda1d6c5ed0c1a 0xa2c0af8ac993ae) (w 0xb3431c85310a3a 0x296c17f81910f7a 0x204412a82cb05da 0x1f6c409880f1206)))) (q (q (q (w 0x11c3cd881f103a 0x35c3ee88150036 0x11ac27785e71582 0x1c2c35b86810e36) (w 0x12ec27187070e12 0x17dc55686488597 0x1c243b482cb0be2 0xefc25d84e30e0e)) (q (w 0x19545608ab08597 0xdd4165882b0c1a 0xeb42b9882108de 0x123c236881f06a6) (w 0x205c1f988151576 0x1ef2165c5b3104a 0xe84090815f1592 0x23b40a9828d0516))) (q (q (w 0x11ac1aa80290a42 0x203c4818811139e 0x20743ee87db1026 0x295a145c009102a) (w 0x1b44145828d81fe 0x1adc3b6871b0d02 0x1c1c38586ff0e12 0x28a41f984bb09c6)) (q (w 0x195412c8ab08517 0xa2c415860d0be2 0xefc410846f0596 0x207c1a983ad09de) (w 0x1e6c2368825102e 0x20542d98abb091e 0x2c1ba8a328517 0xa2e40a85b30516))))) (q (q (q (q (w 0x28c2165c60d0ca5 0x1f7640d83ad8262 0x207c40a83530516 0x273e2d98aba8517) (w 0x1a519c6330539 0x19941d08419003e 0x23b41ee845708b6 0x1c3c36886e50dfa)) (q (w 0x2aa437f84f70eda 0x2aa61f9835b09c6 0x20445548477152d 0x204c2d988171206) (w 0x20942ad881d0fb6 0x12ec40c880f1042 0x207c40a83530fba 0x19523eec28b0bb2))) (q (q (w 0x1f74415860d1562 0x1bf454d47dd88de 0x1c20586650a6a 0x116c1d08419003e) (w 0x1b9447683dd08ae 0x1c243b6871b0da2 0xd6c27187070dfe 0x7042aa441987e6)) (q (w 0xa7c54dc63f0dcb 0x11dc3cd82c301d2 0x16cc40b841908da 0x207c40e87db1026) (w 0x20941df855b0bb2 0x2aa625d88191042 0x207c40a83ad06a5 0x20541a98aa91036)))) (q (q (q (w 0xeb63ee828b103e 0x1f7652685f70c91 0x16cc40d8419102d 0x293425b896108da) (w 0xeb4415860d0596 0x176440e87db1026 0xd4c1df88210ab6 0xa2c40c881f102a)) (q (w 0x126a145c46f104a 0xeb6232846b01e2 0xd6435ec6bd067d 0x13bc347851b0dfa) (w 0x18140da85ed02fa 0x18b42e685f70c06 0x1d6c38d873d121a 0x138c2c487070e12))) (q (q (w 0x1c1e1f98533154e 0x12ec40d83a9095d 0x2aec2368707096e 0x1f6c40985b3102e) (w 0xd4c1df8821103a 0x20a4412881f102a 0x9d43104aa98516 0x2b2a556c5ed0bea)) (q (w 0x204c4e084bb0e0e 0x20a41df881d0fb6 0x209440a83531042 0x2ac6554881f0516) (w 0x16cc40b89c10e0d 0x206c1d484af096e 0x1f6c4098aa91562 0xd4c1df8821103a)))))))) (q (q (q (q (q (q (q (w 0x20a4412881f102a 0x7b439b4aa98516 0x1cbc3ab858d0eb2 0x17dc3ae862711fa) (w 0x13bc27b85ed0e1a 0x176440e87db1026 0xfcc41085330ab6 0x14cc389458d904a)) (q (w 0x1c4e41283f31042 0x1c4c1aa80eb08d5 0x2aec236849b0b1a 0xd4c1df85b3102e) (w 0xa2c414881f102a 0x1634389472f9552 0x27042d9881706b6 0x206441483bf1042))) (q (q (w 0x20541a98aa90e5e 0x189a145c28b103e 0x6cc2a2458d920e 0xa2a0d9c51b0a42) (w 0x2684274428b8b52 0x13aa397c3db0a8b 0x121c4e747379276 0x1b444764757902a)) (q (w 0x106437f83970eda 0xb2c41584bb09c6 0xd6c1f9846d0892 0x16a440b8825149a) (w 0x20743ed88130b66 0x11bc2ad85d9103e 0x1be2368c60f1042 0x1b4440c46f98e12)))) (q (q (q (w 0x12ba368c28b0eae 0x16a42b88a4d0892 0x1d5e09a84b48e13 0x207c36887091035) (w 0x1b46145860f0bda 0x1062384ca8b09c5 0x209247ec4bb0b0e 0x2a8447e8aa98b52)) (q (w 0x20644e085b3102e 0x20743ed8813139e 0x1b442ad85d9102a 0x184c415844b1042) (w 0x243c48648fd8516 0x27041ad8aa911da 0xebc40b8abb1032 0x23f440d84af072a))) (q (q (w 0x20843688829102a 0xa2c227844b0bee 0x1c1c2c38aa691fb 0xfcc299881b0976) (w 0x16a42b88825095e 0x205c40e87db1026 0x208436888290b66 0x194c415846d0bda)) (q (w 0x11bc47e828b0892 0x20a44e087128517 0xd6c2d485ed09de 0x20842d988171032) (w 0x1b4440a85b31576 0x240a145c28b11fa 0x3f4481446f84b2 0x9f613e87168da3))))) (q (q (q (q (w 0xbaa383c2f3064d 0xc9a389c12105fe 0xd6c1ec47178396 0x243e1ad88ec91fb) (w 0xa2a1b5c36b08c9 0x26c0a949cf8b62 0x2ac61aa83dc9543 0x9ca27ec33909f9)) (q (w 0x5e427d40b98172 0x10c619b843084e7 0x187a27dc5110c39 0x5e427f461d8a22) (w 0xdc6199837089ff 0x10d212fc17704bd 0x5d40f14435866e 0xede19a83b683c7))) (q (q (w 0x10ca217c337085d 0xcdc21b4433866e 0x6b60b981ac886f 0x186a1bac33306e9) (w 0x1444495461b8a22 0x188628886208c3f 0x168a1ddc3350775 0xcd41dc45a38a1e)) (q (w 0xed619a83b48773 0x154a1dec3350779 0x14342aa45538a1a 0x156628685588aab) (w 0x167a2d3c50f0b4d 0x143c2d0459f8a1e 0x155e28685568b43 0x286a10fc31b043d)))) (q (q (q (w 0x5cc0d4492b8126 0x27ae19b89ea8353 0x294a502c5111409 0xccc1b94a1b82f2) (w 0x294e2888a7086e7 0x75252ac44f14a9 0x142430541d582da 0xd8e19583628c17)) (q (w 0x150a1d3c32d074d 0x142430445438a0a 0x5be0b7824c8a13 0x107a0cac16b0329) (w 0xcbc20e424d865e 0x74e0b681d2883b 0x13d20cbc16b032d 0x5c4279441f82e2))) (q (q (w 0x13d60b884f689e7 0x2292162c9710589 0xabc51c44f792be 0x257e1968a6c8c13) (w 0x1a205c32f0815 0x199c00346658cca 0x197e32f80068ccf 0x1a330c661000d)) (q (w 0x19d402940078cc6 0x2d633f80b480a7 0x5f2331c68702f9 0x1a2c0be46758d12) (w 0x1a1e346817c8cff 0xc620bec68f02f9 0x1ab418c46898d5e 0xcfe35d833e8633)))))) (q (q (q (q (q (w 0xf221bfc6c306fd 0x1b2c1e4468b8d9e 0xf2636683c88d1b 0x10fa347c6e1087d) (w 0x1d94346443f8dc6 0x1a3e3b2868e8d1b 0xdfa21fc759087d 0x1cec345437f8e76)) (q (w 0x14e3b680528d17 0x1a0233ec6b70cf9 0x1adc34246818d6e 0x2d635b80b48d0b) (w 0x1a4a356c75d0e19 0x1d7434c46938eba 0xc663ae83188d33 0x19d232fc75f0cbd))) (q (q (w 0x1d7c19f46758ebe 0x19863a88660867f 0x1a33fc7510cfd 0x1cc434340078e62) (w 0x1abe37e86c68d0f 0x199235bc6fd0db9 0x1bf435e46658dfa 0x1a7e358869e8d77)) (q (w 0x6a333c6b10ccd 0x60c00d417382e6 0x5e60bc801a8307 0x6a0b4c1690035) (w 0x5dc00d417582ea 0x6060c0801a82ef 0x6a358c7e90035 0x201c00d46bd8ffa)))) (q (q (q (w 0x1b1e402801a8d87 0x6a365c7bb0035 0x200400d46cd9012 0x6e3ba801a8d9f) (w 0x642006c00d0321 0x5c0c840138026 0x6463f58190802f 0x13ca20fc331083d)) (q (w 0xcc427a44f38662 0x107e281841e89eb 0x13d2279c50309e5 0x21bc3fc44f58a06) (w 0x1b7619c82728a07 0x286a27fc50b09fd 0x111452946e18a16 0x1bf62888a548dc7))) (q (q (w 0x5a20bcc33902f1 0xca435841698fce 0x64643781908d63 0x1b0a35ec8730d79) (w 0x21ec36346c390fa 0x1b2e3e286ca8d8f 0x1b3a366c87f0d99 0x1dfc00d46cf90ee)) (q (w 0x1c361cf88fc8037 0x6aa398c6f30da5 0x9c150473b8046 0x4c00681768ea3) (w 0x10c406285ee8eb3 0x14e429d89148ebb 0x1d7e02f81e28a73 0x1d9600580bf14a1))))) (q (q (q (q (w 0x1db600880c31439 0xf7a3bac6650d51 0x110c530477f8d42 0x17bc22285f48f77) (w 0x1fa64d184a68fcf 0xbaa3f5c5b7102d 0x253425247f98242 0x3e407981788ffb)) (q (w 0x201605f84309003 0x26ca403c05b03c5 0x20260098017001a 0xa72437c4090be1) (w 0x196247ec25b01e6 0x6ec14d49718602 0x28e620484b09437 0x275612c89d514b1))) (q (q (w 0x11aa529c42b08d5 0x1d0c36a4a5586de 0xd7c1ee4a618bba 0x106c4af435f80fe) (w 0x29c639884a094db 0x2b063a386f90945 0x19ca564c6f90e79 0x2022565c57b073e)) (q (w 0x2b3640f82c7059a 0x26ca567c6b5063d 0x195a568c0f901e6 0x38422c4ad3888a) (w 0x19ae335862a95ab 0x177256bc6bb0e41 0x282c3754ad993c2 0xd6c27884570abe)))) (q (q (q (w 0x119256dc417073e 0x4c425943e387c6 0x2acc05d89b295bb 0x161c48a4adf88ce) (w 0x9242ef4ae18b12 0x2b962bd85c695c7 0x1d92573c5f70c75 0x1d0c37a4765818a)) (q (w 0x2a1654284a095d3 0x11aa575c68113ad 0xcec20e4aed8052 0x202640f8808883b) (w 0xd8a577c39f0941 0x3ac2334af18042 0x135426b835295e7 0x2bde4b5864495eb))) (q (q (w 0x119257cc57b0c89 0x2bee25083550812 0x2fc21a4afd91da 0x13a257fc46908ca) (w 0x3ac2344a8f951e 0xf6c57883d89603 0x2c0e4a384e695e3 0x2c1630984230bd9)) (q (w 0xf62583c6150bdd 0x199a1e1c3c50786 0xf741ec804d003e 0x116c057824d0dbe) (w 0x10944e740af88ae 0xf1640f881506a6 0xe9a144c28902dd 0x10961ee83d9009a))))))) (q (q (q (q (q (q (w 0x2952584c3f309d5 0x2a7c3244a5581fe 0x2be62fc8af89617 0x78a05cc0b9022d) (w 0xbb2586c2f10612 0x17a41754b0f8602 0x164c2734b118cae 0x188430f8ac48b27)) (q (w 0x2c4e26484e6958b 0x97a58ac36f08d1 0xbc41768b1784e2 0x185412a85ee9633) (w 0x2c7609282ec9637 0xd6c22b4b1f83c2 0x1db6062876c9643 0x1d7a591c35b08b5))) (q (q (w 0x2082592c2eb03de 0x76c1764b278b62 0x161c2e34b2985fa 0xee425943ef87de) (w 0x2cb612c829a9657 0xd4a597c3091011 0x18e2266c4d1099a 0x1b144b944d18bee)) (q (w 0x2b5c2a146c5884a 0x2cc615e832695af 0x12cc204839513fd 0x1ec55849ff8962) (w 0xd4a558c15308d2 0x2c52599c48b090e 0x12441a94b3581fe 0x187431d44918926)))) (q (q (q (w 0x165c1848658966f 0x186418286569673 0xbb4060825e9677 0x15ac3268b3d85d2) (w 0x2d062d884fc967f 0x74a364c6670d91 0x2a3a5a1c6630d32 0x95c1504a8f8dfe)) (q (w 0x191452385c6968b 0x1c044b587050cda 0x2d1e13f861c948f 0x2b7e251840915bd) (w 0x152c5a4c2c10c7d 0x2d360c3861c9697 0x2d3e3cd80e1101d 0x13a25a8c3950aed))) (q (q (w 0x10445364b53948e 0x139c4a584a494db 0x2d5620b8b209297 0xba2519ca330bdd) (w 0x2a9a5abc25903b6 0x2bf2553c3f30af6 0x150a57ec99f1292 0x12ba19dc5090676)) (q (w 0xb2a1e6c3d1079a 0x251c3964b59899e 0x109c1e68b3296b7 0x2d7612c82ea879b) (w 0x1abc41283f30849 0x146c27a870f0b52 0x115c37586d70e32 0xefc2d8882106b6))))) (q (q (q (q (w 0x156c4e783c50812 0x2b921e2c81b0bb2 0x9542f8442587e6 0x1c6428d46af8c22) (w 0x2ccc1e68b5895cb 0x2d6609882ec879b 0xe9a5afc35b164d 0x7c19e840f0d92)) (q (w 0xf740578457009a 0x1bfc4cf895d11da 0x1361f984e312d2 0xb2c32a830b09b5) (w 0x166c32a40af8c1a 0xe9e13b8b2e8597 0xc9a207c75d0bd9 0x96456344e385fa))) (q (q (w 0x1d760ac87bc8d93 0x2932476c1c70aa9 0x6aa597c3490c2e 0x19525b0c54f0a8e) (w 0x11dc56a4b638b2e 0x2d9626f85ca95ab 0x11aa483c90709cd 0xd2426d4b678812)) (q (w 0x2dae18082e896d3 0x19a4391874f0675 0x171c2e581b703d6 0x24ac0a9426b84d6) (w 0x2db61e58a2a8677 0x2dbe21580f708cd 0x2dc6211860f0bd9 0x2dce4e784410929)))) (q (q (q (w 0xbc25bac5ad102d 0x1a9c0b74b7784ba 0x2de623a84ea8d4f 0x13aa5bdc4410869) (w 0x1bb43a3458d8b1a 0x2dfe01a810696fb 0x17325c0c34d0b45 0xffc4918b8389be)) (q (w 0x2e1e20b8458970b 0x115a580c4891601 0x249c1754b89882e 0x12844d1845c9717) (w 0x109c1b28464971b 0x2e3e30c863a86cb 0x2e461cf8a710e19 0x1b9a36cc6d90e59))) (q (q (w 0x3142194ad995b2 0x2e56166863e9727 0x19525cbc6650e99 0x8741934b9983f2) (w 0x27c1154b9b85e6 0xd6435183dd06fe 0x17fc3008ae10cea 0x7b43ed8813103a)) (q (w 0x27e33685c70b9a 0x5640a9805500e9 0x4641ca83d502be 0x11845998a830942) (w 0x10644e788190812 0x12ec324809f104e 0x204c40e881f102a 0x267c1c6831b0fb6)))))) (q (q (q (q (q (w 0x1c044b586ff1292 0x15e4212882307de 0x13ac382866d0b8e 0x7b61f9853108da) (w 0x273c1e284271031 0x192404f837f904e 0x206c0ac87bd0992 0xbcc0c281af03da)) (q (w 0x16c419388210aaa 0x10942e68823043a 0x1c044cf866d12d6 0xfcc27586ff0e0a) (w 0x14c4236831b104a 0x25520f6c635071a 0x5643de83c58992 0x71c2bd832705e6))) (q (q (w 0x16dc2d985551046 0x57c20343ef904a 0x20ac1f7881703da 0x7b631a838d08da) (w 0x15ec4aac5b11045 0x139c380896b0c96 0xbcc0ac87bd0992 0x15640e381cb064e)) (q (w 0x11b441588250aa6 0x12741bf4b9d871a 0x6bc32484dd013e 0x20842aa82f3028e) (w 0x208c10e85b1064e 0x25ac1f98aa70b9a 0x1c0440b899f0cda 0x139c1f786ff0e0a)))) (q (q (q (w 0x11b418d882b104a 0x12dc31a838d0a62 0x1a3a04fcb9d03da 0x9845708411019a) (w 0x1e6c31c861d0bee 0x2d5440c848f090e 0x20ac3ed8813103a 0x2b720f6c82708da)) (q (w 0x207c40a8b330752 0x115c20686c486ff 0x206c1bf881906b6 0x208429b853503da) (w 0x11b4409881d0b62 0x20ac2bd88230b0e 0xfcc41584c9104e 0xdfe225861c83db))) (q (q (w 0x7b43ae43ef8c72 0x1bfc4ae899f0e02 0x1c1433685cb0b9a 0xc9c10e846d09d6) (w 0x1320f6c82507e6 0x122c40c841916be 0x33421f84090516 0x132432482f715c2)) (q (w 0x5740ac879b0f7a 0x20842fb85370a6a 0x7b42ec85b10c72 0x172c2bd85871046) (w 0x1c0c336896b0b9a 0xfcc27587050e02 0x1f6c409881d102e 0x874236882b104a))))) (q (q (q (q (w 0x62c1f7404d864e 0x7b61938163048a 0x208c2bd84d10c89 0x139c380896b0b66) (w 0x20940f687bd0992 0x208a206c46d1056 0x172c2bd843f8b66 0xffc49187050cda)) (q (w 0x2094206823d0eee 0xc9c10e846d1056 0xffc5b28922881b 0x8f411b88088d8b) (w 0x208c2bd86c50eee 0x103431c86110b66 0x874236882b104a 0x57c122440d864e))) (q (q (w 0xf2c27e857703de 0xc9c0f684e10b62 0x7b62248b4d0892 0xd1c4e7842716e5) (w 0x5740ac84dd09c2 0x15ec411863903da 0x1c1433685cb0af2 0x1341f9844909d6)) (q (w 0xc9c10e840d102e 0x27c236882b104a 0x25ac2688648809b 0x103613f863883db) (w 0x132427381ed0e01 0xbcc41581590f7a 0x132458541ed88da 0xbcc0ac87bd09a3)))) (q (q (q (w 0x27c0f6804c954f 0x273c2458818809b 0x17641cb84090832 0x206c12f8a7f1506) (w 0x4c40948821102e 0x16c417485b30232 0x20742ad81db05da 0xb1c23687db1026)) (q (w 0x27e15e8acd05fa 0x32406e83a30cc9 0xde4086810b151a 0x1bc34641ed86fa) (w 0x7b60f686bf0732 0xefc4108a890d7d 0x207c40a8b330b6e 0x150a20cc813103a))) (q (q (w 0x176c1bd828f0a32 0x38456a810b14f2 0x7b440b84191032 0x204c40e88270bfe) (w 0x1aac34086230fb6 0x171c37f895d0e16 0x1324380896b0c8a 0x208c2bd85cb044e)) (q (w 0x11b449187050cda 0x206a0f6c72307fe 0x109c332813b023a 0x206406e80d90142) (w 0x2b54084810d0bda 0x144c21d843d04e6 0x7b42ec826b0a12 0xbdc334817d0e9e))))))))) (q (q (q (q (q (q (q (q (w 0x172c3258645044e 0x25ac04f88230af6 0x1a144ae89490cda 0x1bfc38287010d02) (w 0xffc49184c90e16 0x57c0ac87770f7a 0x1f6c409881d102a 0x18cc151862308da)) (q (w 0xb3c3cd8acd03ca 0x209402682bd101e 0x2e0c275404d9056 0x20841f98533013f) (w 0x11b42d985b1102e 0x180c17c891483db 0x192c1fc83fd0a7e 0x25ac2e585c90c8a))) (q (q (w 0x139c38287010cda 0x1ef440484c904c2 0x1ddc11e8163046e 0x1f6c409881d0d8a) (w 0x7b4411426b843a 0xc9c10e826b0af6 0x146a135c82908da 0x19a41ac871109ea)) (q (w 0x208431681b515c2 0x16cc2d885c3102e 0x1f6c409881d03da 0x15ec411858908da) (w 0x23c44b588fb0c96 0x139c37f87010e06 0x17e430286030992 0xbcc0ac8aa70f7a)))) (q (q (q (w 0x6d6414846d04d6 0x177c20a828702dd 0x1c4435284f30bba 0x7b657086690cc6) (w 0x1faa0dac1b51049 0x1c1433685cb07e6 0x9ae49988210af6 0x74a139c5f90cd5)) (q (w 0x29d41bdc561073a 0x1ab434c86bf083e 0x208c17c86630cd2 0x208457085b10c96) (w 0x14f42fc86050c06 0x18b431585330a7e 0x1c0c392896b11f6 0x132427386ff0e02))) (q (q (w 0x204c40e81590f7a 0xe76151846d0fb6 0xfe632585c30c59 0x134414839d0369) (w 0x2b82026c82b104a 0x7b20dac6050c06 0xbe417b853f0a7a 0x19143158627121a)) (q (w 0x1cfc2fc864915f2 0x23ec380896b0dfe 0xac431641ed8e06 0xdec411439d8a7e) (w 0x8ac037868b0b62 0xffc52485cc8457 0x1c14336815f0eee 0xdee193821d09ce))))) (q (q (q (q (w 0xdec4148533164d 0x1b142e6857b1046 0x8740af877707fe 0x1c143368825064e) (w 0xdee415804d09ce 0x14f431682ad0631 0x1e6c1ce81b50cc6 0x18ec414860502ba)) (q (w 0x2a9c32585f70b12 0x25ac47d837b05e6 0x207427387010e06 0xc6c41287db1026) (w 0x20620dac82b009a 0x14c42e6437b88ee 0x13a4382863f0cda 0x8740af877707fe))) (q (q (w 0x2b8417b8648873b 0x17342e5853f0c4a 0x1c14380866d12d6 0x1ef43bb83ff09d2) (w 0x12143cd816102ca 0xe74414847d0902 0x204c40e8327043a 0x2b9c32441658fb6)) (q (w 0x251c55284e8873b 0x594179839d0ed2 0x20a42428a9682cb 0x13441281b502ca) (w 0x13243ae41659056 0x5964158165036b 0x20842d8826b1045 0x1c0c47d862d0a66)))) (q (q (q (w 0x25ac47d83f884d7 0xe76380870304d6 0x4c40968adf1035 0x15ec4118b290232) (w 0xd1c204828a87f3 0x206c2d880771506 0x4b409481ff04be 0x76c17481190262)) (q (w 0x15e42bd88231652 0xb1c5668321064a 0x291c15e815902be 0x57c3bb83ff09d2) (w 0x20641fc8a468517 0x1bfc4a4828b08ee 0x57c3bb83ff09d2 0xa2e56682cf0f36))) (q (q (w 0x1a8c34c841f0455 0x198c41087110d7e 0x171430186690cea 0x6dc2e185330a7a) (w 0x7b417b862d0c56 0x1ef439288fb03d6 0x1bfc382870304d6 0x2074273839d02b2)) (q (w 0x20ac41287db1026 0xa2c41482a30636 0x20ac0268165104a 0xa2a0f5c82b036a) (w 0x7ac2428829036a 0x20940b2815d0f36 0x5ca026c04d1056 0x54a0b2c02b017e)))))) (q (q (q (q (q (w 0x13244f941b581f6 0x8ae1b6846883d7 0x2112135c1dd05d9 0x3ac3ce428b855e) (w 0xfe60ef82f0873b 0xe721fecacf0db5 0xe764228963090a 0x12d220ac1e105e1)) (q (w 0x9c417844198262 0x4c3f044f585da 0x1de22e2c83b002e 0x12f454145db87ea) (w 0x171600685c48c07 0x1a3622584410bd9 0xbb234cc30b05d9 0x17e431346a383be))) (q (q (w 0x2e2420b89a48e23 0x1d7622088048e47 0x2a323f5c95d1399 0x1dfc5aa480587ea) (w 0x1fa45aa477f86b6 0x95417447e9882e 0x4b409487e0934b 0x26864d083da939b)) (q (w 0x125e24b83490931 0xbaa24cc83b0b89 0x244428f45c584ba 0x244615785330c5a) (w 0x273e12a86110bdd 0x4c453986e30969 0xe541cf8655106e 0x20442383db0602)))) (q (q (q (w 0x16dc41f88330af6 0x1734299883d0b62 0x1b144cf866d0af2 0xffc11186ff0e0a) (w 0x57c3bc88451246 0x29ca524c315105a 0x9244238a978602 0x13c42ee85e30bf2)) (q (w 0x12d406a84091086 0xe7c41a88370262 0xf741ed835b072a 0x13ac37f899f0e7e) (w 0x20fc41e83f50102 0x16b42d485ab1066 0x57c3bc8a491082 0x292618a882d108a))) (q (q (w 0x2a9617e82fb0931 0x2a9e17680c105d1 0x203c4a0808d0bb5 0xf941f083928bb7) (w 0x258426784b50772 0x72402243e18962 0x25842584115822a 0xffc4cd8a2087cb)) (q (w 0x14843a085dc9283 0x266e13a825e8e83 0x1ccc56fc5790b95 0x11940b2846895cf) (w 0x28d607a8a34964f 0x7dc5a6c2710621 0x2dce14b82f096cb 0x5da5cecb7b08d1))))) (q (q (q (q (w 0xc940b34b9f817a 0xe0c1ba4ba18586 0x2e9623584671747 0x17d25d3c4270be9) (w 0x2ea621385ed04ea 0x2c625d5c1130935 0x12144fc4bad83ba 0x3ec07a87f4975f)) (q (w 0x28ec22084689763 0xbec12f4bb386da 0xd4a5dac2ed05e2 0x117c526436786ce) (w 0x9e426f84ec976f 0x19541e884da89db 0x17bc1708bb98cae 0x2ef64dd88c49777))) (q (q (w 0x15da5d7c2ad175d 0xabc4994bbf8af2 0x8e42714933890a 0xe341c284689783) (w 0x9dc19082d29787 0x2d1a5e2c63b14ce 0xa45d14bc78c9e 0x15da5e4c46b08ce)) (q (w 0xea61d484b307a2 0x19525e5c1fd0b4d 0xbb4175856b0dc6 0x154e5e18552979b) (w 0x54a5e7c49b08cd 0x17b25e8c12b017e 0x3cc49f4bd38c1a 0x2c341754bd581f2)))) (q (q (q (w 0x2f5e1f384b4961b 0x1d5c21984430965 0x24008810097b3 0x2f765ea815297b7) (w 0x2e7a5efc4b70965 0x2f8614f829b01f2 0xf923aac7550c8d 0x28541a484cb15a6)) (q (w 0x17e4242866a87cb 0x2b4e0e88aa68cd7 0x2762323c57b0c8d 0x4f2034c06900da) (w 0x177a036c11b0192 0x183454349d989e2 0x2f9616f857697c7 0x165432986550796))) (q (q (w 0x19542548be497cf 0x194450344a98ca6 0x195c17084b28ca3 0x12a42b4856b0ca2) (w 0x2f9c19b8b33081e 0x1a3430685ef0bda 0x143c25480ae8ad3 0x17b45f3868d0ad2)) (q (w 0x1952254c60d0bde 0x14343ac85970612 0x18ec533863704de 0x17b419b80c50952) (w 0xf72254c60d0bde 0xfcc3c0456986b6 0x281e1b880308ca3 0x20b25f2c3f70b99))))))) (q (q (q (q (q (q (w 0x1ce24c9c9031326 0x2684275473987e6 0x20625f3c3f31343 0x20f25f4c835062e) (w 0x20ca5f5c821062e 0x20925f6c817062e 0xfcc1ed4bef862e 0x12f448f84a497e3)) (q (w 0x74c332869c923f 0xa6c15e861e8d3b 0x239412c87e70bde 0x343614bf3908e) (w 0x325fac8c30026 0x1d625fbc231045a 0x6b25fcc231045a 0xf6a0d6c21b0b72))) (q (q (w 0x2fee25287318e62 0x2a0a5fec9470e8d 0x105c5414bff88ea 0x2fee1cf8bfa9803) (w 0x211a601c39f123d 0x301625b84c70cb2 0x10d2603c12d05d9 0xf6a604c4ab0886)) (q (w 0xfdc1cf8279123a 0x195422784fa9817 0x2882607c659181b 0x18a23fec39f0ffa) (w 0x1d5431449e593ca 0x304600b89508eab 0x21540eb81dd001a 0x340098c109827)))) (q (q (q (w 0x14cc3aa4c1190aa 0x1f9c30f47558af6 0x305642e861f8bde 0x295a60bc09512a1) (w 0x1d840f54c1981d2 0xa8412485df0e7e 0x7ae2fc80e905e6 0x217427883070f82)) (q (w 0x304442f88571832 0xfd40408bfa9833 0x1f043bd88510992 0xc1c0ad81190262) (w 0x20440d5802702a6 0x216c2d685af109a 0x187c42e85f90eaa 0x3a46088c190522))) (q (q (w 0x215c32182a3057e 0x9dc179855b0dba 0x270a5fdc15d10be 0x9dc3218bfb138e) (w 0x12ec3fe49c382ba 0x216c08c813110a2 0x39c2d7890102a6 0x271e10082f3012a)) (q (w 0x15ec08984c916a5 0x16bc3bd885b07ee 0x271c0d6808d132a 0x7c40fb83070f82) (w 0xb0c16889931822 0x270e0ae82771386 0x56c3bd83f7123d 0x48442887c1073e))))) (q (q (q (q (w 0xbb442d81190262 0x264c10085af1202 0x2fee4c98c13138f 0x3066071812902a5) (w 0x4c4557839f10a1 0x39c018815306aa 0x15ec2998c1902ea 0x271c42d81dd042e)) (q (w 0x72442f85af1202 0x270c42b884b05a2 0x271e0ae89930402 0x1f042fc84c713a5) (w 0x21742bd853310a2 0x187c42d81310242 0x190c15185af05d6 0x270c2ad86dd10ae))) (q (q (w 0x247a4e9c15d10be 0x274a557c39f07ea 0x271c5fd826f0592 0x271e0ae89931386) (w 0x306e4e389c31391 0x3a460d80c10541 0x24460b4c1b938e 0x307607482a0982f)) (q (w 0x13a260fc475109d 0x1dec2648c2187ea 0x260c0aa815b0f82 0x177c3a3894702a6) (w 0x295c42e85f909e2 0x131c5604c2381d2 0x217442887c10bc2 0x46452b81310242)))) (q (q (q (w 0x213c57984091583 0x3096074846d08ea 0x1cfc52b89d910b9 0x3a4612862b0ea6) (w 0x295c42e4c239846 0x308e0748c230bf2 0x213c612c11315e5 0x21744288409082e)) (q (w 0x57452b81311582 0x9246114c2781d2 0xb0c42f8c1b183a 0x57442b82a3138e) (w 0x190c148861e938f 0x5742fc885d0c46 0xb54137861e9837 0x190c2fc885d1836))) (q (q (w 0x6f42ad86dd02ba 0x274a60dc623138e 0x5744c982d504de 0x274e31189c7037a) (w 0x1d061ad84170e81 0x2bca542c4bb1509 0x11ac5148ba39746 0x1d044278a850812)) (q (w 0xf5c0c9885709e2 0x2e8c2354741873e 0x188c3a08c14950b 0x271c4e9829101d2) (w 0x5742ad86dd1836 0x241c31547418c86 0x131c4278475120f 0x55408987c115e6)))))) (q (q (q (q (q (w 0x6aa5d1c15d0546 0x245260ac0270132 0x192429d83fb05ee 0x1bfc3b0862909d2) (w 0x2524240847d11f6 0x4642518a830dea 0x10242638c1502a6 0x56c5d187c10ef6)) (q (w 0xa8c3a0884d02aa 0x3a43f188531092 0x6f415a8c1103ca 0x215c60d89c713a6) (w 0x3a44c043fb82ba 0x120660f84d088fb 0x84c60b812b05cd 0x214423e80270356))) (q (q (w 0x5744e9829107f6 0xfee4e381bd1386 0x217c16182c917f5 0x270c4e381bd07f6) (w 0x4b44a843fb82ba 0xfd4397447d8252 0x1d064e882d48a77 0x270e17881f105d5)) (q (w 0x1d0415a82911822 0x11f23a0c1bd02ba 0x69423e49c7834e 0x12d20d2c9c71326) (w 0xe7c42882f1018a 0x1bfc4cf83db072a 0x84c60b83f509d2 0x54c264807b132a)))) (q (q (q (w 0x56c08787c10ef6 0xfec0d2899302aa 0xe7c39749c782ba 0xb0c3a049d387ea) (w 0xfec0ae81a5138e 0x271e2db884c8e83 0x464557813110a1 0x56c3bd89c702a6)) (q (w 0x27125d1c1550f82 0x31417882eb03ae 0x295c21949c5982e 0x264c04d876d166a) (w 0x12d42598443138a 0x2ac421949c582ba 0x110c178899304b2 0x12cc008805b0122))) (q (q (w 0x21441ca89c5096a 0x1ec0a789d307b6 0x13a437f899f1746 0x13244e383d707ea) (w 0x43c08987c10ef6 0x190c0ae815502b6 0xfee3a083fb0ab6 0x54c1508249184d)) (q (w 0x217c52b885d0bf2 0x1d060ae89930586 0x1dec2348c1f13f1 0x16a442d815b0226) (w 0x214401787c1098e 0x4c423e812110ae 0x1d0414882f1034a 0x76c161885f0546))))) (q (q (q (q (w 0x264c15f82b51822 0x1d060ae83fb10b2 0xa44013847d05e1 0x102420b8a36938b) (w 0x11f456088510052 0x92452b885d0262 0x11a424049c78542 0x1f0417980290226)) (q (w 0x17e44e382ed060e 0xb0c42f8a5710ba 0x21640ed8741138a 0xafc15a8c1107f6) (w 0x7aa240c15d1326 0x254402e857709de 0xc1c0fe87c10902 0x95c2fc89c705da))) (q (q (w 0x271452b82a110ba 0x304442f81db0e82 0x264c15a82c3057e 0x7ae0ae83fb10b2) (w 0x120642b835b109d 0xfec42c85b503d5 0x9dc17441eb82ba 0x27162da88588e83)) (q (w 0x3a44e3c5b51325 0x5741fd885903d6 0x1954306825e83d7 0x303459c43fb85d2) (w 0x96451bc3090b2e 0x30440ed830905d2 0x264c15a82c3057e 0x5740f588610b6a)))) (q (q (q (w 0x2b06478851c9563 0x2ffa50bc8fb142d 0x245c37b4b39882e 0x1ec4e98994922f) (w 0x2fee1848b3c9747 0x12d451880990771 0x306410b899297ff 0x284c27d4c0d84ae)) (q (w 0x304449a81f51427 0x303412f82c3057e 0x7ac43082ed05d6 0x16dc42b4c0d82ba) (w 0x18a41cf8533109a 0x1cfc37c8753094e 0x166c2f0885b0e8e 0x113c4278659082e))) (q (q (w 0x1b8c27d8a0515e6 0x217c124885d0bee 0x2bcc59c884e8c53 0x167426d84b70892) (w 0x18a432b86551812 0xb0c15f885f1822 0x7ac43082a304be 0x46442e8ab110b2)) (q (w 0x168a314c15d10a2 0x19540f183d10b5e 0x78a60dc9350cae 0x19640fa85a30b5e) (w 0x307660d834d089e 0xb0c1688c131325 0xba460d8c1d09f6 0x4c409481210c52)))))))) (q (q (q (q (q (q (q (w 0x7ac4308c0d025a 0x306a314cab102ba 0x9ec17582e9025a 0x7ac430862904de) (w 0x86a314cab102ba 0x303623e82e3012a 0x214420b84bd1721 0x2a141fb83e1109e)) (q (w 0x38c062877b0226 0x97c04a8091011a 0x212c42a82f10436 0x1f0442e8ab110b2) (w 0x16ec0e481cb1272 0x16e442b82011202 0x264c60685af10b6 0x30440e181bd057e))) (q (q (w 0x9dc0f588610612 0x2542071c15d0c52 0x77460c815301ce 0x303407183e1842e) (w 0x70c15f81bd1326 0x18a413b83091822 0x38e0ae81eb10c2 0x3a44ea805b02a5)) (q (w 0x262a0f5c3e11326 0x2ddc52c8993182e 0x38c558815d03d6 0x804557890083d7) (w 0x10c21f0c15b0ef6 0x29a43f3811308d2 0x295c0d2802f0dba 0x1f041f0899304b2)))) (q (q (q (w 0x4a409080e710a2 0x7ac08c847d0262 0x574558885901c6 0xbc40ed876c81c7) (w 0xc544e1880883d7 0xa4415f82b501c6 0x84c60c43e1968a 0xfd4448462985e2)) (q (w 0x251c18f84e90452 0x19243b587690d6a 0x262e25e89d28ed7 0x1e2c3c685f90ea9) (w 0x1e543c887930f1e 0x270e1fa87368eab 0x2d14148862907c1 0xd6c2dc86bc87c3))) (q (q (w 0x13ac37f899f07ba 0x26d449f83f508ea 0x24ac3f786cd0036 0x1ec04a8091011a) (w 0xb0c071831502a6 0x16c427f462987c2 0x23ec31685310a5e 0x2c544e084eb0e06)) (q (w 0x1cda542c829102a 0x11a440c89c106b6 0xa452b8a851042 0x206a542c07b004e) (w 0x2ac625b84bd0966 0xe9c41389f31285 0xbc4176825905e6 0x26cc0ec82c31052))))) (q (q (q (q (w 0x38c18a82b51012 0x13a4380896b057e 0x2a144d9805d1562 0x44c3de877707ea) (w 0xb0c151815502b6 0xc541f0892b102e 0xf860a9862901c6 0x20fa314c9d30ef1)) (q (w 0x57425e8ba30b6a 0x2a1607183131206 0x3145d1c21705e1 0x1ec1ed8395096a) (w 0x75c1688498981b 0x31421482f112c6 0x13a427584b70962 0x2744606899f0dfe))) (q (q (w 0x1de44a28a85106e 0x2544ca85db0f7e 0x5740a9815502b6 0xc4c1f08903062a) (w 0x1d02168c10f01c6 0x16ec41943e184de 0x77c41f8aaf0bb7 0x240c0ad87790232)) (q (w 0x4c441b81210f7e 0x1d06071831305a2 0x6f410d4a8587c2 0xfec4234c0d8386) (w 0x172c17982f50af2 0x1c1435a866d063e 0x8a41ff84e90e16 0x303416a85af1082)))) (q (q (q (w 0x1de425e8741150a 0x25441b87bf02b6 0x273409881290242 0xc4c0ae82a31206) (w 0x186a16ac2d101c6 0xfd444b43fb9426 0x1bfc18f84e905ea 0x186e37d89490d6a)) (q (w 0x1d061fa83ff1121 0x239c4728b39114d 0x1c2c35a831f05ea 0x1024579874109d2) (w 0x1d5230dc61b0946 0x186e30d879505ea 0x15ec29983ff14ed 0x1f4c3e887710bf2))) (q (q (w 0x1f643ea87d70f9e 0x12f43ec461b8c36 0x186e30d87558976 0xbd426485f90ed5) (w 0x22d43e587851166 0xfec32a861b116e 0x3a408c813114ae 0x7e411781550226)) (q (w 0x16e42dd821d03ee 0x6842d7821b0b6a 0xad416880e30546 0x262230dc2d50586) (w 0x1b3c3f786cb155e 0x46409681290036 0x16ec0aa815b0ed7 0x1d8c2e649038b6a)))))) (q (q (q (q (q (w 0x284e14882e88ec7 0x53c168861b1205 0x2524547461b85a2 0x285c2f849038946) (w 0x139c413870304b2 0x309440c89c1082e 0xb0c41482a30812 0xb54098881b097a)) (q (w 0xc5416881210f7a 0x8ac40b4a1781c6 0x2a0c481846d1382 0x26cc3de84bd142e) (w 0x206c09681290242 0x38c18a861b0262 0x3a416182d10232 0x16bc123422b85aa))) (q (q (w 0x4b44da81a10436 0xafc61280c302b6 0x2544da424781d2 0x4a409680e9048e) (w 0x230c25e8b38848f 0x295c46287cd1156 0x202407481a1001a 0x1fc44c3861b862a)) (q (w 0x4b40988121048e 0x8ac0c888090252 0x464071831502ba 0xafc16182b505a2) (w 0x186a115c2d501d2 0x1fc40ba81310242 0x17c08c81910252 0x12f44e08a82848f)))) (q (q (q (w 0x4c440d8119142e 0x75c18a81210f7a 0xb0c15f822b048e 0x38c16882d5056a) (w 0xbc0898b2681c7 0x4a417281750542 0x44e074899100be 0xb4416a822b01c6)) (q (w 0x8ae117816681c7 0x91e491865109d5 0x26a15ac2230d89 0x305215fcbc90346) (w 0x1b842f742d194fa 0x186e299873885ab 0x1f5c3e787d30f8e 0x22c430d88ac8ca3))) (q (q (w 0x194430188b5110e 0x261e24286029207 0x285e3eb84850f2d 0x29de45a84850f51) (w 0x205c3bb8aaf1045 0x1e6a53ec81b0f7a 0x20a440d87bd130e 0x2a165e18556930f)) (q (w 0x2422547c4851385 0x307e4128c1587fe 0x270a611c08113a5 0x307c4104c258102) (w 0x307e414879b0eee 0x11a4018848b0229 0x2ede2f48bb6984f 0x30a623386330bd9))))) (q (q (q (q (w 0x18a641f86291065 0x11ac23683551385 0x2bac3854c2b88ce 0x30b64cf83da95d7) (w 0x275a617c5b91749 0xe7c1ec4c3181ba 0x30d61cf83da9867 0x6a61bcc0d0359)) (q (w 0x30e604a808d0122 0x6c189815f12a1 0x9dc1734c3b8fc2 0x6b419282d304de) (w 0x30ec0ee8c3d981a 0x38c07d80fd029a 0xbc5ce4c3b9872 0xfcc6014c3f9452))) (q (q (w 0x31061f9891e9807 0x310e42c8c0310b5 0x311642887c1109a 0x20fc42082f50ff9) (w 0x1efc41b8c05108e 0x168462283131066 0xf840ef85af1836 0x62c13d82770b76)) (q (w 0x4b409081310232 0x301661c8c3b02a6 0x20dc41f8c031081 0x311418988330f7e) (w 0x30342dd81df0b5e 0x4640718c0505a6 0x30ec0a981210262 0x31043c74c059872)))) (q (q (q (w 0x16ec3c085af073e 0x1e143b885b50f1a 0x4c408c8c0502be 0x30e461d81530242) (w 0x1e341178758980b 0x300c4604c41917a 0x1d6444588ab0f9a 0x16ec6208167045e)) (q (w 0x86c19285af0b6a 0xa8413782e5181a 0x30144da89910342 0x46409681310242) (w 0x38c61c8c3b02a6 0xa8410982f09807 0x31c2334c0584ae 0x139c5ad8564818f))) (q (q (w 0xee25adc4bd073e 0xbb261dc4b51462 0x1dec1908c41842e 0x23460287790626) (w 0x300c09480f502a6 0x301604a81529807 0x2ffc51a4c4581f6 0x285462281750852)) (q (w 0x28d60ef81dd0262 0x5d407a821702a5 0x23525ffc1dd188a 0x232c46c87af182a) (w 0x2164189883e988f 0x211c26486289893 0x241a625c7bf106e 0x2254626c4850bf2))))))) (q (q (q (q (q (w 0xa8c25d89d30f4a 0x17e44e54c4f81c6 0xfd426489ca98a3 0x15ec2d7887a98a7) (w 0x158c2bc89711106 0x12f427486ff0e4a 0xd0c1a284db07ea 0x16ec431839f0f8a)) (q (w 0x3f44da4c5590d6 0x2544189883118af 0x2ffc00c887718aa 0x7740e88c03188a) (w 0x27325ffca3503be 0x4a44da89510626 0x316e0d082a098b3 0x300c04e80e302cd))) (q (q (w 0xb1c166800c98bb 0xc41c7811498bf 0x11b4546411588d2 0x1bcc25384091566) (w 0x31861cf83d90da6 0x22c462f8c151169 0xa8c45587a9115a 0x31963a08c6098c7)) (q (w 0x224462f8c151129 0xa8c44587a5111a 0x22f462f8c4698cf 0xd546318c6718ca) (w 0x16bc2dd8215022a 0x27407182a30b72 0x20ca623c1df03ae 0x1efc41b883f155e)))) (q (q (q (w 0x28d46238c0298bf 0x5d462a86ce988f 0x5340948c5d188e 0x300c5ff8119029e) (w 0x28d40ef81dd03a2 0x54c07a899697ff 0x56462282171252 0x265e0ee8bff0242)) (q (w 0x25460b83131289 0x24a461e49458402 0x2ffe004812d0122 0x251460683e105a5) (w 0x59a61ec0e3132e 0x3f44da8c450242 0x2ffc601809d187a 0x86a61ec0e3132e))) (q (q (w 0x3f44da80950342 0x1f6425d8a82988f 0x1a409d4c558c06 0x191435d80d9087a) (w 0x25ac17b817d051e 0x6dc29a86850d56 0x1ce438587011282 0xfd427584c90d8a)) (q (w 0x22b445888b70af6 0x1f2c3d488af106e 0x315443488a90fe6 0x1f1a09dc0e30546) (w 0x4ea21ec8870c06 0x318c1a981e5077e 0x2eec21e8c551156 0x92412f848b0c66))))) (q (q (q (q (w 0x1024236844105b2 0xbc59383e105d2 0x16ec37081931452 0x4c42dc85af0b6a) (w 0x3114606821b0232 0x300c007801d012a 0xc94623832102b2 0x265c0718bff187a)) (q (w 0x30dc0a782ec8277 0xc941908c470276 0x38c4cb8bff187a 0x265c1908aa68277) (w 0x30ac4ca4c378276 0xafc5a24c3d80f6 0x300c04e8c3d0016 0x54c04c899717fe))) (q (q (w 0x30dc09d80f50252 0x3141784bff81c6 0x4ec0948bff1807 0xc54404413b932e) (w 0x2a8c54149979822 0x180c3e04bff9036 0x11b45ff831510a2 0x28a4017840908d2)) (q (w 0x4c40948121136a 0xbc41748119025a 0x4ec4c980fd0522 0x265c183816697ff) (w 0x30de4c980e30582 0x209c2428aa304e5 0x20a43cd882b1036 0x9ce17980e30546)))) (q (q (q (w 0x217442f84bb0cd5 0xc543cf88511272 0xa8c0b3830b04e6 0x9ce61b82f301c6) (w 0x11a401489b5010a 0x2d1452b84350882 0xa84170815304de 0x19ae09d899301fa)) (q (w 0x3f404280891369 0x260c1fa89a0986f 0x178261ec07b0ef6 0xfd42758bfd97fa) (w 0x20ac41388170bf2 0x30f418a88290eee 0x25c014846908da 0xe5402e82c1136a))) (q (w 0xc1c18584b3132e 0x10243358167028e 0x30dc137824914ae 0x2d1415082e102a6) (w 0x4ec4c980e301fa 0xcd7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(30,7822338328240803946633),(38,1135039060446134318),(41,124824321182498850242396171),(52,16616688715103144019930474951534026758),(54,85837127803408787347546131),(79,508963938403745840),(87,76473745663678469111447756),(90,130869245464505973024653331),(92,534854176828931903333271257224),(99,4361238055520995901577171056115859),(106,1094495120404332698),(113,1515673),(119,68916704736828746720551047),(137,7932933218242961563801),(138,532374065546827429634485895303),(157,14429921455),(164,121508719665298),(178,950366185211486346),(180,80273610948643),(183,1378131176279400466),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,14905419600110310195234),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(202,10846928735012546469894),(203,10847144912192706764806),(210,1040437078247301184),(212,1035929631336022183),(213,1035923583082487942),(214,55012618834602977764950150),(217,7302553858654636807934968194465862),(218,118207835914375),(233,1342097980676988938),(234,1342130966160048171),(241,1053937981860438154),(245,7785327735508225441939),(246,480499473734255572127530993747382554083357),(271,1080959577744744497),(272,1080943079768596527),(277,7084346957657390940312),(291,1585380328196677720),(294,12470512453668838203410),(303,1089971177462849682),(309,103365838323851),(313,599228872555694056692145045648),(316,13577366650333239574576),(318,2941263),(324,11289664106879730769938),(325,9150404751430072582169),(326,1094492919233298567),(339,1116976274834137143),(340,14765744338),(346,508966137426731025),(351,35727262202822991638791025948517023878),(354,869296444452053116),(357,1139544862318100653),(360,64987511369134769202970767),(362,1099011912761753775),(363,1116998273120780440),(365,1116994424628682904),(396,213859307012142),(413,932329795328557102),(415,14499591248083033849922),(431,12322888955985366491143),(433,12027736550504451858438),(434,8966104026902922125513),(435,69823878766432928203858114),(437,1040450275608510671),(440,1035945575865450695),(441,977398780709625990),(442,1035941177416278150),(445,963865983741968409),(447,1135041812513890484),(462,1116992773280178230),(467,9334903783343110029358),(468,8670987648569556943002),(470,74961333870937287085834423),(474,1053962173398221003),(475,981897982156300426),(476,1053955576194228362),(477,1053962173263995018),(478,1053962173398212746),(481,1504253408134668358),(482,563009332955283485),(484,126941195970631135958482956),(486,626472924476817990714052501698),(496,12416622762),(497,972895731106570443),(498,9335079442422892560538),(503,76171514204269013099806900),(508,129204563075226),(509,9150688575525389566132),(510,1508741613324009520),(517,2028466291749516060052333485178886),(518,1121523863249158325),(519,9003105606939157643476),(522,129204562903179),(524,14698561738),(526,12470512451469747757074),(527,194621209362531),(530,13577366650333239771215),(535,1089990970954121427),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,1089990970954113170),(542,65894057930165584241737754),(543,113811131285550),(567,133602676686913),(574,105563519238208),(576,8486466149785069477952),(580,8412692696941886718105),(584,9187505488733100589209),(587,136354006220952),(588,819754099772031030),(596,1139547611231772898),(614,8412710713539151020189),(616,563013731001794589),(622,138553297944732),(623,3023201),(625,106115221553325),(630,37783101309053563637989424),(633,194620672491619),(634,12148097178),(635,1117010361103884343),(637,1117027414004367540),(638,16242229475),(639,133056612294850),(641,125903880405126),(644,13724918087124272185396),(668,20106703344301110340738612848971055138),(669,414374601393577998),(673,13282196222757367775272),(674,22482223184),(681,9150666052579047956630),(682,1080992019110232232),(683,1117020816129196200),(684,1117024664621220008),(692,12322888959833724805134),(710,544999333566283856),(712,13208413754460270772294),(713,414379550068850710),(719,1135039063399416012),(720,1135039063399415980),(721,1080994218401956012),(722,1135037413930401964),(723,1135039063399170220),(738,133603280502931),(749,100067302817846),(769,409875950105501722),(772,7084297404314104045593),(773,13724936101522781667380),(781,4464621031976145190991),(782,1135041812513849524),(783,9298276039463032791218),(784,1135043461982617780),(788,579418204780531533815547871246),(803,14020088509751939129404),(808,614090803521155595299235495964),(813,14351864145614343323654),(814,106115221528747),(815,14499438098204019736582),(816,14647012050793696149510),(817,14315123789751604543522),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,7933050316782283727014),(822,3481969),(823,28790456400),(824,3547439),(825,37782916774058281973399612),(826,14499591230488700059682),(829,3514641),(830,3547409),(831,14647165183078376472610),(832,3547417),(834,3547421),(835,14794739135668052885538),(836,219906620964910),(837,128452353245149422426865676),(838,133605831155925),(839,126034796753829742013726740),(840,1860035030454681622),(841,3186983),(843,487301465229079083184048208329127470645254),(844,139099630706842),(846,163421989456102916485516705798),(847,3350827),(848,2810191),(849,129205234163866),(850,3186995),(851,1801469541252227090),(853,3547447),(854,3187043),(855,136905506832565),(856,80273610948675),(858,3547457),(859,3318099),(860,2028448957264014187361744988487686),(861,14942313105852063088706),(862,1035908187906162790),(863,15052993570294320398402),(865,1089951383434608754),(866,508966137426739217),(867,1080944184179867760),(868,8966153548904489402536),(869,702641815480746012),(870,1116972981198831736),(871,1053922586415644778),(872,118209178165313),(875,3481935),(876,2974031),(878,15705358563),(880,15235301551),(881,136355885244595),(882,8855486620552901755047),(884,23019094104),(886,3514711),(888,4169378540207890579470),(889,3416411),(892,3514715),(894,136355885326525),(899,106115221553213),(900,3394597270315533418566),(902,100949254004974105169363023),(904,13872514559911175979096),(905,12953469085),(907,1049444828667314345),(908,3481959),(913,34760011924706101771681818),(914,3383659),(915,3416427),(917,32342381650910976496189482),(919,414375151485403150),(920,1562793056464879630),(922,869295345343209638),(923,396360752975888398),(924,508966138500808783),(925,1035923583082487945),(927,3383667),(928,131955220422673),(929,3449203),(936,824256598411174023),(938,138548934844507),(939,120410617757835),(940,68915929865480813025755282),(942,981904030141407383),(943,1053937981860438171),(945,508963938672181296),(946,1035943925054292115),(949,8634004053791618498694),(950,128657021845651),(954,11326598117525976858630),(959,284757342233196325944452268046),(972,684627416971264024),(989,133605831188693),(1006,63143380714055553733164956448631521340),(1008,819735405792378934),(1010,968379483135492160),(1011,133605831123122),(1012,284757342233196325944452268058),(1013,1544801199621603384),(1015,927821796849270862),(1016,963869287847886934),(1018,981864992377716826),(1020,12617924765),(1022,309519165923766794971609792538),(1024,124806851911818),(1026,396360202884530193),(1027,1053937981860438159),(1028,810743601982406702),(1030,1135006073687965820),(1079,134156727500883),(1140,1094495120471548102),(1141,864786795631353905),(1142,1080992019110232241),(1143,1612398074985767010),(1144,3383655),(1145,1117019161626460249),(1146,8486186887577791701081),(1147,1117024659184681049),(1148,103366039625875),(1149,3449209),(1150,133603012305043),(1151,1117012018828288152),(1152,105558351282222),(1153,41210936217155580590124869242357170202),(1154,1657386792527921231),(1155,544999332760977464),(1156,4464621029225822355481),(1157,544999332492476472),(1158,13872496542763753201752),(1159,12322934004626561294410),(1160,299615645461891774238419107865),(1161,1080990364070625361),(1162,2028448957264014187371642338213922),(1163,1562805702123634726),(1164,69519986937908557633470598),(1165,1094495670428688586),(1166,3023183),(1167,409871551522119706),(1168,133603280740522),(1169,193521630511121),(1170,1585386929964130384),(1171,1094481374092542086),(1172,118209782169742),(1173,113809252540462),(1174,118211527385238),(1175,950360688727310483),(1176,36574175493949131160223792),(1177,309521583996834513705014525977),(1178,139104596893867),(1179,1121523864993988761),(1180,103914385932352),(1181,1589814654229069838),(1182,3121505),(1183,963850593868234838),(1184,37783101309053563637825553),(1185,9297816617319285096494),(1186,864791195758510223),(1187,3514721),(1188,3383643),(1189,414381199403335706),(1190,3121499),(1191,1134987379708313724),(1192,864771402066083904),(1193,8080588240571584856128),(1194,127005270818862),(1195,14765744323),(1196,16980418780),(1197,3449175),(1198,3383639),(1199,2028466290842674116885172300431366),(1200,9335079443522806939842),(1201,1117010367546597430),(1202,2892119),(1203,1589819052812451862),(1204,3394597274163891191830),(1205,3416445),(1206,9187573042176412975271),(1207,7896075762191498395694),(1208,139104060408001),(1209,14315123807345938333762),(1210,1139547611231617208),(1211,16980418748),(1212,106115221569709),(1213,133606032556210),(1214,139101174382746),(1215,97866870808715),(1216,14698070158),(1217,864771402401169472),(1218,78624410157102),(1219,614084152362887196401167876122),(1220,10402971738),(1221,3948013102772590354446),(1222,96217603424395),(1223,11745280139),(1224,14430003350),(1225,12886393006),(1226,105565331251278),(1227,864790096179986600),(1228,113811198787734),(1229,1103514961828012178),(1230,1139547611231699122),(1231,3383631),(1232,396360752975921166),(1233,2842967),(1234,133603280724138),(1235,2941271),(1236,990912328639307915),(1237,8929260079443331440723),(1238,9297942725251046023214),(1239,13208413754460270542886),(1240,6937411093080245723315374108360718),(1241,783706608773414958),(1242,7932924192900087103622),(1243,16309330130),(1244,106115154485418),(1245,16711983288),(1246,101167351906451),(1247,101167351931027),(1248,1117010367009726510),(1249,396360202615660558),(1250,105564861186112),(1251,15772156086),(1252,103366375194771),(1253,4464634533977390506009),(1254,100065961099318),(1255,136905506963637),(1256,12416622746),(1257,3948017612972642934798),(1258,8966171562752638926986),(1259,3122240455364105195389349438561857214248787978),(1260,13651113095330943262770),(1261,13872496542212319518776),(1262,1693419988129865753),(1263,11946639421),(1264,3416435),(1265,1670901989993283640),(1266,36574286205938771480215602),(1267,1612380482732572742),(1268,34760417784597621097512998),(1269,1103514963975757970),(1270,3121521),(1271,13651153631026661179442),(1272,1135028616293875868),(1273,14020088512500852293692),(1274,10335928343),(1275,1711436585663037469),(1276,36574175471424535953604625),(1277,1657386792259018769),(1278,13872496541113814548536),(1279,7505387898412236316570225952514146),(1280,1657386792259026961),(1281,13577348635934461394961),(1282,1117027414004408500),(1283,4665484109443757495728421985124487),(1284,120960977617043),(1285,3481963),(1286,869298094457880745),(1287,932350686452187279),(1288,14698299562),(1289,846778447053537447),(1290,14698438810),(1291,1116978479696125980),(1292,9298086821201158496334),(1293,828762948696940713),(1294,1053940181017772170),(1295,139104597278913),(1296,14020088508102268911676),(1297,414381199403401290),(1298,9150449786876590481433),(1299,3449191),(1300,118211594215559),(1301,8412710712439907877058),(1302,936862535503896711),(1303,972895728220422279),(1304,120410617782426),(1305,75264598406563314047271062),(1306,120410953081003),(1307,9335169527061300019373),(1308,120960977158227),(1309,968389382498336903),(1310,9150449853405299318936),(1311,9298280542513307254996),(1312,13872496542762007986201),(1313,113643639274792352479641625),(1314,9002983991055238496320),(1315,874060931337305936670510252112),(1316,1116992769052033071),(1317,7084382990303103352984),(1318,75264635363109006095352008),(1319,1035929630799093894),(1320,8486326530506415587462),(1321,1094492920239800467),(1322,1040449725516931207),(1323,133602945056918),(1324,133602945089690),(1325,106114483306650),(1326,9039899997201130422428),(1327,1094495120471548054),(1328,1508769654561849426),(1329,1094498968963555482),(1330,1121530462063894697),(1331,136905573990569),(1332,133605831098551),(1333,84629271881429188815798289),(1334,2332724719933924086383570313297926),(1335,70730278001252019864174786),(1336,1508756458811572298),(1337,14698381490),(1338,13356005721448725102666),(1339,1117012564556595289),(1340,396364601333694486),(1341,16443154602),(1342,579421832443569236417880375322),(1343,1558314196654440474),(1344,134702322565274),(1345,414381199403401242),(1346,9150634525731381903510),(1347,134156727894199),(1348,1657386792527913033),(1349,1589814654229102662),(1350,396360752975921222),(1351,4464467888692858593294),(1352,11409768509),(1353,1094503914349478027),(1354,193522167414809),(1355,139102919336114),(1356,1035925232752582790),(1357,616566683599825468032359530663),(1358,134156727763127),(1359,25569230936),(1360,62266099870727869073277062),(1361,851275993326510126),(1362,869298644146520118),(1363,12617859219),(1364,129204294123566),(1365,113809789468811),(1366,76171477315282266889027794),(1367,3948013102772590428177),(1368,7453268316782458159133),(1369,118761685926023),(1370,1085473625686343849),(1371,8966176072399915933830),(1372,414381199000731674),(1373,69521204589670402503540930),(1374,193521630543951),(1375,193521630543889),(1376,1860043827621675046),(1377,508966138500841551),(1378,623996742240588306150480822446),(1379,8486331036855090659496),(1380,3023195),(1381,309519165923766794971811274812),(1382,9187347845151943131182),(1383,1950094376806318128),(1384,824254399454986286),(1385,12617670699),(1386,1540278906819895321),(1387,2434149150677748508063339809095720),(1388,1544798451580813394),(1389,284758853980834210783664201807),(1390,14765744330),(1391,1657454962584191024),(1392,20771479616325677961960456857401491490),(1393,1666430276203339874),(1394,1914087023150121030),(1395,1855613346188492848),(1396,3039579),(1397,3936217655110472940055403155513522409217073162),(1398,968389378673074311),(1399,12765628834750780817487),(1400,827042477460455760500823244872),(1401,118761685926041),(1402,9335079443521531822237),(1403,1878069771875745884),(1404,114852565094406983399596124),(1405,104580053358429769665429575),(1406,1022603762376592206078753235018),(1407,8929206035155875692742),(1408,8412683683694915371161),(1409,28790456408),(1410,1139544311555875029),(1411,1139544311555596466),(1412,193521630511183),(1413,563013731270459452),(1414,9335106441478050889866),(1415,139101174317210),(1416,9335146996966924714138),(1417,193522435817501),(1418,1040450275608019079),(1419,1089975025887764626),(1420,1089971176791556242),(1421,139104530219189),(1422,103365502804107),(1423,129205234016395),(1424,12618036865563303231567),(1425,12618036865563303206934),(1426,8633923001094430376107),(1427,7969961822627082592394),(1428,129205569691802),(1429,70730278001249820706291850),(1430,133603012305062),(1431,76473745650164372365574357),(1432,1121502422705299632),(1433,9187505488733838868674),(1434,1040450275608289415),(1435,76171514204260216671240372),(1436,4464630030378501595162),(1437,139104932823221),(1438,1089974476131958954),(1439,76473598085222830704083124),(1440,16242270435),(1441,247603725590029681966163705866),(1442,100616455241875),(1443,1135041812513849533),(1444,1121523865061089449),(1445,1121523315305275561),(1446,9298023808193931870364),(1447,6715398552734161813527),(1448,1062978719843696715),(1449,75263601827462591728549968),(1450,103367400792108542938767439),(1451,1094503914685259949),(1452,14698381482),(1453,32342381646405727399788573),(1454,133603280740506),(1455,8670753388812709716014),(1456,9187564044322335940742),(1457,1139544861915447469),(1458,9298023808193931911324),(1459,118210788769875),(1460,995415378108162204),(1461,139101174382762),(1462,8412710712439840768194),(1463,1094493471136735379),(1464,1121529913046393045),(1465,824252201505603735),(1466,132502828728366),(1467,133602072543379),(1468,193522167373904),(1469,1089990971155439762),(1470,3039575),(1471,84628054112583101765001223),(1472,1080994218402029740),(1473,1589832797848731696),(1474,508963938403483665),(1475,12618090910408166268950),(1476,12618090910408166268998),(1477,8965991421514980868230),(1478,27808651550416138681237526),(1479,1139547609419415733),(1480,264950301641537240492568870991),(1481,1089988771796639923),(1482,1121523865061171369),(1483,13761568335255637671942),(1484,1139544858761240749),(1485,106115220611121),(1486,73148055835491134084399250),(1487,873796744135131270),(1488,9187311815255613735056),(1489,97868280184975),(1490,8486470663288824971398),(1491,1094498968963571890),(1492,1094498968963571893),(1493,1117012018828214457),(1494,8929043883025207804043),(1495,36574175471424533738758161),(1496,981902926401323098),(1497,968391031765778567),(1498,8929093426470473384082),(1499,41377150588619934404338074605753786547),(1500,9335151499467107565724),(1501,626471413319534464678237536411),(1502,15369437304),(1503,1058470170803388525),(1504,132504104665261),(1505,128107534688406),(1506,9187577545776375971992),(1507,1103514964445528253),(1508,8486470663288824971407),(1509,1135039063399170237),(1510,9335169523211398774938),(1511,74961333870937287085457558),(1512,120410684416142),(1513,1139547611231699154),(1514,963870935705796694),(1515,986403781007851663),(1516,73148092724470731120984203),(1517,963870386017198219),(1518,7896030706951422820438),(1519,120410080493661),(1520,873799495061913738),(1521,1139547611231699127),(1522,13577312602188029493265),(1523,508955141706694670),(1524,117659959410774),(1525,126456052432998),(1526,113261912899662),(1527,131953073193015),(1528,1504264403250921486),(1529,76170665433328950593863734),(1530,8929034874177625145458),(1531,8412584591307564245127),(1532,564559297937638673671957897362),(1533,9335142472474495918250),(1534,1589834447854387250),(1535,968379485417455783),(1536,4243165518152600313882),(1537,116009886498963),(1538,96217603424391),(1539,12617859211),(1540,1089992620019769490),(1541,309519165923762284772831928334),(1542,833262149740863630),(1543,9335169527061367193780),(1544,864790096045736000),(1545,7084360468456138932288),(1546,4464621029224211488785),(1547,864787345521631296),(1548,10268860558),(1549,9335151508261589835914),(1550,9335106460720444039306),(1551,614090803521011477914552041518),(1552,193520221151249),(1553,3948017612972643180561),(1554,396360202615906321),(1555,5050852365374812762992500056113287),(1556,75264598406562216347639958),(1557,7933045790085528821774),(1558,1860030631871332366),(1559,7933045820878297940102),(1560,25577393810342749760629556947743772732714110763015),(1561,12322906976431257542726),(1562,12322906976431257542670),(1563,968374534997680271),(1564,96217066496016),(1565,8634062630277010899082),(1567,73148055835466941607329927),(1568,103365838323855),(1569,594281948101389583063862976538),(1570,118209245298823),(1572,128655746842730),(1573,5111746641952664552099922223480846),(1574,4612231017210392805401),(1575,5030547668919231202979990602915854),(1576,37783396492987539472703513),(1577,309521584107388850967010287633),(1579,968374534997622918),(1580,7932964728045780942982),(1581,824256600088952967),(1583,579421832443605265208859377681),(1584,532355022087138615266971795482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872382,get4 s1872382 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872382 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d402e875704e5 0x30dc335846b0052 0x2d1452b82e102a6 0x264c07e82a104de) (w 0x2a2442d42738276 0x21642bb85a90af2 0x12941ca839f14da 0x1bfc38289490cda)) (q (w 0x215c25e860309ce 0x21443e0884d10ba 0x19ae27e88530fc6 0xfc433b808307b9) (w 0x12941d08a6d0cc2 0x139c37f899f1292 0x1ef430184bd0836 0x1f6c40d8827102e))) (q (q (w 0x19aa041c81d1026 0x11b41aa8083062a 0x119c2358a551476 0x216a041c01d1326) (w 0x13c41f988590b52 0x1d0c37f85e309d2 0x12f425186f51292 0x1f04426885d10ae)) (q (w 0x2aa4411466b90a2 0x178c27484f107e6 0x1bd44a487430dfe 0x205c3de84bd0946) (w 0xc54410881b104e 0x11045d98b350cd6 0x2740418409086a 0x4c409089b502ce)))) (q (q (q (w 0x295c4948119025a 0x2ffc1508249168a 0x4ec4c980fd01c6 0x1540a581668107) (w 0x11a401489b5025a 0x3f422084470886 0x26d202ac435186e 0x1542358029180e)) (q (w 0x2d14139808316b2 0x3f40718bff14ae 0x26d202ac13b1326 0xa82041c05b0052) (w 0x4b417289b51452 0x3f423580831252 0xb440ab82be813b 0x2d140638153037a))) (q (q (w 0x2c008812904ae 0x265a04ec0fd013a 0x264c12b81eb13a2 0x3f40948b45037a) (w 0x4ec4c98055013a 0x13340a540c781c6 0x59c245818d03e6 0x7ae07182dd132e)) (q (w 0x7ce27385f917f9 0xafe42e886110be 0x209c41581f31051 0x12dc26982bf062a) (w 0x126c1a380790296 0x614160816708da 0x92413780d103d6 0x295c1508273086a))))) (q (q (q (q (w 0x26d423480270882 0x54c02d8c370106 0x27420480fd1322 0x38c09d899300aa) (w 0x15cc2f74079818e 0xb740c5827b03c6 0x76c36e408381c6 0x20c15b8a33132e)) (q (w 0xbc2348441086a 0x26d415081a7037a 0x1e4096813105ca 0x3f402a809d018e) (w 0x15609d80e31326 0xaf424c83171599 0x5da03cc2cd058e 0xba4096814f022a))) (q (q (w 0x6a40ed8b29154e 0xc840af82bd0b62 0x31e0408c4a8107 0x2eec02683170ef2) (w 0x16dc2d5852d087a 0x10d40c08c270352 0xaf408c8129029e 0x1104236840902be)) (q (w 0x118422f80830c66 0x4ec02a8079066e 0x2ac44e940d1825a 0x206c40b87bd1046) (w 0xef462583170eee 0xcdc0ba8097126a 0xad208ac05b00f6 0x1db408a41eb8af6)))) (q (q (q (w 0x20c068815305da 0xaf4230845f0c66 0xc840af813b00f2 0x54a041c33700aa) (w 0x3ec23480d18052 0x76c0ec876d02ea 0x20ca08ac33705da 0x31e18b8779018e)) (q (w 0x206c40b8c611045 0x18342eb83ed018e 0x7ce15e85ef0c62 0x30244b880c714f9) (w 0xb9436e85bd03e6 0x1e415e81db03ea 0x317c3bc40c78232 0x97a0f9ca7d062e))) (q (q (w 0x7cc2d482e9176e 0xda41b68b15018e 0x4a4234818106aa 0x45408c814d025a) (w 0x63416382bd0106 0x57c192813b00f2 0x20e19b80550642 0x109c063c25f05d5)) (q (w 0xaf404181310852 0x20e02a8321058e 0x18c59983e30771 0x12d45188b591652) (w 0x4560c68131142a 0xdb41f48b9f02a5 0x2e7c55042738666 0x34607d80d0857f)))))) (q (q (q (q (q (w 0x9ce1998273057e 0x18cc12f81790bd9 0x11ac23280f501f6 0xbb417581d904e6) (w 0x4ec03c82c7057a 0x20c02a832102be 0x20cc0408c2a84e7 0x195402683170ef2)) (q (w 0x28ec0f985a90b32 0x119c0c086331666 0x53409681291322 0x20c08a82730232) (w 0x63415e815f0642 0x56409d805500f2 0x10d45e7408380aa 0xf7a08ac347069a))) (q (q (w 0x2a3c46c41f394e2 0x7cc1cf878d0f5e 0x224c627889684e7 0x1d541398781111e) (w 0x764176427381c6 0xb6c07e89b5025a 0x154190808301c6 0x31e4e880c685a3)) (q (w 0xc5c41b43e3884e 0x18c0ba43e99036 0x10f650a84b516b2 0xfa415c82b30025) (w 0xf8a266c7f51156 0x10f40ba805b1252 0x26242668a1516b2 0x10d21f1c0550276)))) (q (q (q (w 0x126c02d846714b2 0x4b41a583511252 0xae415989b50026 0x274c5ba443d81fa) (w 0x13363bb8823009a 0xe7618b839d1491 0x5643aa815f099a 0x4ec02d81e102a6)) (q (w 0x38c041849d087a 0x15419082d107c6 0xc8409682ed025a 0xc5c3f044cd80aa) (w 0xbe432545999366 0xd432d86630b16 0x29ac4ee826d0192 0x23ec4eb81090216))) (q (q (w 0x1c04381868112d6 0x20a424284e70e16 0x203c3bb87bd1056 0x207440987db0f36) (w 0x1ec0a980d7073a 0x5641518755099a 0x1664096804702be 0xc841f1849d087a)) (q (w 0x38c02a808305a2 0x2e5c30544cd8276 0xcf413680c9006a 0x275c084810b13ba) (w 0x1c2c381868111f6 0x20a4558848509ce 0x1e6c40787770f7a 0xe7440e88130fb6))))) (q (q (q (q (w 0x18c2ec815301ae 0x190c17680c700b6 0x1664023812d099a 0xb441f1849d087a) (w 0x20c09d80e30546 0x154190815f02b2 0xb6c2d981e284db 0x38c17682eb04ae)) (q (w 0x121452442d18022 0xcf618b879d108a 0x16b4026439d81c6 0x54c168809a87c7) (w 0x9b4008812901ea 0xc840af80830276 0x2bbc1f4426d80aa 0x17bc204842704b2))) (q (q (w 0x205c41186dd0bda 0x209c2d585ad0b52 0x23ec31585f70bf2 0x139c37f87031292) (w 0x20a402684c9090a 0xa8c3cd87bd1056 0x564041813b01c6 0x15cc36e42d180aa)) (q (w 0xba430f81a7087b 0x2e72266c25914ae 0xbac514802f0262 0x162e07d800b0542) (w 0x1e944828ac90945 0x19ae24288f50f52 0x22d43c983f51571 0x22da335c66b112a)))) (q (q (q (w 0x19ac25e86778992 0x19ae4818a1711ee 0x19de3aa86770f95 0x22d444384851849) (w 0x1eca3aac7a90f0a 0x189624286250bc2 0x189444a83f50f25 0x1d0c37f851f09d2)) (q (w 0x1bd44a482070e32 0x128c13988f30dee 0x16a433b87551506 0xb940ff85790cd6) (w 0x11a41aa80d10232 0xd44220800d162a 0x38c08a843500ee 0x2c004815f064a))) (q (q (w 0x162c12482b30572 0xb441ce80fb099a 0xc84136808302b2 0xee2139c40900aa) (w 0x138400684b31652 0x11a424d83470696 0x9cc098842101a2 0x9b407d800901c6)) (q (w 0xb441ce82b30572 0x9ce02a808302b2 0x1f5c46c8aaf0f25 0x30943c6451f912a) (w 0x2864449458b873e 0x147c315858b0c4b 0x225c0f688908a3f 0x1fb44448893112a))))))) (q (q (q (q (q (q (w 0x202c29c88d28b17 0x14e628285f90bfa 0x23743c88c15119d 0x18b431585390f66) (w 0x1e4a29cc0e30546 0xe5c29c88df056a 0x147c2d486510b16 0x252447d8579094a)) (q (w 0x1c0c19781e503fe 0x139c541800d0dfe 0x1d541a8843900ee 0x126c08a86770232) (w 0xe0c5ac82ed06aa 0x2742358a5508da 0x38c15182731566 0x2c004815f064a))) (q (q (w 0xe7426682b30572 0x9b407d815905a2 0x27604180550642 0x1e42139c5f911ad) (w 0x10d228fc7950bf2 0x25c5d989290262 0xe74266809d1476 0x154190808305a2)) (q (w 0x27613680fb0016 0x281424d84490cad 0x2acc2358a570706 0x7d44b842d19452) (w 0xd2c17484db001a 0x10d424d8259068e 0x195a1cec00b0882 0x295c1508c090dc6)))) (q (q (q (w 0xe7423480d1005e 0x2c15c82b305a2 0x2f340f142d181f6 0x10244c3811905da) (w 0xf4422484da873b 0xe7432a86571566 0x121425e89070bee 0xcf43cd87bd1052)) (q (w 0xa8c16882db07d2 0x564041813b01c6 0x9b400480550642 0x1b8c60d413b813a) (w 0x344175846b179a 0x27409d813116b2 0xc84136800901f6 0x195202ac08300aa))) (q (q (w 0x315c2cc40838b9e 0x16a42d586dc813b 0x4ee5f7884081a3 0x1912136c60d0ca9) (w 0x1d2c35f85090b02 0xe401b86870cd2 0x42408580cb019a 0x1c2c380868112d6)) (q (w 0x211c23b84c909ce 0x1e743df8779107e 0xa8c41788390fbe 0xd6c34842d181c6) (w 0x139c41088170dfe 0x11dc2d585ad0992 0x1e6c02687bd1056 0x2ca413682d1062e))))) (q (q (q (q (w 0x188c03c81e503ea 0x1764176899301c6 0xa8c2d48c1e85a3 0x78c2d8833d01c6) (w 0x2f406382d105b6 0x35c5f482eb05da 0x2e1a19ec0e317b6 0x209c23b839d8dd2)) (q (w 0x53419e44cd8f36 0x1544c9815902be 0x20841ad8b74867b 0x116c02a8be90b56) (w 0x1bfc4ae8993009a 0x1e6c070847709ce 0x1545f480e3062e 0x2c1f382be8a73))) (q (q (w 0x54c17580c700b6 0xfa40988b59096a 0x205419e815f099a 0x257456a840901c2) (w 0x2fa423b84e70dfe 0xc5c3cd899300aa 0x182c48343e781c6 0xb4435b88290e9a)) (q (w 0x57c24e8131049a 0x32437f895d15aa 0x1a0408480cd0196 0x38423b84e70e16) (w 0x1ef4151805517d2 0xc5c3cd899302b2 0x176429c864301c6 0x2d7c0f1424d87ce)))) (q (q (q (w 0x16c49582db102e 0x54c17685c505a2 0x116c19e815f02b2 0x11dc27386ff12ba) (w 0xc5c3cd80e11326 0xf9c02a8be901c6 0x205c2db81a885a3 0x12942cc895f0062)) (q (w 0x4640968129029e 0x1f6c40e833d05a2 0x42406680c91292 0xe401981590f7a) (w 0x1c2c340810b006a 0xd540af87770546 0x139c37f895d08b6 0x1e6c070899308ee))) (q (q (w 0x1545f480e3062e 0x27aa0d4c24d07d2 0x195c1758b11018a 0x20ac126c1310962) (w 0x12dc25e84c907d2 0x56418b87bd0352 0x211a0d4c0551326 0x12f426483e9049a)) (q (w 0x7ac5f9424d896e 0x17ac41f813b1836 0x12d42d885ab0bd2 0xf6c1ad8395107a) (w 0x9c41983f51386 0x31c3f085d9012e 0x267c0af8779101e 0x1efc12684e70dfe)))))) (q (q (q (q (q (w 0x6a43ce847702b2 0x16c03d82eb1326 0x38c02a8be905da 0x20f2168c33d02a6) (w 0x2f5c15f43e789e2 0x57c168800b018a 0xbac4c981a91062 0xcf40a982ed00b6)) (q (w 0x13362db883c85a3 0x18b459480791089 0x13342788515107e 0x210c20b8b890bc6) (w 0xa8c00585c5057e 0x1cfc4ae883102be 0x139c38188fb0dfe 0x11dc0ac87bf049a))) (q (q (w 0x9244c981a90f3a 0x2fa4176805b05d6 0xcf40a980e300aa 0x20f203cc2d107d2) (w 0x18a44e185b106b6 0x1e43f080971066 0x1ec02d82d107d2 0x57c3bc815305da)) (q (w 0x1efc126879d08ee 0x2fa419e81a902b2 0x1e602a899301c6 0x1cf41ee83790b99) (w 0x29433c867b133e 0x1de20d4c3f70072 0xc5c3bc424d8102 0xe5c20542d18eee)))) (q (q (q (w 0x83c1f0433d8742 0x14561e885a2899b 0x14e632b865503be 0x270a2c5c25305cd) (w 0xc4c41e459986b6 0xc4c24c45cf90ae 0xc4c3e0460b9822 0x17dc43746298f7e)) (q (w 0x20dc18988508ca3 0x218418988468cd7 0x1de4189877a8cf3 0x195428a86568cf7) (w 0x66c045821a8a2b 0x258426d46b78466 0x1ba62278af5079e 0x18e431d838d0dc9))) (q (q (w 0x112c1a48a9a8e7b 0x101a3a6c73d0c3a 0x10d2202c405068e 0xd3420144078c1a) (w 0x172629985c88807 0x1a8622b86a107b1 0x98e13180ad0511 0x136a144c301064d)) (q (w 0x1ba432c4755879e 0x16ac2ab46e98caa 0xc1432a45578bae 0xb34144486f8c32) (w 0x23d61cf84a491e7 0xdd2481c1270961 0x241621a8aff0016 0x18d40e5838d0ab1))))) (q (q (q (q (w 0x1a9635286628c6b 0x24524c3c4b70cb1 0x138a01cc039006e 0x105c5c64a17857a) (w 0x211423d879c9433 0x1e6423d86cc9493 0x29c615e863e94ab 0x29f623a84770f69)) (q (w 0x1c32544c4850f4d 0x2986278841714c2 0x29f653e8a891149 0x24fa544c39f11b5) (w 0x8441934a8f936a 0x11941c28aba9537 0x2aa623b87ae9543 0x286255cc4770f65))) (q (q (w 0x2df42f14ac986b6 0x2a3a566c417170e 0x3f4494812d0252 0x11941c2863e95df) (w 0x26f607989bc95ff 0x29e2588c5b50ed5 0x2c440a94b3586b6 0x2c462dd815902be)) (q (w 0x129a5afc3131065 0x245e1cf84f1122e 0xd6c48b85b510ed 0x68c43e86bd082e) (w 0x16ec43189cd14d2 0x5e449f8313066e 0x4a423e8c5902e6 0x64c08c812d1312)))) (q (q (q (w 0x143424a863696eb 0x2e5e1a5851106a2 0x2c465888b7502a5 0x80448085bb16bd) (w 0xbb40ee8b9e96bf 0xc4c4274bb785d6 0x12c433b4bcf906a 0xd5c56b4bd7896e)) (q (w 0x126256bc5050656 0x12625f7c23f0472 0x13fa5f9c237047a 0xce437044ff8672) (w 0x59619b81648dc3 0x2f1a3aec4610eb9 0x30c6044bc7889e 0x1b9628686e497fb))) (q (q (w 0x2db25eac0fd17a9 0x5c3ac4b6d866a 0x25164a289928eb3 0x2f725ffc0ff18b5) (w 0x62c51b4bdd9252 0x2bfe2458afe946f 0x29ba077c00f01dd 0x26dc5564a6f92ae)) (q (w 0x2cbe1a88b2e955b 0xf9234ec16d0d39 0x26ec39e43e586a2 0x2b5e1ad8ad68e7b) (w 0x1d62283c50715c1 0x16ec61747598322 0x2eb60088bac95c3 0x20ca604c1f50b45)))))))) (q (q (q (q (q (q (q (w 0x16e42dd883d1646 0xfd404083dc9647 0x13c3ba4c2586b6 0x2ac06f826502de) (w 0x178c2ee84a30942 0x13e2788417170e 0xeea3bac2db09c5 0x17ba613c061095a)) (q (w 0x2bb2615c7e70c42 0x105c3014aed804a 0x1fc1ae83dc985f 0x311e03d89f4987b) (w 0xc9a625c5af1081 0xffc3bc4c4f85b6 0xc341934c5582be 0xfd43ca4c598566))) (q (q (w 0xfd43e34c5b912e 0xacc1934c5d8ee2 0x31861fa877a98bf 0x2022631c2710539) (w 0x234a632c2b90566 0x11a2633c89706b6 0x9414f4c6986ea 0x1c044b58a2098d7)) (q (w 0x3cc12d82a098db 0x31c6079817498df 0x1b1a2ccc5990f25 0x1fac22d4c73812a) (w 0x198a3f5c35b0a66 0xfcc59a4c758afe 0x102425b859298ef 0x239a63cc4b50966)))) (q (q (q (w 0x228263dc8d30a66 0x134263ec8910ad2 0x28409f4c7f8bf2 0x1f433240a1821a) (w 0x320e03f80a49903 0x4fa642c52d0bdd 0x6840b9413f80d2 0x12f44a54c8797c2)) (q (w 0x233c29988e29297 0x4c00b86cc9913 0x2b7a645c8c5001a 0x53414f4adf8cda) (w 0x24fc5ea8990991b 0x17e44534c8f801e 0xe7c2b24c919146 0x325602a829c9927))) (q (q (w 0x119a64bc485120d 0xe440214c99888a 0xe4611c8a168087 0x26e450bc75f05d5) (w 0x25c264dc2fb0316 0x8fc5064c9d8b1e 0x327e078829c941b 0x1b7230fc2590c3d)) (q (w 0xb2a650cc2b033e 0x241a165c59b07f6 0x14ba651c4850992 0x5f2652c3550a62) (w 0x6ec5964ca785f2 0x17e44644ca98d92 0x2fd2655c8c51186 0x5c366894f0bf2))))) (q (q (q (q (w 0x32ae655800d0026 0x1de2cf807703fd 0x86a0ffcaa70d99 0x5c0bc459f9426) (w 0x142e285800d0026 0x5ca509c24f0eb1 0x6440098cad802e 0x32c611684e2995f)) (q (w 0x224a659c4450c39 0x237265ac79107ee 0xc9a65bc8e10bf2 0x26e617d89b90416) (w 0x21120f4c1e91685 0x8c41934cb98bf2 0x16e436e4cbb859a 0x32fe06185f4997b))) (q (q (w 0x2aca660c4270bd9 0x31b455e4cc3884e 0x1d5e1d9875698db 0x3316509830705d9) (w 0x27b651089ed04f1 0x15da662ccc505e1 0x7b42734b419682 0x332609182e6998f)) (q (w 0x964596802b0539 0x674509829c9997 0x137c13c402b8056 0x106c32d4ccd89d2) (w 0x1b8c5fe8656999f 0x26441c18a2a99a3 0x28da515c46708d6 0x28de17e81db1242)))) (q (q (q (w 0x10c2669c47b170d 0x2e0427d4cd58956 0x242a5c0c515181e 0x2e0266bc48507fe) (w 0x112431d4cd984f6 0x9c6354cdb8c2e 0xe2c1c4863e98d7 0x964127861c8717)) (q (w 0x337e12b82e899bb 0x33865c081f9181d 0xa6a671c0f70539 0x67c5094ce58346) (w 0xc9a673c29d053e 0x19443244ce985be 0x24f44f946518946 0xfbc538493d89ce))) (q (q (w 0x18fa676c54f19d7 0x152c677c63906fe 0xb042854cf1859a 0x11145594cf3856e) (w 0x78a30ec37f0c3a 0x33d60fa85b90ad6 0x2a1a67bc30505d5 0x18c06a4a819502)) (q (w 0xb4c31d4cf980be 0x3cc07c879899f7 0x4c00b879899fb 0x1eae3d5800d0f56) (w 0x1b3a67fc76d0be1 0x22f400b8013001a 0x34060eb8aa6917b 0x340e00b800d02e9)))))) (q (q (q (q (q (w 0xa7413b81bd0322 0x142c6154d058542 0x1fba683c2bd0572 0x222c00b8013001a) (w 0x19542ea86389a13 0x342e07e84948bab 0xba22eac5d5064d 0x4c0068d0d82ea)) (q (w 0x18643ac8191002e 0x8e455a85d50a22 0x18e22eac301064e 0x5d45b54ab58c1a) (w 0x4c00b800d0322 0x143c688c7591a1f 0x175416382cd0b36 0xaf418b84989a27))) (q (q (w 0x12662ea82c7059a 0x202268ac3010ca9 0xb3416384990b5e 0x259427244998baa) (w 0x13960708477170e 0xf3c30b815909b5 0xc3c32a86310bae 0x344c24c82390baa)) (q (w 0x31c0628c3a9a2f 0x2d6409881d905d6 0xaf42d485ad1a2e 0x1264187826d0baa) (w 0x20444945d59a26 0xc3c2ea86589a2f 0x1fd224ccd130932 0x20ca2eac6cb097a)))) (q (q (q (w 0x6a689c83f186a 0x3435e4d198026 0x346e45c8013002e 0x12c25fac01717e9) (w 0x34762138a311456 0xe161c2838d11d1 0xe061c0838911d1 0x2f40bb83b11541)) (q (w 0x330c47485f10a4a 0xd4c5b6844f0f76 0x285468e80d5070a 0xe1621384b11462) (w 0xa6a1c4cb9f08cd 0x3cc6434aa1857a 0x144428686369a3f 0xd6c1cf88ca9a43))) (q (q (w 0x216a691c3dd07b6 0x90a110c22111d6 0xd1455642438386 0x2482692c339066e) (w 0x28f2693c2fd03b2 0x8cc3f84a3d8316 0x3b414f4d29845e 0x34ae20485dc81db)) (q (w 0xa6a0b7c6a502dd 0x1b041b146a59426 0x13243e443638cce 0x34b617982ff1442) (w 0x2f54697cb45127d 0x34ce1098b109a63 0x18e269ac0e31479 0x4640a94d378a8e))))) (q (q (q (q (w 0x17d43f384309a73 0x25ac37986509a77 0x280e50187828ca3 0x18ea69ec5af1141) (w 0x195a69fc611058e 0xfcc4844d418c1a 0x351611189ec9a87 0x12a26a3c4bb0c91)) (q (w 0x2044424d4989f2 0x16c427f852e9a97 0x1cf413a874c9a9b 0x9ec13b86549a9f) (w 0x354e27885e29aa3 0x25d455a838d11d9 0x35041c68af491db 0x2c1a6aac975156a))) (q (q (w 0x186428a4d5784a2 0x9c413b829a9ab3 0x35761ac851a9ab7 0x357e42f83131089) (w 0x209a6b0cb6505d9 0x20a26b1c85d062a 0x217a6b2c85f062a 0x359e23a89c1062a)) (q (w 0x2c726b4c4170bc1 0xfd444a4b1d83ba 0x35ae27384e908ea 0xbac17881f10621) (w 0x35be2048a9c9adb 0x35c6195832f08b9 0x1f1a6b9c3ff11c1 0x154431f4d7585ea)))) (q (q (q (w 0x29e26bcc3531aef 0xfc61ab847307e2 0x1e4a239c5af10b5 0x35ae6b584e708ea) (w 0x35ee3eb8c5d16f1 0x13244738c5b16f1 0x1e3a5bccd6b1af6 0x1d063a0878107e6)) (q (w 0x35ae27181ef14b5 0x7b455f4d7b9426 0x113c66e4d7d8992 0x360623b879e9aff) (w 0x221a6c1cc251159 0x139c27584bb07ea 0x11241c684949b0b 0x18fa6c3c63b0c72))) (q (q (w 0x12ec1ce4d89892a 0xa9c145879c9b17 0xa9c512879e8517 0x1e7c18a879a854f) (w 0x6440098d02944b 0x3636306840e9a07 0x1d62560cac10dfd 0x230a11dc23b0482)) (q (w 0x285c17449b7936e 0x2fd64618bf4942f 0x1dea6c7c1730535 0x25626c8c84d0102) (w 0x364e1a7835109b6 0x26cc6cac31512a1 0x359e22a8d669b2f 0x205c4138b551041))))))) (q (q (q (q (q (q (w 0x114c0694b559036 0x2e0c55e4d99816e 0x12ec4584b8387e6 0x12ec3c24d9b91c2) (w 0x2af442d4d9d8f2a 0x36864cf8c249b3f 0x18fa4efc24913bd 0x284c5634da38a8e)) (q (w 0x4c5098cf69b4b 0x3400b8d189b4f 0x36a613a87589a33 0x47a6c7c1771b1d) (w 0x2cc08fc6610d06 0x36ae61288d08d07 0x29b62528a6d0945 0xbaa6d6c35b0a41))) (q (q (w 0x11d43884daf84aa 0x2242388c893112a 0x1b2a6d8c88f0af6 0x36ce009800d002e) (w 0x4c00680170d8d 0x1cee0df873a9b6b 0x36de46d84bb115d 0x27a26dcc3cb0cb1)) (q (w 0x1f024f4c35b09e2 0xc243ac4dbb9272 0x184630886389b7b 0x1f026dfc5e70c71) (w 0x25343224dc1897a 0x370e26d8658929b 0x71c6e2c1ef1a05 0x8fc3ac4dc7967a)))) (q (q (q (w 0x372618089771702 0x1e2a6e5c30f0595 0x30943c6478b8102 0xc342854dcd9196) (w 0xc3428a4dcf861e 0x9fc2f74dd18316 0x3c405c8c9e9ba7 0x61c0c582448173)) (q (w 0x224411187809bab 0x2b5e56b85cc9baf 0x5fa6ecc0810f05 0x2e26edc3350766) (w 0x8e41934ddd8692 0x36d64608db49bbf 0x37863d284851129 0xfd43c984850edd))) (q (q (w 0x378e27384e91bc2 0x343e4bb8a131a1d 0x239a68cc7891a31 0x1f5a6f2c7b7090a) (w 0x132444b4de78992 0x12ec62d4de98f8e 0x37926f5c4eb09ce 0x229a6f6cde30976)) (q (w 0x239a6f7c7b708ee 0x37b46f54de79bce 0x71c5968cea9bd7 0x37b615c81870376) (w 0x13a46f083f311ed 0x250446c48f789ce 0x23626f0c79311be 0x1eb26f8c8df09da))))) (q (q (q (q (w 0x2043c24df388ee 0x30bc4494df5910e 0x37de44287c7110e 0x1fcc45881ed1165) (w 0x21a445a87cb116e 0x224460a888c90d3 0x30563d288950f02 0x36ae3c98dab1149)) (q (w 0x37e644b8db10c95 0x3734691870d0f15 0x229464886488f17 0x2ef43ac4dfb914e) (w 0x36dc0f588b09bfb 0x7ae32184bb1b3a 0x1a326ffc7591339 0xe346a084951b9e))) (q (q (w 0x183455a89751b0e 0x372e0c58dca9b9f 0x2372700c2fd16ad 0x380e47088b11b16) (w 0x240c17583e51725 0x2e921f2c12709a6 0x2e4e14f846b005e 0x2a84702c52d0be9)) (q (w 0x36fe2918dbe9c0f 0x149e538852711d1 0x18bc14b84630a5d 0x381c6df8cc10a4e) (w 0x381414d4527884e 0x22dc53b8d849b7f 0x29de6f18deb1b3a 0x361615987591a0d)))) (q (q (q (w 0x139c6ce81eb1ae5 0x328439a41eb89d6 0xacc6834ca1830e 0x35ce29686dc9a0f) (w 0xa7452b82bd0c3e 0x3fc0bc4de384b2 0xd545b34deb81ee 0x26ec1c88da496cf)) (q (w 0x126c5934e05857a 0xd2c1a88009005e 0x284c0c887f10356 0x2b1c5e0829f049e) (w 0x93c64d4e079c0a 0x326c2948cea9937 0x14ba704c5b1057a 0x2a3c1b78b150c6a))) (q (q (w 0xbb412b829103b2 0xe3459b463585d6 0x93c67585550692 0x22e258ac2bd158e) (w 0x322c5098cab121a 0x243259bc24f1b6a 0x1e4c489878f0a3e 0xae40c38cec9227)) (q (w 0x1bfc1fa8c2c99db 0x377e1878dde985b 0x8e42eb892d0dd1 0x3452846e98b36) (w 0xc3c3744e0b8eb2 0x26440688d571c16 0x1ba62d58499150a 0x4c0c8800d1959)))))) (q (q (q (q (q (w 0x17b4293875c8323 0x14a42918dcf053e 0x183455a89750a96 0x14a65cc85148a4f) (w 0x18344ba875d0bd9 0x2d8e1878b62950b 0x119c23583830935 0x32b6306873c9733)) (q (w 0x23fc1a383bb1459 0x241b68b270936 0x165c1fd8b6286db 0x326427d430f861e) (w 0x332c0ba43bb940a 0x340c19b87650572 0x38042b98d5714d2 0xbac02f89770b7a))) (q (q (w 0xfee180892104b2 0x23fe1dd8a2b0cad 0xa7414f81bb1425 0x326618089770512) (w 0x38126abc2b91c15 0x1b7430f4dcf99da 0x118c1b94e0196ae 0x7e41224463805a)) (q (w 0x151e2a38a709c17 0x38366ea827f1661 0x17224fdc53313f5 0x1e543c6878f0af6) (w 0x235465b89d88b93 0x15ec1394e0f91ba 0x232c2fc864684e7 0x191e46688d3119e)))) (q (q (q (w 0x592708c2231709 0x25e464d8dbf0026 0x96414e85b1177a 0x30aa6dfcb2d033e) (w 0x9645968c9b0a5a 0x37741ba4e138b62 0x1f363e68db29bbb 0x22742fc847509a1)) (q (w 0x36ce46988cf0f9e 0x2de444b8da10dfd 0x36864698b798f2a 0x2c3a4ecc9d91171) (w 0x2f046d24e158282 0x363a6d2c30112ee 0x317270bc3350762 0x228262dcc5b0992))) (q (q (w 0x22c262ec7b108ee 0x2aa444f4e199442 0x1e5c23b87c89553 0x387623b87a89c37) (w 0x33ae6758e0d0c71 0x38363b88e110fa5 0x387e3ca8e1111c1 0x2f82710c8e118f6)) (q (w 0x1f3a711cd8f034e 0x1e5c3e987d71212 0x3896005809a8f2f 0xaf469281811b09) (w 0x175a6c2c5030572 0x12541a3838b0b4a 0x2a84654854f12da 0x3a415e8e050722))))) (q (q (q (q (w 0x378c61587e701fa 0x16ac2d48c9b01a2 0x16ac6e74ca984b2 0x2f541ce87f49b9f) (w 0x389e07980d70d86 0x38a63c980811129 0x1e0a68bcd170f21 0x37d468b839d1a96)) (q (w 0x322c6558c969a2f 0x31344a74d4b8f56 0x313636187990d9a 0x25741ed84591bb1) (w 0x13ac1ca86ff133e 0x37a462d84b30812 0x36ca6ecc4b717ae 0x14c43888dab06b6))) (q (q (w 0x284c14b803f039e 0xd241a882f30646 0x18c2708b5905e2 0x102425a84b11462) (w 0x3e42c9845b18ce 0x23ec37f895d133e 0x5346ec84e70e06 0x57453e815901ae)) (q (w 0x37ec11f8706807f 0x1c044b5803f0fe2 0x326c6c78dd909ce 0x5642d685a9142a) (w 0x5746e78a7d0b56 0x3cc07c80d71782 0xfe1008ca9029a 0x1e943f6804f110d)))) (q (q (q (w 0x26ac1ad888f1126 0x35c62c9845b1ae2 0x227c44c898b1109 0x345c6b887830f92) (w 0x1bfc39f894912ba 0xf2c6134df589ce 0x10e0e68042984f 0x32520e6c2811b31)) (q (w 0x2d7c4c9428181fa 0x886100822096bf 0xe1264ac0e919f9 0x5744c943858a1a) (w 0x323e00a8c8e99fb 0x372a577c45515dd 0x62c1874d998932 0x23e605e88f8861f))) (q (q (w 0x2a02678c18719e1 0x12646764a81849e 0x318e13b8c6299db 0x2d0a165c18b0595) (w 0x5b40f44b4382da 0x34160f88d0483d3 0xf9267fc25d19fd 0x26ec3a643e58616)) (q (w 0x353e4dd8d4e8e9b 0x323a434c8a910d1 0xacc4dc4c8f8032 0x16b433b8df49373) (w 0x16ac14285a9007e 0x373c53e815f02b2 0x35c0ae82011952 0x1b3463f894e807f))))))))) (q (q (q (q (q (q (q (q (w 0xbaa6e5c6c30d96 0x53401f83210526 0x189c28b88b8807f 0x32ac68185df0412) (w 0x93c0e88bf51916 0xbb410e823f0492 0x19c45e0832705d6 0x23ec37f873f0e16)) (q (w 0x192c6d045178e06 0x36ac44a48b99bf6 0x1c4638888969b43 0x139a6d5c3f507b5) (w 0x15a262dc4eb18b6 0x324428f871107ea 0x1745ec46278c4e 0x1c4463581768e23))) (q (q (w 0x16a440382f104ae 0x32a40988153142a 0x37d65e0803f0402 0xfb4459878b1125) (w 0x14c42eb86490bf2 0x36cc313857916f2 0x1bfc4cf8da11172 0x25ac6fd870311f6)) (q (w 0x189e33b84e70e02 0x189c04b80931b95 0x16a440382f104ae 0x1ec28b82f30646) (w 0xfc0af85ab02a6 0x37d433b84e71782 0x32a46e78a7d02b2 0x276228bc15d0402)))) (q (q (q (w 0x1d6445e8bf51956 0xc9c174823f0492 0xb8414e46279782 0x16a464d81e30c4e) (w 0x1bfc39f8517025a 0x2f046fa867709ce 0x373c53e81590b56 0xfc0ae82011952)) (q (w 0x100e1a484028a2f 0x30ec3128d231b05 0x175c1f684030866 0x18b4648851f0a62) (w 0x267c47d8da10c56 0x316c0fa86ff0e06 0x16c2d485ad100e 0xbac176807b04ae))) (q (q (w 0x57c0ac85ab02a6 0x8046548dcf14fa 0xc94151803f02ba 0x360a01fc5170642) (w 0x147c6e6808113a6 0x37dc6d089071922 0x267c2d485ad0cee 0x4c433b84e70dfe)) (q (w 0x145c151803f0232 0x29f40af81590b56 0x5741008ca91b9e 0xf441e785d6807f) (w 0x145e21084b309c2 0x10d42d284030bad 0x5fc02e8517022a 0x8fc0e0876b15de))))) (q (q (q (q (w 0xa7c7038b93033a 0xa0402a82571782 0x5646e785ab0b5a 0x323c07e815d02be) (w 0x16a41008ca908aa 0xfac2de403f807e 0xe2c6c78a9300c6 0x183c24a83410706)) (q (w 0x188c4b68dbf0e7a 0xbf41788b2d1996 0x30aa201c25905d6 0xbec2018e13087a) (w 0x5440a682eb05e2 0x9640ae829d11fa 0xbac0a68de28807 0x100c683832116ae))) (q (q (w 0x3824352440384b2 0x2f646c7443d99e2 0x183e50a8ddb0a2f 0x32545ee84771c4d) (w 0x2e143c0462581f2 0xe541ed88911bae 0x345c1e285790aee 0x1bfc4cf8e0d1c3e)) (q (w 0x189e3a0867709d2 0x189c23687dd1bdd 0x19dc274870112d6 0x2e5c2d987410c1e) (w 0x385c28b46a589fa 0x38443c64517942a 0x380c450478b9442 0x1c044b5878b0fbb)))) (q (q (q (w 0x1e123c5ce1f03d6 0x2afc3c887831ad2 0x1d843b4873f128e 0x317452685f70c92) (w 0x19dc3c5846d1bde 0x92435285bd0a2e 0xb7c06b80f901e6 0x2cc414f829b05e6)) (q (w 0x2c546f681c10aa2 0x33ac2988d6b087a 0x5740af8159172e 0x10f6100803f0806) (w 0x32ac3e6857b13ed 0x1a9645e8db5101a 0x1e543c784ed0f19 0x37e41ed8081040a))) (q (q (w 0xe5403182ed05e6 0x28546ec8d8f17b2 0x80401f84030e82 0x1c044b586ff133e) (w 0x57421e8a7d18b6 0x3e406b815902be 0x1c1c3c544ed81e6 0xd542978531038e)) (q (w 0x13b433b8d171362 0x267c3a084ff01ae 0x1a940cf86ff12ba 0x16dc62d870112d6) (w 0x326c0af815d14fa 0x100c21e85b11ad6 0x339c01f81590402 0x1c044b586a50312)))))) (q (q (q (q (q (w 0x16dc6b58c9b18b6 0x100c0af81590b62 0x10f453e8201007e 0x19dc713470782ba) (w 0xbb412281e10c1e 0x100c0af8159064e 0x91607980f91652 0x189c68b853318f9)) (q (w 0xbc459b860f0cee 0xbcc6e581e11b66 0x35c07c80f3048a 0x2ca4100840309fa) (w 0x1c0c47d803f0e82 0x316c37f899f1b42 0x16cc0ac815d14fa 0x91621e870702be))) (q (q (w 0x2d0417985791171 0x78402e83270cee 0x31ac04d81bb0c1e 0x54c14f8257166e) (w 0x25ac47d8245053a 0x16cc62d87010e06 0x29f4201815f02b2 0xfc383815d087a)) (q (w 0x31c2122cb290402 0x9cc65b460f81f2 0x9ce6f086490c96 0x189e46f8e0f1199) (w 0x1e2e3c983ff1be1 0x232a45cc3ff1225 0x22e413c85cd0a66 0x189e313878b8f16)))) (q (q (q (w 0xc9c175821d0492 0x25ac47d827305e6 0x1c04381873f0cda 0x19dc0f586ff0e0a) (w 0x145c27642739c42 0x29f4383824504e6 0x804201843d02ba 0x3e401f815902be)) (q (w 0x24c0bb44ed81e6 0xa7463585bd04ae 0x110c1a68b2a8a2f 0x54a489cc3b0866) (w 0x9cc50a84ed0a2e 0x100c0af8159048a 0x10f453e8201007e 0x189a122c70702ba))) (q (q (w 0x1c0c39f866d11f6 0x139c71086ff0e0a 0x353c1938a7d043a 0xa7414f824905c2) (w 0x534201815d02be 0xfc0ac81310cee 0x1daa139c2450402 0x9cc71185b7001e)) (q (w 0x4a4096815f02b2 0x2d442524273848a 0x21a40dd89491c16 0x29dc1938a7d0dfe) (w 0x16cc17082e51a9e 0x19dc08c829d053e 0x4c413985b109fa 0x57c0ac8245029a))))) (q (q (q (q (w 0x80401f840302ba 0x233402788d4848b 0x37c2027c8031142 0x387c3c988df0446) (w 0x16f429785310c5a 0x25c01488fb0e82 0x19dc0f58c4d0e06 0x1562139c20109fe)) (q (w 0x30ec29784330692 0x60404b80290b7a 0x201c02d8273142a 0x95c148829302a6) (w 0x57c0ac82eb05da 0x29f419082b90546 0x100c27f82bd02ba 0x9ce1228201007e))) (q (q (w 0x1e1c3c9877303d9 0x1e2c11187970f22 0x23ec382866d1172 0x1ec20f6ce210e06) (w 0x29f40f688dd009e 0x1bfc39f894912ba 0x236c6be88d6809f 0x23643e887ff1176)) (q (w 0x37dc47a878d11aa 0x2a0c197804f0b6e 0x7ac37f88691292 0xa1408c81310cee) (w 0x57c0ac827314fa 0x80401f840302ba 0x13e12282bd0546 0x1fdc4368d7d0f11)))) (q (q (q (w 0x36d45fa87cd0a02 0xbac5948a131916 0x147c4fc89aa83d7 0x36844858c91196e) (w 0x267c54185b30e82 0x19dc27386ff10d2 0x38840f581190262 0x57c0ac804f0b62)) (q (w 0xc8415982b90546 0x91415e815d14fa 0x13e100803f0806 0x296c352819f0a2d) (w 0x1c044b5829f02b2 0x31ac0b9805b049e 0x3f414f829d04ae 0x7ae4948455191e))) (q (q (w 0x7ac47b8bdf14ed 0x31ac0b9809300ba 0x57c22a8c8f1252 0xa7412b829f02ba) (w 0x30fc57741eb81fa 0x7b607e814f0262 0x169c1e884b30229 0x5740f58b291682)) (q (w 0x31ac0b9805b00ba 0x7b44948455191e 0x3f414f829d04ae 0x454704874c822b) (w 0x3f414e829f049e 0x26d404b85bc822b 0x201c02d82570c6a 0x3f422a82ed05d6))))))) (q (q (q (q (q (q (w 0x15408a41eb9252 0xfe027803f0402 0x45657680291739 0xbac0d381291b09) (w 0xaf417e8d271c02 0x96452b829d1a0e 0xfe02780fd007e 0x93c6e4856b181d)) (q (w 0xc0458782eb03de 0x3724174404f807e 0x326c60781f903c6 0x28dc64c42458602) (w 0x13c0a6812d048a 0x13e01f82890402 0x18c60484b51b85 0xd041a38be103c2))) (q (q (w 0x18fc4f58617092a 0x95c0dd81c70c72 0x2c3c1758d6b1a06 0x5740ac830112ee) (w 0x16f2122c4990512 0x5dc7118b41145a 0x136c1a183cb079e 0x7e40f7865919b6)) (q (w 0x4a464c829f053a 0x9140a68131025a 0xa2402784991baa 0x56401f83010402) (w 0x7d4681404f82be 0x24fc60086c2848b 0x4b408c89890baa 0x1e1459c879284e7)))) (q (q (q (w 0x1f4a201c7910f06 0x237445888a1185e 0x1dc425e8402887b 0x166c21e82b50f0a) (w 0x2d641768a130232 0x29f42bc824505d2 0xae415982bd181e 0x5640af815d009e)) (q (w 0x13e01f830112ee 0x2e12201cdd519c1 0x1af221ec2230a66 0x375462f44a589e2) (w 0x15cc6b9430d861a 0x4c409482a11a76 0x96449082eb029a 0xfc02784ed8602))) (q (q (w 0x14060f781e2809f 0xf440f58bfd1455 0x303c27f8657064e 0xc3407e83bb0806) (w 0x16f20f5c30112ee 0x4a44da81a706da 0xbac02f8c1d0262 0x7ac12c8a571242)) (q (w 0x115464780fd0602 0x8040f5c15d02be 0x32621b6c04f007e 0x25dc51b83bb9aae) (w 0xc341b685b10602 0x13c07e803f0402 0x25dc1dd436d82be 0x1ba416543bb8602))))) (q (q (q (q (w 0x326c2d583bb030a 0xeee2d4830112ee 0xfc02780fd06da 0x7b46b5436d8402) (w 0xa7c14e8c9904ae 0x156615e851781fa 0xa7c2ac85271959 0x5741b682bd0932)) (q (w 0xfe02780fd007e 0x1c42027cad908ad 0x534176436d8022 0x100c0fc856b1932) (w 0xc341808c0f0512 0xae4144430d82be 0xbac12281f51b92 0xc046078977161e))) (q (q (w 0x149e19b85ec8807 0xeda2acc4f11599 0x322a2cdcb410b66 0x22b22d3c2fd05f6) (w 0x116c5c385d586b6 0x18d6118804c8c4f 0xa7c16f81510435 0xc9c02681990536)) (q (w 0x18d615c803f0c6a 0x1cfc4b58d711bf5 0x1bfc380895d1292 0xa5c173465791ee) (w 0x18960a686248d4b 0x189414c82e502a5 0x83610581dd041a 0x1a92312cc8d05d9)))) (q (q (q (w 0x18940d08b11029a 0x1b3c03d89d28c4b 0x30e404a87f50fde 0x83466f86250122) (w 0x56433b83250b76 0x189612b8176841b 0x25403b82e70686 0x75c2cf8091029e)) (q (w 0xb9e1518d4a80ef 0x83462f832700ee 0x57c01f804d0c6a 0x8360ae81590cee) (w 0x27e446985f9119d 0x1a96483851f196e 0x32ac6da8cd70f55 0x31ec2fc8c888dd3))) (q (q (w 0x1c0c48588fb0c5a 0x366c383c92307fe 0x2f82352c6a51b3a 0x2d6450a820b03ba) (w 0x134193820d0262 0x1e24681420b807e 0x1dc5ac86e98dd2 0x75c37440778546)) (q (w 0xa8c03b812705da 0x21c0458c4c80ef 0xb9c0eb8d010b3e 0xb9e15d82b30546) (w 0x20343d58ca30f99 0x22c0c046e99956 0x75c680859f010e 0xb9c25b89570dd2)))))) (q (q (q (q (q (w 0x58c15d82b30546 0xaec19282b300ee 0x322c0eb8b5880ef 0x83410582b300ee) (w 0x16d401f804d0c6a 0x1a9a03bc03f009a 0x13444064087800e 0xbec17e87cd1956)) (q (w 0x5640ae8a7d05e6 0x202203bc0770c6a 0x328a045c2fb05fa 0x1f6c2fc86630562) (w 0xbdc17c8827103a 0x17e4268831902c7 0x209c415879b0f7a 0x20a418d82850b5e))) (q (q (w 0x29f40ae81590b5e 0x1de01f807702ba 0x209c4158c7f0f79 0x30ac4dc8b2c8303) (w 0x96402686e10c3e 0x2b1a105c077007e 0x96430f85af1942 0x82c106c5a90dba)) (q (w 0x1de10585ab00ee 0x2bba105c03f0099 0xa7c64381a10122 0x3f4140805504ae) (w 0x1dc158c455191e 0xd141d640778416 0x1445a142e78666 0xffc33740518362)))) (q (q (q (w 0x20aa0d8c7690992 0xfc41443ad807e 0x12140b184d08c6b 0x209c3cd83190bf2) (w 0xa140ae803f0f7a 0x18d40ac83ad0636 0x58c106807682c7 0x1dc2d780770b56)) (q (w 0x157c028856080ef 0x1d4c47887250a3a 0x279431689310bfa 0x2dac3cd824908f6) (w 0x15e412282a30576 0x13c40c281e509c6 0x208c5c08c0f19c2 0x207418089771936))) (q (q (w 0x20a44128533104e 0xc3c632830c80a3 0x1dc01f881900a2 0x23fa028c03f1042) (w 0x9145b5829319a2 0x33840c284e30b3a 0x326c2018b81181e 0x145a0b1c30112ee)) (q (w 0x83603b8051064a 0xa2462f82b91a1d 0x1440b1830f041a 0x13b2028c0770602) (w 0x1441fd85b303d6 0xacc6d2405180ee 0xc0450682cb1a1e 0x3e41dd84ec841b))))) (q (q (q (q (w 0x17c19b876502ea 0x248436e82eb0bea 0x14410685a904b2 0x167a028c0770602) (w 0x303c2018245029e 0x25dc1448c5f0572 0x53414c420d8602 0x33845098cf71372)) (q (w 0x834192822d0462 0x1fba106c30112ee 0x1b1c35e86cd0c36 0x14410680768573) (w 0x343a106c0510b6a 0x2c1c10a81d70e6a 0x16d412c89210dba 0xc0402885af041a))) (q (q (w 0x286c563405180ee 0x11d4501889c841b 0xd541cc8a8c8597 0x17ec29786690d7e) (w 0x14c429f853d0bfa 0xfcc39c890b0522 0x205c41382a316d6 0x204c41288231382)) (q (w 0x7d4414881d0fb6 0xfc2bc828903ca 0x58c6078ce11702 0x16c464d830109fe) (w 0x58e02880770b6e 0xfc53e89071051 0x12dc15182bb03d6 0x306c4b889790bee)))) (q (q (q (w 0xbac02f8cf503c6 0xc040b182591242 0x16e403b80510b62 0x14602885ab00a2) (w 0x331a03bc25719c5 0x15ec15c41638992 0xae60eb8d0283d7 0xaee1a0833705cd)) (q (w 0xb9e2998a010b91 0x1e546f28c7b1709 0x112c5cc430d91c2 0x2dbc12d80f70be2) (w 0x55c6b0430f8856 0xabc3cc4319825a 0x10f43bd439992a2 0xeb618a885710b6))) (q (q (w 0xeb440882af183d 0x58c3e043bb944a 0x1f8c42d886110ba 0x6020b1c84910a6) (w 0x55c0b18315135a 0x6fc0d541818776 0x14453e8180837f 0xec409784b287f7)) (q (w 0x214449987a88807 0xc3425d8db7115a 0x86c2dd821d0cae 0xbb414b82f30b6a) (w 0x29f4028828505e2 0x54c06b87dd01ae 0xe640ee8091025a 0xfec53e80510d4a)))))))) (q (q (q (q (q (q (w 0x25ac1738646861b 0x1c14380821d0cda 0xbcc14b82470436 0xbc40a983b10766) (w 0x7740488bd916b2 0x1c1c00d42478262 0x29f402882470732 0x1d02123c30d07f6)) (q (w 0xabc5ec890b0762 0x216c65b87b10d8e 0x1441868131048e 0x27cc3d9424794fa) (w 0xb9e157831d0f6e 0x18b46488b871911 0x25ac47d82e70c56 0x1c04381886912ba))) (q (q (w 0x58c33b84e70dfe 0x29f40a980d702ae 0x9ce090827282c7 0x54c0b180d70fb9) (w 0x86a0b1ca7d04e6 0x77417882970632 0x321c173c08d02a6 0x2340b18131142a)) (q (w 0xc361fd8051048e 0xb9c50a817f05b9 0x2340b1813113a2 0x1441fd830d048e) (w 0x147c3838cb682c7 0x266404687411216 0x3cc09482a302a6 0xfec53e8163137a)))) (q (q (q (w 0x1b74540831082c7 0x296454982eb03b2 0x91e12c812d02ae 0x23f40798a4f14ad) (w 0x1441dd82471b2e 0x29ea123c16314fa 0x187c6158b2d042a 0x349412c86e105aa)) (q (w 0x1b745408c2a85ab 0x295a173c2591526 0x91a186c2591232 0x16f20b1c16305aa) (w 0x602123c3b30762 0xac40288a25090a 0x3dc528418182c6 0x3f4528431984ae))) (q (q (w 0x58c0c0825905aa 0x20946be882682c7 0x20ac40e87db1026 0x5541d687770f7a) (w 0x2c4414f418182b6 0xc7607180e90122 0x253c2dd81eb0d9d 0x16d407189bf063a)) (q (w 0x7ac18e86c683d7 0x1b1a0f5c0e3137e 0x38c07489bd131e 0x58c0f5818087f7) (w 0x137c165418180a2 0x1d045ac8af3124a 0x24c02d8b4d088e 0x54c0aa80d311d6))))) (q (q (q (q (w 0x4b40c2811702b6 0x365c12781ab037e 0x38c4df829d053e 0x2092069c0e908da) (w 0x34c0f5c85b062a 0xac418e893e81a7 0x11d406980e3137e 0x34e0b180510302)) (q (w 0x3944df8a4f1689 0x1ffc43a85068303 0xc760788a8e8597 0x34940bc861f1b1d) (w 0xb54074830c887b 0x351a069c16301a6 0x37020b1c4bb153e 0x213c1ce82d582ae))) (q (q (w 0x2d12223c0d701fa 0x365c271c2571232 0x2f62276c153010a 0x36544288c7712a6) (w 0x3f40798447109e 0x20441dd84ed01ae 0x14423e885d10ae 0x111c0ad83ac888f)) (q (w 0x37721d6c0511022 0xa7c0aa8093037e 0x2bbc2348055136a 0x213c3cf818101e2) (w 0xeb42368475090a 0x28e440d43ad80a2 0x2b446698459025a 0x4a4139444781ae)))) (q (q (q (w 0x206422381530262 0x2a5404784b715de 0xfcc4ae8947102e 0x18b448487530eb6) (w 0x14451282af0776 0xc544108533104e 0x2e143bb4273875a 0x144139815b11d6)) (q (w 0xeb418a88210a66 0x2e0c55887bc84e7 0x16402e815511d6 0x2bbc4da815b130a) (w 0x2704512818101e2 0x20842998273090a 0x16602883ad062a 0x2a1c69d864f0965))) (q (q (w 0xbac17886dd00c6 0x365c09681819526 0x964186828101e6 0x166069805100b2) (w 0x19a44788d5d0d7d 0x15fc37f82690bf6 0x13ac484858d0afa 0x213427883f30e72)) (q (w 0x16d40d785bb10b2 0x2edc17883091426 0x214c42588551092 0x9a60ee85330fc6) (w 0x252c42c839f1201 0x4d43e088510b6a 0x8041348119024a 0x213c63b890084d3)))))) (q (q (q (q (q (w 0x9a44a880f704e7 0x213207bc20101ae 0x6642dd86091a86 0xbb41848da684d3) (w 0x11ac47888ee875b 0x213c20484f10dfe 0x30bc3018859152a 0x1f0442885b5097a)) (q (w 0xeb408c8125026a 0x14cc42a81dd04d2 0xb7410a83e084d3 0x95c5a2829d0332) (w 0x1e7c07b826912a2 0x12f41ce40f780a2 0xbc467b8c1284d3 0x214461787c08777))) (q (q (w 0xeec08c81330246 0x14407b88568777 0x35c078827281ef 0x2b02139c8570402) (w 0x12f442c84e709e2 0x4d43e088510b6a 0x64c0cc83ad024a 0x49614f81dd10aa)) (q (w 0xa6442781990775 0x4944a8825700ee 0x3dc071885704e6 0x3de02888570a66) (w 0x4c1d6830919a1 0x93c0bb81991826 0x38c14e829f137e 0x213c3cf80f108ce)))) (q (q (q (w 0x21542368475090a 0x14442e80f71096 0x342463b8d1a81ef 0x86c2dd8d290466) (w 0xc14184829702ce 0x35c5db82f10616 0x7744c7812d0122 0x1fba092c2b1002a)) (q (w 0x1af448483f30b76 0x59a14cc7990732 0x54c1858399811a 0x3cc1ddc12905d6) (w 0xa66092829904ae 0x6c29982291709 0x26f44c7815b0d7a 0x6e14c80e301d2))) (q (q (w 0x3a44de898f127d 0xac423a8a7d01c6 0xa7200dc01b088f 0x6c14c80e304e6) (w 0x38c64f427384b2 0x11d4242884f0f3e 0x6c07b825904e6 0x6e069805100b2)) (q (w 0xa5c0b382330435 0x2edc17883ad0616 0x540ee812d0122 0x16646080f30d8e) (w 0x263c36382570775 0xc5441283fb00b2 0x34c028801b10b6 0x16612c81808037))))) (q (q (q (w 0x34e23e808502a5 0x3de2448149022d 0x6061d681d91b4d 0x59a02cc01100b1) (w 0x54c042805b0d32 0x5d214cc12d04e7 0xeb617682eb04ae 0xeee09481210d95)) (q (w 0xfee09681290d8d 0x145e0958bd51369 0xb7218ec31d0f31 0x363c0bf81830206) (w 0x40e22a82bb063a 0x359215dc30b0759 0x147e00d831d80a2 0x9a409282e711c5))) (w 0x229406b80e914fa 0x237c02882b1131e 0x92c51f0036 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,9150666050926625734777),(21,8412544060559849742471),(28,16617053857904990317674203731435069449),(30,7822338328240803946633),(31,12953509935),(33,128103306305670),(38,1135039060446134318),(39,35063091961362347096424518),(40,16644579511),(41,124824321182498850242396171),(42,1761465),(44,76473524244190692463820939),(52,16616688715103144019930474951534026758),(54,85837127803408787347546131),(59,118209849516179),(60,846778446986461338),(65,1139544862318100657),(67,163424407602926079720237907974),(69,869298643609649198),(78,968369587195297926),(79,508963938403745840),(80,386607293668238145668766643469147292467217),(87,76473745663678469111447756),(90,130869245464505973024653331),(92,534855084556336815274632355976),(99,8929070910122409279634),(104,1974499),(105,7084225343972495638592),(106,1094495120404332698),(113,1515673),(118,828762947891437703),(119,8412683683694915035271),(123,310374242916502639940600135264462049525896),(129,74961333780850447507079302),(137,7932933218242961563801),(138,73148055835457595490033799),(143,19948530528354027813552134),(146,5030631862444458077473792806576157),(157,131953610571888),(159,25942769225118331704216396750799578304220217090054),(164,121508719665298),(177,563013731203350588),(178,116009685147786),(180,80273610948643),(183,247604330274331943912413085714),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,14905419600110310195234),(191,873791246241448070),(192,9335079422628663083147),(193,873797843311214726),(200,1026919682631073959),(202,10846928735012546469894),(203,10847144912192706764806),(210,1040437078247301184),(212,34155069318466083049578510),(213,1035923583082487942),(214,55012618834602977764950150),(216,1715940185088434193),(217,7302553858654636807934968194465862),(218,118207835914375),(223,1035923583015133318),(230,134700644655253),(233,1342097980676988938),(234,1342130966160048171),(241,1053937981860438154),(244,30225396227355194209665034),(245,131954281660528),(246,8929192506211830030482),(249,27808651527896491276943374),(255,9150431830757633736824),(261,1135039060446208174),(262,8486331036855090684078),(271,1080959577744744497),(272,1080969473349263407),(277,7084346957657390940312),(285,8892357563211104788625),(289,8855301948225745174700),(290,1067478468093370536),(291,8855473103705027756171),(294,6715263404610951700495),(303,1089971177462849682),(305,168229104672791),(308,4243161012903637917718),(309,103365838323851),(310,1139547611231781052),(313,9334917277098085367947),(316,13577366650333239574576),(318,2941263),(320,14429905074),(324,139101174431920),(325,1116992773347090489),(326,1094492919233298567),(332,1139516269042778251),(339,1116998270905163831),(340,14765744338),(344,14429905071),(346,508966137426731025),(348,1026919682832425128),(349,76471716251570948413669510),(351,510089935692546072168654520454),(354,869296444452053116),(357,4746393366420488496021469271588904),(360,100067236249616),(362,864770849290018880),(363,1116998273120780440),(365,1116994424628682904),(371,76171477315283363514499211),(390,8966153548354129412230),(391,9150679553479170785427),(396,8486470648443270488198),(398,136351724191864),(413,932329795328557102),(414,2028466291749516073564784185065478),(415,14499591248083033849922),(431,12322888955985366491143),(433,2069018727022511956627962493747206),(434,8966104026902922125513),(435,69823878766432928203858114),(437,1040450275608510671),(438,8929210537651897229451),(440,1035945575865450695),(441,977398780709625990),(442,1035941177416278150),(445,963865983741968409),(447,1135041812513890484),(448,1094495120404390089),(450,1094502817254269082),(452,65289927305004256930644102),(453,136903225057464),(456,1121528811319910573),(460,864787346192793743),(462,4243165518152600313878),(467,9334903783343110029358),(468,8670987648569556943002),(470,7158183477944901517446),(474,1053962173398221003),(475,981897982156300426),(476,1053955576194228362),(477,85221413273628),(478,1053962173398212746),(481,1504253408134668358),(482,563009332955283485),(484,126941195970631135958482956),(486,626472924476817990714052501698),(496,12416622762),(497,1135020918504276014),(498,1139543761330290845),(499,8486321992267675230262),(500,119858982666330),(503,76171514204269013099806900),(504,47834058006550),(508,129204563075226),(509,131951798304880),(510,1508741613324009520),(513,120960977592459),(514,131955422773392),(515,76473745672675772358877330),(517,2028466291749516060052333485178886),(518,1121523863249158325),(519,9003105606939157643476),(522,129204562903179),(524,14698561738),(526,12470512451469747757074),(527,194621209362531),(530,13577366650333239771215),(535,1089990970954121427),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,1089990970954113170),(542,76171477315257522508087430),(543,113811131285550),(547,9150409315508007411801),(561,119310837670039),(567,133602676686913),(569,105564861235264),(574,105563519238208),(576,8486466149785069477952),(580,8412692696941886718105),(584,9187505488733100589209),(587,136354006220952),(588,139104932995265),(594,69518621698681124309262435),(596,1139547611231772898),(614,101716973723823),(616,563013731001794589),(622,138553297944732),(623,3023201),(625,8486326528305781694598),(626,34760011924705551545983001),(630,569510453262908470639304253574),(633,194620672491619),(634,12148097178),(635,1117010361103884343),(637,1117027414004367540),(638,16242229475),(639,16242262243),(640,1053939631262097546),(641,125903880405126),(643,2535581007851665260734022372622370),(644,13724918087124272185396),(645,124806650757288),(650,9335151511563211866284),(651,66196621548096595644432470),(655,9150666050926626062470),(659,134156727894211),(660,9335151511563211866289),(668,76473561182700541968744619),(669,414374601393577998),(673,13282196222757367775272),(674,22482223184),(675,9187564043225643098295),(681,9150666052579047956630),(682,1080992019110232232),(683,74962293209714411527602344),(684,284758551601751309691830812694),(692,12322888959833724805134),(709,846776247157735571),(712,13208413754460270772294),(713,414379550068850710),(716,614061785242737239836517326862),(717,73148720008353628869181578),(719,56826339641450344322777230),(720,1135039063399415980),(721,1080994218401956012),(722,1135037413930401964),(723,1116998823144915064),(738,133603280502931),(743,126456723587174),(746,8486484108109022879815),(749,100067302817846),(769,409875950105501722),(773,864791196094267560),(775,873798944500670602),(776,1121529913448792245),(782,9298262528113656627335),(784,1135043461982617780),(786,873798945037435014),(787,846820508149126327687409426454),(788,105565331357724),(808,1032515441575152628765896966170),(813,14351864145614343323654),(814,106115221528747),(815,14499438098204019736582),(816,14647012050793696149510),(817,14315123789751604543522),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,119859653820506),(822,3481969),(823,28790456400),(824,3547439),(825,37782916774058281973399612),(826,14499591230488700059682),(827,138553096110173),(828,138551351492732),(829,105565331259408),(830,3547409),(831,14647165183078376472610),(832,3547417),(833,25087645880359067341373446),(834,3547421),(835,14794739135668052885538),(836,219906620964910),(837,128452353245149422426865676),(838,133605831155925),(839,126034796753829742013726740),(840,1860035030454681622),(841,3186983),(843,487301465229079083184048208329127470645254),(846,19948973322278186973741062),(847,3350827),(848,26599578134329822517215302),(849,129205234163866),(853,3547447),(854,3187043),(855,136905506832565),(856,80273610948675),(858,3547457),(859,788223404620783751),(860,2028448957264014187361744988487686),(861,14942313105852063088706),(862,1035908187906162790),(863,15052993570294320398402),(865,1089951383434608754),(866,508966137426739217),(867,1080944184179867760),(868,8966153548904489402536),(869,702641815480746012),(870,1116972981198831736),(871,1053922586415644778),(872,118209178165313),(875,3481935),(876,2974031),(878,15705358563),(880,1859759),(881,136355885244595),(882,1080992019110232231),(886,3514711),(888,4169378540207890579470),(889,3416411),(892,3514715),(894,136355885326525),(900,3394597270315533418566),(902,100949254004974105169363023),(904,73148092724444342305022091),(905,12953469085),(907,1049444828667314345),(908,3481959),(913,34760011924706101771681818),(914,3383659),(915,3416427),(917,32342381650910976496189482),(919,414375151485403150),(920,1562793056464879630),(923,396360752975888398),(924,508966138500808783),(925,126455515504777),(926,9187577558973266985127),(927,3383667),(928,131955220938833),(929,3449203),(934,623997044361407791257462669479),(936,824256598411174023),(938,995415378645098652),(939,129207314825355),(940,1026919683100868776),(942,119861331779735),(943,1053937981860438171),(945,508963938672181296),(950,128657021845651),(954,9150454355355390812312),(959,284757342233196325944452268046),(972,684627416971264024),(989,133605831188693),(1008,819735405792378934),(1010,968379483135492160),(1011,133605831123122),(1012,284757342233196325944452268058),(1013,299615645461891783585207615510),(1015,927821796849270862),(1016,963869287847886934),(1018,981864992377716826),(1020,12617924765),(1022,309519165923766794971609792538),(1024,124806851911818),(1026,396360202884530193),(1027,1053937981860438159),(1028,810743601982406702),(1030,1135006073687965820),(1076,58657297095320941465881648524662882392),(1079,139104932954293),(1118,1053941280395296874),(1140,1094495120471548102),(1142,76473745663680668939780273),(1144,3383655),(1145,1139547607875846313),(1146,12765628834750780792858),(1147,12987624852554333225052),(1148,12617703571),(1149,3449209),(1150,133603012305043),(1152,105558351282222),(1153,120960977617053),(1154,4908912642396202648349303235002568),(1155,544999332760977464),(1156,4464621029225822355481),(1157,544999332492476472),(1158,13872496542763753201752),(1159,12322934004626561294410),(1160,299615645461891774238419107865),(1161,599233709255209296722970951818),(1162,2028448957264014187371642338213922),(1163,2332742054721546701969483549163546),(1165,1094495670428688586),(1166,3023183),(1167,409871551522119706),(1168,133603280740522),(1169,193521630511121),(1170,1585386929964130384),(1171,1094481374092542086),(1172,118209782169742),(1173,113809252540462),(1174,118211527385238),(1175,950360688727310483),(1178,139104596893867),(1179,1121523864993988761),(1180,103914385932352),(1181,1589814654229069838),(1182,4612231017210393067580),(1183,963850593868234838),(1184,37783101309053563637825553),(1185,9297816617319285096494),(1186,105565331275919),(1187,3514721),(1188,3383643),(1189,409875949568630810),(1190,1562817797959811164),(1191,1134987379708313724),(1192,864771402066083904),(1193,8080588240571584856128),(1194,127005270818862),(1196,16980418780),(1197,3449175),(1198,3383639),(1199,2028466290842674116885172300431366),(1200,9335079443522806939842),(1201,1117010367546597430),(1202,2892119),(1203,1589819052812451862),(1204,3394597274163891191830),(1205,3416445),(1207,7896075762191498395694),(1208,139104060408001),(1209,14315123807345938333762),(1210,1139547611231617208),(1211,16980418748),(1213,133606032556210),(1214,139101174382746),(1215,97866870808715),(1216,14698070158),(1217,864771402401169472),(1218,78624410157102),(1219,139104060145757),(1220,10402971738),(1221,3948013102772590354446),(1222,96217603424395),(1223,11745280139),(1224,14430003350),(1225,12886393006),(1226,105565331251278),(1227,864790096179986600),(1228,113811198787734),(1229,1103514961828012178),(1230,1139547611231699122),(1231,3383631),(1232,396360752975921166),(1233,2842967),(1234,133603280724138),(1235,2941271),(1236,990912328639307915),(1238,9297942725251046023214),(1239,13208413754460270542886),(1241,783706608773414958),(1242,7932924192900087103622),(1243,15369650290),(1244,869295345544585383),(1245,16711983288),(1246,12349530259),(1247,101167351931027),(1248,1117010367009726510),(1249,396360202615660558),(1250,105564861186112),(1251,15772156086),(1252,103366375194771),(1253,4464634533977390506009),(1254,100065961099318),(1255,136905506963637),(1256,12416622746),(1257,3948017612972642934798),(1258,8966171562752638926986),(1259,3122240455364105195389349438561857214248787978),(1261,13872496542212319518776),(1262,1693419988129865753),(1263,10335264819),(1264,3416435),(1265,1670901989993283640),(1267,1612380482732572742),(1268,284758551601733291994249576486),(1269,1103514963975757970),(1270,37783101309053563100954672),(1271,13651153631026661179442),(1272,1135028616293875868),(1273,14020088512500852293692),(1274,10335928343),(1277,13577348635934461386769),(1278,13872496541113814548536),(1279,7505387898412236316570225952514146),(1282,1117027414004408500),(1283,4665484109443757495728421985124487),(1284,120960977617043),(1285,3481963),(1287,932350686452187279),(1288,14698299562),(1289,1026921332368310440),(1290,14698438810),(1291,1053945678844510380),(1292,34760011924705551143452694),(1294,1053940181017772170),(1295,139104597278913),(1296,14020088508102268911676),(1297,414381199403401290),(1298,105564794454040),(1299,3449191),(1300,118211594215559),(1303,972895728220422279),(1304,120410617782426),(1305,75264598406563314047271062),(1306,120410953081003),(1309,968389382498336903),(1310,1116998273120706712),(1311,9298280542513307254996),(1312,13872496542762007986201),(1313,113643639274792352479641625),(1314,9002983991055238496320),(1315,874060931337305936670510252112),(1316,9150404799260976144438),(1317,7084382990303103352984),(1318,75264635363109006095352008),(1320,8486326530506415587462),(1321,1094492920239800467),(1322,74959009283906837427200087),(1323,133602945056918),(1324,133602945089690),(1325,106114483306650),(1326,9039899997201130422428),(1327,1094495120471548054),(1328,287236849679589296934451019855),(1329,1094498968963555482),(1330,1121530462063894697),(1331,136905573990569),(1332,133605831098551),(1333,84629271881429188815798289),(1334,57491443542417847953778846112267059206),(1335,8634067138824709456076),(1336,1121523865061171383),(1337,14698381490),(1338,13356005721448725102666),(1339,106394770402113085169139856),(1340,396364601333694486),(1341,16443154602),(1342,136353804386393),(1343,1558314196654440474),(1344,1094498966547374234),(1345,414381199403401242),(1346,76473745663672971553079447),(1347,134156727894199),(1348,9298212923638247186507),(1349,1589814654229102662),(1350,396360752975921222),(1351,6752183951195412414550),(1352,11409768509),(1353,1094503914349478027),(1355,139102919336114),(1356,1035925232752582790),(1357,869298094524981415),(1358,134156727763127),(1360,1121502422369714342),(1361,851275993326510126),(1362,869298644146520118),(1363,12617859219),(1364,1053959970750283865),(1365,113809789468811),(1366,9298276039463033012434),(1367,3948013102772590428177),(1369,118761685926023),(1370,1139547611231748280),(1371,8966176072399915933830),(1372,1089954680358510679),(1373,69521204589670402503540930),(1374,193521630543951),(1375,193521630543889),(1377,508966138500841551),(1378,623996742240588306150480822446),(1380,284757342270103324890753482774),(1381,309519165923766794971811274812),(1382,34760233285634986286137366),(1383,1950094376806318128),(1384,824254399454986286),(1385,12617670699),(1386,1540278906819895321),(1387,500915584819685904126049440104501821702184),(1389,284758853980834210783664201807),(1390,14765744330),(1391,1914160141344309296),(1392,968389380350853254),(1393,1666430276203339874),(1394,1914087023150121030),(1395,1855613346188492848),(1396,3039579),(1397,3936217655110472940055403155513522409217073162),(1399,118209782071430),(1400,827042477460455760500823244872),(1401,118761685926041),(1402,9335079443521531822237),(1403,1878069771875745884),(1404,114852565094406983399596124),(1405,104580053358429769665429575),(1406,1022603762376592206078753235018),(1407,1121514518809747640),(1408,8412683683694915371161),(1409,28790456408),(1410,1139544311555875029),(1412,193521630511183),(1413,563013731270459452),(1414,9335106441478050889866),(1415,139101174317210),(1416,788221754078249094),(1417,193522435817501),(1419,1089975025887764626),(1420,1089971176791556242),(1421,139104530219189),(1422,103365838348427),(1423,129205234016395),(1424,12618036865563303231567),(1425,103369872980071943854538774),(1426,8633923001094430376107),(1427,7969961822627082592394),(1430,133603012305062),(1431,9335174029561080512725),(1432,1121502422705299632),(1433,9187505488733838868674),(1434,3800425643785501401110),(1436,4464630030378501595162),(1437,139104932823221),(1438,1089974476131958954),(1439,76473598085222830704083124),(1440,1090000867967975594),(1442,100616455241875),(1443,1135041812513849533),(1444,1121523865061089449),(1445,1121523315305275561),(1446,9298023808193931870364),(1447,6715398552734161813527),(1449,75263601827462591728549968),(1450,6937183316949163745137512682283054),(1451,1094503914685259949),(1452,14698381482),(1453,32342381646405727399788573),(1454,133603280740506),(1455,12886392910),(1456,9187564044322335940742),(1457,1139544861915488429),(1458,9298023808193931911324),(1459,118207566995527),(1460,995415378108162204),(1461,139101174382762),(1462,1026942225639629000),(1463,1094493471136735379),(1464,1121529913046393045),(1465,824252201505603735),(1466,7084337946058881679494),(1467,133602072543379),(1469,1089990971155439762),(1470,3039575),(1471,84628054112583101765001223),(1472,626472622208523650349258932396),(1473,508963938672173104),(1474,508963938403483665),(1475,12618090910408166268950),(1476,12618090910408166268998),(1477,8965991421514980868230),(1478,27808651550416138681237526),(1479,1139547609419415733),(1480,264950301641537240492568870991),(1481,69521167673662056447795350),(1482,1121523865061171369),(1483,136904567341208),(1484,9150553451042148909206),(1485,106115220611121),(1487,873796744135131270),(1488,9187311815255613735056),(1489,97868280184975),(1490,8486470663288824971398),(1491,1094498968963571890),(1492,1094498968963571893),(1493,1117012018828214457),(1494,1089971177127100555),(1495,36574175471424533738758161),(1496,981902926401323098),(1497,968391031765778567),(1498,8929093426470473384082),(1499,7158183473546855112838),(1500,9335151499467107565724),(1501,626471413319534464678237536411),(1502,15369437304),(1503,1058470170803388525),(1504,132504104665261),(1505,128107534688406),(1506,9187577545776375971992),(1507,134706416558269),(1508,8486470663288824971407),(1509,1135039063399170237),(1510,9335169523211398774938),(1511,117660630564950),(1512,120410684416142),(1513,1139547611231699154),(1514,100615448510550),(1515,1135022565288525917),(1516,73148092724470731120984203),(1517,963870386017198219),(1520,873799495061913738),(1521,1139547611231699127),(1522,13577312602188029493265),(1523,508955141706694670),(1524,117659959410774),(1525,126456052432998),(1526,113261912899662),(1527,8892199938323725557814),(1528,1504264403250921486),(1529,7121262966551994310710),(1530,1089970077414260850),(1531,8412584591307564245127),(1532,564559297937638673671957897362),(1533,9335142472474495918250),(1535,968374537145409671),(1537,116009886498963),(1538,96217603424391),(1539,12617859211),(1540,1080994218401956011),(1541,309519165923762284772831928334),(1542,833262149740863630),(1543,9335169527061367193780),(1544,864790096045736000),(1546,614090803521155593102628077624),(1547,864787345521631296),(1548,10268860558),(1550,9335106460720444039306),(1551,614090803521011477914552041518),(1552,193520221151249),(1553,3948017612972643180561),(1554,12322888959833657434129),(1555,128657693171867),(1556,75264598406562216347639958),(1557,9298276039463032750258),(1558,1589814104137277454),(1559,4243161012903637917722),(1560,25577393810342749760629556947743772732714110763015),(1561,12322906976431257542726),(1562,12322906976431257542670),(1563,968374534997680271),(1565,8634062630277010899082),(1566,12322816898391328563207),(1568,103365838323855),(1569,594281948101389583063862976538),(1570,118209245298823),(1571,10334953487),(1572,128655746842730),(1573,100067303096374),(1575,74960522106096258035064984),(1576,37783396492987539472703513),(1577,309521584107388850967010287633),(1578,869294791224598582),(1579,968374534997622918),(1580,1139516820879220912),(1582,1080981568514555993),(1584,864770298728800320),(1585,103916131229846),(1587,9298194954321929101383),(1588,69521204589668203077222534),(1589,101167351849095),(1590,4612194984015327518780),(1591,133602945056915),(1593,8855225365589321138288),(1594,960675626661731354803788120098),(1595,4169428079804328566806),(1596,8080583716077814079510),(1600,1002755310541218761608228102150),(1601,82209907568657337390530567),(1602,1099011915244781735),(1603,7158165463547801387146),(1606,101167352037531),(1607,13087727702),(1609,13355924648408021327914),(1610,100615448510488),(1611,544999332760715289),(1612,9334921797192467710102),(1613,1053948427959181486),(1614,1139543212648267969),(1618,1040455769877454919),(1619,1000293334364073782189368819741),(1623,8412526040113757872262),(1624,106115221545133),(1625,1135041812513841332),(1626,8929151952371149840465),(1628,9150404784419448447030),(1629,1121502422705234089),(1630,15705333935),(1631,1094498966211616915),(1632,1099011914909573335),(1633,1094495120471548039),(1634,8412539549813128274074),(1636,846774597890318483),(1637,133603012305031),(1638,4612194984015327526960),(1639,963152110539021030930667094022),(1641,103367622207080622914215958),(1642,8154424767462272884882),(1643,4464634545520651739153),(1644,5132063722038993922395282962063532),(1646,1135041810500346035),(1648,626472622208523650349258932401),(1650,1040432681274720431),(1651,8523422683936205406358),(1652,869295895166189739),(1654,9187568552321285021865),(1655,9298280542513306992820),(1657,1121521114201645228),(1659,139100369076378),(1660,1094495120404078731),(1661,616567892008974100318041473176),(1662,12215238809),(1663,1099011915446075539),(1665,1026919682631098536),(1666,68915745411550324989280394),(1668,927840490828922958),(1669,8006841801074392891543),(1670,7158183475195585577094),(1672,9335079428127026675880),(1673,827014676003959742973000204302),(1674,139104597409985),(1676,810742502202146832),(1678,8966144560948835467414),(1679,7158165463547801428106),(1680,16711983320),(1681,827014676888993628745944915982),(1682,138555110088899),(1685,1666447868389384290),(1686,940899114509532853092702052438),(1687,64684283605393649320378454),(1688,7896030713548224118870),(1689,788223954242420870),(1690,136352328261805),(1691,1121530463808970936),(1692,10067492891),(1693,8966135553199758000274),(1694,117659489140822),(1695,1121529912375124149),(1696,1139547611231649980),(1697,4464621029225755246617),(1698,309519165923766788923020664849),(1699,1711436585662898236),(1700,1139547611231772903),(1702,1089998668676251814),(1703,623997044361407791257462661287),(1704,139104060121269),(1705,13651108587333000773682),(1706,626472924476817976968210743453),(1708,76473745650166568704188588),(1709,103916131229862),(1711,136352328237176),(1713,133053793288306),(1715,1116998272381821015),(1717,106115221528730),(1718,9298023803246062305434),(1719,134156727541843),(1722,7600761188634916823101),(1723,1121515067961442473),(1724,616563056305785725889457619113),(1725,68915892990009263609151642),(1727,1135041811104325811),(1728,864774697312247872),(1731,9187577548526832779416),(1732,75264192524147749270519960),(1733,4612203982418220867606),(1734,76473745663672971553325268),(1736,7600923328665922953231),(1737,139103590629532),(1739,864786795765776518),(1740,1139543762806513837),(1743,12987588797361384185920),(1745,1121528813870317752),(1748,1103507265045233832),(1749,1504245711217238030),(1750,13208332681419566997542),(1751,133603280724122),(1752,8855491110951476633678),(1754,1080962878159519856),(1756,1139540461855793340),(1757,864795040625983516),(1758,9335079425928003477672),(1762,1026919682966642856),(1763,73148609296347495069548721),(1768,9335151511563211907253),(1769,1094498966950027442),(1770,1080963428250927248),(1775,1139543209829400749),(1779,1135043456009175133),(1780,1135020366264770638),(1781,1022435325195247754),(1783,1135024764043100249),(1785,1035911484024758359),(1788,940910601039015841510602686524),(1790,6789212565475876470904),(1791,626472924476817994559859818664),(1794,75264524637588223578980520),(1797,8855504605810728960144),(1802,1139532214713008285),(1804,940906973449409311594649436220),(1805,963856092365529116),(1806,981868287691006039),(1809,8523269561548874596490),(1810,7600842265527267221642),(1812,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872382 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec29fcc771129 0x55445280d714fa 0x1f5c46f82b1131e 0x147c00d88d1024a) (w 0xec453e853e824b 0x22945ec80d701d2 0x96400882b1131e 0x49445a81dd05e2)) (q (w 0x147c00d88df11a2 0x1ec0468598824b 0x26640a98a7d112a 0x26f407988a501c6) (w 0x234409286cd0562 0x24a2092c51f0036 0x164173451f8122 0x163609681248a7f))) (q (q (w 0x6c2c681290d99 0x4b4366401b824a 0x30945aa41258252 0x25743bd80931306) (w 0x34c0a9898f133e 0x9a427380d70dfe 0x217442b8011097a 0xe7c350458d90a2)) (q (w 0x16b4426848107ea 0x55c3bd884f082e 0x167625d86728b33 0x1f042d4859910b1) (w 0x214442784750b1a 0x25945aa458d90ba 0xc544e0881909ce 0x3a40b345998b5a)))) (q (q (q (w 0x12f418a87bc8b93 0x182618a881a8bfb 0x16bc29f85990bfa 0xd6c1cf88048b33) (w 0x208c40c88170eee 0x17f618a88211382 0x6a229c4530295 0x16bc2fe461b8b5a)) (q (w 0x16342cc81570c36 0x16a400d80510a7e 0x16bc30445998036 0x6c028858d0b32) (w 0x1104634453f8a7e 0x2f242c6c4350692 0x147c07e8093061a 0x14fe29f80111252))) (q (q (w 0x1446cb80f309c5 0x17f618c81028b33 0x1662304c4171aa5 0x14fe00d85af0a7e) (w 0x1dea2c6c58d1749 0x24a22ccc84d184a 0x445ec461b9306 0x28545ac83ad00c6)) (q (w 0x25441ad89528c3f 0x12cc204876d009e 0x2c2c3e084b71206 0x13c430f82f309a2) (w 0x13e427885d10b2 0x13a135c26b0759 0x12dc337404f8b5e 0x177c25983f50e8e))))) (q (q (q (q (w 0x34c124805d0ef6 0xa0449480fd0c36 0x16bc02883190bfa 0x6c42c84f1009e) (w 0x13e028885d10ae 0x13a31ac3b317b1 0x17e429f801b0b52 0xa7a027c05110ba)) (q (w 0x1d14071871913ce 0x215c42c84f10bba 0x119c1aa84090b52 0x213c3cf80f108d2) (w 0x13c2368475090a 0x14442e88610bf2 0xabc4f1404f8036 0x5542048a250bba))) (q (q (w 0x2c2c3de84b71206 0x208427885f909a2 0xc5441388231056 0x191e07189bc89a3) (w 0x187c17985af09a1 0x13c29f801b00a2 0x18d600886348caf 0x195e00d85a90cad)) (q (w 0x17f4268805b1521 0x14fc02882b11252 0x6c2d48657009e 0x10840df80b889a3) (w 0x3f40aa8af3053e 0xc5451289c100aa 0x16c49445fd88da 0x14fc02885fc8caf)))) (q (q (q (w 0x111c2688485009e 0x132c4ff404f89a2 0x1b9c01e8a0b13c2 0xfb412080a70dd6) (w 0x120459a816708b6 0x54c42680d701d2 0x1c441d883ab00ae 0x13c450a801117b2)) (q (w 0xf94427885d10ae 0x2c3412b8950807b 0x6fc26780f6888f 0xa7c13982ed0966) (w 0x24a407e805b00ba 0x440c0803d00aa 0x215450a8859088e 0xcc340810a807b))) (q (q (w 0xabc12080a70dde 0x28940b3845b07da 0x35c074835b166a 0xec402b8153102e) (w 0x20640088bd90e22 0x95c6cb4033862a 0xf9401940f7961a 0xce18a881f0302)) (q (w 0x270c26783551601 0x261402e87770966 0x24a4276827300f6 0x208407b80330da2) (w 0x16a401e8315103e 0x14fc00d8051142a 0xe1c1ba4033809e 0x108423485ad0172)))))) (q (q (q (q (q (w 0x3c4071815515e6 0x11b42fe8a25109e 0x1440198475090a 0x6c2d7801b0a7e) (w 0xf6062892e8067 0x13e1c18387022d 0x2132078c2e70879 0x10b407840f78902)) (q (w 0x6fe29f80330962 0xbac21686fd1539 0xcc0df825901e2 0x33e402c40f18a7e) (w 0x96452c85a9161a 0x14fc01980f10036 0x365a019c01b0b5e 0x4b401980510252))) (q (q (w 0xce00d85af0066 0x24fa078c12f0a2d 0x115407841bf8206 0x9060608cbe81e3) (w 0x216442684f11925 0xc72173c85d10a2 0xc7600d85af0066 0xe0e30f865716b1)) (q (w 0x28ea1f2c2e1064d 0xfb60058bb3086a 0xbc208ac00b0229 0x2bfc1a9442d83ba) (w 0x96c21585f4887b 0x111e2d986dc84b7 0x2f62268cc0d05b9 0x12ba276c011026a)))) (q (q (q (w 0xccc23244af8756 0x1744da4333866e 0x2e940a984b30852 0x356a078c0fd01e2) (w 0x7641888a5d190a 0x9644ea8a5905d6 0x145e09885b10b72 0x13fc0bc8deb14a5)) (q (w 0x12be2578a6e8a7f 0x2bbc12c812d12fd 0xec61d884ec8bfb 0x1afa32bc2391a05) (w 0xb2a337c10d019a 0x461842cb8af6 0x19ce51a82f08003 0x27b234ccbdb02a5))) (q (q (w 0xbd451046a58452 0x23a419983668d4f 0x1ba6065810886cf 0x42408580cb0071) (w 0x299c52585ee8073 0xb4c4dd47078c76 0x17ca169c18f0312 0x1a922f9c443089e)) (q (w 0x7840ba46a585ea 0xa9e153882c8e6b 0x236c44b88f5116d 0x1d6e70c88ae8e8b) (w 0x25ac37987450946 0xa401284688ecb 0x24a423483750ed3 0x3ec5cf437581fa))))) (q (q (q (q (w 0xd1c1a484d88ed7 0x20461684e88f0b 0x153c5a4478787ea 0xdd60a083748f13) (w 0x1e2e2bd894d11e9 0x2af23cbcd211499 0x14942f647ab928e 0x126a292c4650c6e)) (q (w 0xfcc458416182c2 0xe7c53a47cd910e 0x3be1b480ee8fbb 0x175a3fbc34716d1) (w 0x13622abc5570e2e 0x2b1238bc343068a 0x225a401ca8704b2 0x28bc18648059aea))) (q (q (w 0x153c702486d94ae 0xfdc35248b994e2 0x3f42fe8a8e8d4b 0x36c432245fd88aa) (w 0x9540eb875891bf 0x23be58e8b8a91d7 0x23d4024807f0d05 0x267c4a483db0942)) (q (w 0xe7c1fa84e90dfe 0xbb447582ea8d07 0x2164611877a91d7 0x249c50e48ff909a) (w 0xa360d3828c9207 0x2d7402f812302e9 0x200c4c949199242 0x1b743dd85af0dba)))) (q (q (q (w 0x16bc4c948038b56 0x96407e8a32925f 0x200c3c2892f06ea 0xdd626e85ab0dba) (w 0xdd2401c75d1465 0x23521bac4dd02b2 0x1eac396492f87e6 0x249c0918d0c8f57)) (q (w 0x1f72091cb1d11de 0xe7c49747ab8f56 0xa6a477c3df07ba 0x24be12c8cf3033e) (w 0x51c4c9828d1231 0x9644018a689233 0x13742dc89189007 0x6d248cc4dd02b2))) (q (q (w 0x48462241b58242 0x24c40a381229263 0xdd448c85bd09ba 0x24660ee817486eb) (w 0x24ce55d85e90f2d 0x2aea4a3c91905e1 0x30aa4a6c4430892 0xbac17883030ae6)) (q (w 0x2adc3b481b48607 0x2aec18185eb0aee 0x253409081550936 0x253426c83d10796) (w 0xdd42d8878509ba 0x110c2278a9c836b 0x2aec2f287968607 0x5644e383748bcb))))))) (q (q (q (q (q (q (w 0x299c67d45eb89ba 0x1abe221844f0d5e 0x2dbc07f87350aed 0x296207fc86d0bca) (w 0x200c2b989210286 0xf443c284dd01fe 0x13642d485b50796 0x6d42d885eb0606)) (q (w 0x3ac5b340ff86ea 0x2bf461984a10936 0x2af437f899f1292 0x216a0a1c39f07e6) (w 0x2d7c0a188410626 0x264c2dc85af129a 0x12dc3fb8c490cd6 0x24c409141b5938e))) (q (q (w 0x3fc0da830b1326 0x145429487748247 0x8e468841b58602 0xf3c1e88557047e) (w 0x25342de8b1b09b6 0x3fc18089770dba 0x2dac2f38d1486eb 0x1e0226cc5730ace)) (q (w 0x223444887a5175e 0x24ea2abc8951066 0x159e0af88f70e82 0x1dbc3a089cb0ef1) (w 0x155c2b380811c52 0x2f340a6846906aa 0xc0424d815f1576 0x146441e45578b52)))) (q (q (q (w 0x15ce11f86568acf 0x1545b5820f0511 0x1fdc24d8abb0bd2 0x16bc37081b5160a) (w 0x179607f81230b72 0x20fc2f5c3171045 0x6d409d86130286 0x2fb43fb83750b56)) (q (w 0x3fc25b85e507d2 0xab441441438246 0x155c4078c1f0f36 0x57c5dc87f70bee) (w 0x16d42d484d9160a 0x12dc0ae81430b62 0x56407f81230602 0xe640a941238246))) (q (q (w 0xdd60e188ec8287 0x1e5c247875d0285 0x1b7458285ed1776 0x1fdc30685af0b72) (w 0x59a1ccc0ff0246 0x9cc3ac817f0112 0x2ee43ae830902a6 0x273c2f68bbb0e0e)) (q (w 0x16ac068894d133a 0x48c16987f70c1a 0x112435744d981fe 0x1796044817e8aaf) (w 0x90c0e480a7010a 0x90e291850b156a 0x1d740a982730bc9 0x26742f68bbb0eb2))))) (q (q (q (q (w 0xb4c0b38bc50486 0x18345dc8309060a 0xe6467f84d90b7a 0x136c1e983cf0c1a) (w 0x90e07f81230aae 0x25344ce8dbd1771 0x3fc091860d0dba 0x142c6ff42738fee)) (q (w 0x14942218bb90612 0x25d453382c904e6 0x1834121848f1a42 0x90e4e380ff0246) (w 0x2ee43cb84430a49 0x25dc1e88b330fee 0x90c24c83011a2a 0x90e07f81230c1a))) (q (q (w 0x1b74383810f1785 0x2ccc31b85491aaa 0x43e306830b12ee 0x142c12a814105dd) (w 0x43c25485970ada 0x2bd430684d714ca 0x3852087c30b12ee 0x299408782c7048a)) (q (w 0x2bc4bb8af51aaa 0x90c26b84d50616 0x2be07f81230c1a 0x43e1cf87310941) (w 0x78c66581131479 0x2d74490805f0206 0x34412d8a870dfa 0x17c49041038b5e)))) (q (q (q (w 0xa342fe405f96ba 0x17c0df4113815e 0x16f45438bff0dfa 0x96422a81130dba) (w 0x2e92081c0af0206 0x39412d853f0a56 0x2c008830f0856 0xa72072c0af0206)) (q (w 0x96407e886d1756 0x44e1848b568207 0x1fdc2d885b50205 0x39605780e50606) (w 0x394185814116b9 0x2bc02880ff015e 0xc24497850a81cb 0xa340bc805f060a))) (q (q (w 0x183454e842b17c6 0x25d43ae829c8207 0x40c36e811319e6 0x18345f18259153a) (w 0x2be07f80af01ca 0x29a43f083131095 0xcdc00780150032 0x58426d40e58672)) (q (w 0xd0c1a283410666 0x1c5c2f6860d01ca 0x2be0578339066e 0x2bc55d894d1209) (w 0x3fe2a78b9481cb 0x61c2a782cd07de 0xce429341038932 0x11602280308247)))))) (q (q (q (q (q (w 0x227a0b0c40908b9 0x20fa0dfc39f1a46 0xb1c59e4243873e 0x1fc2122c2890602) (w 0x23cc12282c703ae 0xae212dc8a70512 0x23cc12282c712ee 0x452122c2890602)) (q (w 0x120c35f4025804a 0xdcc297427388fe 0x86a146c54b1696 0xae60ee813516e6) (w 0x1e42164cbc30aa9 0x95c66442cd8452 0xc0e0938cc485df 0x1cda187c12d0829))) (q (q (w 0x73431d437387e6 0x213c617846d022e 0x46423e81ed0046 0x26fc14f898302a6) (w 0x8e07480e30f82 0x35c07e8269109d 0x7365078152822f 0x11dc1ccc15b0f3d)) (q (w 0x7446a082e6879f 0x1b4c176885f0e4e 0x1c34185812108ea 0xfd443087c10d42) (w 0xe7c1eb84bb097a 0x12dc1ad849d0ab6 0xf4c16a877a87a7 0x256c1e7845685ab)))) (q (q (q (w 0xe7c16a84a10dea 0xb545c88c6106b6 0x213c0748d8085ab 0x31dc42b43cf81fa) (w 0x16c442683d390b6 0x213c1e785b30b52 0x2b9a1e7c0d701fa 0xfd44cf885b0442)) (q (w 0x1dec2cc85a91682 0x24c4c1805d1022 0x54c4c780d310ae 0x4400483cf0b62) (w 0x31aa069ca9303c2 0x270c23b879f01c6 0x260c04484810ef6 0x1154425825702ee))) (q (q (w 0x1d4452843ef80f6 0xfbc17881df082b 0xf3c06985b102a6 0x102454e885c81a7) (w 0x11dc13d8a83185e 0x38c0de879f132e 0xa04427829d0542 0xf3c0ef81db05ca)) (q (w 0x4843e084bd0232 0x1c0213dc13110a2 0x139c430885d0ca2 0x265c23b8309185e) (w 0xf840de81a10f3e 0xa7415082f301c6 0x367a22bc4bd05d2 0x25242d480230dfe))))) (q (q (q (q (w 0x11dc251885f0f3e 0x217461784171672 0x4641e7845704b2 0x4843e084bd08fa) (w 0x9ee13d813110a2 0x2f8422bcccb03d9 0x212c13d884f00aa 0x9ee23e812d0252)) (q (w 0x252437f8c211099 0x213c42e84170946 0x30ba26ac8510232 0x56c26bc79f08ee) (w 0x46442e84d50ef6 0x20b226ac851109e 0xfc442c80e104f6 0x2a0c4a5833d073e))) (q (q (w 0x214c098885108ee 0xe6400e81190fc6 0x13664e882dc8733 0x30ea291c4751489) (w 0x129a292c133017e 0xb52293c5e315d2 0x16e442b453f882e 0x217a2aac53f0a93)) (q (w 0x95c0b945578066 0x5ce14f829d0342 0x17d2177c30705dd 0xb544e2455b8dc2) (w 0x86a2ccc84d082e 0x1a443a945e596ca 0x215c2dd85988bfb 0x149231bc8511326)))) (q (q (q (w 0x4417881df0b76 0x3cc4c980bd0252 0x21742dc86368caf 0x195c4c9855b1326) (w 0x2f607980bd017e 0x15222adc55510b1 0x2bdc369454985aa 0x16bc42d890f0af6)) (q (w 0x10241cf85ed0bee 0x16e442b84bb0a92 0x156c42e8cbd1326 0x16ec426885110b2) (w 0x17f431545499326 0x183442f82a708f6 0x16e424085ed0bee 0x39c3cf80d708aa))) (q (q (w 0x2f44a885bb109a 0x12062a488611326 0x21644c9855510b9 0x215c20482d48a93) (w 0x152442c85b90902 0x21444c985bb109a 0x74a240c993197a 0x102c649855f0b0a)) (q (w 0x1c9438684a1083e 0x1a6c387899f1292 0x13a433086650dfe 0xfd41f8807f0236) (w 0x12f41cf898b155e 0x1f8c42985d91202 0x1f045d680471092 0x2f6c0ad81550ef6)))))))) (q (q (q (q (q (q (q (w 0x35c22a88510902 0x53441683171326 0xf4c5af41d390b2 0xf4e4c985b90b5e) (w 0x39c3cf80d708ee 0x5345d680e792a2 0x39a1f8c0bd1326 0x148c1e940e7817a)) (q (w 0x12c430684e08903 0x11d42f4885f1462 0x1b841e9848114c6 0xbc407181550222) (w 0xfc407381dd17b6 0x264c06b845503a6 0x39e4c985b5029a 0x34ec18881470965))) (q (q (w 0x2d7412c86dd00b2 0x14fc276885080b3 0x2f407c895108aa 0x217407383cf10b2) (w 0x1b9c37984a083a7 0x334c56b845c87a7 0x1ccc0d784c1098a 0x267c0c087c112b6)) (q (w 0xf6c43089390daa 0x8841fb8c0b021e 0xe7c20b85ab10b6 0x74c3bd885110ae) (w 0x260c04287111022 0x215403d809100ba 0x2f44a880d708aa 0xf3c42c80e90f3e)))) (q (q (q (w 0x11f452c885d05da 0x45a087c0e701f2 0x16dc146885f08f6 0x13fc42e80e90f3e) (w 0x21441788297079e 0x1f0422a8a5909da 0x2f44a88065028a 0x3e423e82ed021e)) (q (w 0x11dc566411781ce 0x45c42b84f1028b 0x35c22a84ed10a2 0x3a43cf80bd12a2) (w 0x296442e83cf10b2 0x3e423e82f10492 0x514428411781ce 0x254406b84550762))) (q (q (w 0x2174074879f017a 0x11f4178824914b2 0x2042110c0e701f2 0x148442d82070b5e) (w 0x1b5c38c890f07be 0x3dc23b845b0dd6 0x35c22a8221109a 0x45c1ca80e90f3e)) (q (w 0x296442e885709e2 0xf3c42c80f908fa 0x329404f420781ce 0x2f9c1f98205151a) (w 0xa3442f847b040b 0x204442d884d0443 0x81c2dc85ab0b6e 0x1e7c22a8117072a))))) (q (q (q (q (w 0xf3c52c84ff01d2 0x3e423e82f1052e 0x11dc102411781ce 0x3a43cf85ab10b6) (w 0x20441e78a5909fe 0x33140c08b650436 0x7ec0328395052e 0xbc442a81171426)) (q (w 0x254423e810f05da 0x213405e80e701f2 0x11dc4b38b12840b 0x35c22a820501ee) (w 0x1f0443080e90f3e 0x215408b8cc50302 0x39c07c895108fa 0x105c2ce40f7817a))) (q (q (w 0xec442d88510af6 0x1941ca80f70b5a 0x604509886103f6 0x2174179810f022e) (w 0x215452c82f105da 0x3e44a8847d08aa 0x39c1e78859017a 0x1b74540805881ef)) (q (w 0x178c4ef864a821f 0x1ca439287430ec2 0x45e2bd85610976 0x217c23685f714cd) (w 0x1d0c6698b870bba 0x3a43cf80d712b6 0x105c08b88610302 0x215c27884ed10a2)))) (q (q (q (w 0x7642db810f10ba 0x16b442d845500c6 0xf3c42c80f703a2 0x11f442a80bd12a2) (w 0x5ba0fdc0e701f2 0x5be2f185dd04ca 0x11c423c83610d71 0x1d1c3768b8708ba)) (q (w 0x512102c41702de 0xe6c25182050162 0x21243f188530e56 0x3a43cf828501ae) (w 0x21840c081af008e 0x13b44288417022e 0x15842bf86f510aa 0x217427881fb0e52))) (q (q (w 0x254403181d9021e 0x115405e80f908fa 0x3dc0e885b710ae 0xf3c42c85ad10b6) (w 0x11e448a40b181ce 0x1bb405a8b870496 0x1d243a380c90982 0x17dc49c85dd0f82)) (q (w 0x127c10286530cb2 0x2c42b2857d096e 0x1ca42b085790afe 0x21840c081af03f6) (w 0x13c44288417022e 0x215c087885d09da 0x21542d685b710b6 0x115442487e310a6)))))) (q (q (q (q (q (w 0x3a43cf828501ae 0x74402383cf10b2 0x254407b81d900c6 0x39c07c847d017a) (w 0x1e7c0cf82208163 0x13fc0ee881101d2 0x11542768851073e 0x16ac42d83cf10b2)) (q (w 0x18c2ec81d310ae 0x39c07c895101ee 0x2d6058884d017a 0xbac25d82f31595) (w 0x2d40c08a1310c2 0x215c20b85ab10b6 0x176427681d310a2 0xf3c42c845510aa))) (q (q (w 0x254407b81d900c6 0x39c07c847d017a 0x35ba05ac0b1109a 0x11ec52084590bee) (w 0x33cc47d895b10be 0x324c59687290546 0x127469d84ef0a5a 0x2164074879f01ae)) (q (w 0x964058884d03a2 0x76405a885d021e 0x11f44a880f700c6 0x2f407383cf01f2) (w 0x359c63c40b188aa 0x145c2f78181125e 0x2144259814714ba 0x9645ae810f0162)))) (q (q (q (w 0x18c0ec80b510ba 0x11f44a880f703ba 0x2f407380f9079e 0x2c622a885501ae) (w 0x67c63181f1132d 0x295c52c8b5d0346 0x2f62d88912816b 0x2d144c1871107ae)) (q (w 0x339c4e88c11033e 0x54c05a845510aa 0x2f2073c0b10262 0x4c4004800b012e) (w 0x95c3888176817b 0x3de30f81f105e2 0x212c05a80e7017a 0x2c4098815308aa))) (q (q (w 0x39e09880f6817b 0x76c07bc3ef05e1 0x2400580971226 0x54c22a884b01ce) (w 0x45e05e81310162 0x2c40a980bd01ed 0xa8207bc1310012 0x9c07b814585be)) (q (w 0x3de09880b102a6 0x2407b83ef05d5 0x2f409880b102a6 0x74e388895081ef) (w 0x155c0fdc2c10539 0x74c12b8c631822 0x115408b80f70c3e 0x2f409880b102a6))))) (q (q (q (q (w 0x2964109841481ef 0x2f407b825914ae 0x2f6058813102a6 0x54c05e8ba31325) (w 0x30ea07bc0b10262 0x3dc06281178b6a 0x26640a98091128a 0x4c405880bd1326)) (q (w 0x1bfc49240bd90a2 0x127422a83db133e 0x1e7a07bc3f5017a 0x1f044af815501b6) (w 0x1f8c42984bd0972 0x98c2f041d3817a 0x19944ed85fb0d52 0x128a102c3a112be))) (q (q (w 0x2e1c10280ab03a6 0xd5c1ae895d11f6 0x24944e186ff0e06 0x21243f1885308ea) (w 0x2f420b849d08aa 0x278437980f707ea 0x127422a89248157 0xfd40558701017a)) (q (w 0x2e241ab82048157 0x1c0c4ae873f11f6 0x37c51184e70dfe 0x9a461784bd0236) (w 0x55c3cf84750f82 0x21243f1885302b6 0x215a07bc0bd082e 0xf5c102c0bd0b32)))) (q (q (q (w 0x2ac6c888110b72 0x2ae1eb80f70ef6 0x35b207bc4750c05 0x81e12b83ad18c6) (w 0x46409080f70f81 0x2f4058809702a6 0x67c07184d881ef 0x260c12b8b45053a)) (q (w 0x3dc23e855702a6 0x2ac42685bb1326 0x2f420b80b10c46 0x37c1d2811e8157) (w 0x21641ce8a231506 0xbbc43081db0976 0x265c23b81370576 0x38c15b879f02ce))) (q (q (w 0x2a412b829d03f6 0x260c04b8093011e 0x21243f1884b02a6 0x264c05e84170162) (w 0x38c26b408f87ae 0x4b40908e230f82 0x2f442581190252 0x36c08f8a828127)) (q (w 0x2e1c1d081d301ef 0xd5c4cf895d07b6 0x4dc27589c30dfe 0x1e7c0b383f508ee) (w 0x31ac04480e30ef6 0x105c42487e3003a 0xe720e9c07b017a 0x270c25d835d01ee))))))) (q (q (q (q (q (q (w 0x11c14c847710c2 0x5543bd809b0f3e 0x21243f1813702ae 0x1ec42680bd082e) (w 0x2162023c0b102a6 0x11dc511839f0b62 0x2f43e084bd0f3e 0x3de2d888fe8137)) (q (w 0x1f0425e809b02b6 0x24c0a981d3008e 0x105c05885b7109a 0x11e4c98811017a) (w 0x213429f80d310b1 0x215c4c980bd011e 0x8c6c0408f808e 0x1f0442c8c2f05aa))) (q (q (w 0x23c08c812104f6 0x17644c9804710ae 0x1352011c0bd082e 0x2f424e845507ae) (w 0x11e09087c10bb2 0x11c047c5bb1099 0x2f409087c1097a 0x16e410240478046)) (q (w 0x2c401180471332 0xa32011c0ab10be 0x69405a4047833e 0x264c52b8259082a) (w 0x9ec36e8d3a8127 0x54c094809b834a 0x264c12c8a570126 0x2f424e80b108aa)))) (q (q (q (w 0x34e05881528157 0x12f455783990ef5 0x34c08c81210f82 0x2ac2da8859017a) (w 0x324a069c02310ba 0x1c94387870d083e 0x12437f8665133e 0x274c2748aaf00fe)) (q (w 0x36ea0d2c3f50d06 0x54a0e9c4bb097a 0x34e05880d308fa 0x74442c81d30349) (w 0x9745bb85c507f2 0x305c3bd80a90252 0x21243f180d3011a 0x8c42e80ab017a))) (q (q (w 0x295a055cb5f0153 0x4a405582590136 0x217405e849d08aa 0x54a04dc0b10046) (w 0x213404d89990126 0x2c4011885d0152 0x24e1cf81f28047 0x26e1f585b3184d)) (q (w 0x264c054c457053d 0x3ec09480550b76 0x3ec09480a88157 0x8c3f2884e8153) (w 0x6140d640b1885a 0x242205ecb4d16ca 0x3ac3cf885f054e 0x216c1f985b910ae))))) (q (q (q (q (w 0x3f45af89930b5e 0x25d2069c023109e 0x21420d2ca85079a 0x11844a084b10976) (w 0x3ec5db82f308da 0x213c0a680fd1326 0x24ca0d6c84b0046 0x1dec30581ad1aee)) (q (w 0x2f40ab8147060e 0x216406981a510c2 0x16ec37085b510b6 0x2eb413885b90b5e) (w 0x3ec02a8855176e 0x1dac0ee8151029a 0x213c07e89931096 0x13c43d540d38046))) (q (q (w 0x215c42c8b5f10b6 0x264c2dc85b50b5e 0x274c4e241ad8976 0x14ea102c8510976) (w 0x282425a84b7072a 0x234062877b040a 0x1ec4a2814f132a 0x6b442842059326)) (q (w 0x217410281530262 0x310a0d6c86101a6 0x4c442885b50b5e 0x21340a987c10232) (w 0x249c2dd89451262 0x264c4c781ad04ba 0x34c011884f1096 0x27bc247885e835b)))) (q (q (q (w 0x614020873f0172 0x59c5a683470dfe 0x12dc0a384e109d2 0x12d425984210812) (w 0x2174430824916b2 0x31ac15f805d00b6 0xfd415883d71096 0x186c0a98c370ef6)) (q (w 0x964069829f03da 0x8c427805500ee 0x12ec07b4041835a 0xf5c02088510b1a) (w 0x54c30d8c6b186e 0x964408829f03da 0x21840d682b100ee 0x34c011884f00aa))) (q (q (w 0x70449b85568083 0xafc14c8181033e 0x186c6358c3707ae 0x96414f81ed02a6) (w 0x212c42a82b100ee 0x34c011884f00aa 0xe7c42c40418082 0xe5425a88510b6a)) (q (w 0x25144c98995018a 0x2e602080d302a6 0x16d40e98ad305cd 0x1b4c154872710a2) (w 0x2e429d83db096e 0x1dec1fa85b910ae 0x2654046825d018a 0x54c4cc807b128a)))))) (q (q (q (q (q (w 0x2e606980411326 0xe7c48f83f308e5 0x46402080d39326 0x4c442881210f82) (w 0x1044c989c50172 0x104055884c8083 0x8c42780b908fa 0xa0404789928083)) (q (w 0x23e011884f0082 0x1f8c34181d305d5 0xfe442c808f1092 0x4dc02082811326) (w 0x8c42781570ef6 0x2344c5877a8157 0xfe442c808f00f6 0x19cc42880ab0f82))) (q (q (w 0x213c02082811326 0x2c40a940ab8046 0x10414089930156 0x34a055c023109e) (w 0x46404780410502 0x4843e08023109e 0x2714055813110a2 0x213c02082811326)) (q (w 0x105c25340238046 0x23e1ad88d08083 0x10ca055cb7d08b9 0xf2c1db40b197a2) (w 0x34e1f08b3c8173 0x13b207bc30905d9 0x59a0d6c1e300c6 0xa2c15341d38616)))) (q (q (q (w 0x1fa403d8d38840b 0x241421742218efe 0xc5440b424b8c2e 0x606096818084c7) (w 0x117213dc4170945 0x16bc131428b882e 0x172a131c5ad109a 0x131c32842a78452)) (q (w 0x6fe0df83da8577 0xb560b681710ac9 0x139a173c3af0969 0xbfc17642ef8976) (w 0xd7613b840c85ff 0xd860f188070d31 0x18421ccc46d148d 0x16e45f443af858e))) (q (q (w 0xf36062825e876f 0x12f44538a971131 0x13dc64b43cf8992 0x9d430c83cf114a) (w 0x5643e485150bee 0x2afa1e7c15d0f4e 0x13241f5c27909be 0x8b43f883cf114e)) (q (w 0x16fc10e823112de 0x5643e4889f0402 0xf3e0af878307fe 0xb1c3f881d701a5) (w 0x25ac57c88a51976 0x17642648abf0e02 0x335a1f7cbe9064e 0x22940da83f18bee))))) (q (q (q (q (w 0xa8c1f788a704b6 0x1f2444f85bf064e 0x1e0c0ae87a702b2 0x2fa42ec83cf02be) (w 0x6c4696425b906a 0x96c0d8c301114e 0x5640af87c90f06 0x226212dc89f179e)) (q (w 0x4640988885155e 0x229465d88eb0b76 0x6c419382a31212 0x1f243d3878307fe) (w 0xf3c0ac815d02be 0x227444f889b106a 0x96c5f488a3076e 0x6c65f485b5179e))) (q (q (w 0x9d45c08cbb1a05 0x356212dc1d70a2a 0x6c469e42758316 0x34dc1bf8da28363) (w 0x6c60d88be886ff 0xf844e8858f0ebd 0x57416d43b79aa2 0x17d41208cd485b7)) (q (w 0x30c21843cf85d6 0x285a1f0c4430956 0x62c2d480d11ba6 0x27f441e43ef84aa) (w 0x109c12f43ff908a 0x25945c3440d8852 0xc9a20fc47709d6 0xbe433144319baa)))) (q (q (q (w 0x16e400d444385ee 0x21ec1fd826a8037 0xc246da44578342 0x115e0cc8457060a) (w 0x284c6da82770539 0xfea238c1991182 0x105c04944738342 0x2244458835b098e)) (q (w 0x2664450807b01ce 0x16d446a82b102a6 0x1f4c2398a5911ba 0x21ec23881f1060e) (w 0x23840d188cd0342 0x21ec135409388ae 0x6841fd80930342 0x39e5a28c728127))) (q (q (w 0x36d40fb81f10436 0x68e13b898f0126 0x263c04980e71819 0x8861cf822081cf) (w 0x24c0d1814501cd 0x39e4c7887b02e6 0x23541cf84f10a4d 0x16d444888cd0232)) (q (w 0x2542dd85b902a6 0x263c12482570d8e 0x39c5ac88b1082e 0x295c46e82b11142) (w 0x39e04982a10126 0x95c1728c050d8d 0x24c07382a1131e 0x1b1c1fd842c8127))))))))) (q (q (q (q (q (q (q (q (w 0x39e04980f301f2 0x6a0a2c0930526 0x347a0d1c09301f2 0x115e0a2809310f6) (w 0x39e049829701cd 0x2f1c56684af1161 0x18fc31c846d13d6 0xbb40fb8db5038e)) (q (w 0x93c46a85bb09e2 0xa6c2da821b0492 0x16e446e88cd01ce 0xfec04888a114b2) (w 0x51404980d701fa 0x77400880090346 0x105c1e9409388ae 0x1bf425840e79712))) (q (q (w 0xcc42af8874828b 0x1db461d41a3865a 0xbb2099c0110266 0x1fe2198c30b0242) (w 0x78460343d38616 0x11c62248bb888af 0x12d2239cbf1112d 0x1b3a23ac4b313e2)) (q (w 0x11f62da85b9094a 0x2b4412b803f1b2d 0x127e6768e048903 0x1fd420b80ab0bc5) (w 0x11f435e835b0832 0xcdc06b82490b72 0x1fbc5ea8177066a 0x96412b86c30b76)))) (q (q (q (w 0x182444240ab8902 0x221c449888f111a 0x11f66bf8d86866b 0x32cc21984410c75) (w 0x2fe4674821a8903 0xa2e1ad828a894b 0x3372055c0f90155 0x52a229cd7f08a6)) (q (w 0x1cc24a847d089a 0x4b407480fd060e 0x153c3ac854d0156 0xa4c4dd825919de) (w 0x10041da414b849e 0x59c032823b014e 0xd3422484b102a2 0x10c12b8481025a))) (q (q (w 0x242d7849f01d2 0x2ac0ec85a901fa 0x26ec677854f0eb2 0x964149824f06fe) (w 0x156440d43b58296 0x209c40c88231042 0x113618a80228803 0x12541da807102cd)) (q (w 0x127c2a680e90296 0x1d6405580fd0b5e 0xdfc4dd8cef0a9e 0x52e12c8293049e) (w 0xed6512844d06f5 0xdfc2d7849f0b91 0xdfe1498259049e 0x1ce183807308a5))))) (q (q (q (q (w 0x21403885d1014d 0x2407480430476 0x1cc1bf824f0eb2 0x153c3ac814b0c76) (w 0x26ec127825919de 0x10e055812d0526 0xaa4038c44d0801 0x16b42318d4d0b52)) (q (w 0x35c176833114ba 0x1ce236849901fa 0x7842d5861f00e1 0x11b44f5807305be) (w 0x6142a787890c72 0x4b402181810932 0x9244dd85af01fa 0xa4c06b825704b2))) (q (q (w 0x10e0558009052e 0x1004038c03f0899 0x92412c80d70b76 0xdec3cd407381fa) (w 0x3a407e807300e2 0x35ea039c5b70b76 0x52e055812d0526 0x95c0a884a50b79)) (q (w 0x5414b8293049e 0x240a580470086 0x3f412c84ff0156 0x206c1f9841e808f) (w 0x1e6c4138819104a 0x3f406b844d102e 0x10c039804701d2 0xcc40b3414b84b2)))) (q (q (q (w 0x1d640e3823319de 0x86c13581f783ee 0x11c0a581dd0122 0xa5c149824f04b2) (w 0x4b407480150012 0x18f2039c0730156 0x14441a8850d092a 0x3f414980730696)) (q (w 0x2a8c1ce407381d2 0x206c0a5c819076a 0x8c18a8457104e 0x8cc587820a8467) (w 0x96403981e10b6a 0x3a407e804301ae 0x11a039c0ab025a 0x4b431a82931376))) (q (q (w 0x1cc12c80fd0762 0x11f415440478156 0x91c14681810902 0xa4c12782571376) (w 0x3a40218009052e 0x13b4096863509fe 0x1cc12c80fd0762 0x7dc15c40438156)) (q (w 0x1c4402389bb0086 0x4b4039861f05be 0x95c12c80fd01d2 0x2ac0048293049e) (w 0x11e22284348087 0x33ba039cb7b0c76 0x353a055c2c10a9e 0xb04055829f19ce)))))) (q (q (q (q (q (w 0x10c12782590eb2 0x26ec1618b968157 0x8ce1fb83dc83ef 0x91e0de89d11a05) (w 0xa361bb83790b8d 0xae623b80e108b5 0xd4644b8de91999 0x8b41918d0904ea)) (q (w 0x223c448821d0462 0xf8437085ec86ef 0x1546a0860d11d6 0xa24180824511e6) (w 0xdee1898023050a 0x10ec44384e50a11 0x6c40eb8ad516b2 0xb1c02a874b1a12))) (q (q (w 0xbdc1938cbb0d0e 0x25ac6fc88df05e6 0x89437f870112ba 0x37a41a884e9044e) (w 0x223c1bb837b112e 0x1e043f6888b1112 0x5743d281590f8e 0xa140af87411122)) (q (w 0x16d418980230c46 0xab42dc8c14844b 0x1e940af8225112a 0x16bc189802302ba) (w 0x95440442258b76 0x8e4191823f142e 0x8c18b83e28473 0x95618b88170626)))) (q (q (q (w 0x25d45c78dc70c7d 0x2fa44148055064e 0x207c2368477090a 0xd461808cfd0f36) (w 0x13c439f8ae3142d 0x2cf441086ff03de 0x9d42db89230bee 0x208c24c88250a52)) (q (w 0x33821bbc8270602 0xdee1808b3d0ae6 0xddc1bd85ad1ba9 0xd440af8777103e) (w 0xdde1808055064e 0x23b45c285331051 0x8e42db88251042 0x154193821d06ee))) (q (q (w 0xd44180815f0eee 0x20941f8852886ef 0x2baa11cc3010472 0x252c273839b074a) (w 0x464098881b097a 0xab411c828900f2 0x1e6c40e88130fb6 0x1ef40af877719fa)) (q (w 0xd44180882302b2 0xa1418b83130046 0x1b742048bd28473 0x350425b85b70b26) (w 0xd4418082391052 0x16cc1bb81b101c2 0x33f43cd83130046 0x197211cc317050a))))) (q (q (q (q (w 0x4c45ac81ad00f2 0x8e4413826907d2 0xd441bb81b101c2 0x1ef42d982550602) (w 0x205c67e879b02b2 0xc4c18b8023044a 0x1d5404d4225850a 0x2a6401781310cb2)) (q (w 0x326414f815303f2 0x95c02186171256 0x2cc410685b30a52 0x5642db82bd0932) (w 0x1ef204dc0510602 0x8e608c8121185e 0xbac12b82930675 0x4c411c881a84ab))) (q (q (w 0x1541da881904aa 0x2afc3bb425581c6 0x98c0ad86ff104a 0x8e425183b51292) (w 0x12f40548819082e 0x48440d8d970f7a 0x464098812d0252 0xc72131c8170136)) (q (w 0x54c07c80430b6e 0x98c17582571256 0x205c04d882704aa 0x52c06b81cc84ab) (w 0x54c323892a8297 0xa640bb426981d2 0xa044948077022a 0x9a40a586d100aa)))) (q (q (q (w 0x8c4138815093a 0x5da08ac30b0136 0x24a403b8299012e 0x8c36880550502) (w 0xec456881cc8297 0x52e04d88150296 0x95c0fd80331051 0x339c0a980971256)) (q (w 0x206c0a580e301d2 0x2024185881f022a 0x8e208ac3050612 0xa040718819076a) (w 0x4c417082631036 0x205c04d8255022a 0x16dc02c409b904e 0x3cc5688a9300c6))) (q (q (w 0x33dc52c81f102a6 0x2d7418082590502 0x2b4405a84e280b3 0x16404b89851256) (w 0x26c40b8b5d0602 0x2d60d3844680b3 0x34ec56889b314ae 0x164098812d0252)) (q (w 0x205c04d82590502 0xa0405a8d3a80b3 0x5ba04dc25914ae 0x208c278851d036e) (w 0x794036831f0b66 0xadc0118997135a 0x1e6c5218829057a 0xa8c07181bd0326))))))) (q (q (q (q (q (q (w 0x203c3ed829d0542 0x1ef441584c7103a 0x13c421f40b5882e 0x1d0c05a82490bc6) (w 0x1ad4342871911f6 0x128c37d86f70dea 0x131c1f68819082e 0x26c41088271056)) (q (w 0x2b444d981210f7a 0x4c4094881b025a 0x26e2db880f0232 0xec440d83b51b15) (w 0x206406b882b0bb2 0x2d64078ad101fa 0x7c403185b7021d 0x209c52c8b5d1526))) (q (q (w 0x3cc07e8ad1016a 0x67c5a240b5901e 0x5c0fd88290066 0x95c63182f103e2) (w 0x54c04b892b075a 0x205440f80b51556 0x81c4954017901e 0x3a45558153012e)) (q (w 0x26c1f1801702aa 0x203c40b881500b2 0x5742264017844a 0x19dc666884680b3) (w 0x21045ac8b0f18aa 0xc9c10e8bef0a02 0xe6204bc83f02b2 0x25042bd8abf18aa)))) (q (q (q (w 0x40c4238bd71082 0x25c1798aa50602 0x1de412e8253018a 0x20fc008815902be) (w 0x2d662a8d448137 0x44226809b1439 0x1e619080788137 0x113403c85b30135)) (q (w 0x25c280858a8137 0x210a04bc011064e 0x78c264893d16ee 0xbcc18082fd108e) (w 0x211424285b3012e 0x1643ce80110136 0x20cc03c81590f7e 0x5c2268071044a))) (q (q (w 0x57c05a8778812f 0x26e0ac87bf0992 0x26c05ac5ad0275 0x11341798301108e) (w 0x27ea04dc5b3107e 0x69438288450cda 0x97c41e86dd157e 0xbac2db88411baa)) (q (w 0x100c41b410f8b5a 0x43a08ac4b7097a 0x1e43bc88311076 0x31541f5410f889a) (w 0x211c05a815f0ef2 0x26c193821d021e 0x1e40af85b3107e 0x45402c8aab0202))))) (q (q (q (q (w 0x11340ac87bf0fc2 0x5c0388833012e 0x14041764059844a 0x242d9809b064e) (w 0x1134419807900b2 0x16600b8071044a 0x14d451d840b1069 0x19b425185cd0812)) (q (w 0x1c141d2839b1292 0x88c55f891f0dfe 0x16dc420883d18aa 0x20e42d9883f0b5a) (w 0x740af87790fbe 0x11340ac87bf097a 0x2734098814d106e 0x1c441980590232))) (q (q (w 0x176a02cc225002e 0x162038c059044a 0x2d143f740978b76 0x201204dc0950432) (w 0x7e418f84a3130e 0x342401186b50df2 0x2fdc3a48747043a 0x105c19a859f181a)) (q (w 0x924172824f05c2 0x68452b82a11126 0x4a409088870fde 0x26c0a981190262) (w 0x16d42dc81730546 0xac4442888b10c6 0x263c04b807100b2 0x10c00d409b80b2)))) (q (q (q (w 0x77409685af05e2 0x26c07c80f30fde 0x16604b805900e2 0xa7465881991425) (w 0x18342944071853e 0x26e30c8dd0812f 0xebc550838d0dc9 0x83205ac2511a7e)) (q (w 0x93c1598c9b0b62 0x26e4657410198b2 0x10c14d81990342 0xaf44dd8cb100e2) (w 0x43e021829e80e3 0x25ea08ac2bd1542 0x7c4123814b8a16 0x9dc0de825914b2))) (q (q (w 0x5e419b8a6882df 0x248447c81cd82ea 0xa840b78b5c83cb 0x19ca0b7c259053a) (w 0x62c5fd41fb8262 0x43e087829a840f 0x25410cc0f902a5 0x43a11cc131044b)) (q (w 0x6760ce82518582 0x2972129c8f902a5 0x79212ac4b3028e 0x52c68141e580be) (w 0x98e09683ba8297 0x162134c5af07dd 0x2c18c4277987a 0xa661998b26850b)))))) (q (q (q (q (q (w 0x162159caaf00b1 0x7cc02c42b79316 0xbf64e1805883e7 0x12ba18cc00b09c5) (w 0xd1c07743219352 0xcd6098863481df 0x16219dc0110a49 0x2c421743518a76)) (q (w 0x6e2d7801a8163 0x1621bbc3331575 0x298402c41a98352 0xdfe4e9805886f7) (w 0x1621c6cb3500b1 0x31dc02c43998fd6 0xe962a388b88737 0xeda1d6c3491299))) (q (q (w 0x2d6c02c43b18316 0xeee48b8058876f 0x3921c1c12d0705 0x17cc1e740e58666) (w 0x60018000879f 0x96a001c62f0495 0x118c5a4424b83be 0x16dc160829f0a5e)) (q (w 0xca12dc54b033e 0xd2c07740338c46 0xd2e1a283ac81df 0xdb203cc0791325) (w 0x4a40f6436d826a 0x6002800083db 0x86a001c60d0005 0x17c2002c0950336)))) (q (q (q (w 0xc041758a1f07c2 0x4d609a842c875b 0xf8e26484851279 0x143c46180af0ca5) (w 0x175444c43eb8a22 0x34420dfc1bf07ba 0xa6a1f6c30112ee 0x188c5de8dfd0322)) (q (w 0xa221f7c051057a 0x6021f8c051057a 0x43c0dd8623177a 0x100602883f1057a) (w 0x69c200803f1365 0x8440808dc5154e 0x43c0dd8623177a 0xc041f88051057a))) (q (q (w 0x115c25680b8807f 0x25c401f85bd1682 0xfbc587892103f2 0x6ec10881011b8a) (w 0xf5c1f8810f0602 0xaf43118bbd00b2 0x2e6105803f80a2 0x6fa080c11500a1)) (q (w 0x2af41f986ff133e 0x2d465883ee822b 0x4040cc8051057a 0x2a6a05ac0b90b72) (w 0x2d43a6873d04fe 0xfc08080b90b72 0x175a01fc051057a 0xe2c2d585a5041a))))) (q (q (q (q (w 0xfc24c82bd068e 0x1c402840b580a2 0x2d42258d0a80e3 0xe945b081110c72) (w 0x16a4055829d00e2 0x2ef408783910056 0x14424c82bd0c46 0x9742fa403f807e)) (q (w 0x2a2445b40518856 0x225c470847300e3 0x2d6010865a8157 0x2e664986d907bd) (w 0x40645a82ad1a85 0x26ba088c267194d 0x15a20dfc3dd04fa 0x3843d6420b8a8a))) (q (q (w 0x8365908459107a 0x99e58489651641 0x235a13ecccb0619 0xaf61ca839f1682) (w 0xc361ad84f10b21 0x2ba153c3f7054d 0x80c34e438b81aa 0x8408e811b03ce)) (q (w 0x30cc47a856304f2 0x267c4a487250cda 0x15ec55e86ff0e0a 0xf5c3be878f0e82) (w 0x30d20f3c39f0992 0x2af437f81e7133e 0x13241eb878f0e82 0xfc2d782d083cf)))) (q (q (q (w 0xf1c2af41e783ce 0x1a341c442038782 0xe2621183450fce 0x15da1c8c3e7107d) (w 0x36ba1d2cb4d03fa 0xbec4d243c185f6 0x1d641ba88f2878f 0xdd630683ad078e)) (q (w 0x12420b841b06c5 0xf6447a84a10042 0xe7c4cf8949186a 0x3b616180ec8093) (w 0x21a161c3d700b1 0xd8e13280ad815a 0x34ec06180bf02dd 0xb9a061c25914d2))) (q (q (w 0x2bc205fc0bf0176 0x199c36086df083a 0xeb653f84a10166 0xf9e07980f90d95) (w 0xbb21f7c5f71a8d 0x109c2588cc10dfa 0x121c211837687e3 0x27cc41443498692)) (q (w 0x10062dc899286ef 0x7940968d5b1ad9 0x113452b80f915a2 0x35bc395440384b2) (w 0x29646b681d104fe 0xe7c12c805f025a 0x4a4481405f80b2 0x100c0d3805f1366)))))))) (q (q (q (q (q (w 0x209c26384f91046 0xce427785b90f7a 0x17e200844d0c86 0x209c12c82810185) (w 0x17c2dc8403889a 0x209202fc49d0802 0x16c42d588231596 0x26b402c8819082e)) (q (w 0x16e43de84c70046 0x17e226864300be 0x11343de84c706fd 0x1ec61b877712aa) (w 0x1dc14f81a715de 0x16e402f805501fa 0x47a02fc401089a 0x2a0c06d80df0742))) (q (q (w 0x37e20b839d1446 0x324c39683b51605 0x100c14081d109de 0x12742ec846f14b2) (w 0x4840aa802300b2 0x288a1bfc44d1046 0x113440c8417076a 0x1dda1cec059073e)) (q (w 0x24a40ab807b06a2 0xe7c1bf8827073a 0x113402c85b11046 0xdfe2dc812102aa) (w 0x5bc41383b501bd 0x1f6c409813700b2 0x206409081550f36 0xdfc02f439d889a)))) (q (q (q (w 0x82a02fc4bb0802 0x82e02c84bb07ea 0x263417880430639 0xc76090800903ba) (w 0x1df406fc47701bd 0x82c3c8876f0ee6 0x34f2105c4bb00b2 0x4dc25d820b022a)) (q (w 0x1ec0ab81550562 0x4840b785b502a6 0x45602c849d00be 0x1b0c1cf84bb1431) (w 0x16d4061835b0d9e 0x3cc07c880117aa 0xac402c811501ae 0x45624e805f063a))) (q (q (w 0x30c25d80df0d85 0x32545ea81690d62 0x127407980f91002 0x34cc178420b80b2) (w 0x1a0c2da8c4886ff 0x20bc0ab867b0976 0x8c18980590fbe 0x5bc4674157826e)) (q (w 0x16410584bb01be 0x17c3fd8871113a 0xc7408a81550f5a 0x4dc09081570562) (w 0x311c5c6411580be 0x16bc049415783e6 0x8c17a84c71596 0x1f740d941f380b2))))) (q (q (q (q (w 0x1b543908727144e 0x11ec1ef86bb0da6 0x54c110807b08f2 0x55c25f84c309e2) (w 0x1641cf835b082e 0xa840d08b748367 0x1b0c20b81f28417 0x2f542da80c30d9e)) (q (w 0x3cc158849d1002 0xa5c2f241f381f2 0x774096826b05e2 0xc7607c80150122) (w 0x190c18e81f307cd 0x1be425041f3822a 0x182420b839f0e8e 0x1af449f86c30d9e))) (q (q (w 0x341218ec24904ae 0xbc46b682eb031e 0x1640b785b5063a 0xc7410543e78562) (w 0xf9c5ba8a570b6a 0xac408a805f00b2 0xc7626381f30c86 0x235c35984170ec9)) (q (w 0xa8c3fe831f113e 0x8742d7829f0126 0x46410582e50436 0xac402c83d7093a) (w 0x295c01182f5098e 0xc7404a85b50342 0x2540a9864303e6 0x39a18ec1f3063a)))) (q (q (w 0x5cc33b80e31c36 0x1f542da87d1073e 0x1f144c7849d02de 0x190c15887c906b6) (w 0x2b2073c0590f9e 0x17742f1804b0c02 0x1d0c1ef8c9308ba 0x1bd436b8a0b12b6)) (q (w 0xe7c27884a70dee 0x16d43ea87d1082e 0x98c00e81a114ae 0x1f241ad80e70232) (w 0xc743e787b90f86 0x16415881f3131e 0x45402f80230626 0x15b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,5132066197918740406717715165331656),(2,792729753094529159),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,11677581358),(13,136351724200070),(17,1572928),(18,1089990971020664967),(21,8412544060559849742471),(25,126456119214201),(28,25577393810344079191474197003519500690074068238353),(30,116010826260627),(31,1581239),(32,12765664862997775466522),(33,136901480046743),(34,4056972195766900522854823616430215),(35,1103514964244193426),(36,562165579976300144974562315531499812175906),(38,1135039060446134318),(39,7416487435122425118868),(40,133605831139475),(41,124824321182498850242396171),(42,1761465),(44,78),(47,127006478934107),(52,16616688715103144019930474951534026758),(54,85837127803408787347546131),(56,9298212975317508284491),(57,9187568539678109270162),(59,118209849516179),(60,101717040808090),(65,1139544862318100657),(67,163424407602926079720237907974),(69,869298643609649198),(71,9150620954450769600583),(73,131953677688944),(75,76473745663680669208248497),(77,9335174029561348759733),(78,968369587195297926),(79,508963938403745840),(80,386607293668238145668766643469147292467217),(84,968375087236604039),(85,827020117424760862824603811854),(86,864791745514152027),(87,1094496220117393614),(88,1089988771796639886),(90,117570655692437422308712458),(92,264948790447315183715521740814),(94,41874576557865098696580131602163679366),(95,1058466322848080019),(97,1094498968896454839),(99,8929070910122409279634),(104,1974499),(105,1089974476333301930),(106,1094495120404332698),(111,2332704912893443094246811251212313),(113,1515673),(114,69521389070625237620080840),(118,1121496923670519943),(119,118210990121095),(120,69521352181640139468365958),(123,139099832139930),(127,1121528812863496361),(128,614084150112145694543290228761),(129,1121529364297031849),(135,136901547188390),(136,1000293334364073784938147889181),(137,1139544312159592621),(138,864787346259681371),(139,8080619773467974385802),(143,19948530528354027813552134),(145,16376553667),(146,136349844815992),(153,1053962723153789075),(154,120408470053003),(157,131953610571888),(159,25942769225118331704216396750799578304220217090054),(161,7084337940011500634262),(162,9150688562879261024410),(164,121508719665298),(165,8965928365623847772328),(171,46547038665948186133741638),(176,1540347076876484630),(177,563013731203350588),(178,116009685147786),(180,80273610948643),(183,133602944958614),(185,7158165463547801419914),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,14905419600110310195234),(191,873791246241448070),(192,1139536062332600459),(193,873797843311214726),(200,1026919682631073959),(202,10846928735012546469894),(203,10847144912192706764806),(206,136901479964807),(209,199027308986435),(210,5132066197314093011453614564507799),(212,4169292949821113638926),(213,1035923583082487942),(214,73148646149317538956542123),(216,14362787926),(217,209638863583805019674116299397493630189593),(218,626472622282310626644432699544),(223,299615645461855750389538013198),(230,8965941872572694085766),(233,1139516271525822608),(234,1342130966160048171),(241,1053937981860438154),(242,1094478075826200710),(243,477888381105830866381948821520),(244,30225396227355194209665034),(245,131954281660528),(246,1089989319605936283),(251,136904567341239),(253,120410953105583),(255,9150431830757633736824),(257,1630361895557537869),(258,1116998272919207993),(259,1139543758846927018),(261,7084373980904556814486),(262,846820506821127387566534443087),(268,100615649869959),(271,1080959577744744497),(272,371416772350995155627658633295),(274,100617059254407),(277,7084346957657390940312),(281,12322933991431280402446),(284,120408805597319),(285,8892357563211104788625),(288,133605830647955),(289,8633895931661332865078),(290,76473745659151227567866031),(291,8412548558112096051354),(293,5132048865246848502785161978831019),(294,6715263404610951700495),(296,136901479964838),(297,103364428980366),(298,74054787035133012264452250),(301,1121523315976364201),(303,1089971177462849682),(305,10402971676),(307,4169428079804328591439),(308,16309428405),(309,7158183477946310934662),(310,1139547611231781052),(313,15052993573043099418649),(314,9335174029561348718773),(315,1504250109666402311),(316,13577366650333239574576),(317,12765664863547799822362),(318,8966153548904489402518),(320,14429905074),(322,1035946124077547667),(324,139101174431920),(325,103367400792108542871592982),(326,1657386792527667271),(332,972895730300936330),(339,13577312604387052888081),(340,14765744338),(344,14429905071),(345,481935189854076945),(346,508966137426731025),(347,481935189854003214),(348,1540278906014588953),(349,1032515441575152628214060523546),(350,73148719715562470901407819),(351,510089935692546072168654520454),(353,207),(354,869296444452053116),(356,8855486620552029077654),(357,579393721486876025016562384936),(358,8928872712701510950961),(360,100067236249616),(361,1121522214183026840),(362,199018785882147),(363,1116998273120780440),(365,1116998822876594349),(371,1058466323049865370),(375,193522435842136),(382,48383209381902),(383,106114281873562),(385,8412701686546673500317),(390,886401642377635721902182555727),(391,15772041355),(396,1035928531287326867),(400,1053963273782313099),(408,16979935389),(409,14497276099),(410,1090000317138518155),(413,1053962723153600659),(414,2028466291749516073564784185065478),(415,14499591248083033849922),(420,9187573049875075080398),(421,1035949424760234190),(424,50582501072910),(430,136904768463029),(431,12322888955985366491143),(432,579420622632305915048553037976),(433,289697918461280687942646448134),(434,8966104026902922125513),(435,601708682971479263127449272524),(437,1040450275608510671),(438,1089991520709369995),(440,1035945575865450695),(441,508955141706661902),(442,42041886288400676874919364780524667050),(443,940909389677735066764604571694),(445,35063092001902990348443728),(447,6567829111994947125382),(448,1094495120404390089),(449,8929210523360192192646),(450,1094502817254269082),(452,8966135551550423122054),(453,8966113033551817031834),(454,463919145969909782),(456,8634112154473641828406),(460,36574175471422336863240214),(461,508963388647989270),(462,529896372005776303491799285851),(466,5111749120250447233191281260052636),(467,9334903783343110029358),(468,8670987648569556943002),(470,2121223768449639685988677426903899773878101073207593353222),(471,1121529913448865973),(472,1139543209292505262),(474,963875885051740249),(475,3948044634571011342365),(476,1053955576194228362),(477,284758551601751306392154980378),(478,1053962173398212746),(480,133603616268442),(481,1504253408134668358),(482,563009332955283485),(483,133603616268458),(484,126941195970631135958482956),(486,1089987120515678387),(487,8966135554849025523890),(489,16980000925),(496,121510397894811),(497,4612231017208245100569),(498,869295895166189723),(500,119858982666330),(501,9335083945472898482290),(502,1139516820677820584),(503,1711502556964544572),(504,74962366951660758412640410),(508,129204563075226),(509,131951798304880),(510,1508741613324009520),(511,931005871429744064899861381174),(513,8338910211600882712690),(514,131955422773392),(515,76473745672675772358877330),(517,2028466291749516060052333485178886),(518,8080642294215360282803),(519,9003105606939157643476),(522,8486326530506415587471),(524,14698561738),(527,4243161012353412309014),(530,13577366650333239771215),(534,97868280184971),(536,72542670466868099532832912),(537,1089988771796639890),(539,1089990970954113170),(542,616563056268892241041244569784),(545,117270416639030957860732957),(547,15436898511),(550,1572911),(555,15772123275),(567,133602676686913),(568,76473561097148644541825180),(570,9298145413631751454874),(580,8412692696941886718105),(584,9187505488733100589209),(587,136354006220952),(588,139104932995265),(596,1139547611231772898),(614,101716973723823),(616,614076294750996169974489481358),(622,138553297944732),(626,34760011924705551545983001),(630,1089991520709853323),(633,194620672491619),(634,12148097178),(637,1117027414004367540),(638,16242229475),(639,16242262243),(640,1053939631262097546),(641,125903880405126),(643,2535581007851665260734022372622370),(644,13724918087124272185396),(645,124806650757288),(650,9335151511563211866284),(655,968374536943911051),(668,76473561182700541968744619),(673,13282196222757367775272),(681,9150666052579047956630),(691,8486321986767700803623),(692,12322888959833724805134),(710,599232500292500697545736077446),(712,13208413754460270772294),(713,414379550068850710),(717,73148720008353628869181578),(720,1135039063399415980),(721,1080994218401956012),(723,1116998823144915064),(738,133603280502931),(743,126456723587174),(757,128654538260535),(766,1697905443869343766),(769,409875950105501722),(772,111829881547431942942285874),(773,864791196094267560),(775,873798944500670602),(782,9298262528113656627335),(784,1135043461982617780),(786,873798945037435014),(787,846820508149126327687409426454),(788,105565331357724),(813,14351864145614343323654),(815,14499438098204019736582),(817,14315123789751604543522),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,119859653820506),(822,3481969),(823,555387347823282905212107462991795080863752),(824,3547439),(826,14499591230488700059682),(827,138553096110173),(828,138551351492732),(829,105565331259408),(830,3547409),(831,14647165183078376472610),(832,3547417),(833,264946977058585757371297136657),(834,3547421),(836,219906620964910),(837,128452353245149422426865676),(838,133605831155925),(839,126034796753829742013726740),(841,3186983),(843,487301465229079083184048208329127470645254),(847,3350827),(848,26599578134329822517215302),(849,129205234163866),(850,309519165923766788373600247825),(851,114852565058373786924490781),(853,3547447),(854,3187043),(858,3547457),(859,788223404620783751),(860,2028448957264014187361744988487686),(862,1035908187906162790),(863,15052993570294320398402),(865,1089951383434608754),(866,508966137426739217),(868,8966153548904489402536),(870,1116972981198831736),(871,1053922586415644778),(872,118209178165313),(875,3481935),(878,15705358563),(880,1859759),(881,136355885244595),(884,84628054252211733247762454),(886,3514711),(888,4169378540207890579470),(889,3416411),(894,136355885326525),(900,3394597270315533418566),(905,12953469085),(908,3481959),(913,34760011924706101771681818),(914,3383659),(919,414375151485403150),(924,508966138500808783),(925,126455515504777),(927,3383667),(928,131955220938833),(929,3449203),(930,856730678146176996341057290266),(939,129207314825355),(941,940906974040123966614305194044),(945,508963938672181296),(949,968380584526274698),(963,414374601393823761),(965,309520072839559989372977274906),(971,9187577558973267247304),(972,684627416971264024),(989,133605831188693),(998,1080983771161509969),(1008,819735405792378934),(1015,927821796849270862),(1018,981864992377716826),(1019,121510666248348),(1024,124806851911818),(1027,1053937981860438159),(1028,810743601982406702),(1030,1135006073687965820),(1076,58657297095320941465881648524662882392),(1079,139104932954293),(1118,1053941280395296874),(1140,1094495120471548102),(1142,76473745663680668939780273),(1143,100954161428869262558674958),(1144,3383655),(1145,1139547607875846313),(1146,12765628834750780792858),(1147,12987624852554333225052),(1149,3449209),(1150,133603012305043),(1155,544999332760977464),(1157,544999332492476472),(1158,13872496542763753201752),(1160,299615645461891774238419107865),(1161,599233709255209296722970951818),(1164,873794546454118534),(1165,1094495670428688586),(1166,3023183),(1167,409871551522119706),(1171,1094481374092542086),(1172,118209782169742),(1174,118211527385238),(1176,118209245323399),(1178,139104596893867),(1183,963850593868234838),(1184,37783101309053563637825553),(1185,9297816617319285096494),(1186,105565331275919),(1187,7158138437550581366918),(1188,3383643),(1189,409875949568630810),(1191,1134987379708313724),(1194,127005270818862),(1196,16980418780),(1197,3449175),(1198,3383639),(1199,2028466290842674116885172300431366),(1200,9335079443522806939842),(1201,1117010367546597430),(1202,2892119),(1204,3394597274163891191830),(1205,3416445),(1208,139104060408001),(1209,14315123807345938333762),(1210,1139547611231617208),(1211,16980418748),(1214,139101174382746),(1216,14698070158),(1219,139104060145757),(1220,10402971738),(1223,11745280139),(1224,14430003350),(1225,12886393006),(1227,864790096179986600),(1229,1103514961828012178),(1230,1139547611231699122),(1231,3383631),(1232,396360752975921166),(1233,2842967),(1235,2941271),(1238,9297942725251046023214),(1241,783706608773414958),(1243,15369650290),(1245,16711983288),(1246,12349530259),(1248,1117010367009726510),(1252,103366375194771),(1254,100065961099318),(1255,136905506963637),(1256,12416622746),(1259,3122240455364105195389349438561857214248787978),(1262,1693419988129865753),(1268,284758551601733291994249576486),(1274,10335928343),(1277,13577348635934461386769),(1278,13872496541113814548536),(1282,1117027414004408500),(1283,4665484109443757495728421985124487),(1285,3481963),(1288,14698299562),(1289,1026921332368310440),(1290,14698438810),(1291,1053945678844510380),(1295,139104597278913),(1297,414381199403401290),(1298,105564794454040),(1300,118211594215559),(1304,120410617782426),(1306,120410953081003),(1309,968389382498336903),(1311,9298280542513307254996),(1313,113643639274792352479641625),(1316,9150404799260976144438),(1320,8486326530506415587462),(1322,74959009283906837427200087),(1323,133602945056918),(1324,133602945089690),(1325,106114483306650),(1327,1094495120471548054),(1329,1094498968963555482),(1332,133605831098551),(1333,84629271881429188815798289),(1334,57491443542417847953778846112267059206),(1337,14698381490),(1338,13356005721448725102666),(1339,106394770402113085169139856),(1340,396364601333694486),(1341,16443154602),(1342,136353804386393),(1345,414381199403401242),(1347,134156727894199),(1349,1589814654229102662),(1350,396360752975921222),(1353,1094503914349478027),(1358,134156727763127),(1362,869298644146520118),(1363,12617859219),(1364,1053959970750283865),(1366,9298276039463033012434),(1369,118761685926023),(1372,1089954680358510679),(1374,193521630543951),(1375,193521630543889),(1377,508966138500841551),(1380,284757342270103324890753482774),(1382,34760233285634986286137366),(1383,1950094376806318128),(1384,824254399454986286),(1386,1540278906819895321),(1389,284758853980834210783664201807),(1390,14765744330),(1391,1914160141344309296),(1392,968389380350853254),(1394,1914087023150121030),(1405,104580053358429769665429575),(1407,1121514518809747640),(1412,193521630511183),(1415,139101174317210),(1416,788221754078249094),(1417,193522435817501),(1419,1089975025887764626),(1420,1089971176791556242),(1421,139104530219189),(1423,129205234016395),(1424,12618036865563303231567),(1425,103369872980071943854538774),(1426,8633923001094430376107),(1430,133603012305062),(1431,9335174029561080512725),(1433,9187505488733838868674),(1437,139104932823221),(1438,1089974476131958954),(1439,76473598085222830704083124),(1440,1090000867967975594),(1442,100616455241875),(1443,1135041812513849533),(1446,9298023808193931870364),(1447,6715398552734161813527),(1449,75263601827462591728549968),(1450,6937183316949163745137512682283054),(1452,14698381482),(1454,133603280740506),(1457,1139544861915488429),(1461,139101174382762),(1462,1026942225639629000),(1464,1121529913046393045),(1465,824252201505603735),(1466,7084337946058881679494),(1469,1089990971155439762),(1471,84628054112583101765001223),(1472,626472622208523650349258932396),(1473,508963938672173104),(1474,508963938403483665),(1476,12618090910408166268998),(1479,1139547609419415733),(1481,69521167673662056447795350),(1484,9150553451042148909206),(1485,106115220611121),(1487,873796744135131270),(1488,9187311815255613735056),(1491,1094498968963571890),(1492,1094498968963571893),(1494,1089971177127100555),(1496,981902926401323098),(1498,8929093426470473384082),(1500,9335151499467107565724),(1501,626471413319534464678237536411),(1503,1058470170803388525),(1504,132504104665261),(1506,9187577545776375971992),(1509,1135039063399170237),(1512,120410684416142),(1513,1139547611231699154),(1514,100615448510550),(1517,963870386017198219),(1522,13577312602188029493265),(1525,126456052432998),(1529,7121262966551994310710),(1530,1089970077414260850),(1531,8412584591307564245127),(1532,564559297937638673671957897362),(1535,968374537145409671),(1537,116009886498963),(1540,1080994218401956011),(1542,833262149740863630),(1543,9335169527061367193780),(1546,614090803521155593102628077624),(1548,10268860558),(1550,9335106460720444039306),(1553,3948017612972643180561),(1556,75264598406562216347639958),(1557,9298276039463032750258),(1559,4243161012903637917722),(1561,12322906976431257542726),(1562,12322906976431257542670),(1563,968374534997680271),(1565,8634062630277010899082),(1568,103365838323855),(1570,118209245298823),(1572,128655746842730),(1573,100067303096374),(1575,74960522106096258035064984),(1576,37783396492987539472703513),(1577,309521584107388850967010287633),(1579,968374534997622918),(1582,1080981568514555993),(1587,9298194954321929101383),(1589,101167351849095),(1590,4612194984015327518780),(1591,133602945056915),(1594,960675626661731354803788120098),(1596,8080583716077814079510),(1600,1002755310541218761608228102150),(1601,82209907568657337390530567),(1602,1099011915244781735),(1603,7158165463547801387146),(1606,101167352037531),(1607,13087727702),(1609,13355924648408021327914),(1610,100615448510488),(1614,1139543212648267969),(1624,106115221545133),(1625,1135041812513841332),(1626,8929151952371149840465),(1628,9150404784419448447030),(1629,1121502422705234089),(1632,1099011914909573335),(1633,1094495120471548039),(1637,133603012305031),(1639,963152110539021030930667094022),(1644,5132063722038993922395282962063532),(1648,626472622208523650349258932401),(1650,1040432681274720431),(1651,8523422683936205406358),(1657,1121521114201645228),(1659,139100369076378),(1660,1094495120404078731),(1662,12215238809),(1665,1026919682631098536),(1673,827014676003959742973000204302),(1674,139104597409985),(1676,810742502202146832),(1678,8966144560948835467414),(1682,138555110088899),(1685,1666447868389384290),(1687,64684283605393649320378454),(1688,7896030713548224118870),(1690,136352328261805),(1696,1139547611231649980),(1697,4464621029225755246617),(1700,1139547611231772903),(1702,1089998668676251814),(1711,136352328237176),(1713,133053793288306),(1717,106115221528730),(1718,9298023803246062305434),(1724,616563056305785725889457619113),(1732,75264192524147749270519960),(1734,76473745663672971553325268),(1737,139103590629532),(1739,864786795765776518),(1740,1139543762806513837),(1748,1103507265045233832),(1749,1504245711217238030),(1750,13208332681419566997542),(1754,1080962878159519856),(1756,1139540461855793340),(1770,1080963428250927248),(1775,1139543209829400749),(1779,1135043456009175133),(1783,1135024764043100249),(1785,1035911484024758359),(1797,8855504605810728960144),(1805,963856092365529116),(1806,981868287691006039),(1809,8523269561548874596490),(1810,7600842265527267221642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872382 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c17a8c6d00b1 0x131c2da883f1896 0x8c18980ad0c52 0x181c0be40ad822a) (w 0x39e29a85370d7e 0x256c09e810508b9 0x128c37d86f50d0a 0x2062082c4170e46)) (q (w 0xf5c20484171726 0x1ec1ee411580b2 0x46c4af815306b2 0x45425184a10232) (w 0x25ac1af86490bfe 0x1bfc380899f1292 0x56c3bb83f509d2 0x38c074827d104e))) (q (q (w 0x17c410899300b2 0x8c4d687db103a 0x11343de84c70c86 0x115c411413d815a) (w 0x61440c831113d2 0x64c0d589b30b1a 0xc646358249049e 0x54c08a829d053e)) (q (w 0x264c02c83d7093a 0x4562ec844d1042 0x25ac0f08bbf0c95 0xe541cf86e71046) (w 0xd6c20b815708ba 0x35c3688ad11032 0x26b4410899300b2 0x1ef426386430046)))) (q (q (q (w 0x176427e80ad089a 0xe9422b41f380be 0xff411942f580b6 0x1ddc2d48825043e) (w 0x208c17a89b30112 0x105c0ab81b3072a 0xa8c02a881906b6 0x54c08a807b082a)) (q (w 0x176427e81f30632 0x17c410899300b2 0x190c4d68813103a 0x8c09e879b098e) (w 0x456056844d0f7a 0x5bc36e81e10c1d 0x264c413840314b2 0x4540abc44d102a))) (q (q (w 0x456056805f093a 0x64c40c87151b59 0x295c27782810576 0x1274413840308de) (w 0x1ef402f882100b2 0x2b4408c8023135a 0x264c3218115025a 0x4120d9c44d015a)) (q (w 0x2a2082c05906b6 0x6cc082881900aa 0x464094812d1366 0x131c09e879b022a) (w 0x8c32187bd135a 0x17c22688211326 0x9449440a9815a 0x206407e82850b1a))))) (q (q (q (q (w 0x11344c9805907ae 0xdda012c1570bb2 0x2c7c18782f30086 0x1b9c1cf896b1046) (w 0x35c568845d1592 0x1134410835b1326 0x55c012841700b2 0x17c05680a90242)) (q (w 0x12ec1ce84bb093a 0x2a4090802508aa 0x127402f80ad1326 0x210c27c840e80bf) (w 0x33434785f70bfe 0x180c08d895f0872 0x9dc1ab883d0816 0x1c0422a835b08ee))) (q (q (w 0x33f43ce87df1072 0x1e1c1d083970f7e 0xc5c0408d1307ba 0x19dc27486ff133e) (w 0xfd41eb849d02b2 0x190c02c815f05a2 0x2cca054c05f007e 0x21142bc806707aa)) (q (w 0x88c4fd82b50146 0x20f4420840508da 0xf5c2d885a908d2 0x20c402c808107ea) (w 0xfc0d883171076 0x28c0338064815b 0x210404e822303c2 0x5340a880f501f6)))) (q (q (q (w 0x2a40d880ad0b52 0xe5468983dd06aa 0xf5c18b87870102 0x267c385867d09ba) (w 0x13a4382866d0dfe 0x1640af82d107ea 0x190c24e81590cee 0x1a2a032c05f007e)) (q (w 0x29ac4eb80690b02 0x19e156862b0c0a 0x10ec15581110c91 0x2ccc1df86bf13ae) (w 0x35c23680671052 0x1994333815308ca 0x1ec1aa83590812 0x128408c811d0236))) (q (q (w 0xe7c47a8c351866 0xd7c02685a91046 0x267c38586810e0a 0x1c044b586ff1292) (w 0x204c40e881f102a 0x33f43cd87bd0fb6 0x1c0c47d8065101e 0x57c16883f509d2)) (q (w 0x12740ac867700b2 0x19e321805f007e 0xde421285ab0275 0x47403f83ad0092) (w 0xe7c47a8c351866 0x1bfc4a4899f1046 0x1f6c40987050cda 0xb441fa84e90f7a)))))) (q (q (q (q (q (w 0x56433b805902be 0x19c4108643093a 0x19402f803f0362 0x6c403388210b62) (w 0x12602f803f00ca 0x1bc345858112a9 0xcf448f811d0816 0x2b541ad83571042)) (q (w 0x1ef402482770572 0x203c40e87db0f36 0x1c144cf895d00ca 0xb441fa84e90dfe) (w 0x33f40ac815f0cee 0xfc02c8643093a 0x3842c9404980be 0x16d4024406588ee))) (q (q (w 0x1be48e8be480cf 0xaac01b85410cdd 0x1a6c34f867f04e6 0x33435c409d8a0a) (w 0x42c086807d01b2 0x401b8541014a 0x36464040a38a0a 0x16416580390352)) (q (w 0x16240be85870002 0x47403e80528073 0x36433280690742 0x5f401c80cd0212) (w 0x1bfc28280010146 0x98404e81d50cfa 0x1ebc118822d117a 0x21d43e8878d02ba)))) (q (q (q (w 0x161c033883f0ffe 0x16245c1870b0d02 0x9e402482010b96 0x19dc27487050cda) (w 0x1d0410e849d02b2 0x1641eb815f0b7e 0xe602f8643007e 0x13cc20885350595)) (q (w 0x18e42fb85df0bc2 0x236435683af11ae 0xa1c15582ad0cc6 0x2e0c2988505064a) (w 0x172c2c486ff0e7e 0x5743d787ff107e 0x19b413c88bd04c2 0x56433b84e90e0a))) (q (q (w 0x16fc3a0821d093a 0xfc02c83d702be 0x8c4033822d0c86 0x2362029c04900be) (w 0x11b424280698c7e 0x9e43d780530072 0x13a429887050cda 0x19c10e83251706)) (q (w 0x12740ac867702ba 0xf5c0af85bf0e82 0xe602f864300b2 0x2aa4242805500d1) (w 0xbdc0f4405388da 0x12c059811f036e 0x158c2e5864b0042 0x23d425082d50346))))) (q (q (q (q (w 0x19b44b58c33186a 0x1c044cf89490e4a 0x12410086ff0e0a 0x12740ac867700ce) (w 0xf5c0af85bf0e82 0xe7c282805f0c86 0x2af4034c57b00b2 0x56433b8059013b)) (q (w 0x2a602f849d0c86 0x164298809d00a5 0x56433b815d00ce 0x14e24e805f0c86) (w 0x56433b857b1585 0x17c3218059093a 0xbdc1f7863a813b 0x1c0446c82cb12d6))) (q (q (w 0x120c561822700aa 0x2afc5c1848508fe 0x2743e8878d1552 0x5740af806700b2) (w 0x17c32181590cee 0x14e029846d093a 0x1ebc27480690139 0x56433b815d00ce)) (q (w 0x57c2df8741093a 0x17c321805907ae 0x196c06e8b7e80d3 0x2cc08e80b4815b) (w 0x247c54686f11446 0x1fc66740b380b2 0xde429e88ef0a12 0x14142df843b0d7e)))) (q (q (q (w 0x4e405640b58e9e 0xe8405a86030236 0x198c33480b3072e 0x191417c82f7036e) (w 0x16fc3a083c50d8a 0x1a4029805907ae 0x21d43ff883f0a0a 0x1bfc4cf870b0d02)) (q (w 0x1f4455f870112d6 0x19c054815f0f1a 0x190c01f81590cee 0x320a056c49d00be) (w 0xdf42a14035806a 0x58c08680e70c0a 0x198c22182a50196 0x196c33286670e3e))) (q (q (w 0x141a059c5050cbe 0xbdc083841306fa 0x1b406480d90946 0x20fc03480530236) (w 0x1a1434088750ffe 0x2afc37f89490e16 0x2a40af878d0fa2 0xfc0ac867700ce)) (q (w 0x2b424e805f0c86 0xe8408e891e816b 0x2d405940dd80b2 0x21d43ff883f00a6) (w 0xd42c385890d02 0x1c2c33e80ad0b86 0x1e3424e8677157e 0x2a43e880dd00d2))))))) (q (q (q (q (q (q (w 0x16fc3a0806702b2 0x190c02c83d702be 0x28a059c05f007e 0x161c2e180b30556) (w 0x1c2c33e8681015a 0x21d43e8878d157e 0x19c054883f0ffe 0x1d0424e81590cee)) (q (w 0x1641eb815f0b7e 0x14c02f8643007e 0x32c05040a380d2 0x36432d86630886) (w 0x232a000c00113ae 0x1b432d835f0b72 0xa94331832705e6 0x1a144cf80010546))) (q (q (w 0x16242c382270d02 0x3745c1870b0dfe 0x1f443c68abf0e72 0x20fc3ff88751176) (w 0x1a402980a3013a 0xf5c2df87410072 0x57c033804900b2 0x190c01f81590cee)) (q (w 0x2352000c49d00be 0x16bc02440398b5e 0x27d415286e880a7 0x110c1e285830cc6) (w 0x46c32d8053117e 0x23d403d80210232 0x37401c8c33186a 0x19dc033804900b2)))) (q (q (q (w 0x424e864302b2 0x25244cf870b0d02 0x1a602f82ef0dfe 0x19c02c81e70f19) (w 0x2102036c05f02be 0xfd4000806900a6 0x17c01f805900da 0xe7c57d8c3280a7)) (q (w 0x11dc0d8803900d3 0x25244cf805908da 0x27601f84e90dfe 0x16403683f500a6) (w 0x12740ac86770002 0x190c02f804900ce 0x5c464987fe80a7 0x30cc43a40a182da))) (q (q (w 0x28402980a38656 0x13a437f899f0e4a 0x19c02c806d07ea 0x17c32181590cee) (w 0x1a0c3e84053893a 0x2863dc87c30ee2 0x1a244fa82ab0215 0x8408c811b000e)) (q (w 0x30cc61a88f500f6 0xc6c01c817b00b2 0x28406e80370402 0x267c385868102be) (w 0xfd427486ff1292 0x12740ac867700b2 0x27437f899f0146 0x1b402983f509d2))))) (q (q (q (q (w 0x19c02480590142 0x190c0ac867702be 0x1e000849d00be 0x12400385af0f61) (w 0x1e000805f02ba 0x1ad418f82f304d5 0x228c15185690db6 0x16e415889bd119e)) (q (w 0x32d409483131086 0x24404688930d86 0x21f403d8099012a 0x21f4135402190ba) (w 0x217418988430432 0x2c445a286c28073 0x11ec1cc4049931e 0xb340104053855e))) (q (q (w 0x210c3078153011a 0x21746b18313026a 0x445982f110fa 0x2ae44a0402191ca) (w 0x28d426488d71146 0x57c026879107f2 0x210c3ea831702ba 0x22cc010803f0e26)) (q (w 0xbc42df88e50002 0xa82010c2eb05e6 0x210c0ee81990c1e 0x21742268313104e) (w 0x8467b83011a06 0x230c17582f103e2 0x25401c402190fa 0xc4c413884304d6)))) (q (q (q (w 0xe643e885d089a 0x210c1258317104d 0x230c16f8039007e 0x1b0a01cc0210b7e) (w 0x1eca02fc0950122 0x3a4033c8e300a6 0x3034024810f01ae 0x16e4467805f0432)) (q (w 0xac412b81991146 0x2fd418988271086 0x9c4184885d089a 0x8401c82ed161e) (w 0x10c03388ce8073 0x1242dc80d701d2 0x95c11c88a300be 0xc4c41388430562))) (q (q (w 0x22cc010885d089a 0x12601c88e50002 0x31458c8a351225 0x209c2da8bad1876) (w 0x12401f8843062e 0xe447280011166 0x602c83d70042 0xaf410e8adf0e09)) (q (w 0x12f448f8327157e 0x1d043ea87911166 0x34c0ac815f0262 0x16fc02c83d7007e) (w 0x417082e50232 0x674115800c8043 0x16d410d8ce101da 0x93c00381a111ca)))))) (q (q (q (q (q (w 0x210c45986c300be 0x4c4090812d104e 0x8442e844d0626 0x230c06082e505c2) (w 0x82a010c0010b7e 0x209c42186c301f2 0x1134189812d0252 0xe6010800110ba)) (q (w 0x235c47281df16d5 0x1e4445982b3000e 0x57c41381310faa 0xfc421831702b2) (w 0x408c80210072 0x862d788268003 0x237401f8843062e 0x113401040398002))) (q (q (w 0x600088dd0072 0x12c41ca84b70e5d 0x6641284021896a 0xba453d8a131702) (w 0xfc01140398a2a 0x17e03782328093 0x19e3db80070f51 0x16ec3708cc1015d)) (q (w 0x1be5d3800080db 0x4c44a4827b0f51 0x1dbc0008abf0dfe 0x336428a40998232) (w 0x28e0a78c40813b 0xc42d1834706e1 0x9041e7817f12e2 0x2c6c1f6830105ca)))) (q (q (q (w 0x23c53c40a982a6 0x305405480d71216 0x7740af8a7d0e82 0x6f40e480a30436) (w 0x14541f685f70c1a 0xa8c32181b1058a 0x16ec18085b5064e 0x16e43708b1b0b5e)) (q (w 0xf845e9408f807e 0x17a450f40a39a82 0x28c16d40a987c2 0x1b8404781d714b6) (w 0x23e1808327007e 0x2432051c03f05b5 0x21ec2fb835b0bfa 0x384091887310c6))) (q (q (w 0x29542dc85bb0b5e 0x21fc05182c50f46 0x5400c883117a6 0x23c19c800f066e) (w 0x190c01f81b1064e 0x185429c408f8602 0x8c411683ed078e 0x23e180808f046a)) (q (w 0x8d418085b50a29 0x2b61078a7a8147 0x28e11883ed0146 0x34c0ef85af0139) (w 0xfc0518327048a 0x81a04ec08f0602 0xfc047809d03ae 0x27616182be811f))))) (q (q (q (q (w 0x31c005801902be 0x7bc19381d912fa 0x23c01f82070602 0x20dc611880e8147) (w 0x2be41f87791066 0x4ec1f484e50131 0x1d040d880af0002 0x3664047815f0262)) (q (w 0x303c16784b703b6 0xc0405181ef064e 0x81c0fa89710316 0x313a04cc2c3007e) (w 0xfc49a81ef0c1a 0x382c62740a38602 0xc0401f89711a82 0xacc2f540b3830a))) (q (q (w 0xfa41eb80a1015e 0xf2c2bb805905a2 0x184c2f38b5909b6 0x2cc32a84b70282) (w 0xa246ef823703f2 0x296c08c808f007e 0x2640ae80a305d2 0x14b402240a18602)) (q (w 0x5343fb81790a56 0x57c5ac812d029e 0x296c0a08aa7030a 0x18345e98b630dba) (w 0x2a405082d91a82 0x5740518a5b05d2 0xfc0c581850132 0x15b41ba40458602)))) (q (q (q (w 0x9b428a8d490952 0x11418089770c1a 0x2dc06740998932 0xb1c14140a188a2) (w 0x71c22486408147 0xfb45dc88f30386 0xbac53980a10146 0x11c2050c30102b2)) (q (w 0x71c2b786410832 0x2cf41e688f30386 0x34540ac803f07da 0x28e24c83010a2a) (w 0x9bc144815f1c15 0x345405080a3030e 0xb9c15f40a18932 0x28c3fb8d888147))) (q (q (w 0x2c00c801103c6 0x113c4cd83cd05ca 0x16cc50381748147 0x136c3fb85b10686) (w 0xc3c094814f029a 0x28c1758a1714e6 0x71c0dd81c502be 0xfb459e88f30386)) (q (w 0x5640508619089e 0x1140478301007e 0x15ac50b40a18132 0x2cf44b8808f008a) (w 0x26401f80a11676 0x4404e40a38602 0x266c172800b0032 0x2cf4479823d0146)))))))) (q (q (q (q (q (q (q (w 0x28450f8b3b07da 0x23c180803f0132 0x15ac53d4019808a 0xfc50f8971167e) (w 0x2045a7838c8133 0xd6c16882fd07ea 0xfc02c8beb02be 0x64050ca7d013b)) (q (w 0x28e01f808f0362 0x2a601f88330b6e 0x344c3718419106d 0x16c42d58a170a2a) (w 0x13ac37f899f07ae 0x1bfc4cf8dab072a 0x11418083f509d6 0x640d88a490146))) (q (q (w 0x23c01f880f0102 0x57c01f87790152 0x2ce2d580a28153 0x4c45ac85b106c1) (w 0xfc1b08b0e816b 0x208a05bc045011e 0xc5c1f487bd0566 0x16c405b811905a2)) (q (w 0x23c18080b502b2 0x2a4051803f008a 0x36a2022c15d02be 0x44280408f8a22) (w 0x28e2fa80008023 0x303a054cd99142d 0x2c945b540b58bb2 0x25e04b8000816f)))) (q (q (q (w 0x2060cb33171d 0x17bc00040c79856 0x20cc5f9824c819f 0x10340a240d3807e) (w 0xfc445a40d99982 0x5744738bdb000e 0x263c18980230602 0x1b8452c884505da)) (q (w 0x2fdc00285a681bb 0x3744938d5f118a 0x296417884f505da 0x89458b400590fe) (w 0x376176800b000a 0x45c45a40e783fe 0x8c18088e7000e 0x31442280e70626))) (q (q (w 0x37416186cd04ae 0x37400d8bac81cf 0x6e178800501ce 0x49206ec08d02a5) (w 0x379c03240e7812a 0x102421488a5008a 0x1ed415b88b51876 0x21140ac815d0fae)) (q (w 0xf5c46c807b007e 0x84c5a2410580b2 0xc4c42280f30036 0x1b343c9810510be) (w 0x254048808d01ce 0x314508408d8b6a 0xdb448940c59876 0x2cf4008825e81cf))))) (q (q (q (q (w 0x34e18b80d28023 0x21bc02285950181 0x306163818f0136 0x2082c4270001) (w 0x176427d41078c2a 0x4464938000821b 0x97a08ac5d909fd 0x183400041178bb2)) (q (w 0x47e2118000823b 0x10da091c5d90865 0x17a400041258bb2 0x4e612c8000826b) (w 0x209ec25d0001 0x176427e40d581aa 0x5162ec8a048283 0x20a7c5d9147d))) (q (q (w 0x298c000415194d2 0x5b6556800082c7 0x20b8c46f0001 0x295c000417b9526) (w 0x5fe47e800082fb 0x20ccc7bb0001 0x23a4000419d96e2 0x6ce36480008347)) (q (w 0x20dbc68d0001 0x2ea400041bb86ca 0x7164e780008387 0x2eb20e3c5d91769) (w 0x2eec00041c98bb2 0x79e2ec8b4683ab 0x20f4cc290001 0x267400041ef8b8a)))) (q (q (q (w 0x7d6661800083e7 0x20fcccc10001 0x2a1c00041ff9996 0x8665968000840f) (w 0x2113c26d0001 0x176430e422b9a4a 0x8ce2ec8ce0845b 0x211aca9d0001)) (q (w 0xe14000423799f2 0x9061c08000847b 0x2122cd1d0001 0x17645a0424d9636) (w 0x9664ba800084a3 0x212ec8ed0001 0x17645aa425f9a92 0x9ae2ec8b3c84c3))) (q (q (w 0x2136c5d910d1 0x17642cd4271990a 0x9de2ec836c84e7 0xe0a0f6c5d903d9) (w 0x1764276427b8bb2 0xa1648d80008507 0x2089c1130001 0x176419a428786ce)) (q (w 0x40e2ec8102856f 0x215cc5d91a99 0x17640d642bb94b2 0xaf62ec8912835b) (w 0x2161cd8d0001 0x176405841a5834a 0xb162ec8cb28163 0x2163cb5d0001)))))) (q (q (q (q (q (w 0x1764125426984d2 0x1ce2ec80728497 0x20a5c14b0001 0x5bc00041cd839a) (w 0x7960f2800082df 0x2dea165c5d91631 0x176402342cd8bb2 0xb3e1c58000808f)) (q (w 0x2028c0510001 0xf04000427d84fa 0xb661e3800085ab 0x216dc3890001) (w 0x17641e642ef94be 0xbde1a4800085eb 0x2061c0c30001 0x31bc00042f987e2))) (q (q (w 0xe62ec803885fb 0x262036c06d0001 0x176405440998bb2 0x36606c80008153) (w 0x39a000c0050001 0x176400840058bb2 0x39e0798b448023 0x36d440686771281)) (q (w 0xa2417988bd1a32 0xb6402a83271962 0x3114098893102be 0x64418482e885b3) (w 0x9340ea83eb026a 0x47c10a85bb0dc2 0x19dc541866a823f 0x46449882d9023e)))) (q (q (q (w 0x66c0d085b50b5e 0x102423682150422 0x4c40058a29059a 0x240178299188a) (w 0x19ac0038678805f 0xe64bb8038823f 0xf540068b331af1 0x1d42d0819d038a)) (q (w 0x2c65880731376 0xef42d786e1001e 0x1542da80090b76 0x4c449884dd023e) (w 0x16ec2d78405188a 0xfb40eb821a80e7 0x3044bb8cbb17ee 0x1e5a03ac00f0602))) (q (q (w 0x123c0778b2f080e 0x24c4005807502ce 0x16bc04a8c450262 0x59a060c02f0b72) (w 0x1ca076c03f01da 0x24c401780ed0182 0x79c056832680e7 0x1d42438633045a)) (q (w 0x1d604a85af005e 0x8c419282c90c71 0xc9a056c5b90b5e 0x2b410d82e300aa) (w 0x25401780fb00ea 0x2fdc1f24075988a 0x7144db80a303d2 0x2acc247816700ea))))) (q (q (q (q (w 0x3ec4988c4500e6 0xe3c01840738dc2 0xc65cc849b08be 0x1c24136800700e1) (w 0x19dc1aa805914ee 0x11040db81b508d6 0x1d0423680310896 0x4044584031807e)) (q (w 0x128c41b87a9115a 0x1d647b86ff1292 0xa24023810717ed 0x1d433b81b512b2) (w 0x1024005805900aa 0x11a41b480e508ce 0x5742dc803f0062 0x16d42dd802f00e6))) (q (q (w 0x24c408c86e10b5e 0x3114098809501f6 0x19ec159866a8063 0x16d408c8c490c52) (w 0x4c449880310562 0xb942684031988a 0x1ce14f8bff04de 0x8bc0478515023d)) (q (w 0xb84172821b0d6e 0x47c182860a80eb 0x86c17486b7045e 0x9340238b988147) (w 0x47c3058515183a 0x73a056c00b0012 0x75c17180ad0076 0xb5c03a80a3041e)))) (q (q (q (w 0x16bc370855300e6 0x311409885b50b72 0xc40af815b005e 0x119a039c09501f6) (w 0x2aca001c62f0006 0xc02381cf0c66 0xda4005851503e6 0x11c006846b0076)) (q (w 0x47c28a81f304ea 0x2c10781d705c6 0x16e42da85af0dc2 0xd7400640038b76) (w 0xba435b822f0592 0x311409880030436 0xb4c01785b90b5e 0x56c039809502be))) (q (q (w 0x18e2001c0fb0062 0xb24047800d099a 0xb9410d86b7045e 0x16bc62282d30006) (w 0x57c0ad802f0b72 0x1cc04a80fb0062 0xc4c01140038562 0xbe0868bb8801b)) (q (w 0x4741a0849b0665 0x14540ae811105b6 0x75c0ee824b0dba 0xc044bb897d0b72) (w 0x16bc2da8003161e 0x7bc48c82ec8063 0x20dc00388468077 0x19c156828e808f))))))) (q (q (q (q (q (q (w 0x29dc38586ab008e 0x263c10d80d70326 0x44406c801b0122 0x1b74063824905be) (w 0xec19185bb0b72 0xfc00182d50456 0x5740af80310b6a 0x71c0e480c480e7)) (q (w 0x1d62da803f146a 0x1ec0468c510155 0x2ec4003894e811b 0x2340a981c901ea) (w 0x19c53b86ff133e 0x1d0403a8677008e 0x16d401f80030b76 0x57c0ac80310b5e))) (q (q (w 0x9e2039c07302ba 0x1c458875b1736 0xaac1528c74811b 0xefc4b989d7051a) (w 0x11b459984110cb6 0x30cc250811b13ea 0x1ec03f807d00d2 0x220445b80710e8a)) (q (w 0x1e5447087d90156 0x234441880b118e 0x574033804700b2 0x1c2c34080551376) (w 0x19b437f8949133e 0x13a4380896b0e0a 0x1d433b85b5007e 0x1cc0af874102b2)))) (q (q (q (w 0x236a038c5af0062 0x1c4051c8af000e 0x1c601885b500ea 0x275c06682a5027d) (w 0x2ccc32d83bf12e6 0xd644fa82f308da 0x1a4619811b035e 0x250c01d807f00fa)) (q (w 0x22dc3a2880d11a6 0x1e543ec80ab1102 0x234441880b118e 0x2524336896b0146) (w 0x1c043408685133e 0x13a438586ff0e0a 0x80433b804700ce 0x5740ac803f0006))) (q (q (w 0x16bc018815f0e82 0x16e436e805105aa 0x26ec02c80710b6a 0xc603980551962) (w 0x4143b583ab0879 0x7ec1228a1501aa 0xbdc02a89bb0062 0xc603880730b72)) (q (w 0x4d42a8814b05e1 0x2ccc57f8bc50c7e 0xc201dc9bb06a6 0x32ec01740318b76) (w 0x75c0ba8d03068a 0xc04281803f04d6 0x1460a68990805f 0x1c4a7802f0306))))) (q (q (q (q (w 0x4b409881211312 0xbe01881290006 0x1e2a028c0510061 0x33c4a785f7098e) (w 0x14448c817716d6 0x1fbc01785af07f6 0x26240bc86cf0b76 0x464094812d04c6)) (q (w 0xbe00185b50062 0x4b462b800d1399 0xc601780030252 0x32028c1051875) (w 0x300c5704069805e 0xc407a8153042e 0x315c3f040718006 0x1a6001806900e2))) (q (q (w 0x51c05e864f00d9 0xbc00181050552 0xbc428f81c90122 0xc403481dd05da) (w 0xc017811e8007 0x1b601880690a3e 0x173c3ce8d431081 0x81401180590626)) (q (w 0x4c60681a50002 0x16ec2dc83eb0dc2 0x7240758015005e 0x2442d7800309ea) (w 0x1b4184851f131e 0xc403481dd05da 0x20ac003881a8003 0x1bac2e08ae48007)))) (q (q (q (w 0xe7c590835b0d42 0xfcc546401595b6 0xd1c67e849a8063 0x1a622484e10002) (w 0x103437180831ba9 0x1de41fa80810042 0xc04144815f12fa 0x154098880f1326)) (q (w 0x126c3fb80590002 0x33f2034c0690892 0x822034c0690002 0xf740e885b10ace) (w 0x21043a080af013e 0x57c10e80d304d6 0x264c14483010932 0x21bc0008055101e))) (q (q (w 0x20ec59983d1099e 0x19c402c83d71062 0x139c37f899f0e16 0x1282036c46d096e) (w 0x20dc20b85b50486 0x2c8a038c4b700b2 0x4c4249814301ae 0x1144c9807112c2)) (q (w 0x25744a4806d0362 0x20ec25b84e70dfe 0x2842036c46d1062 0x110417a80b1042e) (w 0xe4400a40718552 0x21042dc883f107a 0x16423685af0b6a 0x1c400ac837082e)))))) (q (q (q (q (q (w 0x1c60d880451326 0x15e442082b50ef1 0x264c4b8849902be 0x2cec0388001101e) (w 0x822036c46d00da 0x20f41118be50a32 0xf742d485b11082 0x19c44cf866d07ea)) (q (w 0x1de40e8807b100e 0x54c38586ff0e0a 0x1184589815f038e 0x203c4c98d6b0852) (w 0x2ccc00080551462 0x16423688311076 0xa0c71240718262 0xe5422081230162))) (q (q (w 0x20426483510042 0x264c0af877907ea 0x4c402c83d7101e 0x1d610b80c480e7) (w 0x30ec15e84410162 0x1cc03ec5b50392 0x11c423813100e2 0x1641eb87bf00da)) (q (w 0x1c6098807c80db 0x6c402c83d7002a 0x5467e8496802b 0x32746ea8144802b) (w 0x11c6898a1f0512 0xf6c1ca8add106e 0x20427586ff133e 0x1540af877907ea)))) (q (q (q (w 0xf5c236880f1326 0x54034800100b2 0x994043401580da 0x23ec298862c80d3) (w 0xbe017804480db 0x243427785f703f1 0xa1c1aa883d0b22 0x3452039c83b0346)) (q (w 0x243439c85f70af2 0xffc41982050a66 0x16c42d98489107a 0x133c2d4884100e6) (w 0x23c4418883b0996 0x139c38188fb0dfe 0x1402039c845096e 0xa241768bf9046e))) (q (q (w 0x5b448382a3040a 0x122459988450dfa 0x17dc0e1883108da 0x20ec037813d03f2) (w 0x12dc51886dd02c6 0x29a03ec1050962 0xfd442087790476 0x13a203fc83b07e6)) (q (w 0x17402b807f1516 0x1f841aa83871066 0x1f40fa81a30376 0xd4c25b83950482) (w 0x58c25880d51462 0x4f40e181051062 0x15e41d86dd00de 0x15a03ec1050551))))) (q (q (q (q (w 0x7d414387e10eae 0x4144188a311666 0x1fe41d806f027a 0x11b4297807300ad) (w 0x8f40fa8a29005a 0x1fc0b6883b048a 0xbe2016c1050332 0x1fc01687e1046e)) (q (w 0x4c40cc806f027a 0x16a4420402d80fa 0x20cc36e8a8d07e6 0x11ac51d835506de) (w 0xa141ca802d020a 0x15e07d81f508da 0x18402b812b0fc1 0x15e08282850962))) (q (q (w 0x15c5b68131059d 0xc5440740619076 0x8dc58785b9105a 0x1cc36e813100a2) (w 0x1124016813709c2 0x1841a3848b08da 0xbfc226406180ae 0x20fc2da8575101e)) (q (w 0x211c06a839514ea 0x1843df84d3024e 0x1bfc392802d09de 0x15c23688331612) (w 0x18601680d11082 0xb403085b7088d 0x1be09787e080c3 0xdac36e82e7017e)))) (q (q (q (w 0xbbc0fa802d020a 0x2ec037407380c2 0x14ac36e8571059e 0x7d40d182ef00e6) (w 0xb6016805700c2 0x125c02bc0011325 0x18600a815502b2 0x1a8c2d78c09130d)) (q (w 0x264c090833101be 0x124400c81b10f3a 0x11c18580611666 0x20c441787df00b2) (w 0x20dc00a81371076 0x540ac80568033 0x564038899280af 0x6402c83d700ae))) (q (q (w 0x5644c94019802a 0x424a4057802a 0xd341a3801502aa 0x11a00cc0570032) (w 0x258a02bc003062e 0x4b40e44061801a 0x2e24098881a80df 0x1ec06b895d02a6)) (q (w 0x2c241b98a790dfe 0xd54038c01707e6 0x72c41482b908f6 0x209440c82c1033e) (w 0x38c51289930b56 0x69c6cb4073808a 0x274456881290542 0x1cc4048a130302))))))))) (q (q (q (q (q (q (q (q (w 0x1ce0228993103e 0xd54381806d0571 0x11ec00b80711612 0x43c414806d855e) (w 0x2b445128181033e 0x20940398ce701d2 0x204440f88190b56 0x1c62dc80451326)) (q (w 0x104367839f0fdd 0x1ce08c81291312 0x1f64c7815d17b5 0x2094414806d1449) (w 0x67c2d5825b01d2 0x284c0a9803f0092 0x4cc50880050596 0x206440f8115035a))) (q (q (w 0xc098801707ae 0x5e2d880710b72 0x1952024c47704cd 0x1c4648d930616) (w 0x1b628785111156 0x8e401981f71189 0x265c2dc82b100da 0x6340c781890c16)) (q (w 0x63c0c683ed00db 0xee423a40718312 0x16d4000813100fa 0xf5c40f88ab02b2) (w 0xd3c02c8317000e 0x2034036803f1076 0x63c0c6818900e2 0x4a038c96100db)))) (q (q (q (w 0x1b4509401380da 0xae036802a80ff 0x340a043c06d19cd 0x1b4181408d80da) (w 0x29e03681808147 0x91a055c06d0321 0x1324032406d80da 0x219444087a10f86)) (q (w 0x4017815d02b2 0xc5c40940ad865e 0x2bc056800c815f 0x3a44c78172815b) (w 0xca423b87a101c6 0xfc42483151026 0x21e2057c0ad105e 0x219405780310b5e))) (q (q (w 0x16418a88130562 0xfc424832d0656 0x15da056c0ad105e 0x16a41d482ed1796) (w 0x12c2057c1e10766 0x54a058c4210696 0x24c0f540898112 0x4c403c4093807e)) (q (w 0x33f402a80b300ae 0x1e72059c03f0b5e 0x2ee67e879b062e 0x6c423b85ab0139) (w 0xfc2d780bb19fa 0x314c2fc8268817b 0x1ef441588291012 0x34ac01040bf901e))))) (q (q (q (q (w 0xb44238cb90722 0xfd405f83170102 0x15c09880bb00b2 0xc9a060c5ab0b52) (w 0x64552814f0ba6 0x18e2063c03f005a 0xc9c53985d3011e 0x30406383170116)) (q (w 0x1bfc39f85ab0162 0xfd40ac83d709d6 0x2f0402c815f05a2 0x16bc02b81310166) (w 0x29ca060c0bd007e 0x18ec18b808f0116 0x11b40598bc1018e 0x2f409880b10182))) (q (q (w 0x15c2d5805907ae 0x2112045c03f0b5e 0x22c05f80b1862e 0x57c168815900b2) (w 0x30424280b31782 0x22e2d7803f0176 0x9a4041808f0151 0xc0414483ed0b52)) (q (w 0x16bc0598bc10116 0x20ac1f188288107 0xf8c3df408b8f7a 0x22c18b8845108e) (w 0xa2405d81590206 0x20c11f832705e6 0x22e01f85af0166 0x18840fc80a10361)))) (q (q (q (w 0x58c2d5818719fa 0x15c06881310116 0x2cc041823f0512 0xea047c03f0b5e) (w 0x6c406a80510756 0x23c07f846d013a 0x3442d5808b02c6 0x33f402c83d70b52)) (q (w 0x285419381871782 0x8fc14480570262 0xfc2d780b30106 0x19041f188448077) (w 0x1d8c539853105e6 0x8426482c505ea 0x88c00c88470f7e 0x4c402c83170102))) (q (q (w 0x56405d813b009a 0xec02c83d70e82 0x6601f815f05a2 0x45c010807b04a5) (w 0x64180897d081a 0x57c3a0813100aa 0xfc01d805907ae 0x20e17d843080a3)) (q (w 0xec02a815f00a2 0x4405b40518002 0x26c00080550512 0x46180803b007e) (w 0x25f408b800b057d 0xc5c3ed8a6d0232 0xd400a85050a6a 0x39433e89491706)))))) (q (q (q (q (q (w 0x1bfc1a18619043a 0xa2416887f70e16 0x115c55e84db1772 0xd2c02a815f02b2) (w 0x2ec1f48beb096e 0x442da85b10132 0xfc02883d70602 0x15a005c05907e6)) (q (w 0x2c09d40118002 0x144008803b0002 0x15ac135400b807e 0xa246ea80b50466) (w 0xc0401d805502be 0xfc02880110016 0x46022800b8002 0xaf4062821717a1))) (q (q (w 0x4c402c83d71876 0x16d4005803f00fa 0x1e40418018802b 0x4401d8131002a) (w 0x22b200ac03f02be 0x11dc20f838d0b72 0x15c023806701c2 0x57c0ae8741002a)) (q (w 0xf5c00581b10022 0x2e01d803f00b2 0x19dc070847712d1 0x30ea008c04700ce) (w 0x22b4204813100fa 0x1eb400384c900ca 0xd6c633883d0f9e 0x5640ae805907ae)))) (q (q (q (w 0xfc00081b1005e 0x259410640158b72 0x2d4a00cc05909d6 0x37bc55484c90af6) (w 0x11b453e8c5d1c36 0x1f461d84090032 0x57400a80110262 0xf5c3a0802f02b2)) (q (w 0x6c40af803b00b2 0x16d42dc803f0002 0x5605888288023 0x5429984851709) (w 0x154144821d04ba 0xec09d800b008a 0x2fac0af82d10176 0x12200cc03f0022))) (q (q (w 0xb401081b10812 0x4c402683170102 0x2c5f5801900ae 0x1d0416880bb0276) (w 0x57c01d805907ae 0x82200cc011007e 0x1c742ae8693032e 0xdc2d88543107e)) (q (w 0x6a44d080a5006a 0x20411182b5013e 0xb4405d813b101e 0x19f433880190a26) (w 0xf5c3a084eb0e16 0x440af803b00b2 0x25c1934021807e 0x114180825f00aa))))) (q (q (q (q (w 0xbe00c800b0076 0x8401684770361 0xbc02b804d062e 0x2ec005803b0c46) (w 0x112010c011007e 0x9e441b8847005a 0x88c2d8883f1a26 0x4ec00583170102)) (q (w 0x1bfc4cf801905a2 0x121427587050cda 0x1d0405d8021002a 0x57c01d805907ae) (w 0x6d2005c03f0022 0x17dc026803f0b62 0x23ec005880f13ba 0x5424284eb0e06))) (q (q (w 0x57c3a080190042 0xf5c0088cfd0176 0x2e01d803f00b2 0x3e401940119a6a) (w 0x52c13f8270802b 0x86415d819f03b2 0x388c09682c70272 0xf1200cc337007a)) (q (w 0x1ef4021857b1382 0x16e441189811056 0xadc02e82f31ada 0x9ec0c58309060e) (w 0x6400b81250506 0xf47118009025a 0x66005844d066e 0x20a447d82af1485)))) (q (q (q (w 0x3a40218767144a 0x12dc3de89810d4e 0xc8405182771046 0x29c001882b056e) (w 0x8c12b8e2303b2 0x205400b81850032 0x86005844d1032 0x7640538a110005)) (q (w 0x614010829d15a2 0x16e4005844d002e 0x2dcc0ec80aa8043 0x26cc0f2812d04fe) (w 0x7fc14e8ce5033e 0x8d409c821902fe 0x2c22680190042 0x862d580928033))) (q (q (w 0x1a9401040198032 0x1ef425b82511046 0x28c56e877703fa 0x20ac02e8c3704f6) (w 0x69c05389290006 0x388c0c281d903da 0x323c043829f02e2 0x3f4140800100ee)) (q (w 0x113402c801908aa 0xe4a00cc00b0046 0x59c246892d009e 0x5240a38b4d00e2) (w 0x3c413d81850382 0x9c61b89b30356 0x7b439d8929004a 0x1dc647829f04fa))))))) (q (q (q (q (q (q (w 0x115407e82810002 0x2c226805907ae 0x9dc4c040218032 0x18e40df8828804b) (w 0x1ddc12883f70c9a 0x16403d808500ba 0x2c22b81e1089a 0x208c2d4809302a6)) (q (w 0x9440d841713d2 0x2084010881906b6 0x2c0968059089a 0x2400c8a510492) (w 0x9c0128002804f 0x96010800b089a 0x1c6c37683b508b5 0xc3c41184f10a42))) (q (q (w 0x9406b80e9052e 0xd6c00481ab0382 0x113441080211032 0x64c02c80190016) (w 0x9cc6dc82508013 0x27a441181db0b2e 0xc40d8309082e 0x31ac01582491302)) (q (w 0x245688d97053a 0x8440c80590326 0x64005844d1042 0xa7c00a88288013) (w 0x2c2268009021e 0x95410340098032 0x55c15d86dd00c6 0x7940c2812d02f6)))) (q (q (q (w 0x7fc13e81b31366 0x9600c800b089a 0xf5c09880051301 0x24012402780b2) (w 0x2407983188013 0x105c43540098032 0x1b3c5ba8c3b13d2 0x16d40c982490272)) (q (w 0x3c19b886710e6 0x263c0b9829f053a 0x8400c805907ae 0x3e0058009137a) (w 0x21ac29089a70515 0x54461d835b09e2 0x2f5435e8c870d9e 0x26f402c83d702ca))) (q (q (w 0x1b740c980f901ae 0x3c14b800907f2 0xa5c004842d0032 0xeec43b4021801e) (w 0x16d40a8835b082e 0x5945ea86bd190e 0x46409689891002 0x6402c81930042)) (q (w 0x3c07c8009137a 0x21aa012cc8d0043 0x21dc61d84f1159a 0x1af42da8a55066e) (w 0x1641eb8b9f17aa 0x3e406b8009137a 0x864087800f01d2 0x8414d82490032))))) (q (q (q (q (w 0xcc00d402b804a 0x43c012802b03ba 0x3e400480190042 0x268c0394009801e) (w 0x26242da80c30516 0xf5c06b80f91002 0x4b4004805500b2 0x36c034400f8262)) (q (w 0x18242ee801f0096 0x1d0c1ef8c9308ba 0x1bd436b8a0b12b6 0x105c1cf84f10dee) (w 0x5a43cc86cf00e6 0x4b400683d71312 0x1641ad800b0252 0x12c1b14019815a))) (q (q (w 0x324c30483df0bba 0x2c006839f09e2 0x2b420b805906b6 0x38c02a8aa88037) (w 0x1d0c00d401f8012 0x1bdc37a86d71416 0xe7c1dd804102d6 0x6e20b805906b6)) (q (w 0x6c3e8801f185d 0x6400e81210232 0x6e00480e30b6a 0x128c1cf84bd0fa1) (w 0xa2c37386f3094e 0x48408c84170036 0xf2200dc0590b6a 0xe8c1e182030b0a)))) (q (q (q (w 0x197c19f867500d6 0x3241be81950d2a 0x146c0dc80cb019a 0x282c08581090a42) (w 0x256c34086d70e32 0x3431386ef0dd6 0xd6c289800b089a 0x7e05684f100b2)) (q (w 0x4c400480e31c39 0xe8c47886968043 0x1642758a8d0dfe 0x74005844d001a) (w 0x2b445784f10fe6 0xf5c2d787cc804b 0x7c06d802500b2 0x1f2c3d488af0042))) (q (q (w 0x7400d87f31152 0x38c15185b50032 0xd6c09081310012 0x4e4105401980b2) (w 0x3e005800f0032 0x20a4049847b1221 0x44c2858cf30762 0x30c0c981bd0dba)) (q (w 0x144c02a802302fa 0x38c512805906b6 0x2c22680030012 0x38c02a83b48033) (w 0x30bc00dc00b0012 0x206c3de8019003b 0x464226800f15a2 0x2c0908131025a)))))) (q (q (q (q (q (w 0x206c00e87bc801f 0x4840988119089a 0xe7c4a540198016 0x16e446588ad0f9e) (w 0x4c408c80590b6a 0x16e46f9401d8242 0x240718019003a 0x69c4104019801e)) (q (w 0x5e4400817d0416 0x3c00c81390186 0x4b40048055089a 0x3e00581290262) (w 0xe416e822f1741 0xb941708c0d0436 0x229c2d7820b049e 0x68400385b502fa))) (q (q (w 0x24fc5ea8899012a 0x4a4090800f1032 0x154226812d0262 0x3e00480e30016) (w 0x2c446974019844a 0x113440c8019131e 0x76005800900aa 0x740798293128d)) (q (w 0x206400c8867001e 0x2c0048055089a 0x740488d30803b 0x15422688190032) (w 0xbc200fc00b0012 0x740488625001e 0x113440c801910ce 0x86005800900aa)))) (q (q (q (w 0x740108213003d 0x2402a844d1032 0xbf40e6401d8016 0x2e200fc1dd0032) (w 0x30ec3fa8021873e 0x1af419b84f106b6 0x1641eb81750d9e 0x960e8801d001e)) (q (w 0x92010c02100b1 0x6403d85b901ce 0x9600f81df03ba 0xae00789d10011) (w 0x1af416080530d99 0x24c06b80f3192a 0xac04685af02a6 0x77400f8025002e))) (q (q (w 0x8c226801903ae 0x3c005800900aa 0x540a9401f803a 0xedc3de4015801e) (w 0xc40d84ef07a6 0x208c00480550186 0x31e4005844d061e 0x20a423d8015002e)) (q (w 0x76403180130582 0x274406b8ad10526 0x3c02a844d02a6 0x38c51281d1003a) (w 0xc32009c00b0012 0x18b40b7875311e2 0x164029853301ae 0x24151800b0046))))) (q (q (q (q (w 0x5600e847b001e 0x27f2009c01f0025 0x16a44ae80930ea6 0xa8c02c83d704c2) (w 0x1134410801d0012 0xdcc02c40258016 0xac2d480928057 0x1134410835b0057)) (q (w 0xb602c801d0016 0x844e480051035 0x208c0f184f103e2 0x744004805507ae) (w 0x16c568816f00f6 0x7c005844d0026 0x16400e835b001e 0x11ec16088288043))) (q (q (w 0x840ed802d132e 0x38c512801d1042 0x1134009807b0012 0xae2010c01f0016) (w 0xc01489350c62 0x440ed800502ea 0x1641eb8017168a 0x5bc40a800900aa)) (q (w 0x1134009805b15a2 0x46007801f0016 0x2400889d10041 0x1ec0154011801e) (w 0x20a423d80251302 0x289415d89970582 0x1134410835b01c6 0x274402c801d0016)))) (q (q (q (w 0x3c00882f10526 0x87c56740138012 0x18941ef80890db6 0xc057839500f6) (w 0x16a4184825102a6 0xa4c179801303fa 0xa8c01182f105da 0xaec0a088150012)) (q (w 0x20841ad800f0022 0x16400e800b089a 0x206c00d82208027 0x15402c83d7000a) (w 0x208c00e800f0012 0xaec0a9800b089a 0x20840088b45001e 0x4e005844d0026))) (q (q (w 0x3dc00185b10009 0xa4c009801702a6 0x1641eb82f104ae 0xaec0058055089a) (w 0x16004800f0022 0x95c14985b5004d 0xaec00480551422 0x4e002800f0022)) (q (w 0xc2443f82c100fd 0x1c35e894f002a 0x1fd42da88770b72 0x263c04986250f32) (w 0xbb412b82930b5e 0x4400480e305e2 0x4c0028019001e 0xa4400c837e800b)))))))) (w 0x3c0048005052a 0xf 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761455),(1,138553096257582),(2,1499302),(3,1499311),(4,1507511),(5,193),(6,1572919),(7,1499291),(17,1572928),(24,508955141706694726),(35,138553096323126),(41,36574175471421785630777366),(44,78),(47,34155991682703462462791694),(48,1117010368218447961),(54,833260500540514458),(55,100067303317619),(58,579422134675028642575491915914),(110,96217603424401),(113,1515673),(176,1540347076876484630),(216,14362787926),(233,1139516271525822608),(275,1139547610761625714),(300,1139547609419415666),(339,13577312604387052888081),(350,579422134970316159343226077299),(353,76473745587107379573063794),(413,1053962723153600659),(441,508955141706661902),(445,35063092001902990348443728),(461,508963388647989270),(467,9334903783343110029358),(524,14698561738),(550,1572911),(692,12322888959833724805134),(743,126456723587174),(829,105565331259408),(880,1859759),(1186,105565331275919),(1198,3383639),(1201,1117010367546597430),(1216,14698070158),(1223,11745280139),(1225,12886393006),(1231,3383631),(1337,14698381490),(1431,9335174029561080512725),(1517,963870386017198219),(1548,10268860558),(1572,128655746842730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872382 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x2c22683a705d5 0x1414881bd001e 0x1b2008c0070012 0x440018a7303e2) (w 0x14148800705e2 0x2c2268009001e 0x35c23b839a8007 0x4c400081b101ba)) (q (w 0x16e42e785af1082 0xc0058993001a 0x106406b8160800b 0xf6403d83951302) (w 0x1ccc4cf895d0ad2 0x210401183f7054e 0x16e42e7835b0b5e 0x264c00081b1001a))) (q (q (w 0x1e02c80030016 0xc0ad80050f39 0x3062002c00b001a 0x1bc15e805f00f6) (w 0x258c31f82590a62 0xd6c09883d708da 0x40d885b90b9e 0x211c011822900b2)) (q (w 0x1433d80070af6 0x16d462485af1082 0x2c00680e31326 0x35c4c040098006) (w 0x241b9839b00f6 0x173c1ad85af1082 0x40d8800d0b72 0x164001800b1326)))) (q (q (q (w 0x260403a89448013 0x4c402c83d7131e 0x2c00189930b6a 0x21140e98226801f) (w 0xcec5ed8053057a 0x243ce800f01ae 0x1c2bc857b108e 0x16e42e780050cf6)) (q (w 0x16d42d78c491082 0x8c02c83d70262 0x264c00081b1001a 0x182002c0030016) (w 0x2c00189930002 0x173c1ad8030800f 0x312442085b9073e 0x6c402c85b50b5e))) (q (q (w 0x1441b89930002 0x26005800d0006 0x38c31d4007800e 0x11dc1bd879d0bee) (w 0x173c59782c307e6 0x312442086e10b72 0x6c402c85b50b5e 0x11c41b89930002)) (w 0x2c0068003000a 0x4846d000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h79 h80 h93 h95 h112 h119 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872382 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4008,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1129,Z2047,Z2972⟩,⟨⟨Z310,Z4101,Z310,Z310⟩,(R u82 Z1334 82),(R u48 Z2240 48),Z3439⟩,⟨Z562,(R u93 Z1530 93),Z2541,Z3759⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2761,Z3906⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1191,Z2091,Z3017⟩,⟨⟨Z365,Z4120,Z365,Z365⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3543⟩,⟨(R u93 (R u79 Z647 79) 93),(R u80 Z1644 80),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z960,Z1867,Z2801,Z3926⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4046,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1227,(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1429,Z2336,Z3651⟩,⟨(R u80 Z701 80),(R u98 Z1730 98),Z2666,Z3835⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2871,Z3946⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4078,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,Z2200,Z3321⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,(R u93 Z1479 93),(R Z2381 u112 112),Z3708⟩,⟨(R u80 Z815 80),Z1766,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u93 Z1069 93),Z1988,(R (R Z2935 u59 59) u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1152 u55 55),Z2064,Z2989⟩,⟨⟨(R u79 Z331 79),Z4106,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1344,Z2253,Z3489⟩,⟨(R Z588 u16 16),(R u93 Z1535 93),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),Z2768,Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,Z2103,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1401,Z2307,Z3560⟩,⟨(R u93 (R u79 Z656 79) 93),Z1659,(R u119 Z2627 119),Z3805⟩,⟨Z965,Z1886,(R u127 (R u119 Z2834 119) 127),Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4065,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z460,Z4152,Z460,Z460⟩,Z1436,(R u48 Z2345 48),Z3670⟩,⟨Z716,(R u98 Z1736 98),Z2681,Z3841⟩,⟨(R u82 Z1010 82),Z1929,(R (R Z2881 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨Z249,Z4083,Z249,Z249⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨(R u79 Z544 79),(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3719⟩,⟨Z830,Z1781,(R u119 Z2729 119),Z3878⟩,⟨(R u18 Z1081 18),(R u119 Z2003 119),Z2948,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1162 119),Z2070,Z2995⟩,⟨⟨(R u79 Z340 79),Z4110,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1369,Z2265,Z3496⟩,⟨(R u80 Z598 80),Z1552,(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2782,Z3915⟩⟩,⟨⟨⟨Z139,Z4037,Z139,Z139⟩,Z1213,Z2112,Z3112⟩,⟨⟨(R u1 Z423 1),Z4129,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1414,(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R u93 (R u79 Z660 79) 93),(R u34 (R u1 Z1669 1) 34),Z2647,Z3823⟩,⟨(R u18 Z971 18),Z1893,(R u127 (R u119 Z2843 119) 127),Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1265,(R u98 Z2161 98),Z3223⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1440,Z2364,Z3680⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1742 98),Z2693,Z3854⟩,⟨Z1023,(R u98 Z1948 98),(R u119 Z2891 119),Z3956⟩⟩,⟨⟨⟨Z276,Z4091,Z276,Z276⟩,(R u82 Z1319 82),Z2227,Z3339⟩,⟨Z548,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2499,Z3733⟩,⟨(R u18 (R u1 Z840 1) 18),Z1793,(R u119 Z2738 119),Z3896⟩,⟨(R u82 Z1107 82),(R u48 Z2016 48),(R (R Z2961 u123 123) u125 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u119 Z1174 119),Z2077,Z3004⟩,⟨⟨(R u79 Z346 79),Z4114,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1388 u95 95),(R Z2274 u112 112),Z3517⟩,⟨Z618,(R u31 (R (R Z1574 u15 15) u29 29) 31),Z2604,Z3789⟩,⟨Z948,Z1855,Z2789,Z3921⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,Z1223,Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1425,(R u48 Z2330 48),Z3632⟩,⟨Z677,(R u98 (R u65 Z1695 65) 98),Z2655,Z3829⟩,⟨(R u18 Z986 18),Z1901,(R u127 (R u119 Z2850 119) 127),Z3941⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4074,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u93 Z1274 93),(R (R Z2193 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z515,Z4160,Z515,Z515⟩,Z1444,(R Z2376 u112 112),Z3686⟩,⟨(R u80 (R u79 Z806 79) 80),Z1752,Z2699,Z3861⟩,⟨(R u93 Z1057 93),(R (R Z1979 u47 47) u55 55),Z2912,Z3960⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4095,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1328 82),Z2232,Z3392⟩,⟨(R u79 Z555 79),Z1520,Z2525,Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2753,Z3901⟩,⟨(R u82 Z1115 82),(R u48 Z2025 48),Z2966,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4009,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1132,(R Z2059 u112 112),Z2977⟩,⟨⟨(R Z321 u15 15),Z4102,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1337,(R u48 Z2241 48),Z3445⟩,⟨Z565,(R u93 Z1532 93),(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2762,Z3907⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4029,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,Z2093,Z3071⟩,⟨⟨(R Z377 u16 16),Z4121,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1394,(R (R Z2299 u47 47) u61 61),Z3546⟩,⟨(R u93 Z650 93),(R u80 Z1646 80),(R u119 Z2621 119),Z3800⟩,⟨Z961,Z1868,Z2802,Z3927⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1230,(R u98 Z2148 98),Z3177⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1430,Z2337,Z3656⟩,⟨Z707,(R u98 Z1731 98),Z2671,Z3837⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z2872,Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4080,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1290 18),Z2205,Z3323⟩,⟨⟨(R u79 Z539 79),Z4165,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u93 Z1481 93),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3710⟩,⟨(R u80 Z817 80),Z1770,(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨Z1072,(R u119 Z1996 119),(R (R Z2938 u59 59) u61 61),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,Z2065,Z2990⟩,⟨⟨Z332,Z4107,Z332,Z332⟩,(R u31 Z1346 31),Z2257,Z3491⟩,⟨(R Z590 u16 16),(R u93 Z1536 93),(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2773,Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1203,Z2106,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1402,Z2309,Z3579⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1663 1) 34),(R u119 Z2632 119),Z3806⟩,⟨Z966,Z1887,(R u127 (R u119 Z2837 119) 127),Z3933⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4066,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1245,(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,Z1437,Z2361,Z3672⟩,⟨Z722,(R u98 Z1737 98),Z2682,Z3847⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨Z255,Z4084,Z255,Z255⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3333⟩,⟨(R u79 Z545 79),(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3721⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R u119 Z2730 119),Z3879⟩,⟨(R u18 Z1087 18),(R Z2006 u111 111),Z2958,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1167,Z2071,Z2997⟩,⟨⟨(R u79 Z341 79),Z4111,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1370,Z2269,Z3498⟩,⟨(R u80 Z610 80),(R u63 (R u31 Z1560 31) 63),Z2594,Z3784⟩,⟨Z917,Z1850,Z2783,Z3916⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,Z1214,Z2114,Z3113⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1421,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨(R u93 Z663 93),(R u98 (R u65 Z1689 65) 98),Z2652,Z3826⟩,⟨(R u18 Z974 18),Z1898,(R u127 (R u119 Z2846 119) 127),Z3937⟩⟩,⟨⟨⟨Z218,Z4071,Z218,Z218⟩,(R u93 Z1267 93),(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4157,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1441,Z2365,Z3682⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),Z2694,Z3858⟩,⟨(R Z1044 u29 29),(R u98 Z1949 98),(R u119 Z2892 119),Z3957⟩⟩,⟨⟨⟨Z281,Z4092,Z281,Z281⟩,(R u82 Z1322 82),(R u48 Z2228 48),Z3341⟩,⟨(R u79 Z550 79),Z1500,Z2511,Z3735⟩,⟨(R u82 (R u65 Z859 65) 82),Z1794,(R u119 Z2739 119),Z3898⟩,⟨(R u82 Z1108 82),(R u48 Z2019 48),(R Z2962 u123 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4024,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1176 u95 95),Z2083,Z3013⟩,⟨⟨Z349,Z4117,Z349,Z349⟩,(R (R Z1389 u95 95) u123 123),(R Z2275 u112 112),Z3521⟩,⟨Z625,Z1606,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z949,Z1860,Z2794,Z3922⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,Z1224,(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1426,(R u48 Z2332 48),Z3633⟩,⟨(R Z693 u16 16),(R u34 Z1720 34),Z2656,Z3830⟩,⟨(R u82 Z997 82),Z1903,(R u127 (R u119 Z2852 119) 127),Z3942⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4075,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1277,(R (R Z2195 u47 47) u59 59),Z3317⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,Z1445,(R Z2377 u112 112),Z3688⟩,⟨(R u80 (R u79 Z808 79) 80),Z1763,Z2700,Z3863⟩,⟨(R u93 Z1058 93),(R (R Z1982 u47 47) u55 55),Z2922,Z3981⟩⟩,⟨⟨⟨Z300,Z4096,Z300,Z300⟩,(R u82 Z1329 82),Z2233,Z3397⟩,⟨(R u79 Z556 79),(R u93 Z1527 93),Z2537,Z3741⟩,⟨(R u18 Z885 18),(R u34 Z1803 34),Z2755,Z3903⟩,⟨(R u82 Z1119 82),(R u48 Z2026 48),Z2968,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u31 Z1137 31),(R Z2061 u112 112),Z2978⟩,⟨⟨(R u79 Z328 79),Z4103,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1341,(R u48 Z2242 48),Z3458⟩,⟨Z569,(R u93 Z1533 93),(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2763,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1198,Z2096,Z3085⟩,⟨⟨(R Z378 u16 16),Z4122,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1397,(R (R Z2300 u47 47) u61 61),Z3553⟩,⟨(R u93 Z652 93),(R u80 Z1649 80),Z2623,Z3801⟩,⟨Z962,Z1872,Z2804,Z3928⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4048,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1231,(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1432,Z2338,Z3661⟩,⟨(R u80 Z711 80),(R u98 Z1732 98),Z2673,Z3839⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),Z2878,Z3948⟩⟩,⟨⟨⟨Z244,Z4081,Z244,Z244⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3325⟩,⟨⟨Z541,Z4166,Z541,Z541⟩,(R u93 Z1490 93),(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3716⟩,⟨(R u80 Z820 80),Z1777,(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨Z1076,Z1997,Z2946,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,Z2067,Z2992⟩,⟨⟨(R u79 Z334 79),Z4108,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u31 Z1358 31),Z2258,Z3493⟩,⟨(R Z591 u16 16),Z1539,(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2778,Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4035,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,Z2109,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1404,Z2311,Z3606⟩,⟨(R u93 (R u79 Z658 79) 93),(R u34 (R u1 Z1666 1) 34),(R u119 Z2633 119),Z3808⟩,⟨Z967,Z1888,(R u127 (R u119 Z2840 119) 127),Z3934⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4067,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1256 u29 29),(R u98 Z2158 98),Z3221⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,Z1438,Z2362,Z3674⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1739 98),Z2690,Z3848⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z261,Z4088,Z261,Z261⟩,(R u18 Z1308 18),Z2223,Z3335⟩,⟨Z546,(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3722⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,Z2733,Z3881⟩,⟨(R u18 Z1089 18),Z2011,(R (R Z2959 u123 123) u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4021,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u119 Z1168 119),Z2074,Z2998⟩,⟨⟨(R u79 Z343 79),Z4112,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1375,(R Z2271 u112 112),Z3500⟩,⟨Z611,(R u63 (R u31 Z1562 31) 63),Z2597,Z3786⟩,⟨Z938,Z1852,Z2787,Z3917⟩⟩,⟨⟨⟨Z146,Z4039,Z146,Z146⟩,Z1217,Z2115,Z3117⟩,⟨⟨Z429,Z4131,Z429,Z429⟩,Z1423,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R u93 Z664 93),(R u98 (R u65 Z1692 65) 98),Z2653,Z3827⟩,⟨(R u18 Z981 18),Z1899,(R u127 (R u119 Z2847 119) 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1268 93),Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4158,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1442,Z2374,Z3683⟩,⟨(R u80 (R u79 Z804 79) 80),Z1746,Z2696,Z3859⟩,⟨(R Z1045 u29 29),Z1955,Z2898,Z3958⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4093,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1323 82),(R u48 Z2229 48),Z3361⟩,⟨(R u79 Z551 79),Z1516,Z2512,Z3737⟩,⟨(R u82 (R u65 Z862 65) 82),Z1795,Z2745,Z3899⟩,⟨(R u82 Z1109 82),(R u48 Z2020 48),(R (R Z2964 u123 123) u125 125),Z3998⟩⟩⟩,⟨⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1182,Z2088,Z3015⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3524⟩,⟨Z627,(R u31 Z1607 31),(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨Z951,Z1862,Z2799,Z3923⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z1225,(R u34 Z2137 34),(R Z3121 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1427,(R u48 Z2333 48),Z3639⟩,⟨(R Z694 u16 16),(R u34 Z1723 34),Z2664,Z3831⟩,⟨(R u82 Z998 82),Z1904,(R u119 Z2855 119),Z3943⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1280 93),(R (R Z2196 u47 47) u59 59),Z3318⟩,⟨⟨Z520,Z4162,Z520,Z520⟩,Z1446,(R Z2378 u112 112),Z3704⟩,⟨(R u80 (R u79 Z809 79) 80),Z1764,Z2710,Z3866⟩,⟨(R u93 Z1063 93),(R (R Z1983 u47 47) u55 55),(R (R Z2933 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z304,Z4098,Z304,Z304⟩,(R u82 Z1331 82),(R u48 Z2235 48),Z3399⟩,⟨(R u79 Z557 79),(R u93 Z1528 93),Z2538,Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z2756,Z3904⟩,⟨(R u82 Z1120 82),(R u48 Z2028 48),Z2969,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u31 Z1146 31),(R Z2062 u112 112),Z2984⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,(R u31 Z1342 31),Z2252,Z3488⟩,⟨(R Z587 u16 16),(R u93 Z1534 93),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2767,Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,Z2102,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,Z1400,(R (R Z2302 u47 47) u61 61),Z3559⟩,⟨(R u93 Z654 93),(R (R Z1654 u95 95) u128 128),(R u119 Z2626 119),Z3803⟩,⟨Z963,Z1877,Z2805,Z3929⟩⟩,⟨⟨⟨Z194,Z4049,Z194,Z194⟩,Z1234,(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,Z1433,Z2339,Z3668⟩,⟨(R u80 Z713 80),(R u98 Z1735 98),Z2678,Z3840⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨Z247,Z4082,Z247,Z247⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3327⟩,⟨⟨(R u79 Z543 79),Z4167,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R u93 Z1494 93) u95 95),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3718⟩,⟨(R (R u80 Z829 80) u112 112),Z1780,(R u119 Z2727 119),Z3876⟩,⟨(R u18 Z1077 18),(R u119 Z2000 119),Z2947,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u119 Z1159 119),Z2068,Z2994⟩,⟨⟨(R u79 Z335 79),Z4109,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1365 u59 59),Z2259,Z3495⟩,⟨(R u80 Z597 80),Z1541,(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2781,Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,Z2111,Z3111⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1413,(R (R Z2323 u111 111) u125 125),Z3610⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3810⟩,⟨Z970,Z1892,(R u127 (R u119 Z2841 119) 127),Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u93 Z1262 93),(R u98 Z2160 98),Z3222⟩,⟨⟨(R Z507 u66 66),Z4155,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1439,Z2363,Z3675⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1740 98),Z2691,Z3849⟩,⟨Z1021,(R u98 Z1942 98),(R u119 Z2889 119),Z3955⟩⟩,⟨⟨⟨Z262,Z4090,Z262,Z262⟩,(R u82 Z1316 82),(R u48 Z2224 48),Z3337⟩,⟨Z547,(R (R u93 Z1498 93) u125 125),Z2488,Z3724⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2736,Z3895⟩,⟨(R u82 Z1103 82),Z2014,(R (R Z2960 u123 123) u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 Z1171 119),Z2076,Z3003⟩,⟨⟨(R u79 Z344 79),Z4113,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1381,(R Z2272 u112 112),Z3505⟩,⟨Z615,(R u63 (R u31 Z1571 31) 63),Z2598,Z3787⟩,⟨Z941,Z1854,Z2788,Z3918⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,Z1222,Z2116,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1424,Z2329,Z3620⟩,⟨Z671,(R u98 (R u65 Z1694 65) 98),Z2654,Z3828⟩,⟨(R u18 Z983 18),Z1900,(R u127 (R u119 Z2849 119) 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4073,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1273 93),(R (R Z2191 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,Z1443,Z2375,Z3684⟩,⟨(R u80 (R u79 Z805 79) 80),Z1751,Z2697,Z3860⟩,⟨(R u93 Z1051 93),Z1958,(R Z2911 u128 128),Z3959⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4094,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1325 82),(R u48 Z2230 48),Z3385⟩,⟨Z554,Z1519,Z2513,Z3738⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R Z2751 u125 125),Z3900⟩,⟨(R u82 Z1113 82),Z2021,Z2965,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1190,Z2089,Z3016⟩,⟨⟨Z359,Z4119,Z359,Z359⟩,(R (R Z1392 u95 95) u123 123),Z2285,Z3525⟩,⟨(R (R Z639 u15 15) u29 29),(R (R Z1632 u16 16) u64 64),(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨Z952,Z1866,Z2800,Z3925⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4045,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1226,Z2140,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1428,Z2335,Z3641⟩,⟨(R Z697 u16 16),(R u34 (R Z1729 u2 2) 34),Z2665,Z3833⟩,⟨(R u82 Z999 82),Z1905,Z2859,Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4077,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1285,Z2198,Z3319⟩,⟨⟨Z521,Z4163,Z521,Z521⟩,(R u93 Z1478 93),(R Z2379 u112 112),Z3706⟩,⟨(R u80 (R u79 Z811 79) 80),Z1765,(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u93 Z1064 93),(R (R Z1984 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z307,Z4100,Z307,Z307⟩,(R u82 Z1332 82),(R u48 Z2236 48),Z3410⟩,⟨Z558,(R u93 Z1529 93),Z2539,Z3758⟩,⟨(R u82 Z901 82),Z1824,Z2757,Z3905⟩,⟨Z1126,(R u48 Z2031 48),Z2971,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
